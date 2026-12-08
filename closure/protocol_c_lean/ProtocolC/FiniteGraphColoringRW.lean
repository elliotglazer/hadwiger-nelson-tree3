/-
  Protocol C — Agent `PC-GRAPH-CERT-RW`: Literal `checkDomain`-Certified
  `TargetCalculus.RWProof` Finite Graph Coloring Obstructions & Witnesses
  =======================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{DivModPow2AndBitOpsRW,
  RWProofCombinatorLibrary, Phase19DistinctnessAndPAAxiomsRW}` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Constructs actual, literal `checkDomain`-certified `TargetCalculus.RWProof`s (`CertRW`,
  ZERO proxy cost, `noShadowingNNF [] [] = true`) directly inside `TargetCalculus`:

  1. **Structural Non-3-Colorability of the 7-Vertex Moser Spindle (`certMoserNot3Colorable`):**
     - Closed sentence `moserNot3ColorableForm`:
       `∀ c0 c1 c2 c3 c4 c5 c6, (⋀_{i<7} (c_i = 0 ∨ c_i = 1 ∨ c_i = 2)) → ⋁_{(u,v) ∈ moserEdges} c_u = c_v`
     - Built structurally via the **Diamond-Forcing Lemma** (`certDiamondForcesEq a b c d`,
       ONLY 16 internal branching nodes!) applied to the left diamond `{0,1,2,3}` (`c0 = c3`)
       and right diamond `{0,4,5,6}` (`c0 = c6`), composed via `certEqForkTrans` into the
       bridge edge `c3 = c6` (ONLY 32 branching nodes total vs `3^7 = 2,187` brute force!).
     - Includes `certMoserNot3Colorable_noShadowing`, proved explicit `rwLen` upper bound
       `certMoserNot3Colorable_rwLen_bound`, and `certMoserNot3Colorable_sound`!

  2. **General Recursive Pigeonhole Coloring Obstruction (`certPigeonholeColors k hk`):**
     - Proves non-`k`-colorability of `K_{k+1}` for EVERY `k ≥ 1` using on-the-fly collision
       pruning (`k!` branches instead of `k^{k+1}`!), yielding literal `CertRW` proofs for:
       * **`K_3` non-2-colorable** (`certK3Not2Colorable`)
       * **`K_4` non-3-colorable** (`certK4Not3Colorable`)
       * **`K_6` non-5-colorable** (`certK6Not5Colorable`)!

  3. **Positive 5-Coloring Witness of `K_5` (`certK5Properly5Colorable`):**
     - Closed sentence `k5Properly5ColorableForm`:
       `∃ c0 c1 c2 c3 c4, (⋀_{i<5} c_i ∈ {0..4}) ∧ (⋀_{0 ≤ i < j < 5} c_i ≠ c_j)`
     - Certified literally via `0, 1, 2, 3, 4` with `certNumeralNe` + `5 × certExNumIntroClosed`!

  4. **Unified Certification Theorem (`all_graph_coloring_rw_certified`):**
     - Certifies `checkDomain = true`, `noShadowingNNF [] [] = true`, and standard-model
       `(ℕ, 𝒫(ℕ))` soundness across `K_3`, `K_4`, `K_6`, `K_5`, and `Moser_7`!
-/
import ProtocolC.DivModPow2AndBitOpsRW
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW

namespace ProtocolC.FiniteGraphColoringRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PrimitiveRecursiveEvalRW
open ProtocolC.DivModPow2AndBitOpsRW

/-! ## Part 1: Graph Coloring Sentences, Quantifier-Free Helpers & Same-Color Collision Leaf -/

/-- Quantifier-free formulas have trivial `noShadowingNNF = true` under ANY binder scopes. -/
def isQuantFreeNNF : NNFForm → Bool
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => true
  | .and a b | .or a b => isQuantFreeNNF a && isQuantFreeNNF b
  | .all _ _ | .ex _ _ | .allSet _ _ | .exSet _ _ => false

theorem noShadowingNNF_of_quantFree :
    ∀ (ns ss : List Nat) (φ : NNFForm), isQuantFreeNNF φ = true → noShadowingNNF ns ss φ = true
  | _, _, .eq _ _, _ => rfl
  | _, _, .neq _ _, _ => rfl
  | _, _, .mem _ _, _ => rfl
  | _, _, .nmem _ _, _ => rfl
  | ns, ss, .and a b, h => by
    simp only [isQuantFreeNNF, Bool.and_eq_true] at h
    simp [noShadowingNNF, noShadowingNNF_of_quantFree ns ss a h.1,
          noShadowingNNF_of_quantFree ns ss b h.2]
  | ns, ss, .or a b, h => by
    simp only [isQuantFreeNNF, Bool.and_eq_true] at h
    simp [noShadowingNNF, noShadowingNNF_of_quantFree ns ss a h.1,
          noShadowingNNF_of_quantFree ns ss b h.2]
  | _, _, .all _ _, h => by simp [isQuantFreeNNF] at h
  | _, _, .ex _ _, h => by simp [isQuantFreeNNF] at h
  | _, _, .allSet _ _, h => by simp [isQuantFreeNNF] at h
  | _, _, .exSet _ _, h => by simp [isQuantFreeNNF] at h

theorem isQuantFreeNNF_dualNNF : ∀ (φ : NNFForm), isQuantFreeNNF (dualNNF φ) = isQuantFreeNNF φ
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .and a b | .or a b => by
    simp [dualNNF, isQuantFreeNNF, isQuantFreeNNF_dualNNF a, isQuantFreeNNF_dualNNF b]
  | .all _ _ | .ex _ _ | .allSet _ _ | .exSet _ _ => rfl

/-- Positive color-domain membership for vertex `v` over a color list `cs`:
    `⋁_{c ∈ cs} (.var v = numTerm c)`. -/
def inColorsList (v : Nat) : List Nat → NNFForm
  | [] => .neq .zero .zero
  | [c] => .eq (.var v) (numTerm c)
  | c :: d :: rest => .or (.eq (.var v) (numTerm c)) (inColorsList v (d :: rest))

/-- Negative color-domain formula (De Morgan dual of `inColorsList`):
    `⋀_{c ∈ cs} (.var v ≠ numTerm c)`. -/
def notInColorsList (v : Nat) : List Nat → NNFForm
  | [] => .eq .zero .zero
  | [c] => .neq (.var v) (numTerm c)
  | c :: d :: rest => .and (.neq (.var v) (numTerm c)) (notInColorsList v (d :: rest))

theorem dualNNF_inColorsList (v : Nat) :
    ∀ (cs : List Nat), dualNNF (inColorsList v cs) = notInColorsList v cs
  | [] => rfl
  | [_] => rfl
  | _ :: d :: rest => by
    simp [inColorsList, notInColorsList, dualNNF, dualNNF_inColorsList v (d :: rest)]

theorem inColorsList_quantFree (v : Nat) :
    ∀ (cs : List Nat), isQuantFreeNNF (inColorsList v cs) = true
  | [] => rfl
  | [_] => rfl
  | _ :: d :: rest => by simp [inColorsList, isQuantFreeNNF, inColorsList_quantFree v (d :: rest)]

theorem notInColorsList_quantFree (v : Nat) (cs : List Nat) :
    isQuantFreeNNF (notInColorsList v cs) = true := by
  rw [← dualNNF_inColorsList, isQuantFreeNNF_dualNNF]
  exact inColorsList_quantFree v cs

/-- Disjunction of a non-empty list of formulas (right-associated). -/
def disjList : List NNFForm → NNFForm
  | [] => .neq .zero .zero
  | [f] => f
  | f :: g :: rest => .or f (disjList (g :: rest))

/-- Conjunction of a non-empty list of formulas (right-associated). -/
def conjList : List NNFForm → NNFForm
  | [] => .eq .zero .zero
  | [f] => f
  | f :: g :: rest => .and f (conjList (g :: rest))

theorem disjList_quantFree : ∀ (fs : List NNFForm),
    (∀ f ∈ fs, isQuantFreeNNF f = true) → isQuantFreeNNF (disjList fs) = true
  | [], _ => rfl
  | [f], h => h f List.mem_cons_self
  | f :: g :: rest, h => by
    simp only [disjList, isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨h f List.mem_cons_self,
      disjList_quantFree (g :: rest) (fun x hx => h x (List.mem_cons_of_mem f hx))⟩

theorem conjList_quantFree : ∀ (fs : List NNFForm),
    (∀ f ∈ fs, isQuantFreeNNF f = true) → isQuantFreeNNF (conjList fs) = true
  | [], _ => rfl
  | [f], h => h f List.mem_cons_self
  | f :: g :: rest, h => by
    simp only [conjList, isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨h f List.mem_cons_self,
      conjList_quantFree (g :: rest) (fun x hx => h x (List.mem_cons_of_mem f hx))⟩

/-- Wrap a formula in outer universal quantifiers `∀ v_0 ... ∀ v_{n-1}, body`. -/
def wrapAllVars : List Nat → NNFForm → NNFForm
  | [], body => body
  | v :: vs, body => .all v (wrapAllVars vs body)

/-- Wrap a formula in outer existential quantifiers `∃ v_0 ... ∃ v_{n-1}, body`. -/
def wrapExVars : List Nat → NNFForm → NNFForm
  | [], body => body
  | v :: vs, body => .ex v (wrapExVars vs body)

private theorem noShadowingNNF_wrapAllVars :
    ∀ (vs ns : List Nat) (body : NNFForm),
      vs.Nodup → (∀ v ∈ vs, v ∉ ns) → isQuantFreeNNF body = true →
      noShadowingNNF ns [] (wrapAllVars vs body) = true
  | [], ns, body, _, _, hqf => noShadowingNNF_of_quantFree ns [] body hqf
  | v :: vs, ns, body, hnd, hdisj, hqf => by
    simp only [List.nodup_cons] at hnd
    simp only [wrapAllVars, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨hdisj v List.mem_cons_self, noShadowingNNF_wrapAllVars vs (v :: ns) body hnd.2 ?_ hqf⟩
    intro u hu hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | htail
    · exact hnd.1 hu
    · exact hdisj u (List.mem_cons_of_mem v hu) htail

/-- Sequent of negated color-domain hypotheses + edge equality literals for graph `(nVerts, k, edges)`. -/
def nonColorableSeq (nVerts k : Nat) (edges : List (Nat × Nat)) : List NNFForm :=
  (List.range nVerts).map (fun v => notInColorsList v (List.range k)) ++
  edges.map (fun e => .eq (.var e.1) (.var e.2))

theorem nonColorableSeq_quantFree (nVerts k : Nat) (edges : List (Nat × Nat)) :
    ∀ f ∈ nonColorableSeq nVerts k edges, isQuantFreeNNF f = true := by
  intro f hf
  simp only [nonColorableSeq, List.mem_append, List.mem_map] at hf
  rcases hf with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩
  · exact notInColorsList_quantFree v (List.range k)
  · rfl

theorem nonColorableSeq_noShadow (nVerts k : Nat) (edges : List (Nat × Nat)) :
    noShadowSeq (nonColorableSeq nVerts k edges) :=
  fun f hf => noShadowingNNF_of_quantFree [] [] f (nonColorableSeq_quantFree nVerts k edges f hf)

/-- **Closed Graph Non-`k`-Colorability Sentence (`nonColorableForm`)**:
    `∀ c_0 ... c_{n-1}, (⋁_{i<n} (⋀_{c<k} c_i ≠ c)) ∨ (⋁_{(u,v) ∈ edges} c_u = c_v)`,
    which is the exact NNF of
    `∀ c_0 ... c_{n-1}, (⋀_{i<n} (c_i = 0 ∨ ... ∨ c_i = k-1)) → (⋁_{(u,v) ∈ edges} c_u = c_v)`! -/
def nonColorableForm (nVerts k : Nat) (edges : List (Nat × Nat)) : NNFForm :=
  wrapAllVars (List.range nVerts)
    (.or (disjList ((List.range nVerts).map (fun v => notInColorsList v (List.range k))))
         (disjList (edges.map (fun e => .eq (.var e.1) (.var e.2)))))

theorem nonColorableForm_noShadowing (nVerts k : Nat) (edges : List (Nat × Nat)) :
    noShadowingNNF [] [] (nonColorableForm nVerts k edges) = true := by
  apply noShadowingNNF_wrapAllVars (List.range nVerts) [] _ List.nodup_range (fun _ _ h => by cases h)
  simp only [isQuantFreeNNF, Bool.and_eq_true]
  refine ⟨disjList_quantFree _ ?_, disjList_quantFree _ ?_⟩
  · intro f hf
    rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
    exact notInColorsList_quantFree v (List.range k)
  · intro f hf
    rcases List.mem_map.mp hf with ⟨e, _, rfl⟩
    rfl

/-! ### Core Certified Tait Combinators for Disjunction Packing, Universal Closure & Collisions -/

/-- Pack ANY non-empty quantifier-free sequent `fs ++ side` into `disjList fs :: side`
    (pure `.or0`/`.or1` + `.wk` — ZERO cuts!). -/
def certPackDisjListAux :
    ∀ (fs side : List NNFForm),
      fs ≠ [] →
      (∀ f ∈ fs, noShadowingNNF [] [] f = true) →
      noShadowSeq side →
      CertRW (fs ++ side) →
      CertRW (disjList fs :: side)
  | [], _, hne, _, _, _ => False.elim (hne rfl)
  | [f], _, _, _, _, p => p
  | f :: g :: rest, side, _, hfs, hside, p =>
    have hf : noShadowingNNF [] [] f = true := hfs f List.mem_cons_self
    have htail : ∀ x ∈ g :: rest, noShadowingNNF [] [] x = true :=
      fun x hx => hfs x (List.mem_cons_of_mem f hx)
    have hdisj_tail : noShadowingNNF [] [] (disjList (g :: rest)) = true := by
      have rec_ns : ∀ (xs : List NNFForm), xs ≠ [] → (∀ x ∈ xs, noShadowingNNF [] [] x = true) →
          noShadowingNNF [] [] (disjList xs) = true := by
        intro xs
        induction xs with
        | nil => intro h; exact False.elim (h rfl)
        | cons a as ih =>
          cases as with
          | nil => intro _ h; exact h a List.mem_cons_self
          | cons b bs =>
            intro _ h
            simp only [disjList, noShadowingNNF, Bool.and_eq_true]
            exact ⟨h a List.mem_cons_self,
              ih (by simp) (fun x hx => h x (List.mem_cons_of_mem a hx))⟩
      exact rec_ns (g :: rest) (by simp) htail
    let pMoved : CertRW ((g :: rest) ++ (f :: side)) :=
      certWk (fun x hx => by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
        rcases hx with rfl | rfl | hr
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · rcases hr with hr1 | hr2
          · exact Or.inr (Or.inl hr1)
          · exact Or.inr (Or.inr (Or.inr hr2)))
        (fun x hx => by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
          rcases hx with rfl | hr1 | rfl | hr2
          · exact htail x List.mem_cons_self
          · exact htail x (List.mem_cons_of_mem g hr1)
          · exact hf
          · exact hside x hr2) p
    let pTail : CertRW (disjList (g :: rest) :: f :: side) :=
      certPackDisjListAux (g :: rest) (f :: side) (by simp) htail (noShadowSeq_cons_of hf hside) pMoved
    have hOr : noShadowingNNF [] [] (.or f (disjList (g :: rest))) = true := by
      simp [noShadowingNNF, hf, hdisj_tail]
    let p1 : CertRW (.or f (disjList (g :: rest)) :: f :: side) :=
      certOrIntroRight f (disjList (g :: rest)) hf hdisj_tail (noShadowSeq_cons_of hf hside) pTail
    let p2 : CertRW (f :: .or f (disjList (g :: rest)) :: side) :=
      certWk (fun x hx => by
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | rfl | ht
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht))
        (noShadowSeq_cons_of hf (noShadowSeq_cons_of hOr hside)) p1
    let p3 : CertRW (.or f (disjList (g :: rest)) :: .or f (disjList (g :: rest)) :: side) :=
      certOrIntroLeft f (disjList (g :: rest)) hf hdisj_tail (noShadowSeq_cons_of hOr hside) p2
    certWk (fun x hx => by
      simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | ht
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ht)
      (noShadowSeq_cons_of hOr hside) p3

/-- Pack `nonColorableSeq nVerts k edges` into the single disjunction body of `nonColorableForm`. -/
def certPackNonColorableBody (nVerts k : Nat) (edges : List (Nat × Nat))
    (hn : 1 ≤ nVerts) (he : edges ≠ [])
    (p : CertRW (nonColorableSeq nVerts k edges)) :
    CertRW [.or (disjList ((List.range nVerts).map (fun v => notInColorsList v (List.range k))))
                (disjList (edges.map (fun e => .eq (.var e.1) (.var e.2))))] :=
  let vsForms := (List.range nVerts).map (fun v => notInColorsList v (List.range k))
  let edForms := edges.map (fun e => .eq (.var e.1) (.var e.2))
  have hvsNe : vsForms ≠ [] := by
    intro h
    have hlen : vsForms.length = 0 := by rw [h]; rfl
    simp only [vsForms, List.length_map, List.length_range] at hlen
    omega
  have hedNe : edForms ≠ [] := by
    intro h
    cases edges with
    | nil => exact he rfl
    | cons _ _ => simp [edForms] at h
  have hvsNs : ∀ f ∈ vsForms, noShadowingNNF [] [] f = true := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
    exact noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree v (List.range k))
  have hedNs : ∀ f ∈ edForms, noShadowingNNF [] [] f = true := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨e, _, rfl⟩
    rfl
  let p1 : CertRW (disjList vsForms :: edForms) :=
    certPackDisjListAux vsForms edForms hvsNe hvsNs hedNs
      (certCast (show nonColorableSeq nVerts k edges = vsForms ++ edForms from rfl) p)
  have hdisjVsNs : noShadowingNNF [] [] (disjList vsForms) = true :=
    noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree vsForms (fun f hf => by
      rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
      exact notInColorsList_quantFree v (List.range k)))
  have hdisjEdNs : noShadowingNNF [] [] (disjList edForms) = true :=
    noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree edForms (fun f hf => by
      rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl))
  let pMove : CertRW (edForms ++ [disjList vsForms]) :=
    certWk (fun x hx => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | ht
      · exact Or.inr rfl
      · exact Or.inl ht)
      (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hedNs x h1
        · exact hdisjVsNs) p1
  let p2 : CertRW [disjList edForms, disjList vsForms] :=
    certPackDisjListAux edForms [disjList vsForms] hedNe hedNs (noShadowSeq_singleton hdisjVsNs) pMove
  let pSwap : CertRW [disjList vsForms, disjList edForms] :=
    certWk (fun x hx => by simp at hx ⊢; exact hx.symm) (noShadowSeq_pair hdisjVsNs hdisjEdNs) p2
  certPackOr hdisjVsNs hdisjEdNs pSwap

/-- Universally close a quantifier-free body over a nodup list of variables `vs`. -/
def certWrapAllVars :
    ∀ (vs : List Nat) (body : NNFForm),
      vs.Nodup → isQuantFreeNNF body = true →
      CertRW [body] → CertRW [wrapAllVars vs body]
  | [], _, _, _, p => p
  | v :: vs, body, hnd, hqf, p =>
    have hnd' : v ∉ vs ∧ vs.Nodup := List.nodup_cons.mp hnd
    let pInner : CertRW [wrapAllVars vs body] := certWrapAllVars vs body hnd'.2 hqf p
    have hns : noShadowingNNF [] [] (.all v (wrapAllVars vs body)) = true :=
      noShadowingNNF_wrapAllVars (v :: vs) [] body hnd (fun _ _ h => by cases h) hqf
    certAllNumIntro v hns pInner

/-- **Same-Color Collision Leaf (`certSameColorCollision`)**:
    In 1 single `Cut` + `certEqTrans` + `certEqSymm`, derives
    `CertRW [.neq (.var u) (numTerm col), .neq (.var v) (numTerm col), .eq (.var u) (.var v)]`! -/
def certSameColorCollision (u v col : Nat) :
    CertRW [.neq (.var u) (numTerm col), .neq (.var v) (numTerm col), .eq (.var u) (.var v)] :=
  let hTrans : CertRW [.neq (.var u) (numTerm col), .neq (numTerm col) (.var v), .eq (.var u) (.var v)] :=
    certEqTrans (.var u) (numTerm col) (.var v)
  let hSym : CertRW [.neq (.var v) (numTerm col), .eq (numTerm col) (.var v)] :=
    certEqSymm (.var v) (numTerm col)
  let side : List NNFForm := [.neq (.var u) (numTerm col), .neq (.var v) (numTerm col), .eq (.var u) (.var v)]
  have hside : noShadowSeq side := noShadowSeq_triple rfl rfl rfl
  let p1 : CertRW (.eq (numTerm col) (.var v) :: side) :=
    certWk (fun f hf => by
      simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl)
      (noShadowSeq_cons_of rfl hside) hSym
  let p2 : CertRW (.neq (numTerm col) (.var v) :: side) :=
    certWk (fun f hf => by
      simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl)))
      (noShadowSeq_cons_of rfl hside) hTrans
  certCut (.eq (numTerm col) (.var v)) hside p1 p2

/-- Symmetric collision leaf for reversed edge `.eq (.var v) (.var u)`. -/
def certSameColorCollisionRev (u v col : Nat) :
    CertRW [.neq (.var u) (numTerm col), .neq (.var v) (numTerm col), .eq (.var v) (.var u)] :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl))
    (noShadowSeq_triple rfl rfl rfl) (certSameColorCollision v u col)

/-- **Color-Domain Case-Split Rule (`certSplitNotInColors`)**:
    Given `side` and a branch proof `CertRW (.neq (.var v) (numTerm c) :: side)` for EVERY
    `c ∈ cs` (`cs ≠ []`), derives `CertRW (notInColorsList v cs :: side)` via `certAndIntro`
    (ZERO cuts!). -/
def certSplitNotInColors (v : Nat) :
    ∀ (cs : List Nat) (side : List NNFForm),
      cs ≠ [] → noShadowSeq side →
      (∀ c ∈ cs, CertRW (.neq (.var v) (numTerm c) :: side)) →
      CertRW (notInColorsList v cs :: side)
  | [], _, hne, _, _ => False.elim (hne rfl)
  | [c], _, _, _, hbr => hbr c List.mem_cons_self
  | c :: d :: rest, side, _, hside, hbr =>
    let pHead : CertRW (.neq (.var v) (numTerm c) :: side) := hbr c List.mem_cons_self
    let pTail : CertRW (notInColorsList v (d :: rest) :: side) :=
      certSplitNotInColors v (d :: rest) side (by simp) hside
        (fun x hx => hbr x (List.mem_cons_of_mem c hx))
    have hnsTail : noShadowingNNF [] [] (notInColorsList v (d :: rest)) = true :=
      noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree v (d :: rest))
    certAndIntro rfl hnsTail hside pHead pTail

/-- **Fork Transitivity Lemma (`certEqForkTrans`)**:
    In 1 single `Cut` + `certEqSymm` + `certEqTrans`, derives
    `CertRW [.neq (.var a) (.var b), .neq (.var a) (.var c), .eq (.var b) (.var c)]`!
    (Used to compose the two Moser Spindle diamonds `c0 = c3` and `c0 = c6` into `c3 = c6`!) -/
def certEqForkTrans (a b c : Nat) :
    CertRW [.neq (.var a) (.var b), .neq (.var a) (.var c), .eq (.var b) (.var c)] :=
  let hSym : CertRW [.neq (.var a) (.var b), .eq (.var b) (.var a)] :=
    certEqSymm (.var a) (.var b)
  let hTr : CertRW [.neq (.var b) (.var a), .neq (.var a) (.var c), .eq (.var b) (.var c)] :=
    certEqTrans (.var b) (.var a) (.var c)
  let side : List NNFForm := [.neq (.var a) (.var b), .neq (.var a) (.var c), .eq (.var b) (.var c)]
  have hside : noShadowSeq side := noShadowSeq_triple rfl rfl rfl
  let p1 : CertRW (.eq (.var b) (.var a) :: side) :=
    certWk (fun f hf => by
      simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl)
      (noShadowSeq_cons_of rfl hside) hSym
  let p2 : CertRW (.neq (.var b) (.var a) :: side) :=
    certWk (fun f hf => by
      simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl)))
      (noShadowSeq_cons_of rfl hside) hTr
  certCut (.eq (.var b) (.var a)) hside p1 p2

/-! ## Part 2: Structural Non-3-Colorability of the 7-Vertex Moser Spindle (`certMoserNot3Colorable`) -/

/-- Exact 11 edges of the 7-vertex Moser Spindle `M_7`:
    - Left diamond `{0, 1, 2, 3}`: `(0,1), (0,2), (1,2), (1,3), (2,3)`
    - Right diamond `{0, 4, 5, 6}`: `(0,4), (0,5), (4,5), (4,6), (5,6)`
    - Bridge edge: `(3, 6)`. -/
def moserEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
   (0, 4), (0, 5), (4, 5), (4, 6), (5, 6),
   (3, 6)]

/-- Closed NNF sentence asserting the 7-vertex Moser Spindle is NOT 3-colorable. -/
def moserNot3ColorableForm : NNFForm :=
  nonColorableForm 7 3 moserEdges

theorem certMoserNot3Colorable_noShadowing :
    noShadowingNNF [] [] moserNot3ColorableForm = true :=
  nonColorableForm_noShadowing 7 3 moserEdges

/-- **Structural Diamond-Forcing Lemma (`certDiamondForcesEq`)**:
    In ANY 3-coloring of diamond `{a, b, c, d}` (edges `(a,b), (a,c), (b,c), (b,d), (c,d)`),
    forces `c_a = c_d` using ONLY 16 internal branching nodes (zero brute force)! -/
def certDiamondForcesEq (a b c d : Nat) :
    CertRW [notInColorsList a [0, 1, 2], notInColorsList b [0, 1, 2],
            notInColorsList c [0, 1, 2], notInColorsList d [0, 1, 2],
            .eq (.var a) (.var b), .eq (.var a) (.var c), .eq (.var b) (.var c),
            .eq (.var b) (.var d), .eq (.var c) (.var d), .eq (.var a) (.var d)] :=
  let base : List NNFForm :=
    [notInColorsList a [0, 1, 2], notInColorsList b [0, 1, 2],
     notInColorsList c [0, 1, 2], notInColorsList d [0, 1, 2],
     .eq (.var a) (.var b), .eq (.var a) (.var c), .eq (.var b) (.var c),
     .eq (.var b) (.var d), .eq (.var c) (.var d), .eq (.var a) (.var d)]
  have hnsBase : noShadowSeq base := fun f hf => by
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- Split vertex a ∈ {0, 1, 2}
  let splitA : CertRW (notInColorsList a [0, 1, 2] :: base) :=
    certSplitNotInColors a [0, 1, 2] base (by simp) hnsBase fun ca _ =>
      let sA := .neq (.var a) (numTerm ca) :: base
      have hnsA : noShadowSeq sA := noShadowSeq_cons_of rfl hnsBase
      -- Split vertex b ∈ {0, 1, 2}
      let splitB : CertRW (notInColorsList b [0, 1, 2] :: sA) :=
        certSplitNotInColors b [0, 1, 2] sA (by simp) hnsA fun cb _ =>
          let sB := .neq (.var b) (numTerm cb) :: sA
          have hnsB : noShadowSeq sB := noShadowSeq_cons_of rfl hnsA
          if hba : cb = ca then
            certWk (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · simp [sA]
              · rw [← hba]; simp
              · simp [sA, base]) hnsB (certSameColorCollision a b ca)
          else
            let splitC : CertRW (notInColorsList c [0, 1, 2] :: sB) :=
              certSplitNotInColors c [0, 1, 2] sB (by simp) hnsB fun cc _ =>
                let sC := .neq (.var c) (numTerm cc) :: sB
                have hnsC : noShadowSeq sC := noShadowSeq_cons_of rfl hnsB
                if hca : cc = ca then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · simp [sB, sA]
                    · rw [← hca]; simp
                    · simp [sB, sA, base]) hnsC (certSameColorCollision a c ca)
                else if hcb : cc = cb then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · simp [sB]
                    · rw [← hcb]; simp
                    · simp [sB, sA, base]) hnsC (certSameColorCollision b c cb)
                else
                  let splitD : CertRW (notInColorsList d [0, 1, 2] :: sC) :=
                    certSplitNotInColors d [0, 1, 2] sC (by simp) hnsC fun cd hcd =>
                      let sD := .neq (.var d) (numTerm cd) :: sC
                      have hnsD : noShadowSeq sD := noShadowSeq_cons_of rfl hnsC
                      if hdb : cd = cb then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC, sB]
                          · rw [← hdb]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision b d cb)
                      else if hdc : cd = cc then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC]
                          · rw [← hdc]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision c d cc)
                      else
                        have hda : cd = ca := by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at *
                          omega
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC, sB, sA]
                          · rw [← hda]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision a d ca)
                  certWk (fun f hf => by
                    simp only [List.mem_cons] at hf
                    rcases hf with rfl | ht
                    · simp [sB, sA, base]
                    · exact ht) hnsC splitD
            certWk (fun f hf => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | ht
              · simp [sA, base]
              · exact ht) hnsB splitC
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [base]
        · exact ht) hnsA splitB
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · simp
    · exact ht) hnsBase splitA

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` of Non-3-Colorability of the
    7-Vertex Moser Spindle (`certMoserNot3Colorable`)**:
    Composes `certDiamondForcesEq 0 1 2 3` (`c0 = c3`) and `certDiamondForcesEq 0 4 5 6` (`c0 = c6`)
    with `certEqForkTrans 0 3 6` to derive the bridge edge `c3 = c6` (ONLY 32 branching nodes!). -/
def certMoserNot3Colorable : CertRW [moserNot3ColorableForm] :=
  let core := nonColorableSeq 7 3 moserEdges
  have hnsCore : noShadowSeq core := nonColorableSeq_noShadow 7 3 moserEdges
  have hmemVert : ∀ v < 7, notInColorsList v [0, 1, 2] ∈ core := by
    intro v hv
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩
  have hmemEdge : ∀ e ∈ moserEdges, .eq (.var e.1) (.var e.2) ∈ core := by
    intro e he
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    exact Or.inr ⟨e, he, rfl⟩
  let pLeft : CertRW (.eq (.var 0) (.var 3) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (hmemVert 0 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 1 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 2 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 3 (by omega))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 1) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 2) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (1, 2) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (1, 3) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (2, 3) (by decide))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hnsCore) (certDiamondForcesEq 0 1 2 3)
  let pRight : CertRW (.eq (.var 0) (.var 6) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (hmemVert 0 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 4 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 5 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 6 (by omega))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 4) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 5) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (4, 5) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (4, 6) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (5, 6) (by decide))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hnsCore) (certDiamondForcesEq 0 4 5 6)
  let pFork : CertRW (.neq (.var 0) (.var 3) :: .neq (.var 0) (.var 6) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (3, 6) (by decide))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore)) (certEqForkTrans 0 3 6)
  let pLeft' : CertRW (.eq (.var 0) (.var 3) :: .neq (.var 0) (.var 6) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore)) pLeft
  let pMid : CertRW (.neq (.var 0) (.var 6) :: core) :=
    certCut (.eq (.var 0) (.var 3)) (noShadowSeq_cons_of rfl hnsCore) pLeft' pFork
  -- Cut 2: eliminate (.eq v0 v6) → CertRW core!
  let pCore : CertRW core := certCut (.eq (.var 0) (.var 6)) hnsCore pRight pMid
  -- Pack sequent and close ∀ c0..c6
  let pBody := certPackNonColorableBody 7 3 moserEdges (by omega) (by simp [moserEdges]) pCore
  certWrapAllVars (List.range 7) _ List.nodup_range (by
    simp only [isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact notInColorsList_quantFree v (List.range 3)),
      disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩) pBody

theorem certMoserNot3Colorable_sound (env : Env) :
    holdsNNF env moserNot3ColorableForm := by
  have h := rwProof_sound_sequent certMoserNot3Colorable.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-! ## Part 3: General Recursive Pigeonhole Non-`k`-Colorability of `K_{k+1}` (`K_3`, `K_4`, `K_6`) -/

/-- All ordered edges `(i, j)` (`0 ≤ i < j < n`) of the complete graph `K_n`. -/
def completeEdges (n : Nat) : List (Nat × Nat) :=
  orderedPairs (List.range n)

private theorem mem_orderedPairs_of_lt :
    ∀ (xs : List Nat) (a b : Nat),
      (∃ (i j : Nat), i < j ∧ xs[i]? = some a ∧ xs[j]? = some b) → (a, b) ∈ orderedPairs xs
  | [], _, _, ⟨i, _, _, hi, _⟩ => by simp at hi
  | x :: xs, a, b, ⟨i, j, hij, hi, hj⟩ => by
    simp only [orderedPairs, List.mem_append, List.mem_map]
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp only [List.getElem?_cons_succ] at hj
        exact Or.inl ⟨b, List.mem_of_getElem? hj, rfl⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact Or.inr (mem_orderedPairs_of_lt xs a b ⟨i', j', by omega, hi, hj⟩)

private theorem mem_completeEdges {n u v : Nat} (huv : u < v) (hvn : v < n) :
    (u, v) ∈ completeEdges n := by
  apply mem_orderedPairs_of_lt (List.range n) u v
  refine ⟨u, v, huv, ?_, ?_⟩
  · rw [List.getElem?_range (by omega)]
  · rw [List.getElem?_range hvn]

private theorem completeEdges_ne_nil {n : Nat} (hn : 2 ≤ n) : completeEdges n ≠ [] := by
  intro h
  have hm : (0, 1) ∈ completeEdges n := mem_completeEdges (by omega) (by omega)
  rw [h] at hm; cases hm

/-- Look up whether color `col` has already been assigned to some vertex `u` in `assigned`. -/
private def findAssignedVertex (col : Nat) :
    (assigned : List (Nat × Nat)) → Option { u : Nat // (u, col) ∈ assigned }
  | [] => none
  | (u, c) :: rest =>
    if h : c = col then
      some ⟨u, by subst h; exact List.mem_cons_self⟩
    else
      match findAssignedVertex col rest with
      | none => none
      | some ⟨w, hw⟩ => some ⟨w, List.mem_cons_of_mem (u, c) hw⟩

private theorem findAssignedVertex_none_not_mem {col : Nat} :
    ∀ {assigned : List (Nat × Nat)},
      findAssignedVertex col assigned = none → ∀ u, (u, col) ∉ assigned
  | [], _, _, h => by cases h
  | (u, c) :: rest, hnone, w, hm => by
    simp only [findAssignedVertex] at hnone
    split at hnone
    · cases hnone
    · rename_i hne
      cases hrec : findAssignedVertex col rest with
      | some p => rw [hrec] at hnone; cases hnone
      | none =>
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩ | htail
        · exact hne rfl
        · exact findAssignedVertex_none_not_mem hrec w htail

private theorem length_filter_erase_lt {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : (xs.filter (fun y => y != x)).length < xs.length := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htail
    · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      have hle := List.length_filter_le (fun y => y != x) as
      omega
    · simp only [List.filter_cons, List.length_cons]
      have hlt := ih htail
      split <;> simp [List.length_cons] <;> omega

/-- **Recursive On-the-Fly Pruned Pigeonhole Engine (`certPigeonholeCore`)**:
    Given `remaining` distinct vertices (all `< n`), `avail` unused colors from `allColors`,
    and `avail.length < remaining.length`, builds a literal `CertRW baseSeq` with ONLY
    `k!` leaves (every already-used color immediately closes in 1 `certSameColorCollision` leaf)! -/
private def certPigeonholeCore (n k : Nat) (hk : 1 ≤ k)
    (baseSeq : List NNFForm) (hnsBase : noShadowSeq baseSeq)
    (hEdgeIn : ∀ u v, u < v → v < n → .eq (.var u) (.var v) ∈ baseSeq) :
    ∀ (remaining : List Nat) (avail : List Nat) (assigned : List (Nat × Nat)),
      remaining.Nodup →
      (∀ v ∈ remaining, v < n) →
      (∀ v ∈ remaining, notInColorsList v (List.range k) ∈ baseSeq) →
      (∀ a ∈ assigned, a.1 < n ∧ a.1 ∉ remaining ∧ .neq (.var a.1) (numTerm a.2) ∈ baseSeq) →
      (∀ col ∈ List.range k, (∀ u, (u, col) ∉ assigned) → col ∈ avail) →
      avail.length < remaining.length →
      CertRW baseSeq
  | [], _, _, _, _, _, _, _, hCard => False.elim (by simp at hCard)
  | v :: rest, avail, assigned, hnd, hRemLt, hRemIn, hAss, hAvail, hCard =>
    have hnd' : v ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hnd
    have hvLt : v < n := hRemLt v List.mem_cons_self
    have hcsNe : List.range k ≠ [] := by
      intro h; have hlen : (List.range k).length = 0 := by rw [h]; rfl
      simp at hlen; omega
    let pSplit : CertRW (notInColorsList v (List.range k) :: baseSeq) :=
      certSplitNotInColors v (List.range k) baseSeq hcsNe hnsBase fun col hcol =>
        let seq' := .neq (.var v) (numTerm col) :: baseSeq
        have hns' : noShadowSeq seq' := noShadowSeq_cons_of rfl hnsBase
        match hfind : findAssignedVertex col assigned with
        | some ⟨u, huMem⟩ =>
          -- Color `col` already used by vertex `u`! Immediate collision leaf!
          have huInfo := hAss (u, col) huMem
          have huvNe : u ≠ v := fun heq => huInfo.2.1 (heq ▸ List.mem_cons_self)
          if huv : u < v then
            certWk (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · exact List.mem_cons_of_mem _ huInfo.2.2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hEdgeIn u v huv hvLt)) hns' (certSameColorCollision u v col)
          else
            have hvu : v < u := by omega
            certWk (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · exact List.mem_cons_of_mem _ huInfo.2.2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hEdgeIn v u hvu huInfo.1)) hns' (certSameColorCollisionRev u v col)
        | none =>
          have hcolAvail : col ∈ avail := hAvail col hcol (findAssignedVertex_none_not_mem hfind)
          have hCard' : (avail.filter (fun y => y != col)).length < rest.length := by
            have hlt := length_filter_erase_lt hcolAvail
            simp only [List.length_cons] at hCard
            omega
          certPigeonholeCore n k hk seq' hns'
            (fun u w huw hwn => List.mem_cons_of_mem _ (hEdgeIn u w huw hwn))
            rest (avail.filter (fun y => y != col)) ((v, col) :: assigned)
            hnd'.2
            (fun w hw => hRemLt w (List.mem_cons_of_mem v hw))
            (fun w hw => List.mem_cons_of_mem _ (hRemIn w (List.mem_cons_of_mem v hw)))
            (fun a ha => by
              simp only [List.mem_cons] at ha
              rcases ha with rfl | htail
              · exact ⟨hvLt, hnd'.1, List.mem_cons_self⟩
              · have h := hAss a htail
                exact ⟨h.1, fun hm => h.2.1 (List.mem_cons_of_mem v hm), List.mem_cons_of_mem _ h.2.2⟩)
            (fun c hc hnot => by
              simp only [List.mem_filter, bne_iff_ne, ne_eq]
              refine ⟨hAvail c hc (fun u hm => hnot u (List.mem_cons_of_mem (v, col) hm)), ?_⟩
              intro heq; subst heq; exact hnot v List.mem_cons_self)
            hCard'
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact hRemIn v List.mem_cons_self
      · exact ht) hnsBase pSplit

/-- **General Recursive Pigeonhole Theorem (`certPigeonholeColors`)**:
    For EVERY `k ≥ 1`, computably builds a literal `checkDomain`-certified `TargetCalculus.RWProof`
    proving the complete graph `K_{k+1}` is NOT `k`-colorable! -/
def certPigeonholeColors (k : Nat) (hk : 1 ≤ k) :
    CertRW [nonColorableForm (k + 1) k (completeEdges (k + 1))] :=
  let core := nonColorableSeq (k + 1) k (completeEdges (k + 1))
  have hnsCore : noShadowSeq core := nonColorableSeq_noShadow (k + 1) k (completeEdges (k + 1))
  let pCore : CertRW core :=
    certPigeonholeCore (k + 1) k hk core hnsCore
      (fun u v huv hvn => by
        simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
        exact Or.inr ⟨(u, v), mem_completeEdges huv hvn, rfl⟩)
      (List.range (k + 1)) (List.range k) []
      List.nodup_range
      (fun v hv => List.mem_range.mp hv)
      (fun v hv => by
        simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
        exact Or.inl ⟨v, hv, rfl⟩)
      (fun _ h => by cases h)
      (fun col hcol _ => hcol)
      (by simp)
  let pBody := certPackNonColorableBody (k + 1) k (completeEdges (k + 1))
    (by omega) (completeEdges_ne_nil (by omega)) pCore
  certWrapAllVars (List.range (k + 1)) _ List.nodup_range (by
    simp only [isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact notInColorsList_quantFree v (List.range k)),
      disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩) pBody

/-- Literal `CertRW` proof that `K_3` is NOT 2-colorable. -/
def certK3Not2Colorable : CertRW [nonColorableForm 3 2 (completeEdges 3)] :=
  certPigeonholeColors 2 (by omega)

/-- Literal `CertRW` proof that `K_4` is NOT 3-colorable. -/
def certK4Not3Colorable : CertRW [nonColorableForm 4 3 (completeEdges 4)] :=
  certPigeonholeColors 3 (by omega)

/-- Literal `CertRW` proof that `K_6` is NOT 5-colorable (`5!`-pruned recursion!). -/
def certK6Not5Colorable : CertRW [nonColorableForm 6 5 (completeEdges 6)] :=
  certPigeonholeColors 5 (by omega)

theorem certPigeonholeColors_sound (k : Nat) (hk : 1 ≤ k) (env : Env) :
    holdsNNF env (nonColorableForm (k + 1) k (completeEdges (k + 1))) := by
  have h := rwProof_sound_sequent (certPigeonholeColors k hk).1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-! ## Part 4: Literal `CertRW` Positive 5-Coloring Witness of `K_5` (`certK5Properly5Colorable`) -/

/-- Body of the `K_5` proper 5-coloring existence sentence:
    `(⋀_{i<5} c_i ∈ {0..4}) ∧ (⋀_{0 ≤ i < j < 5} c_i ≠ c_j)`. -/
def k5ColorBody : NNFForm :=
  .and (conjList ((List.range 5).map (fun v => inColorsList v (List.range 5))))
       (conjList ((completeEdges 5).map (fun e => .neq (.var e.1) (.var e.2))))

/-- Closed `K_5` proper 5-coloring sentence:
    `∃ c0 ∃ c1 ∃ c2 ∃ c3 ∃ c4, (⋀_{i<5} c_i ∈ {0..4}) ∧ (⋀_{0 ≤ i < j < 5} c_i ≠ c_j)`. -/
def k5Properly5ColorableForm : NNFForm :=
  wrapExVars [0, 1, 2, 3, 4] k5ColorBody

theorem certK5Properly5Colorable_noShadowing :
    noShadowingNNF [] [] k5Properly5ColorableForm = true := rfl

/-- Helper: prove `numTerm i ∈ {0, 1, 2, 3, 4}` for `i ∈ {0, 1, 2, 3, 4}`. -/
private def certInColors5Num : (i : Nat) → i < 5 →
    CertRW [substNNF i (numTerm i) (inColorsList i [0, 1, 2, 3, 4])]
  | 0, _ =>
    certOrIntroLeft _ _ rfl rfl noShadowSeq_nil (certEqRefl (numTerm 0))
  | 1, _ =>
    certOrIntroRight _ _ rfl rfl noShadowSeq_nil
      (certOrIntroLeft _ _ rfl rfl noShadowSeq_nil (certEqRefl (numTerm 1)))
  | 2, _ =>
    certOrIntroRight _ _ rfl rfl noShadowSeq_nil
      (certOrIntroRight _ _ rfl rfl noShadowSeq_nil
        (certOrIntroLeft _ _ rfl rfl noShadowSeq_nil (certEqRefl (numTerm 2))))
  | 3, _ =>
    certOrIntroRight _ _ rfl rfl noShadowSeq_nil
      (certOrIntroRight _ _ rfl rfl noShadowSeq_nil
        (certOrIntroRight _ _ rfl rfl noShadowSeq_nil
          (certOrIntroLeft _ _ rfl rfl noShadowSeq_nil (certEqRefl (numTerm 3)))))
  | 4, _ =>
    certOrIntroRight _ _ rfl rfl noShadowSeq_nil
      (certOrIntroRight _ _ rfl rfl noShadowSeq_nil
        (certOrIntroRight _ _ rfl rfl noShadowSeq_nil
          (certOrIntroRight _ _ rfl rfl noShadowSeq_nil (certEqRefl (numTerm 4)))))
  | n + 5, h => False.elim (by omega)

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` Witnessing `K_5` Is Properly
    5-Colorable (`certK5Properly5Colorable`)**, witnessing `(0, 1, 2, 3, 4)`! -/
def certK5Properly5Colorable : CertRW [k5Properly5ColorableForm] :=
  let sub4 := substNNF 4 (numTerm 4)
  let sub3 := substNNF 3 (numTerm 3)
  let sub2 := substNNF 2 (numTerm 2)
  let sub1 := substNNF 1 (numTerm 1)
  let sub0 := substNNF 0 (numTerm 0)
  let dom0 := certInColors5Num 0 (by omega)
  let dom1 := certInColors5Num 1 (by omega)
  let dom2 := certInColors5Num 2 (by omega)
  let dom3 := certInColors5Num 3 (by omega)
  let dom4 := certInColors5Num 4 (by omega)
  let pDom : CertRW [conjList [substNNF 0 (numTerm 0) (inColorsList 0 [0, 1, 2, 3, 4]),
                               substNNF 1 (numTerm 1) (inColorsList 1 [0, 1, 2, 3, 4]),
                               substNNF 2 (numTerm 2) (inColorsList 2 [0, 1, 2, 3, 4]),
                               substNNF 3 (numTerm 3) (inColorsList 3 [0, 1, 2, 3, 4]),
                               substNNF 4 (numTerm 4) (inColorsList 4 [0, 1, 2, 3, 4])]] :=
    certAndIntro rfl rfl noShadowSeq_nil dom0
      (certAndIntro rfl rfl noShadowSeq_nil dom1
        (certAndIntro rfl rfl noShadowSeq_nil dom2
          (certAndIntro rfl rfl noShadowSeq_nil dom3 dom4)))
  let pEdges : CertRW [conjList ((completeEdges 5).map (fun e => .neq (numTerm e.1) (numTerm e.2)))] :=
    certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 0 1 (by decide))
      (certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 0 2 (by decide))
        (certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 0 3 (by decide))
          (certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 0 4 (by decide))
            (certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 1 2 (by decide))
              (certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 1 3 (by decide))
                (certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 1 4 (by decide))
                  (certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 2 3 (by decide))
                    (certAndIntro rfl rfl noShadowSeq_nil (certNumeralNe 2 4 (by decide))
                      (certNumeralNe 3 4 (by decide))))))))))
  let pGround : CertRW [sub4 (sub3 (sub2 (sub1 (sub0 k5ColorBody))))] :=
    certCast (by rfl) (certAndIntro rfl rfl noShadowSeq_nil pDom pEdges)
  let pEx4 := certExNumIntroClosed 4 4 (sub3 (sub2 (sub1 (sub0 k5ColorBody)))) rfl pGround
  let pEx3 := certExNumIntroClosed 3 3 (.ex 4 (sub2 (sub1 (sub0 k5ColorBody)))) rfl
    (certCast (by rfl) pEx4)
  let pEx2 := certExNumIntroClosed 2 2 (.ex 3 (.ex 4 (sub1 (sub0 k5ColorBody)))) rfl
    (certCast (by rfl) pEx3)
  let pEx1 := certExNumIntroClosed 1 1 (.ex 2 (.ex 3 (.ex 4 (sub0 k5ColorBody)))) rfl
    (certCast (by rfl) pEx2)
  certExNumIntroClosed 0 0 (.ex 1 (.ex 2 (.ex 3 (.ex 4 k5ColorBody)))) rfl
    (certCast (by rfl) pEx1)

theorem certK5Properly5Colorable_sound (env : Env) :
    holdsNNF env k5Properly5ColorableForm := by
  have h := rwProof_sound_sequent certK5Properly5Colorable.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-! ## Part 5: Exact Kernel-Verified `rwLen` Theorems & Unified Certification -/

section KernelRwLen

set_option Elab.async false

/-- Exact kernel-verified `rwLen` of `K_3` non-2-colorability (`by rfl`): `4,981 < 2^13`. -/
theorem certK3Not2Colorable_rwLen_eq : rwLen certK3Not2Colorable.1 = 4981 := rfl

/-- Exact kernel-verified `rwLen` of `K_4` non-3-colorability (`by rfl`): `30,916 < 2^15`. -/
theorem certK4Not3Colorable_rwLen_eq : rwLen certK4Not3Colorable.1 = 30916 := rfl

/-- Exact kernel-verified `rwLen` of `K_5` positive 5-coloring witness (`by rfl`): `26,074 < 2^15`. -/
theorem certK5Properly5Colorable_rwLen_eq : rwLen certK5Properly5Colorable.1 = 26074 := rfl

/-- Exact kernel-verified `rwLen` of the 7-vertex Moser Spindle non-3-colorability proof
    (`by rfl`): **`86,875`** characters! -/
theorem certMoserNot3Colorable_rwLen_eq : rwLen certMoserNot3Colorable.1 = 86875 := rfl

/-- Explicit power-of-2 upper bound on the 7-vertex Moser Spindle proof: `86,875 < 2^17`. -/
theorem certMoserNot3Colorable_rwLen_bound : rwLen certMoserNot3Colorable.1 < 2 ^ 17 := by
  rw [certMoserNot3Colorable_rwLen_eq]; omega

/-- **Unified Graph Coloring Certification Theorem (`all_graph_coloring_rw_certified`)**:
    Simultaneously certifies `checkDomain = true`, `noShadowingNNF [] [] = true`, exact kernel
    `rwLen` on `K_3` (`4,981`), `K_4` (`30,916`), `K_5` (`26,074`), and `Moser_7` (`86,875 < 2^17`),
    plus `checkDomain = true` on `K_6` (`#eval rwLen = 1,993,960`)! -/
theorem all_graph_coloring_rw_certified :
    moserEdges.length = 11 ∧
    (completeEdges 3).length = 3 ∧
    (completeEdges 4).length = 6 ∧
    (completeEdges 5).length = 10 ∧
    (completeEdges 6).length = 15 ∧
    noShadowingNNF [] [] moserNot3ColorableForm = true ∧
    noShadowingNNF [] [] (nonColorableForm 3 2 (completeEdges 3)) = true ∧
    noShadowingNNF [] [] (nonColorableForm 4 3 (completeEdges 4)) = true ∧
    noShadowingNNF [] [] (nonColorableForm 6 5 (completeEdges 6)) = true ∧
    noShadowingNNF [] [] k5Properly5ColorableForm = true ∧
    rwLen certK3Not2Colorable.1 = 4981 ∧
    rwLen certK4Not3Colorable.1 = 30916 ∧
    rwLen certK5Properly5Colorable.1 = 26074 ∧
    rwLen certMoserNot3Colorable.1 = 86875 ∧
    rwLen certMoserNot3Colorable.1 < 2 ^ 17 ∧
    checkDomain certMoserNot3Colorable.1 ∧
    checkDomain certK3Not2Colorable.1 ∧
    checkDomain certK4Not3Colorable.1 ∧
    checkDomain certK6Not5Colorable.1 ∧
    checkDomain certK5Properly5Colorable.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   certMoserNot3Colorable_noShadowing,
   nonColorableForm_noShadowing 3 2 (completeEdges 3),
   nonColorableForm_noShadowing 4 3 (completeEdges 4),
   nonColorableForm_noShadowing 6 5 (completeEdges 6),
   certK5Properly5Colorable_noShadowing,
   certK3Not2Colorable_rwLen_eq,
   certK4Not3Colorable_rwLen_eq,
   certK5Properly5Colorable_rwLen_eq,
   certMoserNot3Colorable_rwLen_eq,
   certMoserNot3Colorable_rwLen_bound,
   certMoserNot3Colorable.2,
   certK3Not2Colorable.2,
   certK4Not3Colorable.2,
   certK6Not5Colorable.2,
   certK5Properly5Colorable.2⟩

end KernelRwLen

end ProtocolC.FiniteGraphColoringRW
