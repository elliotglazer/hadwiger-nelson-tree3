import ProtocolC.A1Decoder
import ProtocolC.TargetIFormula

/-!
# Protocol C — Semantic Glue (`TargetCalculus.I_sat_arith ↔ A1Decoder.I_sat`)

Proves the exact logical equivalence between:
* `ProtocolC.TargetCalculus.I_sat_arith u` (`PC-2`, extracted from the exact
  pinned 12,934-char / 22,991-char AST `exists_u_I_form`), and
* `ProtocolC.A1Decoder.I_sat u` (`PC-1`, decoded into a finite 6-chromatic
  unit-distance graph in `(ℝ_alg)²` with degree and primitive minimal-polynomial
  height bounds `< u`).

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace ProtocolC.SemanticGlue

/-- Gödel remainder coding equivalence (`(index + 1) * stride + 1` vs `1 + (index + 1) * stride`). -/
theorem betaRel_iff_beta (index val num stride : Nat) :
    ProtocolC.TargetCalculus.betaRel index val num stride ↔
    ProtocolC.A1Decoder.beta index val num stride := by
  unfold ProtocolC.TargetCalculus.betaRel ProtocolC.A1Decoder.beta
  rw [Nat.add_comm 1 ((index + 1) * stride)]

/-- Power-table predicate equivalence between `PC-2` and `PC-1`. -/
theorem powerTable_iff (u last base num stride : Nat) :
    ProtocolC.TargetCalculus.powerTable u last base num stride ↔
    ProtocolC.A1Decoder.powerTable u last base num stride := by
  unfold ProtocolC.TargetCalculus.powerTable ProtocolC.A1Decoder.powerTable
  simp only [betaRel_iff_beta]

/-- Coordinate-record predicate equivalence (anchor, Horner init, recurrence, and sign change). -/
theorem coordOk_iff (u m h q table step i : Nat) :
    ProtocolC.TargetCalculus.coordOk u m h q table step i ↔
    (∃ a < u, ProtocolC.A1Decoder.beta (ProtocolC.A1Decoder.addr m i 0 0) a table step ∧
      ∀ side < 2,
        ProtocolC.A1Decoder.hornerInit m table step i side ∧
        ProtocolC.A1Decoder.hornerRec u m h q table step i a side ∧
        ProtocolC.A1Decoder.hornerSign u m table step i side) := by
  unfold ProtocolC.TargetCalculus.coordOk ProtocolC.TargetCalculus.hornerRecRel
    ProtocolC.A1Decoder.hornerInit ProtocolC.A1Decoder.hornerRec ProtocolC.A1Decoder.hornerSign
  simp only [ProtocolC.TargetCalculus.cellAddr, ProtocolC.A1Decoder.addr, Nat.add_zero, betaRel_iff_beta]

/-- Base-5 digit extraction equivalence between `PC-2` and `PC-1`. -/
theorem hasColorDigit_iff_digitSpec (u cp cs word col idx : Nat) :
    ProtocolC.TargetCalculus.hasColorDigit u cp cs word col idx ↔
    ProtocolC.A1Decoder.digitSpec u 5 cp cs word col idx := by
  unfold ProtocolC.TargetCalculus.hasColorDigit ProtocolC.A1Decoder.digitSpec
  simp only [betaRel_iff_beta]

/-- Monochromatic near-unit-distance pair equivalence between `PC-2` and `PC-1`. -/
theorem monoPairRel_iff_monoSpec (u n m h q table step cp cs word : Nat) :
    ProtocolC.TargetCalculus.monoPairRel u n m h q table step cp cs word ↔
    ProtocolC.A1Decoder.monoSpec u n m h q table step cp cs 5 word := by
  unfold ProtocolC.TargetCalculus.monoPairRel ProtocolC.A1Decoder.monoSpec
    ProtocolC.TargetCalculus.edgeNearbyRel ProtocolC.A1Decoder.nearbySpec
    ProtocolC.TargetCalculus.cellAddr ProtocolC.A1Decoder.addr
  simp only [hasColorDigit_iff_digitSpec, betaRel_iff_beta]

/-- **Exact Semantic Equivalence (`PC-2` ↔ `PC-1`)**:
    For every `u : Nat`, `TargetCalculus.I_sat_arith u ↔ A1Decoder.I_sat u`. -/
theorem I_sat_arith_iff_I_sat (u : Nat) :
    ProtocolC.TargetCalculus.I_sat_arith u ↔ ProtocolC.A1Decoder.I_sat u := by
  unfold ProtocolC.TargetCalculus.I_sat_arith ProtocolC.A1Decoder.I_sat
    ProtocolC.A1Decoder.coordSpec
  simp only [powerTable_iff, coordOk_iff, monoPairRel_iff_monoSpec, betaRel_iff_beta]

end ProtocolC.SemanticGlue
