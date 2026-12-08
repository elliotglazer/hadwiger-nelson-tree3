/-
  Protocol C (`CP-E11-P18-20-LEAN-COMPILE`): Kernel-Certified E11 Phase 18 Pure-PA Leaf Nodes.
  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`).
-/

import ProtocolC.E11Phase18To20KernelFast

namespace ProtocolC.E11Phase18NodesRW

open ProtocolC.TargetCalculus
open ProtocolC.VerifiedReplay
open ProtocolC.NatDedToRWCompiler
open ProtocolC.ReceiptComposition
open ProtocolC.CheckDedNoShadowBridge
open ProtocolC.CertifiedShardCompilation
open ProtocolC.E11Phase18To20KernelFast

set_option maxRecDepth 32768

/-! ### Node `E11_Precond_0` (`3` native lines, premises `[]`) -/
def e11_pre0_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 68904 (.eq (.succ (.var 68904)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre0_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 68904 (.eq (.succ (.var 68904)) (.succ (.var 80500)))))
abbrev e11_pre0_concl : ProtocolC.VerifiedReplay.Formula := e11_pre0_target
def e11_pre0_stats : LineStats := ⟨3, 2, 298821, true⟩
private theorem e11_pre0_analyzeFused : analyzeFused e11_pre0_dag = some (e11_pre0_concl, e11_pre0_stats) := rfl
theorem e11_pre0_analyzeDed : analyzeDed e11_pre0_dag = some (e11_pre0_concl, e11_pre0_stats) :=
  analyzeFused_sound e11_pre0_analyzeFused
theorem e11_pre0_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre0_dag = some e11_pre0_concl :=
  analyzeDed_implies_checkDed e11_pre0_analyzeDed
theorem e11_pre0_dagArithInd : dagArithInd e11_pre0_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre0_analyzeDed
theorem e11_pre0_noShadow_check : checkLinesNoShadow e11_pre0_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre0_analyzeDed rfl
theorem e11_pre0_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre0_dag e11_pre0_concl e11_pre0_checkDed e11_pre0_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre0_dag e11_pre0_concl e11_pre0_checkDed e11_pre0_dagArithInd e11_pre0_noShadow_check
def e11_pre0_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre0_dag e11_pre0_concl e11_pre0_checkDed e11_pre0_dagArithInd e11_pre0_noShadow_check
theorem e11_pre0_nnfPos : vrNnfLen e11_pre0_target .pos = 298821 := rfl
theorem e11_pre0_nnfNeg : vrNnfLen e11_pre0_target .neg = 298822 := rfl
theorem e11_pre0_vrAsciiLen : vrAsciiLen e11_pre0_target = 298821 := rfl
theorem e11_pre0_closed : e11_pre0_target.isClosed = true := rfl
theorem e11_pre0_noShadowForm : vrFormNoShadow e11_pre0_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre0_analyzeDed rfl

/-! ### Node `E11_Precond_1` (`3` native lines, premises `[]`) -/
def e11_pre1_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.add e1820_t7 (.var 80500))),
  .witnessN 0 68701 e1820_f0 (.var 80500),
  .genN 1 80500
]
def e11_pre1_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 68701 e1820_f0))
abbrev e11_pre1_concl : ProtocolC.VerifiedReplay.Formula := e11_pre1_target
def e11_pre1_stats : LineStats := ⟨3, 2, 298769, true⟩
private theorem e11_pre1_analyzeFused : analyzeFused e11_pre1_dag = some (e11_pre1_concl, e11_pre1_stats) := rfl
theorem e11_pre1_analyzeDed : analyzeDed e11_pre1_dag = some (e11_pre1_concl, e11_pre1_stats) :=
  analyzeFused_sound e11_pre1_analyzeFused
theorem e11_pre1_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre1_dag = some e11_pre1_concl :=
  analyzeDed_implies_checkDed e11_pre1_analyzeDed
theorem e11_pre1_dagArithInd : dagArithInd e11_pre1_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre1_analyzeDed
theorem e11_pre1_noShadow_check : checkLinesNoShadow e11_pre1_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre1_analyzeDed rfl
theorem e11_pre1_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre1_dag e11_pre1_concl e11_pre1_checkDed e11_pre1_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre1_dag e11_pre1_concl e11_pre1_checkDed e11_pre1_dagArithInd e11_pre1_noShadow_check
def e11_pre1_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre1_dag e11_pre1_concl e11_pre1_checkDed e11_pre1_dagArithInd e11_pre1_noShadow_check
theorem e11_pre1_nnfPos : vrNnfLen e11_pre1_target .pos = 298769 := rfl
theorem e11_pre1_nnfNeg : vrNnfLen e11_pre1_target .neg = 298770 := rfl
theorem e11_pre1_vrAsciiLen : vrAsciiLen e11_pre1_target = 298769 := rfl
theorem e11_pre1_closed : e11_pre1_target.isClosed = true := rfl
theorem e11_pre1_noShadowForm : vrFormNoShadow e11_pre1_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre1_analyzeDed rfl

/-! ### Node `E11_Precond_2` (`3` native lines, premises `[]`) -/
def e11_pre2_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 69990 (.eq (.succ (.var 69990)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre2_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 69990 (.eq (.succ (.var 69990)) (.succ (.var 80500)))))
abbrev e11_pre2_concl : ProtocolC.VerifiedReplay.Formula := e11_pre2_target
def e11_pre2_stats : LineStats := ⟨3, 2, 300993, true⟩
private theorem e11_pre2_analyzeFused : analyzeFused e11_pre2_dag = some (e11_pre2_concl, e11_pre2_stats) := rfl
theorem e11_pre2_analyzeDed : analyzeDed e11_pre2_dag = some (e11_pre2_concl, e11_pre2_stats) :=
  analyzeFused_sound e11_pre2_analyzeFused
theorem e11_pre2_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre2_dag = some e11_pre2_concl :=
  analyzeDed_implies_checkDed e11_pre2_analyzeDed
theorem e11_pre2_dagArithInd : dagArithInd e11_pre2_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre2_analyzeDed
theorem e11_pre2_noShadow_check : checkLinesNoShadow e11_pre2_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre2_analyzeDed rfl
theorem e11_pre2_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre2_dag e11_pre2_concl e11_pre2_checkDed e11_pre2_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre2_dag e11_pre2_concl e11_pre2_checkDed e11_pre2_dagArithInd e11_pre2_noShadow_check
def e11_pre2_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre2_dag e11_pre2_concl e11_pre2_checkDed e11_pre2_dagArithInd e11_pre2_noShadow_check
theorem e11_pre2_nnfPos : vrNnfLen e11_pre2_target .pos = 300993 := rfl
theorem e11_pre2_nnfNeg : vrNnfLen e11_pre2_target .neg = 300994 := rfl
theorem e11_pre2_vrAsciiLen : vrAsciiLen e11_pre2_target = 300993 := rfl
theorem e11_pre2_closed : e11_pre2_target.isClosed = true := rfl
theorem e11_pre2_noShadowForm : vrFormNoShadow e11_pre2_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre2_analyzeDed rfl

/-! ### Node `E11_Precond_3` (`3` native lines, premises `[]`) -/
def e11_pre3_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 70202 (.eq (.succ (.var 70202)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre3_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 70202 (.eq (.succ (.var 70202)) (.succ (.var 80500)))))
abbrev e11_pre3_concl : ProtocolC.VerifiedReplay.Formula := e11_pre3_target
def e11_pre3_stats : LineStats := ⟨3, 2, 301417, true⟩
private theorem e11_pre3_analyzeFused : analyzeFused e11_pre3_dag = some (e11_pre3_concl, e11_pre3_stats) := rfl
theorem e11_pre3_analyzeDed : analyzeDed e11_pre3_dag = some (e11_pre3_concl, e11_pre3_stats) :=
  analyzeFused_sound e11_pre3_analyzeFused
theorem e11_pre3_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre3_dag = some e11_pre3_concl :=
  analyzeDed_implies_checkDed e11_pre3_analyzeDed
theorem e11_pre3_dagArithInd : dagArithInd e11_pre3_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre3_analyzeDed
theorem e11_pre3_noShadow_check : checkLinesNoShadow e11_pre3_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre3_analyzeDed rfl
theorem e11_pre3_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre3_dag e11_pre3_concl e11_pre3_checkDed e11_pre3_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre3_dag e11_pre3_concl e11_pre3_checkDed e11_pre3_dagArithInd e11_pre3_noShadow_check
def e11_pre3_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre3_dag e11_pre3_concl e11_pre3_checkDed e11_pre3_dagArithInd e11_pre3_noShadow_check
theorem e11_pre3_nnfPos : vrNnfLen e11_pre3_target .pos = 301417 := rfl
theorem e11_pre3_nnfNeg : vrNnfLen e11_pre3_target .neg = 301418 := rfl
theorem e11_pre3_vrAsciiLen : vrAsciiLen e11_pre3_target = 301417 := rfl
theorem e11_pre3_closed : e11_pre3_target.isClosed = true := rfl
theorem e11_pre3_noShadowForm : vrFormNoShadow e11_pre3_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre3_analyzeDed rfl

/-! ### Node `E11_Precond_4` (`3` native lines, premises `[]`) -/
def e11_pre4_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 70309 (.eq (.succ (.var 70309)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre4_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 70309 (.eq (.succ (.var 70309)) (.succ (.var 80500)))))
abbrev e11_pre4_concl : ProtocolC.VerifiedReplay.Formula := e11_pre4_target
def e11_pre4_stats : LineStats := ⟨3, 2, 301631, true⟩
private theorem e11_pre4_analyzeFused : analyzeFused e11_pre4_dag = some (e11_pre4_concl, e11_pre4_stats) := rfl
theorem e11_pre4_analyzeDed : analyzeDed e11_pre4_dag = some (e11_pre4_concl, e11_pre4_stats) :=
  analyzeFused_sound e11_pre4_analyzeFused
theorem e11_pre4_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre4_dag = some e11_pre4_concl :=
  analyzeDed_implies_checkDed e11_pre4_analyzeDed
theorem e11_pre4_dagArithInd : dagArithInd e11_pre4_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre4_analyzeDed
theorem e11_pre4_noShadow_check : checkLinesNoShadow e11_pre4_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre4_analyzeDed rfl
theorem e11_pre4_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre4_dag e11_pre4_concl e11_pre4_checkDed e11_pre4_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre4_dag e11_pre4_concl e11_pre4_checkDed e11_pre4_dagArithInd e11_pre4_noShadow_check
def e11_pre4_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre4_dag e11_pre4_concl e11_pre4_checkDed e11_pre4_dagArithInd e11_pre4_noShadow_check
theorem e11_pre4_nnfPos : vrNnfLen e11_pre4_target .pos = 301631 := rfl
theorem e11_pre4_nnfNeg : vrNnfLen e11_pre4_target .neg = 301632 := rfl
theorem e11_pre4_vrAsciiLen : vrAsciiLen e11_pre4_target = 301631 := rfl
theorem e11_pre4_closed : e11_pre4_target.isClosed = true := rfl
theorem e11_pre4_noShadowForm : vrFormNoShadow e11_pre4_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre4_analyzeDed rfl

/-! ### Node `E11_Precond_5` (`3` native lines, premises `[]`) -/
def e11_pre5_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 70506 (.eq (.succ (.var 70506)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre5_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 70506 (.eq (.succ (.var 70506)) (.succ (.var 80500)))))
abbrev e11_pre5_concl : ProtocolC.VerifiedReplay.Formula := e11_pre5_target
def e11_pre5_stats : LineStats := ⟨3, 2, 302025, true⟩
private theorem e11_pre5_analyzeFused : analyzeFused e11_pre5_dag = some (e11_pre5_concl, e11_pre5_stats) := rfl
theorem e11_pre5_analyzeDed : analyzeDed e11_pre5_dag = some (e11_pre5_concl, e11_pre5_stats) :=
  analyzeFused_sound e11_pre5_analyzeFused
theorem e11_pre5_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre5_dag = some e11_pre5_concl :=
  analyzeDed_implies_checkDed e11_pre5_analyzeDed
theorem e11_pre5_dagArithInd : dagArithInd e11_pre5_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre5_analyzeDed
theorem e11_pre5_noShadow_check : checkLinesNoShadow e11_pre5_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre5_analyzeDed rfl
theorem e11_pre5_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre5_dag e11_pre5_concl e11_pre5_checkDed e11_pre5_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre5_dag e11_pre5_concl e11_pre5_checkDed e11_pre5_dagArithInd e11_pre5_noShadow_check
def e11_pre5_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre5_dag e11_pre5_concl e11_pre5_checkDed e11_pre5_dagArithInd e11_pre5_noShadow_check
theorem e11_pre5_nnfPos : vrNnfLen e11_pre5_target .pos = 302025 := rfl
theorem e11_pre5_nnfNeg : vrNnfLen e11_pre5_target .neg = 302026 := rfl
theorem e11_pre5_vrAsciiLen : vrAsciiLen e11_pre5_target = 302025 := rfl
theorem e11_pre5_closed : e11_pre5_target.isClosed = true := rfl
theorem e11_pre5_noShadowForm : vrFormNoShadow e11_pre5_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre5_analyzeDed rfl

/-! ### Node `E11_Precond_6` (`3` native lines, premises `[]`) -/
def e11_pre6_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 70507 (.eq (.succ (.var 70507)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre6_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 70507 (.eq (.succ (.var 70507)) (.succ (.var 80500)))))
abbrev e11_pre6_concl : ProtocolC.VerifiedReplay.Formula := e11_pre6_target
def e11_pre6_stats : LineStats := ⟨3, 2, 302027, true⟩
private theorem e11_pre6_analyzeFused : analyzeFused e11_pre6_dag = some (e11_pre6_concl, e11_pre6_stats) := rfl
theorem e11_pre6_analyzeDed : analyzeDed e11_pre6_dag = some (e11_pre6_concl, e11_pre6_stats) :=
  analyzeFused_sound e11_pre6_analyzeFused
theorem e11_pre6_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre6_dag = some e11_pre6_concl :=
  analyzeDed_implies_checkDed e11_pre6_analyzeDed
theorem e11_pre6_dagArithInd : dagArithInd e11_pre6_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre6_analyzeDed
theorem e11_pre6_noShadow_check : checkLinesNoShadow e11_pre6_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre6_analyzeDed rfl
theorem e11_pre6_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre6_dag e11_pre6_concl e11_pre6_checkDed e11_pre6_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre6_dag e11_pre6_concl e11_pre6_checkDed e11_pre6_dagArithInd e11_pre6_noShadow_check
def e11_pre6_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre6_dag e11_pre6_concl e11_pre6_checkDed e11_pre6_dagArithInd e11_pre6_noShadow_check
theorem e11_pre6_nnfPos : vrNnfLen e11_pre6_target .pos = 302027 := rfl
theorem e11_pre6_nnfNeg : vrNnfLen e11_pre6_target .neg = 302028 := rfl
theorem e11_pre6_vrAsciiLen : vrAsciiLen e11_pre6_target = 302027 := rfl
theorem e11_pre6_closed : e11_pre6_target.isClosed = true := rfl
theorem e11_pre6_noShadowForm : vrFormNoShadow e11_pre6_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre6_analyzeDed rfl

/-! ### Node `E11_Precond_7` (`3` native lines, premises `[]`) -/
def e11_pre7_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 70705 (.eq (.succ (.var 70705)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre7_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 70705 (.eq (.succ (.var 70705)) (.succ (.var 80500)))))
abbrev e11_pre7_concl : ProtocolC.VerifiedReplay.Formula := e11_pre7_target
def e11_pre7_stats : LineStats := ⟨3, 2, 302423, true⟩
private theorem e11_pre7_analyzeFused : analyzeFused e11_pre7_dag = some (e11_pre7_concl, e11_pre7_stats) := rfl
theorem e11_pre7_analyzeDed : analyzeDed e11_pre7_dag = some (e11_pre7_concl, e11_pre7_stats) :=
  analyzeFused_sound e11_pre7_analyzeFused
theorem e11_pre7_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre7_dag = some e11_pre7_concl :=
  analyzeDed_implies_checkDed e11_pre7_analyzeDed
theorem e11_pre7_dagArithInd : dagArithInd e11_pre7_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre7_analyzeDed
theorem e11_pre7_noShadow_check : checkLinesNoShadow e11_pre7_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre7_analyzeDed rfl
theorem e11_pre7_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre7_dag e11_pre7_concl e11_pre7_checkDed e11_pre7_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre7_dag e11_pre7_concl e11_pre7_checkDed e11_pre7_dagArithInd e11_pre7_noShadow_check
def e11_pre7_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre7_dag e11_pre7_concl e11_pre7_checkDed e11_pre7_dagArithInd e11_pre7_noShadow_check
theorem e11_pre7_nnfPos : vrNnfLen e11_pre7_target .pos = 302423 := rfl
theorem e11_pre7_nnfNeg : vrNnfLen e11_pre7_target .neg = 302424 := rfl
theorem e11_pre7_vrAsciiLen : vrAsciiLen e11_pre7_target = 302423 := rfl
theorem e11_pre7_closed : e11_pre7_target.isClosed = true := rfl
theorem e11_pre7_noShadowForm : vrFormNoShadow e11_pre7_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre7_analyzeDed rfl

/-! ### Node `E11_Precond_8` (`3` native lines, premises `[]`) -/
def e11_pre8_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 70706 (.eq (.succ (.var 70706)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre8_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 70706 (.eq (.succ (.var 70706)) (.succ (.var 80500)))))
abbrev e11_pre8_concl : ProtocolC.VerifiedReplay.Formula := e11_pre8_target
def e11_pre8_stats : LineStats := ⟨3, 2, 302425, true⟩
private theorem e11_pre8_analyzeFused : analyzeFused e11_pre8_dag = some (e11_pre8_concl, e11_pre8_stats) := rfl
theorem e11_pre8_analyzeDed : analyzeDed e11_pre8_dag = some (e11_pre8_concl, e11_pre8_stats) :=
  analyzeFused_sound e11_pre8_analyzeFused
theorem e11_pre8_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre8_dag = some e11_pre8_concl :=
  analyzeDed_implies_checkDed e11_pre8_analyzeDed
theorem e11_pre8_dagArithInd : dagArithInd e11_pre8_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre8_analyzeDed
theorem e11_pre8_noShadow_check : checkLinesNoShadow e11_pre8_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre8_analyzeDed rfl
theorem e11_pre8_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre8_dag e11_pre8_concl e11_pre8_checkDed e11_pre8_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre8_dag e11_pre8_concl e11_pre8_checkDed e11_pre8_dagArithInd e11_pre8_noShadow_check
def e11_pre8_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre8_dag e11_pre8_concl e11_pre8_checkDed e11_pre8_dagArithInd e11_pre8_noShadow_check
theorem e11_pre8_nnfPos : vrNnfLen e11_pre8_target .pos = 302425 := rfl
theorem e11_pre8_nnfNeg : vrNnfLen e11_pre8_target .neg = 302426 := rfl
theorem e11_pre8_vrAsciiLen : vrAsciiLen e11_pre8_target = 302425 := rfl
theorem e11_pre8_closed : e11_pre8_target.isClosed = true := rfl
theorem e11_pre8_noShadowForm : vrFormNoShadow e11_pre8_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre8_analyzeDed rfl

/-! ### Node `E11_Precond_9` (`3` native lines, premises `[]`) -/
def e11_pre9_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 70908 (.eq (.succ (.var 70908)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre9_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 70908 (.eq (.succ (.var 70908)) (.succ (.var 80500)))))
abbrev e11_pre9_concl : ProtocolC.VerifiedReplay.Formula := e11_pre9_target
def e11_pre9_stats : LineStats := ⟨3, 2, 302829, true⟩
private theorem e11_pre9_analyzeFused : analyzeFused e11_pre9_dag = some (e11_pre9_concl, e11_pre9_stats) := rfl
theorem e11_pre9_analyzeDed : analyzeDed e11_pre9_dag = some (e11_pre9_concl, e11_pre9_stats) :=
  analyzeFused_sound e11_pre9_analyzeFused
theorem e11_pre9_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre9_dag = some e11_pre9_concl :=
  analyzeDed_implies_checkDed e11_pre9_analyzeDed
theorem e11_pre9_dagArithInd : dagArithInd e11_pre9_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre9_analyzeDed
theorem e11_pre9_noShadow_check : checkLinesNoShadow e11_pre9_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre9_analyzeDed rfl
theorem e11_pre9_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre9_dag e11_pre9_concl e11_pre9_checkDed e11_pre9_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre9_dag e11_pre9_concl e11_pre9_checkDed e11_pre9_dagArithInd e11_pre9_noShadow_check
def e11_pre9_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre9_dag e11_pre9_concl e11_pre9_checkDed e11_pre9_dagArithInd e11_pre9_noShadow_check
theorem e11_pre9_nnfPos : vrNnfLen e11_pre9_target .pos = 302829 := rfl
theorem e11_pre9_nnfNeg : vrNnfLen e11_pre9_target .neg = 302830 := rfl
theorem e11_pre9_vrAsciiLen : vrAsciiLen e11_pre9_target = 302829 := rfl
theorem e11_pre9_closed : e11_pre9_target.isClosed = true := rfl
theorem e11_pre9_noShadowForm : vrFormNoShadow e11_pre9_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre9_analyzeDed rfl

/-! ### Node `E11_Precond_10` (`3` native lines, premises `[]`) -/
def e11_pre10_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .reflex (.succ (.var 80500)),
  .witnessN 0 71100 (.eq (.succ (.var 71100)) (.succ (.var 80500))) (.var 80500),
  .genN 1 80500
]
def e11_pre10_target : ProtocolC.VerifiedReplay.Formula := (.allN 80500 (.exN 71100 (.eq (.succ (.var 71100)) (.succ (.var 80500)))))
abbrev e11_pre10_concl : ProtocolC.VerifiedReplay.Formula := e11_pre10_target
def e11_pre10_stats : LineStats := ⟨3, 2, 303213, true⟩
private theorem e11_pre10_analyzeFused : analyzeFused e11_pre10_dag = some (e11_pre10_concl, e11_pre10_stats) := rfl
theorem e11_pre10_analyzeDed : analyzeDed e11_pre10_dag = some (e11_pre10_concl, e11_pre10_stats) :=
  analyzeFused_sound e11_pre10_analyzeFused
theorem e11_pre10_checkDed : ProtocolC.VerifiedReplay.checkDed e11_pre10_dag = some e11_pre10_concl :=
  analyzeDed_implies_checkDed e11_pre10_analyzeDed
theorem e11_pre10_dagArithInd : dagArithInd e11_pre10_dag = true :=
  analyzeDed_implies_dagArithInd e11_pre10_analyzeDed
theorem e11_pre10_noShadow_check : checkLinesNoShadow e11_pre10_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_pre10_analyzeDed rfl
theorem e11_pre10_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_pre10_dag e11_pre10_concl e11_pre10_checkDed e11_pre10_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_pre10_dag e11_pre10_concl e11_pre10_checkDed e11_pre10_dagArithInd e11_pre10_noShadow_check
def e11_pre10_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_pre10_dag e11_pre10_concl e11_pre10_checkDed e11_pre10_dagArithInd e11_pre10_noShadow_check
theorem e11_pre10_nnfPos : vrNnfLen e11_pre10_target .pos = 303213 := rfl
theorem e11_pre10_nnfNeg : vrNnfLen e11_pre10_target .neg = 303214 := rfl
theorem e11_pre10_vrAsciiLen : vrAsciiLen e11_pre10_target = 303213 := rfl
theorem e11_pre10_closed : e11_pre10_target.isClosed = true := rfl
theorem e11_pre10_noShadowForm : vrFormNoShadow e11_pre10_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_pre10_analyzeDed rfl

/-! ### Node `E11_OBS1_V12_Functionality` (`21` native lines, premises `[]`) -/
def e11_obs1_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .hyp e1820_f3,
  .hyp e1820_f1,
  .hyp e1820_f2,
  .specN 0 (.var 80510),
  .specN 3 (.var 80511),
  .specN 4 (.var 80512),
  .apply 5 1,
  .apply 6 2,
  .reflex (.add e1820_t9 (.var 80514)),
  .witnessN 8 80515 (.eq (.add e1820_t9 (.var 80515)) (.add e1820_t9 (.var 80514))) (.var 80514),
  .subst 7 9 80516 (.exN 80515 (.eq (.add (.add e1820_t8 (.mul (.mul (.var 80513) (.var 80513)) (.succ (.var 80516)))) (.var 80515)) (.add e1820_t9 (.var 80514)))),
  .both 7 10,
  .intro 2 11,
  .intro 1 12,
  .genN 13 80514,
  .genN 14 80513,
  .genN 15 80512,
  .genN 16 80511,
  .genN 17 80510,
  .intro 0 18,
  .genS 19 12
]
def e11_obs1_target : ProtocolC.VerifiedReplay.Formula := e1820_f4
abbrev e11_obs1_concl : ProtocolC.VerifiedReplay.Formula := e11_obs1_target
def e11_obs1_stats : LineStats := ⟨29, 4025860, 4025860, true⟩
private theorem e11_obs1_analyzeFused : analyzeFused e11_obs1_dag = some (e11_obs1_concl, e11_obs1_stats) := rfl
theorem e11_obs1_analyzeDed : analyzeDed e11_obs1_dag = some (e11_obs1_concl, e11_obs1_stats) :=
  analyzeFused_sound e11_obs1_analyzeFused
theorem e11_obs1_checkDed : ProtocolC.VerifiedReplay.checkDed e11_obs1_dag = some e11_obs1_concl :=
  analyzeDed_implies_checkDed e11_obs1_analyzeDed
theorem e11_obs1_dagArithInd : dagArithInd e11_obs1_dag = true :=
  analyzeDed_implies_dagArithInd e11_obs1_analyzeDed
theorem e11_obs1_noShadow_check : checkLinesNoShadow e11_obs1_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_obs1_analyzeDed rfl
theorem e11_obs1_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_obs1_dag e11_obs1_concl e11_obs1_checkDed e11_obs1_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_obs1_dag e11_obs1_concl e11_obs1_checkDed e11_obs1_dagArithInd e11_obs1_noShadow_check
def e11_obs1_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_obs1_dag e11_obs1_concl e11_obs1_checkDed e11_obs1_dagArithInd e11_obs1_noShadow_check
theorem e11_obs1_nnfPos : vrNnfLen e11_obs1_target .pos = 3301262 := rfl
theorem e11_obs1_nnfNeg : vrNnfLen e11_obs1_target .neg = 3301263 := rfl
theorem e11_obs1_vrAsciiLen : vrAsciiLen e11_obs1_target = 3301259 := rfl
theorem e11_obs1_closed : e11_obs1_target.isClosed = true := rfl
theorem e11_obs1_noShadowForm : vrFormNoShadow e11_obs1_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_obs1_analyzeDed rfl

/-! ### Node `E11_Rank30_Cap_Nonzero_6cl` (`120` native lines, premises `[]`) -/
def e11_rank30_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .hyp e1820_f5,
  .hyp e1820_f6,
  .hyp e1820_f9,
  .hyp e1820_f12,
  .hyp e1820_f13,
  .hyp e1820_f14,
  .hyp e1820_f15,
  .hyp e1820_f16,
  .hyp e1820_f17,
  .hyp e1820_f18,
  .hyp e1820_f19,
  .specN 0 (.var 24915),
  .specN 1 (.var 24915),
  .specN 12 .zero,
  .hyp (.not (.mem (.add (.mul e1820_t130 e1820_t130) (.succ (.succ (.succ (.succ e1820_t0))))) 0)),
  .explode 11 14 (.mem (.add (.mul e1820_t132 e1820_t132) e1820_t17) 0),
  .hyp (.mem (.add (.mul e1820_t132 e1820_t132) e1820_t17) 0),
  .cases 13 14 15 16 16,
  .specN 3 (.var 24910),
  .specN 18 (.var 24911),
  .specN 19 (.var 24912),
  .specN 20 (.var 24913),
  .specN 21 (.var 24914),
  .specN 22 (.var 24916),
  .specN 23 (.var 24917),
  .specN 24 .zero,
  .hyp e1820_f20,
  .hyp (.not e1820_f17),
  .explode 8 27 e1820_f21,
  .hyp (.or (.not e1820_f18) (.not e1820_f19)),
  .hyp (.not e1820_f18),
  .explode 9 30 e1820_f21,
  .hyp (.not e1820_f19),
  .explode 10 32 e1820_f21,
  .cases 29 30 31 32 33,
  .cases 26 27 28 29 34,
  .hyp e1820_f21,
  .cases 25 26 35 36 36,
  .specN 2 (.var 24910),
  .specN 38 (.var 24911),
  .specN 39 (.var 24912),
  .specN 40 (.var 24913),
  .specN 41 (.var 24914),
  .specN 42 (.var 24915),
  .specN 43 .zero,
  .specN 44 .zero,
  .hyp (.or (.not e1820_f16) e1820_f22),
  .hyp (.not e1820_f16),
  .explode 7 47 e1820_f23,
  .hyp e1820_f22,
  .hyp (.not e1820_f21),
  .explode 37 50 e1820_f23,
  .hyp (.not (.mem (.add (.mul e1820_t132 e1820_t132) e1820_t17) 0)),
  .explode 17 52 e1820_f23,
  .cases 49 50 51 52 53,
  .cases 46 47 48 49 54,
  .hyp e1820_f23,
  .cases 45 46 55 56 56,
  .specN 4 (.var 24910),
  .specN 58 (.var 24911),
  .specN 59 (.var 24912),
  .specN 60 (.var 24913),
  .specN 61 (.var 24914),
  .hyp (.not e1820_f15),
  .explode 6 63 e1820_f24,
  .hyp e1820_f24,
  .cases 62 63 64 65 65,
  .specN 5 (.var 24910),
  .specN 67 (.var 24911),
  .specN 68 (.var 24912),
  .specN 69 (.var 24913),
  .specN 70 (.var 24914),
  .specN 71 (.succ .zero),
  .specN 72 .zero,
  .hyp (.or (.not e1820_f24) (.not e1820_f23)),
  .hyp (.not e1820_f24),
  .explode 66 75 (.eq (.succ .zero) .zero),
  .hyp (.not e1820_f23),
  .explode 57 77 (.eq (.succ .zero) .zero),
  .cases 74 75 76 77 78,
  .hyp (.eq (.succ .zero) .zero),
  .cases 73 74 79 80 80,
  .succnonzero,
  .specN 82 .zero,
  .notintro 10 81 83,
  .em e1820_f18,
  .hyp (.not e1820_f18),
  .orright 84 (.not e1820_f18),
  .orleft 86 (.not e1820_f19),
  .cases 85 9 87 86 88,
  .em e1820_f17,
  .hyp (.not e1820_f17),
  .orright 89 (.not e1820_f17),
  .orleft 91 (.or (.not e1820_f18) (.not e1820_f19)),
  .cases 90 8 92 91 93,
  .em e1820_f16,
  .hyp (.not e1820_f16),
  .orright 94 (.not e1820_f16),
  .orleft 96 e1820_f20,
  .cases 95 7 97 96 98,
  .em e1820_f15,
  .hyp (.not e1820_f15),
  .orright 99 (.not e1820_f15),
  .orleft 101 (.or (.not e1820_f16) e1820_f20),
  .cases 100 6 102 101 103,
  .genN 104 24917,
  .genN 105 24916,
  .genN 106 24915,
  .genN 107 24914,
  .genN 108 24913,
  .genN 109 24912,
  .genN 110 24911,
  .genN 111 24910,
  .intro 5 112,
  .intro 4 113,
  .intro 3 114,
  .intro 2 115,
  .intro 1 116,
  .intro 0 117,
  .genS 118 0
]
def e11_rank30_target : ProtocolC.VerifiedReplay.Formula := e1820_f32
abbrev e11_rank30_concl : ProtocolC.VerifiedReplay.Formula := e11_rank30_target
def e11_rank30_stats : LineStats := ⟨120, 79245227, 79245227, true⟩
private theorem e11_rank30_analyzeFused : analyzeFused e11_rank30_dag = some (e11_rank30_concl, e11_rank30_stats) := rfl
theorem e11_rank30_analyzeDed : analyzeDed e11_rank30_dag = some (e11_rank30_concl, e11_rank30_stats) :=
  analyzeFused_sound e11_rank30_analyzeFused
theorem e11_rank30_checkDed : ProtocolC.VerifiedReplay.checkDed e11_rank30_dag = some e11_rank30_concl :=
  analyzeDed_implies_checkDed e11_rank30_analyzeDed
theorem e11_rank30_dagArithInd : dagArithInd e11_rank30_dag = true :=
  analyzeDed_implies_dagArithInd e11_rank30_analyzeDed
theorem e11_rank30_noShadow_check : checkLinesNoShadow e11_rank30_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_rank30_analyzeDed rfl
theorem e11_rank30_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_rank30_dag e11_rank30_concl e11_rank30_checkDed e11_rank30_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_rank30_dag e11_rank30_concl e11_rank30_checkDed e11_rank30_dagArithInd e11_rank30_noShadow_check
def e11_rank30_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_rank30_dag e11_rank30_concl e11_rank30_checkDed e11_rank30_dagArithInd e11_rank30_noShadow_check
theorem e11_rank30_nnfPos : vrNnfLen e11_rank30_target .pos = 12437329 := rfl
theorem e11_rank30_nnfNeg : vrNnfLen e11_rank30_target .neg = 12437328 := rfl
theorem e11_rank30_vrAsciiLen : vrAsciiLen e11_rank30_target = 12437333 := rfl
theorem e11_rank30_closed : e11_rank30_target.isClosed = true := rfl
theorem e11_rank30_noShadowForm : vrFormNoShadow e11_rank30_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_rank30_analyzeDed rfl

/-! ### Node `E11_Ground_Underflow_4_2_15cl` (`205` native lines, premises `[]`) -/
def e11_underflow_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .hyp e1820_f33,
  .hyp e1820_f35,
  .hyp e1820_f36,
  .hyp (.allN 0 (.allN 1 (.allN 2 e1820_f37))),
  .hyp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)),
  .hyp e1820_f39,
  .hyp e1820_f40,
  .hyp e1820_f42,
  .hyp e1820_f44,
  .hyp e1820_f45,
  .hyp e1820_f46,
  .hyp e1820_f47,
  .hyp e1820_f48,
  .hyp e1820_f49,
  .hyp (.allN 0 e1820_f50),
  .specN 1 .zero,
  .hyp (.not e1820_f33),
  .explode 0 16 e1820_f51,
  .hyp e1820_f51,
  .cases 15 16 17 18 18,
  .specN 2 .zero,
  .specN 20 .zero,
  .specN 3 .zero,
  .specN 22 .zero,
  .specN 23 .zero,
  .hyp e1820_f52,
  .hyp (.not e1820_f51),
  .explode 19 26 e1820_f53,
  .hyp (.not (.mem (.add (.mul e1820_t169 e1820_t169) e1820_t140) 0)),
  .explode 21 28 e1820_f53,
  .cases 25 26 27 28 29,
  .hyp e1820_f53,
  .cases 24 25 30 31 31,
  .specN 2 (.succ .zero),
  .specN 33 .zero,
  .specN 3 (.succ .zero),
  .specN 35 .zero,
  .specN 36 (.succ .zero),
  .hyp (.or (.not e1820_f53) (.not (.mem (.add (.mul e1820_t172 e1820_t172) e1820_t140) 0))),
  .hyp (.not e1820_f53),
  .explode 32 39 e1820_f54,
  .hyp (.not (.mem (.add (.mul e1820_t172 e1820_t172) e1820_t140) 0)),
  .explode 34 41 e1820_f54,
  .cases 38 39 40 41 42,
  .hyp e1820_f54,
  .cases 37 38 43 44 44,
  .specN 2 (.succ (.succ .zero)),
  .specN 46 (.succ .zero),
  .specN 3 (.succ (.succ .zero)),
  .specN 48 (.succ .zero),
  .specN 49 (.succ (.succ .zero)),
  .hyp (.or (.not e1820_f54) (.not (.mem (.add (.mul e1820_t175 e1820_t175) e1820_t140) 0))),
  .hyp (.not e1820_f54),
  .explode 45 52 e1820_f55,
  .hyp (.not (.mem (.add (.mul e1820_t175 e1820_t175) e1820_t140) 0)),
  .explode 47 54 e1820_f55,
  .cases 51 52 53 54 55,
  .hyp e1820_f55,
  .cases 50 51 56 57 57,
  .specN 2 (.succ (.succ (.succ .zero))),
  .specN 59 (.succ (.succ .zero)),
  .specN 3 (.succ (.succ (.succ .zero))),
  .specN 61 (.succ (.succ .zero)),
  .specN 62 (.succ (.succ (.succ .zero))),
  .hyp (.or (.not e1820_f55) (.not (.mem (.add (.mul e1820_t180 e1820_t180) e1820_t140) 0))),
  .hyp (.not e1820_f55),
  .explode 58 65 e1820_f56,
  .hyp (.not (.mem (.add (.mul e1820_t180 e1820_t180) e1820_t140) 0)),
  .explode 60 67 e1820_f56,
  .cases 64 65 66 67 68,
  .hyp e1820_f56,
  .cases 63 64 69 70 70,
  .specN 4 (.succ (.succ (.succ (.succ .zero)))),
  .specN 5 (.succ (.succ (.succ (.succ .zero)))),
  .specN 73 (.succ (.succ (.succ (.succ .zero)))),
  .hyp (.not (.mem (.add (.mul (.add e1820_t143 e1820_t184) (.add e1820_t143 e1820_t184)) e1820_t143) 0)),
  .explode 72 75 e1820_f57,
  .hyp e1820_f57,
  .cases 74 75 76 77 77,
  .specN 6 (.succ (.succ (.succ (.succ .zero)))),
  .specN 79 .zero,
  .specN 80 (.succ (.succ (.succ (.succ .zero)))),
  .specN 7 (.succ (.succ (.succ (.succ .zero)))),
  .specN 82 .zero,
  .specN 83 (.succ (.succ (.succ (.succ .zero)))),
  .specN 84 (.succ (.succ (.succ (.succ .zero)))),
  .specN 85 (.succ (.succ (.succ .zero))),
  .hyp (.or e1820_f58 (.not e1820_f56)),
  .hyp e1820_f58,
  .explode 81 88 (.mem (.add (.mul e1820_t189 e1820_t189) e1820_t153) 0),
  .hyp (.not e1820_f56),
  .explode 71 90 (.mem (.add (.mul e1820_t189 e1820_t189) e1820_t153) 0),
  .cases 87 88 89 90 91,
  .hyp (.mem (.add (.mul e1820_t189 e1820_t189) e1820_t153) 0),
  .cases 86 87 92 93 93,
  .specN 8 (.succ (.succ (.succ (.succ .zero)))),
  .specN 95 .zero,
  .specN 96 (.succ (.succ (.succ (.succ .zero)))),
  .specN 97 (.succ (.succ (.succ .zero))),
  .hyp (.or (.not e1820_f57) (.not (.mem (.add (.mul e1820_t189 e1820_t189) e1820_t153) 0))),
  .hyp (.not e1820_f57),
  .explode 78 100 e1820_f59,
  .hyp (.not (.mem (.add (.mul e1820_t189 e1820_t189) e1820_t153) 0)),
  .explode 94 102 e1820_f59,
  .cases 99 100 101 102 103,
  .hyp e1820_f59,
  .cases 98 99 104 105 105,
  .specN 6 (.succ (.succ (.succ (.succ .zero)))),
  .specN 107 (.succ .zero),
  .specN 108 (.succ (.succ (.succ .zero))),
  .specN 7 (.succ (.succ (.succ (.succ .zero)))),
  .specN 110 (.succ .zero),
  .specN 111 (.succ (.succ (.succ .zero))),
  .specN 112 (.succ (.succ (.succ .zero))),
  .specN 113 (.succ (.succ .zero)),
  .hyp (.or e1820_f60 (.not e1820_f55)),
  .hyp e1820_f60,
  .explode 109 116 (.mem (.add (.mul e1820_t197 e1820_t197) e1820_t153) 0),
  .hyp (.not e1820_f55),
  .explode 58 118 (.mem (.add (.mul e1820_t197 e1820_t197) e1820_t153) 0),
  .cases 115 116 117 118 119,
  .hyp (.mem (.add (.mul e1820_t197 e1820_t197) e1820_t153) 0),
  .cases 114 115 120 121 121,
  .specN 8 (.succ (.succ (.succ (.succ .zero)))),
  .specN 123 (.succ .zero),
  .specN 124 (.succ (.succ (.succ .zero))),
  .specN 125 (.succ (.succ .zero)),
  .hyp (.or (.not e1820_f59) (.not (.mem (.add (.mul e1820_t197 e1820_t197) e1820_t153) 0))),
  .hyp (.not e1820_f59),
  .explode 106 128 e1820_f61,
  .hyp (.not (.mem (.add (.mul e1820_t197 e1820_t197) e1820_t153) 0)),
  .explode 122 130 e1820_f61,
  .cases 127 128 129 130 131,
  .hyp e1820_f61,
  .cases 126 127 132 133 133,
  .specN 9 .zero,
  .specN 10 .zero,
  .specN 136 (.succ .zero),
  .hyp (.or (.not e1820_f33) e1820_f62),
  .hyp (.not e1820_f33),
  .explode 0 139 e1820_f63,
  .hyp e1820_f62,
  .explode 135 141 e1820_f63,
  .cases 138 139 140 141 142,
  .hyp e1820_f63,
  .cases 137 138 143 144 144,
  .specN 11 (.succ .zero),
  .hyp (.not e1820_f63),
  .explode 145 147 e1820_f64,
  .hyp e1820_f64,
  .cases 146 147 148 149 149,
  .specN 13 .zero,
  .specN 151 (.succ .zero),
  .specN 14 .zero,
  .specN 153 (.succ .zero),
  .specN 154 .zero,
  .hyp e1820_f65,
  .hyp (.not e1820_f64),
  .explode 150 157 e1820_f66,
  .hyp (.not (.mem (.add (.mul e1820_t200 e1820_t200) e1820_t167) 0)),
  .explode 152 159 e1820_f66,
  .cases 156 157 158 159 160,
  .hyp e1820_f66,
  .cases 155 156 161 162 162,
  .specN 13 (.succ .zero),
  .specN 164 .zero,
  .specN 14 (.succ .zero),
  .specN 166 .zero,
  .specN 167 .zero,
  .hyp (.or (.not e1820_f66) (.not (.mem (.add (.mul e1820_t201 e1820_t201) e1820_t167) 0))),
  .hyp (.not e1820_f66),
  .explode 163 170 e1820_f67,
  .hyp (.not (.mem (.add (.mul e1820_t201 e1820_t201) e1820_t167) 0)),
  .explode 165 172 e1820_f67,
  .cases 169 170 171 172 173,
  .hyp e1820_f67,
  .cases 168 169 174 175 175,
  .specN 12 (.succ (.succ (.succ (.succ .zero)))),
  .specN 177 (.succ (.succ .zero)),
  .specN 178 (.succ (.succ .zero)),
  .specN 179 .zero,
  .hyp (.or (.not e1820_f61) (.not e1820_f67)),
  .hyp (.not e1820_f61),
  .explode 134 182 e1820_f68,
  .hyp (.not e1820_f67),
  .explode 176 184 e1820_f68,
  .cases 181 182 183 184 185,
  .hyp e1820_f68,
  .cases 180 181 186 187 187,
  .intro 14 188,
  .intro 13 189,
  .intro 12 190,
  .intro 11 191,
  .intro 10 192,
  .intro 9 193,
  .intro 8 194,
  .intro 7 195,
  .intro 6 196,
  .intro 5 197,
  .intro 4 198,
  .intro 3 199,
  .intro 2 200,
  .intro 1 201,
  .intro 0 202,
  .genS 203 0
]
def e11_underflow_target : ProtocolC.VerifiedReplay.Formula := e1820_f74
abbrev e11_underflow_concl : ProtocolC.VerifiedReplay.Formula := e11_underflow_target
def e11_underflow_stats : LineStats := ⟨269, 39392, 39392, true⟩
private theorem e11_underflow_analyzeFused : analyzeFused e11_underflow_dag = some (e11_underflow_concl, e11_underflow_stats) := rfl
theorem e11_underflow_analyzeDed : analyzeDed e11_underflow_dag = some (e11_underflow_concl, e11_underflow_stats) :=
  analyzeFused_sound e11_underflow_analyzeFused
theorem e11_underflow_checkDed : ProtocolC.VerifiedReplay.checkDed e11_underflow_dag = some e11_underflow_concl :=
  analyzeDed_implies_checkDed e11_underflow_analyzeDed
theorem e11_underflow_dagArithInd : dagArithInd e11_underflow_dag = true :=
  analyzeDed_implies_dagArithInd e11_underflow_analyzeDed
theorem e11_underflow_noShadow_check : checkLinesNoShadow e11_underflow_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_underflow_analyzeDed rfl
theorem e11_underflow_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_underflow_dag e11_underflow_concl e11_underflow_checkDed e11_underflow_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_underflow_dag e11_underflow_concl e11_underflow_checkDed e11_underflow_dagArithInd e11_underflow_noShadow_check
def e11_underflow_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_underflow_dag e11_underflow_concl e11_underflow_checkDed e11_underflow_dagArithInd e11_underflow_noShadow_check
theorem e11_underflow_nnfPos : vrNnfLen e11_underflow_target .pos = 8242 := rfl
theorem e11_underflow_nnfNeg : vrNnfLen e11_underflow_target .neg = 8243 := rfl
theorem e11_underflow_vrAsciiLen : vrAsciiLen e11_underflow_target = 8242 := rfl
theorem e11_underflow_closed : e11_underflow_target.isClosed = true := rfl
theorem e11_underflow_noShadowForm : vrFormNoShadow e11_underflow_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_underflow_analyzeDed rfl

/-! ### Node `E11_Symbolic_Cap_21cl` (`319` native lines, premises `[]`) -/
def e11_symbolic_dag : ProtocolC.VerifiedReplay.DedDAG := [
  .hyp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)),
  .hyp e1820_f40,
  .hyp e1820_f45,
  .hyp e1820_f48,
  .hyp e1820_f75,
  .hyp e1820_f76,
  .hyp e1820_f77,
  .hyp e1820_f5,
  .hyp e1820_f6,
  .hyp e1820_f49,
  .hyp e1820_f69,
  .hyp e1820_f78,
  .hyp e1820_f79,
  .hyp e1820_f81,
  .hyp e1820_f9,
  .hyp e1820_f83,
  .hyp e1820_f85,
  .hyp e1820_f87,
  .hyp e1820_f12,
  .hyp e1820_f13,
  .hyp e1820_f14,
  .hyp e1820_f88,
  .hyp e1820_f89,
  .hyp e1820_f90,
  .hyp e1820_f91,
  .hyp e1820_f92,
  .hyp e1820_f93,
  .hyp e1820_f94,
  .hyp e1820_f95,
  .specN 15 (.var 24920),
  .specN 29 (.var 24921),
  .specN 30 (.var 24922),
  .specN 31 (.var 24923),
  .specN 32 (.var 24924),
  .specN 33 (.var 24926),
  .specN 34 (.var 24927),
  .specN 35 (.var 24928),
  .hyp (.or (.not e1820_f90) (.or (.not e1820_f91) (.not e1820_f92))),
  .hyp (.not e1820_f90),
  .explode 23 38 e1820_f96,
  .hyp (.or (.not e1820_f91) (.not e1820_f92)),
  .hyp (.not e1820_f91),
  .explode 24 41 e1820_f96,
  .hyp (.not e1820_f92),
  .explode 25 43 e1820_f96,
  .cases 40 41 42 43 44,
  .cases 37 38 39 40 45,
  .hyp e1820_f96,
  .cases 36 37 46 47 47,
  .specN 12 (.var 24920),
  .specN 49 (.var 24921),
  .specN 50 (.var 24922),
  .specN 51 (.var 24923),
  .specN 52 (.var 24924),
  .specN 2 .zero,
  .specN 13 (.var 24920),
  .specN 55 (.var 24921),
  .specN 56 (.var 24922),
  .specN 57 (.var 24923),
  .specN 58 (.var 24924),
  .specN 59 .zero,
  .specN 60 (.succ .zero),
  .hyp (.or e1820_f97 e1820_f62),
  .hyp e1820_f97,
  .explode 53 63 e1820_f98,
  .hyp e1820_f62,
  .explode 54 65 e1820_f98,
  .cases 62 63 64 65 66,
  .hyp e1820_f98,
  .cases 61 62 67 68 68,
  .specN 0 (.var 24928),
  .specN 4 (.var 24928),
  .specN 71 (.var 24928),
  .hyp (.not (.mem (.add (.mul (.add e1820_t143 e1820_t279) (.add e1820_t143 e1820_t279)) e1820_t143) 0)),
  .explode 70 73 e1820_f99,
  .hyp e1820_f99,
  .cases 72 73 74 75 75,
  .specN 1 (.var 24928),
  .specN 77 .zero,
  .specN 78 (.var 24928),
  .specN 2 (.var 24928),
  .specN 5 (.var 24928),
  .specN 81 .zero,
  .specN 82 (.var 24928),
  .specN 83 (.var 24928),
  .specN 84 (.succ (.var 24928)),
  .hyp (.or e1820_f100 e1820_f101),
  .hyp e1820_f100,
  .explode 79 87 (.mem (.add (.mul e1820_t284 e1820_t284) (.succ e1820_t153)) 0),
  .hyp e1820_f101,
  .explode 80 89 (.mem (.add (.mul e1820_t284 e1820_t284) (.succ e1820_t153)) 0),
  .cases 86 87 88 89 90,
  .hyp (.mem (.add (.mul e1820_t284 e1820_t284) (.succ e1820_t153)) 0),
  .cases 85 86 91 92 92,
  .specN 6 (.var 24928),
  .specN 94 .zero,
  .specN 95 (.var 24928),
  .specN 96 (.succ (.var 24928)),
  .hyp (.or (.not e1820_f99) e1820_f102),
  .hyp (.not e1820_f99),
  .explode 76 99 e1820_f103,
  .hyp e1820_f102,
  .explode 93 101 e1820_f103,
  .cases 98 99 100 101 102,
  .hyp e1820_f103,
  .cases 97 98 103 104 104,
  .specN 16 (.var 24920),
  .specN 106 (.var 24921),
  .specN 107 (.var 24922),
  .specN 108 (.var 24923),
  .specN 109 (.var 24924),
  .specN 110 (.var 24928),
  .specN 111 (.succ .zero),
  .specN 112 (.succ (.var 24928)),
  .hyp (.or (.not e1820_f96) (.or (.not e1820_f98) (.not e1820_f103))),
  .hyp (.not e1820_f96),
  .explode 48 115 e1820_f104,
  .hyp (.or (.not e1820_f98) (.not e1820_f103)),
  .hyp (.not e1820_f98),
  .explode 69 118 e1820_f104,
  .hyp (.not e1820_f103),
  .explode 105 120 e1820_f104,
  .cases 117 118 119 120 121,
  .cases 114 115 116 117 122,
  .hyp e1820_f104,
  .cases 113 114 123 124 124,
  .specN 11 (.var 24920),
  .specN 126 (.var 24921),
  .specN 127 (.var 24922),
  .specN 128 (.var 24923),
  .specN 129 (.var 24924),
  .specN 17 (.var 24920),
  .specN 131 (.var 24921),
  .specN 132 (.var 24922),
  .specN 133 (.var 24923),
  .specN 134 (.var 24924),
  .specN 135 (.var 24923),
  .specN 136 (.var 24923),
  .specN 137 (.var 24929),
  .hyp (.or e1820_f105 (.or e1820_f105 (.not e1820_f93))),
  .hyp e1820_f105,
  .explode 130 140 e1820_f106,
  .hyp (.or e1820_f105 (.not e1820_f93)),
  .hyp e1820_f105,
  .explode 130 143 e1820_f106,
  .hyp (.not e1820_f93),
  .explode 26 145 e1820_f106,
  .cases 142 143 144 145 146,
  .cases 139 140 141 142 147,
  .hyp e1820_f106,
  .cases 138 139 148 149 149,
  .specN 9 (.var 24930),
  .specN 151 (.var 24931),
  .specN 10 (.var 24930),
  .specN 153 (.var 24931),
  .specN 154 .zero,
  .hyp (.or (.not e1820_f95) e1820_f107),
  .hyp (.not e1820_f95),
  .explode 28 157 e1820_f108,
  .hyp e1820_f107,
  .explode 152 159 e1820_f108,
  .cases 156 157 158 159 160,
  .hyp e1820_f108,
  .cases 155 156 161 162 162,
  .specN 3 (.succ (.var 24928)),
  .specN 164 (.var 24929),
  .specN 165 (.succ (.var 24930)),
  .specN 166 .zero,
  .hyp (.or (.not e1820_f94) (.not e1820_f108)),
  .hyp (.not e1820_f94),
  .explode 27 169 e1820_f109,
  .hyp (.not e1820_f108),
  .explode 163 171 e1820_f109,
  .cases 168 169 170 171 172,
  .hyp e1820_f109,
  .cases 167 168 173 174 174,
  .specN 7 (.var 24925),
  .specN 8 (.var 24925),
  .specN 177 .zero,
  .hyp e1820_f110,
  .explode 176 179 (.mem (.add (.mul e1820_t301 e1820_t301) e1820_t17) 0),
  .hyp (.mem (.add (.mul e1820_t301 e1820_t301) e1820_t17) 0),
  .cases 178 179 180 181 181,
  .specN 18 (.var 24920),
  .specN 183 (.var 24921),
  .specN 184 (.var 24922),
  .specN 185 (.var 24923),
  .specN 186 (.var 24924),
  .specN 187 (.succ (.var 24928)),
  .specN 188 (.var 24929),
  .specN 189 .zero,
  .hyp (.or (.not e1820_f104) (.or (.not e1820_f106) (.not e1820_f109))),
  .hyp (.not e1820_f104),
  .explode 125 192 e1820_f111,
  .hyp (.or (.not e1820_f106) (.not e1820_f109)),
  .hyp (.not e1820_f106),
  .explode 150 195 e1820_f111,
  .hyp (.not e1820_f109),
  .explode 175 197 e1820_f111,
  .cases 194 195 196 197 198,
  .cases 191 192 193 194 199,
  .hyp e1820_f111,
  .cases 190 191 200 201 201,
  .specN 14 (.var 24920),
  .specN 203 (.var 24921),
  .specN 204 (.var 24922),
  .specN 205 (.var 24923),
  .specN 206 (.var 24924),
  .specN 207 (.var 24925),
  .specN 208 .zero,
  .specN 209 .zero,
  .hyp (.or (.not e1820_f89) e1820_f112),
  .hyp (.not e1820_f89),
  .explode 22 212 e1820_f113,
  .hyp e1820_f112,
  .hyp (.not e1820_f111),
  .explode 202 215 e1820_f113,
  .hyp (.not (.mem (.add (.mul e1820_t301 e1820_t301) e1820_t17) 0)),
  .explode 182 217 e1820_f113,
  .cases 214 215 216 217 218,
  .cases 211 212 213 214 219,
  .hyp e1820_f113,
  .cases 210 211 220 221 221,
  .specN 19 (.var 24920),
  .specN 223 (.var 24921),
  .specN 224 (.var 24922),
  .specN 225 (.var 24923),
  .specN 226 (.var 24924),
  .hyp (.not e1820_f88),
  .explode 21 228 e1820_f114,
  .hyp e1820_f114,
  .cases 227 228 229 230 230,
  .specN 20 (.var 24920),
  .specN 232 (.var 24921),
  .specN 233 (.var 24922),
  .specN 234 (.var 24923),
  .specN 235 (.var 24924),
  .specN 236 (.succ .zero),
  .specN 237 .zero,
  .hyp (.or (.not e1820_f114) (.not e1820_f113)),
  .hyp (.not e1820_f114),
  .explode 231 240 (.eq (.succ .zero) .zero),
  .hyp (.not e1820_f113),
  .explode 222 242 (.eq (.succ .zero) .zero),
  .cases 239 240 241 242 243,
  .hyp (.eq (.succ .zero) .zero),
  .cases 238 239 244 245 245,
  .succnonzero,
  .specN 247 .zero,
  .notintro 28 246 248,
  .em e1820_f94,
  .hyp (.not e1820_f94),
  .orright 249 (.not e1820_f94),
  .orleft 251 (.not e1820_f95),
  .cases 250 27 252 251 253,
  .em e1820_f93,
  .hyp (.not e1820_f93),
  .orright 254 (.not e1820_f93),
  .orleft 256 (.or (.not e1820_f94) (.not e1820_f95)),
  .cases 255 26 257 256 258,
  .em e1820_f92,
  .hyp (.not e1820_f92),
  .orright 259 (.not e1820_f92),
  .orleft 261 e1820_f115,
  .cases 260 25 262 261 263,
  .em e1820_f91,
  .hyp (.not e1820_f91),
  .orright 264 (.not e1820_f91),
  .orleft 266 (.or (.not e1820_f92) e1820_f115),
  .cases 265 24 267 266 268,
  .em e1820_f90,
  .hyp (.not e1820_f90),
  .orright 269 (.not e1820_f90),
  .orleft 271 (.or (.not e1820_f91) (.or (.not e1820_f92) e1820_f115)),
  .cases 270 23 272 271 273,
  .em e1820_f89,
  .hyp (.not e1820_f89),
  .orright 274 (.not e1820_f89),
  .orleft 276 e1820_f116,
  .cases 275 22 277 276 278,
  .em e1820_f88,
  .hyp (.not e1820_f88),
  .orright 279 (.not e1820_f88),
  .orleft 281 (.or (.not e1820_f89) e1820_f116),
  .cases 280 21 282 281 283,
  .genN 284 24931,
  .genN 285 24930,
  .genN 286 24929,
  .genN 287 24928,
  .genN 288 24927,
  .genN 289 24926,
  .genN 290 24925,
  .genN 291 24924,
  .genN 292 24923,
  .genN 293 24922,
  .genN 294 24921,
  .genN 295 24920,
  .intro 20 296,
  .intro 19 297,
  .intro 18 298,
  .intro 17 299,
  .intro 16 300,
  .intro 15 301,
  .intro 14 302,
  .intro 13 303,
  .intro 12 304,
  .intro 11 305,
  .intro 10 306,
  .intro 9 307,
  .intro 8 308,
  .intro 7 309,
  .intro 6 310,
  .intro 5 311,
  .intro 4 312,
  .intro 3 313,
  .intro 2 314,
  .intro 1 315,
  .intro 0 316,
  .genS 317 0
]
def e11_symbolic_target : ProtocolC.VerifiedReplay.Formula := e1820_f143
abbrev e11_symbolic_concl : ProtocolC.VerifiedReplay.Formula := e11_symbolic_target
def e11_symbolic_stats : LineStats := ⟨326, 164088232, 164088232, true⟩
private theorem e11_symbolic_analyzeFused : analyzeFused e11_symbolic_dag = some (e11_symbolic_concl, e11_symbolic_stats) := rfl
theorem e11_symbolic_analyzeDed : analyzeDed e11_symbolic_dag = some (e11_symbolic_concl, e11_symbolic_stats) :=
  analyzeFused_sound e11_symbolic_analyzeFused
theorem e11_symbolic_checkDed : ProtocolC.VerifiedReplay.checkDed e11_symbolic_dag = some e11_symbolic_concl :=
  analyzeDed_implies_checkDed e11_symbolic_analyzeDed
theorem e11_symbolic_dagArithInd : dagArithInd e11_symbolic_dag = true :=
  analyzeDed_implies_dagArithInd e11_symbolic_analyzeDed
theorem e11_symbolic_noShadow_check : checkLinesNoShadow e11_symbolic_dag = true :=
  analyzeDed_implies_checkLinesNoShadow e11_symbolic_analyzeDed rfl
theorem e11_symbolic_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public e11_symbolic_dag e11_symbolic_concl e11_symbolic_checkDed e11_symbolic_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed e11_symbolic_dag e11_symbolic_concl e11_symbolic_checkDed e11_symbolic_dagArithInd e11_symbolic_noShadow_check
def e11_symbolic_rwProof_via_noShadowBridge :=
  compileCheckDed_certified_of_noShadow e11_symbolic_dag e11_symbolic_concl e11_symbolic_checkDed e11_symbolic_dagArithInd e11_symbolic_noShadow_check
theorem e11_symbolic_nnfPos : vrNnfLen e11_symbolic_target .pos = 14317096 := rfl
theorem e11_symbolic_nnfNeg : vrNnfLen e11_symbolic_target .neg = 14317097 := rfl
theorem e11_symbolic_vrAsciiLen : vrAsciiLen e11_symbolic_target = 14317105 := rfl
theorem e11_symbolic_closed : e11_symbolic_target.isClosed = true := rfl
theorem e11_symbolic_noShadowForm : vrFormNoShadow e11_symbolic_target = true :=
  analyzeDed_implies_vrFormNoShadow e11_symbolic_analyzeDed rfl

end ProtocolC.E11Phase18NodesRW

