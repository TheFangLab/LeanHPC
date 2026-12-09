/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

Axiom audit of the headline theorems.  Building this file fails if any of them
depends on `sorryAx`, `Lean.ofReduceBool` (native_decide) or a user axiom.
-/
import LeanHPC

namespace LeanHPC.Audit
open LeanHPC.Util

-- MiniC semantics
#assert_axioms LeanHPC.C.CExec.det
-- Verified backend (IR → MiniC)
#assert_axioms LeanHPC.Compiler.compileExpr_correct
#assert_axioms LeanHPC.Compiler.compileStmt_correct
#assert_axioms LeanHPC.Compiler.compileFunc_correct

-- Specification
#assert_axioms LeanHPC.Spec.editDist_isEditDistance
#assert_axioms LeanHPC.Spec.dpMat_succ_succ
-- Kernels
#assert_axioms LeanHPC.Kernels.DP.editDP_run
#assert_axioms LeanHPC.Kernels.DP.editDP_C
#assert_axioms LeanHPC.Kernels.DP.editDP_compiles

#assert_axioms LeanHPC.Algo.Myers.blockStep_correct
#assert_axioms LeanHPC.Kernels.Myers.myers_run
#assert_axioms LeanHPC.Kernels.Myers.myers_C
#assert_axioms LeanHPC.Kernels.Myers.myers_compiles
#assert_axioms LeanHPC.Algo.Myers.blockStep_correct_gen
#assert_axioms LeanHPC.Algo.Myers.BE_final
#assert_axioms LeanHPC.Kernels.Myers.band_round
#assert_axioms LeanHPC.Kernels.Myers.myersBand_run
#assert_axioms LeanHPC.Kernels.Myers.myersBand_C
#assert_axioms LeanHPC.Kernels.Myers.myersBand_compiles
#assert_axioms LeanHPC.Algo.Myers.colP_step
#assert_axioms LeanHPC.Algo.Myers.no_rel_far
#assert_axioms LeanHPC.Kernels.Myers.prune_column_step
#assert_axioms LeanHPC.Kernels.Myers.prune_round
#assert_axioms LeanHPC.Kernels.Myers.myersPrune_run
#assert_axioms LeanHPC.Kernels.Myers.myersPrune_C
#assert_axioms LeanHPC.Kernels.Myers.myersPrune_compiles
#assert_axioms LeanHPC.Kernels.Myers.lane_step
#assert_axioms LeanHPC.Kernels.Myers.x8Column_step
#assert_axioms LeanHPC.Kernels.Myers.x8peq_phase
#assert_axioms LeanHPC.Kernels.Myers.myersX8_run
#assert_axioms LeanHPC.Kernels.Myers.myersX8_C
#assert_axioms LeanHPC.Kernels.Myers.myersX8_compiles
#assert_axioms LeanHPC.IR.exec_locals_frame
#assert_axioms LeanHPC.IR.exec_arrs_frame
#assert_axioms LeanHPC.Algo.Myers.trace_subst
#assert_axioms LeanHPC.Kernels.Myers.pathColumn_step
#assert_axioms LeanHPC.Kernels.Myers.tb_active
#assert_axioms LeanHPC.Kernels.Myers.tb_guard
#assert_axioms LeanHPC.Kernels.Myers.myersPath_run
#assert_axioms LeanHPC.Kernels.Myers.myersPath_C
#assert_axioms LeanHPC.Kernels.Myers.myersPath_compiles
-- v2: vectors, early-exit loops, bit builtins
#assert_axioms LeanHPC.Compiler.compileVExpr_correct
#assert_axioms LeanHPC.IR.exec_forCond
#assert_axioms LeanHPC.IR.movemask_cmpeq
#assert_axioms LeanHPC.IR.eqMask_eq_ones
#assert_axioms LeanHPC.IR.ctz_eqMask
#assert_axioms LeanHPC.Kernels.SmokeSimd.IsLcp.unique
#assert_axioms LeanHPC.Kernels.SmokeSimd.lcp_run
#assert_axioms LeanHPC.Kernels.SmokeSimd.lcp_C
#assert_axioms LeanHPC.Kernels.SmokeSimd.lcp_compiles
#assert_axioms LeanHPC.Kernels.SmokeSimd.wfa_run
#assert_axioms LeanHPC.Kernels.SmokeSimd.wfa_C
#assert_axioms LeanHPC.Kernels.SmokeSimd.wfa_compiles
-- Test oracle
#assert_axioms LeanHPC.IR.Fast.run_eq

end LeanHPC.Audit
