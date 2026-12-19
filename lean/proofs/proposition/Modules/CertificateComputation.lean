import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

def LuderQ.EMat (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℚ :=
  let x : Fin 3 → ℚ := ![-6 / 23, 18 / 23, 13 / 23]
  let y : Fin 3 → ℚ := ![3 / 23, 14 / 23, -18 / 23]
  !![x a * x a, x a * y a; x a * y a, y a * y a]

def LuderQ.FMat (b : Fin 3) : Matrix (Fin 2) (Fin 2) ℚ :=
  let x : Fin 3 → ℚ := ![10 / 15, 11 / 15, -2 / 15]
  let y : Fin 3 → ℚ := ![-10 / 15, 10 / 15, 5 / 15]
  !![x b * x b, x b * y b; x b * y b, y b * y b]

def LuderQ.effect (A : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (A.trace)⁻¹ • A

def LuderQ.fine (a b : Fin 3) : Matrix (Fin 2) (Fin 2) ℚ :=
  (LuderQ.EMat a).trace⁻¹ • (LuderQ.EMat a * LuderQ.FMat b * LuderQ.EMat a) -
  (LuderQ.FMat b).trace⁻¹ • (LuderQ.FMat b * LuderQ.EMat a * LuderQ.FMat b)

def LuderQ.merged : Matrix (Fin 2) (Fin 2) ℚ := 1 - LuderQ.EMat 2

def LuderQ.mergedRoot : Matrix (Fin 2) (Fin 2) ℚ := 1 - (23 / 29 : ℚ) • LuderQ.EMat 2

def LuderQ.coarse (a : Fin 2) (b : Fin 3) : Matrix (Fin 2) (Fin 2) ℚ :=
  if a = 0 then LuderQ.mergedRoot * LuderQ.FMat b * LuderQ.mergedRoot -
    (LuderQ.FMat b).trace⁻¹ • (LuderQ.FMat b * LuderQ.merged * LuderQ.FMat b)
  else LuderQ.fine 2 b

def LuderQ.signed (s : Fin 3 × Fin 3 → Bool) : Matrix (Fin 2) (Fin 2) ℚ :=
  ∑ p : Fin 3 × Fin 3, if s p then LuderQ.fine p.1 p.2 else -LuderQ.fine p.1 p.2

def LuderQ.slack (s : Fin 3 × Fin 3 → Bool) : Matrix (Fin 2) (Fin 2) ℚ :=
  (13 / 50 : ℚ) • 1 - LuderQ.signed s

def LuderQ.psdTest (A : Matrix (Fin 2) (Fin 2) ℚ) : Bool :=
  decide (A 0 1 = A 1 0) && decide (0 ≤ A 0 0) && decide (0 ≤ A 1 1) &&
    decide (0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0)

theorem LuderQ.test_iff (A : Matrix (Fin 2) (Fin 2) ℚ) :
    LuderQ.psdTest A = true ↔
      A 0 1 = A 1 0 ∧ 0 ≤ A 0 0 ∧ 0 ≤ A 1 1 ∧
        0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  simp [LuderQ.psdTest, and_assoc]

theorem LuderQ.coarse_value :
    (∑ p : Fin 2 × Fin 3, |LuderQ.coarse p.1 p.2 0 0|) / 2 =
      (3450086 / 26304525 : ℚ) := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, LuderQ.coarse,
    LuderQ.mergedRoot,LuderQ.merged,LuderQ.fine,LuderQ.EMat,LuderQ.FMat,
    Matrix.trace_fin_two,Matrix.mul_fin_two,Matrix.mul_apply,Matrix.one_apply,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMul,dotProduct,smul_eq_mul]

theorem LuderQ.merged_root_id :
    LuderQ.mergedRoot * LuderQ.mergedRoot = LuderQ.merged := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]

theorem LuderQ.merged_psd_test : LuderQ.psdTest LuderQ.mergedRoot = true := by
  rw [LuderQ.test_iff]
  norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]

theorem LuderQ.partition_id :
    LuderQ.EMat 0 + LuderQ.EMat 1 = LuderQ.merged ∧
    (∑ a, LuderQ.EMat a) = 1 ∧ (∑ b, LuderQ.FMat b) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.add_apply, Matrix.sum_apply, LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]

theorem LuderQ.slack_test : ∀ s : Fin 3 × Fin 3 → Bool,
    LuderQ.psdTest (LuderQ.slack s) = true := by
  decide +kernel

theorem LuderQ.merged_psd : LuderQ.psdTest LuderQ.merged = true := by
  rw [LuderQ.test_iff]
  norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]
