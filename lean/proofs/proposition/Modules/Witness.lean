import Casts

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

noncomputable def LuderC.E (a : Fin 3) : LuderC.Mat := LuderC.castMat (LuderQ.EMat a)

noncomputable def LuderC.F (a : Fin 3) : LuderC.Mat := LuderC.castMat (LuderQ.FMat a)

noncomputable def LuderC.root (A : Matrix (Fin 2) (Fin 2) ℚ) : LuderC.Mat :=
  ((Real.sqrt (A.trace : ℝ) : ℝ)⁻¹ : ℝ) • LuderC.castMat A

noncomputable def LuderC.R (a : Fin 3) : LuderC.Mat := LuderC.root (LuderQ.EMat a)

noncomputable def LuderC.S (a : Fin 3) : LuderC.Mat := LuderC.root (LuderQ.FMat a)

def LuderC.mergeMap (a : Fin 3) : Fin 2 := if a = 2 then 1 else 0

noncomputable def LuderC.merge (a : Fin 2) : LuderC.Mat :=
  ∑ b : Fin 3, if LuderC.mergeMap b = a then LuderC.E b else 0

noncomputable def LuderC.U (a : Fin 2) : LuderC.Mat :=
  if a = 0 then LuderC.castMat LuderQ.mergedRoot else LuderC.R 2

theorem LuderQ.E_data : ∀ a : Fin 3,
    LuderQ.psdTest (LuderQ.EMat a) = true ∧
    0 < (LuderQ.EMat a).trace ∧
    LuderQ.EMat a * LuderQ.EMat a = (LuderQ.EMat a).trace • LuderQ.EMat a := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · rw [LuderQ.test_iff]
    fin_cases a <;> norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]
  · fin_cases a <;> norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]
  · ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]

theorem LuderQ.F_data : ∀ a : Fin 3,
    LuderQ.psdTest (LuderQ.FMat a) = true ∧
    0 < (LuderQ.FMat a).trace ∧
    LuderQ.FMat a * LuderQ.FMat a = (LuderQ.FMat a).trace • LuderQ.FMat a := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · rw [LuderQ.test_iff]
    fin_cases a <;> norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]
  · fin_cases a <;> norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]
  · ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [LuderQ.EMat, LuderQ.FMat, LuderQ.merged, LuderQ.mergedRoot,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.empty_val', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, smul_eq_mul]

theorem LuderC.E_povm :
    (∀ a, LuderC.Positive (LuderC.E a)) ∧ (∑ a, LuderC.E a) = 1 := by
  refine ⟨fun a => LuderC.cast_psd _ (LuderQ.E_data a).1, ?_⟩
  simp only [LuderC.E, ← map_sum, LuderQ.partition_id.2.1, map_one]

theorem LuderC.F_povm :
    (∀ a, LuderC.Positive (LuderC.F a)) ∧ (∑ a, LuderC.F a) = 1 := by
  refine ⟨fun a => LuderC.cast_psd _ (LuderQ.F_data a).1, ?_⟩
  simp only [LuderC.F, ← map_sum, LuderQ.partition_id.2.2, map_one]

theorem LuderC.positive_real_smul (c : ℝ) (hc : 0 ≤ c) {A : LuderC.Mat}
    (hA : LuderC.Positive A) : LuderC.Positive (c • A) := by
  constructor
  · intro i j
    simp only [Matrix.smul_apply, Complex.real_smul, star_mul, Complex.star_def,
      Complex.conj_ofReal, hA.1 i j]
    exact mul_comm _ _
  · intro v
    have he : (∑ i, ∑ j, star (v i) * (c • A) i j * v j : ℂ) =
        (c : ℂ) * ∑ i, ∑ j, star (v i) * A i j * v j := by
      simp only [Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (hA.2 v)

theorem LuderC.root_sandwich (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h : 0 < A.trace) (B : LuderC.Mat) :
    LuderC.root A * B * LuderC.root A =
      (↑(A.trace⁻¹) : ℂ) • (LuderC.castMat A * B * LuderC.castMat A) := by
  have hR : 0 < (A.trace : ℝ) := by exact_mod_cast h
  have hs := Real.mul_self_sqrt hR.le
  have hi : (Real.sqrt (A.trace : ℝ))⁻¹ * (Real.sqrt (A.trace : ℝ))⁻¹ =
      (A.trace : ℝ)⁻¹ := by rw [← mul_inv, hs]
  rw [LuderC.root, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc]
  have hc : (↑(A.trace⁻¹) : ℂ) =
      ((Real.sqrt (A.trace : ℝ))⁻¹ * (Real.sqrt (A.trace : ℝ))⁻¹ : ℝ) := by
    rw [hi]
    push_cast
    rfl
  rw [hc]
  rfl

theorem LuderC.root_family (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h : LuderQ.psdTest A = true ∧ 0 < A.trace ∧ A * A = A.trace • A) :
    LuderC.Positive (LuderC.root A) ∧ LuderC.root A * LuderC.root A = LuderC.castMat A := by
  refine ⟨LuderC.positive_real_smul _ (by positivity) (LuderC.cast_psd A h.1), ?_⟩
  have H := LuderC.root_sandwich A h.2.1 1
  simp only [mul_one] at H
  rw [H, ← map_mul, h.2.2, ← LuderC.cast_smul, smul_smul]
  rw [inv_mul_cancel₀ h.2.1.ne', one_smul]

theorem LuderC.merge_zero : LuderC.merge 0 = LuderC.castMat LuderQ.merged := by
  simp only [LuderC.merge, Fin.sum_univ_three, add_assoc]
  have h0 : LuderC.mergeMap 0 = 0 := rfl
  have h1 : LuderC.mergeMap 1 = 0 := rfl
  have h2 : LuderC.mergeMap 2 ≠ 0 := by decide
  change (if LuderC.mergeMap 0 = 0 then LuderC.E 0 else 0) +
      ((if LuderC.mergeMap 1 = 0 then LuderC.E 1 else 0) +
       (if LuderC.mergeMap 2 = 0 then LuderC.E 2 else 0)) = _
  simp [h0,h1,h2,LuderC.E,← map_add,LuderQ.partition_id.1]

theorem LuderC.merge_one : LuderC.merge 1 = LuderC.E 2 := by
  simp only [LuderC.merge, Fin.sum_univ_three, add_assoc]
  have h0 : LuderC.mergeMap 0 ≠ 1 := by decide
  have h1 : LuderC.mergeMap 1 ≠ 1 := by decide
  have h2 : LuderC.mergeMap 2 = 1 := rfl
  change (if LuderC.mergeMap 0 = 1 then LuderC.E 0 else 0) +
      ((if LuderC.mergeMap 1 = 1 then LuderC.E 1 else 0) +
       (if LuderC.mergeMap 2 = 1 then LuderC.E 2 else 0)) = _
  simp [h0,h1,h2]

theorem LuderC.merge_surj : Function.Surjective LuderC.mergeMap := by
  intro a
  fin_cases a
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩

theorem LuderC.U_family (a : Fin 2) :
    LuderC.Positive (LuderC.U a) ∧ LuderC.U a * LuderC.U a = LuderC.merge a := by
  fin_cases a
  · change LuderC.Positive (LuderC.castMat LuderQ.mergedRoot) ∧
      LuderC.castMat LuderQ.mergedRoot * LuderC.castMat LuderQ.mergedRoot = LuderC.merge 0
    refine ⟨LuderC.cast_psd _ LuderQ.merged_psd_test, ?_⟩
    rw [← map_mul,LuderQ.merged_root_id,LuderC.merge_zero]
  · change LuderC.Positive (LuderC.R 2) ∧
      LuderC.R 2 * LuderC.R 2 = LuderC.merge 1
    rw [LuderC.merge_one]
    exact LuderC.root_family _ (LuderQ.E_data 2)
