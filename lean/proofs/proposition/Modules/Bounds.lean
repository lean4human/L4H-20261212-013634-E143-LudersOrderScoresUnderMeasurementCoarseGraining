import Witness

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

noncomputable def LuderC.TV {m n : ℕ} (E R : Fin m → LuderC.Mat) (F S : Fin n → LuderC.Mat)
    (ρ : LuderC.Mat) : ℝ :=
  (∑ p : Fin m × Fin n,
    |LuderC.eval ρ (R p.1 * F p.2 * R p.1) - LuderC.eval ρ (S p.2 * E p.1 * S p.2)|) / 2

theorem LuderC.fine_diff (a b : Fin 3) :
    LuderC.R a * LuderC.F b * LuderC.R a -
      LuderC.S b * LuderC.E a * LuderC.S b = LuderC.castMat (LuderQ.fine a b) := by
  unfold LuderC.R LuderC.S
  rw [LuderC.root_sandwich _ (LuderQ.E_data a).2.1,
      LuderC.root_sandwich _ (LuderQ.F_data b).2.1]
  simp only [LuderC.E,LuderC.F,LuderQ.fine,map_sub,LuderC.cast_smul,map_mul]

theorem LuderC.coarse_diff (a : Fin 2) (b : Fin 3) :
    LuderC.U a * LuderC.F b * LuderC.U a -
      LuderC.S b * LuderC.merge a * LuderC.S b = LuderC.castMat (LuderQ.coarse a b) := by
  fin_cases a
  · change LuderC.castMat LuderQ.mergedRoot * LuderC.F b * LuderC.castMat LuderQ.mergedRoot -
      LuderC.root (LuderQ.FMat b) * LuderC.merge 0 * LuderC.root (LuderQ.FMat b) =
        LuderC.castMat (LuderQ.coarse 0 b)
    rw [LuderC.merge_zero,LuderC.root_sandwich _ (LuderQ.F_data b).2.1]
    simp [LuderQ.coarse,LuderC.F,LuderC.cast_smul]
  · change LuderC.R 2 * LuderC.F b * LuderC.R 2 -
      LuderC.S b * LuderC.merge 1 * LuderC.S b = LuderC.castMat (LuderQ.coarse 1 b)
    rw [LuderC.merge_one,LuderC.fine_diff]
    rfl

noncomputable def LuderC.ρ₀ : LuderC.Mat := !![1,0;0,0]

theorem LuderC.ρ₀_density : LuderC.Density LuderC.ρ₀ := by
  have h : LuderQ.psdTest (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) ℚ) = true := by
    decide +kernel
  have he : LuderC.castMat (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) ℚ) = LuderC.ρ₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LuderC.cast_apply,LuderC.ρ₀]
  refine ⟨?_, by simp [LuderC.ρ₀, Matrix.trace_fin_two]⟩
  rw [← he]
  exact LuderC.cast_psd _ h

theorem LuderC.eval_ρ₀ (A : LuderC.Mat) : LuderC.eval LuderC.ρ₀ A = (A 0 0).re := by
  simp [LuderC.eval,LuderC.ρ₀,Matrix.trace_fin_two,Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem LuderC.coarse_value :
    LuderC.TV LuderC.merge LuderC.U LuderC.F LuderC.S LuderC.ρ₀ =
      (3450086 / 26304525 : ℝ) := by
  unfold LuderC.TV
  simp only [← LuderC.eval_sub, LuderC.coarse_diff]
  simp only [LuderC.eval_ρ₀, LuderC.cast_apply, Complex.ratCast_re]
  have h := congrArg (fun q : ℚ => (q : ℝ)) LuderQ.coarse_value
  push_cast at h
  exact h

theorem LuderC.fine_bound (ρ : LuderC.Mat) (hρ : LuderC.Density ρ) :
    LuderC.TV LuderC.E LuderC.R LuderC.F LuderC.S ρ ≤ 13 / 100 := by
  unfold LuderC.TV
  simp only [← LuderC.eval_sub, LuderC.fine_diff]
  have H := LuderC.abs_sum_le ρ (fun p : Fin 3 × Fin 3 =>
      LuderC.castMat (LuderQ.fine p.1 p.2)) hρ (c := (13 / 50 : ℝ)) (fun s => by
        push_cast
        exact LuderC.slack_psd s)
  linarith
