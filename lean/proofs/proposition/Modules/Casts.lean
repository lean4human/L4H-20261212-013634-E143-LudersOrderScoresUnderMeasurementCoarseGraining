import CertificateComputation
import Positivity

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

noncomputable def LuderC.castMat : Matrix (Fin 2) (Fin 2) ℚ →+* LuderC.Mat :=
  (Rat.castHom ℂ).mapMatrix

theorem LuderC.cast_apply (A : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) :
    LuderC.castMat A i j = (A i j : ℂ) := rfl

theorem LuderC.cast_smul (c : ℚ) (A : Matrix (Fin 2) (Fin 2) ℚ) :
    LuderC.castMat (c • A) = (c : ℂ) • LuderC.castMat A := by
  ext i j
  simp only [LuderC.cast_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul]

theorem LuderC.trace_cast (A : Matrix (Fin 2) (Fin 2) ℚ) :
    (LuderC.castMat A).trace = (A.trace : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, LuderC.cast_apply, Rat.cast_sum]

theorem LuderC.eval_qform (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h : A 0 1 = A 1 0) (v : Fin 2 → ℂ) :
    (∑ i, ∑ j, star (v i) * LuderC.castMat A i j * v j : ℂ).re =
      (A 0 0 : ℝ) * ((v 0).re ^ 2 + (v 0).im ^ 2) +
      2 * (A 0 1 : ℝ) * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      (A 1 1 : ℝ) * ((v 1).re ^ 2 + (v 1).im ^ 2) := by
  simp only [Fin.sum_univ_two, LuderC.cast_apply, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ratCast_re, Complex.ratCast_im, ← h]
  ring

theorem LuderC.scalar_psd {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : b ^ 2 ≤ a*c) (x y : ℝ) : 0 ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  by_cases haz : a = 0
  · have hb : b = 0 := by
      by_contra hbn
      have H := sq_pos_of_ne_zero hbn
      simp [haz] at hd
      exact hbn hd
    simp [haz,hb, mul_nonneg hc (sq_nonneg y)]
  · have hap := lt_of_le_of_ne ha (Ne.symm haz)
    have hprod : 0 ≤ a * (a*x^2 + 2*b*x*y + c*y^2) := calc
      0 ≤ (a*x + b*y)^2 + (a*c-b^2)*y^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))
      _ = _ := by ring
    exact nonneg_of_mul_nonneg_right hprod hap

theorem LuderC.cast_psd (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h : LuderQ.psdTest A = true) : LuderC.Positive (LuderC.castMat A) := by
  obtain ⟨hs,ha,hc,hd⟩ := (LuderQ.test_iff A).mp h
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [LuderC.cast_apply, hs]
  · intro v
    rw [LuderC.eval_qform A hs v]
    have ha' : 0 ≤ (A 0 0 : ℝ) := by exact_mod_cast ha
    have hc' : 0 ≤ (A 1 1 : ℝ) := by exact_mod_cast hc
    have hd' : (A 0 1 : ℝ)^2 ≤ (A 0 0 : ℝ)*(A 1 1 : ℝ) := by
      rw [← hs, ← pow_two, sub_nonneg] at hd
      exact_mod_cast hd
    have hreal := LuderC.scalar_psd ha' hc' hd' (v 0).re (v 1).re
    have himag := LuderC.scalar_psd ha' hc' hd' (v 0).im (v 1).im
    have ht := add_nonneg hreal himag
    convert ht using 1
    ring

theorem LuderC.slack_psd (s : Fin 3 × Fin 3 → Bool) :
    LuderC.Positive ((13 / 50 : ℂ) • (1 : LuderC.Mat) -
      ∑ p : Fin 3 × Fin 3,
        if s p then LuderC.castMat (LuderQ.fine p.1 p.2) else -LuderC.castMat (LuderQ.fine p.1 p.2)) := by
  have h := LuderC.cast_psd _ (LuderQ.slack_test s)
  unfold LuderQ.slack LuderQ.signed at h
  rw [map_sub, LuderC.cast_smul, map_one, map_sum] at h
  norm_num at h
  convert h using 2
  apply Finset.sum_congr rfl
  intro p _
  cases s p <;> simp
