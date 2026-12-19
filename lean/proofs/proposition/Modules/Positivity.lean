import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open Matrix
open scoped BigOperators Matrix ComplexOrder

abbrev LuderC.Mat := Matrix (Fin 2) (Fin 2) ℂ

def LuderC.Positive (M : LuderC.Mat) : Prop :=
  (∀ i j, M i j = star (M j i)) ∧
    ∀ v : Fin 2 → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * M i j * v j).re

def LuderC.Density (M : LuderC.Mat) : Prop := LuderC.Positive M ∧ M.trace = 1

def LuderC.eval (ρ A : LuderC.Mat) : ℝ := (Matrix.trace (ρ * A)).re

theorem LuderC.positive_iff (M : LuderC.Mat) :
    LuderC.Positive M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have he (v : Fin 2 → ℂ) :
      ∑ i, ∑ j, star (v i) * M i j * v j = star v ⬝ᵥ (M *ᵥ v) := by
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
  simp only [LuderC.Positive, he]
  constructor
  · rintro ⟨hH, hR⟩
    have hHerm : M.IsHermitian := by
      ext i j
      exact (hH i j).symm
    refine ⟨hHerm, fun v => ?_⟩
    have hself : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
      nth_rw 1 [star_dotProduct]
      rw [star_mulVec, hHerm.eq]
      rw [← dotProduct_mulVec]
      simp only [star_star]
    exact Complex.nonneg_iff.mpr ⟨hR v, by
      have H := congrArg Complex.im hself
      change -(star v ⬝ᵥ (M *ᵥ v)).im = (star v ⬝ᵥ (M *ᵥ v)).im at H
      linarith⟩
  · rintro ⟨hH, hR⟩
    exact ⟨fun i j => (congrFun (congrFun hH.eq i) j).symm,
      fun v => (Complex.nonneg_iff.mp (hR v)).1⟩

theorem LuderC.diag_real (M : LuderC.Mat) (h : LuderC.Positive M) (i : Fin 2) :
    (M i i).im = 0 := by
  have he := congrArg Complex.im (h.1 i i)
  change (M i i).im = -(M i i).im at he
  linarith

theorem LuderC.qform_real (M : LuderC.Mat) (h : LuderC.Positive M) (v : Fin 2 → ℂ) :
    (∑ i, ∑ j, star (v i) * M i j * v j).re =
      (M 0 0).re * ((v 0).re^2 + (v 0).im^2) +
      2 * ((M 0 1).re * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
        (M 0 1).im * ((v 0).im * (v 1).re - (v 0).re * (v 1).im)) +
      (M 1 1).re * ((v 1).re^2 + (v 1).im^2) := by
  have h10 : M 1 0 = star (M 0 1) := h.1 1 0
  simp only [Fin.sum_univ_two, h10, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, LuderC.diag_real M h]
  ring

theorem LuderC.diagonals_nonneg (M : LuderC.Mat) (h : LuderC.Positive M) :
    0 ≤ (M 0 0).re ∧ 0 ≤ (M 1 1).re := by
  have ha := h.2 ![1,0]
  have hd := h.2 ![0,1]
  rw [LuderC.qform_real M h] at ha hd
  exact ⟨by simpa using ha, by simpa using hd⟩

theorem LuderC.entries_psd (M : LuderC.Mat) (h : LuderC.Positive M) :
    (M 0 1).re^2 + (M 0 1).im^2 ≤ (M 0 0).re * (M 1 1).re := by
  let a := (M 0 0).re
  let d := (M 1 1).re
  let x := (M 0 1).re
  let y := (M 0 1).im
  have ha : 0 ≤ a := (LuderC.diagonals_nonneg M h).1
  have hd : 0 ≤ d := (LuderC.diagonals_nonneg M h).2
  change x^2 + y^2 ≤ a*d
  by_cases hapos : 0 < a
  · have he := h.2 ![⟨-x,-y⟩, (a : ℂ)]
    rw [LuderC.qform_real M h] at he
    change 0 ≤ a*((-x)^2+(-y)^2) + 2*(x*((-x)*a+(-y)*0)+y*((-y)*a-(-x)*0))
      + d*(a^2+0^2) at he
    have hp : 0 ≤ a * (a*d-(x^2+y^2)) := by nlinarith only [he]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hapos)
  have haz : a = 0 := le_antisymm (le_of_not_gt hapos) ha
  by_contra! hpos
  have hs : 0 < x^2+y^2 := by simpa [haz] using hpos
  let t := (d+1)/(2*(x^2+y^2))
  have ht : 2*t*(x^2+y^2) = d+1 := by
    dsimp [t]
    field_simp
  have he := h.2 ![⟨-t*x,-t*y⟩, 1]
  rw [LuderC.qform_real M h] at he
  change 0 ≤ a*((-t*x)^2+(-t*y)^2) + 2*(x*((-t*x)*1+(-t*y)*0)+y*((-t*y)*1-(-t*x)*0))
    + d*(1^2+0^2) at he
  simp only [haz, zero_mul, zero_add] at he
  nlinarith only [ht,he]

theorem LuderC.eval_entries (ρ A : LuderC.Mat) (hρ : LuderC.Positive ρ)
    (hA : LuderC.Positive A) :
    LuderC.eval ρ A = (ρ 0 0).re * (A 0 0).re + (ρ 1 1).re * (A 1 1).re +
      2*((ρ 0 1).re*(A 0 1).re+(ρ 0 1).im*(A 0 1).im) := by
  have hρ10 : ρ 1 0 = star (ρ 0 1) := hρ.1 1 0
  have hA10 : A 1 0 = star (A 0 1) := hA.1 1 0
  unfold LuderC.eval
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    hρ10, hA10, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, LuderC.diag_real ρ hρ, LuderC.diag_real A hA]
  ring

theorem LuderC.eval_nonneg {ρ A : LuderC.Mat} (hρ : LuderC.Positive ρ)
    (hA : LuderC.Positive A) : 0 ≤ LuderC.eval ρ A := by
  rw [LuderC.eval_entries ρ A hρ hA]
  let a := (ρ 0 0).re
  let d := (ρ 1 1).re
  let x := (ρ 0 1).re
  let y := (ρ 0 1).im
  let b := (A 0 0).re
  let e := (A 1 1).re
  let u := (A 0 1).re
  let v := (A 0 1).im
  change 0 ≤ a*b+d*e+2*(x*u+y*v)
  have ha : 0 ≤ a := (LuderC.diagonals_nonneg ρ hρ).1
  have hd : 0 ≤ d := (LuderC.diagonals_nonneg ρ hρ).2
  have he : 0 ≤ e := (LuderC.diagonals_nonneg A hA).2
  have hdet : x^2+y^2 ≤ a*d := LuderC.entries_psd ρ hρ
  by_cases hp : 0 < a
  · have htest := hA.2 ![(a : ℂ),⟨x,-y⟩]
    rw [LuderC.qform_real A hA] at htest
    change 0 ≤ b*(a^2+0^2) + 2*(u*(a*x+0*(-y))+v*(0*x-a*(-y))) + e*(x^2+(-y)^2)
      at htest
    have hdiff := mul_nonneg he (sub_nonneg.mpr hdet)
    have hmul : 0 ≤ a*(a*b+d*e+2*(x*u+y*v)) := by
      nlinarith only [htest,hdiff]
    exact nonneg_of_mul_nonneg_right hmul hp
  have haz : a = 0 := le_antisymm (le_of_not_gt hp) ha
  rw [haz, zero_mul] at hdet
  have hx : x = 0 := by
    by_contra hx
    linarith [sq_pos_of_ne_zero hx, sq_nonneg y]
  have hy : y = 0 := by
    by_contra hy
    linarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  simpa [haz,hx,hy] using mul_nonneg hd he

theorem LuderC.eval_sub (ρ A B : LuderC.Mat) :
    LuderC.eval ρ (A - B) = LuderC.eval ρ A - LuderC.eval ρ B := by
  simp [LuderC.eval, mul_sub]

theorem LuderC.eval_add (ρ A B : LuderC.Mat) :
    LuderC.eval ρ (A + B) = LuderC.eval ρ A + LuderC.eval ρ B := by
  simp [LuderC.eval, mul_add]

theorem LuderC.eval_neg (ρ A : LuderC.Mat) :
    LuderC.eval ρ (-A) = -LuderC.eval ρ A := by
  simp [LuderC.eval]

theorem LuderC.eval_sum {ι : Type*} (s : Finset ι) (ρ : LuderC.Mat)
    (A : ι → LuderC.Mat) :
    LuderC.eval ρ (∑ i ∈ s, A i) = ∑ i ∈ s, LuderC.eval ρ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LuderC.eval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LuderC.eval_add, ih]

theorem LuderC.abs_sum_le {ι : Type*} [Fintype ι] (ρ : LuderC.Mat)
    (D : ι → LuderC.Mat) {c : ℝ} (hρ : LuderC.Density ρ)
    (hD : ∀ s : ι → Bool, LuderC.Positive ((c : ℂ) • (1 : LuderC.Mat) -
        ∑ i, if s i then D i else -D i)) :
    ∑ i, |LuderC.eval ρ (D i)| ≤ c := by
  let s (i : ι) := decide (0 ≤ LuderC.eval ρ (D i))
  have hm := LuderC.eval_nonneg hρ.1 (hD s)
  have hcn : LuderC.eval ρ ((c : ℂ) • (1 : LuderC.Mat)) = c := by
    simp [LuderC.eval, hρ.2]
  rw [LuderC.eval_sub, hcn, LuderC.eval_sum, sub_nonneg] at hm
  convert hm using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ LuderC.eval ρ (D i)
  · simp [s,h,abs_of_nonneg h]
  · simp [s,h,abs_of_neg (lt_of_not_ge h), LuderC.eval_neg]
