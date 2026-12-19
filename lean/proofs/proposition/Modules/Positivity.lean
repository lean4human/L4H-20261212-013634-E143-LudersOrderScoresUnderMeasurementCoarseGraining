import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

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

theorem LuderC.eval_nonneg {ρ A : LuderC.Mat} (hρ : LuderC.Positive ρ)
    (hA : LuderC.Positive A) : 0 ≤ LuderC.eval ρ A := by
  have hp := (LuderC.positive_iff ρ).mp hρ
  have hA' := (LuderC.positive_iff A).mp hA
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  unfold LuderC.eval
  change 0 ≤ ((Rᴴ * R * A).trace).re
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hA'.mul_mul_conjTranspose_same R).trace_nonneg).1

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
