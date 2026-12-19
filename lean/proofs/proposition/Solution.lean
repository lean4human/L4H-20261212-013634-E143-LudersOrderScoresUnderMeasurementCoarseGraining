import Target
import Bounds

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

noncomputable def LuderC.TVScore {m n : ℕ} (E R : Fin m → LuderC.Mat) (F S : Fin n → LuderC.Mat) : ℝ :=
  sSup (Set.range fun ρ : {M : LuderC.Mat // LuderC.Density M} => LuderC.TV E R F S ρ.1)

theorem LuderC.record_total {m n : ℕ} (ρ : LuderC.Mat)
    (E R : Fin m → LuderC.Mat) (F : Fin n → LuderC.Mat)
    (hρ : LuderC.Density ρ) (hE : (∑ i, E i) = 1) (hF : (∑ j, F j) = 1)
    (hroot : ∀ i, R i * R i = E i) :
    (∑ p : Fin m × Fin n, LuderC.eval ρ (R p.1 * F p.2 * R p.1)) = 1 := by
  rw [Fintype.sum_prod_type]
  have hs (i : Fin m) : (∑ j : Fin n, LuderC.eval ρ (R i * F j * R i)) =
      LuderC.eval ρ (E i) := by
    rw [← LuderC.eval_sum, ← Finset.sum_mul, ← Finset.mul_sum, hF, mul_one, hroot]
  have ht : (∑ i : Fin m, ∑ j : Fin n, LuderC.eval ρ (R i * F j * R i)) =
      ∑ i, LuderC.eval ρ (E i) := Finset.sum_congr rfl (fun i _ => hs i)
  rw [ht, ← LuderC.eval_sum, hE]
  simp [LuderC.eval,hρ.2]

theorem LuderC.record_nonneg (ρ A R : LuderC.Mat)
    (hρ : LuderC.Density ρ) (hA : LuderC.Positive A) (hR : LuderC.Positive R) :
    0 ≤ LuderC.eval ρ (R * A * R) := by
  apply LuderC.eval_nonneg hρ.1
  apply (LuderC.positive_iff _).mpr
  have h := (LuderC.positive_iff R).mp hR
  simpa only [h.isHermitian.eq] using
    ((LuderC.positive_iff A).mp hA).mul_mul_conjTranspose_same R

theorem LuderC.TV_le_one {m n : ℕ} (E R : Fin m → LuderC.Mat) (F S : Fin n → LuderC.Mat)
    (hE : (∀ i, LuderC.Positive (E i)) ∧ (∑ i, E i) = 1)
    (hF : (∀ j, LuderC.Positive (F j)) ∧ (∑ j, F j) = 1)
    (hR : ∀ i, LuderC.Positive (R i) ∧ R i * R i = E i)
    (hS : ∀ j, LuderC.Positive (S j) ∧ S j * S j = F j)
    (ρ : LuderC.Mat) (hρ : LuderC.Density ρ) : LuderC.TV E R F S ρ ≤ 1 := by
  have hf := LuderC.record_total ρ E R F hρ hE.2 hF.2 (fun i => (hR i).2)
  have hr := LuderC.record_total ρ F S E hρ hF.2 hE.2 (fun j => (hS j).2)
  rw [Fintype.sum_prod_type] at hr
  have hr' : (∑ p : Fin m × Fin n, LuderC.eval ρ (S p.2 * E p.1 * S p.2)) = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact hr
  have habs : ∑ p : Fin m × Fin n,
      |LuderC.eval ρ (R p.1 * F p.2 * R p.1) - LuderC.eval ρ (S p.2 * E p.1 * S p.2)| ≤
      ∑ p : Fin m × Fin n,
        (LuderC.eval ρ (R p.1 * F p.2 * R p.1) + LuderC.eval ρ (S p.2 * E p.1 * S p.2)) := by
    apply Finset.sum_le_sum
    intro p _
    apply abs_le.mpr
    have h1 := LuderC.record_nonneg ρ (F p.2) (R p.1) hρ (hF.1 _) (hR _).1
    have h2 := LuderC.record_nonneg ρ (E p.1) (S p.2) hρ (hE.1 _) (hS _).1
    constructor <;> linarith
  rw [Finset.sum_add_distrib,hf,hr'] at habs
  unfold LuderC.TV
  linarith

theorem LuderC.merge_povm :
    (∀ a, LuderC.Positive (LuderC.merge a)) ∧ (∑ a, LuderC.merge a) = 1 := by
  constructor
  · intro a
    fin_cases a
    · change LuderC.Positive (LuderC.merge 0)
      rw [LuderC.merge_zero]
      have h : LuderQ.psdTest LuderQ.merged = true := by decide +kernel
      exact LuderC.cast_psd _ h
    · change LuderC.Positive (LuderC.merge 1)
      rw [LuderC.merge_one]
      exact LuderC.E_povm.1 _
  · rw [Fin.sum_univ_two,LuderC.merge_zero,LuderC.merge_one]
    unfold LuderC.E LuderQ.merged
    rw [← map_add, sub_add_cancel, map_one]

theorem LuderC.score_increase :
    ¬ LuderC.TVScore LuderC.merge LuderC.U LuderC.F LuderC.S ≤
      LuderC.TVScore LuderC.E LuderC.R LuderC.F LuderC.S := by
  have hS : ∀ j, LuderC.Positive (LuderC.S j) ∧ LuderC.S j * LuderC.S j = LuderC.F j :=
    fun j => LuderC.root_family _ (LuderQ.F_data j)
  have coarseBdd :
      BddAbove (Set.range fun ρ : {M : LuderC.Mat // LuderC.Density M} =>
        LuderC.TV LuderC.merge LuderC.U LuderC.F LuderC.S ρ.1) := by
    refine ⟨1,?_⟩
    rintro x ⟨ρ,rfl⟩
    exact LuderC.TV_le_one _ _ _ _ LuderC.merge_povm LuderC.F_povm LuderC.U_family hS _ ρ.2
  have hlow : (3450086 / 26304525 : ℝ) ≤ LuderC.TVScore LuderC.merge LuderC.U LuderC.F LuderC.S := by
    unfold LuderC.TVScore
    apply le_csSup coarseBdd
    exact ⟨⟨LuderC.ρ₀,LuderC.ρ₀_density⟩,LuderC.coarse_value⟩
  have hhi : LuderC.TVScore LuderC.E LuderC.R LuderC.F LuderC.S ≤ (13 / 100 : ℝ) := by
    unfold LuderC.TVScore
    refine csSup_le ⟨_,⟨⟨LuderC.ρ₀,LuderC.ρ₀_density⟩,rfl⟩⟩ ?_
    rintro x ⟨ρ,rfl⟩
    exact LuderC.fine_bound _ ρ.2
  intro h
  have hh := hlow.trans (h.trans hhi)
  norm_num at hh

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  dsimp only at h
  have H := h 2 3 3 2 (by decide) (by decide) (by decide) (by decide)
    LuderC.E LuderC.F LuderC.mergeMap LuderC.E_povm LuderC.F_povm LuderC.merge_surj
    LuderC.R LuderC.S LuderC.U
    (fun i => LuderC.root_family _ (LuderQ.E_data i))
    (fun j => LuderC.root_family _ (LuderQ.F_data j)) LuderC.U_family
  exact LuderC.score_increase H.1
