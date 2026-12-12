import Mathlib

def wishpool_target_prop : Prop :=
  let Operator := fun d : ℕ => Matrix (Fin d) (Fin d) ℂ
  let positive := fun {d : ℕ} (M : Operator d) =>
    (∀ i j, M i j = star (M j i)) ∧
    ∀ v : Fin d → ℂ,
      0 ≤ (Finset.univ.sum fun i : Fin d =>
        Finset.univ.sum fun j : Fin d => star (v i) * M i j * v j).re
  let isPOVM := fun {d m : ℕ} (E : Fin m → Operator d) =>
    (∀ a, positive (E a)) ∧ (Finset.univ.sum fun a => E a) = 1
  let isDensity := fun {d : ℕ} (ρ : Operator d) =>
    positive ρ ∧ Matrix.trace ρ = 1
  let isRootFamily := fun {d m : ℕ} (E R : Fin m → Operator d) =>
    ∀ a, positive (R a) ∧ R a * R a = E a
  let totalVariation := fun {m n : ℕ} (p q : Fin m × Fin n → ℝ) =>
    (Finset.univ.sum fun ab => abs (p ab - q ab)) / 2
  let entropy := fun {m n : ℕ} (p : Fin m × Fin n → ℝ) =>
    -(Finset.univ.sum fun ab => p ab * Real.log (p ab)) / Real.log 2
  let jensenShannon := fun {m n : ℕ} (p q : Fin m × Fin n → ℝ) =>
    entropy (fun ab : Fin m × Fin n => (p ab + q ab) / 2) -
      (entropy p + entropy q) / 2
  let squaredHellinger := fun {m n : ℕ} (p q : Fin m × Fin n → ℝ) =>
    1 - (Finset.univ.sum fun ab => Real.sqrt (p ab * q ab))
  let orderScore := fun {d m n : ℕ}
      (E R : Fin m → Operator d) (F S : Fin n → Operator d)
      (distance : (Fin m × Fin n → ℝ) → (Fin m × Fin n → ℝ) → ℝ) =>
    sSup (Set.range fun ρ : {M : Operator d // isDensity M} =>
      let forward := fun ab : Fin m × Fin n =>
        (Matrix.trace (ρ.val * (R ab.1 * F ab.2 * R ab.1))).re
      let reverse := fun ab : Fin m × Fin n =>
        (Matrix.trace (ρ.val * (S ab.2 * E ab.1 * S ab.2))).re
      distance forward reverse)
  ∀ (d m n k : ℕ), 0 < d → 0 < m → 0 < n → 0 < k →
    ∀ (E : Fin m → Operator d) (F : Fin n → Operator d) (f : Fin m → Fin k),
      isPOVM E → isPOVM F → Function.Surjective f →
      let merged := fun c : Fin k =>
        Finset.univ.sum fun a : Fin m => if f a = c then E a else 0
      ∀ (R : Fin m → Operator d) (S : Fin n → Operator d) (U : Fin k → Operator d),
        isRootFamily E R → isRootFamily F S → isRootFamily merged U →
        orderScore merged U F S (@totalVariation k n) ≤ orderScore E R F S (@totalVariation m n) ∧
        orderScore merged U F S (@jensenShannon k n) ≤ orderScore E R F S (@jensenShannon m n) ∧
        orderScore merged U F S (@squaredHellinger k n) ≤ orderScore E R F S (@squaredHellinger m n)
