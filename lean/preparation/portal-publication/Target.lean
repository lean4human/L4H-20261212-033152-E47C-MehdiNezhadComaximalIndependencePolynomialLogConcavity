import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∀ n : ℕ, 2 ≤ n →
    let isVertex : Fin n → Prop := fun r =>
      (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ∣ r.val) ∧
      (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ∣ r.val))
    let a : ℕ → ℕ := fun j =>
      (((Finset.univ : Finset (Fin n)).powersetCard j).filter fun S =>
        (∀ r ∈ S, isVertex r) ∧
        (∀ r ∈ S, ∀ s ∈ S, r ≠ s →
          ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ∣ r.val ∧ p ∣ s.val)).card
    ∀ j : ℕ, a j * a (j + 2) ≤ a (j + 1) * a (j + 1)
