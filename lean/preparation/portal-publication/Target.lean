import Mathlib

def wishpool_target_prop : Prop :=
  let isOfClass : ℕ+ → ℕ → Prop := fun r =>
    PNat.caseStrongInductionOn (p := fun (_ : ℕ+) => ℕ → Prop) r
      (fun p => (p + 1).primeFactors ⊆ {2, 3})
      (fun n earlier p =>
        (∀ (m : ℕ+) (hm : m ≤ n), ¬ earlier m hm p) ∧
        (∀ q ∈ (p + 1).primeFactors,
          ∃ (m : ℕ+) (hm : m ≤ n), earlier m hm q) ∧
        (∃ q ∈ (p + 1).primeFactors, earlier n (le_refl n) q))
  let primesOfClass : ℕ+ → Set ℕ := fun r => {p | Nat.Prime p ∧ isOfClass r p}
  ∀ r, (primesOfClass r).Infinite
