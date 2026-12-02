import OMAReductions.R_oeis_a302564_R1

-- Reduction oeis-a302564.R1.H2.R1 of step oeis-a302564.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a302564_R1_H2_R1

private def hasSmallPrimeWitness (n : ℕ) : Prop :=
  (2 * n - 3).Prime ∨ (2 * n - 5).Prime ∨ (n - 1).Prime

/-- For indices congruent to zero modulo three, the prime residues are five and one. -/
def H1 : Prop :=
  ∀ m : ℕ, 1667 ≤ m → ¬ hasSmallPrimeWitness (3 * m) →
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime

/-- For indices congruent to one modulo three, the prime residues agree. -/
def H2 : Prop :=
  ∀ m : ℕ, 1667 ≤ m → ¬ hasSmallPrimeWitness (3 * m + 1) →
    (∃ a b : ℕ, a + 2 * b = m ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime) ∨
    (∃ a b : ℕ, a + 2 * b + 2 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime)

/-- For indices congruent to two modulo three, the prime residues are one and five. -/
def H3 : Prop :=
  ∀ m : ℕ, 1667 ≤ m → ¬ hasSmallPrimeWitness (3 * m + 2) →
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a302564_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  by_cases hs : hasSmallPrimeWitness n
  · rcases hs with hp | hp | hq
    · exact ⟨2 * n - 3, 2, hp, Nat.prime_two, by omega⟩
    · exact ⟨2 * n - 5, 3, hp, Nat.prime_three, by omega⟩
    · exact ⟨3, n - 1, Nat.prime_three, hq, by omega⟩
  · have hm : 1667 ≤ n / 3 := by omega
    have hr : n % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : n % 3
    · have he : n = 3 * (n / 3) := by omega
      have hs' : ¬ hasSmallPrimeWitness (3 * (n / 3)) := he ▸ hs
      obtain ⟨a, b, hab, hp, hq⟩ := h₁ (n / 3) hm hs'
      exact ⟨6 * a + 5, 6 * b + 1, hp, hq, by omega⟩
    · have he : n = 3 * (n / 3) + 1 := by omega
      have hs' : ¬ hasSmallPrimeWitness (3 * (n / 3) + 1) := he ▸ hs
      rcases h₂ (n / 3) hm hs' with ⟨a, b, hab, hp, hq⟩ | ⟨a, b, hab, hp, hq⟩
      · exact ⟨6 * a + 1, 6 * b + 1, hp, hq, by omega⟩
      · exact ⟨6 * a + 5, 6 * b + 5, hp, hq, by omega⟩
    · have he : n = 3 * (n / 3) + 2 := by omega
      have hs' : ¬ hasSmallPrimeWitness (3 * (n / 3) + 2) := he ▸ hs
      obtain ⟨a, b, hab, hp, hq⟩ := h₃ (n / 3) hm hs'
      exact ⟨6 * a + 1, 6 * b + 5, hp, hq, by omega⟩

end OMA.R_oeis_a302564_R1_H2_R1
