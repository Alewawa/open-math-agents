import OMAReductions.R_oeis_a282135_R1

-- Reduction oeis-a282135.R1.H2.R1 of step oeis-a282135.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a282135_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ (3 * k + 1).Prime → ¬ (6 * k - 1).Prime →
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k

def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime →
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282135_R1.H2 := by
  unfold OMA.R_oeis_a282135_R1.H2
  intro h1 h2 h3 m hm hm4
  have he : m % 2 = 0 := Nat.even_iff.mp hm
  by_cases hhalf : (m / 2).Prime
  · exact ⟨m / 2, m / 2, hhalf, hhalf, by omega⟩
  by_cases hthree : (m - 3).Prime
  · exact ⟨3, m - 3, Nat.prime_three, hthree, by omega⟩
  have hm8 : 8 ≤ m := by
    by_contra! hlt
    have hsmall : m / 2 = 2 ∨ m / 2 = 3 := by omega
    rcases hsmall with h | h
    · exact hhalf (h.symm ▸ Nat.prime_two)
    · exact hhalf (h.symm ▸ Nat.prime_three)
  have hres : m % 6 = 0 ∨ m % 6 = 2 ∨ m % 6 = 4 := by omega
  rcases hres with h | h | h
  · obtain ⟨a, b, ha, hb, hab⟩ := h1 (m / 6) (by omega)
    exact ⟨6 * a + 1, 6 * b + 5, ha, hb, by omega⟩
  · have hmid : ¬ (3 * (m / 6) + 1).Prime := by
      rwa [show 3 * (m / 6) + 1 = m / 2 by omega]
    have hsub : ¬ (6 * (m / 6) - 1).Prime := by
      rwa [show 6 * (m / 6) - 1 = m - 3 by omega]
    obtain ⟨a, b, ha, hb, _, hab⟩ := h2 (m / 6) (by omega) hmid hsub
    exact ⟨6 * a + 1, 6 * b + 1, ha, hb, by omega⟩
  · have hmid : ¬ (3 * (m / 6) + 2).Prime := by
      rwa [show 3 * (m / 6) + 2 = m / 2 by omega]
    have hsub : ¬ (6 * (m / 6) + 1).Prime := by
      rwa [show 6 * (m / 6) + 1 = m - 3 by omega]
    obtain ⟨a, b, ha, hb, _, hab⟩ := h3 (m / 6) (by omega) hmid hsub
    exact ⟨6 * a + 5, 6 * b + 5, ha, hb, by omega⟩

end OMA.R_oeis_a282135_R1_H2_R1
