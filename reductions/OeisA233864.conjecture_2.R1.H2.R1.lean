import OMAReductions.R_OeisA233864_conjecture_2_R1

/-! Reduction OeisA233864.conjecture_2.R1.H2.R1 of step OeisA233864.conjecture_2.R1.H2. -/
-- Credit: @Alewawa

namespace OMA.R_OeisA233864_conjecture_2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def quadraticShift (r : ℕ) : ℕ :=
  if r = 1 then 1 else 1 + r + r ^ 2

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → 3 ∣ n →
    ∃ j r : ℕ, (r = 1 ∨ Nat.Prime r ∧ Odd r) ∧
      2 ^ (2 * j) * r ^ 2 < 2 * n ∧
      Nat.Prime (2 * n + (2 ^ (2 * j + 1) - 1) * quadraticShift r)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ¬ 3 ∣ n →
    ∃ j r : ℕ, (r = 1 ∨ Nat.Prime r ∧ Odd r) ∧
      2 ^ (2 * j + 1) * r ^ 2 < 2 * n ∧
      Nat.Prime (2 * n + (2 ^ (2 * j + 2) - 1) * quadraticShift r)

private theorem sigma_witness (t : ℕ) {r : ℕ} (hr : r = 1 ∨ Nat.Prime r ∧ Odd r) :
    σ 1 (2 ^ t * r ^ 2) = (2 ^ (t + 1) - 1) * quadraticShift r := by
  have htwo : σ 1 (2 ^ t) = 2 ^ (t + 1) - 1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    have hs := geom_sum_mul_add (1 : ℕ) (t + 1)
    simp only [Nat.reduceAdd, mul_one] at hs
    omega
  rcases hr with rfl | ⟨hp, ho⟩
  · simpa [quadraticShift] using htwo
  · have hcop : (2 ^ t).Coprime (r ^ 2) :=
      (ho.coprime_two_left.pow_left t).pow_right 2
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, htwo,
      sigma_one_apply_prime_pow hp]
    congr 1
    simp [quadraticShift, hp.ne_one, Finset.sum_range_succ]

theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_2_R1.H2 := by
  intro h1 h2 n _ hn
  have lift {t r : ℕ} (hr : r = 1 ∨ Nat.Prime r ∧ Odd r)
      (hbound : 2 ^ t * r ^ 2 < 2 * n)
      (hp : Nat.Prime (2 * n + (2 ^ (t + 1) - 1) * quadraticShift r)) :
      ∃ k, 0 < k ∧ k < 2 * n ∧ Nat.Prime (2 * n + σ 1 k) := by
    have hrpos : 0 < r := by
      rcases hr with rfl | ⟨hprime, _⟩
      · decide
      · exact hprime.pos
    refine ⟨2 ^ t * r ^ 2, by positivity, hbound, ?_⟩
    rwa [sigma_witness t hr]
  by_cases hdiv : 3 ∣ n
  · obtain ⟨j, r, hr, hbound, hp⟩ := h1 n hn hdiv
    exact lift (t := 2 * j) hr hbound hp
  · obtain ⟨j, r, hr, hbound, hp⟩ := h2 n hn hdiv
    exact lift (t := 2 * j + 1) hr hbound hp

end OMA.R_OeisA233864_conjecture_2_R1_H2_R1
