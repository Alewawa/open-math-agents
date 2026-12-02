import OMAReductions.R_OeisA261627_conjecture_1_R1

-- Reduction OeisA261627.conjecture_1.R1.H2.R1 of step OeisA261627.conjecture_1.R1.H2
-- Credit: @Alewawa

/-!
The two parities of the center give Goldbach representations with different
linear constraints on the prime witnesses.
-/

namespace OMA.R_OeisA261627_conjecture_1_R1_H2_R1

/-- For even centers, the smaller prime is linked to twice the auxiliary prime. -/
def H1 : Prop :=
  ∀ m : ℕ, 500000000 < m →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m ∧ q + 2 * p = 2 * m + 1

/-- For odd centers, the smaller prime is linked directly to the auxiliary prime. -/
def H2 : Prop :=
  ∀ m : ℕ, 500000000 ≤ m →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m + 2 ∧ q + p = 2 * m + 2

private theorem a_pos_of_prime_sums {n p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsum : q + r = 2 * n)
    (hweight : q + p * (if n % 2 = 1 then 1 else 2) = n + 1) :
    0 < OeisA261627.a n := by
  have hpmin := hp.two_le
  have hqmin := hq.two_le
  have hple : p ≤ p * (if n % 2 = 1 then 1 else 2) := by
    split <;> omega
  unfold OeisA261627.a
  refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, ?_⟩⟩
  · omega
  · refine ⟨by omega, ?_, ?_⟩
    · have heq : n - (p * (if n % 2 = 1 then 1 else 2) - 1) = q := by omega
      simpa only [heq] using hq
    · have heq : n + (p * (if n % 2 = 1 then 1 else 2) - 1) = r := by omega
      simpa only [heq] using hr

theorem main : H1 → H2 → OMA.R_OeisA261627_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hodd : n % 2 = 1
  · obtain ⟨p, q, r, hp, hq, hr, hsum, hweight⟩ := h2 (n / 2) (by omega)
    apply a_pos_of_prime_sums hp hq hr
    · omega
    · simp only [if_pos hodd, mul_one]
      omega
  · obtain ⟨p, q, r, hp, hq, hr, hsum, hweight⟩ := h1 (n / 2) (by omega)
    apply a_pos_of_prime_sums hp hq hr
    · omega
    · simp only [if_neg hodd]
      omega

end OMA.R_OeisA261627_conjecture_1_R1_H2_R1
