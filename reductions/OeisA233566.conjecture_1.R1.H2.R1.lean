import OMAReductions.R_OeisA233566_conjecture_1_R1

-- Reduction OeisA233566.conjecture_1.R1.H2.R1 of step OeisA233566.conjecture_1.R1.H2
-- Credit: @Alewawa

/-! The parity of the input determines the form of the remainder after an odd prime. -/

namespace OMA.R_OeisA233566_conjecture_1_R1_H2_R1

/-- For even inputs, search the odd remainders greater than three after
 testing the witnesses `p = 2` and `p = n - 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n →
    ¬ Nat.Prime (2 * (n - 2).totient - 1) →
    ¬ (Nat.Prime (n - 3) ∧ Nat.Prime (2 * (n - 3) - 1)) →
    ∃ p m : ℕ, p.Prime ∧ Odd m ∧ 3 < m ∧ n = p + m ∧
      Nat.Prime (p * m.totient - 1)

/-- For odd inputs, write the even remainder as `2 ^ (k + 1) * m`
with `m` odd and test primality using the totient of `m`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Odd n →
    ¬ Nat.Prime (2 * (n - 2).totient - 1) →
    ¬ (Nat.Prime (n - 4) ∧ Nat.Prime (2 * (n - 4) - 1)) →
    ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ 4 < 2 ^ (k + 1) * m ∧
      n = p + 2 ^ (k + 1) * m ∧ Nat.Prime (p * (2 ^ k * m.totient) - 1)

private theorem pos_of_witness (n p : ℕ) (hlt : p < n) (hp : p.Prime)
    (hq : Nat.Prime (p * (n - p).totient - 1)) : 0 < OeisA233566.a n := by
  unfold OeisA233566.a
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp, hq⟩⟩

private theorem totient_pow_two_mul (k m : ℕ) (hm : Odd m) :
    (2 ^ (k + 1) * m).totient = 2 ^ k * m.totient := by
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  rw [Nat.totient_mul (hc.pow_left (k + 1)),
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

theorem main : H1 → H2 → OMA.R_OeisA233566_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hp2 : Nat.Prime (2 * (n - 2).totient - 1)
  · exact pos_of_witness n 2 (by omega) Nat.prime_two hp2
  rcases Nat.even_or_odd n with he | ho
  · by_cases h3 : Nat.Prime (n - 3) ∧ Nat.Prime (2 * (n - 3) - 1)
    · apply pos_of_witness n (n - 3) (by omega) h3.1
      have hr : n - (n - 3) = 3 := by omega
      rw [hr, show Nat.totient 3 = 2 by decide, mul_comm]
      exact h3.2
    · obtain ⟨p, m, hp, _, hm, hsum, hq⟩ := h1 n hn he hp2 h3
      apply pos_of_witness n p (by omega) hp
      rwa [show n - p = m by omega]
  · by_cases h4 : Nat.Prime (n - 4) ∧ Nat.Prime (2 * (n - 4) - 1)
    · apply pos_of_witness n (n - 4) (by omega) h4.1
      have hr : n - (n - 4) = 4 := by omega
      rw [hr, show Nat.totient 4 = 2 by decide, mul_comm]
      exact h4.2
    · obtain ⟨p, k, m, hp, hm, hr, hsum, hq⟩ := h2 n hn ho hp2 h4
      apply pos_of_witness n p (by omega) hp
      rwa [show n - p = 2 ^ (k + 1) * m by omega, totient_pow_two_mul k m hm]

end OMA.R_OeisA233566_conjecture_1_R1_H2_R1
