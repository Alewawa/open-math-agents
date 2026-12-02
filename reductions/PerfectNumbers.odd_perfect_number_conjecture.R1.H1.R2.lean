import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R2 of step PerfectNumbers.odd_perfect_number_conjecture.R1.H1
-- Credit: @Alewawa

/-! Cofactor equations for the possible powers of three in an odd perfect number. -/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2

open ArithmeticFunction

/-- Excludes the cofactor equation when the exponent of 3 is 2. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → (¬ 3 ∣ k) → sigma 1 (13 * k) ≠ 18 * k

/-- Excludes the cofactor equation when the exponent of 3 is 4. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → (¬ 3 ∣ k) → sigma 1 (121 * k) ≠ 162 * k

/-- Excludes the cofactor equation for even exponents of 3 at least 6. -/
def H3 : Prop :=
  ∀ a k : ℕ, 3 ≤ a → Odd k → (¬ 3 ∣ k) →
    sigma 1 (sigma 1 (3 ^ (2 * a)) * k) ≠ (2 * 3 ^ (2 * a)) * k

private theorem sigma_three_pow_succ (e : ℕ) :
    sigma 1 (3 ^ (e + 1)) = 3 * sigma 1 (3 ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_three,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

private theorem sigma_three_pow_mod_three (e : ℕ) :
    sigma 1 (3 ^ e) % 3 = 1 := by
  cases e with
  | zero => simp
  | succ e => rw [sigma_three_pow_succ]; omega

private theorem sigma_three_pow_mod_four (e : ℕ) :
    sigma 1 (3 ^ e) % 4 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sigma_three_pow_succ]
    split at ih <;> split <;> omega

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1.H1 := by
  intro h1 h2 h3 n hn hnodd hmin
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdiv : 3 ∣ n := hmin ▸ Nat.minFac_dvd n
  let e := n.factorization 3
  let m := n / 3 ^ e
  have he : 1 ≤ e := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp hdiv
  have hnm : 3 ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hmdiv : m ∣ n := Nat.ordCompl_dvd n 3
  have hm3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn0
  have hcop : (3 ^ e).Coprime m := (Nat.coprime_ordCompl Nat.prime_three hn0).pow_left e
  have hsig : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn

  let s := sigma 1 (3 ^ e)
  have hmul : s * sigma 1 m = (2 * 3 ^ e) * m := by
    calc
      s * sigma 1 m = sigma 1 (3 ^ e * m) :=
        (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = 2 * (3 ^ e * m) := by rw [hnm, hsig]
      _ = (2 * 3 ^ e) * m := by rw [Nat.mul_assoc]

  have hmod4 : s % 4 = if e % 2 = 0 then 1 else 0 := sigma_three_pow_mod_four e
  have heven : e % 2 = 0 := by
    by_contra h
    have hs4 : 4 ∣ s := Nat.dvd_iff_mod_eq_zero.mpr (by simpa [h] using hmod4)
    have htwo : s * sigma 1 m = 2 * n := by
      rw [hmul, Nat.mul_assoc, hnm]
    have hn4 : 4 ∣ 2 * n := htwo ▸ dvd_mul_of_dvd_left hs4 _
    have hodd := Nat.odd_iff.mp hnodd
    omega

  have hs2 : ¬ 2 ∣ s := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hs4 : s % 4 = 1 := by simpa [heven] using hmod4
    omega
  have hmod3 : s % 3 = 1 := sigma_three_pow_mod_three e
  have hs3 : ¬ 3 ∣ s := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod3]
    decide
  have hscoprime : s.Coprime (2 * 3 ^ e) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hs2).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hs3).symm.pow_right e)
  have hsdvd : s ∣ (2 * 3 ^ e) * m := hmul ▸ dvd_mul_right s (sigma 1 m)
  obtain ⟨k, hk⟩ := hscoprime.dvd_of_dvd_mul_left hsdvd
  have hkdiv : k ∣ m := hk ▸ dvd_mul_left k s
  have hkodd := hnodd.of_dvd_nat (hkdiv.trans hmdiv)
  have hk3 : ¬ 3 ∣ k := fun h => hm3 (h.trans hkdiv)
  have hspos : 0 < s := by omega
  have hcofactor : sigma 1 (s * k) = (2 * 3 ^ e) * k := by
    rw [hk] at hmul
    apply Nat.mul_left_cancel hspos
    calc
      s * sigma 1 (s * k) = (2 * 3 ^ e) * (s * k) := hmul
      _ = s * ((2 * 3 ^ e) * k) := by ac_rfl

  have hsplit : e = 2 ∨ e = 4 ∨ 3 ≤ e / 2 := by omega
  rcases hsplit with h | h | h
  · apply h1 k hkodd hk3
    have hs : sigma 1 (3 ^ 2) = 13 := by
      rw [sigma_one_apply_prime_pow Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    norm_num [s, h, hs] at hcofactor
    exact hcofactor
  · apply h2 k hkodd hk3
    have hs : sigma 1 (3 ^ 4) = 121 := by
      rw [sigma_one_apply_prime_pow Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    norm_num [s, h, hs] at hcofactor
    exact hcofactor
  · apply h3 (e / 2) k h hkodd hk3
    have heq : 2 * (e / 2) = e := by omega
    simpa [heq, s] using hcofactor

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2
