import OMAReductions.R_oeis_a185351_R1

-- Reduction oeis-a185351.R1.H2.R1 of step oeis-a185351.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a185351_R1_H2_R1

open OMA.S_oeis_a185351
open ArithmeticFunction

/-- No odd integer coprime to 3 has abundancy index 18/13. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → Nat.Coprime 3 m → 13 * sigma 1 m ≠ 18 * m

/-- No perfect number is congruent to 81 modulo 324. -/
def H2 : Prop :=
  ∀ n : ℕ, IsPerfect n → n % 324 = 81 → False

private lemma four_dvd_sigma_three_pow {a : ℕ} (ha : Odd a) :
    4 ∣ sigma 1 (3 ^ a) := by
  obtain ⟨k, hk⟩ := ha
  have hmod : (3 : ℕ) ^ (a + 1) % 8 = 1 := by
    rw [show a + 1 = 2 * (k + 1) by omega, pow_mul, Nat.pow_mod]
    norm_num
  have hsum : sigma 1 (3 ^ a) * 2 + 1 = 3 ^ (a + 1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    exact geom_sum_mul_add (2 : ℕ) (a + 1)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a185351_R1.H2 := by
  intro h1 h2 n hp ho hr
  let a := n.factorization 3
  let m := ordCompl[3] n
  have hn : 3 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hc : Nat.Coprime 3 m := Nat.coprime_ordCompl Nat.prime_three hp.1.ne'
  have hmul : sigma 1 (3 ^ a) * sigma 1 m = 2 * n := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left a), hn,
      ← OMA.R_oeis_a185351_R1.sigma_eq]
    exact hp.2
  have hae : Even a := by
    by_contra h
    have haodd : Odd a := Nat.not_even_iff_odd.mp h
    have h4 : 4 ∣ sigma 1 (3 ^ a) * sigma 1 m :=
      dvd_mul_of_dvd_left (four_dvd_sigma_three_pow haodd) _
    rw [hmul] at h4
    have hnodd := Nat.odd_iff.mp ho
    omega
  have hle : 2 ≤ a :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hp.1.ne').mp (by
      change 9 ∣ n
      omega)
  by_cases ha : a = 2
  · have hn9 : 9 * m = n := by simpa [ha] using hn
    have hm : Odd m := by
      rw [← hn9, Nat.odd_mul] at ho
      exact ho.2
    have h13 : sigma 1 (3 ^ 2) = 13 := by
      rw [sigma_one_apply_prime_pow Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    rw [ha, h13, ← hn9, ← mul_assoc] at hmul
    exact h1 m hm hc hmul
  · have ha4 : 4 ≤ a := by
      obtain ⟨k, hk⟩ := hae
      omega
    have h81 : 81 ∣ n :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hp.1.ne').mpr ha4
    exact h2 n hp (by omega)

end OMA.R_oeis_a185351_R1_H2_R1
