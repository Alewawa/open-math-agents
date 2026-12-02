import OMAReductions.R_OeisA34694_conjecture_R1

-- Reduction OeisA34694.conjecture.R1.H2.R1 of step OeisA34694.conjecture.R1.H2
-- Credit: @Alewawa

/-!
# Short prime progressions for odd moduli and multiples of four
-/

namespace OMA.R_OeisA34694_conjecture_R1_H2_R1

/-- Search the progression `1 mod (2 * m)` for odd `m`.
For `5000 < m ≤ 10000`, only the modulus `2 * m` is in the target range. -/
def H1 : Prop :=
  ∀ m : ℕ, 5000 < m → m % 2 = 1 →
    ∃ k : ℕ, k < (if 10000 < m then m / 2 + 1 else 2 * m) ∧
      Nat.Prime (2 * m * k + 1)

/-- For moduli divisible by four, a short progression contains a candidate
that survives division by all integers from two to one less than the modulus. -/
def H2 : Prop :=
  ∀ m : ℕ, 2500 < m →
    ∃ k : ℕ, 0 < k ∧ k < 4 * m ∧
      Nat.Coprime (4 * m * k + 1) ((4 * m - 1).factorial)

private theorem candidate_lt_sq {n k : ℕ} (hn : 1 < n) (hk : k < n) :
    n * k + 1 < n ^ 2 := by
  have h := Nat.mul_le_mul_left n (show k + 1 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [pow_two]
  omega

private theorem bound_of_prime {n k : ℕ} (hn : 1 < n) (hk : k < n)
    (hp : Nat.Prime (n * k + 1)) : OeisA34694.a n < n ^ 2 := by
  apply lt_of_le_of_lt _ (candidate_lt_sq hn hk)
  apply Nat.sInf_le
  exact ⟨hp, ⟨k, by simp⟩⟩

private theorem prime_of_coprime_factorial {n k : ℕ} (hn : 1 < n)
    (hk : 0 < k) (hkn : k < n)
    (hc : Nat.Coprime (n * k + 1) ((n - 1).factorial)) :
    Nat.Prime (n * k + 1) := by
  apply Nat.prime_def_le_sqrt.mpr
  have hnle : n ≤ n * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1 ≤ k by omega)
  refine ⟨by omega, ?_⟩
  intro d hd hds hdp
  have hsqrt := Nat.sqrt_lt'.mpr (candidate_lt_sq hn hkn)
  have hdf := Nat.dvd_factorial (show 0 < d by omega) (show d ≤ n - 1 by omega)
  have hg := Nat.dvd_gcd hdp hdf
  rw [hc.gcd_eq_one, Nat.dvd_one] at hg
  omega

theorem main : H1 → H2 → OMA.R_OeisA34694_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases ho : n % 2 = 1
  · obtain ⟨k, hk, hp⟩ := h1 n (by omega) ho
    rw [if_pos hn] at hk
    refine bound_of_prime (k := 2 * k) (by omega) (by omega) ?_
    simpa only [← Nat.mul_assoc, Nat.mul_comm n 2] using hp
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    obtain ⟨k, hk, hkn, hc⟩ := h2 m (by omega)
    exact bound_of_prime (by omega) hkn
      (prime_of_coprime_factorial (by omega) hk hkn hc)
  · let m := n / 2
    have heq : n = 2 * m := by dsimp [m]; omega
    have hm : 5000 < m := by omega
    have hmo : m % 2 = 1 := by dsimp [m]; omega
    obtain ⟨k, hk, hp⟩ := h1 m hm hmo
    rw [heq]
    apply bound_of_prime (by omega) _ hp
    split at hk <;> omega

end OMA.R_OeisA34694_conjecture_R1_H2_R1
