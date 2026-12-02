import OMAReductions.R_OeisA234809_conjecture_R1

/-!
Reduction OeisA234809.conjecture.R1.H2.R2 of step OeisA234809.conjecture.R1.H2.
Credit to @Alewawa.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2

/-- At an even index, find a prime pair with a small odd deficit. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → Even n →
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧
      (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

/-- Distinct primes summing to `2 * m` with a bound on their product. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → (4 * m - 1).Prime →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧
      r * s < max 4001 (m ^ 2 / 2)

/-- At an odd index, look for a deficit from a power of two or from twice an odd prime. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n → Odd n →
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧
      ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime))

private theorem semiprimeCototient {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) :
    r * s - (r * s).totient = r + s - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hr hs).mpr hne),
    Nat.totient_prime hr, Nat.totient_prime hs]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne_zero
  simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
  omega

private theorem fromCototient {n t d : ℕ} (ht : 0 < t) (htn : t < n)
    (hd : t - t.totient = d) (hp : (n - d).Prime) (hq : (2 * d + 1).Prime) :
    0 < OeisA234809.a n := by
  have htotient := Nat.totient_le t
  have hindex : n - (n - t) = t := by omega
  have hprime : n - t + t.totient = n - d := by omega
  have hdeficit : n - (n - d) = d := by omega
  unfold OeisA234809.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨n - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  simp [hindex, hprime, hdeficit, hp, hq]

theorem main : H1 → H2 → H3 → OMA.R_OeisA234809_conjecture_R1.H2 := by
  intro evenPrimes goldbach oddPrimes n hn
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨m, hm, hbound, hp, hq⟩ := evenPrimes n hn heven
    have hq' : (2 * (2 * m - 1) + 1).Prime := by
      rwa [show 2 * (2 * m - 1) + 1 = 4 * m - 1 by omega]
    by_cases hsmall : m < 4
    · have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact fromCototient (t := 2) (d := 1) (by decide) (by omega) (by decide) hp hq'
      · exact fromCototient (t := 9) (d := 3) (by decide) (by omega) (by decide) hp hq'
      · exact fromCototient (t := 25) (d := 5) (by decide) (by omega) (by decide) hp hq'
    · obtain ⟨r, s, hr, hs, hlt, hsum, hprod⟩ := goldbach m (by omega) hq
      have htn : r * s < n := hprod.trans_le (max_le (by omega) hbound)
      have hd : r * s - (r * s).totient = 2 * m - 1 := by
        rw [semiprimeCototient hr hs hlt.ne, hsum]
      exact fromCototient (Nat.mul_pos hr.pos hs.pos) htn hd hp hq'
  · obtain ⟨d, hbound, hp, hq, hshape⟩ := oddPrimes n hn hodd
    rcases hshape with ⟨j, rfl⟩ | ⟨hd, hr⟩
    · have hphi : (2 * 2 ^ j : ℕ).totient = 2 ^ j := by
        rw [← pow_succ', Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos j)]
        simp
      have hpos : 0 < (2 : ℕ) ^ j := pow_pos (by decide) j
      have hoffset : 2 * 2 ^ j - (2 * 2 ^ j).totient = 2 ^ j := by
        rw [hphi]
        omega
      exact fromCototient (by omega) hbound hoffset hp hq
    · have hoffset := semiprimeCototient Nat.prime_two hr (by omega)
      rw [show 2 + (d - 1) - 1 = d by omega] at hoffset
      exact fromCototient (by omega) (by omega) hoffset hp hq

end OMA.R_OeisA234809_conjecture_R1_H2_R2
