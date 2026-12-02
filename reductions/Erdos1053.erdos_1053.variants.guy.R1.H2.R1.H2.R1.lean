import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1

-- Reduction Erdos1053.erdos_1053.variants.guy.R1.H2.R1.H2.R1 of step Erdos1053.erdos_1053.variants.guy.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1_H2_R1

open scoped BigOperators ArithmeticFunction.sigma

private def oddExponentPrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Odd (n.factorization p))

private def evenExponentPrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Even (n.factorization p))

/-- A uniform bound on the exponent of two in the multiplier. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ k n : ℕ, 3 ≤ k → Even k →
    Nat.IsPerfectFor n 1 k → Odd n → ¬ Squarefree n → k.factorization 2 ≤ b

/-- A bound on the number of even-exponent primes for each prescribed bound
on the number of odd-exponent primes. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ c : ℕ, ∀ k n : ℕ, 3 ≤ k → Even k →
    Nat.IsPerfectFor n 1 k → Odd n → ¬ Squarefree n →
    (oddExponentPrimes n).card ≤ b → (evenExponentPrimes n).card ≤ c

private theorem sum_powers_mod_two {p : ℕ} (hp : Odd p) (t : ℕ) :
    (∑ i ∈ Finset.range t, p ^ i) % 2 = t % 2 := by
  have hpow (i : ℕ) : p ^ i % 2 = 1 := by
    rw [Nat.pow_mod, Nat.odd_iff.mp hp, one_pow]
    decide
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, hpow, ih]
    omega

private theorem card_oddExponentPrimes_le {n k : ℕ}
    (hperf : Nat.IsPerfectFor n 1 k) (hn : Odd n) (hk : k ≠ 0) :
    (oddExponentPrimes n).card ≤ k.factorization 2 := by
  have hprod : 2 ^ (oddExponentPrimes n).card ∣
      ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
    rw [oddExponentPrimes, ← Finset.prod_const 2, Finset.prod_filter]
    refine Finset.prod_dvd_prod_of_dvd _ _ ?_
    intro p hp
    by_cases ha : Odd (n.factorization p)
    · have hpOdd : Odd p := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd'.resolve_left
        (fun he => hn.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp))
      rw [if_pos ha]
      have hsum := sum_powers_mod_two hpOdd (n.factorization p + 1)
      have ha' := Nat.odd_iff.mp ha
      omega
    · simp [ha]
  have hSigma : σ 1 n =
      ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
    simpa only [Nat.mul_one] using
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) hperf.1.ne'
  have hEq : σ 1 n = k * n := by
    simpa [Nat.IsPerfectFor] using hperf.2
  rw [← hSigma, hEq] at hprod
  have hval := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero hk hperf.1.ne')).mp hprod
  simpa only [Nat.factorization_mul hk hperf.1.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn.not_two_dvd_nat, Nat.add_zero] using hval

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨b, hb⟩ := h1
  obtain ⟨c, hc⟩ := h2 b
  refine ⟨b + c, ?_⟩
  intro k hk hEven n hn
  change Nat.IsPerfectFor n 1 k ∧ Odd n ∧ ¬ Squarefree n at hn
  obtain ⟨hperf, hOdd, hNonfree⟩ := hn
  have hOddCount : (oddExponentPrimes n).card ≤ b :=
    (card_oddExponentPrimes_le hperf hOdd (by omega)).trans
      (hb k n hk hEven hperf hOdd hNonfree)
  have hEvenCount := hc k n hk hEven hperf hOdd hNonfree hOddCount
  have hcard : (oddExponentPrimes n).card + (evenExponentPrimes n).card =
      n.primeFactors.card := by
    simpa only [oddExponentPrimes, evenExponentPrimes, Nat.not_odd_iff_even] using
      (Finset.card_filter_add_card_filter_not (s := n.primeFactors)
        (fun p => Odd (n.factorization p)))
  rw [← hcard]
  exact Nat.add_le_add hOddCount hEvenCount

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1_H2_R1
