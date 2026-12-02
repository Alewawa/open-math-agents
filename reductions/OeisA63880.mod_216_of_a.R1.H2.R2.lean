import OMAReductions.R_OeisA63880_mod_216_of_a_R1

/-! Reduction of the large Mersenne multiplier to repeated prime factors. -/

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2

open OeisA63880
open scoped ArithmeticFunction.sigma

-- The next two lemmas use the prime-power argument from the parent reduction.
private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m*q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d*t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b*t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d*b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m*q) = usigma m * (q+1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b*q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem usigma_factorization (n : ℕ) (hn : n ≠ 0) :
    usigma n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  induction n using Nat.recOnPrimePow with
  | zero => exact (hn rfl).elim
  | one =>
    rw [Nat.primeFactors_one, Finset.prod_empty]
    decide
  | prime_pow_mul m p e hp hpm he ih =>
    have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hm : m ≠ 0 := fun h => hn (by simp [h])
    have hfac : (p ^ e * m).factorization = Finsupp.single p e + m.factorization := by
      rw [Nat.factorization_mul hpe hm, hp.factorization_pow]
    have hpnot : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
    have hset : (p ^ e * m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul hpe hm, Nat.primeFactors_pow p he.ne', hp.primeFactors]
      simp
    have hq : IsPrimePow (p ^ e) := (isPrimePow_nat_iff _).2 ⟨p, e, hp, he, rfl⟩
    have hc : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.2 hpm).pow_left e
    rw [mul_comm (p ^ e) m, unitarySum hm.bot_lt hq hc, ih hm, mul_comm m (p ^ e),
      hset, Finset.prod_insert hpnot, hfac, Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hpm, add_zero, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hne : q ≠ p := fun h => hpnot (h ▸ hq)
    simp [Finsupp.single_eq_of_ne hne]

private theorem sum_small_powers (p a : ℕ) (ha : 0 < a) :
    p ^ a + 1 ≤ ∑ i ∈ Finset.range (a + 1), p ^ i := by
  cases a with
  | zero => omega
  | succ a =>
    rw [Finset.sum_range_succ (n := a + 1)]
    have h := Finset.single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le (p ^ i))
      (show 0 ∈ Finset.range (a + 1) by simp)
    simpa [add_comm (p ^ (a + 1)) 1] using Nat.add_le_add_right h (p ^ (a + 1))

private theorem sum_repeated (p e : ℕ) (he : 2 ≤ e) :
    p ^ e + 1 + p ^ (e - 1) ≤ ∑ i ∈ Finset.range (e + 1), p ^ i := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le he
  have h : 2 + a + 1 = (a + 1 + 1) + 1 := by omega
  have h' : 2 + a - 1 = a + 1 := by omega
  rw [h, h', Finset.sum_range_succ (n := a + 1 + 1), Finset.sum_range_succ (n := a + 1)]
  have hone := Finset.single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le (p ^ i))
    (show 0 ∈ Finset.range (a + 1) by simp)
  simp only [pow_zero] at hone
  have hexp : 2 + a = a + 1 + 1 := by omega
  rw [hexp]
  omega

private theorem prime_lower_bound {s : Finset ℕ} {e : ℕ → ℕ} {M : ℕ}
    (hM : Odd M) (hexp : ∀ p ∈ s, 2 ≤ e p)
    (heq : M * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) =
      (M + 3) * ∏ p ∈ s, (p ^ e p + 1))
    {p : ℕ} (hp : p ∈ s) (hpodd : Odd p) (hp3 : 3 ≤ p) :
    M ≤ 3 * p := by
  let S (q : ℕ) := ∑ i ∈ Finset.range (e q + 1), q ^ i
  let U (q : ℕ) := q ^ e q + 1
  change M * (∏ q ∈ s, S q) = (M + 3) * ∏ q ∈ s, U q at heq
  rw [← Finset.mul_prod_erase s S hp, ← Finset.mul_prod_erase s U hp,
    ← mul_assoc, ← mul_assoc] at heq
  have hrest : (∏ q ∈ s.erase p, U q) ≤ ∏ q ∈ s.erase p, S q :=
    Finset.prod_le_prod' (fun q hq => sum_small_powers q (e q)
      (by have := hexp q (Finset.mem_of_mem_erase hq); omega))
  have hlocal : M * S p ≤ (M + 3) * U p := by
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hrest).trans_eq heq)
      (Finset.prod_pos (f := U) (fun q _ => by simp [U]))
  let x := p ^ (e p - 1)
  have he := hexp p hp
  have hx : 3 ≤ x := hp3.trans (by
    simpa [x] using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ e p - 1))
  have hU : U p = p * x + 1 := by
    have he' : e p = (e p - 1) + 1 := by omega
    simpa only [U, x, ← pow_succ'] using congrArg (fun n => p ^ n + 1) he'
  have hsum : U p + x ≤ S p := sum_repeated p (e p) he
  by_contra! hbad
  rw [Nat.odd_iff] at hM hpodd
  have hstep : 3 * p + 2 ≤ M := by omega
  have hmul := (Nat.mul_le_mul_left M hsum).trans hlocal
  have hmul' := Nat.mul_le_mul_right x hstep
  rw [hU] at hmul
  nlinarith only [hmul, hmul', hx]

private theorem sum_powers_mod (p a : ℕ) (hp : 1 < p) :
    (∑ i ∈ Finset.range (a + 1), p ^ i) % p = 1 := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt hp]
  | succ a ih =>
    rw [Finset.sum_range_succ (n := a + 1), Nat.add_mod, ih,
      Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero a)), add_zero,
      Nat.mod_eq_of_lt hp]

private theorem not_single_factor {p a M : ℕ} (hp : 3 < p) (ha : 0 < a)
    (h : M * (∑ i ∈ Finset.range (a + 1), p ^ i) = (M + 3) * (p ^ a + 1)) :
    False := by
  have hp1 : 1 < p := by omega
  have hSum : (∑ i ∈ Finset.range (a + 1), p ^ i) ≡ 1 [MOD p] := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp1] using sum_powers_mod p a hp1
  have hPow : p ^ a + 1 ≡ 1 [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p ha.ne')).add_right 1
  have hmod : M ≡ M + 3 [MOD p] := by
    have hLeft := hSum.mul_left M
    rw [h, mul_one] at hLeft
    simpa only [mul_one] using hLeft.symm.trans (hPow.mul_left (M + 3))
  have hthree : 0 ≡ 3 [MOD p] := Nat.ModEq.add_left_cancel' M (by simpa using hmod)
  simp [Nat.ModEq, Nat.mod_eq_of_lt hp] at hthree

private theorem odd_sum_of_even_exponent {p a : ℕ} (hp : Odd p) (ha : Even a) :
    Odd (∑ i ∈ Finset.range (a + 1), p ^ i) := by
  rw [Nat.odd_iff, Finset.sum_nat_mod]
  simp only [fun i : ℕ => Nat.odd_iff.1 (hp.pow (n := i)), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  change (a + 1) % 2 = 1
  rw [Nat.even_iff] at ha
  omega

/-- The repeated-prime core with all exponents odd, hence at least three. -/
def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ),
  4 ≤ k → 1 < s.card →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 2 ^ k - 1 ≤ 3 * p ∧ 3 ≤ e p ∧ Odd (e p)) →
  (2 ^ k - 1) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠
    (2 ^ k + 2) * ∏ p ∈ s, (p ^ e p + 1)

/-- The repeated-prime core with both even and odd exponents. -/
def H2 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ),
  4 ≤ k →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 2 ^ k - 1 ≤ 3 * p ∧ 2 ≤ e p) →
  (∃ p ∈ s, Even (e p)) → (∃ p ∈ s, Odd (e p)) →
  (2 ^ k - 1) * (∏ p ∈ s, ∑ i ∈ Finset.range (e p + 1), p ^ i) ≠
    (2 ^ k + 2) * ∏ p ∈ s, (p ^ e p + 1)

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1.H2 := by
  intro allOdd mixed m k hm hk h
  have hm0 : m ≠ 0 := by
    rw [Nat.odd_iff] at hm
    omega
  let M : ℕ := 2 ^ k - 1
  have hpow : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hM : 15 ≤ M := by dsimp [M]; omega
  have hModd : Odd M := by
    have ht := Nat.even_iff.1 (Nat.even_pow.2 ⟨even_two, by omega⟩ : Even (2 ^ k))
    rw [Nat.odd_iff]
    dsimp [M]
    omega
  have hMeven : Even (M + 3) := by
    have hmod := Nat.odd_iff.1 hModd
    exact Nat.even_iff.2 (by omega)
  have hmul : M + 3 = 2 ^ k + 2 := by dsimp [M]; omega
  have hle : usigma m ≤ σ 1 m := by
    rw [usigma, ArithmeticFunction.sigma_one_apply]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  change M * (σ 1 m - usigma m) = 3 * usigma m at h
  have ratio : M * σ 1 m = (M + 3) * usigma m := by
    rw [Nat.mul_sub] at h
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left M hle
    omega
  -- The factors from primes of exponent one agree in both products.
  let e := m.factorization
  let s := m.primeFactors.filter (fun p => 2 ≤ e p)
  let t := m.primeFactors.filter (fun p => ¬ 2 ≤ e p)
  let S (p : ℕ) := ∑ i ∈ Finset.range (e p + 1), p ^ i
  let U (p : ℕ) := p ^ e p + 1
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm0,
    usigma_factorization m hm0] at ratio
  simp only [mul_one] at ratio
  change M * (∏ p ∈ m.primeFactors, S p) = (M + 3) * ∏ p ∈ m.primeFactors, U p at ratio
  have hsS : (∏ p ∈ s, S p) * (∏ p ∈ t, S p) = ∏ p ∈ m.primeFactors, S p :=
    Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => 2 ≤ e p) S
  have hsU : (∏ p ∈ s, U p) * (∏ p ∈ t, U p) = ∏ p ∈ m.primeFactors, U p :=
    Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => 2 ≤ e p) U
  have ht : (∏ p ∈ t, S p) = ∏ p ∈ t, U p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p ∈ m.primeFactors ∧ ¬ 2 ≤ e p := Finset.mem_filter.mp hp
    have hpos : 0 < e p := (Nat.prime_of_mem_primeFactors hp'.1).factorization_pos_of_dvd
      hm0 (Nat.dvd_of_mem_primeFactors hp'.1)
    have he : e p = 1 := by omega
    simp [S, U, he, Finset.sum_range_succ, add_comm]
  rw [← hsS, ← hsU, ht, ← mul_assoc, ← mul_assoc] at ratio
  have core : M * (∏ p ∈ s, S p) = (M + 3) * ∏ p ∈ s, U p :=
    Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (f := U) (fun p _ => by simp [U])) ratio
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Odd p ∧ 2 ≤ e p := by
    have hp' : p ∈ m.primeFactors ∧ 2 ≤ e p := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp'.1, hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp'.1),
      hp'.2⟩
  have hbound (p : ℕ) (hp : p ∈ s) : M ≤ 3 * p := by
    obtain ⟨hpp, hpo, _⟩ := hprime p hp
    have hp2 := hpp.two_le
    have hp3 : 3 ≤ p := by rw [Nat.odd_iff] at hpo; omega
    exact prime_lower_bound hModd (fun q hq => (hprime q hq).2.2) core hp hpo hp3
  have hodd : ∃ p ∈ s, Odd (e p) := by
    by_contra! hn
    have hsOdd : Odd (∏ p ∈ s, S p) :=
      Finset.prod_induction S Odd (fun _ _ => Odd.mul) (by decide)
        (fun p hp => odd_sum_of_even_exponent (hprime p hp).2.1 (Nat.not_odd_iff_even.mp (hn p hp)))
    exact (Nat.not_even_iff_odd.mpr (hModd.mul hsOdd))
      (core ▸ hMeven.mul_right (∏ p ∈ s, U p))
  have hcard : 1 < s.card := by
    by_contra! hc
    obtain ⟨p, hp, _⟩ := hodd
    have hcpos := Finset.card_pos.mpr ⟨p, hp⟩
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    have hqmem : q ∈ s := by simp [hq]
    have hqbound := hbound q hqmem
    have hqe := (hprime q hqmem).2.2
    exact not_single_factor (by omega : 3 < q) (by omega : 0 < e q)
      (by simpa [hq, S, U] using core)
  rw [hmul] at core
  by_cases hEven : ∃ p ∈ s, Even (e p)
  · exact mixed s e k hk (fun p hp => ⟨(hprime p hp).1, (hprime p hp).2.1,
      hbound p hp, (hprime p hp).2.2⟩) hEven hodd core
  · apply allOdd s e k hk hcard _ core
    intro p hp
    obtain ⟨hpp, hpo, hpe⟩ := hprime p hp
    have heo : Odd (e p) := Nat.not_even_iff_odd.mp (fun he => hEven ⟨p, hp, he⟩)
    have hpe' : 3 ≤ e p := by
      have hmod := Nat.odd_iff.1 heo
      omega
    exact ⟨hpp, hpo, hbound p hp, hpe', heo⟩

end OMA.R_OeisA63880_mod_216_of_a_R1_H2_R2
