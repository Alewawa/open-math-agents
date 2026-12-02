import OMAReductions.R_oeis_a309132_R1

-- Reduction oeis-a309132.R1.H2.R1 of step oeis-a309132.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a309132_R1_H2_R1

open OMA.S_oeis_a309132 Finset

/-- The prime support of an even Bernoulli denominator satisfies the index condition. -/
def H1 : Prop :=
  ∀ k p : ℕ, 0 < k → p.Prime → p ∣ (bernoulli (2 * k)).den → (p - 1) ∣ 2 * k

/-- Removing a prime from an even Bernoulli denominator gives a unit with a prescribed residue. -/
def H2 : Prop :=
  ∀ k p : ℕ, 0 < k → p.Prime → p ∣ (bernoulli (2 * k)).den →
    ∃ b : ℕ, (bernoulli (2 * k)).den = p * b ∧ ¬ p ∣ b ∧
      (p : ℤ) ∣ (bernoulli (2 * k)).num + (b : ℤ)

/-- The Carmichael cofactor conditions force a failure of a Giuga cofactor condition. -/
def H3 : Prop :=
  ∀ s : Finset ℕ, 1 < s.card → (∀ p ∈ s, p.Prime ∧ Odd p) →
    (∀ p ∈ s, (p - 1) ∣ (∏ q ∈ s.erase p, q) - 1) →
    ∃ p ∈ s, ¬ p ∣ (∏ q ∈ s.erase p, q) - 1

private theorem integral_cofactor (x : ℚ) (n : ℕ) (hn : 0 < n)
    (h : (((x.num : ℚ) / n + (x.den : ℚ) / n ^ 2)).den = 1) :
    ∃ t : ℕ, x.den = n * t ∧ (n : ℤ) ∣ x.num + (t : ℤ) := by
  let y : ℚ := (x.num : ℚ) / n + (x.den : ℚ) / n ^ 2
  have hy : (y.num : ℚ) = y := Rat.coe_int_num_of_den_eq_one h
  have hnQ : (n : ℚ) ≠ 0 := by positivity
  have hnZ : (n : ℤ) ≠ 0 := by positivity
  have heq : (x.num : ℚ) * n + x.den = (y.num : ℚ) * n ^ 2 := by
    rw [hy]
    dsimp [y]
    field_simp
  have heqZ : x.num * (n : ℤ) + (x.den : ℤ) = y.num * (n : ℤ) ^ 2 := by
    exact_mod_cast heq
  have hdiv : (n : ℤ) ∣ (x.den : ℤ) := by
    refine ⟨y.num * (n : ℤ) - x.num, ?_⟩
    linear_combination heqZ
  obtain ⟨t, ht⟩ := Int.natCast_dvd_natCast.mp hdiv
  refine ⟨t, ht, y.num, ?_⟩
  have htZ : (x.den : ℤ) = (n : ℤ) * (t : ℤ) := by exact_mod_cast ht
  apply mul_left_cancel₀ hnZ
  rw [htZ] at heqZ
  linear_combination heqZ

theorem main : H1 → H2 → H3 → OMA.R_oeis_a309132_R1.H2 := by
  intro h1 h2 h3 n hn ho hsq ha
  by_contra hnp
  have ho' := ho
  obtain ⟨k, hk⟩ := ho'
  have hind : n - 1 = 2 * k := by omega
  have hkpos : 0 < k := by omega
  let x := bernoulli (2 * k)
  have hden : (((x.num : ℚ) / n + (x.den : ℚ) / n ^ 2)).den = 1 := by
    simpa only [a, F, hind, x] using ha
  obtain ⟨t, ht, hsum⟩ := integral_cofactor x n (by omega) hden
  have hprod : (∏ p ∈ n.primeFactors, p) = n := Nat.prod_primeFactors_of_squarefree hsq
  have hcard : 1 < n.primeFactors.card := by
    by_contra! hle
    rcases Nat.eq_zero_or_pos n.primeFactors.card with hzero | hpos
    · have hempty := Finset.card_eq_zero.mp hzero
      simp [hempty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
      have hmem : p ∈ n.primeFactors := by
        rw [hp]
        exact Finset.mem_singleton_self p
      have hp' := Nat.prime_of_mem_primeFactors hmem
      rw [hp, Finset.prod_singleton] at hprod
      exact hnp (hprod ▸ hp')
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ Odd p := by
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    exact Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p - 1) ∣ (∏ q ∈ n.primeFactors.erase p, q) - 1 ∧
        p ∣ (∏ q ∈ n.primeFactors.erase p, q) - 1 := by
    let m := ∏ q ∈ n.primeFactors.erase p, q
    have hpprime := (hprime p hp).1
    have hnm : n = p * m := by
      rw [← Finset.mul_prod_erase _ (fun q => q) hp] at hprod
      exact hprod.symm
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpd : p ∣ x.den := hdvd.trans ⟨t, ht⟩
    have hindex : (p - 1) ∣ n - 1 := by
      rw [hind]
      exact h1 k p hkpos hpprime hpd
    have hmpos : 0 < m := by
      by_contra! hm
      have hmzero : m = 0 := by omega
      rw [hmzero, mul_zero] at hnm
      omega
    have hsplit : n - 1 = (p - 1) * m + (m - 1) := by
      rw [hnm, Nat.sub_mul, one_mul]
      have := Nat.le_mul_of_pos_left m hpprime.pos
      omega
    have hC : (p - 1) ∣ m - 1 := by
      rw [hsplit] at hindex
      exact (Nat.dvd_add_iff_right (dvd_mul_right (p - 1) m)).mpr hindex
    obtain ⟨b, hb, hunit, hres⟩ := h2 k p hkpos hpprime hpd
    change x.den = p * b at hb
    change (p : ℤ) ∣ x.num + (b : ℤ) at hres
    have hbt : b = m * t := by
      apply mul_left_cancel₀ hpprime.ne_zero
      rw [← hb, ht, hnm, mul_assoc]
    have hdiff : (p : ℤ) ∣ (b : ℤ) - (t : ℤ) := by
      have hdvdZ : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
      have he : (x.num + (b : ℤ)) - (x.num + (t : ℤ)) = (b : ℤ) - (t : ℤ) := by ring
      rw [← he]
      exact dvd_sub hres (hdvdZ.trans hsum)
    have hproduct : p ∣ (m - 1) * t := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      convert hdiff using 1
      rw [hbt, Nat.cast_mul]
      ring
    have hG : p ∣ m - 1 := by
      rcases hpprime.dvd_mul.mp hproduct with hm | htt
      · exact hm
      · exact (hunit (hbt ▸ dvd_mul_of_dvd_right htt m)).elim
    exact ⟨hC, hG⟩
  obtain ⟨p, hp, hfail⟩ := h3 n.primeFactors hcard hprime (fun p hp => (hlocal p hp).1)
  exact hfail (hlocal p hp).2

end OMA.R_oeis_a309132_R1_H2_R1
