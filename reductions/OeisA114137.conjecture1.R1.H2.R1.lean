import OMAReductions.R_OeisA114137_conjecture1_R1

-- Reduction OeisA114137.conjecture1.R1.H2.R1 of step OeisA114137.conjecture1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA114137_conjecture1_R1_H2_R1

/-- At arbitrarily large prime indices, the quotient has one distinct prime divisor. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ((2 ^ p + 1) / 3).primeFactors.card = 1

/-- Prime indices at which the quotient is a proper odd power of a prime are bounded. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p q k : ℕ, B < p → p.Prime → q.Prime → Odd k → 1 < k →
    3 * q ^ k ≠ 2 ^ p + 1

private theorem three_mul_square_ne {p r : ℕ} (hp : 2 ≤ p) :
    3 * r ^ 2 ≠ 2 ^ p + 1 := by
  intro heq
  have hpow : 2 ^ p % 4 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hp)
  have hmod : (3 * r ^ 2) % 4 = 1 := by
    rw [heq, Nat.add_mod, hpow]
  have hreduce : (3 * r ^ 2) % 4 = (3 * (r % 4) ^ 2) % 4 := by
    rw [Nat.mul_mod 3 (r ^ 2) 4, Nat.pow_mod r 2 4, ← Nat.mul_mod]
  have hres : ∀ x : Fin 4, (3 * x.val ^ 2) % 4 ≠ 1 := by decide
  exact hres ⟨r % 4, Nat.mod_lt _ (by decide)⟩ (hreduce ▸ hmod)

theorem main : H1 → H2 → OMA.R_OeisA114137_conjecture1_R1.H2 := by
  intro h1 h2 M hM
  obtain ⟨B, hB⟩ := h2
  obtain ⟨p, hpbound, hp, hcard⟩ := h1 (max M B)
  have hMp : M < p := lt_of_le_of_lt (le_max_left M B) hpbound
  have hBp : B < p := lt_of_le_of_lt (le_max_right M B) hpbound
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hdiv : 3 ∣ 2 ^ p + 1 := by
    simpa using hodd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨q, k, hq, hk, hquot⟩ :=
    (isPrimePow_nat_iff _).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hcard)
  have hfactor : 3 * q ^ k = 2 ^ p + 1 := by
    rw [hquot, Nat.mul_div_cancel' hdiv]
  have hkone : k = 1 := by
    by_contra hne
    have hkgt : 1 < k := by omega
    rcases Nat.even_or_odd k with heven | hodd
    · obtain ⟨j, hj⟩ := heven
      rw [hj, ← mul_two j, pow_mul] at hfactor
      exact three_mul_square_ne hp.two_le hfactor
    · exact hB p q k hBp hp hq hodd hkgt hfactor
  rw [hkone, pow_one] at hfactor
  have hsemi : (2 ^ p + 1).IsSemiprime := by
    rw [← hfactor]
    exact Nat.prime_three.mul_isAlmostPrime_two hq
  have hoddValue : Odd (2 ^ p + 1) :=
    ((even_two : Even (2 : ℕ)).pow_of_ne_zero hp.ne_zero).add_odd odd_one
  refine ⟨p, hMp, ?_⟩
  have ha := OeisA114137.a_eq_of p (2 ^ p + 1) ⟨hsemi, hoddValue⟩
    (Nat.lt_succ_self _) (by intro x hx hx'; omega)
  simpa using ha

end OMA.R_OeisA114137_conjecture1_R1_H2_R1
