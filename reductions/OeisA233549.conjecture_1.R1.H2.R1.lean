import OMAReductions.R_OeisA233549_conjecture_1_R1

-- Reduction OeisA233549.conjecture_1.R1.H2.R1 of step OeisA233549.conjecture_1.R1.H2
-- Credit: @Alewawa

/-! Even and odd sums in the tail of A233549. -/

namespace OMA.R_OeisA233549_conjecture_1_R1_H2_R1

/-- Away from the endpoint summands, both totients in an even sum are even. -/
def H1 : Prop :=
  ∀ m : ℕ, 10000000 < 2 * m →
    ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) →
    ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) →
    ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧
      Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1)

/-- For odd sums, separate the power of two from the even summand. -/
def H2 : Prop :=
  ∀ m : ℕ, 10000000 < 2 * m + 1 →
    ¬ Nat.Prime ((2 * m - 1).totient ^ 4 + 1) →
    ∃ i k r : ℕ, Odd r ∧ i + 2 ^ k * r = m ∧ (2 * i + 1).Prime ∧
      Nat.Prime ((2 ^ (k + 1) * i * r.totient) ^ 4 + 1)

private theorem a_pos_of_pair {n p q : ℕ} (hsum : p + q = n) (hq : 0 < q)
    (hp : p.Prime) (hprime : Nat.Prime ((p.totient * q.totient) ^ 4 + 1)) :
    0 < OeisA233549.a n := by
  have hlt : p < n := by omega
  have hsub : n - p = q := by omega
  unfold OeisA233549.a
  exact Finset.card_pos.mpr
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp, by simpa [hsub] using hprime⟩⟩

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_1_R1.H2 := by
  intro hEven hOdd n hn
  by_cases hTwo : Nat.Prime ((n - 2).totient ^ 4 + 1)
  · refine a_pos_of_pair (p := 2) (q := n - 2) (by omega) (by omega) Nat.prime_two ?_
    simpa [Nat.totient_two] using hTwo
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have he : n = 2 * m := by omega
    subst he
    by_cases hOne : (2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)
    · refine a_pos_of_pair (p := 2 * m - 1) (q := 1)
        (by omega) (by decide) hOne.1 ?_
      have hpred : 2 * m - 1 - 1 = 2 * m - 2 := by omega
      simpa [Nat.totient_prime hOne.1, hpred] using hOne.2
    obtain ⟨i, j, hij, hp, hprime⟩ := hEven m hn hTwo hOne
    obtain ⟨t, ht⟩ := Nat.totient_even (n := 2 * j + 3) (by omega)
    have htot : (2 * j + 3).totient = 2 * ((2 * j + 3).totient / 2) := by omega
    refine a_pos_of_pair (p := 2 * i + 1) (q := 2 * j + 3)
      (by omega) (by omega) hp ?_
    rw [Nat.totient_prime hp, Nat.add_sub_cancel]
    convert hprime using 1
    calc
      _ = ((2 * i) * (2 * ((2 * j + 3).totient / 2))) ^ 4 + 1 := by rw [← htot]
      _ = _ := by ring
  · have ho : n = 2 * m + 1 := by omega
    subst ho
    have hsub : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    obtain ⟨i, k, r, hr, hik, hp, hprime⟩ := hOdd m hn (hsub ▸ hTwo)
    have hq : 2 ^ (k + 1) * r = 2 * (2 ^ k * r) := by
      rw [pow_succ', mul_assoc]
    have hφ : (2 ^ (k + 1) * r).totient = 2 ^ k * r.totient := by
      rw [Nat.totient_mul (hr.coprime_two_left.pow_left (k + 1)),
        Nat.totient_prime_pow_succ Nat.prime_two]
      simp
    refine a_pos_of_pair (p := 2 * i + 1) (q := 2 ^ (k + 1) * r)
      (by rw [hq]; omega) (Nat.mul_pos (by positivity) hr.pos) hp ?_
    rw [Nat.totient_prime hp, Nat.add_sub_cancel, hφ]
    rw [pow_succ'] at hprime
    convert hprime using 1
    ring

end OMA.R_OeisA233549_conjecture_1_R1_H2_R1
