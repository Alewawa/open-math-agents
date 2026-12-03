import OMAReductions.R_oeis_a303429_R1

-- Reduction oeis-a303429.R1.H2.R1 of step oeis-a303429.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a303429_R1_H2_R1

private def EvenAtPrimesThreeModFour (r : ℕ) : Prop :=
  ∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n % 4 = 1 →
    ∃ a m : ℕ,
      let s := 3 * 9 ^ a + 5 ^ m
      s ≤ n ∧ EvenAtPrimesThreeModFour (n - s)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n % 4 = 3 →
    ∃ a m : ℕ,
      let s := 9 ^ a + 5 ^ m
      s ≤ n ∧ EvenAtPrimesThreeModFour (n - s)

def H3 : Prop :=
  ∀ t : ℕ, 100 < t →
    ∃ k m : ℕ,
      let s := (3 ^ k + 5 ^ m) / 2
      s ≤ t ∧ EvenAtPrimesThreeModFour (t - s)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a303429_R1.H2 := by
  intro h1 h2 h3 n hn _
  by_cases h₁ : n % 4 = 1
  · obtain ⟨a, m, hs, hr⟩ := h1 n hn h₁
    obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hr
    refine ⟨1 + 2 * a, m, x, y, ?_⟩
    rw [pow_add, pow_mul]
    change 3 * 9 ^ a + 5 ^ m + x ^ 2 + y ^ 2 = n
    omega
  by_cases h₃ : n % 4 = 3
  · obtain ⟨a, m, hs, hr⟩ := h2 n hn h₃
    obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hr
    refine ⟨2 * a, m, x, y, ?_⟩
    rw [pow_mul]
    change 9 ^ a + 5 ^ m + x ^ 2 + y ^ 2 = n
    omega
  · have hnEven : n = 2 * (n / 2) := by omega
    obtain ⟨k, m, hs, hr⟩ := h3 (n / 2) (by omega)
    have h3odd : Odd ((3 : ℕ) ^ k) := (by decide : Odd (3 : ℕ)).pow
    have h5odd : Odd ((5 : ℕ) ^ m) := (by decide : Odd (5 : ℕ)).pow
    have hShift : 2 * ((3 ^ k + 5 ^ m) / 2) = 3 ^ k + 5 ^ m :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (h3odd.add_odd h5odd))
    obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr hr
    obtain ⟨x, y, hxy⟩ := Nat.sq_add_sq_mul (show (2 : ℕ) = 1 ^ 2 + 1 ^ 2 by decide) huv
    exact ⟨k, m, x, y, by omega⟩

end OMA.R_oeis_a303429_R1_H2_R1
