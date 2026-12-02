import OMAReductions.R_oeis_a231557_R1

-- Reduction oeis-a231557.R1.H2.R1 of step oeis-a231557.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a231557_R1_H2_R1

/-- Remaining prime shifts for even inputs, indexed by the odd number `m = n + 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 165 ≤ m → m % 2 = 1 → ¬ m.Prime → ¬ (m + 4).Prime →
    ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 2 < m ∧
      (m + 2 * (4 ^ j - (j + 1))).Prime

/-- Remaining prime shifts for odd inputs, indexed by the odd number `m = n + 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 165 ≤ m → m % 2 = 1 → ¬ m.Prime → ¬ (m + 10).Prime →
    ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 4 < m ∧
      (m + 2 * (2 * 4 ^ j - (j + 2))).Prime

private theorem index_le_pow (j : ℕ) : j + 1 ≤ 4 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a231557_R1.H2 := by
  intro hEven hOdd n _ hn
  by_cases hParity : n % 2 = 0
  · have hm : 165 ≤ n + 1 := by omega
    have hmOdd : (n + 1) % 2 = 1 := by omega
    by_cases hp : (n + 1).Prime
    · refine ⟨1, by omega, by omega, ?_⟩
      convert hp using 1
      omega
    by_cases hq : (n + 1 + 4).Prime
    · refine ⟨3, by omega, by omega, ?_⟩
      convert hq using 1
      omega
    obtain ⟨j, _, hj, hprime⟩ := hEven (n + 1) hm hmOdd hp hq
    have hpow := index_le_pow j
    refine ⟨2 * j + 1, by omega, by omega, ?_⟩
    have hpower : 2 ^ (2 * j + 1) = 2 * 4 ^ j := by
      rw [pow_add, pow_mul]
      change 4 ^ j * 2 = 2 * 4 ^ j
      exact Nat.mul_comm _ _
    rw [hpower]
    convert hprime using 1
    omega
  · have hm : 165 ≤ n + 2 := by omega
    have hmOdd : (n + 2) % 2 = 1 := by omega
    by_cases hp : (n + 2).Prime
    · refine ⟨2, by omega, by omega, ?_⟩
      convert hp using 1
      omega
    by_cases hq : (n + 2 + 10).Prime
    · refine ⟨4, by omega, by omega, ?_⟩
      convert hq using 1
      omega
    obtain ⟨j, _, hj, hprime⟩ := hOdd (n + 2) hm hmOdd hp hq
    have hpow := index_le_pow j
    refine ⟨2 * j + 2, by omega, by omega, ?_⟩
    have hpower : 2 ^ (2 * j + 2) = 4 * 4 ^ j := by
      rw [pow_add, pow_mul]
      change 4 ^ j * 4 = 4 * 4 ^ j
      exact Nat.mul_comm _ _
    rw [hpower]
    convert hprime using 1
    omega

end OMA.R_oeis_a231557_R1_H2_R1
