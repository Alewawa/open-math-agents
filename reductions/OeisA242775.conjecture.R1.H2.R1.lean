import OMAReductions.R_OeisA242775_conjecture_R1

-- Reduction OeisA242775.conjecture.R1.H2.R1 of step OeisA242775.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA242775_conjecture_R1_H2_R1

open OeisA242775

/-- Every finite sieve by proper prime divisors leaves a candidate. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 127 ≤ p → ∀ B : ℕ,
    ∃ k : ℕ, 0 < k ∧
      ∀ q : ℕ, q.Prime → q ≤ B → q < concatThrees k p → ¬ q ∣ concatThrees k p

/-- If all positive-length concatenations are composite, their least prime factors are bounded. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 127 ≤ p →
    (∀ k : ℕ, 0 < k → ¬ (concatThrees k p).Prime) →
    ∃ B : ℕ, ∀ k : ℕ, 0 < k → (concatThrees k p).minFac ≤ B

set_option maxRecDepth 4096 in
private theorem nth_prime_thirty : Nat.nth Nat.Prime 30 = 127 := by
  have hCount : Nat.count Nat.Prime 127 = 30 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← hCount]
  exact Nat.nth_count (by norm_num)

theorem main : H1 → H2 → OMA.R_OeisA242775_conjecture_R1.H2 := by
  intro hSieve hBound n hn
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hp127 : 127 ≤ p := by
    rw [← nth_prime_thirty]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : 30 ≤ n - 1)
  have hWitness : ∃ k : ℕ, 0 < k ∧ (concatThrees k p).Prime := by
    by_contra hNoPrime
    have hComposite (k : ℕ) (hk : 0 < k) : ¬ (concatThrees k p).Prime :=
      fun hPrime => hNoPrime ⟨k, hk, hPrime⟩
    obtain ⟨B, hB⟩ := hBound p hp hp127 hComposite
    obtain ⟨k, hk, hAvoid⟩ := hSieve p hp hp127 B
    have hSize : 2 ≤ concatThrees k p :=
      hp.two_le.trans (Nat.le_add_left _ _)
    have hProper : (concatThrees k p).minFac < concatThrees k p :=
      (Nat.not_prime_iff_minFac_lt hSize).mp (hComposite k hk)
    exact hAvoid _ (Nat.minFac_prime (by omega)) (hB k hk) hProper (Nat.minFac_dvd _)
  have hn0 : n ≠ 0 := by omega
  unfold OeisA242775.a
  rw [if_neg hn0]
  exact (Nat.sInf_mem hWitness).1

end OMA.R_OeisA242775_conjecture_R1_H2_R1
