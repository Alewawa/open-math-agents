import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases

-- Reduction OeisA41.noPowerPartitionNumber.R1.H2.R2 of step OeisA41.noPowerPartitionNumber.R1.H2
-- Credit: @Alewawa

/-! A cubic sieve for partition numbers using the 3-adic valuation and the 3-free part. -/

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H2_R2

/-- For values passing the unit cube sieve, find a prime exponent indivisible by three. -/
def H1 : Prop :=
  ∀ k : ℕ, let n := Nat.partitionNumber k
    1 < n → (n % 9 = 1 ∨ n % 9 = 8) →
      (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
      ∃ p : ℕ, p.Prime ∧ ¬ 3 ∣ n.factorization p

/-- A nonunit 3-free part passing the sieve lies strictly above its lower bounding cube. -/
def H2 : Prop :=
  ∀ k : ℕ, let n := Nat.partitionNumber k
    let u := ordCompl[3] n
    27 ∣ n → 3 ∣ n.factorization 3 → 1 < u →
      (u % 9 = 1 ∨ u % 9 = 8) → (u % 7 = 0 ∨ u % 7 = 1 ∨ u % 7 = 6) →
      Nat.nthRoot 3 u ^ 3 < u

/-- A partition value supported only at three and divisible by 27 has exponent
indivisible by three. -/
def H3 : Prop :=
  ∀ k : ℕ, let n := Nat.partitionNumber k
    27 ∣ n → (ordCompl[3] n) = 1 → ¬ 3 ∣ n.factorization 3

private theorem unit_cube_mod_nine (x : ℕ) (hx : ¬ 3 ∣ x) :
    x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hr : (x % 9) % 3 ≠ 0 := by omega
  have hlt : x % 9 < 9 := Nat.mod_lt x (by decide)
  rw [Nat.pow_mod]
  generalize x % 9 = r at hr hlt ⊢
  interval_cases r <;> first | decide | omega

private theorem cube_mod_seven (x : ℕ) :
    x ^ 3 % 7 = 0 ∨ x ^ 3 % 7 = 1 ∨ x ^ 3 % 7 = 6 := by
  have hlt : x % 7 < 7 := Nat.mod_lt x (by decide)
  rw [Nat.pow_mod]
  generalize x % 7 = r at hlt ⊢
  interval_cases r <;> decide

private theorem three_dvd_cube_factorization (x p : ℕ) :
    3 ∣ (x ^ 3).factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul]
  exact dvd_mul_right 3 _

private theorem ordCompl_cube (x : ℕ) :
    (ordCompl[3] (x ^ 3)) = (ordCompl[3] x) ^ 3 := by
  rw [pow_succ x 2, pow_two x, Nat.ordCompl_mul, Nat.ordCompl_mul, ← pow_two, ← pow_succ]

theorem main : H1 → H2 → H3 → OMA.R_OeisA41_noPowerPartitionNumber_R1.H2 := by
  intro hUnit hGap hPure k
  rintro ⟨b, hb, hcube⟩
  by_cases hb3 : 3 ∣ b
  · have hdvd : 27 ∣ Nat.partitionNumber k := by
      rw [← hcube]
      exact pow_dvd_pow_of_dvd hb3 3
    have hv : 3 ∣ (Nat.partitionNumber k).factorization 3 :=
      hcube ▸ three_dvd_cube_factorization b 3
    have hpart : (ordCompl[3] (Nat.partitionNumber k)) = (ordCompl[3] b) ^ 3 := by
      rw [← hcube, ordCompl_cube]
    have hpos : 0 < ordCompl[3] (Nat.partitionNumber k) :=
      Nat.ordCompl_pos 3 (hcube ▸ pow_ne_zero 3 (by omega))
    rcases eq_or_lt_of_le (show 1 ≤ ordCompl[3] (Nat.partitionNumber k) from hpos) with heq | hlt
    · exact hPure k hdvd heq.symm hv
    · have hu3 : ¬ 3 ∣ ordCompl[3] b := Nat.not_dvd_ordCompl (by decide) (by omega)
      have h9 := hpart.symm ▸ unit_cube_mod_nine _ hu3
      have h7 := hpart.symm ▸ cube_mod_seven (ordCompl[3] b)
      have h := hGap k hdvd hv hlt h9 h7
      rw [hpart, Nat.nthRoot_pow (by decide : (3 : ℕ) ≠ 0)] at h
      exact (lt_irrefl _ h)
  · have hn : 1 < Nat.partitionNumber k := hcube ▸ Nat.one_lt_pow (by decide) hb
    have h9 := hcube ▸ unit_cube_mod_nine b hb3
    have h7 := hcube ▸ cube_mod_seven b
    obtain ⟨p, _, hp⟩ := hUnit k hn h9 h7
    exact hp (hcube ▸ three_dvd_cube_factorization b p)

end OMA.R_OeisA41_noPowerPartitionNumber_R1_H2_R2
