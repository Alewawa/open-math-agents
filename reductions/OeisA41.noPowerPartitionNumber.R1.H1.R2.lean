import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases

/-! A square sieve for partition numbers using the exponent of two and odd residues modulo eight. -/

-- Reduction OeisA41.noPowerPartitionNumber.R1.H1.R2 of step OeisA41.noPowerPartitionNumber.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R2

/-- An odd partition value surviving the sieve modulo eight has an odd prime exponent. -/
def H1 : Prop :=
  ∀ k : ℕ, let n := Nat.partitionNumber k
    1 < n → n % 8 = 1 → ∃ p : ℕ, p.Prime ∧ Odd (n.factorization p)

/-- After removing a positive even power of two, test the smaller odd part. -/
def H2 : Prop :=
  ∀ k : ℕ, let n := Nat.partitionNumber k
    let u := ordCompl[2] n
    4 ∣ n → Even (n.factorization 2) → u % 8 = 1 → u.sqrt ^ 2 < u

private theorem odd_square_mod_eight (x : ℕ) (hx : ¬ 2 ∣ x) : x ^ 2 % 8 = 1 := by
  have hx' : (x % 8) % 2 = 1 := by omega
  have hlt : x % 8 < 8 := Nat.mod_lt x (by decide)
  rw [Nat.pow_mod]
  generalize x % 8 = r at hx' hlt ⊢
  interval_cases r <;> first | decide | omega

private theorem square_factorization_even (x p : ℕ) :
    Even ((x ^ 2).factorization p) := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul]
  exact ⟨x.factorization p, two_mul _⟩

theorem main : H1 → H2 → OMA.R_OeisA41_noPowerPartitionNumber_R1.H1 := by
  intro hOdd hEven k
  rintro ⟨b, hb, hsq⟩
  by_cases hb2 : 2 ∣ b
  · have hn4 : 4 ∣ Nat.partitionNumber k := by
      rw [← hsq]
      exact pow_dvd_pow_of_dvd hb2 2
    have hv : Even ((Nat.partitionNumber k).factorization 2) := by
      rw [← hsq]
      exact square_factorization_even b 2
    have hpart : (ordCompl[2] (Nat.partitionNumber k)) = (ordCompl[2] b) ^ 2 := by
      rw [← hsq, pow_two b, Nat.ordCompl_mul, ← pow_two]
    have hu : (ordCompl[2] (Nat.partitionNumber k)) % 8 = 1 := by
      rw [hpart]
      exact odd_square_mod_eight _ (Nat.not_dvd_ordCompl Nat.prime_two (by omega))
    have hgap := hEven k hn4 hv hu
    rw [hpart, Nat.sqrt_eq'] at hgap
    exact (lt_irrefl _ hgap)
  · have hn : 1 < Nat.partitionNumber k := by
      rw [← hsq]
      exact one_lt_pow' hb (by decide)
    have hm : Nat.partitionNumber k % 8 = 1 := hsq ▸ odd_square_mod_eight b hb2
    obtain ⟨p, _, hp⟩ := hOdd k hn hm
    rw [← hsq, Nat.odd_iff] at hp
    have he := Nat.even_iff.mp (square_factorization_even b p)
    omega

end OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R2
