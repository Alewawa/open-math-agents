import OMAReductions.R_OeisA238568_conjecture_1_R1

-- Reduction OeisA238568.conjecture_1.R1.H2.R1 of step OeisA238568.conjecture_1.R1.H2
-- Credit: @Alewawa

/-!
# A two-stage sieve for A238568
-/

namespace OMA.R_OeisA238568_conjecture_1_R1_H2_R1

open Finset

private def candidate (n k : ℕ) : ℕ :=
  n ^ 2 - Nat.primeCounting (k * n)

private def cutoff (n : ℕ) : ℕ := n - n / 5

private def budget (n : ℕ) : ℕ := n / (5 * n.log2)

/-- A lower bound for the number of candidates surviving the small-prime sieve. -/
def H1 : Prop :=
  ∀ n : ℕ, 60 < n →
    budget n < ((Ico 1 n).filter fun k => cutoff n < (candidate n k).minFac).card

/-- An upper bound for the number of candidates that are products of two large primes. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 60 < n →
    ((Ico 1 n).filter fun k =>
      ∃ p q : ℕ, cutoff n < p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧
        candidate n k = p * q).card ≤ budget n

private theorem large_prime_factors {n m : ℕ} (hn : 60 < n) (hm : 2 ≤ m)
    (hmn : m ≤ n ^ 2) (hcut : cutoff n < m.minFac) (hcomp : ¬m.Prime) :
    ∃ p q : ℕ, cutoff n < p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ m = p * q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hmq : m = p * q⟩ := Nat.minFac_dvd m
  have hpq : p ≤ q := by
    have h := Nat.minFac_le_div (by omega : 0 < m) hcomp
    change p ≤ m / p at h
    rwa [hmq, Nat.mul_div_cancel_left q hp.pos] at h
  refine ⟨p, q, hcut, hpq, hp, ?_, hmq⟩
  by_contra hq
  have hqpos : 0 < q := hp.pos.trans_le hpq
  have hqmin : q.minFac * q.minFac ≤ q :=
    (Nat.le_div_iff_mul_le (Nat.minFac_pos q)).mp (Nat.minFac_le_div hqpos hq)
  have hq_dvd : q ∣ m := hmq ▸ Nat.dvd_mul_left q p
  have hq_two : 2 ≤ q := hp.two_le.trans hpq
  have hqmin_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_le : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd hqmin_prime.two_le ((Nat.minFac_dvd q).trans hq_dvd)
  have hcube : p * (p * p) ≤ m := by
    rw [hmq]
    exact Nat.mul_le_mul_left p ((Nat.mul_le_mul hp_le hp_le).trans hqmin)
  change cutoff n < p at hcut
  unfold cutoff at hcut
  have hp4 : 4 ≤ p := by omega
  have hn2p : n < 2 * p := by omega
  have hsq : n * n < p * (p * p) := calc
    n * n < (2 * p) * (2 * p) := Nat.mul_self_lt_mul_self hn2p
    _ = 4 * (p * p) := by ring
    _ ≤ p * (p * p) := Nat.mul_le_mul_right (p * p) hp4
  rw [pow_two] at hmn
  exact (not_lt_of_ge hmn) (hsq.trans_le hcube)

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R1.H2 := by
  classical
  intro h1 h2 n hn
  obtain ⟨k, hk, hmiss⟩ :=
    exists_mem_notMem_of_card_lt_card ((h2 n hn).trans_lt (h1 n hn))
  obtain ⟨hkIco, hkSmall⟩ := mem_filter.mp hk
  have hkn : k < n := (mem_Ico.mp hkIco).2
  have hcount : Nat.primeCounting (k * n) ≤ k * n + 1 := Nat.count_le _
  have hmul : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  have hvalue : 2 ≤ candidate n k := by
    unfold candidate
    rw [pow_two]
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hprime : (candidate n k).Prime := by
    by_contra hcomp
    exact hmiss (mem_filter.mpr ⟨hkIco,
      large_prime_factors hn hvalue (Nat.sub_le _ _) hkSmall hcomp⟩)
  exact card_pos.mpr ⟨k, mem_filter.mpr ⟨hkIco, hprime⟩⟩

end OMA.R_OeisA238568_conjecture_1_R1_H2_R1
