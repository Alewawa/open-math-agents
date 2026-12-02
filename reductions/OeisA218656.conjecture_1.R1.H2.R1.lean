import OMAReductions.R_OeisA218656_conjecture_1_R1
import Mathlib

-- Reduction OeisA218656.conjecture_1.R1.H2.R1 of step OeisA218656.conjecture_1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA218656_conjecture_1_R1_H2_R1

private def value (n x : ℕ) : ℕ :=
  x ^ 4 + (2 * n + 1 - x) ^ 4

private def cutoff (n : ℕ) : ℕ :=
  2 * n ^ 2

private def sifted (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun x => cutoff n < (value n x).minFac

private noncomputable def largeSemiprimes (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun x =>
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ cutoff n < p ∧ cutoff n < q ∧
      value n x = p * q

/-- For each index, some partition survives the sieve through `2 * n ^ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 60 < n → 0 < (sifted n).card

/-- Partitions with two prime factors above the cutoff account for at most half
of the surviving partitions. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → 2 * (largeSemiprimes n).card ≤ (sifted n).card

private theorem large_factorization {m z : ℕ} (hm : 1 < m) (hz : z < m.minFac)
    (hbound : m ≤ z ^ 3) (hnp : ¬ Nat.Prime m) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ z < p ∧ z < q ∧ m = p * q := by
  have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
  obtain ⟨q, heq⟩ := Nat.minFac_dvd m
  have hq : 1 < q := by
    by_contra! h
    interval_cases q
    · simp at heq
      omega
    · have heq' : m = m.minFac := by simpa using heq
      exact hnp (heq' ▸ hp)
  have hdvd : q.minFac ∣ m := by
    rw [heq]
    exact (Nat.minFac_dvd q).trans (dvd_mul_left q m.minFac)
  have hqmin : z < q.minFac :=
    hz.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hdvd)
  have hprime : Nat.Prime q := by
    by_contra h
    have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) h
    have hlt : z ^ 3 < m.minFac * q.minFac ^ 2 := by
      rw [pow_succ z 2, mul_comm (z ^ 2) z]
      gcongr
    have hle : m.minFac * q.minFac ^ 2 ≤ m := by
      calc
        m.minFac * q.minFac ^ 2 ≤ m.minFac * q := Nat.mul_le_mul_left _ hsq
        _ = m := heq.symm
    omega
  exact ⟨_, q, hp, hprime, hz, hqmin.trans_le (Nat.minFac_le (by omega)), heq⟩

private theorem value_bounds {n x : ℕ} (hn : 60 < n) (hx : x ∈ Finset.Icc 1 n) :
    1 < value n x ∧ value n x ≤ cutoff n ^ 3 := by
  obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hx
  have hy : 2 ≤ 2 * n + 1 - x := by omega
  have hy' : 2 * n + 1 - x ≤ 2 * n := by omega
  have hlarge : 17 ≤ (2 * n ^ 2) * 4 := by
    have hpow : 2 ^ 2 ≤ n ^ 2 := by
      gcongr
      omega
    norm_num at hpow
    omega
  constructor
  · unfold value
    have hpow : 2 ^ 4 ≤ (2 * n + 1 - x) ^ 4 := by gcongr
    omega
  · calc
      value n x ≤ n ^ 4 + (2 * n) ^ 4 := by
        unfold value
        gcongr
      _ = 17 * n ^ 4 := by ring
      _ ≤ ((2 * n ^ 2) * 4) * n ^ 4 := Nat.mul_le_mul_right _ hlarge
      _ = cutoff n ^ 3 := by
        unfold cutoff
        ring

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  classical
  have hcard : (largeSemiprimes n).card < (sifted n).card := by
    have hpos := h1 n hn
    have hle := h2 n hn
    omega
  obtain ⟨x, hx, hxs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hxIcc, hxcut⟩ := Finset.mem_filter.mp hx
  have hprime : Nat.Prime (value n x) := by
    by_contra hnp
    obtain ⟨hm, hbound⟩ := value_bounds hn hxIcc
    exact hxs (Finset.mem_filter.mpr ⟨hxIcc, large_factorization hm hxcut hbound hnp⟩)
  have hterm :
      (if Nat.Prime (value n x) then 1 else 0) ≤
        ∑ y ∈ Finset.Icc 1 n, (if Nat.Prime (value n y) then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if Nat.Prime (value n y) then 1 else 0)
      (fun _ _ => Nat.zero_le _) hxIcc
  rw [if_pos hprime] at hterm
  exact hterm

end OMA.R_OeisA218656_conjecture_1_R1_H2_R1
