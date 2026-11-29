import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Account for the squarefree condition before evaluating the short Möbius sum.
The coefficient is the inclusion-exclusion series over square divisors of the shift.
The first hypothesis bounds the error in replacing the prime counts by this series.
The second hypothesis concerns the series alone.
-/

open Filter
open scoped BigOperators Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  let K (d : ℕ) : ℝ :=
    if Odd d then
      ∑' a : ℕ, if Odd a then
        (ArithmeticFunction.moebius a : ℝ) / (Nat.totient (d.lcm (a ^ 2)) : ℝ) else 0
    else 0
  ∀ᶠ N : ℕ in atTop,
    ∑ d ∈ Finset.Icc 1 ⌊Real.log N ^ 2⌋₊,
      Real.log d * |(∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1) ∧ d ∣ 2 * q - 1),
        Real.log q) - (N : ℝ) / 2 * K d| ≤ (N : ℝ) / 200

def H2 : Prop :=
  let K (d : ℕ) : ℝ :=
    if Odd d then
      ∑' a : ℕ, if Odd a then
        (ArithmeticFunction.moebius a : ℝ) / (Nat.totient (d.lcm (a ^ 2)) : ℝ) else 0
    else 0
  ∀ᶠ N : ℕ in atTop,
    (121 : ℝ) / 100 ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.log N ^ 2⌋₊,
      (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d * K d

lemma sum_divisors_by_divisor (Q : Finset ℕ) (u : ℕ → ℕ)
    (hu : ∀ q ∈ Q, u q ≠ 0) (z : ℝ) (a b : ℕ → ℝ) :
    (∑ q ∈ Q, b q * ∑ d ∈ (u q).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), a d) =
      ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, a d * ∑ q ∈ Q.filter (fun q => d ∣ u q), b q := by
  calc
    _ = ∑ q ∈ Q, ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, if d ∣ u q then a d * b q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      have hfilter : (u q).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z) =
          (Finset.Icc 1 ⌊z⌋₊).filter (fun d => d ∣ u q) := by
        ext d
        constructor
        · intro hd
          obtain ⟨hdiv, hle⟩ := Finset.mem_filter.mp hd
          have hpos := Nat.pos_of_mem_divisors hdiv
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hpos, (Nat.le_floor_iff' hpos.ne').mpr hle⟩,
            (Nat.mem_divisors.mp hdiv).1⟩
        · intro hd
          obtain ⟨hmem, hdiv⟩ := Finset.mem_filter.mp hd
          obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hmem
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hu q hq⟩,
            (Nat.le_floor_iff' (show 0 < d from hpos).ne').mp hle⟩
      rw [hfilter, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> simp [mul_comm]
    _ = ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, ∑ q ∈ Q, if d ∣ u q then a d * b q else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      split_ifs <;> simp

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.H2 := by
  intro hdist hseries
  unfold H1 at hdist
  unfold H2 at hseries
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.H2
  filter_upwards [hdist, hseries] with N hdistN hseriesN
  let K (d : ℕ) : ℝ :=
    if Odd d then
      ∑' a : ℕ, if Odd a then
        (ArithmeticFunction.moebius a : ℝ) / (Nat.totient (d.lcm (a ^ 2)) : ℝ) else 0
    else 0
  let Q := ((Finset.Icc 1 N).filter Nat.Prime).filter
    (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1))
  let D := Finset.Icc 1 ⌊Real.log (N : ℝ) ^ 2⌋₊
  let W (d : ℕ) : ℝ := ∑ q ∈ Q.filter (fun q => d ∣ 2 * q - 1), Real.log q
  let a (d : ℕ) : ℝ := (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d
  let E (d : ℕ) : ℝ := Real.log d * |W d - (N : ℝ) / 2 * K d|
  have hQ (q : ℕ) (hq : q ∈ Q) : 2 * q - 1 ≠ 0 := by
    have hprime : Nat.Prime q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have htwo := hprime.two_le
    omega
  change (∑ d ∈ D, E d) ≤ (N : ℝ) / 200 at hdistN
  change (121 : ℝ) / 100 ≤ ∑ d ∈ D, a d * K d at hseriesN
  change 3 * (N : ℝ) / 5 ≤
    ∑ q ∈ Q, Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ Real.log N ^ 2), a d
  rw [sum_divisors_by_divisor Q (fun q => 2 * q - 1) hQ]
  change 3 * (N : ℝ) / 5 ≤ ∑ d ∈ D, a d * W d
  have herr : -(∑ d ∈ D, E d) ≤
      (∑ d ∈ D, a d * W d) - (N : ℝ) / 2 * (∑ d ∈ D, a d * K d) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d hd
    have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
    have hmu : |(-(ArithmeticFunction.moebius d : ℝ))| ≤ 1 := by
      rw [abs_neg, ← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    calc
      -E d ≤ -|a d * (W d - (N : ℝ) / 2 * K d)| := by
        apply neg_le_neg
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        dsimp only [a]
        rw [abs_mul, abs_of_nonneg hlog]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hmu hlog
      _ ≤ a d * (W d - (N : ℝ) / 2 * K d) := neg_abs_le _
      _ = a d * W d - (N : ℝ) / 2 * (a d * K d) := by ring
  have hmain := mul_le_mul_of_nonneg_left hseriesN (show 0 ≤ (N : ℝ) / 2 by positivity)
  linarith only [hdistN, herr, hmain]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1
