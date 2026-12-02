import OMAReductions.R_oeis_a216266_R1

-- Reduction oeis-a216266.R1.H2.R1 of step oeis-a216266.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a216266_R1_H2_R1

open scoped ArithmeticFunction

/-- Lower bound for the von Mangoldt sum after sieving out prime bases at most `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n →
    Real.log ((n : ℝ) ^ 2) ≤
      ∑ m ∈ Finset.Icc (n ^ 3) (n ^ 3 + n),
        if n < m.minFac then Λ m else 0

/-- An interval starting at or above the square of its length contains at most one square. -/
def H2 : Prop :=
  ∀ x w a b : ℕ, w ^ 2 ≤ x →
    a ^ 2 ∈ Finset.Icc x (x + w) →
    b ^ 2 ∈ Finset.Icc x (x + w) →
    a = b

theorem square_separation : H2 := by
  intro x w a b hx ha hb
  have horder (u v : ℕ) (hu : u ^ 2 ∈ Finset.Icc x (x + w))
      (hv : v ^ 2 ∈ Finset.Icc x (x + w)) : u ≤ v := by
    obtain ⟨_, hu_upper⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv_lower, _⟩ := Finset.mem_Icc.mp hv
    by_contra! huv
    have hwv : w ≤ v := by
      by_contra! hvw
      exact (not_le_of_gt (Nat.pow_lt_pow_left hvw (by decide))) (hx.trans hv_lower)
    have hstep : (v + 1) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hgap : v ^ 2 + w < (v + 1) ^ 2 := by nlinarith
    exact (not_le_of_gt hgap)
      (hstep.trans (hu_upper.trans (Nat.add_le_add_right hv_lower w)))
  exact le_antisymm (horder a b ha hb) (horder b a hb ha)

theorem main : H1 → H2 → OMA.R_oeis_a216266_R1.H2 := by
  intro hsum hsquares n hn
  by_contra hprime
  have hn₂ : 2 ≤ n := by omega
  have hcube : n ^ 3 + n < (n + 1) ^ 3 := by
    nlinarith
  have hsq : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsmall : n ^ 3 + n < (n ^ 2) ^ 2 := by
    have h₁ : n < n ^ 3 := by
      simpa using (Nat.pow_lt_pow_right (a := n) (by omega) (show 1 < 3 by decide))
    have h₂ := Nat.mul_le_mul_right (n ^ 3) hn₂
    nlinarith
  let interval := Finset.Icc (n ^ 3) (n ^ 3 + n)
  let weight (m : ℕ) : ℝ := if n < m.minFac then Λ m else 0
  have hthreshold : 0 < Real.log ((n : ℝ) ^ 2) := by
    apply Real.log_pos
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    nlinarith
  have hs : Real.log ((n : ℝ) ^ 2) ≤ ∑ m ∈ interval, weight m := hsum n hn
  have hsupport (m : ℕ) (hm : m ∈ interval) (hw : weight m ≠ 0) :
      ∃ q : ℕ, q ^ 2 = m ∧ weight m < Real.log ((n : ℝ) ^ 2) := by
    by_cases hbase : n < m.minFac
    · have hΛ : Λ m ≠ 0 := by simpa [weight, hbase] using hw
      have hpp : IsPrimePow m :=
        ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
      have hm' := Finset.mem_Icc.mp hm
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
      have hk₀ : k ≠ 0 := by omega
      have hqn : n < q := by
        simpa only [Nat.pow_minFac hk₀, hq.minFac_eq] using hbase
      have hk₂ : 2 ≤ k := by
        by_contra h
        have hk₁ : k = 1 := by omega
        rw [hk₁, pow_one] at hm'
        exact hprime ⟨q, hq, hm'.1, hm'.2⟩
      have hk₃ : ¬ 3 ≤ k := by
        intro hk₃
        have hle : (n + 1) ^ 3 ≤ q ^ k :=
          (Nat.pow_le_pow_left (by omega : n + 1 ≤ q) 3).trans
            (Nat.pow_le_pow_right hq.pos hk₃)
        exact (not_le_of_gt hcube) (hle.trans hm'.2)
      have hk_eq : k = 2 := by omega
      subst k
      refine ⟨q, rfl, ?_⟩
      change (if n < (q ^ 2).minFac then Λ (q ^ 2) else 0) < _
      rw [if_pos hbase, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        ArithmeticFunction.vonMangoldt_apply_prime hq]
      have hq_lt : q < n ^ 2 := by
        by_contra h
        exact (not_le_of_gt hsmall)
          ((Nat.pow_le_pow_left (by omega : n ^ 2 ≤ q) 2).trans hm'.2)
      apply Real.log_lt_log (by exact_mod_cast hq.pos)
      exact_mod_cast hq_lt
    · exact False.elim (hw (by simp [weight, hbase]))
  obtain ⟨a, ha, hwa⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (hthreshold.trans_le hs))
  obtain ⟨q, hq, hqa⟩ := hsupport a ha hwa
  have hone : ∑ m ∈ interval, weight m = weight a := by
    apply Finset.sum_eq_single_of_mem a ha
    intro b hb hba
    by_contra hwb
    obtain ⟨r, hr, _⟩ := hsupport b hb hwb
    have hqr : q = r := hsquares (n ^ 3) n q r hsq (hq ▸ ha) (hr ▸ hb)
    exact hba (by rw [← hr, ← hq, hqr])
  exact (not_le_of_gt hqa) (hone ▸ hs)

end OMA.R_oeis_a216266_R1_H2_R1
