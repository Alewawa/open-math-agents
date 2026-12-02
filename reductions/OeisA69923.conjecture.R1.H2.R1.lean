import OMAReductions.R_OeisA69923_conjecture_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Reduction OeisA69923.conjecture.R1.H2.R1 of step OeisA69923.conjecture.R1.H2
-- Credit: @Alewawa

/-! A reduction using the first prime power strictly above `2 ^ n`. -/

namespace OMA.R_OeisA69923_conjecture_R1_H2_R1

open scoped BigOperators

/-- The local von Mangoldt sum is positive strictly after the power of two. -/
def H1 : Prop :=
  ∀ n : ℕ, 250 < n →
    0 < ∑ m ∈ Finset.Ioc (2 ^ n) (2 ^ n + Nat.nth Nat.Prime (n - 1)),
      ArithmeticFunction.vonMangoldt m

/-- If the first prime power in the interval is composite, a prime follows it
within the remaining part of the interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n → ∀ m : ℕ,
    2 ^ n < m → m ≤ 2 ^ n + Nat.nth Nat.Prime (n - 1) →
    IsPrimePow m → ¬ Nat.Prime m →
    (∀ k : ℕ, 2 ^ n < k → k < m → ¬ IsPrimePow k) →
    ∃ p : ℕ, m < p ∧ p ≤ 2 ^ n + Nat.nth Nat.Prime (n - 1) ∧ Nat.Prime p

theorem main : H1 → H2 → OMA.R_OeisA69923_conjecture_R1.H2 := by
  classical
  intro h1 h2 n hn
  let upper := 2 ^ n + Nat.nth Nat.Prime (n - 1)
  let s := Finset.Ioc (2 ^ n) upper
  have hmass : (∑ m ∈ s, (0 : ℝ)) < ∑ m ∈ s, ArithmeticFunction.vonMangoldt m := by
    simpa only [Finset.sum_const_zero] using h1 n hn
  have hex : ∃ m ∈ s, IsPrimePow m := by
    obtain ⟨m, hm, hpos⟩ := Finset.exists_lt_of_sum_lt hmass
    exact ⟨m, hm, ArithmeticFunction.vonMangoldt_pos_iff.mp hpos⟩
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm.1
  have hprime : ∃ p : ℕ, 2 ^ n < p ∧ p ≤ upper ∧ p.Prime := by
    by_cases hp : m.Prime
    · exact ⟨m, hl, hu, hp⟩
    · have hfirst : ∀ k : ℕ, 2 ^ n < k → k < m → ¬ IsPrimePow k := by
        intro k hk hkm hkpow
        have hks : k ∈ s := Finset.mem_Ioc.mpr ⟨hk, hkm.le.trans hu⟩
        exact (Nat.not_lt_of_le (Nat.find_min' hex ⟨hks, hkpow⟩)) hkm
      obtain ⟨p, hmp, hpu, hpp⟩ := h2 n hn m hl hu hm.2 hp hfirst
      exact ⟨p, hl.trans hmp, hpu, hpp⟩
  obtain ⟨p, hpl, hpu, hp⟩ := hprime
  unfold OeisA69923.a
  rw [if_neg (show n ≠ 0 by omega)]
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hpl.le, hpu⟩, hp⟩⟩

end OMA.R_OeisA69923_conjecture_R1_H2_R1
