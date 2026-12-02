import OMAReductions.R_Erdos368_erdos_368_lower_bound_R1
import Mathlib.RingTheory.Radical.NatInt

-- Reduction Erdos368.erdos_368.lower_bound.R1.H1.R1 of step Erdos368.erdos_368.lower_bound.R1.H1
-- Credit: @Alewawa

/-! This reduction separates the contribution of distinct prime factors from that of repeated factors. -/

namespace OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R1

open Filter Erdos368 UniqueFactorizationMonoid

/-- The product of the distinct prime factors has logarithm of order at most
 the square root of the largest prime factor. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ n →
    Real.log ((radical (n * (n + 1)) : ℕ) : ℝ) ≤ A * Real.sqrt (F n : ℝ)

/-- The quotient by the radical accounts for all copies of each prime beyond the first. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ n →
    Real.log (((n * (n + 1)) / radical (n * (n + 1)) : ℕ) : ℝ) ≤
      B * Real.sqrt (F n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos368_erdos_368_lower_bound_R1.H1 := by
  rintro ⟨A, hA, hArad⟩ ⟨B, hB, hBdiv⟩
  change ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ n →
    c * Real.log n ^ 2 ≤ (F n : ℝ)
  have hAB : 0 < (A + B) ^ 2 := pow_pos (add_pos hA hB) 2
  refine ⟨((A + B) ^ 2)⁻¹, inv_pos.mpr hAB, ?_⟩
  filter_upwards [hArad, hBdiv] with n hrad hdiv hn
  let m : ℕ := n * (n + 1)
  have hm : m ≠ 0 := by
    dsimp [m]
    exact Nat.mul_ne_zero (by omega) (by omega)
  let r : ℕ := radical m
  let q : ℕ := m / r
  have hfactor : q * r = m := Nat.div_mul_cancel radical_dvd_self
  have hr : r ≠ 0 := radical_ne_zero
  have hq : q ≠ 0 := fun h => hm (hfactor.symm.trans (by rw [h, zero_mul]))
  have hfactor_real : (r : ℝ) * (q : ℝ) = (m : ℝ) := by
    exact_mod_cast (mul_comm r q).trans hfactor
  have hlog_factor : Real.log (m : ℝ) = Real.log (r : ℝ) + Real.log (q : ℝ) := by
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr hr) (Nat.cast_ne_zero.mpr hq), hfactor_real]
  have hn_le_m : n ≤ m := Nat.le_mul_of_pos_right n (Nat.succ_pos n)
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log (n : ℝ) ≤ (A + B) * Real.sqrt (F n : ℝ) := calc
    Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn_le_m)
    _ = Real.log (r : ℝ) + Real.log (q : ℝ) := hlog_factor
    _ ≤ A * Real.sqrt (F n : ℝ) + B * Real.sqrt (F n : ℝ) :=
      add_le_add (hrad hn) (hdiv hn)
    _ = (A + B) * Real.sqrt (F n : ℝ) := (add_mul _ _ _).symm
  have hsq : Real.log (n : ℝ) ^ 2 ≤ (A + B) ^ 2 * (F n : ℝ) := calc
    Real.log (n : ℝ) ^ 2 ≤ ((A + B) * Real.sqrt (F n : ℝ)) ^ 2 :=
      (sq_le_sq₀ (Real.log_nonneg hn_real) (by positivity)).2 hlog
    _ = (A + B) ^ 2 * (F n : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (inv_mul_le_iff₀ hAB).2 hsq

end OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R1
