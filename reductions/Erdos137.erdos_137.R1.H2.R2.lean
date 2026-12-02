import OMAReductions.R_Erdos137_erdos_137_R1
import Mathlib

-- Reduction Erdos137.erdos_137.R1.H2.R2 of step Erdos137.erdos_137.R1.H2
-- Credit: @Alewawa

/-! The outer and inner pairs have products differing by two. Their halves
are consecutive, and a square discriminant recovers the start of the block. -/

namespace OMA.R_Erdos137_erdos_137_R1_H2_R2

/-- A consecutive pair with square–cube representations up to powers of two,
    whose smaller member has square discriminant. -/
def H1 : Prop :=
  ∃ m : ℕ, 0 < m ∧ IsSquare (8 * m + 9) ∧
    (∃ e a b : ℕ, m = 2 ^ e * a ^ 2 * b ^ 3) ∧
    (∃ f c d : ℕ, m + 1 = 2 ^ f * c ^ 2 * d ^ 3)

/-- Multiplying a square times a cube by a power of two of exponent at least two
    gives a powerful number. -/
def H2 : Prop :=
  ∀ e a b : ℕ, (2 ^ (e + 2) * a ^ 2 * b ^ 3).Powerful

private theorem prod_four (n : ℕ) :
    (∏ x ∈ Finset.Ioc n (n + 4), x) =
      ((n + 1) * (n + 4)) * ((n + 2) * (n + 3)) := by
  rw [Finset.prod_Ioc_succ_top (a := n) (b := n + 3) (by omega),
      Finset.prod_Ioc_succ_top (a := n) (b := n + 2) (by omega),
      Finset.prod_Ioc_succ_top (a := n) (b := n + 1) (by omega),
      Finset.prod_Ioc_succ_top (a := n) (b := n) (by omega)]
  simp only [Finset.Ioc_self, Finset.prod_empty, one_mul]
  ring

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1.H2 := by
  rintro ⟨m, hm, ⟨r, hr⟩, ⟨e, a, b, hleft⟩, ⟨f, c, d, hright⟩⟩ hpower
  have hodd : r % 2 = 1 := by
    have hmod : (r * r) % 2 = 1 := by rw [← hr]; omega
    rw [Nat.mul_mod] at hmod
    by_contra! h
    have hzero : r % 2 = 0 := by omega
    simp [hzero] at hmod
  have hrge : 5 ≤ r := by
    by_contra! h
    interval_cases r <;> norm_num at hr <;> omega
  let n := (r - 5) / 2
  have hrn : r = 2 * n + 5 := by
    dsimp [n]
    omega
  have houter : (n + 1) * (n + 4) = 2 * m := by
    have hexpand : (2 * n + 5) * (2 * n + 5) = 4 * ((n + 1) * (n + 4)) + 9 := by
      ring
    rw [hrn, hexpand] at hr
    omega
  have hinner : (n + 2) * (n + 3) = 2 * (m + 1) := by
    calc
      (n + 2) * (n + 3) = (n + 1) * (n + 4) + 2 := by ring
      _ = 2 * (m + 1) := by rw [houter]; ring
  have hrepr : (2 * m) * (2 * (m + 1)) =
      2 ^ (e + f + 2) * (a * c) ^ 2 * (b * d) ^ 3 := by
    calc
      (2 * m) * (2 * (m + 1)) =
          (2 * (2 ^ e * a ^ 2 * b ^ 3)) * (2 * (2 ^ f * c ^ 2 * d ^ 3)) :=
        congrArg₂ (fun u v : ℕ => (2 * u) * (2 * v)) hleft hright
      _ = _ := by
        rw [pow_add, pow_add 2 e f]
        ring
  refine ⟨n, ?_⟩
  rw [prod_four, houter, hinner, hrepr]
  exact hpower (e + f) (a * c) (b * d)

end OMA.R_Erdos137_erdos_137_R1_H2_R2
