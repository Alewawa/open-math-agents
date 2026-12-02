import OMAReductions.R_oeis_a208981_R1

-- Reduction oeis-a208981.R1.H1.R1 of step oeis-a208981.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a208981_R1_H1_R1

open OMA.S_oeis_a208981

/-- Each orbit starting at 7 modulo 16 visits some bounded interval infinitely often. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 16 = 7 → ∃ B : ℕ, Set.Infinite {k : ℕ | collatz^[k] n ≤ B}

/-- The positive periodic points are confined to the cycle containing 1. -/
def H2 : Prop :=
  ∀ x p : ℕ, 0 < x → 0 < p → collatz^[p] x = x → x = 1 ∨ x = 2 ∨ x = 4

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < collatz^[k] n := by
  have step_pos (x : ℕ) (hx : 0 < x) : 0 < collatz x := by
    unfold collatz
    split <;> omega
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos _ ih

theorem main : H1 → H2 → OMA.R_oeis_a208981_R1.H1 := by
  intro hReturns hCycles n hn
  obtain ⟨B, hB⟩ := hReturns n hn
  let : Infinite {k : ℕ | collatz^[k] n ≤ B} := Set.infinite_coe_iff.mpr hB
  let value : {k : ℕ | collatz^[k] n ≤ B} → Fin (B + 1) :=
    fun k => ⟨collatz^[k.val] n, Nat.lt_succ_of_le k.property⟩
  obtain ⟨a, b, hab, hvalue⟩ := Finite.exists_ne_map_eq_of_infinite value
  have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  have heq : collatz^[a.val] n = collatz^[b.val] n := congrArg Fin.val hvalue
  obtain ⟨i, j, hij, hrepeated⟩ :
      ∃ i j : ℕ, i < j ∧ collatz^[i] n = collatz^[j] n := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a.val, b.val, h, heq⟩
    · exact ⟨b.val, a.val, h, heq.symm⟩
  have hperiod : collatz^[j - i] (collatz^[i] n) = collatz^[i] n := by
    rw [← Function.iterate_add_apply, show j - i + i = j by omega]
    exact hrepeated.symm
  rcases hCycles (collatz^[i] n) (j - i) (iterate_pos (by omega) i) (by omega) hperiod
    with h | h | h
  · exact ⟨i, 0, h⟩
  · exact ⟨i, 1, h⟩
  · exact ⟨i, 2, h⟩

end OMA.R_oeis_a208981_R1_H1_R1
