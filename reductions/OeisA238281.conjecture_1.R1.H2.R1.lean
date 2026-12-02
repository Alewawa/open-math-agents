import OMAReductions.R_OeisA238281_conjecture_1_R1

-- Reduction OeisA238281.conjecture_1.R1.H2.R1 of step OeisA238281.conjecture_1.R1.H2
-- Credit: @Alewawa

/-! Bounds on modular coincidences and large differences between adjacent prime counts. -/

namespace OMA.R_OeisA238281_conjecture_1_R1_H2_R1

private def blockCount (n k : ℕ) : ℕ :=
  Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)

private def modulus (n : ℕ) : ℕ := 2 * Nat.sqrt n

private def cutoff (n : ℕ) : ℕ := Nat.sqrt n / 2

/-- A lower bound on the number of adjacent pairs with congruent prime counts. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n →
    cutoff n <
      ((Finset.Ico 1 n).filter fun k =>
        blockCount n k ≡ blockCount n (k + 1) [MOD modulus n]).card

/-- An upper bound on the number of adjacent pairs whose counts differ by at least the modulus. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    ((Finset.Ico 1 n).filter fun k =>
      modulus n ≤ Nat.dist (blockCount n k) (blockCount n (k + 1))).card ≤ cutoff n

private theorem eq_of_modEq_of_dist_lt {m x y : ℕ}
    (hmod : x ≡ y [MOD m]) (hgap : Nat.dist x y < m) : x = y := by
  have hdvd : m ∣ Nat.dist x y := by
    rcases le_total x y with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact hmod.dvd'
    · rw [Nat.dist_eq_sub_of_le_right h]
      exact hmod.symm.dvd'
  by_contra hne
  have hpos : 0 < Nat.dist x y := Nat.dist_pos_of_ne hne
  exact (not_le_of_gt hgap) (Nat.le_of_dvd hpos hdvd)

theorem main : H1 → H2 → OMA.R_OeisA238281_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨k, hmatch, hsmall⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (h2 n hn) (h1 n hn))
  obtain ⟨hk, hmod⟩ := Finset.mem_filter.mp hmatch
  have hgap : Nat.dist (blockCount n k) (blockCount n (k + 1)) < modulus n := by
    exact lt_of_not_ge (fun hlarge => hsmall (Finset.mem_filter.mpr ⟨hk, hlarge⟩))
  have heq := eq_of_modEq_of_dist_lt hmod hgap
  unfold OeisA238281.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨k, hk, ?_⟩
  rw [if_pos]
  · exact Nat.one_pos
  · simpa only [blockCount, Nat.add_assoc] using heq

end OMA.R_OeisA238281_conjecture_1_R1_H2_R1
