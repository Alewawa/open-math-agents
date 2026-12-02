import OMAReductions.R_oeis_a306861_R1

-- Reduction oeis-a306861.R1.H1.R1 of step oeis-a306861.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a306861_R1_H1_R1

open scoped BigOperators

private def candidate (d : ℕ) : ℕ := 125 * 10 ^ d - 1

private def rough (N : ℕ) : Finset ℕ :=
  (Finset.Ioc N (N ^ 2)).filter fun d =>
    candidate d < (candidate d).minFac ^ 4

private def mediumFactors (d : ℕ) : Finset ℕ :=
  (Finset.range (candidate d + 1)).filter fun p =>
    p.Prime ∧ candidate d < p ^ 4 ∧ p ^ 2 ≤ candidate d ∧ p ∣ candidate d

def H1 : Prop :=
  ∀ B : ℕ, ∃ N > B, (rough N).Nonempty

def H2 : Prop :=
  ∃ B : ℕ, ∀ N > B,
    4 * (∑ d ∈ rough N, (mediumFactors d).card) ≤ 3 * (rough N).card

private theorem mediumFactors_nonempty {N d : ℕ} (hd : d ∈ rough N)
    (hcomp : ¬ (candidate d).Prime) : (mediumFactors d).Nonempty := by
  have hpow : 1 ≤ (10 : ℕ) ^ d := one_le_pow₀ (by decide)
  have hlarge : 2 ≤ candidate d := by
    unfold candidate
    omega
  have hpos : 0 < candidate d := by omega
  have hne : candidate d ≠ 1 := by omega
  have hrough : candidate d < (candidate d).minFac ^ 4 :=
    (Finset.mem_filter.mp hd).2
  refine ⟨(candidate d).minFac, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_range_succ_iff.mpr (Nat.minFac_le hpos)
  · exact ⟨Nat.minFac_prime hne, hrough, Nat.minFac_sq_le_self hpos hcomp,
      Nat.minFac_dvd _⟩

theorem main : H1 → H2 → OMA.R_oeis_a306861_R1.H1 := by
  intro hrough hmedium
  obtain ⟨B, hB⟩ := hmedium
  change {d : ℕ | Nat.Prime (10 ^ d / 8 - 1)}.Infinite
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨N, hN, hnonempty⟩ := hrough (max B n)
  have hbound := hB N (by omega)
  have hprime : ∃ d ∈ rough N, (candidate d).Prime := by
    by_contra! hcomp
    have hle : (rough N).card ≤ ∑ d ∈ rough N, (mediumFactors d).card := by
      calc
        (rough N).card = ∑ _d ∈ rough N, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun d hd =>
          Finset.card_pos.mpr (mediumFactors_nonempty hd (hcomp d hd))
    have hpos := Finset.card_pos.mpr hnonempty
    omega
  obtain ⟨d, hd, hp⟩ := hprime
  have hdN : N < d := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
  refine ⟨3 + d, ?_, by omega⟩
  change Nat.Prime ((10 : ℕ) ^ (3 + d) / 8 - 1)
  have hshift : (10 : ℕ) ^ (3 + d) / 8 = 125 * 10 ^ d := by
    rw [pow_add, show (10 : ℕ) ^ 3 = 8 * 125 by decide, mul_assoc]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [hshift]
  exact hp

end OMA.R_oeis_a306861_R1_H1_R1
