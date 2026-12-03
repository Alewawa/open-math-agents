import OMAReductions.R_Erdos5_erdos_5_R1

-- Reduction Erdos5.erdos_5.R1.H1.R1 of step Erdos5.erdos_5.R1.H1
-- Credit: @Alewawa

/-!
# Unit-window recurrence and local interpolation for Erdős 5
-/

open Filter Set

namespace OMA.R_Erdos5_erdos_5_R1_H1_R1

/-- Every nonnegative unit window is visited at arbitrarily large indices. -/
def H1 : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∃ᶠ n : ℕ in atTop, Erdos5.normalizedGap n ∈ Icc x (x + 1)

/-- Nearby distinct limit points have a limit point strictly between them. -/
def H2 : Prop :=
  ∀ a b : ℝ, a ∈ Erdos5.limitPointSet → b ∈ Erdos5.limitPointSet →
    a < b → b - a ≤ 2 → ∃ c ∈ Erdos5.limitPointSet, a < c ∧ c < b

/-- Zero is a limit point. -/
def H3 : Prop :=
  (0 : ℝ) ∈ Erdos5.limitPointSet

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_R1.H1 := by
  intro h1 h2 h3 C hC
  have window (x : ℝ) (hx : 0 ≤ x) :
      ∃ p ∈ Icc x (x + 1), p ∈ Erdos5.limitPointSet :=
    isCompact_Icc.exists_mapClusterPt_of_frequently (h1 x hx)
  obtain ⟨b, ⟨hCb, hbUpper⟩, hbS⟩ := window C hC
  have lower : ∃ a ∈ Erdos5.limitPointSet, a ≤ C ∧ C - 1 ≤ a := by
    by_cases h : 1 ≤ C
    · obtain ⟨a, ⟨haLow, haUpper⟩, haS⟩ := window (C - 1) (sub_nonneg.mpr h)
      exact ⟨a, haS, by linarith, haLow⟩
    · exact ⟨0, h3, hC, by linarith⟩
  obtain ⟨a, haS, haC, haLow⟩ := lower
  by_contra hMissing
  have hClosed : IsClosed Erdos5.limitPointSet := isClosed_setOfPred_clusterPt
  have leftNonempty : (Icc a C ∩ Erdos5.limitPointSet).Nonempty :=
    ⟨a, ⟨le_rfl, haC⟩, haS⟩
  have rightNonempty : (Icc C b ∩ Erdos5.limitPointSet).Nonempty :=
    ⟨b, ⟨hCb, le_rfl⟩, hbS⟩
  obtain ⟨u, ⟨⟨hau, huC⟩, huS⟩, huMax⟩ :=
    (isCompact_Icc.inter_right hClosed).exists_isGreatest leftNonempty
  obtain ⟨v, ⟨⟨hCv, hvb⟩, hvS⟩, hvMin⟩ :=
    (isCompact_Icc.inter_right hClosed).exists_isLeast rightNonempty
  have huLt : u < C := lt_of_le_of_ne huC fun he => hMissing (he ▸ huS)
  have hWidth : v - u ≤ 2 := by linarith
  obtain ⟨z, hzS, huz, hzv⟩ := h2 u v huS hvS (huLt.trans_le hCv) hWidth
  by_cases hzC : z ≤ C
  · have hz : z ∈ Icc a C ∩ Erdos5.limitPointSet :=
      ⟨⟨hau.trans huz.le, hzC⟩, hzS⟩
    exact (not_le_of_gt huz) (huMax hz)
  · have hz : z ∈ Icc C b ∩ Erdos5.limitPointSet :=
      ⟨⟨(lt_of_not_ge hzC).le, hzv.le.trans hvb⟩, hzS⟩
    exact (not_le_of_gt hzv) (hvMin hz)

end OMA.R_Erdos5_erdos_5_R1_H1_R1
