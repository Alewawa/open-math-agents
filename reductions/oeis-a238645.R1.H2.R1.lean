import OMAReductions.R_oeis_a238645_R1

-- Reduction oeis-a238645.R1.H2.R1 of step oeis-a238645.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a238645_R1_H2_R1

open OMA.S_oeis_a238645

/-- Existence of a witness in the class `3` modulo `4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 40 < n → Odd n →
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime

/-- Existence of a witness in the class `1` modulo `4` outside the finite exceptions. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n → Odd n → n ∉ ({43, 51, 63, 81, 115} : Finset ℕ) →
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 1 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime

private theorem two_of_witnesses {n p q : ℕ}
    (hp : p < 2 * n ∧ p.Prime ∧ Odd p ∧ (Q ((p - 1) / 2 * n)).Prime)
    (hq : q < 2 * n ∧ q.Prime ∧ Odd q ∧ (Q ((q - 1) / 2 * n)).Prime)
    (hne : p ≠ q) : 2 ≤ a n := by
  rw [← Nat.lt_iff_add_one_le]
  unfold a
  exact Finset.one_lt_card_iff.mpr
    ⟨p, q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.1, hq.2⟩, hne⟩

set_option maxRecDepth 10000 in
private theorem exceptional {n : ℕ} (hn : n ∈ ({43, 51, 63, 81, 115} : Finset ℕ)) :
    2 ≤ a n := by
  have hcases : n = 43 ∨ n = 51 ∨ n = 63 ∨ n = 81 ∨ n = 115 := by simpa using hn
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact two_of_witnesses (p := 3) (q := 7)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_of_witnesses (p := 11) (q := 19)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_of_witnesses (p := 11) (q := 83)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_of_witnesses (p := 23) (q := 31)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_of_witnesses (p := 3) (q := 31)
      (by decide +kernel) (by decide +kernel) (by decide)

theorem main : H1 → H2 → OMA.R_oeis_a238645_R1.H2 := by
  intro h1 h2 n hn ho
  by_cases he : n ∈ ({43, 51, 63, 81, 115} : Finset ℕ)
  · exact exceptional he
  · obtain ⟨p, hpn, hpmod, hpprime, hpQ⟩ := h1 n hn ho
    obtain ⟨q, hqn, hqmod, hqprime, hqQ⟩ := h2 n hn ho he
    have hpodd : Odd p := by
      rw [Nat.odd_iff]
      omega
    have hqodd : Odd q := by
      rw [Nat.odd_iff]
      omega
    have hne : p ≠ q := by
      intro hpq
      rw [hpq, hqmod] at hpmod
      omega
    exact two_of_witnesses ⟨hpn, hpprime, hpodd, hpQ⟩ ⟨hqn, hqprime, hqodd, hqQ⟩ hne

end OMA.R_oeis_a238645_R1_H2_R1
