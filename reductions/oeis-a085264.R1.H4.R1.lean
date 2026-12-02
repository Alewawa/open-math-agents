import OMAReductions.R_oeis_a085264_R1

-- Reduction oeis-a085264.R1.H4.R1 of step oeis-a085264.R1.H4
-- Credit: @Alewawa

namespace OMA.R_oeis_a085264_R1_H4_R1

open OMA.S_oeis_a085264

private def sample (j : ℕ) : Finset ℕ :=
  Finset.Icc 1 (16 * j ^ 2)

private def bandWidth (j : ℕ) : ℕ :=
  2 * (j / 10) + 1

private def bandCount (j : ℕ) : ℕ :=
  ((sample j).filter (fun n =>
    j - j / 10 ≤ representations n ∧ representations n ≤ j + j / 10)).card

private def hits (j : ℕ) : Finset ℕ :=
  (sample j).filter (fun n => representations n = j)

def H1 : Prop :=
  ∀ j : ℕ, frequencyTable.length ≤ j → bandWidth j * (4 * j) ≤ bandCount j

def H2 : Prop :=
  ∀ j : ℕ, frequencyTable.length ≤ j →
    bandCount j ≤ bandWidth j * ((hits j).card + 3 * j)

theorem main : H1 → H2 → OMA.R_oeis_a085264_R1.H4 := by
  intro hmass hregular j hj
  have hjpos : 0 < j := (by decide : 0 < frequencyTable.length).trans_le hj
  have hwidth : 0 < bandWidth j := by simp [bandWidth]
  have hcounts : bandWidth j * (4 * j) ≤ bandWidth j * ((hits j).card + 3 * j) :=
    (hmass j hj).trans (hregular j hj)
  have hlow : 4 * j ≤ (hits j).card + 3 * j :=
    Nat.le_of_mul_le_mul_left hcounts hwidth
  have hhits : j ≤ (hits j).card := by omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (hjpos.trans_le hhits)
  obtain ⟨hwindow, heq⟩ := Finset.mem_filter.mp hn
  have hnpos : 0 < n := (Finset.mem_Icc.mp hwindow).1
  exact ⟨n, hnpos, heq⟩

end OMA.R_oeis_a085264_R1_H4_R1
