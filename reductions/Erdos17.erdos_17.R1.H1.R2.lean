import OMAReductions.R_Erdos17_erdos_17_R1

-- Reduction Erdos17.erdos_17.R1.H1.R2 of step Erdos17.erdos_17.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos17_erdos_17_R1_H1_R2

/-- Every index shift occurs between two primes in the same residue class,
either 1 or 5 modulo six. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    ((6 * n + 1).Prime ∧ (6 * (n + k) + 1).Prime) ∨
    ((6 * n + 5).Prime ∧ (6 * (n + k) + 5).Prime)

/-- Every signed index difference occurs across the residue classes 5 and 1
modulo six, except when the absolute prime gap already has a witness at 3. -/
def H2 : Prop :=
  ∀ t : ℤ, ¬ (3 + (6 * t + 4).natAbs).Prime →
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 1).Prime ∧ (a : ℤ) - b = t

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1.H1 := by
  intro hsame hcross i
  by_cases hthree : (3 + 2 * i).Prime
  · exact ⟨3, by norm_num, by simpa [Nat.add_comm] using hthree⟩
  have cross (d : ℤ) (hmod : d % 6 = 4) (habs : d.natAbs = 2 * i) :
      ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
    have heq : 6 * (d / 6) + 4 = d := by omega
    obtain ⟨a, b, ha, hb, hab⟩ := hcross (d / 6) (by rwa [heq, habs])
    rcases le_or_gt 0 d with hd | hd
    · refine ⟨6 * b + 1, hb, ?_⟩
      have hupper : 2 * i + (6 * b + 1) = 6 * a + 5 := by omega
      exact hupper.symm ▸ ha
    · refine ⟨6 * a + 5, ha, ?_⟩
      have hupper : 2 * i + (6 * a + 5) = 6 * b + 1 := by omega
      exact hupper.symm ▸ hb
  have hcases : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · obtain ⟨n, h | h⟩ := hsame (i / 3)
    · refine ⟨6 * n + 1, h.1, ?_⟩
      have hupper : 2 * i + (6 * n + 1) = 6 * (n + i / 3) + 1 := by omega
      exact hupper.symm ▸ h.2
    · refine ⟨6 * n + 5, h.1, ?_⟩
      have hupper : 2 * i + (6 * n + 5) = 6 * (n + i / 3) + 5 := by omega
      exact hupper.symm ▸ h.2
  · exact cross (-(2 * (i : ℤ))) (by omega) (by omega)
  · exact cross (2 * (i : ℤ)) (by omega) (by omega)

end OMA.R_Erdos17_erdos_17_R1_H1_R2
