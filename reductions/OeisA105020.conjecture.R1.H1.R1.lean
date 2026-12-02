import OMAReductions.R_OeisA105020_conjecture_R1

-- Reduction OeisA105020.conjecture.R1.H1.R1 of step OeisA105020.conjecture.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA105020_conjecture_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m

def H2 : Prop :=
  ∀ m p q : ℕ, p.Prime → p ≤ q → q.IsSemiprime → p + q = 4 * m →
    ∃ r s : ℕ, r.Prime ∧ r ≤ s ∧ (s.Prime ∨ s.IsSemiprime) ∧
      r + s = 4 * m ∧ q.minFac < s.minFac

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1.H1 := by
  classical
  intro hexists himprove
  change ∀ m : ℕ, 0 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 4 * m = p + q
  intro m hm
  let P (d : ℕ) : Prop :=
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧
      p + q = 4 * m ∧ q.minFac = d
  have bound {p q : ℕ} (hp : p.Prime) (hpq : p ≤ q) (hsum : p + q = 4 * m) :
      q.minFac ≤ 4 * m := by
    have hq : 0 < q := lt_of_lt_of_le hp.pos hpq
    exact (Nat.minFac_le hq).trans (by omega)
  obtain ⟨p₀, q₀, hp₀, hle₀, htype₀, hsum₀⟩ := hexists m hm
  have hseed : P q₀.minFac := ⟨p₀, q₀, hp₀, hle₀, htype₀, hsum₀, rfl⟩
  obtain ⟨p, q, hp, hle, htype, hsum, hmax⟩ :=
    Nat.findGreatest_spec (bound hp₀ hle₀ hsum₀) hseed
  rcases htype with hq | hq
  · exact ⟨p, q, hp, hq, hsum.symm⟩
  · obtain ⟨r, s, hr, hrs, htype', hsum', hlt⟩ := himprove m p q hp hle hq hsum
    have hnext : P s.minFac := ⟨r, s, hr, hrs, htype', hsum', rfl⟩
    have hlemax := Nat.le_findGreatest (bound hr hrs hsum') hnext
    exact (not_lt_of_ge hlemax (hmax ▸ hlt)).elim

end OMA.R_OeisA105020_conjecture_R1_H1_R1
