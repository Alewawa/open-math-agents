import OMAReductions.R_oeis_a279040_R1

-- Reduction oeis-a279040.R1.H2.R1 of step oeis-a279040.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a279040_R1_H2_R1

open OMA.S_oeis_a279040

/-- Finite verification of small prime summands for even numbers up to 4 · 10^18. -/
def H1 : Prop :=
  ∀ k ∈ Finset.Ioc (251611 : ℕ) 2000000000000000000,
    ∃ q ∈ Finset.Icc (2 : ℕ) (Nat.sqrt (k - 1)),
      q.Prime ∧ (2 * k - q).Prime

/-- Above the cutoff, a prime partition can be replaced by one with a small summand. -/
def H2 : Prop :=
  ∀ k : ℕ, 2000000000000000000 < k →
    (∃ p : ℕ, p.Prime ∧ (2 * k - p).Prime) →
    ∃ q : ℕ, q.Prime ∧ (2 * k - q).Prime ∧ q ^ 2 < k

theorem main : H1 → H2 → OMA.R_oeis_a279040_R1.H2 := by
  intro hfinite htail
  change ∀ m : ℕ, T m → m ≤ 503222
  rintro m ⟨k, p, rfl, hleast, hpbound⟩
  by_contra hlarge
  have hk : 251611 < k := by omega
  have hsmall : ∃ q : ℕ, q.Prime ∧ (2 * k - q).Prime ∧ q ^ 2 < k := by
    rcases le_or_gt k 2000000000000000000 with hcut | hcut
    · obtain ⟨q, hq, hqp, hqc⟩ := hfinite k (Finset.mem_Ioc.mpr ⟨hk, hcut⟩)
      have hroot := (Finset.mem_Icc.mp hq).2
      have hsq : q * q ≤ k - 1 := Nat.le_sqrt.mp hroot
      refine ⟨q, hqp, hqc, ?_⟩
      rw [pow_two]
      omega
    · exact htail k hcut ⟨p, hleast.1⟩
  obtain ⟨q, hqp, hqc, hqbound⟩ := hsmall
  have hqmem : q ∈ {r : ℕ | r.Prime ∧ (2 * k - r).Prime} := ⟨hqp, hqc⟩
  have hpq : p ≤ q := hleast.2 hqmem
  exact (not_lt_of_ge (hpbound.trans (Nat.pow_le_pow_left hpq 2))) hqbound

end OMA.R_oeis_a279040_R1_H2_R1
