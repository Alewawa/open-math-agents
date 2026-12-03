import OMAReductions.R_oeis_a171751_R1

-- Reduction oeis-a171751.R1.H2.R2 of step oeis-a171751.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a171751_R1_H2_R2

/-- The quadratic bound for odd moduli above 1000. -/
def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → m % 2 = 1 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

/-- The quadratic bound for moduli divisible by four above 1000. -/
def H2 : Prop :=
  ∀ m : ℕ, 250 < m →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

private def smallWitness (i j : ℕ) : Bool :=
  let p := (2 * (501 + 2 * i)) * (j + 1) + 1
  p.minFac == p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem smallDoubleCheck :
    (List.range 250).all (fun i => (List.range 16).any (smallWitness i)) = true := by
  decide +kernel

private theorem smallDouble (m : ℕ) (hm : 500 < m) (hm' : m ≤ 1000) (hodd : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * m ∧ ((2 * m) * k + 1).Prime := by
  let i := (m - 501) / 2
  have hi : 501 + 2 * i = m := by
    dsimp [i]
    omega
  have himem : i ∈ List.range 250 := List.mem_range.mpr (by omega)
  obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp smallDoubleCheck i himem)
  have hjlt := List.mem_range.mp hjmem
  simp only [smallWitness, hi, beq_iff_eq] at hj
  have hmul : 2 * m ≤ (2 * m) * (j + 1) := by
    simpa using Nat.mul_le_mul_left (2 * m) (show 1 ≤ j + 1 by omega)
  exact ⟨j + 1, by omega, by omega, Nat.prime_def_minFac.mpr ⟨by omega, hj⟩⟩

private theorem doubleOdd {m : ℕ} (hm : 1 < m) (hodd : m % 2 = 1) {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hp : (m * k + 1).Prime) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * m ∧ ((2 * m) * j + 1).Prime := by
  have hmul : m ≤ m * k := by simpa using Nat.mul_le_mul_left m hk
  have hpodd : (m * k + 1) % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hmod : (m * k) % 2 = 0 := by omega
  have hkeven : k % 2 = 0 := by
    simpa [Nat.mul_mod, hodd] using hmod
  have heq : 2 * (k / 2) = k := by omega
  refine ⟨k / 2, by omega, by omega, ?_⟩
  simpa only [Nat.mul_comm 2 m, Nat.mul_assoc, heq] using hp

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1.H2 := by
  intro h1 h2 n _ hn
  by_cases hodd : n % 2 = 1
  · exact h1 n hn hodd
  by_cases hfour : n % 4 = 0
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hfour
    exact h2 m (by omega)
  have heven : n % 2 = 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero heven
  have hmOdd : m % 2 = 1 := by omega
  by_cases hm : 1000 < m
  · obtain ⟨k, hk, hkm, hp⟩ := h1 m hm hmOdd
    exact doubleOdd (by omega) hmOdd hk hkm hp
  · exact smallDouble m (by omega) (by omega) hmOdd

end OMA.R_oeis_a171751_R1_H2_R2
