import OMAReductions.R_mse_95119_R1

-- Reduction mse-95119.R1.H2.R1 of step mse-95119.R1.H2
-- Credit: @Alewawa

namespace OMA.R_mse_95119_R1_H2_R1

private def exponent (k : ℕ) : ℕ := 2 ^ (2 * k + 2)

private def candidate (k : ℕ) : ℕ := 6 ^ exponent k + 1

private def residue (k : ℕ) : ZMod (candidate k) :=
  (2 : ZMod (candidate k)) ^ (2 ^ exponent k)

def H1 : Prop := {k : ℕ | residue k = 1}.Finite

def H2 : Prop :=
  {k : ℕ | ∃ j < exponent k,
    (residue k ^ (3 ^ j)) ^ 2 + residue k ^ (3 ^ j) + 1 = 0}.Finite

private theorem candidate_eq (k : ℕ) :
    candidate k = 36 ^ 2 ^ (2 * k + 1) + 1 := by
  unfold candidate exponent
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ', pow_mul]
  norm_num

private theorem pow_three_cases {R : Type*} [CommRing R] [IsDomain R]
    (x : R) (n : ℕ) (h : x ^ (3 ^ n) = 1) :
    x = 1 ∨ ∃ j < n, (x ^ (3 ^ j)) ^ 2 + x ^ (3 ^ j) + 1 = 0 := by
  induction n with
  | zero => exact Or.inl (by simpa using h)
  | succ n ih =>
      let y := x ^ (3 ^ n)
      by_cases hy : y = 1
      · rcases ih hy with hx | ⟨j, hj, hz⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hz⟩
      · have hc : y ^ 3 = 1 := by
          simpa only [y, pow_succ (3 : ℕ) n, pow_mul] using h
        have hprod : (y - 1) * (y ^ 2 + y + 1) = 0 := by
          calc
            (y - 1) * (y ^ 2 + y + 1) = y ^ 3 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hc
        exact Or.inr ⟨n, Nat.lt_succ_self n,
          (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hy)⟩

theorem main : H1 → H2 → OMA.R_mse_95119_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_mse_95119_R1.H2
  apply (h1.union h2).subset
  intro k hk
  have hp : (candidate k).Prime := by
    rw [candidate_eq]
    exact hk
  letI : Fact (candidate k).Prime := ⟨hp⟩
  have hlarge : 2 < candidate k := by
    have hle : 6 ^ 1 ≤ 6 ^ exponent k :=
      Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow
    norm_num at hle
    unfold candidate
    omega
  have htwo : (2 : ZMod (candidate k)) ≠ 0 := by
    intro hz
    have hd : candidate k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hlarge) hd
  have hfermat := ZMod.pow_card_sub_one_eq_one htwo
  have ht : residue k ^ (3 ^ exponent k) = 1 := by
    rw [residue, ← pow_mul, ← mul_pow]
    simpa [candidate, show (2 : ℕ) * 3 = 6 by decide] using hfermat
  exact pow_three_cases (residue k) (exponent k) ht

end OMA.R_mse_95119_R1_H2_R1
