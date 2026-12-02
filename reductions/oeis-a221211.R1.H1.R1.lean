import OMAReductions.R_oeis_a221211_R1

-- Reduction oeis-a221211.R1.H1.R1 of step oeis-a221211.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a221211_R1_H1_R1

/-- Prime exponents in the progression beginning at `7`. -/
def H1 : Prop :=
  {m : ℕ | (60 * m + 7).Prime ∧ LucasLehmerTest (60 * m + 7) ∧
    (2 ^ 7 * (2 ^ 60) ^ m + 3).Prime}.Finite

/-- Prime exponents in the progression beginning at `19`. -/
def H2 : Prop :=
  {m : ℕ | (60 * m + 19).Prime ∧ LucasLehmerTest (60 * m + 19) ∧
    (2 ^ 19 * (2 ^ 60) ^ m + 3).Prime}.Finite

/-- Prime exponents in the progression beginning at `31`. -/
def H3 : Prop :=
  {m : ℕ | (60 * m + 31).Prime ∧ LucasLehmerTest (60 * m + 31) ∧
    (2 ^ 31 * (2 ^ 60) ^ m + 3).Prime}.Finite

private theorem surviving_residues {k : ℕ} (hr : k % 12 = 7)
    (hk : k.Prime) (hp : (2 ^ k + 3).Prime) :
    k % 60 = 7 ∨ k % 60 = 19 ∨ k % 60 = 31 := by
  have hk7 : 7 ≤ k := by omega
  have h5 : k % 5 ≠ 0 := by
    intro h
    have hd : 5 ∣ k := Nat.dvd_of_mod_eq_zero h
    have he := (Nat.prime_dvd_prime_iff_eq (by decide) hk).mp hd
    omega
  have h43 : k % 60 ≠ 43 := by
    intro h
    have hperiod : 2 ^ 60 ≡ 1 [MOD 11] := by norm_num [Nat.ModEq]
    have hpow := (hperiod.pow (k / 60)).mul_right (2 ^ 43)
    have he : 60 * (k / 60) + 43 = k := by omega
    rw [← pow_mul, ← pow_add, he, one_pow, one_mul] at hpow
    have hmod : (2 : ℕ) ^ k % 11 = 8 := by
      simpa [Nat.ModEq] using hpow
    have hd : 11 ∣ 2 ^ k + 3 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd
    have hlarge : (2 : ℕ) ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk7
    norm_num at hlarge
    omega
  omega

private theorem finite_progression (r : ℕ)
    (h : {m : ℕ | (60 * m + r).Prime ∧ LucasLehmerTest (60 * m + r) ∧
      (2 ^ r * (2 ^ 60) ^ m + 3).Prime}.Finite) :
    {k : ℕ | 3 ≤ k ∧ k % 60 = r ∧ (mersenne k).Prime ∧ (2 ^ k + 3).Prime}.Finite := by
  refine (h.image (fun m => 60 * m + r)).subset ?_
  rintro k ⟨hk, hr, hm, hp⟩
  have he : 60 * (k / 60) + r = k := by omega
  refine ⟨k / 60, ⟨?_, ?_, ?_⟩, he⟩
  · rw [he]
    exact Nat.Prime.of_mersenne hm
  · rw [he]
    exact lucas_lehmer_necessity k hk hm
  · rw [mul_comm (2 ^ r), ← pow_mul, ← pow_add, he]
    exact hp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a221211_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a221211_R1.H1
  refine (((finite_progression 7 h1).union (finite_progression 19 h2)).union
    (finite_progression 31 h3)).subset ?_
  rintro k ⟨hr, hm, hp⟩
  have hk : 3 ≤ k := by omega
  have hm' : (mersenne k).Prime := hm
  rcases surviving_residues hr (Nat.Prime.of_mersenne hm') hp with h | h | h
  · exact Or.inl (Or.inl ⟨hk, h, hm', hp⟩)
  · exact Or.inl (Or.inr ⟨hk, h, hm', hp⟩)
  · exact Or.inr ⟨hk, h, hm', hp⟩

end OMA.R_oeis_a221211_R1_H1_R1
