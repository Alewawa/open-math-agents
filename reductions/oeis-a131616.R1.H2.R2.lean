import OMAReductions.R_oeis_a131616_R1

-- Reduction oeis-a131616.R1.H2.R2 of step oeis-a131616.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a131616_R1_H2_R2

/-- A bounded certificate using only the last 112 decimal digits. -/
def H1 : Prop :=
  ∀ t : ℕ, t < 2 ^ 15 →
    6 ∈ Nat.digits 10 (3 ^ (10 ^ 9 + 1 + t) % 10 ^ 112)

/-- For the remaining exponents, the middle block contains a 6 whenever both
end blocks omit it. The width of the end blocks grows with the exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ^ 9 + 2 ^ 15 < k →
    let n := 3 ^ k
    let w := max 112 (Nat.log 10 k + 1)
    let p := Nat.log 10 n + 1 - w
    6 ∉ Nat.digits 10 (n % 10 ^ w) →
    6 ∉ Nat.digits 10 (n / 10 ^ p) →
    6 ∈ Nat.digits 10 ((n % 10 ^ p) / 10 ^ w)

private theorem mem_digits_iff (n : ℕ) :
    6 ∈ Nat.digits 10 n ↔ ∃ i : ℕ, n / 10 ^ i % 10 = 6 := by
  constructor
  · intro h
    obtain ⟨i, hi, hd⟩ := List.mem_iff_getElem.mp h
    refine ⟨i, ?_⟩
    rw [← Nat.getD_digits n i (by decide : 2 ≤ 10),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact hd
  · rintro ⟨i, hi⟩
    rw [← Nat.getD_digits n i (by decide : 2 ≤ 10)] at hi
    by_cases h : i < (Nat.digits 10 n).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at hi
      exact List.mem_iff_getElem.mpr ⟨i, h, hi⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)] at hi
      contradiction

private theorem mem_digits_of_div (n w : ℕ)
    (h : 6 ∈ Nat.digits 10 (n / 10 ^ w)) : 6 ∈ Nat.digits 10 n := by
  obtain ⟨i, hi⟩ := (mem_digits_iff _).mp h
  exact (mem_digits_iff _).mpr ⟨w + i, by
    rwa [pow_add, ← Nat.div_div_eq_div_mul]⟩

private theorem mem_digits_of_mod (n w : ℕ)
    (h : 6 ∈ Nat.digits 10 (n % 10 ^ w)) : 6 ∈ Nat.digits 10 n := by
  obtain ⟨i, hi⟩ := (mem_digits_iff _).mp h
  have hlt : i < w := by
    by_contra! hle
    have hpow : 10 ^ w ≤ 10 ^ i := Nat.pow_le_pow_right (by decide) hle
    have hz := Nat.div_eq_of_lt ((Nat.mod_lt n (by positivity : 0 < 10 ^ w)).trans_le hpow)
    rw [hz] at hi
    contradiction
  have he : w = i + ((w - i - 1) + 1) := by omega
  rw [he, pow_add, Nat.mod_mul_right_div_self, pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 _)] at hi
  exact (mem_digits_iff _).mpr ⟨i, hi⟩

theorem main : H1 → H2 → OMA.R_oeis_a131616_R1.H2 := by
  intro h1 h2 k hk
  by_cases hsmall : k ≤ 10 ^ 9 + 2 ^ 15
  · let t := k - (10 ^ 9 + 1)
    have ht : t < 2 ^ 15 := by dsimp [t]; omega
    have he : 10 ^ 9 + 1 + t = k := by dsimp [t]; omega
    have hd := h1 t ht
    rw [he] at hd
    exact mem_digits_of_mod _ _ hd
  · let n := 3 ^ k
    let w := max 112 (Nat.log 10 k + 1)
    let p := Nat.log 10 n + 1 - w
    change 6 ∈ Nat.digits 10 n
    by_cases hlo : 6 ∈ Nat.digits 10 (n % 10 ^ w)
    · exact mem_digits_of_mod _ _ hlo
    by_cases hhi : 6 ∈ Nat.digits 10 (n / 10 ^ p)
    · exact mem_digits_of_div _ _ hhi
    have hmid : 6 ∈ Nat.digits 10 ((n % 10 ^ p) / 10 ^ w) :=
      h2 k (Nat.lt_of_not_ge hsmall) hlo hhi
    exact mem_digits_of_mod _ _ (mem_digits_of_div _ _ hmid)

end OMA.R_oeis_a131616_R1_H2_R2
