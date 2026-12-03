import OMAReductions.R_oeis_a131617_R1

-- Reduction oeis-a131617.R1.H2.R2 of step oeis-a131617.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a131617_R1_H2_R2

private def afterSuffix (x : ℕ) : ℕ := x / 10 ^ 146

private def middleModulus (x : ℕ) : ℕ :=
  10 ^ (Nat.log 10 (afterSuffix x) - 3)

private def avoidsFiveAtEnds (x : ℕ) : Prop :=
  5 ∉ Nat.digits 10 (x % 10 ^ 146) ∧
  5 ∉ Nat.digits 10 (afterSuffix x / middleModulus x)

/-- The first million exponents in the tail can be checked with a fixed modulus. -/
def H1 : Prop :=
  ∀ k : ℕ, 10 ^ 9 < k → k ≤ 10 ^ 9 + 10 ^ 6 →
    5 ∈ Nat.digits 10 (3 ^ k % 10 ^ 146)

/-- For the even exponents surviving both end checks, search the middle block. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 9 + 10 ^ 6 < 2 * n → avoidsFiveAtEnds (9 ^ n) →
    5 ∈ Nat.digits 10 (afterSuffix (9 ^ n) % middleModulus (9 ^ n))

/-- For the odd exponents surviving both end checks, search the middle block. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ^ 9 + 10 ^ 6 < 2 * n + 1 → avoidsFiveAtEnds (3 * 9 ^ n) →
    5 ∈ Nat.digits 10 (afterSuffix (3 * 9 ^ n) % middleModulus (3 * 9 ^ n))

private theorem five_of_blocks (x m : ℕ)
    (h : 5 ∈ Nat.digits 10 (x % 10 ^ m) ∨ 5 ∈ Nat.digits 10 (x / 10 ^ m)) :
    5 ∈ Nat.digits 10 x := by
  let r := x % 10 ^ m
  let q := x / 10 ^ m
  have hx : r + 10 ^ m * q = x := Nat.mod_add_div _ _
  change 5 ∈ Nat.digits 10 r ∨ 5 ∈ Nat.digits 10 q at h
  by_cases hq : q = 0
  · have hr : r = x := by simpa [hq] using hx
    simpa [hq, hr] using h
  · have hlen : (Nat.digits 10 r).length ≤ m :=
      (Nat.digits_length_le_iff (by decide) r).2 (Nat.mod_lt _ (by positivity))
    have hsplit := Nat.digits_append_zeroes_append_digits
      (b := 10) (k := m - (Nat.digits 10 r).length) (n := r)
      (by decide) (Nat.pos_of_ne_zero hq)
    rw [Nat.add_sub_of_le hlen, hx] at hsplit
    rw [← hsplit]
    rcases h with hs | hp
    · exact List.mem_append_left _ (List.mem_append_left _ hs)
    · exact List.mem_append_right _ hp

private theorem five_of_middle (x : ℕ)
    (h : avoidsFiveAtEnds x →
      5 ∈ Nat.digits 10 (afterSuffix x % middleModulus x)) :
    5 ∈ Nat.digits 10 x := by
  by_cases hs : 5 ∈ Nat.digits 10 (x % 10 ^ 146)
  · exact five_of_blocks x 146 (Or.inl hs)
  refine five_of_blocks x 146 (Or.inr ?_)
  change 5 ∈ Nat.digits 10 (afterSuffix x)
  apply five_of_blocks (afterSuffix x) (Nat.log 10 (afterSuffix x) - 3)
  by_cases hp : 5 ∈ Nat.digits 10 (afterSuffix x / middleModulus x)
  · exact Or.inr hp
  · exact Or.inl (h ⟨hs, hp⟩)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a131617_R1.H2 := by
  intro h1 h2 h3 k hk
  by_cases hsmall : k ≤ 10 ^ 9 + 10 ^ 6
  · exact five_of_blocks (3 ^ k) 146 (Or.inl (h1 k hk hsmall))
  · have hlarge : 10 ^ 9 + 10 ^ 6 < k := lt_of_not_ge hsmall
    let n := k / 2
    have hparity : k = 2 * n ∨ k = 2 * n + 1 := by
      dsimp [n]
      omega
    rcases hparity with he | ho
    · have hx : (3 : ℕ) ^ k = 9 ^ n := by
        rw [he, pow_mul]
        rfl
      rw [hx]
      exact five_of_middle _ (h2 n (by simpa only [he] using hlarge))
    · have hx : (3 : ℕ) ^ k = 3 * 9 ^ n := by
        rw [ho, pow_succ', pow_mul]
        rfl
      rw [hx]
      exact five_of_middle _ (h3 n (by simpa only [ho] using hlarge))

end OMA.R_oeis_a131617_R1_H2_R2
