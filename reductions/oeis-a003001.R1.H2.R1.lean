import OMAReductions.R_oeis_a003001_R1

-- Reduction oeis-a003001.R1.H2.R1 of step oeis-a003001.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a003001_R1_H2_R1

open OMA.S_oeis_a003001 (p10 persistence)

/-- Ten more iterations suffice for products with no factor of 5. -/
def H1 : Prop :=
  ∀ a b d : ℕ, p10^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10

/-- Ten more iterations suffice for odd products with a factor of 5. -/
def H2 : Prop :=
  ∀ b c d : ℕ, p10^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10

private theorem digit_factorization {x : ℕ} (hx : x < 10) :
    x = 0 ∨ ∃ a b c d : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  interval_cases x
  · exact Or.inl rfl
  · exact Or.inr ⟨0, 0, 0, 0, rfl⟩
  · exact Or.inr ⟨1, 0, 0, 0, rfl⟩
  · exact Or.inr ⟨0, 1, 0, 0, rfl⟩
  · exact Or.inr ⟨2, 0, 0, 0, rfl⟩
  · exact Or.inr ⟨0, 0, 1, 0, rfl⟩
  · exact Or.inr ⟨1, 1, 0, 0, rfl⟩
  · exact Or.inr ⟨0, 0, 0, 1, rfl⟩
  · exact Or.inr ⟨3, 0, 0, 0, rfl⟩
  · exact Or.inr ⟨0, 2, 0, 0, rfl⟩

private theorem digit_list_factorization (digits : List ℕ)
    (h : ∀ x ∈ digits, x < 10) :
    digits.prod = 0 ∨ ∃ a b c d : ℕ, digits.prod = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  induction digits with
  | nil => exact Or.inr ⟨0, 0, 0, 0, rfl⟩
  | cons x xs ih =>
    rcases digit_factorization (h x (by simp)) with hx | ⟨a, b, c, d, hx⟩
    · exact Or.inl (by simp [hx])
    rcases ih (fun y hy => h y (List.mem_cons_of_mem x hy)) with hs | ⟨e, f, g, j, hs⟩
    · exact Or.inl (by simp [hs])
    refine Or.inr ⟨a + e, b + f, c + g, d + j, ?_⟩
    rw [List.prod_cons, hx, hs]
    simp only [pow_add]
    ac_rfl

private theorem p10_factorization (n : ℕ) :
    p10 n = 0 ∨ ∃ a b c d : ℕ, p10 n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  by_cases hn : n = 0
  · exact Or.inl (by simp [p10, hn])
  · rw [p10, if_neg hn]
    exact digit_list_factorization _ (fun x hx => Nat.digits_lt_base (by decide) hx)

private theorem p10_ten_mul (m : ℕ) : p10 (10 * m) = 0 := by
  by_cases hm : m = 0
  · simp [hm, p10]
  · rw [p10, if_neg (by positivity), Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hm)]
    simp

private theorem iterate_p10_zero (k : ℕ) : p10^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, show p10 0 = 0 by rfl, ih]

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1.H2 := by
  intro h1 h2 n
  apply Nat.sInf_le (s := {k : ℕ | p10^[k] n < 10})
  change p10^[Nat.succ 10] n < 10
  rw [Function.iterate_succ_apply]
  rcases p10_factorization n with hn | ⟨a, b, c, d, hn⟩
  · rw [hn, iterate_p10_zero]
    decide
  rw [hn]
  cases c with
  | zero =>
    simpa only [pow_zero, mul_one] using h1 a b d
  | succ c =>
    cases a with
    | zero =>
      simpa only [pow_zero, one_mul] using h2 b c d
    | succ a =>
      have hmul : 2 ^ (a + 1) * 3 ^ b * 5 ^ (c + 1) * 7 ^ d =
          10 * (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by
        rw [pow_succ (2 : ℕ), pow_succ (5 : ℕ)]
        calc
          _ = (2 * 5) * (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by ac_rfl
          _ = _ := rfl
      change p10^[Nat.succ 9] (2 ^ (a + 1) * 3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10
      rw [hmul, Function.iterate_succ_apply, p10_ten_mul, iterate_p10_zero]
      decide

end OMA.R_oeis_a003001_R1_H2_R1
