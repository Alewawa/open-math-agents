import OMAReductions.R_OeisA281976_conjecture_R1
import Mathlib.Data.Nat.Dist
import Mathlib.NumberTheory.SumTwoSquares

-- Reduction OeisA281976.conjecture.R1.H1.R2 of step OeisA281976.conjecture.R1.H1
-- Credit: @Alewawa

/-!
The initial shifts come from the one-parameter cases `y = 0`, `x = 0`, and `x = 1`.
The remaining search uses factor pairs of `6 * y` and the sum-of-two-squares criterion.
-/

namespace OMA.R_OeisA281976_conjecture_R1_H1_R2

open OeisA281976

private def NormAfter (n s k : ℕ) : Prop :=
  s ≤ n ∧ k ∣ n - s ∧
    ∀ q ∈ ((n - s) / k).primeFactors,
      q % 4 = 3 → Even (padicValNat q ((n - s) / k))

private def firstRoot (d u v : ℕ) : ℕ :=
  (2 * d * u).dist ((3 / d) * v)

private def shift (d u v : ℕ) : ℕ :=
  firstRoot d u v ^ 4 + (u * v) ^ 2

/-- For the class `1 mod 4`, test the residual itself or its quotient by four. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    (∀ a : ℕ, ¬ NormAfter n (a ^ 4) 1) →
    (∀ a : ℕ, ¬ NormAfter n ((6 * a ^ 2) ^ 2) 1) →
    (∀ t : ℕ, 6 ∣ t * (t + 1) → ¬ NormAfter n (1 + (t * (t + 1) / 6) ^ 2) 1) →
    ∃ d u v : ℕ, d ∣ 3 ∧
      ((v % 2 = 0 ∧ NormAfter n (shift d u v) 1) ∨
       (v % 2 = 1 ∧ u % 2 = 0 ∧ NormAfter n (shift d u v) 4))

/-- For the class `3 mod 4`, the second factor is odd and the test depends on the first. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    (∀ a : ℕ, ¬ NormAfter n (a ^ 4) 1) →
    (∀ t : ℕ, 6 ∣ t * (t + 1) → ¬ NormAfter n (1 + (t * (t + 1) / 6) ^ 2) 1) →
    ∃ d u v : ℕ, d ∣ 3 ∧ v % 2 = 1 ∧
      ((u % 2 = 0 ∧ NormAfter n (shift d u v) 2) ∨
       (u % 2 = 1 ∧ NormAfter n (shift d u v) 1))

private lemma assemble {n k x y : ℕ} (hk : ∃ a b : ℕ, k = a ^ 2 + b ^ 2)
    (hx : IsSquare x) (hy : IsSquare (x + 24 * y))
    (h : NormAfter n (x ^ 2 + y ^ 2) k) : A n := by
  obtain ⟨a, b, hab⟩ := hk
  obtain ⟨hle, hd, hnorm⟩ := h
  obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr hnorm
  obtain ⟨z, w, hzw⟩ := Nat.sq_add_sq_mul hab huv
  rw [Nat.mul_div_cancel' hd] at hzw
  rcases le_total z w with h | h
  · exact ⟨x, y, z, w, by omega, h, hx, hy⟩
  · exact ⟨x, y, w, z, by omega, h, hx, hy⟩

private lemma dist_sq_add_four_mul (a b : ℕ) :
    (a.dist b) ^ 2 + 4 * (a * b) = (a + b) ^ 2 := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hba]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Nat.add_sub_cancel_left]
    ring

private lemma ofFactors {n d u v k : ℕ} (hd : d ∣ 3)
    (hk : ∃ a b : ℕ, k = a ^ 2 + b ^ 2)
    (h : NormAfter n (shift d u v) k) : A n := by
  let a := 2 * d * u
  let b := (3 / d) * v
  have hab : a * b = 6 * (u * v) := calc
    a * b = 2 * (d * (3 / d)) * (u * v) := by dsimp [a, b]; ring
    _ = _ := by rw [Nat.mul_div_cancel' hd]
  have hy : IsSquare (firstRoot d u v ^ 2 + 24 * (u * v)) := by
    refine ⟨a + b, ?_⟩
    change (a.dist b) ^ 2 + 24 * (u * v) = (a + b) * (a + b)
    calc
      _ = (a.dist b) ^ 2 + 4 * (a * b) := by rw [hab]; ring
      _ = (a + b) ^ 2 := dist_sq_add_four_mul a b
      _ = _ := pow_two _
  apply assemble hk ⟨firstRoot d u v, pow_two _⟩ hy
  simpa only [shift, ← pow_mul] using h

theorem main : H1 → H2 → OMA.R_OeisA281976_conjecture_R1.H1 := by
  classical
  intro h1 h2 n hodd hfree
  by_cases hy0 : ∃ a : ℕ, NormAfter n (a ^ 4) 1
  · obtain ⟨a, ha⟩ := hy0
    apply assemble (x := a ^ 2) (y := 0) ⟨1, 0, rfl⟩ ⟨a, pow_two a⟩
    · simpa using (show IsSquare (a ^ 2) from ⟨a, pow_two a⟩)
    · simpa [← pow_mul] using ha
  have hy0' : ∀ a : ℕ, ¬ NormAfter n (a ^ 4) 1 := fun a ha => hy0 ⟨a, ha⟩
  by_cases hx1 : ∃ t : ℕ, 6 ∣ t * (t + 1) ∧ NormAfter n (1 + (t * (t + 1) / 6) ^ 2) 1
  · obtain ⟨t, hd, ht⟩ := hx1
    let y := t * (t + 1) / 6
    have heq : y * 6 = t * (t + 1) := Nat.div_mul_cancel hd
    apply assemble (x := 1) (y := y) ⟨1, 0, rfl⟩ ⟨1, rfl⟩
    · exact ⟨2 * t + 1, by nlinarith only [heq]⟩
    · exact ht
  have hx1' : ∀ t : ℕ, 6 ∣ t * (t + 1) → ¬ NormAfter n (1 + (t * (t + 1) / 6) ^ 2) 1 :=
    fun t hd ht => hx1 ⟨t, hd, ht⟩
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with hmod | hmod
  · by_cases hx0 : ∃ a : ℕ, NormAfter n ((6 * a ^ 2) ^ 2) 1
    · obtain ⟨a, ha⟩ := hx0
      apply assemble (x := 0) (y := 6 * a ^ 2) ⟨1, 0, rfl⟩ ⟨0, rfl⟩
      · exact ⟨12 * a, by ring⟩
      · simpa using ha
    obtain ⟨d, u, v, hd, hv | hv⟩ := h1 n hmod hfree hy0' (fun a ha => hx0 ⟨a, ha⟩) hx1'
    · exact ofFactors hd ⟨1, 0, rfl⟩ hv.2
    · exact ofFactors hd ⟨2, 0, rfl⟩ hv.2.2
  · obtain ⟨d, u, v, hd, _, hu | hu⟩ := h2 n hmod hfree hy0' hx1'
    · exact ofFactors hd ⟨1, 1, rfl⟩ hu.2
    · exact ofFactors hd ⟨1, 0, rfl⟩ hu.2

end OMA.R_OeisA281976_conjecture_R1_H1_R2
