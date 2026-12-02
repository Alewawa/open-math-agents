import OMAReductions.R_OeisA103151_conjecture_R1

-- Reduction OeisA103151.conjecture.R1.H1.R2 of step OeisA103151.conjecture.R1.H1
-- Credit: @Alewawa

/-!
Write `2 * n + 1 = 3 * m` with `m` odd. The residue of `m` modulo four
determines the residue of the second prime modulo four. Testing small
primes in either slot leaves two covering problems for sums of indices
of prime progressions.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H1_R2

open OeisA103151

/-- For odd `m ≥ 101`, this tests for a prime at most 97 in either slot. -/
private def hasSmallPrimePair (m : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ 97 ∧ r.Prime ∧ r ≠ 2 ∧
    ((3 * m - 2 * r).Prime ∨ ((3 * m - r) / 2).Prime)

/-- For centers congruent to 1 modulo 4, cover the remaining indices by
sums from the prime progressions for `q` congruent to 1 or 5 modulo 12. -/
def H1 : Prop :=
  ∀ k : ℕ, 101 ≤ 4 * k + 1 → ¬ (4 * k + 1).Prime →
    ¬ hasSmallPrimePair (4 * k + 1) →
    ∃ i j : ℕ,
      (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 1).Prime) ∨
      (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 5).Prime)

/-- For centers congruent to 3 modulo 4, cover the remaining indices by
sums from the prime progressions for `q` congruent to 7 or 11 modulo 12. -/
def H2 : Prop :=
  ∀ k : ℕ, 101 ≤ 4 * k + 3 → ¬ (4 * k + 3).Prime →
    ¬ hasSmallPrimePair (4 * k + 3) →
    ∃ i j : ℕ,
      (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨
      (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime)

private theorem one_le_a_of_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hsum : 2 * p + q = 2 * n + 1) : 1 ≤ a n := by
  have hq2 := hq.two_le
  rw [a, Finset.one_le_card]
  refine ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hp, hp2, by omega, ?_⟩⟩
  rwa [show 2 * n + 1 - 2 * p = q by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small_centers : ∀ i : Fin 50, 1 ≤ i.val → 1 ≤ a (3 * i.val + 1) := by
  decide

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1.H1 := by
  intro h1 h2 n hn hnmod
  let m := 2 * (n / 3) + 1
  have htotal : 2 * n + 1 = 3 * m := by dsimp [m]; omega
  have hodd : m % 2 = 1 := by dsimp [m]; omega
  by_cases hlarge : 101 ≤ m
  · by_cases hprime : m.Prime
    · exact one_le_a_of_primes hprime hprime (by omega) (by omega)
    classical
    by_cases hsmall : hasSmallPrimePair m
    · obtain ⟨r, hr, hrPrime, hrNeTwo, hq | hp⟩ := hsmall
      · exact one_le_a_of_primes hrPrime hq hrNeTwo (by omega)
      · have hrOdd := (Nat.Prime.mod_two_eq_one_iff_ne_two hrPrime).2 hrNeTwo
        exact one_le_a_of_primes hp hrPrime (by omega) (by omega)
    let k := m / 4
    have hclasses : m = 4 * k + 1 ∨ m = 4 * k + 3 := by dsimp [k]; omega
    rcases hclasses with hcenter | hcenter
    · rw [hcenter] at hlarge hprime hsmall htotal
      obtain ⟨i, j, ⟨hij, hp, hq⟩ | ⟨hij, hp, hq⟩⟩ := h1 k hlarge hprime hsmall
      · exact one_le_a_of_primes hp hq (by omega) (by omega)
      · exact one_le_a_of_primes hp hq (by omega) (by omega)
    · rw [hcenter] at hlarge hprime hsmall htotal
      obtain ⟨i, j, ⟨hij, hp, hq⟩ | ⟨hij, hp, hq⟩⟩ := h2 k hlarge hprime hsmall
      · exact one_le_a_of_primes hp hq (by omega) (by omega)
      · exact one_le_a_of_primes hp hq (by omega) (by omega)
  · let i : Fin 50 := ⟨n / 3, by dsimp [m] at hlarge; omega⟩
    have hi : 1 ≤ i.val := by dsimp [i]; omega
    have hn' : 3 * i.val + 1 = n := by dsimp [i]; omega
    simpa only [hn'] using small_centers i hi

end OMA.R_OeisA103151_conjecture_R1_H1_R2
