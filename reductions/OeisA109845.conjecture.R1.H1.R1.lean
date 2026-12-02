import OMAReductions.R_OeisA109845_conjecture_R1
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Reducción mediante la congruencia de Fermat en base 2 y órdenes locales. -/

-- Reduction OeisA109845.conjecture.R1.H1.R1 of step OeisA109845.conjecture.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA109845_conjecture_R1_H1_R1

open OeisA109845

/-- La congruencia de Fermat en base 2 se cumple en índices arbitrariamente grandes. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ n > b, 1 < a n ∧ (2 : ZMod (a n)) ^ (a n - 1) = 1

/-- Si un término tardío tiene dos divisores primos distintos, algún divisor primo
detecta una obstrucción mediante el orden multiplicativo de 2. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n > B,
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ a n ∧ q ∣ a n ∧ p ≠ q) →
    ∃ r : ℕ, r.Prime ∧ r ∣ a n ∧ ¬ (orderOf (2 : ZMod r) ∣ a n - 1)

theorem main : H1 → H2 → OMA.R_OeisA109845_conjecture_R1.H1 := by
  intro hits obstructions b
  obtain ⟨B, hB⟩ := obstructions
  obtain ⟨n, hn, hnval, hFermat⟩ := hits (max b B)
  let p := (a n).minFac
  have hp : p.Prime := Nat.minFac_prime (ne_of_gt hnval)
  have hpd : p ∣ a n := Nat.minFac_dvd (a n)
  have hUnique : ∃! q : ℕ, q.Prime ∧ q ∣ a n := by
    refine ⟨p, ⟨hp, hpd⟩, ?_⟩
    rintro q ⟨hq, hqd⟩
    by_contra hqp
    obtain ⟨r, _, hrd, hOrder⟩ :=
      hB n (lt_of_le_of_lt (le_max_right b B) hn) ⟨q, p, hq, hp, hqd, hpd, hqp⟩
    have hLocal : (2 : ZMod r) ^ (a n - 1) = 1 := by
      let f : ZMod (a n) →+* ZMod r := ZMod.castHom hrd (ZMod r)
      simpa only [map_pow, map_ofNat, map_one] using congrArg f hFermat
    exact hOrder (orderOf_dvd_of_pow_eq_one hLocal)
  have hPower : IsPrimePow (a n) := isPrimePow_iff_unique_prime_dvd.mpr hUnique
  obtain ⟨q, e, hq, he, heq⟩ := (isPrimePow_nat_iff (a n)).mp hPower
  exact ⟨n, lt_of_le_of_lt (le_max_left b B) hn, q, e, hq, he, heq.symm⟩

end OMA.R_OeisA109845_conjecture_R1_H1_R1
