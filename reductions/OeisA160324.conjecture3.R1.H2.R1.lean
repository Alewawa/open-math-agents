import OMAReductions.R_OeisA160324_conjecture3_R1
import Mathlib.Data.Nat.Factorization.Induction

-- Reduction OeisA160324.conjecture3.R1.H2.R1 of step OeisA160324.conjecture3.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1

/-- Every positive power of a prime occurs as a representation count. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e → ∃ n : ℕ, OeisA160324.a n = p ^ e

/-- The product of two coprime representation counts greater than one also occurs. -/
def H2 : Prop :=
  ∀ r s : ℕ, 1 < r → 1 < s → r.Coprime s →
    (∃ i : ℕ, OeisA160324.a i = r) →
    (∃ j : ℕ, OeisA160324.a j = s) →
    ∃ n : ℕ, OeisA160324.a n = r * s

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1.H2 := by
  intro primePowers coprimeProducts k hk
  have allPositive : ∀ m : ℕ, 0 < m → ∃ n : ℕ, OeisA160324.a n = m := by
    refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
    · intro p e hp he _
      exact primePowers p e hp he
    · intro h
      exact (Nat.lt_irrefl 0 h).elim
    · intro _
      exact ⟨0, by decide⟩
    · intro r s hr hs hrs ihR ihS _
      exact coprimeProducts r s hr hs hrs
        (ihR (Nat.zero_lt_of_lt hr)) (ihS (Nat.zero_lt_of_lt hs))
  exact allPositive k (Nat.zero_lt_of_lt hk)

end OMA.R_OeisA160324_conjecture3_R1_H2_R1
