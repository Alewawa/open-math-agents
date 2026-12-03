import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1

-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R1 of step Gilbreath.gilbreath_conjecture.R1.H2
-- Credit: @Alewawa

/-! La reducción controla las dos primeras columnas a partir de la fila 500. -/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1

def H1 : Prop :=
  Gilbreath.d 500 0 = 1 ∧ Gilbreath.d 500 1 = 2

def H2 : Prop :=
  ∀ r : ℕ, 500 ≤ r → Gilbreath.d r 1 = 0 → Gilbreath.d r 2 ≤ 2

def H3 : Prop :=
  ∀ r : ℕ, 500 ≤ r → Gilbreath.d r 1 = 2 → Gilbreath.d r 2 ≤ 4

private theorem d_succ (r n : ℕ) :
    Gilbreath.d (r + 1) n =
      Int.natAbs ((Gilbreath.d r (n + 1) : ℤ) - Gilbreath.d r n) := rfl

private theorem odd_nth_prime {n : ℕ} (hn : 0 < n) :
    Odd (Nat.nth Nat.Prime n) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  apply hp.odd_of_ne_two
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hn
  rw [Nat.nth_prime_zero_eq_two] at hlt
  omega

private theorem even_d_succ (r : ℕ) : ∀ n : ℕ, 0 < n → Even (Gilbreath.d (r + 1) n) := by
  induction r with
  | zero =>
    intro n hn
    rw [d_succ, Int.natAbs_even]
    change Even ((Nat.nth Nat.Prime (n + 1) : ℤ) - Nat.nth Nat.Prime n)
    obtain ⟨a, ha⟩ := odd_nth_prime (n := n + 1) (by omega)
    obtain ⟨b, hb⟩ := odd_nth_prime hn
    refine ⟨(a : ℤ) - b, ?_⟩
    omega
  | succ r ih =>
    intro n hn
    rw [d_succ, Int.natAbs_even]
    obtain ⟨a, ha⟩ := ih (n + 1) (by omega)
    obtain ⟨b, hb⟩ := ih n hn
    refine ⟨(a : ℤ) - b, ?_⟩
    omega

theorem main : H1 → H2 → H3 → OMA.R_Gilbreath_gilbreath_conjecture_R1.H2 := by
  intro h1 h2 h3
  have rows : ∀ r : ℕ, 500 ≤ r → Gilbreath.d r 0 = 1 ∧ Gilbreath.d r 1 ≤ 2 := by
    refine Nat.le_induction ⟨h1.1, h1.2.le⟩ ?_
    intro r hr ih
    have he : Even (Gilbreath.d r 1) := by
      cases r with
      | zero => omega
      | succ r => exact even_d_succ r 1 (by decide)
    obtain ⟨hfirst, hsecond⟩ := ih
    have hcases : Gilbreath.d r 1 = 0 ∨ Gilbreath.d r 1 = 2 := by
      obtain ⟨t, ht⟩ := he
      omega
    have hright : Gilbreath.d r 2 ≤ Gilbreath.d r 1 + 2 := by
      rcases hcases with hzero | htwo
      · simpa [hzero] using h2 r hr hzero
      · simpa [htwo] using h3 r hr htwo
    constructor
    · rw [d_succ, hfirst]
      change Int.natAbs ((Gilbreath.d r 1 : ℤ) - 1) = 1
      omega
    · rw [d_succ]
      change Int.natAbs ((Gilbreath.d r 2 : ℤ) - Gilbreath.d r 1) ≤ 2
      omega
  intro k hk
  exact (rows (k : ℕ) (Nat.le_of_lt hk)).1

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1
