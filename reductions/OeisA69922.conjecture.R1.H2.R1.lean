import OMAReductions.R_OeisA69922_conjecture_R1

-- Reduction OeisA69922.conjecture.R1.H2.R1 of step OeisA69922.conjecture.R1.H2
-- Credit: @Alewawa

/-! Prime powers in the interval starting at `n ^ n`. -/

namespace OMA.R_OeisA69922_conjecture_R1_H2_R1

/-- The left-open interval contains a prime power of positive exponent. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → ∃ x : ℕ, n ^ n < x ∧ x ≤ n ^ n + n ^ 2 ∧ IsPrimePow x

/-- A higher prime power with exponent coprime to `n` cannot lie in the interval. -/
def H2 : Prop :=
  ∀ n p k : ℕ, 9 < n → p.Prime → 2 ≤ k → n.Coprime k →
    n ^ n < p ^ k → n ^ n + n ^ 2 < p ^ k

private theorem pow_gap_of_dvd {n d b : ℕ} (hn : 9 < n) (hd : 2 ≤ d)
    (hdn : d ∣ n) (h : n ^ n < b ^ d) : n ^ n + n ^ 2 < b ^ d := by
  obtain ⟨m, hm⟩ := hdn
  have hmpos : 1 ≤ m := by
    by_contra! hmpos
    have hmzero : m = 0 := by omega
    simp [hmzero] at hm
    omega
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩
  have hexp : 2 ≤ m * (j + 1) := by
    by_cases hj : j = 0
    · simp [hj] at hm ⊢
      omega
    · calc
        2 ≤ j + 1 := by omega
        _ = 1 * (j + 1) := by simp
        _ ≤ m * (j + 1) := Nat.mul_le_mul_right _ hmpos
  let a := n ^ m
  have hn_pow : a ^ (j + 2) = n ^ n := by
    dsimp [a]
    rw [← pow_mul, Nat.mul_comm m, ← hm]
  have ha2 : n ^ 2 ≤ a ^ (j + 1) := by
    dsimp [a]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) hexp
  have hab : a + 1 ≤ b := by
    by_contra! hlt
    have hb : b ≤ a := by omega
    exact (not_le_of_gt h) ((Nat.pow_le_pow_left hb _).trans_eq hn_pow)
  calc
    n ^ n + n ^ 2 ≤ a ^ (j + 2) + a ^ (j + 1) := by
      rw [hn_pow]
      exact Nat.add_le_add_left ha2 _
    _ = a ^ (j + 1) * (a + 1) := by rw [pow_succ, Nat.mul_add, Nat.mul_one]
    _ < (a + 1) ^ (j + 1) * (a + 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by omega)) (by omega)
    _ = (a + 1) ^ (j + 2) := (pow_succ (a + 1) (j + 1)).symm
    _ ≤ b ^ (j + 2) := Nat.pow_le_pow_left hab _

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨x, hxlo, hxhi, hx⟩ := h1 n hn
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff x).mp hx
  have hk1 : k = 1 := by
    by_contra hk1
    by_cases hcop : n.Coprime k
    · exact (not_lt_of_ge hxhi) (h2 n p k hn hp (by omega) hcop hxlo)
    · have hg1 : n.gcd k ≠ 1 := by
        intro hg
        exact hcop (Nat.coprime_iff_gcd_eq_one.mpr hg)
      have hgd : 2 ≤ n.gcd k := by
        have hpos := Nat.gcd_pos_of_pos_left k (show 0 < n by omega)
        omega
      obtain ⟨t, ht⟩ := Nat.gcd_dvd_right n k
      have hpw : (p ^ t) ^ (n.gcd k) = p ^ k := by
        rw [← pow_mul, Nat.mul_comm t, ← ht]
      have hgap := pow_gap_of_dvd (b := p ^ t) hn hgd (Nat.gcd_dvd_left n k) (by rwa [hpw])
      exact (not_lt_of_ge hxhi) (by simpa only [hpw] using hgap)
  subst k
  simp only [pow_one] at hxlo hxhi
  unfold OeisA69922.a
  exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hxlo.le, hxhi⟩, hp⟩⟩

end OMA.R_OeisA69922_conjecture_R1_H2_R1
