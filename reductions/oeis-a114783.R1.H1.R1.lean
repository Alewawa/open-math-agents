import OMAReductions.R_oeis_a114783_R1

-- Reduction oeis-a114783.R1.H1.R1 of step oeis-a114783.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a114783_R1_H1_R1

private def repunit (e : ℕ) : ℕ := (10 ^ e - 1) / 9

/-- At unbounded prime lengths, the repunit survives trial division up to
 the square root of one tenth of its value. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ e > B, e.Prime ∧
    ∀ p : ℕ, p.Prime → 10 * p ^ 2 ≤ repunit e → ¬ p ∣ repunit e

/-- At sufficiently large prime lengths, the repunit is never a product of
 two primes with the larger less than ten times the smaller. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ e > B, e.Prime →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < 10 * p →
      repunit e ≠ p * q

private lemma balanced_factors {n : ℕ} (hn : 1000 ≤ n) (hnp : ¬ n.Prime)
    (hsieve : ∀ p : ℕ, p.Prime → 10 * p ^ 2 ≤ n → ¬ p ∣ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < 10 * p ∧ n = p * q := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hfac : n = p * q := (Nat.mul_div_cancel' hpd).symm
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hnp
  have hcut : n < 10 * p ^ 2 := lt_of_not_ge (fun h => hsieve p hp h hpd)
  have hp10 : 10 ≤ p := by
    by_contra! h
    have hsq : p ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hq10 : q < 10 * p := by
    by_contra! h
    apply (not_le_of_gt hcut)
    calc
      10 * p ^ 2 = p * (10 * p) := by ring
      _ ≤ p * q := Nat.mul_le_mul_left p h
      _ = n := hfac.symm
  have hq : q.Prime := by
    by_contra h
    have hq2 : 2 ≤ q := hp.two_le.trans hpq
    have hr : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ n := ⟨p, hfac.trans (Nat.mul_comm p q)⟩
    have hpr : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd q).trans hqd)
    have hsq : p ^ 2 ≤ q :=
      (Nat.pow_le_pow_left hpr 2).trans (Nat.minFac_sq_le_self (by omega) h)
    have hmul : 10 * p ≤ p ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right p hp10
    exact (not_le_of_gt hq10) (hmul.trans hsq)
  exact ⟨p, q, hp, hq, hpq, hq10, hfac⟩

theorem main : H1 → H2 → OMA.R_oeis_a114783_R1.H1 := by
  intro h₁ h₂
  change ∀ B : ℕ, ∃ e > B, (repunit e).Prime
  intro B
  obtain ⟨N, hN⟩ := h₂
  obtain ⟨e, he, hep, hsieve⟩ := h₁ (max B (max N 3))
  refine ⟨e, by omega, ?_⟩
  by_contra hnp
  have hpow : (10 : ℕ) ^ 4 ≤ 10 ^ e :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlarge : 1000 ≤ repunit e := by
    unfold repunit
    norm_num at hpow
    omega
  obtain ⟨p, q, hp, hq, hpq, hq10, hfac⟩ := balanced_factors hlarge hnp hsieve
  exact hN e (by omega) hep p q hp hq hpq hq10 hfac

end OMA.R_oeis_a114783_R1_H1_R1
