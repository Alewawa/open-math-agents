import OMAReductions.R_Erdos393_erdos_393_R1

-- Reduction Erdos393.erdos_393.R1.H1.R1 of step Erdos393.erdos_393.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos393_erdos_393_R1_H1_R1

open scoped Nat

/-- Large factorials have a prime congruent to 3 modulo 4 of exponent one. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n ! ∧ ¬ p ^ 2 ∣ n !

/-- Finiteness for the Pell equation with its factorial constraint. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    {n : ℕ | ∃ d x y : ℕ, 1 < d ∧ 0 < x ∧ 0 < y ∧ Squarefree d ∧
      y ^ 2 = d * x ^ 2 + 1 ∧ (m * x * y) ^ 2 * d = n !}.Finite

/-- Finiteness for the two-coefficient equation with coprime squarefree coefficients. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    {n : ℕ | ∃ d e x y : ℕ, 1 < d ∧ 1 < e ∧ 0 < x ∧ 0 < y ∧
      Squarefree (d * e) ∧ e * y ^ 2 = d * x ^ 2 + 1 ∧
      (m * x * y) ^ 2 * (d * e) = n !}.Finite

private theorem gap_dvd {a m : ℕ} (hm : 0 < m)
    (h : m ^ 2 ∣ a * (a + m)) : m ∣ a := by
  obtain ⟨g, t, b, hg, htb, hm', ha'⟩ :=
    Nat.exists_coprime' (m := m) (n := a) (Nat.gcd_pos_of_pos_left a hm)
  have hscaled : g ^ 2 * t ^ 2 ∣ g ^ 2 * (b * (b + t)) := by
    rw [hm', ha'] at h
    convert h using 1 <;> ring
  have htdiv : t ∣ b * (b + t) :=
    (show t ∣ t ^ 2 from ⟨t, pow_two t⟩).trans
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos hg 2) hscaled)
  have ht : t = 1 :=
    (htb.mul_right (Nat.coprime_add_self_right.mpr htb)).eq_one_of_dvd htdiv
  rw [hm', ha', ht, Nat.one_mul]
  exact Nat.dvd_mul_left g b

private theorem exclude_square_left {m x n p : ℕ} (hp : p.Prime)
    (hpmod : p % 4 = 3) (hdiv : p ∣ n !) (hndiv : ¬ p ^ 2 ∣ n !) :
    m ^ 2 * x ^ 2 * (x ^ 2 + 1) ≠ n ! := by
  intro heq
  let _ : Fact p.Prime := ⟨hp⟩
  have hno : ¬ p ∣ x ^ 2 + 1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) p).2 h
    push_cast at hz
    have hneg : (x : ZMod p) ^ 2 = -1 := by
      linear_combination hz
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hneg hpmod
  rw [← heq] at hdiv
  have hmx : p ∣ (m * x) ^ 2 := by
    rw [mul_pow]
    exact (hp.dvd_mul.mp hdiv).resolve_right hno
  have hp2 : p ^ 2 ∣ (m * x) ^ 2 :=
    (Nat.pow_dvd_pow_iff (by decide)).2 (hp.dvd_of_dvd_pow hmx)
  apply hndiv
  rw [← heq, ← mul_pow]
  exact hp2.trans (Nat.dvd_mul_right _ _)

theorem main : H1 → H2 → H3 → OMA.R_Erdos393_erdos_393_R1.H1 := by
  rintro ⟨N, hprime⟩ hPell hTwo m hm
  refine (((Set.finite_Iio (max N (m ^ 2))).union (hPell m hm)).union
    (hTwo m hm)).subset ?_
  rintro n ⟨a, ha⟩
  by_cases hn : n < max N (m ^ 2)
  · exact Or.inl (Or.inl hn)
  have hN : N ≤ n := le_trans (le_max_left _ _) (Nat.le_of_not_gt hn)
  have hm2 : m ^ 2 ≤ n := le_trans (le_max_right _ _) (Nat.le_of_not_gt hn)
  have hdiv : m ^ 2 ∣ a * (a + m) := by
    rw [ha]
    exact Nat.dvd_factorial (pow_pos hm 2) hm2
  obtain ⟨b, hb⟩ := gap_dvd hm hdiv
  have hfac : m ^ 2 * (b * (b + 1)) = n ! := by
    calc
      _ = (m * b) * (m * b + m) := by ring
      _ = n ! := by rw [← hb, ha]
  have hbpos : 0 < b := by
    by_contra! h
    have hzero : b = 0 := by omega
    exact (Nat.factorial_pos n).ne' (by simpa [hzero] using hfac.symm)
  obtain ⟨d, x, hd, hx, hdx, hdsq⟩ := Nat.sq_mul_squarefree_of_pos hbpos
  obtain ⟨e, y, he, hy, hey, hesq⟩ :=
    Nat.sq_mul_squarefree_of_pos (Nat.succ_pos b)
  change y ^ 2 * e = b + 1 at hey
  have hdne : d ≠ 1 := by
    intro hd1
    have hbx : x ^ 2 = b := by simpa [hd1] using hdx
    obtain ⟨p, hp, hpmod, hpdvd, hpndvd⟩ := hprime n hN
    apply exclude_square_left hp hpmod hpdvd hpndvd (m := m) (x := x)
    rw [hbx, Nat.mul_assoc]
    exact hfac
  have hstep : e * y ^ 2 = d * x ^ 2 + 1 := by
    rw [Nat.mul_comm e, Nat.mul_comm d, hey, hdx]
  have hproduct : (m * x * y) ^ 2 * (d * e) = n ! := by
    calc
      _ = m ^ 2 * ((x ^ 2 * d) * (y ^ 2 * e)) := by ring
      _ = n ! := by rw [hdx, hey, hfac]
  by_cases he1 : e = 1
  · left
    right
    exact ⟨d, x, y, by omega, hx, hy, hdsq,
      by simpa [he1] using hstep, by simpa [he1] using hproduct⟩
  · right
    have hcop : b.Coprime (b + 1) := by
      rw [Nat.add_comm b 1, Nat.coprime_add_self_right]
      exact Nat.coprime_one_right b
    have hdivd : d ∣ b := ⟨x ^ 2, by rw [← hdx, Nat.mul_comm]⟩
    have hdive : e ∣ b + 1 := ⟨y ^ 2, by rw [← hey, Nat.mul_comm]⟩
    have hde : d.Coprime e := (hcop.coprime_dvd_left hdivd).coprime_dvd_right hdive
    exact ⟨d, e, x, y, by omega, by omega, hx, hy,
      (Nat.squarefree_mul hde).2 ⟨hdsq, hesq⟩, hstep, hproduct⟩

end OMA.R_Erdos393_erdos_393_R1_H1_R1
