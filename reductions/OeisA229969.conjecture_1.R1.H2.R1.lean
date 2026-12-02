import OMAReductions.R_OeisA229969_conjecture_1_R1

-- Reduction OeisA229969.conjecture_1.R1.H2.R1 of step OeisA229969.conjecture_1.R1.H2
-- Credit: @Alewawa

/-!
A prime `2 * t - 1` forces `t % 3` to be zero or one unless `t = 2`.
If a coordinate is two, the pairwise conditions force every other coordinate
 to be two or a multiple of three.
-/

namespace OMA.R_OeisA229969_conjecture_1_R1_H2_R1

private def sixPrime (x y z : ℕ) : Prop :=
  (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
    (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime

/-- For `n = 3 * m`, the three coordinates have a common residue. -/
def H1 : Prop :=
  ∀ m : ℕ, 1000 < m →
    ∃ r u v w : ℕ, r ≤ 1 ∧ u + v + w + r = m ∧
      sixPrime (3 * u + r) (3 * v + r) (3 * w + r)

/-- For `n = 3 * m + 1`, one coordinate has residue one or two coordinates equal two. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 ≤ m →
    (∃ u v w : ℕ, u + v + w = m ∧ sixPrime (3 * u) (3 * v) (3 * w + 1)) ∨
    ((6 * m - 7).Prime ∧ (12 * m - 13).Prime)

/-- For `n = 3 * m + 2`, two coordinates have residue one or one coordinate equals two. -/
def H3 : Prop :=
  ∀ m : ℕ, 1000 ≤ m →
    (∃ u v w : ℕ, u + v + w = m ∧ sixPrime (3 * u) (3 * v + 1) (3 * w + 1)) ∨
    (∃ u v : ℕ, u + v = m ∧ sixPrime 2 (3 * u) (3 * v))

private theorem swap_first {x y z : ℕ} (h : sixPrime x y z) : sixPrime y x z := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := h
  exact ⟨hy, hx, hz, by simpa [mul_assoc, mul_left_comm, mul_comm] using hxy, hyz, hxz⟩

private theorem swap_last {x y z : ℕ} (h : sixPrime x y z) : sixPrime x z y := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := h
  exact ⟨hx, hz, hy, hxz, hxy, by simpa [mul_assoc, mul_left_comm, mul_comm] using hyz⟩

private theorem positive_of_ordered {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : sixPrime x y z) : 0 < OeisA229969.a (x + y + z) := by
  have hx : 2 ≤ 2 * x - 1 := h.1.two_le
  unfold OeisA229969.a
  refine Finset.sum_pos_iff.mpr ⟨x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  refine Finset.sum_pos_iff.mpr ⟨y, Finset.mem_Icc.mpr ⟨hxy, by omega⟩, ?_⟩
  have hz : x + y + z - x - y = z := by omega
  unfold sixPrime at h
  dsimp only
  rw [hz, if_pos h]
  exact Nat.one_pos

private theorem positive_of_triple {x y z : ℕ} (h : sixPrime x y z) :
    0 < OeisA229969.a (x + y + z) := by
  have insert_last {a b c : ℕ} (hab : a ≤ b) (hp : sixPrime a b c) :
      0 < OeisA229969.a (a + b + c) := by
    by_cases hbc : b ≤ c
    · exact positive_of_ordered hab hbc hp
    by_cases hac : a ≤ c
    · simpa [add_assoc, add_left_comm, add_comm] using
        positive_of_ordered hac (by omega) (swap_last hp)
    · simpa [add_assoc, add_left_comm, add_comm] using
        positive_of_ordered (by omega) hab (swap_first (swap_last hp))
  rcases le_total x y with hxy | hyx
  · exact insert_last hxy h
  · simpa [add_assoc, add_left_comm, add_comm] using insert_last hyx (swap_first h)

theorem main : H1 → H2 → H3 → OMA.R_OeisA229969_conjecture_1_R1.H2 := by
  intro h1 h2 h3 n hn
  let m := n / 3
  have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with h0 | h1mod | h2mod
  · obtain ⟨r, u, v, w, _, hsum, hp⟩ := h1 m (by omega)
    have heq : (3 * u + r) + (3 * v + r) + (3 * w + r) = n := by omega
    simpa only [heq] using positive_of_triple hp
  · rcases h2 m (by omega) with ⟨u, v, w, hsum, hp⟩ | ⟨hp, hq⟩
    · have heq : 3 * u + 3 * v + (3 * w + 1) = n := by omega
      simpa only [heq] using positive_of_triple hp
    · let z := 3 * (m - 1)
      have heq : 2 + 2 + z = n := by omega
      have hlin : 2 * z - 1 = 6 * m - 7 := by omega
      have hquad : 2 * 2 * z - 1 = 12 * m - 13 := by omega
      have hs : sixPrime 2 2 z :=
        ⟨Nat.prime_three, Nat.prime_three, hlin ▸ hp, Nat.prime_seven, hquad ▸ hq, hquad ▸ hq⟩
      simpa only [heq] using positive_of_triple hs
  · rcases h3 m (by omega) with ⟨u, v, w, hsum, hp⟩ | ⟨u, v, hsum, hp⟩
    · have heq : 3 * u + (3 * v + 1) + (3 * w + 1) = n := by omega
      simpa only [heq] using positive_of_triple hp
    · have heq : 2 + 3 * u + 3 * v = n := by omega
      simpa only [heq] using positive_of_triple hp

end OMA.R_OeisA229969_conjecture_1_R1_H2_R1
