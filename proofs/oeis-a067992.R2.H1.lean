import OMAReductions.R_oeis_a067992_R2

-- Step oeis-a067992.R2.H1: hypothesis H1 of reduction oeis-a067992.R2
-- Credit: @Alewawa
-- Uses the primitive-ratio lemmas of the reduction by @LDJAI.

open OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2 Finset

section

variable {a : ℕ → ℕ} (g : a 0 = 1 ∧ ∀ k, 0 < k →
  0 < a k ∧ Admissible a k (a k) ∧
    ∀ m, 0 < m → m < a k → ¬ Admissible a k m)

include g in
private theorem ratio_index_eq {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : ratio (a i) (a (i - 1)) = ratio (a j) (a (j - 1))) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact ((g.2 j hj).2.1 i hi h he).elim
  · exact h
  · exact ((g.2 i hi).2.1 j hj h he.symm).elim

include g in
private theorem le_of_admissible {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (had : Admissible a k m) : a k ≤ m :=
  Nat.le_of_not_gt fun h => (g.2 k hk).2.2 m hm h had

include g in
private theorem first_two_terms : a 1 = 1 ∧ a 2 = 2 := by
  have hpos := positive g 1
  have hle := le_of_admissible g (k := 1) (m := 1) (by decide) (by decide) (by
    intro k hk hlt
    omega)
  have hone : a 1 = 1 := by omega
  have hfresh : Admissible a 2 2 := by
    intro k hk hlt he
    have h : k = 1 := by omega
    subst k
    change ratio (a 1) (a 0) = ratio 2 (a 1) at he
    rw [hone, g.1] at he
    rcases primitive_unique (by decide : 0 < 1) (by decide : 0 < 1)
        (by decide : 0 < 2) (by decide : 0 < 1)
        (Nat.coprime_one_left 1) (Nat.coprime_one_right 2) he with h | h
    · have := h.1
      omega
    · have := h.2
      omega
  have hne : a 2 ≠ 1 := by
    intro h
    apply (g.2 2 (by decide)).2.1 1 (by decide) (by decide)
    change ratio (a 1) (a 0) = ratio (a 2) (a 1)
    rw [g.1, hone, h]
  have hle₂ := le_of_admissible g (by decide) (by decide) hfresh
  have hpos₂ := positive g 2
  exact ⟨hone, by omega⟩

private theorem coprime_two_iff_mod {m : ℕ} : Nat.Coprime m 2 ↔ m % 2 = 1 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm m 2, Nat.gcd_rec 2 m]
  by_cases h : m % 2 = 1
  · simp [h]
  · have hz : m % 2 = 0 := by omega
    simp [hz]

include g in
private theorem new_after_one {i j : ℕ} (hi : a i = 1) (hne : a (i + 1) ≠ 1)
    (hj : j < i + 1) : a j ≠ a (i + 1) := by
  intro he
  have hji : j < i := by
    have hne' : j ≠ i := by
      intro e
      rw [e, hi] at he
      exact hne he.symm
    omega
  obtain ⟨k, hk, hkj, hrat⟩ := unit_used_on_departure g j
  apply (g.2 (i + 1) (by omega)).2.1 k hk (by omega)
  rw [Nat.add_one_sub_one, hi, ratio_symm (a (i + 1)) 1, ← he]
  exact hrat

include g in
private theorem two_after_odd_departure {n i : ℕ}
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k - 1)))
    (hi : a i = 1) (hgt : 1 < a (i + 1)) (hodd : a (i + 1) % 2 = 1)
    (hin : i + 2 ≤ n) : a (i + 2) = 2 := by
  have hp : i + 2 - 1 = i + 1 := by omega
  have hfresh : Admissible a (i + 2) 2 := by
    intro k hk hki he
    rw [hp] at he
    have hc := (coprime_two_iff_mod.mpr hodd).symm
    rcases primitive_unique (positive g _) (positive g _) (by decide : 0 < 2)
        (positive g _) (prim k hk (by omega)) hc he with h | h
    · exact new_after_one g hi (Nat.ne_of_gt hgt) (by omega) h.2
    · by_cases hlt : k < i + 1
      · exact new_after_one g hi (Nat.ne_of_gt hgt) hlt h.1
      · have heq := h.2
        rw [show k - 1 = i by omega, hi] at heq
        omega
  have hne : a (i + 2) ≠ 1 := by
    intro he
    apply (g.2 (i + 2) (by omega)).2.1 (i + 1) (by omega) (by omega)
    rw [Nat.add_one_sub_one, hi, hp, he]
    exact ratio_symm _ _
  have hpos := positive g (i + 2)
  have hle := le_of_admissible g (by omega) (by decide) hfresh
  omega

end

/-- At a coprime prefix ending at 2, the next term is not a multiple of 4. -/
theorem OMA.solution : OMA.R_oeis_a067992_R2.H1 := by
  classical
  intro a n ha hg prim hcur hdiv
  let g := And.intro ha hg
  obtain ⟨t, hnext⟩ := hdiv
  have hpos := positive g (n + 1)
  have ht : 0 < t := by omega
  obtain ⟨ha₁, ha₂⟩ := first_two_terms g
  have hn : 1 < n := by
    have h0 : n ≠ 0 := fun h => by
      rw [h, ha] at hcur
      omega
    have h1 : n ≠ 1 := fun h => by
      rw [h, ha₁] at hcur
      omega
    omega
  have hscale : ratio (a (n + 1)) (a n) = ratio (2 * t) 1 := by
    rw [hcur, hnext, show 4 * t = 2 * (2 * t) by omega]
    simpa only [Nat.mul_one] using ratio_scale 2 (2 * t) 1 (by decide)
  have hmissing (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      ratio (a k) (a (k - 1)) ≠ ratio (2 * t) 1 := by
    simpa only [Nat.add_one_sub_one, hscale] using
      (hg (n + 1) (by omega)).2.1 k hk (by omega : k < n + 1)
  let D := (range n).filter fun i => 0 < i ∧ a i = 1
  let oddDeparture (i : ℕ) : Prop := a (i + 1) % 2 = 1
  let O := D.filter oddDeparture
  let E := D.filter fun i => ¬ oddDeparture i
  let labelIndex (x : ℕ) := x / 2 - 1
  let departure (i : ℕ) := labelIndex (a (i + 1))
  let arrival (i : ℕ) := labelIndex (a (i - 1))
  have hD {i : ℕ} (hi : i ∈ D) : i < n ∧ 0 < i ∧ a i = 1 := by
    obtain ⟨hil, hip, hie⟩ := mem_filter.mp hi
    exact ⟨mem_range.mp hil, hip, hie⟩
  have hstart : 1 ∈ D := mem_filter.mpr ⟨mem_range.mpr hn, by decide, ha₁⟩
  have hbounds {i : ℕ} (hi : i ∈ D) : 1 < a (i + 1) ∧ a (i + 1) < 2 * t := by
    obtain ⟨hil, hip, hie⟩ := hD hi
    have hne : a (i + 1) ≠ 1 := by
      intro he
      have heq : i = 0 := unique_one_departures g hie ha (he.trans ha₁.symm)
      omega
    have hp := positive g (i + 1)
    exact ⟨by omega, small_departure g (by omega) hmissing hil hie⟩
  have hO {i : ℕ} (hi : i ∈ O) :
      1 < a (i + 1) ∧ a (i + 1) < 2 * t ∧ a (i + 1) % 2 = 1 := by
    obtain ⟨hid, hio⟩ := mem_filter.mp hi
    exact ⟨(hbounds hid).1, (hbounds hid).2, hio⟩
  have hOinj : Set.InjOn departure (O : Set ℕ) := by
    intro i hi j hj he
    have hi' := hO hi
    have hj' := hO hj
    change a (i + 1) / 2 - 1 = a (j + 1) / 2 - 1 at he
    exact unique_one_departures g (hD (mem_filter.mp hi).1).2.2
      (hD (mem_filter.mp hj).1).2.2 (by omega)
  have hEcard : E.card ≤ t - 1 := by
    have hc : E.card ≤ (range (t - 1)).card := by
      apply card_le_card_of_injOn departure
      · intro i hi
        have hh := hbounds (mem_filter.mp hi).1
        exact mem_range.mpr (show a (i + 1) / 2 - 1 < t - 1 by omega)
      · intro i hi j hj he
        obtain ⟨hid, hie⟩ := mem_filter.mp hi
        obtain ⟨hjd, hje⟩ := mem_filter.mp hj
        have hi' := hbounds hid
        have hj' := hbounds hjd
        change a (i + 1) % 2 ≠ 1 at hie
        change a (j + 1) % 2 ≠ 1 at hje
        change a (i + 1) / 2 - 1 = a (j + 1) / 2 - 1 at he
        exact unique_one_departures g (hD hid).2.2 (hD hjd).2.2 (by omega)
    simpa only [card_range] using hc
  have hsplit : O.card + E.card = D.card :=
    card_filter_add_card_filter_not (s := D) oddDeparture
  -- Each odd label from 3 to 4 * t - 1 already has an edge to 1.
  have hcover : range (2 * t - 1) ⊆ O.image departure ∪ (D.erase 1).image arrival := by
    intro q hq
    have hqlt := mem_range.mp hq
    let j := 2 * q + 3
    have hj : 1 < j := by
      dsimp [j]
      omega
    have hjodd : j % 2 = 1 := by
      dsimp [j]
      omega
    have hjlt : j < a (n + 1) := by
      rw [hnext]
      dsimp [j]
      omega
    obtain ⟨i, hil, hie⟩ := visit_coprime_candidate g prim (j := j) hcur (by decide)
      (by omega) hjlt (coprime_two_iff_mod.mpr hjodd)
    obtain ⟨k, hk, hki, hr⟩ := unit_used_on_departure g i
    rw [hie] at hr
    rcases primitive_unique (positive g _) (positive g _) (by decide : 0 < 1)
        (by omega : 0 < j) (prim k hk (by omega)) (Nat.coprime_one_left j) hr with h | h
    · have hne : k ≠ n := fun e => by
        have hh := h.1
        rw [e, hcur] at hh
        omega
      have hne₁ : k ≠ 1 := fun e => by
        have hh := h.2
        rw [show k - 1 = 0 by omega, ha] at hh
        omega
      have hkd : k ∈ D := mem_filter.mpr ⟨mem_range.mpr (by omega), hk, h.1⟩
      refine mem_union_right _ (mem_image.mpr ⟨k, mem_erase.mpr ⟨hne₁, hkd⟩, ?_⟩)
      change labelIndex (a (k - 1)) = q
      rw [h.2]
      dsimp [labelIndex, j]
      omega
    · have hs : k - 1 + 1 = k := by omega
      have hp : 0 < k - 1 := by
        by_cases he : k = 1
        · have hh := h.1
          rw [he, ha₁] at hh
          omega
        · omega
      have hkd : k - 1 ∈ D := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, h.2⟩
      have hko : k - 1 ∈ O := mem_filter.mpr ⟨hkd, by
        change a (k - 1 + 1) % 2 = 1
        rw [hs, h.1]
        exact hjodd⟩
      refine mem_union_left _ (mem_image.mpr ⟨k - 1, hko, ?_⟩)
      change labelIndex (a (k - 1 + 1)) = q
      rw [hs, h.1]
      dsimp [labelIndex, j]
      omega
  have hcoverCard : 2 * t - 1 ≤ O.card + (D.erase 1).card := by
    calc
      2 * t - 1 = (range (2 * t - 1)).card := (card_range _).symm
      _ ≤ (O.image departure ∪ (D.erase 1).image arrival).card := card_le_card hcover
      _ ≤ (O.image departure).card + ((D.erase 1).image arrival).card := card_union_le _ _
      _ ≤ O.card + (D.erase 1).card := Nat.add_le_add card_image_le card_image_le
  have herase := card_erase_add_one hstart
  -- Pair an odd departure from 1 with the next target out of 2.
  have hroute {i : ℕ} (hi : i ∈ O) : i + 2 ≤ n ∧ a (i + 2) = 2 := by
    have hd := hD (mem_filter.mp hi).1
    have ho := hO hi
    have hne : i + 1 ≠ n := fun e => by
      have hh := ho.2.2
      rw [e, hcur] at hh
      omega
    have hil : i + 2 ≤ n := by omega
    exact ⟨hil, two_after_odd_departure g prim hd.2.2 ho.1 ho.2.2 hil⟩
  -- A departure is unpaired only if it is the last odd departure.
  let matchable (i : ℕ) : Prop := i + 3 ≤ n ∧ a (i + 3) < 2 * t
  let M := O.filter matchable
  let B := O.filter fun i => ¬ matchable i
  let partner (i : ℕ) := labelIndex (a (i + 3))
  have hM {i : ℕ} (hi : i ∈ M) :
      1 < a (i + 3) ∧ a (i + 3) < 2 * t ∧ a (i + 3) % 2 = 1 := by
    obtain ⟨hio, hit, hil⟩ := mem_filter.mp hi
    have htwo := (hroute hio).2
    have hp : i + 3 - 1 = i + 2 := by omega
    have hc := prim (i + 3) (by omega) hit
    rw [hp, htwo] at hc
    have hodd := coprime_two_iff_mod.mp hc
    have hne : a (i + 3) ≠ 1 := by
      intro he
      apply (hg (i + 3) (by omega)).2.1 2 (by decide) (by omega)
      change ratio (a 2) (a 1) = ratio (a (i + 3)) (a (i + 3 - 1))
      rw [ha₂, ha₁, hp, htwo, he]
      exact ratio_symm _ _
    have hposit := positive g (i + 3)
    exact ⟨by omega, hil, hodd⟩
  have hBincompatible {i j : ℕ} (hi : i ∈ B) (hj : j ∈ O) (hij : i < j) : False := by
    obtain ⟨hio, hib⟩ := mem_filter.mp hi
    have hjr := (hroute hj).1
    have hi₃ : i + 3 ≤ n := by omega
    have hlarge : 2 * t ≤ a (i + 3) :=
      Nat.le_of_not_gt fun h => hib ⟨hi₃, h⟩
    have hjo := hO hj
    have hjd := hD (mem_filter.mp hj).1
    have hsize : a (j + 1) < a (i + 2 + 1) := by
      rw [show i + 2 + 1 = i + 3 by omega]
      omega
    obtain ⟨l, hli, hla⟩ := visit_coprime_candidate g
      (fun k hk hkn => prim k hk (by omega)) (n := i + 2) (j := a (j + 1))
      (hroute hio).2 (by decide) (by omega) hsize (coprime_two_iff_mod.mpr hjo.2.2)
    exact new_after_one g hjd.2.2 (Nat.ne_of_gt hjo.1) (by omega) hla
  have hBcard : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (hBincompatible hi (mem_filter.mp hj).1 h).elim
    · exact h
    · exact (hBincompatible hj (mem_filter.mp hi).1 h).elim
  have hMsplit : M.card + B.card = O.card :=
    card_filter_add_card_filter_not (s := O) matchable
  have hMinj : Set.InjOn partner (M : Set ℕ) := by
    intro i hi j hj he
    have hi' := hM hi
    have hj' := hM hj
    change a (i + 3) / 2 - 1 = a (j + 3) / 2 - 1 at he
    have hval : a (i + 3) = a (j + 3) := by omega
    have hrat : ratio (a (i + 3)) (a (i + 3 - 1)) =
        ratio (a (j + 3)) (a (j + 3 - 1)) := by
      rw [show i + 3 - 1 = i + 2 by omega, show j + 3 - 1 = j + 2 by omega,
        (hroute (mem_filter.mp hi).1).2, (hroute (mem_filter.mp hj).1).2, hval]
    have hij := ratio_index_eq g (by omega) (by omega) hrat
    omega
  have hdis : Disjoint (O.image departure) (M.image partner) := by
    apply disjoint_left.mpr
    intro q hqi hqj
    obtain ⟨i, hi, he⟩ := mem_image.mp hqi
    obtain ⟨j, hj, he'⟩ := mem_image.mp hqj
    have hi' := hO hi
    have hj' := hM hj
    have hh := he.trans he'.symm
    change a (i + 1) / 2 - 1 = a (j + 3) / 2 - 1 at hh
    have hval : a (i + 1) = a (j + 3) := by omega
    have hrat : ratio (a (i + 2)) (a (i + 2 - 1)) =
        ratio (a (j + 3)) (a (j + 3 - 1)) := by
      rw [show i + 2 - 1 = i + 1 by omega, show j + 3 - 1 = j + 2 by omega,
        (hroute hi).2, (hroute (mem_filter.mp hj).1).2, hval]
      exact ratio_symm _ _
    have heij := ratio_index_eq g (by omega) (by omega) hrat
    have hij : i = j + 1 := by omega
    have hl := (hO (mem_filter.mp hj).1).1
    rw [← hij, (hD (mem_filter.mp hi).1).2.2] at hl
    omega
  have hsub : O.image departure ∪ M.image partner ⊆ range (t - 1) := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      have hh := hO hi
      exact mem_range.mpr (show a (i + 1) / 2 - 1 < t - 1 by omega)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      have hh := hM hi
      exact mem_range.mpr (show a (i + 3) / 2 - 1 < t - 1 by omega)
  have hpairCard := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injOn hOinj,
    card_image_of_injOn hMinj, card_range] at hpairCard
  omega
