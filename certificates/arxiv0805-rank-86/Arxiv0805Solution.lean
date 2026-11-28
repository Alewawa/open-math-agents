import Arxiv0805Arithmetic

/-! From the exact modular calculation to a trivial common tangent normal space. -/

open scoped BigOperators


namespace RankCertificate

abbrev F := ZMod 101
abbrev Plane := Fin 3 × Fin 47
abbrev Direction := Fin 3 ⊕ Fin 47
abbrev SliceConstraint := Fin 86 ⊕ Direction

/-- The two tangent constraints using a fixed third-coordinate slice. -/
def normalEntry (x : Fin 86 → Fin 3 → F) (y : Fin 86 → Fin 47 → F)
    (t : Fin 86) : Direction → Plane → F
  | .inl i, p => if p.1 = i then y t p.2 else 0
  | .inr j, p => if p.2 = j then x t p.1 else 0

def localEntry (x : Fin 86 → Fin 3 → F) (y : Fin 86 → Fin 47 → F)
    (k : Fin 75) : SliceConstraint → Plane → F
  | .inl t, p => x t p.1 * y t p.2
  | .inr d, p => normalEntry x y (k.castLE (by decide : 75 ≤ 86)) d p

/-- The coordinate third factors separate the first 75 sets of tangent conditions. -/
def third (z : Fin 11 → Fin 75 → F) (t : Fin 86) (k : Fin 75) : F :=
  if ht : t.val < 75 then if t.val = k.val then 1 else 0
  else z ⟨t.val - 75, by have := t.isLt; omega⟩ k

def extra (t : Fin 11) : Fin 86 := ⟨75 + t.val, by have := t.isLt; omega⟩

theorem third_coord (z : Fin 11 → Fin 75 → F) (t k : Fin 75) :
    third z (t.castLE (by decide : 75 ≤ 86)) k = if t = k then 1 else 0 := by
  simp [third, t.isLt, Fin.ext_iff]

theorem third_extra (z : Fin 11 → Fin 75 → F) (t : Fin 11) (k : Fin 75) :
    third z (extra t) k = z t k := by
  have he : ¬ 75 + t.val < 75 := by omega
  simp [third, extra, he]

/-- After the slice restrictions, the remaining equations act only on the seven
parameters of each of the 75 slices. -/
def residual (x : Fin 86 → Fin 3 → F) (y : Fin 86 → Fin 47 → F)
    (z : Fin 11 → Fin 75 → F) (V : Fin 75 → Plane → Fin 7 → F)
    (t : Fin 11 × Direction) (s : Fin 75 × Fin 7) : F :=
  z t.1 s.1 * ∑ p : Plane, normalEntry x y (extra t.1) t.2 p * V s.1 p s.2

theorem normal_of_slice_certificates
    (x : Fin 86 → Fin 3 → F) (y : Fin 86 → Fin 47 → F)
    (z : Fin 11 → Fin 75 → F) (V : Fin 75 → Plane → Fin 7 → F)
    (localTest : ∀ (k : Fin 75) (S : Plane → F),
      (∀ r : SliceConstraint, ∑ p, localEntry x y k r p * S p = 0) →
      ∃ w : Fin 7 → F, ∀ p, S p = ∑ u, V k p u * w u)
    (jointTest : ∀ W : Fin 75 × Fin 7 → F,
      (∀ t : Fin 11 × Direction, ∑ s, residual x y z V t s * W s = 0) → W = 0) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  refine ⟨x,y,third z,?_⟩
  intro H hyz hxz hxy
  have hslice (k : Fin 75) :
      ∀ r : SliceConstraint, ∑ p, localEntry x y k r p * H p.1 p.2 k = 0 := by
    intro r
    rcases r with t | (i | j)
    · simpa only [localEntry, Fintype.sum_prod_type] using hxy t k
    · have h := hyz (k.castLE (by decide : 75 ≤ 86)) i
      simpa [localEntry, normalEntry, Fintype.sum_prod_type, third_coord, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, mul_ite, ite_mul] using h
    · have h := hxz (k.castLE (by decide : 75 ≤ 86)) j
      simpa [localEntry, normalEntry, Fintype.sum_prod_type, third_coord, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, mul_ite, ite_mul] using h
  choose W hW using (fun k => localTest k (fun p => H p.1 p.2 k) (hslice k))
  have hextra (t : Fin 11) (d : Direction) :
      (∑ k : Fin 75, z t k * ∑ p : Plane, normalEntry x y (extra t) d p * H p.1 p.2 k) = 0 := by
    rcases d with i | j
    · have h := hyz (extra t) i
      simp only [third_extra] at h
      simp [normalEntry, Fintype.sum_prod_type, ite_mul, Finset.mul_sum]
      rw [Finset.sum_comm] at h
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    · have h := hxz (extra t) j
      simp only [third_extra] at h
      simp [normalEntry, Fintype.sum_prod_type, ite_mul, Finset.mul_sum]
      rw [Finset.sum_comm] at h
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hz := jointTest (fun s => W s.1 s.2) (by
    intro ⟨t,d⟩
    have h := hextra t d
    simp only [hW] at h
    rw [Fintype.sum_prod_type]
    simp only [residual]
    conv at h =>
      lhs
      arg 2
      ext k
      rw [Finset.mul_sum]
      arg 2
      ext p
      rw [Finset.mul_sum, Finset.mul_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc] at ⊢
    refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) h
    rw [Finset.sum_comm])
  funext i j k
  rw [hW k (i,j)]
  have hw : ∀ u, W k u = 0 := fun u => congrFun hz (k,u)
  simp [hw]

end RankCertificate


namespace RankCertificate

theorem encode_prod {a b : ℕ} (f : Fin a × Fin b → ℕ) :
    encode base (fun q => f (finProdFinEquiv.symm q)) =
      ∑ i : Fin a, (∑ j : Fin b, f (i,j) * base^j.val) * base^(b*i.val) := by
  unfold encode
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change f (i,j) * base^(j.val + b*i.val) = _
  rw [pow_add, mul_assoc]

abbrev XR := Fin 86 → Fin 3 → ℕ
abbrev YR := Fin 86 → Fin 47 → ℕ
abbrev ZR := Fin 11 → Fin 75 → ℕ
abbrev VR := Fin 75 → Plane → Fin 7 → ℕ

def natNormal (x : XR) (y : YR) (t : Fin 86) : Direction → Plane → ℕ
  | .inl i, p => if p.1 = i then y t p.2 else 0
  | .inr j, p => if p.2 = j then x t p.1 else 0

def natLocal (x : XR) (y : YR) (k : Fin 75) : SliceConstraint → Plane → ℕ
  | .inl t, p => x t p.1 * y t p.2
  | .inr d, p => natNormal x y (k.castLE (by decide : 75 ≤ 86)) d p

def natResidual (x : XR) (y : YR) (z : ZR) (V : VR)
    (t : Fin 11 × Direction) (s : Fin 75 × Fin 7) : ℕ :=
  z t.1 s.1 * ∑ p : Plane, natNormal x y (extra t.1) t.2 p * V s.1 p s.2

theorem natNormal_cast (x : XR) (y : YR) (t : Fin 86) (d : Direction) (p : Plane) :
    (natNormal x y t d p : F) =
      normalEntry (fun t i => x t i) (fun t j => y t j) t d p := by
  rcases d with i | j <;> simp [natNormal, normalEntry, Nat.cast_ite]

theorem natLocal_cast (x : XR) (y : YR) (k : Fin 75) (r : SliceConstraint) (p : Plane) :
    (natLocal x y k r p : F) =
      localEntry (fun t i => x t i) (fun t j => y t j) k r p := by
  rcases r with t | d
  · simp [natLocal, localEntry]
  · exact natNormal_cast x y _ d p

theorem natResidual_cast (x : XR) (y : YR) (z : ZR) (V : VR)
    (t : Fin 11 × Direction) (s : Fin 75 × Fin 7) :
    (natResidual x y z V t s : F) =
      residual (fun t i => x t i) (fun t j => y t j) (fun t k => z t k)
        (fun k p u => V k p u) t s := by
  simp only [natResidual, residual, Nat.cast_mul, Nat.cast_sum, natNormal_cast]

def spreadX (x : XR) (t : Fin 86) : ℕ :=
  ∑ i : Fin 3, x t i * base^(47*i.val)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 350000 in
theorem local_pack (x : XR) (y : YR) (k : Fin 75) (r : SliceConstraint) :
    encode base (fun p => natLocal x y k r (finProdFinEquiv.symm p)) =
      match r with
      | .inl t => spreadX x t * encode base (y t)
      | .inr (.inl i) => encode base (y (k.castLE (by decide : 75 ≤ 86))) * base^(47*i.val)
      | .inr (.inr j) => spreadX x (k.castLE (by decide : 75 ≤ 86)) * base^j.val := by
  classical
  rw [encode_prod]
  rcases r with t | (i | j)
  · simp only [natLocal, encode, spreadX]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have h : (∑ j : Fin 47, x t i * y t j * base^j.val) =
        x t i * ∑ j : Fin 47, y t j * base^j.val := by
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    rw [h]
    exact mul_right_comm _ _ _
  · let t := k.castLE (by decide : 75 ≤ 86)
    have h (l : Fin 3) : (∑ j : Fin 47, (if l=i then y t j else 0) * base^j.val) =
        if l=i then encode base (y t) else 0 := by
      by_cases h : l=i <;> simp only [h, if_true, if_false, zero_mul, Finset.sum_const_zero, encode]
    change (∑ l, (∑ j : Fin 47, (if l=i then y t j else 0) * base^j.val) *
      base^(47*l.val)) = encode base (y t) * base^(47*i.val)
    simp only [h]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [natLocal, natNormal, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, spreadX, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_right_comm _ _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 350000 in
/-- Packing a residual row only requires linear combinations of the seven-parameter slice rows. -/
theorem residual_pack (x : XR) (y : YR) (z : ZR) (V : VR) (t : Fin 11 × Direction) :
    encode base (fun s => natResidual x y z V t (finProdFinEquiv.symm s)) =
      ∑ k : Fin 75, z t.1 k * (∑ p : Plane,
        natNormal x y (extra t.1) t.2 p * encode base (V k p)) * base^(7*k.val) := by
  rw [encode_prod]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (fun w : ℕ => w * base^(7*k.val))
  change encode base (fun u : Fin 7 => z t.1 k * ∑ p : Plane,
    natNormal x y (extra t.1) t.2 p * V k p u) = _
  rw [encode_mul, encode_sum]
  simp only [encode_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 350000 in
/-- Multiplying a checked linear combination of rows into a vector uses only the
constraints already known to vanish. -/
theorem rowCombination {m n : ℕ} (M : Fin m → Fin n → F)
    (u : Fin m → F) (v S : Fin n → F) (p : Fin n)
    (hUnit : ∀ j, (∑ i, u i * M i j) + v j = if p = j then 1 else 0)
    (hS : ∀ i, ∑ j, M i j * S j = 0) :
    S p = ∑ j, v j * S j := by
  have hh := congrArg (fun f : Fin n → F => ∑ j, f j * S j) (funext hUnit)
  have hzero : (∑ j, (∑ i, u i * M i j) * S j) = 0 := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hS, mul_zero, Finset.sum_const_zero]
  simpa only [add_mul, Finset.sum_add_distrib, hzero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_add] using hh.symm

end RankCertificate


namespace RankCertificate

def xData (t : Fin 86) (i : Fin 3) : ℕ := digit base xSpaced[t.val]! (47*i.val)
def yData (t : Fin 86) (j : Fin 47) : ℕ := digit base yWord[t.val]! j.val
def zData (t : Fin 11) (k : Fin 75) : ℕ := digit 128 zWord[t.val]! k.val
def vData (k : Fin 75) (p : Plane) (u : Fin 7) : ℕ :=
  digit base (sliceV k.val (finProdFinEquiv p).val) u.val

def planeIndex : Plane ≃ Fin 141 := finProdFinEquiv
def directionIndex : Direction ≃ Fin 50 := finSumFinEquiv
def localIndex : SliceConstraint ≃ Fin 136 :=
  (Equiv.sumCongr (Equiv.refl _) directionIndex).trans finSumFinEquiv
def residualRowIndex : Fin 11 × Direction ≃ Fin 550 :=
  (Equiv.prodCongr (Equiv.refl _) directionIndex).trans finProdFinEquiv
def residualColIndex : Fin 75 × Fin 7 ≃ Fin 525 := finProdFinEquiv

theorem local_index_left (t : Fin 86) : (localIndex (.inl t)).val = t.val := rfl
theorem local_index_middle (i : Fin 3) : (localIndex (.inr (.inl i))).val = 86+i.val := rfl
theorem local_index_right (j : Fin 47) : (localIndex (.inr (.inr j))).val = 89+j.val := by
  change 86+(3+j.val) = _
  omega

theorem coordinates_exact (checked : allBelow checkCoordinates 86 = true) (t : Fin 86) :
    xSpaced[t.val]! = spreadX xData t ∧ yWord[t.val]! = encode base (yData t) ∧
    (∀ i, xData t i < 101) ∧ (∀ j, yData t j < 101) ∧
    commonWord t.val = xSpaced[t.val]! * yWord[t.val]! := by
  have ht := allBelow_spec checked t.val t.isLt
  simp only [checkCoordinates, Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨hc,hx⟩,hxb⟩,hy⟩,hyb⟩
  rw [accum_eq] at hx hy
  exact ⟨hx, hy, fun i => of_decide_eq_true (allBelow_spec hxb i.val i.isLt),
    fun j => of_decide_eq_true (allBelow_spec hyb j.val j.isLt), hc⟩

theorem v_exact (checked : allBelow (fun k => allBelow (checkV k) 141) 75 = true)
    (k : Fin 75) (p : Plane) :
    sliceV k.val (planeIndex p).val = encode base (vData k p) ∧ ∀ u, vData k p u < 101 := by
  have hk := allBelow_spec checked k.val k.isLt
  have h := allBelow_spec hk (planeIndex p).val (planeIndex p).isLt
  simp only [checkV, withNat_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, fun u => of_decide_eq_true (allBelow_spec h.2 u.val u.isLt)⟩
  change _ = encode base (fun u : Fin 7 => digit base (sliceV k.val (planeIndex p).val) u.val)
  rw [encode_digit, Nat.mod_eq_of_lt h.1]


theorem localWords_exact (checked : allBelow checkCoordinates 86 = true)
    (k : Fin 75) (r : SliceConstraint) :
    encode base (fun p : Fin 141 => natLocal xData yData k r (planeIndex.symm p)) =
      localWords k.val (localIndex r).val := by
  rw [show planeIndex = finProdFinEquiv by rfl, local_pack]
  rcases r with t | (i | j)
  · change _ = localWords k.val t.val
    simp only [localWords, localWordsFrom]
    rw [if_pos t.isLt, (coordinates_exact checked t).2.2.2.2, (coordinates_exact checked t).1, (coordinates_exact checked t).2.1]
  · rw [local_index_middle]
    have hi := i.isLt
    simp only [localWords, localWordsFrom, powBase_eq, if_neg (by omega : ¬ 86 + i.val < 86),
      if_pos (by omega : 86 + i.val < 89), Nat.add_sub_cancel_left]
    exact congrArg (fun w => w * base^(47*i.val)) (coordinates_exact checked (k.castLE (by decide))).2.1.symm
  · rw [local_index_right]
    simp only [localWords, localWordsFrom, powBase_eq, if_neg (by omega : ¬ 89 + j.val < 86),
      if_neg (by omega : ¬ 89 + j.val < 89), Nat.add_sub_cancel_left]
    exact congrArg (fun w => w * base^j.val) (coordinates_exact checked (k.castLE (by decide))).1.symm

def embed7 (v : Fin 7 → ℕ) : Fin 141 → ℕ := Fin.addCases (motive := fun _ : Fin (134+7) => ℕ) (fun _ : Fin 134 => 0) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 350000 in
theorem embed7_pack (v : Fin 7 → ℕ) :
    encode base (embed7 v) = encode base v * base^134 := by
  unfold encode
  change (∑ i : Fin (134+7), embed7 v i * base^i.val) = _
  rw [Fin.sum_univ_add]
  simp only [embed7, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
    zero_add, Fin.val_natAdd, pow_add, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem sumBound {m : ℕ} (a : Fin m → ℕ) (B : ℕ) (h : ∀ i, a i ≤ B) :
    (∑ i, a i) ≤ m*B := by
  calc
    _ ≤ ∑ _ : Fin m, B := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem small_local (checked : allBelow checkCoordinates 86 = true)
    (k : Fin 75) (r : SliceConstraint) (p : Plane) :
    natLocal xData yData k r p ≤ 10000 := by
  rcases r with t | (i | j)
  · exact Nat.mul_le_mul ((coordinates_exact checked t).2.2.1 p.1 |> Nat.le_of_lt_succ)
      ((coordinates_exact checked t).2.2.2.1 p.2 |> Nat.le_of_lt_succ)
  · change (if p.1 = i then yData _ p.2 else 0) ≤ 10000
    split
    · exact (Nat.le_of_lt_succ ((coordinates_exact checked _).2.2.2.1 p.2)).trans (by decide)
    · decide
  · change (if p.2 = j then xData _ p.1 else 0) ≤ 10000
    split
    · exact (Nat.le_of_lt_succ ((coordinates_exact checked _).2.2.1 p.1)).trans (by decide)
    · decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 350000 in
theorem local_param
    (goodXY : allBelow checkCoordinates 86 = true)
    (goodV : allBelow (fun k => allBelow (checkV k) 141) 75 = true)
    (goodLocal : ∀ k : Fin 75, ∀ p : Fin 141, checkLocal k.val p.val = true)
    (k : Fin 75) (S : Plane → F)
    (hs : ∀ r : SliceConstraint,
      ∑ p, localEntry (fun t i => xData t i) (fun t j => yData t j) k r p * S p = 0) :
    ∃ w : Fin 7 → F, ∀ p, S p = ∑ a, (vData k p a : F) * w a := by
  let W : Fin 141 → F := fun q => S (planeIndex.symm q)
  refine ⟨fun u => W (Fin.natAdd 134 u), ?_⟩
  intro p
  let pp := planeIndex p
  let A (r : Fin 136) (j : Fin 141) := natLocal xData yData k (localIndex.symm r) (planeIndex.symm j)
  let U (r : Fin 136) := digit 128 (sliceU k.val pp.val) r.val
  let V := embed7 (vData k p)
  have hAr (r : Fin 136) : encode base (A r) = localWords k.val r.val := by
    simpa only [A, Equiv.apply_symm_apply] using localWords_exact goodXY k (localIndex.symm r)
  have hCheck : checkUnit 141 pp.val ((∑ r, U r * encode base (A r)) + encode base V) = true := by
    rw [embed7_pack, ← (v_exact goodV k p).1]
    simp only [hAr]
    have h := goodLocal k pp
    simp only [checkLocal, withNat_eq, accum_eq, bitsAt_eq, powBase_eq] at h
    exact h
  have hsmall (j : Fin 141) : (∑ r, U r * A r j) + V j < base := by
    have hu (r : Fin 136) : U r ≤ 127 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hb := sumBound (fun r => U r * A r j) (127*10000) (fun r => Nat.mul_le_mul (hu r)
      (small_local goodXY _ _ _))
    have hv : V j ≤ 100 := by
      refine @Fin.addCases 134 7 (fun i => V i ≤ 100) (fun q => ?_) (fun q => ?_) j
      · simp [V, embed7]
      · simpa only [V,embed7,Fin.addCases_right] using Nat.le_of_lt_succ ((v_exact goodV k p).2 q)
    exact (Nat.add_le_add hb hv).trans_lt (by decide)
  have hS (r : Fin 136) : ∑ j, (A r j : F) * W j = 0 := by
    rw [← planeIndex.sum_comp]
    simpa only [A, W, Equiv.symm_apply_apply, natLocal_cast] using hs (localIndex.symm r)
  have h := rowCombination (fun r j => (A r j : F)) (fun r => (U r : F))
    (fun j => (V j : F)) W pp (certify_unit A U V pp hsmall hCheck) hS
  change W pp = ∑ j : Fin (134+7), (V j : F) * W j at h
  rw [Fin.sum_univ_add] at h
  simpa only [pp, W, Equiv.symm_apply_apply, V, embed7, Fin.addCases_left, Fin.addCases_right,
    Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] using h

end RankCertificate


namespace RankCertificate

set_option maxRecDepth 12000 in
set_option maxHeartbeats 350000 in
theorem residualWords_exact
    (goodV : allBelow (fun k => allBelow (checkV k) 141) 75 = true)
    (t : Fin 11) (d : Direction) :
    encode base (fun s : Fin 525 =>
      natResidual xData yData zData vData (t,d) (residualColIndex.symm s)) =
      residualWords (residualRowIndex (t,d)).val := by
  have hdval : ((residualRowIndex (t,d)).val / 50) = t.val := by
    change ((directionIndex d).val + 50*t.val) / 50 = _
    have := (directionIndex d).isLt
    omega
  have hmval : ((residualRowIndex (t,d)).val % 50) = (directionIndex d).val := by
    change ((directionIndex d).val + 50*t.val) % 50 = _
    have := (directionIndex d).isLt
    omega
  rw [show residualColIndex = finProdFinEquiv by rfl, residual_pack]
  simp only [residualWords, hdval, hmval, accum_eq]
  apply Finset.sum_congr rfl
  intro k _
  change zData t k * (∑ p, natNormal xData yData (extra t) d p * encode base (vData k p)) *
      base^(7*k.val) =
    if zData t k = 0 then 0 else zData t k * _ * base^(7*k.val)
  split
  · simp only [*, zero_mul]
  apply congrArg (fun row : ℕ => zData t k * row * base^(7*k.val))
  rcases d with i | j
  · have hv : (directionIndex (.inl i)).val = i.val := rfl
    simp only [hv, if_pos i.isLt, natNormal, Fintype.sum_prod_type]
    have he (a : Fin 3) :
        (∑ b : Fin 47, (if a=i then yData (extra t) b else 0) *
          encode base (vData k (a,b))) =
        if a=i then ∑ b : Fin 47, yData (extra t) b * encode base (vData k (i,b)) else 0 := by
      by_cases h : a=i
      · subst a
        simp only [if_true]
      · simp only [h, if_false, zero_mul, Finset.sum_const_zero]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    apply Finset.sum_congr rfl
    intro b _
    rw [← (v_exact goodV k (i,b)).1]
    change yData (extra t) b * sliceV k.val (b.val + 47*i.val) =
      yData (extra t) b * sliceV k.val (47*i.val + b.val)
    rw [Nat.add_comm b.val]
  · have hv : (directionIndex (.inr j)).val = 3+j.val := rfl
    simp only [hv, if_neg (by omega : ¬ 3+j.val < 3), natNormal,
      Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (v_exact goodV k (i,j)).1]
    change xData (extra t) i * sliceV k.val (j.val + 47*i.val) =
      xData (extra t) i * sliceV k.val (47*i.val + (3+j.val)-3)
    have he : j.val + 47*i.val = 47*i.val + (3+j.val)-3 := by omega
    rw [he]

theorem small_normal (goodXY : allBelow checkCoordinates 86 = true)
    (t : Fin 86) (d : Direction) (p : Plane) :
    natNormal xData yData t d p ≤ 100 := by
  rcases d with i | j
  · change (if p.1=i then yData t p.2 else 0) ≤ 100
    split
    · exact Nat.le_of_lt_succ ((coordinates_exact goodXY t).2.2.2.1 p.2)
    · decide
  · change (if p.2=j then xData t p.1 else 0) ≤ 100
    split
    · exact Nat.le_of_lt_succ ((coordinates_exact goodXY t).2.2.1 p.1)
    · decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 350000 in
theorem small_residual
    (goodXY : allBelow checkCoordinates 86 = true)
    (goodV : allBelow (fun k => allBelow (checkV k) 141) 75 = true)
    (t : Fin 11 × Direction) (s : Fin 75 × Fin 7) :
    natResidual xData yData zData vData t s ≤ 127*(141*10000) := by
  have hz : zData t.1 s.1 ≤ 127 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  apply Nat.mul_le_mul hz
  calc
    _ ≤ ∑ _ : Plane, 10000 := Finset.sum_le_sum (fun p _ => Nat.mul_le_mul (small_normal goodXY _ _ _)
      (Nat.le_of_lt_succ ((v_exact goodV s.1 p).2 s.2)))
    _ = _ := by simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 350000 in
theorem joint_param
    (goodXY : allBelow checkCoordinates 86 = true)
    (goodV : allBelow (fun k => allBelow (checkV k) 141) 75 = true)
    (goodWords : allBelow (fun r => decide (jointWord r = residualWords r)) 550 = true)
    (goodJoint : ∀ p : Fin 525, checkJointRow p.val = true)
    (W : Fin 75 × Fin 7 → F)
    (hW : ∀ t : Fin 11 × Direction, ∑ s, residual (fun t i => xData t i)
      (fun t j => yData t j) (fun t k => zData t k) (fun k p u => vData k p u) t s * W s = 0) :
    W = 0 := by
  funext p
  change W p = 0
  let pp := residualColIndex p
  let w : Fin 525 → F := fun q => W (residualColIndex.symm q)
  let A (r : Fin 550) (j : Fin 525) :=
    natResidual xData yData zData vData (residualRowIndex.symm r) (residualColIndex.symm j)
  let U (r : Fin 550) := digit (2^7) jointInverse[pp.val]! r.val
  let V : Fin 525 → ℕ := fun _ => 0
  have hAr (r : Fin 550) : encode base (A r) = jointWord r.val := by
    have hr := (of_decide_eq_true (allBelow_spec goodWords r.val r.isLt) :
      jointWord r.val = residualWords r.val)
    rw [hr]
    have he := residualWords_exact goodV (residualRowIndex.symm r).1 (residualRowIndex.symm r).2
    rwa [Prod.eta, Equiv.apply_symm_apply] at he
  have hCheck : checkUnit 525 pp.val ((∑ r, U r * encode base (A r)) + encode base V) = true := by
    have hv : encode base V = 0 := by simp only [V, encode, zero_mul, Finset.sum_const_zero]
    simp only [hAr, hv, add_zero]
    have h := goodJoint pp
    rw [checkJointRow, withNat_eq, accum_eq] at h
    simp only [bitsAt_eq] at h
    convert h using 2
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : U r = 0
    · simp only [U] at hr
      simp only [U, hr, if_true, zero_mul]
    · simp only [U] at hr
      simp only [U, hr, if_false]
  have hsmall (j : Fin 525) : (∑ r, U r * A r j) + V j < base := by
    have hu (r : Fin 550) : U r ≤ 127 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hb := sumBound (fun r => U r * A r j) (127*(127*(141*10000)))
      (fun r => Nat.mul_le_mul (hu r) (small_residual goodXY goodV _ _))
    have hbnd : 550*(127*(127*(141*10000))) < base := by decide
    change (∑ r, U r * A r j) + 0 < base
    rw [Nat.add_zero]
    exact hb.trans_lt hbnd
  have hs (r : Fin 550) : ∑ j, (A r j : F) * w j = 0 := by
    rw [← residualColIndex.sum_comp]
    simpa only [A, w, Equiv.symm_apply_apply, natResidual_cast] using hW (residualRowIndex.symm r)
  have h := rowCombination (fun r j => (A r j : F)) (fun r => (U r : F))
    (fun j => (V j : F)) w pp (certify_unit A U V pp hsmall hCheck) hs
  simpa only [pp, w, Equiv.symm_apply_apply, V, Nat.cast_zero, zero_mul, Finset.sum_const_zero] using h

end RankCertificate

namespace RankCertificate

theorem localChecked (k : Fin 75) (p : Fin 141) : checkLocal k.val p.val = true := by
  have hk : k.val < 75 := k.isLt
  generalize k.val = i at *
  interval_cases i
  · exact allBelow_spec checkSlice0 p.val p.isLt
  · exact allBelow_spec checkSlice1 p.val p.isLt
  · exact allBelow_spec checkSlice2 p.val p.isLt
  · exact allBelow_spec checkSlice3 p.val p.isLt
  · exact allBelow_spec checkSlice4 p.val p.isLt
  · exact allBelow_spec checkSlice5 p.val p.isLt
  · exact allBelow_spec checkSlice6 p.val p.isLt
  · exact allBelow_spec checkSlice7 p.val p.isLt
  · exact allBelow_spec checkSlice8 p.val p.isLt
  · exact allBelow_spec checkSlice9 p.val p.isLt
  · exact allBelow_spec checkSlice10 p.val p.isLt
  · exact allBelow_spec checkSlice11 p.val p.isLt
  · exact allBelow_spec checkSlice12 p.val p.isLt
  · exact allBelow_spec checkSlice13 p.val p.isLt
  · exact allBelow_spec checkSlice14 p.val p.isLt
  · exact allBelow_spec checkSlice15 p.val p.isLt
  · exact allBelow_spec checkSlice16 p.val p.isLt
  · exact allBelow_spec checkSlice17 p.val p.isLt
  · exact allBelow_spec checkSlice18 p.val p.isLt
  · exact allBelow_spec checkSlice19 p.val p.isLt
  · exact allBelow_spec checkSlice20 p.val p.isLt
  · exact allBelow_spec checkSlice21 p.val p.isLt
  · exact allBelow_spec checkSlice22 p.val p.isLt
  · exact allBelow_spec checkSlice23 p.val p.isLt
  · exact allBelow_spec checkSlice24 p.val p.isLt
  · exact allBelow_spec checkSlice25 p.val p.isLt
  · exact allBelow_spec checkSlice26 p.val p.isLt
  · exact allBelow_spec checkSlice27 p.val p.isLt
  · exact allBelow_spec checkSlice28 p.val p.isLt
  · exact allBelow_spec checkSlice29 p.val p.isLt
  · exact allBelow_spec checkSlice30 p.val p.isLt
  · exact allBelow_spec checkSlice31 p.val p.isLt
  · exact allBelow_spec checkSlice32 p.val p.isLt
  · exact allBelow_spec checkSlice33 p.val p.isLt
  · exact allBelow_spec checkSlice34 p.val p.isLt
  · exact allBelow_spec checkSlice35 p.val p.isLt
  · exact allBelow_spec checkSlice36 p.val p.isLt
  · exact allBelow_spec checkSlice37 p.val p.isLt
  · exact allBelow_spec checkSlice38 p.val p.isLt
  · exact allBelow_spec checkSlice39 p.val p.isLt
  · exact allBelow_spec checkSlice40 p.val p.isLt
  · exact allBelow_spec checkSlice41 p.val p.isLt
  · exact allBelow_spec checkSlice42 p.val p.isLt
  · exact allBelow_spec checkSlice43 p.val p.isLt
  · exact allBelow_spec checkSlice44 p.val p.isLt
  · exact allBelow_spec checkSlice45 p.val p.isLt
  · exact allBelow_spec checkSlice46 p.val p.isLt
  · exact allBelow_spec checkSlice47 p.val p.isLt
  · exact allBelow_spec checkSlice48 p.val p.isLt
  · exact allBelow_spec checkSlice49 p.val p.isLt
  · exact allBelow_spec checkSlice50 p.val p.isLt
  · exact allBelow_spec checkSlice51 p.val p.isLt
  · exact allBelow_spec checkSlice52 p.val p.isLt
  · exact allBelow_spec checkSlice53 p.val p.isLt
  · exact allBelow_spec checkSlice54 p.val p.isLt
  · exact allBelow_spec checkSlice55 p.val p.isLt
  · exact allBelow_spec checkSlice56 p.val p.isLt
  · exact allBelow_spec checkSlice57 p.val p.isLt
  · exact allBelow_spec checkSlice58 p.val p.isLt
  · exact allBelow_spec checkSlice59 p.val p.isLt
  · exact allBelow_spec checkSlice60 p.val p.isLt
  · exact allBelow_spec checkSlice61 p.val p.isLt
  · exact allBelow_spec checkSlice62 p.val p.isLt
  · exact allBelow_spec checkSlice63 p.val p.isLt
  · exact allBelow_spec checkSlice64 p.val p.isLt
  · exact allBelow_spec checkSlice65 p.val p.isLt
  · exact allBelow_spec checkSlice66 p.val p.isLt
  · exact allBelow_spec checkSlice67 p.val p.isLt
  · exact allBelow_spec checkSlice68 p.val p.isLt
  · exact allBelow_spec checkSlice69 p.val p.isLt
  · exact allBelow_spec checkSlice70 p.val p.isLt
  · exact allBelow_spec checkSlice71 p.val p.isLt
  · exact allBelow_spec checkSlice72 p.val p.isLt
  · exact allBelow_spec checkSlice73 p.val p.isLt
  · exact allBelow_spec checkSlice74 p.val p.isLt

theorem jointChecked (p : Fin 525) : checkJointRow p.val = true := by
  let b := p.val / 25
  let i := p.val % 25
  have hb : b < 21 := by have := p.isLt; omega
  have hi : i < 25 := Nat.mod_lt _ (by decide)
  have hep : p.val = 25*b+i := by omega
  rw [hep]
  generalize b = j at *
  interval_cases j
  · exact allBelow_spec checkJointBatch0 i hi
  · exact allBelow_spec checkJointBatch1 i hi
  · exact allBelow_spec checkJointBatch2 i hi
  · exact allBelow_spec checkJointBatch3 i hi
  · exact allBelow_spec checkJointBatch4 i hi
  · exact allBelow_spec checkJointBatch5 i hi
  · exact allBelow_spec checkJointBatch6 i hi
  · exact allBelow_spec checkJointBatch7 i hi
  · exact allBelow_spec checkJointBatch8 i hi
  · exact allBelow_spec checkJointBatch9 i hi
  · exact allBelow_spec checkJointBatch10 i hi
  · exact allBelow_spec checkJointBatch11 i hi
  · exact allBelow_spec checkJointBatch12 i hi
  · exact allBelow_spec checkJointBatch13 i hi
  · exact allBelow_spec checkJointBatch14 i hi
  · exact allBelow_spec checkJointBatch15 i hi
  · exact allBelow_spec checkJointBatch16 i hi
  · exact allBelow_spec checkJointBatch17 i hi
  · exact allBelow_spec checkJointBatch18 i hi
  · exact allBelow_spec checkJointBatch19 i hi
  · exact allBelow_spec checkJointBatch20 i hi

end RankCertificate

open RankCertificate in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H2 := by
  exact normal_of_slice_certificates (fun t i => xData t i) (fun t j => yData t j)
    (fun t k => zData t k) (fun k p u => vData k p u)
    (local_param coordinatesChecked vChecked localChecked)
    (joint_param coordinatesChecked vChecked residualWordsChecked jointChecked)
