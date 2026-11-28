import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite-field tangent certificates for six three-slice formats

The coordinate third factors reduce the normal equations to one system per
slice. A second system constrains the free coordinates in those slices.
The pivot schedules below are checked by replaying row operations over
ZMod 101. The packed arithmetic does each row operation in parallel across
32-bit lanes, with no carries between lanes.
-/

open scoped BigOperators

namespace OMA.ThreeSlice101

private abbrev K := ZMod 101
private def radix : ℕ := 4294967296

private def byte (w j : ℕ) : ℕ := (w >>> (8*j)) % 256

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + radix * pack n (fun j => f (j+1))

private def lane (w j : ℕ) : ℕ := (w >>> (32*j)) % radix

private lemma pack_tail (n : ℕ) (f : ℕ → ℕ) (h : f 0 < radix) :
    pack (n+1) f >>> 32 = pack n (fun j => f (j+1)) := by
  rw [Nat.shiftRight_eq_div_pow, pack]
  change _ / radix = _
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt h, zero_add]

private lemma pack_lane (n : ℕ) (f : ℕ → ℕ) (small : ∀ i < n, f i < radix) (j : Fin n) :
    lane (pack n f) j = f j := by
  induction n generalizing f with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [lane, Fin.val_zero, mul_zero, Nat.shiftRight_zero, pack, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (small 0 (Nat.succ_pos n))
    · have h := ih (fun i => f (i+1)) (fun i hi => small _ (by omega)) i
      simpa only [lane, Fin.val_succ, Nat.mul_succ, Nat.add_comm (32*i.val) 32,
        Nat.shiftRight_add, pack_tail n f (small 0 (Nat.succ_pos n))] using h

private lemma pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i+g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, ← ih, Nat.mul_add]
    ac_rfl

private lemma pack_scale (n c : ℕ) (f : ℕ → ℕ) :
    c * pack n f = pack n (fun i => c*f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ← ih, Nat.mul_add]
    ac_rfl

private lemma pack_congr (n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i=g i) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (by omega)]
    rw [ih (fun i hi => h (i+1) (by omega))]

private def mask (n : ℕ) : ℕ := pack n (fun _ => 127)

private lemma quotient_lanes (n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < 67108864) :
    ((pack n f >>> 19) &&& mask n) = pack n (fun i => f i / 524288) := by
  induction n generalizing f with
  | zero => simp [pack, mask]
  | succ n ih =>
    let m := (pack (n+1) f >>> 19) &&& mask (n+1)
    have h0 := h 0 (by omega)
    have h0big : f 0 < radix := by unfold radix; omega
    have top : m / radix = pack n (fun i => f (i+1) / 524288) := by
      rw [show radix=2^32 by decide, ← Nat.shiftRight_eq_div_pow]
      unfold m
      rw [Nat.shiftRight_and_distrib, ← Nat.shiftRight_add, show 19+32=32+19 by decide,
        Nat.shiftRight_add, pack_tail n f h0big]
      unfold mask
      rw [pack_tail _ _ (by decide : 127 < radix)]
      exact ih _ (fun i hi => h _ (by omega))
    have bot : m % radix = f 0 / 524288 := by
      change m % 2^32 = _
      unfold m
      rw [Nat.and_mod_two_pow]
      change ((pack (n+1) f >>> 19) % radix) &&& (pack (n+1) (fun _ => 127) % radix) = _
      have hmask : pack (n+1) (fun _ => 127) % radix = 127 := by
        rw [pack, Nat.add_mul_mod_self_left]
        rfl
      rw [hmask]
      change ((pack (n+1) f >>> 19) % radix) &&& (2^7-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^7 ∣ radix)]
      rw [Nat.shiftRight_eq_div_pow, pack]
      change ((f 0 + radix * pack n (fun j => f (j+1))) / 524288) % 128 = _
      have eq : radix * pack n (fun j => f (j+1)) =
          524288 * (8192 * pack n (fun j => f (j+1))) := by unfold radix; omega
      rw [eq, Nat.add_mul_div_left _ _ (by decide : 0 < 524288)]
      have sumEq : 8192 * pack n (fun j => f (j+1)) = 128 * (64 * pack n (fun j => f (j+1))) := by omega
      rw [sumEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    change m = _
    rw [← Nat.mod_add_div m radix, bot, top, pack]

private lemma quotient_scalar (a : ℕ) (ha : a ≤ 10100) :
    5191*a / 524288 = a / 101 := by
  omega

private def reducePacked (n w : ℕ) : ℕ :=
  w - 101 * (((5191*w) >>> 19) &&& mask n)

private lemma reducePacked_spec (n : ℕ) (f : ℕ → ℕ)
    (small : ∀ i < n, f i ≤ 10100) :
    reducePacked n (pack n f) = pack n (fun i => f i % 101) := by
  unfold reducePacked
  rw [pack_scale, quotient_lanes n _ (fun i hi => by have := small i hi; omega)]
  have q : pack n (fun i => 5191*f i / 524288) = pack n (fun i => f i / 101) :=
    pack_congr n (fun i hi => quotient_scalar _ (small i hi))
  rw [q]
  have eq : pack n (fun i => f i % 101) + 101*pack n (fun i => f i/101) = pack n f := by
    rw [pack_scale, pack_add]
    exact pack_congr n (fun i _ => Nat.mod_add_div _ _)
  omega

private def addScaled (n a c b : ℕ) : ℕ := reducePacked n (a+c*b)

private lemma addScaled_spec (n c : ℕ) (hc : c ≤ 100) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 101) (hg : ∀ i < n, g i < 101) :
    addScaled n (pack n f) c (pack n g) = pack n (fun i => (f i+c*g i)%101) := by
  unfold addScaled
  rw [pack_scale, pack_add]
  apply reducePacked_spec
  intro i hi
  have bound := Nat.mul_le_mul hc (show g i ≤ 100 by have := hg i hi; omega)
  have := hf i hi
  omega

private def Orth (w : ℕ) (v : Fin w → K) (row : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < w, f i < 101) ∧ row = pack w f ∧ (∑ i : Fin w, (f i : K)*v i)=0

private lemma orth_zero (w : ℕ) (v : Fin w → K) : Orth w v 0 := by
  have zeroPack (n : ℕ) : pack n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pack, ih]
  exact ⟨fun _ => 0, fun _ _ => (by decide : 0 < 101), (zeroPack _).symm, by simp⟩

private lemma orth_add {w : ℕ} {v : Fin w → K} {a b : ℕ}
    (hA : Orth w v a) (hB : Orth w v b) (c : ℕ) (hc : c ≤ 100) :
    Orth w v (addScaled w a c b) := by
  obtain ⟨f,hf,rfl,Hf⟩ := hA
  obtain ⟨g,hg,rfl,Hg⟩ := hB
  refine ⟨fun i => (f i+c*g i)%101, fun _ _ => Nat.mod_lt _ (by decide),
    addScaled_spec w c hc f g hf hg, ?_⟩
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, Hf, Hg, mul_zero, add_zero]

private def elimStep (w : ℕ) (rs : List ℕ) (op : ℕ × ℕ) : List ℕ :=
  let p := rs[op.1]?.getD 0
  let q := addScaled w 0 (lane p op.2 ^ 99 % 101) p
  rs.zipIdx.map (fun (a,i) =>
    if i = op.1 then q else
    let c := lane a op.2
    if c = 0 then a else addScaled w a ((101-c)%101) q)

private lemma orth_get {w : ℕ} {v : Fin w → K} {rs : List ℕ}
    (h : ∀ a ∈ rs, Orth w v a) (i : ℕ) : Orth w v (rs[i]?.getD 0) := by
  cases eq : rs[i]? with
  | none => simpa only [Option.getD_none] using orth_zero w v
  | some a =>
    exact h _ (List.mem_of_getElem? eq)

private lemma orth_step {w : ℕ} {v : Fin w → K} (rs : List ℕ)
    (h : ∀ a ∈ rs, Orth w v a) (op : ℕ × ℕ) :
    ∀ a ∈ elimStep w rs op, Orth w v a := by
  intro a ha
  let p := rs[op.1]?.getD 0
  let q := addScaled w 0 (lane p op.2^99%101) p
  have hp : Orth w v p := orth_get h _
  have hq : Orth w v q := orth_add (orth_zero _ _) hp _
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
  obtain ⟨⟨x,i⟩,within,rfl⟩ := List.mem_map.mp ha
  have hx := h x (List.fst_mem_of_mem_zipIdx within)
  change Orth w v (if i = op.1 then q else
    if lane x op.2 = 0 then x else addScaled w x ((101-lane x op.2)%101) q)
  split
  · exact hq
  · split
    · exact hx
    · exact orth_add hx hq _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))

private def replay (w : ℕ) (rs : List ℕ) (ops : List (ℕ × ℕ)) : List ℕ :=
  ops.foldl (elimStep w) rs

private lemma orth_replay {w : ℕ} {v : Fin w → K} (rs : List ℕ) (ops : List (ℕ × ℕ))
    (h : ∀ a ∈ rs, Orth w v a) : ∀ a ∈ replay w rs ops, Orth w v a := by
  induction ops generalizing rs with
  | nil => exact h
  | cons op ops ih => exact ih _ (orth_step rs h op)

private lemma orth_decode {w : ℕ} {v : Fin w → K} {row : ℕ} (H : Orth w v row) :
    ∑ i : Fin w, (lane row i : K) * v i = 0 := by
  obtain ⟨f,hf,rfl,hh⟩ := H
  convert hh using 1
  exact Finset.sum_congr rfl (fun i _ => by
    rw [pack_lane _ _ (fun a ha => lt_trans (hf a ha) (by decide : 101 < radix)) i])

private def sumUp : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => sumUp n f + f n

private lemma sumUp_spec (n : ℕ) (f : ℕ → ℕ) :
    sumUp n f = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [sumUp, ih, Fin.sum_univ_castSucc]; rfl

private def scan (test : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => scan test start n && test (start+n)

private lemma scan_sound (test : ℕ → Bool) (start n : ℕ)
    (ok : scan test start n = true) (i : ℕ) (hi : start ≤ i) (lt : i < start+n) :
    test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨front,back⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : i < start+n
    · exact ih front h
    · simpa only [show i=start+n by omega] using back

private structure Verified (test : ℕ → Bool) (n : ℕ) : Type where
  checked : ∀ i < n, test i = true

private def Verified.start (test : ℕ → Bool) : Verified test 0 := ⟨fun _ h => by omega⟩

private def Verified.step {test : ℕ → Bool} {start len : ℕ} (p : Verified test start)
    (ok : scan test start len = true) : Verified test (start+len) := by
  refine ⟨fun i hi => ?_⟩
  by_cases h : i < start
  · exact p.checked i h
  · exact scan_sound test start len ok i (by omega) hi


private def decodeOps (count ops : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map (fun i => (byte ops (2*i), byte ops (2*i+1)))

private def inputRows (m w : ℕ) (A : ℕ → ℕ → K) : List ℕ :=
  (List.range m).map (fun a => pack w (fun i => (A a i).val))

private def replayChecked (m w : ℕ) (A : ℕ → ℕ → K) (count ops pick : ℕ)
    (expected : ℕ → ℕ → ℕ) : Bool :=
  let rows := replay w (inputRows m w A) (decodeOps count ops)
  scan (fun i => decide (rows[byte pick i]?.getD 0 = pack w (expected i))) 0 w

private lemma replayChecked_sound {m w : ℕ} (A : ℕ → ℕ → K) (count ops pick : ℕ)
    (expected : ℕ → ℕ → ℕ) (small : ∀ i j, expected i j < 101)
    (ok : replayChecked m w A count ops pick expected = true)
    (V : Fin w → K) (orth : ∀ a : Fin m, ∑ u : Fin w, A a u * V u = 0)
    (i : Fin w) : ∑ u : Fin w, (expected i u : K) * V u = 0 := by
  have rows : ∀ x ∈ inputRows m w A, Orth w V x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have hat : a < m := List.mem_range.mp ha
    exact ⟨fun u => (A a u).val, fun _ _ => ZMod.val_lt _, rfl,
      by simpa only [ZMod.natCast_zmod_val] using orth ⟨a,hat⟩⟩
  let out := replay w (inputRows m w A) (decodeOps count ops)
  have hx := orth_get (orth_replay _ (decodeOps count ops) rows) (byte pick i)
  have eq : out[byte pick i]?.getD 0 = pack w (expected i) := by
    exact of_decide_eq_true (scan_sound _ 0 _ ok i (Nat.zero_le _) (by rw [zero_add]; exact i.isLt))
  change Orth w V (out[byte pick i]?.getD 0) at hx
  rw [eq] at hx
  have h := orth_decode hx
  simpa only [pack_lane _ _ (fun j _ => (small i j).trans (by decide : 101 < radix))] using h

private lemma pack_weighted {m : ℕ} (w : ℕ) (a : Fin m → ℕ)
    (f : Fin m → ℕ → ℕ) :
    (∑ j, a j * pack w (f j)) = pack w (fun i => ∑ j, a j * f j i) := by
  induction w generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, Nat.mul_add, Finset.sum_add_distrib]
    congr 1
    have move (j : Fin m) : a j * (radix * pack n (fun i => f j (i+1))) =
        radix * (a j * pack n (fun i => f j (i+1))) := by ac_rfl
    simp_rw [move]
    rw [← Finset.mul_sum, ih]

private def lanesMatch (expected : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, start, w =>
      (w % radix % 101 == expected start % 101) && lanesMatch expected n (start+1) (w / radix)

private lemma lanesMatch_sound (expected : ℕ → ℕ) (n start : ℕ) (f : ℕ → ℕ)
    (small : ∀ j < n, f j < radix)
    (ok : lanesMatch expected n start (pack n f) = true) :
    ∀ j < n, f j % 101 = expected (start+j) % 101 := by
  induction n generalizing start f with
  | zero => omega
  | succ n ih =>
    have small0 := small 0 (Nat.succ_pos n)
    rw [lanesMatch, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small0,
      Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt small0, zero_add] at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro j hj
    cases j with
    | zero => simpa using beq_iff_eq.mp head
    | succ j =>
      have h := ih (start+1) (fun i => f (i+1)) (fun i hi => small _ (by omega)) tail j (by omega)
      simpa only [show start+1+j=start+(j+1) by omega] using h

private def check (m w : ℕ) (packed : ℕ → ℕ) (weights : ℕ)
    (expected : ℕ → ℕ) : Bool :=
  lanesMatch expected w 0 (sumUp m (fun j => byte weights j * packed j))

private lemma check_sound {m w : ℕ} (hm : m ≤ 256) (A : ℕ → ℕ → K)
    (packed : ℕ → ℕ) (align : ∀ j : Fin m, packed j = pack w (fun i => (A j i).val))
    (weights : ℕ) (expected : ℕ → ℕ) (ok : check m w packed weights expected = true)
    (i : Fin w) :
    (∑ j : Fin m, (byte weights j : K) * A j i) = (expected i : K) := by
  let f (a : ℕ) := ∑ j : Fin m, byte weights j * (A j a).val
  have form : sumUp m (fun j => byte weights j * packed j) = pack w f := by
    rw [sumUp_spec, ← pack_weighted w]
    exact Finset.sum_congr rfl (fun j _ => congrArg (byte weights j * ·) (align j))
  have small (a : ℕ) (_ha : a < w) : f a < radix := by
    have each (j : Fin m) : byte weights j * (A j a).val ≤ 65025 :=
      Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 256)))
        (Nat.le_of_lt_succ ((ZMod.val_lt (A j a)).trans (by decide : 101 < 256)))
    have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
    apply lt_of_le_of_lt total
    change m*65025 < 4294967296
    omega
  unfold check at ok
  rw [form] at ok
  have eq := lanesMatch_sound expected w 0 f small ok i.val i.isLt
  have cast := congrArg (fun t : ℕ => (t : K)) eq
  simpa only [zero_add, ZMod.natCast_mod, f, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] using cast

private lemma orthogonal_of_check {m w : ℕ} (hm : m ≤ 256) (A : ℕ → ℕ → K)
    (packed : ℕ → ℕ) (align : ∀ j : Fin m, packed j = pack w (fun i => (A j i).val))
    (weights : ℕ) (expected : ℕ → ℕ) (ok : check m w packed weights expected = true)
    (v : Fin w → K) (orth : ∀ j : Fin m, ∑ i : Fin w, A j i * v i = 0) :
    ∑ i : Fin w, (expected i : K) * v i = 0 := by
  calc
    _ = ∑ i : Fin w, (∑ j : Fin m, (byte weights j : K) * A j i) * v i := by
      exact Finset.sum_congr rfl (fun i _ => congrArg (· * v i)
        (check_sound hm A packed align weights expected ok i).symm)
    _ = ∑ j : Fin m, (byte weights j : K) * ∑ i : Fin w, A j i * v i := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [orth]

private lemma replay_length (w : ℕ) (rs : List ℕ) (ops : List (ℕ × ℕ)) :
    (replay w rs ops).length = rs.length := by
  induction ops generalizing rs with
  | nil => rfl
  | cons op ops ih =>
    change (replay w (elimStep w rs op) ops).length = rs.length
    rw [ih]
    simp [elimStep]

private lemma pack_zero (n : ℕ) : pack n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack]
    change 0 + radix * pack n (fun _ => 0) = 0
    rw [ih, mul_zero, add_zero]

private lemma pack_unit (n p : ℕ) (hp : p < n) :
    pack n (fun s => if p = s then 1 else 0) = radix^p := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    cases p with
    | zero =>
      rw [pack]
      simp only [Nat.zero_ne_add_one, if_true, if_false, pack_zero,
        mul_zero, add_zero, Nat.pow_zero]
    | succ p =>
      rw [pack]
      simp only [Nat.succ_ne_zero, if_false, zero_add, Nat.add_right_cancel_iff]
      rw [ih p (by omega), Nat.pow_succ']

private def checkIdentity (m w : ℕ) (A : ℕ → ℕ → K) (ops pick tags : ℕ) : Bool :=
  let out := replay w (inputRows m w A) (decodeOps w ops)
  scan (fun i =>
    let j := byte pick i
    decide (j < m ∧ byte tags j = i)) 0 w &&
  out.zipIdx.all (fun (a,j) =>
    let t := byte tags j
    a == if t < w then radix^t else 0)

private lemma checkIdentity_sound {m w : ℕ} (A : ℕ → ℕ → K) (ops pick tags : ℕ)
    (ok : checkIdentity m w A ops pick tags = true) (v : Fin w → K)
    (orth : ∀ a : Fin m, ∑ i : Fin w, A a i * v i = 0) (i : Fin w) : v i = 0 := by
  let out := replay w (inputRows m w A) (decodeOps w ops)
  have rows : ∀ x ∈ inputRows m w A, Orth w v x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have hat : a < m := List.mem_range.mp ha
    exact ⟨fun u => (A a u).val, fun _ _ => ZMod.val_lt _, rfl,
      by simpa only [ZMod.natCast_zmod_val] using orth ⟨a,hat⟩⟩
  obtain ⟨maps,contents⟩ := Bool.and_eq_true_iff.mp ok
  let j := byte pick i
  have h := of_decide_eq_true (scan_sound _ 0 _ maps i (Nat.zero_le _) (by rw [zero_add]; exact i.isLt))
  change j < m ∧ byte tags j = i.val at h
  have length : out.length = m := by simp [out, replay_length, inputRows]
  have hj : j < out.length := by rw [length]; exact h.1
  have mem : (out[j],j) ∈ out.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
  have rowEq := beq_iff_eq.mp (List.all_eq_true.mp contents _ mem)
  change out[j] = (if byte tags j < w then radix^(byte tags j) else 0) at rowEq
  rw [h.2, if_pos i.isLt] at rowEq
  have ho := orth_replay _ (decodeOps w ops) rows out[j] (List.getElem_mem hj)
  rw [rowEq, ← pack_unit w i i.isLt] at ho
  have zero := orth_decode ho
  have laneAt (j : Fin w) :
      lane (pack w (fun s => if i.val = s then 1 else 0)) j = if i.val = j.val then 1 else 0 := by
    apply pack_lane
    intro s _
    split <;> decide
  simpa only [laneAt, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ite_mul, one_mul, zero_mul, ← Fin.ext_iff, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] using zero

private structure Block where
  rowStart : ℕ
  rowCount : ℕ
  colStart : ℕ
  colCount : ℕ
  ops : ℕ
  pick : ℕ
  tags : ℕ

private lemma sum_flat {a b : ℕ} (f : ℕ → ℕ → K) :
    (∑ u : Fin (a*b), f (u.val / b) (u.val % b)) =
      ∑ i : Fin a, ∑ j : Fin b, f i j := by
  calc
    _ = ∑ p : Fin a × Fin b, f p.1 p.2 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

private structure Cert (b n r d : ℕ) where
  px : ℕ → ℕ
  py : ℕ → ℕ
  pz : ℕ → ℕ
  free : ℕ → ℕ
  basis : ℕ → ℕ → ℕ
  localOps : ℕ → ℕ
  localPick : ℕ → ℕ
  blocks : List Block

private def Cert.x {b n r d} (C : Cert b n r d) (t i : ℕ) : K := byte (C.px t) i
private def Cert.y {b n r d} (C : Cert b n r d) (t j : ℕ) : K := byte (C.py t) j
private def Cert.z {b n r d} (C : Cert b n r d) (t k : ℕ) : K :=
  if t < n then if t = k then 1 else 0 else byte (C.pz (t-n)) k

private def Cert.part {b n r d} (C : Cert b n r d) (t a u : ℕ) : K :=
  if a < 3 then
    if a = u / b then C.y t (u % b) else 0
  else
    if a - 3 = u % b then C.x t (u / b) else 0

private def Cert.localRow {b n r d} (C : Cert b n r d) (k a u : ℕ) : K :=
  if a < r then C.x a (u / b) * C.y a (u % b) else C.part k (a-r) u

private def Cert.frame {b n r d} (C : Cert b n r d) (k l u : ℕ) : K :=
  byte (C.basis k l) u

private def Cert.freePos {b n r d} (C : Cert b n r d) (k l : ℕ) : ℕ :=
  byte (C.free k) l % (3*b)

private def Cert.localTarget {b n r d} (C : Cert b n r d) (k i u : ℕ) : ℕ :=
  ((if i = u then (1 : K) else 0) -
    ((sumUp d (fun l => if C.freePos k l = u then byte (C.basis k l) i else 0) : ℕ) : K)).val

private def Cert.dotFrame {b n r d} (C : Cert b n r d) (t a k l : ℕ) : K :=
  if a < 3 then
    (sumUp b (fun j => (C.y t j).val * (C.frame k l (a*b+j)).val) : ℕ)
  else
    (sumUp 3 (fun i => (C.x t i).val * (C.frame k l (i*b+(a-3))).val) : ℕ)

private def Cert.coupledRow {b n r d} (C : Cert b n r d) (a u : ℕ) : K :=
  let t := n + a / (3+b)
  let k := u / d
  C.z t k * C.dotFrame t (a % (3+b)) k (u % d)

private def Cert.localChecked {b n r d} (C : Cert b n r d) (k : ℕ) : Bool :=
  replayChecked (r+(3+b)) (3*b) (C.localRow k) (3*b-d) (C.localOps k)
    (C.localPick k) (C.localTarget k)

private def Block.covers (B : Block) (u : ℕ) : Bool :=
  decide (B.colStart ≤ u ∧ u < B.colStart+B.colCount)

private def Cert.blockZeros {b n r d} (C : Cert b n r d) (B : Block) (a : ℕ) : Bool :=
  scan (fun u => B.covers u || decide (C.z (n+(B.rowStart+a)/(3+b)) (u/d) = 0)) 0 (n*d)

private def Cert.blockSupport {b n r d} (C : Cert b n r d) (B : Block) : Bool :=
  decide (B.rowStart+B.rowCount ≤ (r-n)*(3+b) ∧ B.colStart+B.colCount ≤ n*d) &&
    scan (C.blockZeros B) 0 B.rowCount

private def Cert.blockDetects {b n r d} (C : Cert b n r d) (B : Block) : Prop :=
  ∀ v : Fin B.colCount → K,
    (∀ a : Fin B.rowCount,
      ∑ u : Fin B.colCount, C.coupledRow (B.rowStart+a.val) (B.colStart+u.val) * v u = 0) →
    ∀ i : Fin B.colCount, v i = 0

private lemma Cert.detect_of_replay {b n r d} (C : Cert b n r d) (B : Block)
    (h : checkIdentity B.rowCount B.colCount
      (fun a u => C.coupledRow (B.rowStart+a) (B.colStart+u)) B.ops B.pick B.tags = true) :
    C.blockDetects B :=
  fun v orth i => checkIdentity_sound _ _ _ _ h v orth i

private def chosenRow (B : Block) (selected i : ℕ) : ℕ :=
  byte selected i % B.rowCount

private def Cert.productAligned {b n r d} (C : Cert b n r d) (B : Block)
    (selected : ℕ) (A : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (A i = pack B.colCount
    (fun u => (C.coupledRow (B.rowStart+chosenRow B selected i) (B.colStart+u)).val))

private def productChecked (B : Block) (A W : ℕ → ℕ) (i : ℕ) : Bool :=
  check B.colCount B.colCount A (W i) (fun u => if i = u then 1 else 0)

private lemma Cert.detect_of_product {b n r d} (C : Cert b n r d) (B : Block)
    (positive : 0 < B.rowCount) (bound : B.colCount ≤ 256)
    (selected : ℕ) (A W : ℕ → ℕ)
    (aligned : Verified (C.productAligned B selected A) B.colCount)
    (checked : Verified (productChecked B A W) B.colCount) :
    C.blockDetects B := by
  intro v orth i
  let M (a u : ℕ) := C.coupledRow (B.rowStart+chosenRow B selected a) (B.colStart+u)
  have align (j : Fin B.colCount) : A j = pack B.colCount (fun u => (M j u).val) :=
    of_decide_eq_true (aligned.checked j j.isLt)
  have h (j : Fin B.colCount) : ∑ u : Fin B.colCount, M j u * v u = 0 :=
    orth ⟨chosenRow B selected j, Nat.mod_lt _ positive⟩
  have eq := orthogonal_of_check bound M A align (W i) (fun u => if i.val = u then 1 else 0)
    (checked.checked i i.isLt) v h
  simpa only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one, ite_mul, one_mul, zero_mul,
    ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true] using eq

private lemma part_first {b n r d} (C : Cert b n r d)
    (t : ℕ) (l : Fin 3) (H : ℕ → ℕ → K) :
    (∑ u : Fin (3*b), C.part t l u * H (u.val/b) (u.val%b)) =
      ∑ j : Fin b, C.y t j * H l j := by
  let f (i j : ℕ) := (if (l : ℕ) < 3 then if (l : ℕ) = i then C.y t j else 0
      else if (l : ℕ) - 3 = j then C.x t i else 0) * H i j
  change (∑ u : Fin (3*b), f (u.val/b) (u.val%b)) = _
  rw [sum_flat]
  dsimp only [f]
  simp only [l.isLt, ↓reduceIte, ite_mul, zero_mul, ← Fin.ext_iff]
  rw [Finset.sum_comm]
  simp

private lemma part_second {b n r d} (C : Cert b n r d)
    (t : ℕ) (l : Fin b) (H : ℕ → ℕ → K) :
    (∑ u : Fin (3*b), C.part t (3+l) u * H (u.val/b) (u.val%b)) =
      ∑ i : Fin 3, C.x t i * H i l := by
  let f (i j : ℕ) := (if 3+(l : ℕ)<3 then
    (if 3+(l : ℕ)=i then C.y t j else 0) else
    (if 3+(l : ℕ)-3=j then C.x t i else 0)) * H i j
  change (∑ u : Fin (3*b), f (u.val/b) (u.val%b)) = _
  rw [sum_flat]
  dsimp only [f]
  have hi : ¬ 3+(l : ℕ) < 3 := by omega
  simp only [hi, ↓reduceIte, Nat.add_sub_cancel_left, ite_mul, zero_mul,
    ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ]

private lemma dot_frame_spec {b n r d} (C : Cert b n r d)
    (t a k l : ℕ) (ha : a < 3+b) :
    C.dotFrame t a k l = ∑ u : Fin (3*b), C.part t a u * C.frame k l u := by
  have flat (u : Fin (3*b)) : u.val / b * b + u.val % b = u.val := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have eq : (∑ u : Fin (3*b), C.part t a u * C.frame k l u) =
      ∑ u : Fin (3*b), C.part t a u * C.frame k l (u.val / b * b + u.val % b) :=
    Finset.sum_congr rfl (fun u _ => by rw [flat])
  rw [eq]
  by_cases hc : a < 3
  · have h := part_first C t ⟨a,hc⟩ (fun i j => C.frame k l (i*b+j))
    rw [h]
    simp only [Cert.dotFrame, hc, ↓reduceIte, sumUp_spec, Nat.cast_sum, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  · let j : Fin b := ⟨a-3, by omega⟩
    have h := part_second C t j (fun i j => C.frame k l (i*b+j))
    have heq : 3+(j:ℕ)=a := by dsimp [j]; omega
    rw [heq] at h
    rw [h]
    simp only [Cert.dotFrame, hc, ↓reduceIte, sumUp_spec, Nat.cast_sum, Nat.cast_mul,
      ZMod.natCast_zmod_val, j]

private lemma Cert.express {b n r d} (C : Cert b n r d) (hb : 0 < b)
    (k : Fin n) (ok : C.localChecked k = true)
    (v : Fin (3*b) → K)
    (orth : ∀ a : Fin (r+(3+b)), ∑ u : Fin (3*b), C.localRow k a u * v u = 0)
    (i : Fin (3*b)) :
    v i = ∑ l : Fin d, C.frame k l i * v ⟨C.freePos k l, Nat.mod_lt _ (by omega)⟩ := by
  have row := replayChecked_sound (C.localRow k) (3*b-d) (C.localOps k)
    (C.localPick k) (C.localTarget k) (fun _ _ => ZMod.val_lt _) ok v orth i
  simp only [Cert.localTarget, ZMod.natCast_zmod_val, sumUp_spec, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_zero, sub_mul, Finset.sum_sub_distrib] at row
  apply sub_eq_zero.mp
  convert row using 1
  · symm
    simp only [ite_mul, one_mul, zero_mul, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    let j : Fin (3*b) := ⟨C.freePos k l, Nat.mod_lt _ (by omega)⟩
    change _ = C.frame k l i * v j
    simp only [← show j.val = C.freePos k l from rfl, ← Fin.ext_iff, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Cert.frame]

private lemma Cert.coupledZero {b n r d} (C : Cert b n r d)
    (checked : ∀ B ∈ C.blocks, C.blockSupport B = true ∧ C.blockDetects B)
    (covered : ∀ i : Fin (n*d), C.blocks.any (fun B => B.covers i) = true)
    (v : Fin (n*d) → K)
    (orth : ∀ a : Fin ((r-n)*(3+b)), ∑ u : Fin (n*d), C.coupledRow a u * v u = 0)
    (i : Fin (n*d)) : v i = 0 := by
  obtain ⟨B, mem, cb⟩ := List.any_eq_true.mp (covered i)
  obtain ⟨pre,identity⟩ := checked B mem
  obtain ⟨dims,zeros⟩ := Bool.and_eq_true_iff.mp pre
  have hd : B.rowStart+B.rowCount ≤ (r-n)*(3+b) ∧ B.colStart+B.colCount ≤ n*d :=
    of_decide_eq_true dims
  have hc : B.colStart ≤ i.val ∧ i.val < B.colStart+B.colCount := of_decide_eq_true cb
  let atCol (j : Fin B.colCount) : Fin (n*d) := ⟨B.colStart+j.val, by have := j.isLt; omega⟩
  let atRow (j : Fin B.rowCount) : Fin ((r-n)*(3+b)) :=
    ⟨B.rowStart+j.val, by have := j.isLt; omega⟩
  have inj : Function.Injective atCol := by
    intro x y he
    apply Fin.ext
    have eq := congrArg Fin.val he
    dsimp [atCol] at eq
    omega
  have ho (j : Fin B.rowCount) :
      ∑ u : Fin B.colCount, C.coupledRow (B.rowStart+j.val) (B.colStart+u.val) *
        v (atCol u) = 0 := by
    let f (u : Fin (n*d)) := C.coupledRow (atRow j) u * v u
    change ∑ u : Fin B.colCount, f (atCol u) = 0
    rw [← Finset.sum_image (fun x _ y _ h => inj h)]
    convert orth (atRow j) using 1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ notHere
    have notCover : B.covers u = false := by
      apply Bool.eq_false_iff.mpr
      intro hu
      have hu : B.colStart ≤ u.val ∧ u.val < B.colStart+B.colCount := of_decide_eq_true hu
      apply notHere
      refine Finset.mem_image.mpr ⟨⟨u.val-B.colStart,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
      dsimp [atCol]
      omega
    have rz := scan_sound _ 0 _ zeros j (Nat.zero_le _) (by rw [zero_add]; exact j.isLt)
    have yz := scan_sound _ 0 _ rz u (Nat.zero_le _) (by rw [zero_add]; exact u.isLt)
    simp only [notCover, Bool.false_or] at yz
    have zz : C.z (n+(B.rowStart+j.val)/(3+b)) (u.val/d) = 0 := of_decide_eq_true yz
    simp only [f, Cert.coupledRow, atRow, zz, zero_mul]
  let j : Fin B.colCount := ⟨i.val-B.colStart,by omega⟩
  have eq : atCol j = i := by apply Fin.ext; dsimp [atCol,j]; omega
  simpa only [Function.comp_apply, eq] using identity (v ∘ atCol) ho j

private lemma Cert.solve {b n r d} (C : Cert b n r d) (hb : 0 < b) (hn : n ≤ r)
    (localOK : ∀ k : Fin n, C.localChecked k = true)
    (coupledOK : ∀ B ∈ C.blocks, C.blockSupport B = true ∧ C.blockDetects B)
    (covered : ∀ i : Fin (n*d), C.blocks.any (fun B => B.covers i) = true)
    (H : Fin 3 → Fin b → Fin n → K)
    (hx : ∀ (t : Fin r) (i : Fin 3), ∑ j : Fin b, ∑ k : Fin n,
      (C.y t j * C.z t k) * H i j k = 0)
    (hy : ∀ (t : Fin r) (j : Fin b), ∑ i : Fin 3, ∑ k : Fin n,
      (C.x t i * C.z t k) * H i j k = 0)
    (hz : ∀ (t : Fin r) (k : Fin n), ∑ i : Fin 3, ∑ j : Fin b,
      (C.x t i * C.y t j) * H i j k = 0) : H = 0 := by
  let slice (k : Fin n) (i j : ℕ) : K :=
    if hi : i < 3 then if hj : j < b then H ⟨i,hi⟩ ⟨j,hj⟩ k else 0 else 0
  have slice_eval (k : Fin n) (i : Fin 3) (j : Fin b) : slice k i j = H i j k := by
    simp [slice, i.isLt, j.isLt]
  let V (k : Fin n) (u : Fin (3*b)) := slice k (u.val/b) (u.val%b)
  have partZero (t : Fin r) (a : Fin (3+b)) :
      ∑ k : Fin n, C.z t k * ∑ u : Fin (3*b), C.part t a u * V k u = 0 := by
    by_cases ha : a.val < 3
    · let i : Fin 3 := ⟨a,ha⟩
      have hh (k : Fin n) : (∑ u : Fin (3*b), C.part t a u * V k u) =
          ∑ j : Fin b, C.y t j * H i j k := by
        change (∑ u : Fin (3*b), C.part t i u * slice k (u.val/b) (u.val%b)) = _
        rw [part_first]
        simp only [slice_eval]
      simp only [hh, Finset.mul_sum]
      rw [Finset.sum_comm]
      simpa only [← mul_assoc, mul_comm (C.z t _) (C.y t _)] using hx t i
    · let j : Fin b := ⟨a.val-3,by omega⟩
      have heq : 3+j.val = a.val := by dsimp [j]; omega
      have hh (k : Fin n) : (∑ u : Fin (3*b), C.part t a u * V k u) =
          ∑ i : Fin 3, C.x t i * H i j k := by
        change (∑ u : Fin (3*b), C.part t a u * slice k (u.val/b) (u.val%b)) = _
        rw [← heq, part_second]
        simp only [slice_eval]
      simp only [hh, Finset.mul_sum]
      rw [Finset.sum_comm]
      simpa only [← mul_assoc, mul_comm (C.z t _) (C.x t _)] using hy t j
  have localZero (k : Fin n) (a : Fin (r+(3+b))) :
      ∑ u : Fin (3*b), C.localRow k a u * V k u = 0 := by
    by_cases ha : a.val < r
    · let t : Fin r := ⟨a,ha⟩
      let f (i j : ℕ) := (C.x t i * C.y t j) * slice k i j
      simp only [Cert.localRow, ha, ↓reduceIte]
      change (∑ u : Fin (3*b), f (u.val/b) (u.val%b)) = _
      rw [sum_flat]
      simpa only [f, slice_eval] using hz t k
    · let t : Fin r := ⟨k,lt_of_lt_of_le k.isLt hn⟩
      let j : Fin (3+b) := ⟨a.val-r,by omega⟩
      have hh := partZero t j
      have hz0 (p : Fin n) : C.z t p = if k=p then 1 else 0 := by
        simp only [Cert.z, show t.val=k.val from rfl, k.isLt, ↓reduceIte, ← Fin.ext_iff]
      simp only [hz0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hh
      simpa only [Cert.localRow, ha, ↓reduceIte] using hh
  let f (k l : ℕ) : K :=
    if hk : k<n then V ⟨k,hk⟩ ⟨C.freePos k l, Nat.mod_lt _ (by omega)⟩ else 0
  have f_eval (k : Fin n) (l : Fin d) :
      f k l = V k ⟨C.freePos k l, Nat.mod_lt _ (by omega)⟩ := by simp [f,k.isLt]
  have representation (k : Fin n) (u : Fin (3*b)) :
      V k u = ∑ l : Fin d, C.frame k l u * f k l := by
    simpa only [f_eval] using C.express hb k (localOK k) (V k) (localZero k) u
  let G (u : Fin (n*d)) := f (u.val/d) (u.val%d)
  have coupledOrth (a : Fin ((r-n)*(3+b))) :
      ∑ u : Fin (n*d), C.coupledRow a u * G u = 0 := by
    let t : Fin r := ⟨n+a.val/(3+b),by
      have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3+b)).mpr a.isLt
      omega⟩
    let j : Fin (3+b) := ⟨a.val%(3+b), Nat.mod_lt _ (by omega)⟩
    let g (k l : ℕ) := C.z t k * C.dotFrame t j k l * f k l
    change (∑ u : Fin (n*d), g (u.val/d) (u.val%d)) = 0
    rw [sum_flat]
    dsimp only [g]
    calc
      _ = ∑ k : Fin n, C.z t k * ∑ u : Fin (3*b), C.part t j u * V k u := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [dot_frame_spec C t j k _ j.isLt, representation k,
          Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := partZero t j
  have f_zero (k : Fin n) (l : Fin d) : f k l = 0 := by
    let e : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
    have h := C.coupledZero coupledOK covered G coupledOrth (e (k,l))
    change f (e.symm (e (k,l))).1 (e.symm (e (k,l))).2 = 0 at h
    simpa only [Equiv.symm_apply_apply] using h
  funext i j k
  let e : Fin 3 × Fin b ≃ Fin (3*b) := finProdFinEquiv
  have h := representation k (e (i,j))
  simp only [f_zero, mul_zero, Finset.sum_const_zero] at h
  change slice k (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 = 0 at h
  change H i j k = 0
  simpa only [Equiv.symm_apply_apply, slice_eval] using h

private lemma Cert.checked {b n r d} (C : Cert b n r d) (hb : 0 < b) (hn : n ≤ r)
    (locals : Verified C.localChecked n)
    (coupled : ∀ B ∈ C.blocks, C.blockSupport B = true ∧ C.blockDetects B)
    (covered : ∀ i : Fin (n*d), C.blocks.any (fun B => B.covers i) = true) :
    ∃ x : Fin r → Fin 3 → K, ∃ y : Fin r → Fin b → K,
      ∃ z : Fin r → Fin n → K, ∀ H : Fin 3 → Fin b → Fin n → K,
        (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
        (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
        (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) → H = 0 := by
  refine ⟨fun t i => C.x t i, fun t j => C.y t j, fun t k => C.z t k, ?_⟩
  exact C.solve hb hn (fun k => locals.checked k k.isLt) coupled covered

namespace Case24x37

private def xRows : Array ℕ := #[
  0x561d19, 0x5e2617, 0x453d08, 0x73a1e,
  0x421b37, 0x22470a, 0xa1802, 0x1b1717,
  0x13020e, 0x85e53, 0x3e392b, 0x4c240c,
  0x342c21, 0x2d5a49, 0x122f3d, 0x5c2540,
  0x3b4e0a, 0x621327, 0x92400, 0x314929,
  0xf051e, 0x4a135c, 0x461d2e, 0x1a3147,
  0x144840, 0x245345, 0x2c363f, 0xc560b,
  0xd0561, 0x65545, 0x32483d, 0x44a59,
  0x2f5218, 0x4b145d, 0x273351, 0x4d2752,
  0x1f600f, 0x326350, 0x384a4c, 0x154a02,
  0x370b0f, 0x203819, 0x91b5f
]

private def yRows : Array ℕ := #[
  0x272349625f36572f5f5d0e49171b1b535260146131305b55, 0xa0a301218403c01022d3305132a17340b4332044e3b3b11, 0x205633635a3d342a2b4e5632134e133251170c1e5f435b43, 0x3f071826360305464e06001a01444f423b5b0003175e2540,
  0x3c05461619065c534852091713352b2055384c175a001320, 0x144405494856254d594e3625023c0c0d5e3911401e0c6235, 0x2e2c17283f175d2c186201142357630f040f29463d27165d, 0x54844295d51440b1d1a5025610c1a3a2b270c34025a4f02,
  0x101d222b2f6256400715143b20510c64214c2b146218322c, 0x50f5d5c63260c09113f632c362f341d305e4c552e231c54, 0x502c39335d30620431081c2412321c1d050947083c5b0b13, 0x4c540d30531b131d3e2d1c0a021506440b470a0b2e245b,
  0x59212d005e395003561a571c026302182424312819280014, 0x5b584c270d133604391e455324480e5c301e024536484c04, 0x1557444743195141352e58082b37122613100c3828625120, 0x2a293029304947052d2d6052321d22533440062f44275f37,
  0x372f2c295c3c525b3d4432014f361b5f2b3f0d305808153f, 0x114e0f5c3b550f0b53014e2c451c373f5a391e223d554c25, 0x60351004e1d3500532741343b5832214e2c142d3e030c12, 0xc4b1c553c5c5946004e3f4338142c04054d3f2b3a525346,
  0x19434b615818371d2e4d5760574e033d0a1a2e1d331f0d3f, 0x2a33283110425e281e0f4301255548272033533010034064, 0x4a57060e3928240001271a440e084b48285a0d411407074e, 0x543a39005419003b621e3314294d41123434255328003120,
  0x3e3a005318185202131c031e4e52440f6057243117030745, 0xb3e4b1902365539370b523d4f570b22464b5f1e50643906, 0x3d1c4d091d190f22153a30131b541640455837043720250a, 0x113a41320737092357463e56515c44610d5d490132013827,
  0x1c4a05371e1627481538544b23551f540733352d22354b06, 0x2e4a4100041c3b513b4302383c2209103f555740244f5a23, 0x1e5d57454134453204283e19561a22442d194f5c13062a22, 0x41012a4b140302531e3038585045115c264d271925091063,
  0x573c110d29504c315a044b105f1556613f04044a0f5b133e, 0x5a1c5d321d2d4e200b24452b41250b180c17360d2f352c52, 0x16275d151106615c5920221250214e3a2809145807633a18, 0x2111161014565a573c5864461a3c0f3707493b0a1d591c51,
  0x513a63503b0702303f0e3d564d602f5c1c37264a064b2211, 0x40112d332350623f211d0f0659135e61533c3346443d2d2b, 0x2b1d4a40310c3a2d391d54511806464225610201454d0f4f, 0x58485f334f5f0205602c2e26144f624c58582945115a3b1e,
  0x9224c1d075e2f59600b3c384454341c1f29274116632e17, 0x14255818521c382e12134631575a454314381f5822363d61, 0xb2e5c22532902003725411c36052a04185002163010404e
]

private def zRows : Array ℕ := #[
  0x2108623d2c02315029263c2c5c141438546005250304110f31, 0x21513933561e611150134a404221623e4302475f6022122c06, 0x213e6442550d2c154503310f2b0928076013042a5c4d63082f, 0x3f462e521440060504100e200c42525f01630a134611470e2e,
  0x101c5260534600000000000000000000000000000000000000000000000000, 0x41361c5c152c00000000000000000000000000000000000000000000000000000000000000
]

private def freeRows : Array ℕ := #[
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544, 0x47464544, 0x47464544, 0x47464544,
  0x47464544
]

private def basisRows : ℕ → Array ℕ
  | 0 => #[
      0x10c105c163b0864154926242a212e3611482139564d0c4e1e3308281c25635e2431413b3b08523245156336482c4f3b572d451d092d6038585c0826523b56230f230a103d,
      0x1001d0d462239333d3a1a0d5a385d1e482c645824184b0747561134523440515a1906381e261f3b1d1746635a250e04604e1e003c35414a0d1a2d3c6426245f361c642b6318,
      0x1000059471d3350633e3a155c5c482e484537016236444d3a202f353d35285d4835601514264e022a5531263031262c024c63005941411d59045141206452622f403d055c1419,
      0x10000002a1b26615f1551501d33252661150e093e383b1b40131b1b1346301b4a54500a4c5f04375035061b3f3957585c5301015824382738004d6106523e3c1a283a4335145803
    ]
  | 1 => #[
      0x13437360839300a13343c073b2d034b5e182c4b4a104c642550031a2f64233e2b4c1f3d62335d16444c134026395e1c1b0b030d1113310605165a4d5030501a3035533e1e,
      0x10025120d572a296115134220381725642e00580b432e55050c3d0f1831133c142d095f421b3512142305232019192c0e44331d11074e592437301e325b262b5e2c3e305b17,
      0x10000261e0152141959494d5c470242422b0b1244083e4a12012c073445375d445d4f2818186155635b1260294333313649510021284f481b5d29203f3d100713224f54203f28,
      0x10000003e375c625f395d620b5424401d2d4a57291e225b0742144d2925083f4e64522a621e4f345a6331532d06050f3b472e42113d06611713074f3d4d64111b11194104082e3c
    ]
  | 2 => #[
      0x13021432617642f2b265333595b365f4c3e3b142f35035a210727414014320e3e0e4b0330463f4c121d2d4e473f0f2e44191858445b2c384e1400115b071a355b5a394226,
      0x10059005c27243a131021396346025648170952560c5345295b405d5e181107505e4b19494e4a0955211d5526230b2a0733463d1e4a1b41481d023236404b560637502e1d15,
      0x100001d4d26131d0743055a3b1f60591f28130d194b034b2935415d423657040816012525133304334442340e524a48073f164c20120623444b1928111121494c60020945034f,
      0x10000000b3b02493e391c3062090135015a4744325431295b224f25483f5231263a4306110b383c2e44251e5b3f0b5e37455c54002e0e20220d2b14495b5207205e4112312d311c
    ]
  | 3 => #[
      0x1280029624933581053063d0e466352335e33342d295d455305090e250f053f02460c241847061e0a493448560f02080b52173d2f5c021a35112422550824471a0c421145,
      0x10055604d40110310072e05302b503707225b5d12400926486406014639602d3f385d2a233333461d03400527361729274c2e2b4f1724543f5263164c5a4e250d5e14495231,
      0x100001d475400395a4a4d045a5b0f0e463747030a1836175359405e1b2064543e0d630702072114190d1f524e413c460b0355404c214c610e6361641d094056461a4b64604021,
      0x1000000262c302e0d23020a345c512d0856560b52101014192553600c0964441219370101464b375c01575b315b3c144c10374d2a065550505f4b5a3c191c011d4f074a29385918
    ]
  | 4 => #[
      0x12f3839635b294d030e2d5f320b534854591617234236125c62011d51232f00206354280f3e4631551f17031308505e4902300052045d31434c303234272e404c5b4e0f2e,
      0x10033125d370a2e4b140f07552d57383c213162112d5210253240150b4135354a28644f564d136121162c0e3e330d056403500e55314a334827593f595a184e215b3d3d342c,
      0x100001a374a172d4051593c123f4a5d554955122c0b2b22083f5a1b43182a3c53455b625b0f180b435f4a0f093e0d63481a421d2532545b0b0e222f6361325501093c324b2720,
      0x1000000510c0e13610922434032222310034814064c490f305d292d171e00371119174b3f3c013707065a0e30362630223039215830401f1815030f1e5522203c15145e1c093062
    ]
  | 5 => #[
      0x1125f035a22361f531335600a3a090e42622b370d59310f2717531132341e10230c2f081154430c35092d494e412e2d351c1b3d2e0044542d205229114b1d314c11092008,
      0x10029515a090c19530237505c5147300717455e5a02594e293739482f644c184e31050f0b302852183712395d5c41203b404852251b425849131e4c030a14021c06520d4a2f,
      0x1000033473d18104825091500634d255544043f321127274f540d1a630064125a13362259614263165557555a3206104832272e60234d28050c5b47410f1132502c053d64482f,
      0x1000000513d26464151393d180518252702643f3f1f4012294452481d5c341b4b22461b5231594e0f212220473b62033b022c0e36082f2d0445610f171d2c584a484103130b2445
    ]
  | 6 => #[
      0x10b26441c0f3505325834385c331c244d2152472f28074b3f320a4917452c465a075f1a61444a44351633123b1911092f345e6159060f2c54520e0e5d28530e5a4c592343,
      0x100023b2b2155014705535f2c5138460d45522615194b3c6249016338344e1b3e386152563d242b18210c3b283409581f214f201613354b0c0a25383d4b602b3343340b153b,
      0x100002705622e131346580e2e624d002d08613e5021185962142e4e46214153524e63251f0b4330434d4e444d03632b1f3f36512c170014201b595c0455171e522e5e565a0105,
      0x1000000355c1a5e46223d3419001b0b051b534c0817162f0d202a4e1306105c394523051a442a5e02361d3e293e2d032914014a0c4a522a4d0c5354445d441d34192d584a323920
    ]
  | 7 => #[
      0x1382b51184356560f1745461f53145602281001081c591d1c0c353401095d503c113d4a451a521a02511e5313490c4855363b0b55581e2b13393c3b003d396116603d1e4d,
      0x1003a6452264230450c102f15414b0633474b3d491b53125b1460503f2243434429321219431b175736635c0615125316515f090c1212043502292919064131145b5e223e00,
      0x10000125f46583f3428211f263d53324b50420e51135e16103d241b1727633464444d505150454e0b311c643322444f61284158065e30621308105a482e1211510239440c5d32,
      0x1000000520f5421055157620c5a5714370b01230b6302400a3055530836550d28641f1e2853241e29240c344f015b100235101243190e5014400323035863080d600041354c222d
    ]
  | 8 => #[
      0x14448072d31034b444158415d295b103b27051b3a4363251b401f27405b5a47170e63482b635b3c5364532a644d3a26020e4715264830365c12363530180f0d4a29035008,
      0x100453b0f041151153435053e1c3c561e3a4663282b501f423116255335085a5e551c36345e15606362472b2709030a535e625f4c585448174c5a2460401f564b42440b463f,
      0x1000031144e1a0d354906363c2606593b5755311607563e14204f2e001709271642596450053c106223135161232614035220402d4032553e2b0864255c290e2b0e133b0e2433,
      0x1000000364a2b071e1209614c104508481062490e12372b04142d4e15554d2c184c23000851241d04573e63004f1a133f1a083d444b0a4e1c085b5c280a60562e2659605216014c
    ]
  | 9 => #[
      0x1034d3252362432085162241828282e540d17643f2056521e4d265b280f4e2a3c1c622a263e5626001f500b350a5a0d004e62474d23353e46465443343d1249472118390d,
      0x1003d3b21192c1d603a634f42603a561e1d151a402428200b29030e5e5134041b3a02024c2041051e48254663143f0a0d393620174b212d315d20440b133362452917121262,
      0x10000091c2b64410854510532025d54556130004c56084e3e1f02331046235607221a150a1e495c5c13534a295a0c250a10590160300e4a55455243344f2918024b3e3d015d37,
      0x100000059431f165d3514344d3c191546313b1504161f304819274c601c2e4839112b053c1f145d4a1a2b0d3e303d2c333445315c4b345e242d09264309255b244f3c422d243f5e
    ]
  | 10 => #[
      0x14900134d12420d1e5f473c350410103e186121131a2a3c1822583f3e0f4f64184d1a06045f220160625215242461343800534d5b51232e57475b4d4e4b3656540e26595e,
      0x100081e1b55114f4e060e06130e2c115b1b463661631b274d2a310e03321a0d312e0a120e3f54452d222e383e2f54364b61300b2c27595c584c542d30022e205b111a405804,
      0x1000004333a2738570f084f30025d1d4a550f0850440d0b202d131c055b3c5931605e36242f0e5d1e1d2d27481a04172427035b60571f3e1556572818402f3319293e490a2e54,
      0x100000009202129163b4835630f55070e434f4c3a0d0b1e484742070b3c262f62570560053e0f614e37026259222d3a254b2521391b612b550b073208464c0e0f0945575c090202
    ]
  | 11 => #[
      0x118384f3a020e1725034551315a2227511823452e4c3b052f4a2545134c4b1f2826623831483f1f2035311b494b1956151e49432f60176210454d1a0e164340625d45583e,
      0x10027494242614c1a564a45081b082132480a393434351c4b395f0a1201245f502b3d472613622455530d570a542b11261f4a502154340821435939474b5d57440242550b5c,
      0x10000643f35013738111b5f363048562d604e051a4d5d4a3631134a0e3f5f3060365b0e254f5e3a2d3f60061a151f5100372c14400e4f5062433d6134414616550b1a555e5919,
      0x10000000b5b355d3b4933500b4b013f1f3e421b363c5c385831421c1f124a4233435360385431105e454e5b4634391f64370411492b52150c0a222f63510f3a5e28373d3646585b
    ]
  | 12 => #[
      0x12b3c501547473d435d222c56020e25354711154b43315537071437160d4e0c3d40001b035d2e2a06381f232c4f0237484f29493c2151603d411a3f26205802562b270944,
      0x1004453291e241a564b480d0a1d62410d1801272e0a52055932405b453a0764465346181b45501659530110552a3b1b5e4422394c07262b101023492531613a144e2b3a0711,
      0x100003b16582f0629454a05362b13004b2a262b5a42040247214e293c1a16171941082a111d4006414e5a270241251f1139622414604443004d261f5210325d28291046522d1b,
      0x10000003c0c0233052f2b482d365a5b22093b16142d44070e39540d1a020830571f5b425756071e5c56185c3d1c33095d195a32213a4e4c4838444a3d5b0859260f190b1f05551d
    ]
  | 13 => #[
      0x1392a1848065203482e00645e234e5f2d0b42495a4f0f2c2c2a63264f3a64032b11430e3c5925374a593c172258291a181519022d3b2a53582a232f4d4f645f121a204158,
      0x1001b620b270e3f5a2e39501c10120449292f09085730370502541702024d2b1d595d4e5f05240804042a4107000a534f5d0e0f470f4405073913214531163d28032919391c,
      0x1000033242e033649474e584628575d1c2f430f0a130f2e15043c3e333b1f611d4f5c04522e180a4262522358405f120f553f361b4c4809292f520a2527214d54132b2020095f,
      0x1000000041a0954605d4a161822643857564f61472441055f4e15533f1a4c165121620e331e0c065025582e1e444e01165c11482b2e522f5a564201330e37420b54601a293c3f57
    ]
  | 14 => #[
      0x1410c383a2155245e114813355a1e1e2d4e2a1b453d22323d1f5160122a5448043a2a2828041730554b061f41362d5409305d25162c29142f6006005619265039321f290e,
      0x100235d5a0135524b161f07333d4b59320f28640c3c580515452d0e1e0b0830593e3e19253e2e0a472338140d4b3f453f17381c001a083f3707061e4a4607483f0a03120334,
      0x10000252625233d0132080e3218112e265f5f4b203f1b232a473e5f58605c3a2b64402c630e33072f3132612312474f465b5832465426230327633a05023c575a113318356458,
      0x1000000632e4c124b1a5b273f4c4b203b6125082616311324272d19205031281b5f1e103034135b4428380128253205440d0f2a432c402d44283801094163263d19254e36420016
    ]
  | 15 => #[
      0x13f1b16381e434c384a0a644725214a0d451820274e3a4736020f430d44171844290e20464a433d44502a180f4e3a47152c213054582229261758413241592b2b193a4f29,
      0x1003c22583211623120513120424d0522002a23640a2055594d0a1d3e2d5506571f2c4c3c04405348642a26155b2055384d3212570b1d045656624b0e3030133d64465f3640,
      0x100005c571c1605445f2a385b3f20592e631f57504123391a121b11210123555d1b28604720563547362640332b47395e121b0b5b57101547174442624a282d4413191525131b,
      0x1000000414b20510e2c215d0e1525292d631a0c2b36281b4534451a3017021631370f4027580c5d3b6009444b2843162434451a1849394c5c11251952010335593d3c4c464c3c28
    ]
  | 16 => #[
      0x1402235305c10114413341a3a0a581b2e47525440184c384e3c040d442308203a632139603f05181a630a0a21235e30161733003749192c0f373e0814604407331f185d48,
      0x100285b5558091d29054b064517315409502844576337640b0d1c4d365c23514a2c4d445e053c22506237111f184c1c50285b183938586064014e1401623d1b28102a343f43,
      0x100005f5d11180c262a140d1b255a23584a620524185714360f23634a1b18375f080c44532d3108460e260f5239572e58551e334c533756410d33094843101842285f0539280a,
      0x100000012180f3963263e1120634e31084c160908643c1b370b0441122f5f0c5148041b175a620300284159285764013c605a6310111d4157020753382530294a58325b41044e2d
    ]
  | 17 => #[
      0x129010c424b0742075c6455191603115a370706392764240930064936545c3e1d4f40110c5f5b2a272d0c5e3252496313492438481b245e5a43053f423b1f2b133c121625,
      0x1000d62410d062558173828605a430d44042c634261192217492759542c490224635864376401373e25223059105e2b0718533c221528146227152d4f0a481a20035d5d2a43,
      0x100004b3d4c3e1d085e0a2a2a34343f212b2d3b6329591d4e5b495010482c1c3854044b0d1b2348433b3c5e066248042017181048401157072c045b48354b3f2d1053601c3b41,
      0x1000000501f141d53462c60353315633b500556096264145e0b0724602757240e4a39423210385563302c28294c34094c055f63061e630829031e543c4f0812224c43463d644924
    ]
  | 18 => #[
      0x14d593e57074c411c1c193b114d240947031b2e1f00000019060323364a52095e5e133d15065c173a4b4527444f4e320c0233551c0d6460084c3b00010e2f57160f070535,
      0x1003964513711010d2549375c134807573502020d4c000019000b4c053e15191610073e4e47534a360c32321652344b2a250f513e3e5c463e35435a42150e065d634805294c,
      0x100006249223e014d1a1a0107441b3045535c25111e29001900001a072a2319062c2c194a54455908374e10152b0f12273e5f5a13205c1a1c15620c16632b0f001e4812182a30,
      0x10000005f033b2a4c265d313d092d3737383e2a584a2b1a19000000344b3d285229020d0a170e3e3e5723284f20412c18064a21072f26290f192011540f3930545a393d0045632a
    ]
  | 19 => #[
      0x10d6236454a241e4f591020285a381f24043c1a63306248190d04631a052e12550037200b154a385338620c2d123e1b4b325f08383052062847305c295e5c303a1f0a134b,
      0x1004e3a27450660614b440c1f4f494422254c1a3f0c5309170c1417075f2c592c0614011e512832343a244c3403451031373328252c5254390d1a2b0d592e0c3659342b4c45,
      0x100001e5302362d36433e53405c5359150a301e203b206040011e1b443c06064b161c0934055a0a411d513b305411244d0d57161f4e0b2764640e481c5d0e6427633e22624e63,
      0x1000000293e3c2913610c2e171201614f3a4735090a0058530c5061421d292b2564483c6042065f5c4f4d204736405615371e31011b4d054a4e39572b5f1e0d1e3d115e57141819
    ]
  | 20 => #[
      0x155471045464f534121260f4043430b2d2f10481127093e274c1807413f4e52632322023b4e1f4125250457242c31395e1d0b4b1605631d342d09094c0460330504190024,
      0x100473911044f0432153737522653374f42393d4f421e284b60452a2f282e346118093628064535492f1e646027601b5855360f331925172b24480e5751301f534d1125600b,
      0x10000065d2758475d4217511f07623d0a444c411e563018340411573c36443b2d54435a26165d0e42011908501b47614b210e215f160c162f360b60604d575555322a54270352,
      0x10000002f1b4d4a4f395a4240193e4919170a032219030d0f443548512d170633222a03600e45301c0c283012066453623808594050193f3532311135020806432516295125422f
    ]
  | 21 => #[
      0x1222d5763374a0b594f363f1948565f6203103f43574860232b404f63285313331221601910400c5025113b463133441a002d120d632b3409034c515a1f174d200d2c3b3b,
      0x1004c30520223263f074d5c26220e0331112535211f4e532a5a1f0d3e6441422601263e063263514061495f14271e3f3459113f2a30153b521a280c431a423d214058402117,
      0x1000019083a5c3e2d2d5d611e572144491b471705112b001b145725204b0d5d3203091a40233808550a244852455d00361f31304212202c5e062b165a47084727564153013d00,
      0x1000000032521051d4d410f1c601c0a145a50161b0a10415a14092729581b593c3a0f44381516412f51374a10120c19561f130f64563b1b06470514175d29601c02164f41080b47
    ]
  | 22 => #[
      0x118431e41260f1a06473e234846270c3f34203e435238234553446255451d3e3a2754264062311b1b35150346010d2e2d592c4d642505610736020f60525c182b1148560c,
      0x1000e4d202b63224d44593e4e471813621e544e194424391a0739041c06363916404c1d33074b264d441f35230e1e621a5a18223d17464d312d2d4a1b3d0f0d443446605725,
      0x1000021405619252d5c54271a144c093a39322f4054205a262000433c5d235014264c3831402f210c4f28273446204b245e00513a3f57194d3c395102270f105d5e3033553462,
      0x10000002f44511a393f203f6238592a2d3509064a1a0a111761592b5d0929430d2c2915324916511a314d11065c57134a405b1360106311274a372660330062521213395a156327
    ]
  | 23 => #[
      0x13564624762326335504213372c333e324202142f56570e5f4c2746452e115c372b36321d12371a56244e073c1a1f4612602e0410563d3d5c0f04333a51614c020f52561f,
      0x100511f1d595427355d41383c61245d2e56440327635c2553450b101063125c153e313e36395e520303405f0e4d38543b2a04353a145209171b2045135d4d1a0102310d1757,
      0x10000381105300b5a622f5c403539102d0a2f1e2e2d412f253a524f14292a0e4c3748544613364d232c5e62173315211f58063507295a5d361e5b59590d4d2a0c5e640b005c5e,
      0x1000000192649053e4d3409185e5c2009384c0d5c60362605010e1f193c13492204155d1619395f31014b41043b551f490546360c0340640f504c59325c375c474354285d37583c
    ]
  | 24 => #[
      0x14b381b555f2603460d1661244f506245260c16145f3b35385a2e5c5c050a06215b372f5f024158335a2a42382016362c473908354828572a40073e2e5d42552933325339,
      0x1000c295d101b271d5f230e2a624f51570b4627072436605e503f39001a46414d625f56131000642d611b064f4f0f5e4d0b272b355c3a166451283f1041461450144a005c40,
      0x100001e644b43512d0058355e191d1c4414303a541d1a5a5f5812301359370a2834572a0e5604135a10391250551f19260205193d094b60175d405e121c12211d0155320a5b3a,
      0x100000043593046375f0c61571c6005190221105a21002851393033581f0f1a5a242b58621227110e4b48063e1f1e504f642f1f0020060c344b0b4f2148414a0810104029642a31
    ]
  | 25 => #[
      0x1326358143b3141145b5d0716040532194724244d050a3b634930582e1c1c2421170e0a3023631c28544f465236070b4e4861645526340f5614154e171d205b5e140f275b,
      0x1000b3a0d61430e29645646015f01011a3533150b32454e4949225b023a4b1c0422163c0f265d321031003c2251125f50294521401a5a000605612d64235e4a603346354511,
      0x100001102411b0b47472a2a340150404053112408535a090c5e0216343c234931030a3f45591b380b0248402f08624d07563e204a3411422e221d381a47125b09434337343354,
      0x10000005f1f5e2b06342761614e36004f324533091b531644150a0b343a27260d4c4013085560114b3d443e313b33241a2d0726414e1b1b1f29471d5c1520163503344934364737
    ]
  | 26 => #[
      0x16438161d5515020e0d402c133e564e4c3158491033445e0f2164323564283305435a47110c023461344060330e560641435a364d611c0b125900035e291c1a4d132c035b,
      0x100263702641c1f0b352f1a2a175e4952140e2f42292364600c5024282b61223c24002d44543405525f0641061247490a213e43062c302f62465109172d025134042e534559,
      0x100001d1b5b3d4e043c1f610018141d3c4e624e59465d2744074d3e34592856511729574b2704462654484e46054a52225f231a3453454528312912502e5230410d332f3b2340,
      0x100000061202f044d625c2318013c19541b130f3f2842425d3e1413534b121d1d553b39492f1711430c4733231b11481b13371b07205063280b644f59343155212b5b2a1b5a4a63
    ]
  | 27 => #[
      0x119502e25614c5d182d06122713290825442f4526494a151c04614f5647530d633e144400332d63350107450648372f53462d1e1f5c4336113f5512563a233e5713601c1f,
      0x1005f515a405f2d5d0e464b102d27305e441f05071758150a1f3c631a143755401e63583057293d134643481c56132f564f46414b56364c602c4d1d302a6028063a1e380353,
      0x100003415213b0e632a0e0a03432b585c1c42445b351e41523901162c351c022d4e3348384846550a0348440c5518064a29540a5349540f24215b171247154b332f115c400300,
      0x1000000081f3a25194a4c06180f090e3c272957604b532c16543b50214a03481726521f14482e0535601d433e63342754570736490c3343321154642f5b0741104604185a2c3f61
    ]
  | 28 => #[
      0x11b594d5722002645250b4f171d64393c4941290b50475a5645643a5c3b004733270604025538306321591600640d3e2349562d133a00565644125534315c12291a46553d,
      0x100201d460e3c64453b59182e360f254b2a5a2764023b352b2b335c283f5356312f0e2664262551263f0d634a156329394f5c531963154f21631d4b16155f4640591f63403a,
      0x100006435331b120f49190819303b56315839583e20533c0e3329305d194f1c104d4d04550c53055d420c455121604b2e591a522460232b5e511a1f24462b08170f4a2c19130b,
      0x1000000582c08105e2f5803471535302d244c1841175a1702482e39084a4c3e10261e49242e45335447494e07473d061f5a072e5e54144f494a47006332062b181d0a18120c5b39
    ]
  | 29 => #[
      0x15f45070c4953082b0d4d5f1f0c42234d1e0213275c02523a4d302f2b4e38105c410c5d5e28544a204a4c4d2d37643c1c4a47160652392c52342842033a54271e394c551d,
      0x1004f4507142c203860592a392303052a2b5f2d24073a0464104e34204664470a473e3c20481a4313541e294c454863075d1445505f221538215d29012839640b562f465f0b,
      0x1000063623b19084f314b3a4e25210f5661563d3f004b4834345f5d40355937534e23271004545635335f15252c27411f4b035c6436114b441b42045f5715044e643953584f40,
      0x100000030121618400d352051633e193a025e4f322318012f2c60191d18421e01121321212a035a321f5c255f323031544f35262d0409283e1920280543304331303c5b19331f53
    ]
  | 30 => #[
      0x1091c391d3a155e345b1c440a405d5a0a01003e5a360d09122d63482a13081d38361808004f425f511c333a434d546145435c0e1a244c63550e3a3b3f001c1f1b570b5b15,
      0x1003b51373f33432a0002476359161707274255292750073e2c5025444d2b060c034855374b2b4845521229272d2b351b3b29524b511927404215412e130e16253c184a4c36,
      0x100005354021a151915042d4458574b330323564d304664133e4218415344165f0d273a085c2d250c0c125f2931514f5b332633143d40514c55375f3b0d0d18325b3d1a401b01,
      0x10000000c0e10401d24365c101e6345395f1d1f5642443147232857403f042b1e1d5a4544365d301d11613a5f084f08173f486009280710414d4e1101404a064e0d181b1a06050a
    ]
  | 31 => #[
      0x12c1807183a645a051f4743285a001a1a39191b1b630c5046443805492a2b08194f0e03485e2935633c220115374a161c1e543247092e0c262b0918574722531e56102058,
      0x1004013465f12615f1728392f6355381d232b0d37075b642a121e0b09632a054f163f283e2c0e1a4e2f2550305f494e5b0a265b3e353f50624c521e5f23514e35315b3c2d64,
      0x100001e48264c1c4c065a5105415330015549443f080524212220185861405a5b00234247103151004b5801601b0e14564b1d391c59105d1f021b1e56350a3d22463e0c075558,
      0x10000004c5f2e582a1b2f14245f1306520e5658594f4e39042c51293e1e5f3b41141f4f09230e0b391e3f06192f4b0e19022d2247520c065f41594911603b353b371e64421e2226
    ]
  | 32 => #[
      0x120045c2147633f594f21595c0d615c570d180b0a4144401e1710012950423f415d210001322a1d1e090117161625111a56590a3450494e603e0c4a0a34643144313b4052,
      0x100521e4c4e2a38641b0b341c61475305282c623b5717131648253f1b30245c51590323183440531b395e280c130e5f5739101d033e1651181a415a5231001514484043100d,
      0x100001a4e58570817121c3d112831015260404e2f09474213165d4d3e2e00602c373206583815364327595a2b3e161b48093d5a1f18135e5f3f0a293143592d410754462b025d,
      0x100000032180f5c63125a2b275855390335383811460f3a05442345465a4d51404b08543f0a41532964373208644f3d02254a2a086428063f3e5b25182e570d2359624935013252
    ]
  | 33 => #[
      0x1475d3c2c1424314001254e00435744411d4c61262459334c4b1e5e4c173b0b5d624255610b105512221714525a474d0a5300282f2b512d4b41463c5b25232a3d103f3f1f,
      0x100101e642c141d2b4236620d3d0432055826245c5b160f43140b5d3405294029594014275d213b384204142a56375826321a220715585b590823551e091356305126220860,
      0x1000030542825643b613c07280d3a0d3a500c2f01271e3e62240a44561e000e5b633145333432292618511a2f100636415a190e2b2e060d3d084f4a300c58233a020c59595a45,
      0x100000063620534063a3950353b223a06431232640f20414a200c154441411f4a572f424a1e4e07423a2d531826022305501e02192e143c0e1d0806263c221f5f03362d26150235
    ]
  | 34 => #[
      0x1111e531a4f3044220e404d01630c426211243e092d2f3f0a35440464346306265c4436545e3a023202590f0327225f53252842211326392a464c0064362835380d502b05,
      0x1004d2d1d1b051e1d3b3c2724565818294819150b323b224f554a57533c4e0c39394522222b5f252f5d393c261a04103e28332f2e272a4f0a12605742281919121353625353,
      0x1000026403c2c132e213d090663192a102e152b530c4b57290554351d194b641b325d42252c132906235c073334312338265d531604465502052b64004e4d286153121f643731,
      0x1000000592426120e42133c5f5250151f5e2c3c63032809140f4b144f0a29364e0b56542c1f2802131860220a1a0f2e3a0d413348190c5c04511308322a3829125d44203e395b31
    ]
  | 35 => #[
      0x11a3261035b583f26535857014e4927411a133f2b11612e45615a4b1a5c372809493b28602f21383e59005839031d14322c5f3a172a173d0d2d5f241f5322475d014d1044,
      0x100172b560c3745312c1f322d42185044361230624a01062f2052310c35432d623c0f2a632d06353d3b5d55291312073a47111911535445112952273809531d22150e424804,
      0x100003b3042523a5b56073632172e55115a5b11344a142e372c1f126035471a4f2e36161a3b420d4b222137540436140055355a3e345a0c0a17013e3607580f4a595b111b253b,
      0x10000005d3f2e0b1d40321c574b184147402b2b2e1637475e2b1a6461284e6455626457015b546345191c583f26552a60434053473d01005a0e490529074934240d3314220d0437
    ]
  | 36 => #[
      0x1062a4b3257082e55130120383605564d0e26202054124e5a2d111236403f0c08125c5624053f385f4b365b5e1c061a012b433553395c541d3d454d04124e1058171b2d2e,
      0x10009401d2e2a022960462641141f0521613435213f1839433a4d4a1e64184e63500b4d3a5332111b162d06220808131b3522364e2e024538253d0157145e1d3e381651623d,
      0x10000110256575435613a1d0639283b034d643b403d124b1f22011b0a484339333963064e4f204f281c514e511656190f2d221550373a076022444636171d423d2038205a5a4f,
      0x10000006417374e10552f4214002a1f0b2d0e510c0b082f2c381e55544156501010274423293c09642402152b1e413535560a3e391c10365063405f04510e0d33144252035f3b23
    ]
  | _ => #[]

private def localOpsRows : Array ℕ := #[
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363635373435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43454243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3b3a3c393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735353436333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3a393b38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240403f413e3f3d3e3c3d3b3c3a3b3939383a3738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333332343132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432323133302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x43444243414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302c2f312e302d2f2c2e2b2b2a2a29292828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191812171816171516141513141213111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000
]

private def localPickRows : Array ℕ := #[
  0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383637353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464645434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3b3c3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383735363433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3c3a3b39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434240413f3e3d3c3b393a383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353334322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353432332c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100, 0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100,
  0x4646464644434241403f3e3d3c3b3a39383736353433322c31302f2e2b2a292827262524232221201f1e1d1c1b1a191218171615141311100f0e0d0c0b0a09080706050403020100
]

private def block0 : Block where
  rowStart := 0
  rowCount := 108
  colStart := 0
  colCount := 100
  ops := 0x636a6269616860675f665e655d645c635b625a615960585f575d565e555c545b535a5259515850574f564e554d544c524b514a4f494e484d474c464b454a444943484247414640453f443e433d423c413b403a3f393e383d373c363b353a343933373236313430332f322e312d302c2f2b2e2a2d292c282b272a26292528242723262225212420231f221e211d201c1f1b1e1a1c191b1819171816171516141513141213111210110f100e0f0d0e0c0c0b0d0a0b090a080907080607050604010305020401030000
  pick := 0x6a696867666564636261605f5d5e5c5b5a59585756555452514f4e4d4c4b4a494847464544434241403f3e3d3c3b3a39373634333231302f2e2d2c2b2a292827262524232221201f1e1c1b191817161514131211100f0e0c0d0b0a090807060105040300
  tags := 0xff636261605f5e5d5c5b5a595856575554535251504f4e4dff4c4bff4a494847464544434241403f3e3d3c3b3a393837363534ff3332ff31302f2e2d2c2b2a292827262524232221201f1e1d1c1bff1a19ff1817161514131211100f0e0d0b0c0a0908070605030201ff0400

private def block1 : Block where
  rowStart := 108
  rowCount := 27
  colStart := 100
  colCount := 24
  ops := 0x171816171516141513141213111210110f100e0f0d0e0c0d0b0c0a0b090a080907080607050604010305020401030000
  pick := 0x1817161514131211100f0e0d0c0b0a090807060105040300
  tags := 0xffff17161514131211100f0e0d0c0b0a0908070605030201ff0400

private def block2 : Block where
  rowStart := 135
  rowCount := 27
  colStart := 124
  colCount := 24
  ops := 0x171816171516141513141213111210110f100e0f0d0e0c0d0b0c0a0b090a080907080607050604010305020401030000
  pick := 0x1817161514131211100f0e0d0c0b0a090807060105040300
  tags := 0xffff17161514131211100f0e0d0c0b0a0908070605030201ff0400

private def cert : Cert 24 37 43 4 where
  px t := xRows[t]?.getD 0
  py t := yRows[t]?.getD 0
  pz t := zRows[t]?.getD 0
  free k := freeRows[k]?.getD 0
  basis k l := (basisRows k)[l]?.getD 0
  localOps k := localOpsRows[k]?.getD 0
  localPick k := localPickRows[k]?.getD 0
  blocks := [block0, block1, block2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def localVerified : Verified (cert.localChecked) 37 := by
  let p := Verified.start (cert.localChecked)
  iterate 37 let p := p.step (len := 1) (by decide +kernel)
  exact p

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked0 : cert.blockSupport block0 = true ∧ cert.blockDetects block0 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block0
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked1 : cert.blockSupport block1 = true ∧ cert.blockDetects block1 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block1
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked2 : cert.blockSupport block2 = true ∧ cert.blockDetects block2 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block2
  decide +kernel
private lemma coupledVerified : ∀ B ∈ cert.blocks, cert.blockSupport B = true ∧ cert.blockDetects B := by
  intro B h
  simp only [cert, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact blockChecked0
  · exact blockChecked1
  · exact blockChecked2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem covered : ∀ i : Fin 148, cert.blocks.any (fun B => B.covers i) = true := by
  decide +kernel

private theorem holds : ∃ x : Fin 43 → Fin 3 → K, ∃ y : Fin 43 → Fin 24 → K,
    ∃ z : Fin 43 → Fin 37 → K, ∀ H : Fin 3 → Fin 24 → Fin 37 → K,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) → H = 0 :=
  cert.checked (by decide) (by decide) localVerified coupledVerified covered

end Case24x37

namespace Case16x20

private def xRows : Array ℕ := #[
  0x4f5d2b, 0x633360, 0x1c4f0d, 0x52a57,
  0x290638, 0x70c16, 0x366212, 0x590123,
  0x384a22, 0x48295f, 0x5a3631, 0x113d34,
  0x49263a, 0x3e4744, 0x2b1047, 0x130613,
  0x5e2e0e, 0x3f0c2c, 0x510f23, 0x1e1103,
  0x22623f, 0x5e430d, 0x530b2f, 0x42025b,
  0x2e0705, 0x533436
]

private def yRows : Array ℕ := #[
  0x3a5109231f62463b641b226354123a30, 0xc1c3e37235c44530f1d2a50605f4c3a, 0x3b2a40162207521635493c573b290304, 0x20341145503622060355561d4a3f4c16,
  0x5b105a221540055d3a02064c0f312345, 0x4b0d61061a3e252802464a22302c230a, 0x3126342b5e523a57344f2236443b0d24, 0x139543a4d3c2a0226540a22205f4c1c,
  0x643b26455c43615c07531215431c2a5b, 0x3b48004f54352d0a1959581b63320640, 0x7352b06221361385a200547513d2a04, 0x2c611e451c3b11520627634f2005103e,
  0x211364325e4a4a40125b24390e381546, 0x36115017641d4632222c18595c532316, 0x16122e0c063f4a3336402a56380e1500, 0x2f2e3f20272c3229385843340f335e5d,
  0x72460243256144d27633722500d0c3b, 0x115f3419363e1c375808092d611c3b2a, 0x284e07362809543f2a002044480b084c, 0x6015370d2735621f20394f2c0a552c52,
  0x3d2b4543412e3b22313f1d3b5b424f31, 0x3e155b6219411d371556503200465143, 0x3258330162386248090d120126133421, 0xc5b2c101b1b132f3e26294c37173d16,
  0x39091032065c2f161746112a44286241, 0x2837623e45361206313c5f4e11610664
]

private def zRows : Array ℕ := #[
  0x61f2a2a4a613e455861, 0x161512484b10321b525e, 0x50045e5c624c1b2c404c, 0x11121d524043100d250600000000000000000000,
  0x2f520e2a2b0e0f5c5f4b00000000000000000000, 0x626323a393d21365a4200000000000000000000
]

private def freeRows : Array ℕ := #[
  0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b,
  0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b,
  0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2a,
  0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b,
  0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b, 0x2f2e2d2c2b
]

private def basisRows : ℕ → Array ℕ
  | 0 => #[
      0x115534a1e03165a2b3a336330423a1c032a3908034958171929344a46475d1829235d251e3054011d2a4701,
      0x10009511056565a3f1c5d160a545a0602453b163811013d251106212c48052245584f0f1c491030485f2c0812,
      0x100004a57624c3f381e1e51600c594e403a1a1835303912261123501d5a2126325d505e63631a634e2a2b074e5b,
      0x100000064576027383f224c1a385e5f4c40605563175f161c481f0359541643111a272c201e301137013117330218,
      0x1000000003a4e1f050d3714464e520b011c515c0501514c3e4534045e5c5f53611837323e33081e006142413a030f3d
    ]
  | 1 => #[
      0x157503f57580a240653280e06254a365637592e382c21640630163329224442590158285c3246244f0c4332,
      0x10045470b493f483e443b200107452b634a5c133210475a150d4958481f114b3c44161829215d3d30410e611b,
      0x100003433520b1c0b3c10321454123559132922555416032c5931334b63164c3b0c5f174f1012500060314c322f,
      0x10000005e04103c5f026042525705035a03180f5d45370541170436530e024731473f34024c5a1b13343f501a074f,
      0x10000000005014e593e162e4c6105324f4a5c2c2e365a092d14370f2b26560e3a445a412d403100503a1b4a55422f2a
    ]
  | 2 => #[
      0x10657372b145162482d2b0c5f4a1454554d304b62084b4a5b55531634206050403f3918515745361e4e093a,
      0x10047283a18405c0730635d1f641f2f4a53240b3f1b44194721432b294c44405c370931055f56554a45285a39,
      0x1000049082b5223261c5c4a351b550042473d5b17510f4b5c1d0f315d4604005e3a0a5a2d3c2b24235225093325,
      0x100000047490a3e18255321540e1b37021a613217404c211d095f554a23213e092c012658154c002c155341166315,
      0x1000000003d0a2d0f2a2a2d4b234b0262054d393a63062e43401527261c1a555618060b244b2b0c32500f2761496417
    ]
  | 3 => #[
      0x11c07253e3234320c2f242905245d60043e085f21550a3d03162b580f074d56225f4d59312a3f47475a0c37,
      0x100634419413c091a4a4d244a284e5a3d202f05451342490a1c3b4d5f132044036061613249030d6160350d5f,
      0x100000c06194a0d3d512162394254074d025f030f0a4d1358250f0615433215330653474c4b29285b4b40350425,
      0x1000000055b0e024f1803424a09010e2e3f4e20253132051f2b513527130d2a3b582060131c363b0d3306601c353d,
      0x1000000004612560a0945185759643c322f3619116250591e4362271a1f513047283d4b33101e2607605f27491f1332
    ]
  | 4 => #[
      0x13a3a3a641b4639305612144f3f5b384d5132644846024b2f4011591845425f5315402555075223322a5642,
      0x1000354481f004d64243123571664071704225b3b441457085b1629584d2f4b600e0e373c3e46543f124f505b,
      0x1000026206137284b231c3738170b1c2f014745010034124a5c1e5c161559624f3661492d274b4d3a06220d241a,
      0x1000000180962533021184e2960374a295854630a4d402f4935204301400c393a055c5e03051a25285b5050216024,
      0x100000000425e5215233c5f303b570533323e440958112f63292e4641421a5a5d4a0f2452123448425051330c554c27
    ]
  | 5 => #[
      0x1153e03343541000157065c18231a16160d260b623f4e17590e534f2a2460591d0021101f24180f14063f2f,
      0x1004d02295d4b3b5a4c5c170c1250430d3a030e1640554d364126052f52275c5933063835571136621733442c,
      0x10000532c5c0c0010613d2b5d1e454e452c54320b084838155c450115492d56564d2e0651310c620b6215492546,
      0x10000003a385a5158180b465b0709032849351b034d61301f00315c235f48510a34111623202f48014b39011e185b,
      0x100000000282832285b590d495046005f2606155d4f1645281a285e53362f5851103d3e57240c4b5e5a5329535c6335
    ]
  | 6 => #[
      0x1636107535f08392d462d13101e1a09011107354f233033455e2058460526340e5d1e485407555a1c4b0519,
      0x100090b5b21122d3058410c0b1a432721573e505634562c2c0e5b4543261c393541110e4e4e5f07634b271a60,
      0x100003610200d4c4611466462545d5329431d4c14074c18400242055d2a4262581c59135a17294f465403584b3a,
      0x10000001f1535383b5a34041202171329274308335046571d160b1c2763421458391c23435515630d031f3c033d2b,
      0x100000000640c173034300407280a6147153a0956145b5060554c1c554950435d364d343028614f4a4d253c0a0a1128
    ]
  | 7 => #[
      0x12b210e57053b60230d22402a2c381f4c3a5d1d4312026404454d3113443b02355b004f33524b5209281509,
      0x1001017564c503e1321636462482e3c3b3528540a5d1d371e544f3a2f2f10385b240d2b095443256220316340,
      0x100003d2260140050022d06344034602e3d3f51482503222d1e1f5a11363e1d191e4f3b32030119372e03251a51,
      0x1000000111a2b2e1439210847223a5f290738025528220d2c343e5e1c5a133736143b314002084c2e4663340c571c,
      0x100000000002a2c371e26045336182e524353273e4c3b2a082209474f2d0608634c4061042c380b555d070806173c04
    ]
  | 8 => #[
      0x10c6048070e641e281a0d31001e63435b3a4a2f2c5d3f0d242d5a140006284a2038435e411e133522553836,
      0x1004160300235495745175c502f10503d4900480f3406625b5d0620384654101a375906132642111b52384055,
      0x1000052155c5604101d4f5c14013a410f36373a5f622631511217335d2a340d251f0b0c1a392b41231404582002,
      0x100000031404e18261d3348511e28361a054f382b47115528370b5c2611021f1301245c63315a19585864024b4a07,
      0x1000000005d164b55450614093d376239215040323f033c2b58605e612d460d052f10210a5452250a51010c533f422a
    ]
  | 9 => #[
      0x13941324f54143e1a0d34581e032821380921534b3f43642f4c54070347044a3a592e49614b4b2f2c02574d,
      0x1004a434909565e51051d425e172f234c3e0f452f3d130d623d4812214923363c571f0d020322595d3820065b,
      0x100001c29253a27312900144e613d624d350759522a1252475b42244926611e324c1f344c180b3450572f52044d,
      0x1000000072855475a13413462594d514d1520391238450517055c1f46406063325d542405151b5f2a4d3e0b481841,
      0x1000000001e1444565409504d4b585b0023132d052f432929431e632137003a0c360c37335c4b0210230a47592f2e07
    ]
  | 10 => #[
      0x1490e234719080a044420621f09214550433b5a4a0f25375b04582b05154d3c0b19235838145f3752532637,
      0x100382d04205556052515013230314d282d2b040f2e0355194832002c0b2f2d56043c104929392759411e3c27,
      0x10000085722421942061f5402334c5c571b643d281f1e1b1342201b325d09503d3f41325f195b3063095335012d,
      0x1000000401e3c1d3a364a001c1a5e43440e103955540224181b39245c235e5954644720204d240601471c542b5d23,
      0x1000000000f05075b4638220c4503313928090b3220632113545a395e0424265c1a155d53201a5d54352334402a3e42
    ]
  | 11 => #[
      0x137011217204c020e0124205c04380a114460250d3a224226621c4f3f490c1f264f5b2a56494f360d4d02,
      0x120001a5b602e58620a44395a1a122e1d5a08202d1d0f0b160a583018144c5237332d1422162f0352563d1c18,
      0x10063005b47530149240555405211632910105657564b5f134a5e373e07530e485a4f042b29536210541a201363,
      0x100003c002c475d5a552d0129264857004b451721572c413d143e0a194852623851164448252006444b4257000818,
      0x100000021002664335431344f26554018620e323845405a490d54345a5229005a1503362a1640151644231739271d31
    ]
  | 12 => #[
      0x122075e055e195e5e5914021e591a14274e45175518432f125b623532514d433e1c5e5d5d3d03203335240f,
      0x1004f632d4308095a2401171d090918391c5e44105c1d1c1b582d58640f0f285c0d58343c573a574e05482c2e,
      0x100003e3d2e4939265c1318572e0c1f3022261016041d372520001e000814124d176109162541590f0d2c4f2a0a,
      0x1000000304b630e580648512e022356165d2a09515e50462956485c5a20494c0036460f5c644829283a052d0c5154,
      0x1000000001e07001a5259640c59264b1a5b612d4f28560a3754362d2e3e11124a111b4b622c37545160194e07483107
    ]
  | 13 => #[
      0x10d36122a4b555b36415e635c4b0d3036322b0a0326243435583a1f642a50270e1f2c5943584e265a241d42,
      0x1000c311d28002e5f32320e39132012610f303321582c3b445f115b2e2f1a021e45223d00263d5e531d364201,
      0x100000c0c415d040c5f3d523c601e594033360c462c0e454b5e1d1f1b1625423c49061e0e4c3d0625294c1f4f29,
      0x10000004d0f0b2f24185257172a28511151545a475e211b082564320921110942092b0a4a073a4c2a27051154034b,
      0x1000000002d5e0c1729462551010017052563355f3a2051624463521e5344611f310b3e212947043137422f4f061e04
    ]
  | 14 => #[
      0x15d61086234000c3e4649581513112a3454571d0b475c2a265e1f305c4024532e4307004f484c503e24252c,
      0x1000c4b290e232d410a4c2b115b2e440045410b4f203b5d2f630538223e262b193963090a5b55033d1433295d,
      0x10000550f404b09325b3604381342303e5842271b3a5601100136554e010f4255140f2d2e5931253c43564e4455,
      0x1000000340c3f162b1745090d08552a300b565c443a105e20114232631505535b355d4c1e015230080517105f5a4a,
      0x100000000222c563e5617264f5f620318112f3302011d5b0e1a2d2a003425333a2434071c385c5b1d5a5e1738492752
    ]
  | 15 => #[
      0x13b57271e5361473828343c410f2b1523371a515336323d484c6248164b0d04490e2b3f5256342001252262,
      0x1001e175e4f44155f6119126039346016403446514f1f04525357390c533a4c08111c18080d57640c0f064141,
      0x100002b1c495a30045958104f2f43455e0c235811182919210b3c59171e202a413c4a5e392f0e4d3c430a192402,
      0x10000000f4012140c514351381e190a2d0712171738194b4553501c0d074e3216235a0e640e06341e1f1e3b09053e,
      0x1000000003f435d61134554111b5c5863123b053426641b22334a64293a52435a5a5d193a1a1d2a4922630c573d0f2d
    ]
  | 16 => #[
      0x1493b53364312303a534426272a522d29161a490a2f5f22494800512d4030534b3a0953172d4847142b221b,
      0x100171b193b03253b311e23072043030e06455a3a49464011134b241d44361305265f1c3c471803351b565e02,
      0x10000143f0e085215344e0012365833110d58163d441c2f204f510e26045614180f565262000d021c372f370e56,
      0x10000002929102014123701272c1311280143070b1e0b4c3c31110e0f41154a2328364e063b2c1a5732330540615c,
      0x100000000070115564f165b4a215954292324363e4e103c5f02385124021a114b571a27382b552505451d033f2e180f
    ]
  | 17 => #[
      0x13b365c2e0a3f162b371f0f1802103524232b1f17226322100e4a59151b0e3b0e2e5a473d52204a1355021e,
      0x1002036625561182e050a5c0544225f170650421e1f3264024c2216180937145b510f2f032a26151e50520055,
      0x100002062164f3b0b194d2e50281d471b6160491d0d2b5d060a054f122e26642c2f5448282b0615283321093716,
      0x1000000161f413a472141031e1e3e061c074e271c4f5d1d4a0f232a4c321251072c2b485e131121091d2a3c613143,
      0x10000000050352e3c19070a364524342a3e02474c303c170c4842322c3223375f1d1b641038223d15500b6035175f55
    ]
  | 18 => #[
      0x147570d1c4b23091d141727373e5e03241d353743301960472860003f3c032a0e391b382d5043410f344950,
      0x100155a4c3131223f193359272d2e62111c3a522d071421506108082f18263b3359104a3519053f2d1045211f,
      0x100002e63211b350b5012101223063b571a093e1b31152e63015659082e5412153d192b2d465d1924023c484f3a,
      0x1000000485109071c0e171d225d03172413272a56212205453a3637392c03130e4029533e3d054a490c5b5e605c57,
      0x1000000000f3d44604e0418380b48513e120f2c59431a54051e511e23271f3c4b32080a2234434b604b534911046423
    ]
  | 19 => #[
      0x136086118270b3d2845602a21245d176006235a0d05204b0c4e4a350f634f2634205c2317354f4c25500136,
      0x100055c3c5726515e1601305e2c431d453e5762600b5b4d4e4f472016143a0403133f06442c2f2120493b0c50,
      0x100005f5e302d5f6405532d4b575d0850082f6134405358110511350e634f16081603310b643864525a32182e54,
      0x1000000405d42384f1d532f1f36395826212c0b42334a5900272c11470262282c0f1405615e630d125f63063e1535,
      0x10000000021635c1d440f0a0f405f15171b3439330c10072c0522052a3f055e1c312a510e06405421425f28100d6363
    ]
  | _ => #[]

private def localOpsRows : Array ℕ := #[
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2b2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262424232522232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a2829272826272526242523242223211b20221f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e201d1f1c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x2a2b292a28292728262725262425232422232122201b1f211e1f1d201c1e1b1d1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000
]

private def localPickRows : Array ℕ := #[
  0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2b2d2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2d2d2d2d2d2b2a29282726242523221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a292827262524231b2221201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b21201f1e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x2d2d2d2d2d2b2a29282726252423221b211f201e1d1a191817161514131211100f0e0d0c0b0a09080706050403020100
]

private def block0 : Block where
  rowStart := 0
  rowCount := 57
  colStart := 0
  colCount := 50
  ops := 0x313630352f342e332d322c312b302a2f292e282d272c262a252b242923272226212420231f221e211d201c1f1b1e1a1d191c181b171a16191518141713161214111310110f100e0f0d0e0c0d0b0c0a0b090a080907080607050104050306020401030000
  pick := 0x363534333231302f2e2d2c2a2b29272624232221201f1e1d1c1b1a19181716141311100f0e0d0c0b0a090807010506040300
  tags := 0xffff31302f2e2d2c2b2a292827252624ff2322ff21201f1e1d1c1b1a19181716151413ff1211ff100f0e0d0c0b0a0908070603040201ff0500

private def block1 : Block where
  rowStart := 57
  rowCount := 57
  colStart := 50
  colCount := 50
  ops := 0x313630352f342e332d322c312b302a2f292e282d272c262b252a242723292226212420231f221e211d201c1f1b1e1a1d191c181b171a16181519141713141216111310110f100e0f0d0e0c0d0b0c0a0b090a080907080607050104060305020401030000
  pick := 0x363534333231302f2e2d2c2b2a27292624232221201f1e1d1c1b1a18191714161311100f0e0d0c0b0a090807010605040300
  tags := 0xffff31302f2e2d2c2b2a292827262523ff2422ff21201f1e1d1c1b1a19181715161412ff1311ff100f0e0d0c0b0a0908070604030201ff0500

private def cert : Cert 16 20 26 5 where
  px t := xRows[t]?.getD 0
  py t := yRows[t]?.getD 0
  pz t := zRows[t]?.getD 0
  free k := freeRows[k]?.getD 0
  basis k l := (basisRows k)[l]?.getD 0
  localOps k := localOpsRows[k]?.getD 0
  localPick k := localPickRows[k]?.getD 0
  blocks := [block0, block1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def localVerified : Verified (cert.localChecked) 20 := by
  let p := Verified.start (cert.localChecked)
  iterate 20 let p := p.step (len := 1) (by decide +kernel)
  exact p

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked0 : cert.blockSupport block0 = true ∧ cert.blockDetects block0 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block0
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked1 : cert.blockSupport block1 = true ∧ cert.blockDetects block1 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block1
  decide +kernel
private lemma coupledVerified : ∀ B ∈ cert.blocks, cert.blockSupport B = true ∧ cert.blockDetects B := by
  intro B h
  simp only [cert, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact blockChecked0
  · exact blockChecked1

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem covered : ∀ i : Fin 100, cert.blocks.any (fun B => B.covers i) = true := by
  decide +kernel

private theorem holds : ∃ x : Fin 26 → Fin 3 → K, ∃ y : Fin 26 → Fin 16 → K,
    ∃ z : Fin 26 → Fin 20 → K, ∀ H : Fin 3 → Fin 16 → Fin 20 → K,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) → H = 0 :=
  cert.checked (by decide) (by decide) localVerified coupledVerified covered

end Case16x20

namespace Case23x33

private def xRows : Array ℕ := #[
  0x39522e, 0x123a44, 0x1e6246, 0xb1d63,
  0x45539, 0x353f34, 0x361f28, 0x1c1335,
  0x2f560e, 0x292549, 0x351326, 0x2c6235,
  0x4e1557, 0x82f60, 0x5c1a17, 0x1a610e,
  0x5f483e, 0x3a4f40, 0x14154d, 0xa1250,
  0x3e1f02, 0x572358, 0x112c20, 0x432727,
  0x601540, 0x4e3e0d, 0x45314c, 0x242900,
  0x115f00, 0x2c5547, 0x5b2111, 0x504554,
  0x1f3726, 0x1d0450, 0x382a28, 0x3e402c,
  0x323b4b, 0x5f2158, 0x53081c, 0x101b13
]

private def yRows : Array ℕ := #[
  0x3f2a18456049470a0a2d3762115150084e4e0a28475a49, 0x342c4d645d4c591553080b3a593104050c0d264b451b1f, 0x220e2f160264551611535c593003464a10404627032f27, 0x14410f221d1e3841230b503f112a5c4b34581c1a363410,
  0x3d3712543c5f03410e06034635475b2b2a36320c20380f, 0x44232a643c51004647394d612a2a2c415f446100003849, 0x244727031f5e4e35462e341835443f0b1e12314d361712, 0x2247305e3408292f0b1c4d0c1925581c475c202e120d17,
  0x50522b632d37090c413a031d5616175a432808644c4a2a, 0xa302e5762205945380d0b431d1a2944452e4059144938, 0x623234861570d062b175d543f032a3c2e420b214c4a3a, 0x21e5c63023e0c27555f075f2e47035c3c0f11593a241e,
  0x444058412d5113395c43000c093f07605762305c2f4f0d, 0x3845585f551642031727090026295c1d2e290f3c011035, 0x4a6250360b315d1a1e22451c60231b3c3f4f234248421f, 0x1d531f1a5d3b42351519462d300c5c0c5d3b500a322a15,
  0x442f362b1262064e1955233f21283744100a2863360c5a, 0x3141035a4e40494b132605194d402e61620b12561c5807, 0xd4b504e61530d58631152284e573d361a303f35221231, 0x26501d571c446340466400271a0a1c484a3f5348213b26,
  0x4807430f53032d441654155a1f130705175c0d37224e29, 0x46443e0c173414185d5c0621373b110b543814534e3c16, 0x3e101e2f645a2628234f035c2f4a3246140d235f553b24, 0x610308644100550a19073512133029151915574a093b28,
  0x1724330a2c10053b6212350919191b27572a5f4c644e37, 0x140c2543292a55502463614c4d4c24242d313f5f384105, 0x31261050441b4957245961570016102564053e1f025647, 0x6210082d401b143d35245a14274d5d51214c042f08301b,
  0x1e4d5660155e261b084558600657255b175e014e355048, 0x374d154d1f1e071b1f55345e411e16321b165841541e12, 0x38146338644a560d4d2906004524355c64572462303531, 0x39500b00531d4239515d3e494a242f3653002b26360352,
  0x3b0146351d170b15200a1f4d603b4838334d2106205b42, 0x3e5c091818205941434d4c4119184523084d5d261e4545, 0x3c345842523540211d1e0d261b3e16355222301a0d471e, 0x4a1c1d07354b17325d1c391a1132295d3a1735463a2e51,
  0x3a0e2b2e54252f64162608003646195f4b1763102b554e, 0x161084d19262d4932401e08290d2e6136571d060e2954, 0x3f0f58534f5f5c312f17432527051c632b122c633c4f37, 0x352a1439220e533d002f6417314c3e4520362447005f02
]

private def zRows : Array ℕ := #[
  0x2216093948380a5e3d17513b4827434d525d0a, 0x364e26093f015d150e093e3e00206033095557, 0x4b600342194b2f235e0f3e011d44534233555d, 0x331c2c4b566205631229473440482a4647224c,
  0x2862062e1b022800343304163b3300000000000000000000000000000000000000, 0x4132042001252d511c3f0b334d1100000000000000000000000000000000000000, 0x241a48200e32585b01564c3a005a00000000000000000000000000000000000000
]

private def freeRows : Array ℕ := #[
  0x4443424140, 0x4443424140, 0x4443424140, 0x4443424140,
  0x4443424140, 0x4443424140, 0x4443424140, 0x4443424140,
  0x4443424140, 0x4443424140, 0x4443424140, 0x4443424140,
  0x4443424140, 0x4443424140, 0x4443424140, 0x4443424140,
  0x4443424140, 0x4443424140, 0x4443424140, 0x4443424140,
  0x4443424140, 0x4443424140, 0x4443424140, 0x4443424140,
  0x4443424140, 0x4443424140, 0x4443424140, 0x4443424140,
  0x4443424140, 0x4443424140, 0x4443424140, 0x4443424140,
  0x4443424140
]

private def basisRows : ℕ → Array ℕ
  | 0 => #[
      0x112501221083e010d074a4d5c35284d175d261d1b061b476110601d544a565864215a20062815554b5e01582a584863305c0f10184c28305b1709282e2d0b573e,
      0x1001a4f51331a5058373724551f3b23200e3a584411290540472b59464d4b42421706292c1760104e09074812550e2c343821195e391c0e105e113d21262e323913,
      0x100000a18080a242a534c0e464c2711494a0d3724270807411509203f293147320d51102e55183c0252156447381c332e3717474d5c13150a4738274f0d634c63022d,
      0x100000059565d0f1a2101141317504455290e1f456047205311042c295209052a5f3a40614f5838393410194b5d014c121c376123335f052657315f5561152b46432718,
      0x10000000020593038313124281b2c355f16032b1806584a055b215d08014f0f2d1b3b3b1f1e5659372038254d335d231f1d2d5b3932285e453d4e365e5f2a183c5f3a0918
    ]
  | 1 => #[
      0x10a07361c4f5d62332939045128582047541c014a59630a135c49433652174b271e2d015d15093828480e1a22490c615945512533644d2d5d11311427464f0932,
      0x1001813381841103a5442043c584605031218386047382347441e1e61561a56484324462a4846482f0f591f554d3b550108130337212a35415d431e1b2512474325,
      0x100005502054518274c614c233a32245b2f3321005d1646361a1e423d48592a434c493d57593749224926365a052c313d2c3e0c365d28623d510a386200500f312d31,
      0x100000035610b0b0b5b0b1d2d192104543e3e0d551f000844245c3001245d02115c44340d480724503c5f5f0300552b644c3115056022035244120c105b36344b462d0d,
      0x1000000003f5c5e2c5d1309434a5d0f5f365e2f3d48100b1457195e2921554440362b4e550330102301005605121a4e062f03556342430129385b003841532a012c3e2d16
    ]
  | 2 => #[
      0x1513815440a0b250112645e0126513f075e12583b00514032074b030e0962505b5554272951422b005a634f001c56362f583b5000620340452f140a33163a0319,
      0x10009620349031a203a42171a2e63115450090f5649412d0951263b1c4e204137450e5f42551158075e5d15130a3430351a145e3661361c503c1d57375d3f503764,
      0x100005d63376043455f0232580757464617240d3c321f260c54413d64013c0f5c352230584b28473b553b081f6252402c641c18462e24464b064a60020f0c62523b29,
      0x10000002b24221f2a58100d5d4b420e10361440051e08400d304a531c230534605445511b624826284c4a551a095602363a015117175b1b422d1153644b5a5e0c2d3414,
      0x100000000282c1540403b034c0b3c310a4a0f502b5a36553c620c642e1b0c1f122f56071955142c544b0619625d611155403e1f35375553213f18120e34264604293e2028
    ]
  | 3 => #[
      0x136050146382a0b57381306515524374150343f5415361556550a64310b2a32302e28544920070957263706344c071d3064113b250d2a5f0e07620b380054231d,
      0x100604f39023b630c39433a1b3e5429450953625412023157271a273529122f0944202861073563034046063b1d0964213647160a305b285c4c48510855625d1527,
      0x10000210d050462051636523b3303111a0b0520103b1e20510c3f0e1564425431511a0437403418203d0e37621f0f0d4955161d3a52544a07141d44565a5746034c1b,
      0x1000000612a5029451a0745590d050a3a18101f0b0e2454091b1f233b443a52624e502604125019172439180a113e5026601f1a0c060331084b514f2403190b04583714,
      0x100000000050940151c1653175c294f19070c615462643e5746083b59524a09064f4716095c5f4c0d42552529212e64050f62054d0b2c2704485c515f5f4e190d31274945
    ]
  | 4 => #[
      0x161544834053b63431d224f1a4948595a17535c052f13041c2b24135342125102644d262e570c152208285a262711115d150707401e60391f473e2d1e444a3617,
      0x100593c24545519083f383059051b0563365d2c3a14405b23131f1c1c241b2929551b3556031f13065c5f22392944185d5627190d1460004244633d545130434c62,
      0x100005240560d5e3155233414385c372a5e5614435f363651052e133725395a59525d17142b0c621f2c5c585e3f082c5a3736623462243a381a150739133c22013314,
      0x10000003b0c0f5b5103370f5c4e5b584704221d603b56483a530436252357363f3c5b50594305324f501c3d01211d22504832060760343c4b0510272762195b4b143c05,
      0x100000000232162063c575b4a26184052234b2d400a64434e200a423427315b30285d0a334f1318170b4645415d285b474f4d15632560594c02312801363f040c622d0e0c
    ]
  | 5 => #[
      0x140193f5a02592413413944573b0f06060f1a521b23092d5e360f213f042d151a4a1f3d3148641028125b4e2d1a3d132f49502c36461d4f1d4214205220190c4c,
      0x10010492f523e145307230c62365d0628552c1e4935543a2419460e16561021363a1a5f5d352722202d5c41610714034402075459453a4d6264372c2b45363f1719,
      0x1000061432c214c304e4e1b33194f34162663473a11111e4e3d5c49402e023552570f1409304c3b2d275b585e5e5539403058212119113e3620551207582c210f424f,
      0x100000029220b56260f5a26571737160715044c001f0625193203252207485a460e41555f183e31401a424334335e3d154c3d403a1f3e414601164f2d1355042e400e14,
      0x1000000003762514f3d47413e61544f26204f3b24526034173d15515e1b3e1c125d1f41265c582b334f50055b5d462c401b20225359275553473e5e242c105e122b210e4b
    ]
  | 6 => #[
      0x121124b494c19203d2722151240033f3b43231e390a26504f21494e313e3d050d14630f432e3d3e2907021844104917594d2b456408583d5036072e1f342c3442,
      0x100352e134c5621300c592334401345420c063f4f4c1d35384833423e163126391c1d572a60083a420c550c204c3362090c04105415201c2d364d4e06254945175e,
      0x10000601c0211173b64333923281553441a41351225025f49204a4a5a384d016027035145200d3a581a0d2c5a364a34380a154a46210d213c642c5c3f2a281c542053,
      0x1000000404d02042e18615551342c23100f5e5b4f054457253b1120135e315f370b060c4a305a37112c3b1a00123c5a4e370a00512d594f3c16301d4155093c29293745,
      0x100000000013b252112404c2e050c54510c4c30251d620e212c2b170857362c502d3e4c315c4e2a5810621c285b08534d320f300c5a582d3a10514f400d323957245f2e20
    ]
  | 7 => #[
      0x141130313301a114a0626554a415236621328630d244c5f4d4e1453154a494c3e432c3f60332b2b4e4460535a595f143f4d191e0f5330073743421107261e3f19,
      0x1003e5107472641083f5a3e2e0a00135d0c0c085c2360640b354b5522443157081207083f3f313d5a2f3c1c2526394e223a1711073325522f141e6006291e1e4a14,
      0x10000193e322e5b3b626124431e300515372b41135d22231f521f172a3a16353925242039310a083c19222751552e1b03323c3236420741060a4d3b64460727604010,
      0x10000004e0357575b21060559202c575c40080332352a2a590c49163b2b151b47442c4f112a31115c31365a45040d471e1f3217204e1c141636274e612f0c632b3d455e,
      0x1000000004232532f402a3a0b5702492f61503d596247395f361c593a500d11353150593d1a4d64522e2a03332b0056224647202c160b342e0f454d535c43441b3033325a
    ]
  | 8 => #[
      0x1304a110d0a2201365f19244a386203524e525e3504490a531d140b611c0509215634305222233152332b403e471d244057625c5902340501070549610d491c03,
      0x100213d27620d4d5b60093f2e1016272f581313395e571a3a42030a5936255c06641d0c475d113c601759192b564b5b6157595b070c3c100c242e2c212e3a60212e,
      0x100002b0f242206512b3e443e62015d431d5314321b435800634c19171e4e58153a5c6348142e001c514e3a414f1a0046023f0c13312e08381d235053042a0c270235,
      0x10000003314040b020d4d57143d15041d2a2d0a5746566444340f3f301d3f432209005f484a3457430e600b00140a2c6351372a612d1d00532f0d6010644427011a4244,
      0x1000000003d05374953042500115f4b5d093b543922234416604929124243245f3e46052e4b51345f5b5d090e2013264a4750435a112e36353b1b563225615657634e4a19
    ]
  | 9 => #[
      0x146610e2e0f2d510c1b243c1752302b3942120a4259492a44605f5a6337310e3c162f13011e63043f4e06500d404b0c141b2a3b34030007594342182d640d200e,
      0x1005c530a125b25440c174751163f432c615643135e3d316031113159291754445553021a452835202a0b48104d3b62422b533d4863175d2d5b605144440116425b,
      0x100003d5c6260542b1b351c5a060b081c26535c4e28004348221a5e3c2d512a4e4613120d2d6019261c084218005a1751545d1c510a56260f0c452c5a34384d5a0156,
      0x10000000f3b24384f041b313f57250a44195d460742042a523e3f54106216080f1a122521585b341a3b09555e3f4b1d113a32274a4b00571b1b4546255818592911245b,
      0x100000000363f3936270f3716350c381d0b6053184b1b573d1443131c000e35620d394c196430180e13591b4655014d0c14485043135f52441a0a595c1e551f19423c2816
    ]
  | 10 => #[
      0x13f4f28260d085233015f0c1a52462f0f5e14102c4109574e3634483059541b4f3752552e4c340009625d4f122e580e09530c1330231b5c2a165e364d2c035538,
      0x1003f2525305b6252605131595b140e592c1f2f4b471c142a3d0260020a0435033d16412659333b0815230d0f574750494314315e3a0030101338500a303b191a02,
      0x100004c4f2e12253f41162b435b360a305d30210945170b461255255b5c28555a5d341b03635806085d0136102719425c03445f63303d4545170a2f203b2f37366160,
      0x1000000575b041024523e5b072c1b17515e20113263200c031e07635b0b20322c183e4f0927325119350e3352554b31562f4f0342443f373d44494b6114064d5b392364,
      0x100000000195f3d523315233e362213371f1c5c3455152f60242c14493205315e35041e304648010f1f473f05570735534f5b135f28022c08053a075d593d1d515e5a415c
    ]
  | 11 => #[
      0x13d07523c3e145a013a185c38533a4e3f486013115342321017090b545e1604050449444f26341842292b51273b02614216303c5412444c2f2c0530372b1f1810,
      0x1001f2a1735351c462837145657382930392441374d3e50084f2e503b041e542d0c411b31275123056426423422263222174b2f521c0039101d3653331656213435,
      0x100003f14085221344a305d54033800374e1c64551450324b31511d55406410592958344b2f510f2a1202331860025a4f3b062a58180d4d49046311004d3c1f36143c,
      0x1000000070958111808493d2111010923523416632b2e17331a3a331a205a1c3c623008451b050511054c0f43230a290b09275f2d1f600c415f371a235a614814072147,
      0x10000000010365848531a2336234a1d4d142f59342a494f39392f02454051482b5e2a63530b2c43272039565421391c1c103f5460170b192700251d2c0712126411610858
    ]
  | 12 => #[
      0x1391c2c440c604f4908562914212b163d524c57215546383c4b3e3150474a3512060a38582d0863082150644d04031210404639394b4b560c1b50554530052404,
      0x10033531f302f04534e63605b40051113242d0b4a5958194f50143c4e2e0d062936153c3c2d3e3c2414370a531f07441d4a03436431353829535c39101d42431532,
      0x10000553e1801435e261e3f231e43323746205a52101f4f345212225116542b393a2d4a133445155f060d081861584e160a4f2e35344c5851410349042b474e2b3424,
      0x100000054444317533134334f005145122a1a1d1229363b2d181f4d07273521532f362f3047312f2156365d12513a1124611c0723552b2c325b55483c5a4d1f2b372d27,
      0x1000000000721490456541f092e5c0a370b46403a5a52225f190461574f1c26353b102d152139353d1b021b1b1b475c58065f12155824200126605d1521123b4d4727490e
    ]
  | 13 => #[
      0x11a3e4133023562050b443f4a2f3835071540374d564a24571a2a001d4a261c1f075555173f2f5437210c253d1d250b510e155e210931060d0b4531603e0d5631,
      0x1000e442b5a563163173c4403110114264a381907181912235f604512184901031b5064184e3952013f0b5640215a1a4352475b28625741434938473053402f6002,
      0x10000492b30026356083848641f1c5c2f3a2a2a27184355501f1348352b1b4b40034c21314e1a396349042a402c212d31354f4640594b45253e2e56471c054a061821,
      0x10000005b3d1f63382f091706095859431f2a1a5f452809385e101f5d2122241c40630a47112d0921453824084942520f0921534d4a18600a122b6026140a4d1d3f2e18,
      0x1000000000d53455740310c3534131017470c165851422d081658275651621b085529340e60093f4b1f003c4e273d3719640301423e5a101d2908212c5a1733300f124b30
    ]
  | 14 => #[
      0x107502e242d041e025019410d5e590d385456404e552d002736040732160a49641a411c4710142c1d2e371a3e0f615601355e05191232324d1f5c1257163c2c08,
      0x100545c2a51135d3736254502090159000e1a345d0b2a481930120f4f2756312d112a4c420740261b37521f470e142a542a2727261b20011a293357200250363137,
      0x100005f1d612b23454d4f12284c645c5d534053361d0d5f122b4063363240311f5f14233a5e02045d10280a4d265f06304f12220d104d275602143445034302561217,
      0x1000000570447645b0c581229251f144a5b5305583b19130929415b1d18233d19611b43420c495c3f4e0023182a24035159133d1b535e5f11265e4c524f043d62511e4b,
      0x100000000542c5f374914242915082d4847186223440c27213e3553371316213e490a23001024334e1339225b53090b58555f1342415e634f5f10110722202d2d1f065f2f
    ]
  | 15 => #[
      0x114463a020d52412d28334758254e4703115f0734284f4a6041220e3f17385b452008645e000b3e5a48025762254d3004033a420d361d20013a6058561e29174b,
      0x100421e2e091446586348143d4f384b1e384d5324053819065d1d0d19633f1a3834624208475c1d5f58064458103f2d05444d4d145a2e3f0b3f15484b5944350c40,
      0x100000a1b092a24070548433807546334090c3d495b2f55273f0a561c00090d5b0e13481e480623364638421a640828122a3d311750223c1d53200a515c002a292f2a,
      0x10000003718614a3a4e165f2162461c49134e11520c04032531293f1c643908502f1927590a41612b1e0049191e64190e37593224340a50584c161f2e52164e08375539,
      0x1000000004e33440e04550c6211314f53065730510c3d060731180248231e1e061c2051575d4d54345615000c4c48020e4f0f144a296234513b483333222b2f415a420a60
    ]
  | 16 => #[
      0x15a4d3f414e3b54591a2a3f2a130e0b153e3b3447101259464d4e0c45021336421b3944572d0e17371360640e29013d060a333d313d564f5a5058500b3f2f5c1a,
      0x1005f1139424a04232b63365711624c1c0e495a10630463073f0e445625051f3453505a4819645a10544f0e4a36232c181f0801583f0d2325552c060002164a041f,
      0x10000281708533a075a2d1c4406263a2f42380a083502034a3a12243a2b1d526017460d24250155492b2a453b1b345a4c615e4314631a08143763324e18484e3f4c40,
      0x1000000206221322e035e0a4320232c195f2d544e4761251941081a26464b150c530a1f0c1d1b4524444a2b002f065513070c183e16372d1e304e19570c070d482e0d3b,
      0x100000000105c5f2d511720035a2431361f1a52385229314a163a4d3a3e11596130553d324d1c0a473e5e1b535d435a5f4c503a4d0902133633325e5a533102195b315e0a
    ]
  | 17 => #[
      0x15451616006015161462d17384f354b3a0939422829354f44480d574440171205455e020c2233604b0d1d275d220117055742646456364a4102202b0b130c0562,
      0x1002f23251f2a5e5b0d222b2b19311b452b15576048233a1b57312e0b362a3b5546241f5d140d213d08272132484f2c521711531f055331452e4f0336515e533204,
      0x10000434f375d501548300438123446400c2703013d0b24376055083403406427231c25356230595c4f072a3e59022921131d1c2b00452e4f0603183849012e240617,
      0x10000005249585b500a305e531b080502030605146435643d111b5c273e3c49462e07150a5c07054c5433492122183e092c34170b24520f43222114253d1660370d3058,
      0x1000000000d5209264c342111371e1634582f394d033018094a075a4f5437330c6238244c30141f50435b3e282f3d52394b0c1c18243e0b382b260b54454a4a0c443e4714
    ]
  | 18 => #[
      0x154391d2d1e394119473d2a14352a45231a0d3b0d64034a4e0215405c331843231a38363d6253312b3c2718255b4a0c18482b371d5c325e5254051a2d43330d61,
      0x1003762432058444c5a055d2922222550296461035e4b2b3c30600b5a050a320c19273c62633e38104b375b39350902471f24611739412305633548232b52414531,
      0x1000035505e5610245b0c5c143f3b3452141764500f1f4c361f25233b5a503a01103f14465913602204644833410016410533322910051618233326055155265a3560,
      0x100000036085059425f2d0603625938554052432c142e2c091a323f605d190c6145232628023b182f573146290f4947304525391a4b0f2a3c173d5311344b410e2c2752,
      0x100000000214457005b220f003a1d011b63221104274a161e592d643a1c0a161d1d0c1a5402020447395b1c4f1c4f012834253562385f6164173004440b1a1f4a620b5902
    ]
  | 19 => #[
      0x12b252a2a08504846044c290f5c4e62384f3423141c4b37223a3f004d11515d1430071a020b22553d4f1e2e18152628004a1441132e59600a400f543d47252536,
      0x100052f4d1a115f410249552c59083053215762181e231f580f4a2c1c0306522d082a0b23422636091f3023451e033d6151542e4e3c524e20262852462951094453,
      0x1000012083b34372010611c022f08075a260c4b055e0135273f483f5f06444a2e2f4451341f630d5b3d07615f495e13361b352f4e2e2d17303e505b285d36303a5517,
      0x10000004f0d470e2352323b3f012842255259225864413d2e343a2546621a3b2b353133551a033d332e050c0e6348193b5d02470c353017321610064b2211014d533932,
      0x100000000404a00633f3d2233520e223925556256184a0b14124b551364592c05560f0328352a4c5534194c0a353a2e01152c422c21385c15056306043931343d143a142f
    ]
  | 20 => #[
      0x14c1759421a3a55284f612f1d0d1f4b50555619292725013c2a4e6022144a4f375911452032252e5e5843153453042f324801510d380a52072f010a525127310a,
      0x100222b14455b0f3b4a4335234c4b271e40243d1b475d563c610b0c2c40102e495d0b0a1948621d5d0a43243d173250123e0207195f543b433749225e64553b2a32,
      0x100005d1129335f625c3044065f5a100a514741132f56242806533842394b1f4e3139555a112324362c410d1d5111570816131d0a54435019593e031b1629562e3a44,
      0x1000000520e090f485321010a00151200183a06395c59291b263b0b5e4f2643343d535f28464d5e52503c4a11555b24112d411c3e390c37012e565752103a055d600f42,
      0x1000000005c2829415e25216129625a4227455c64003d0c2251152a03396018335b57220e333e3106170659291c564f071c3851304525531202011b3c57490b50550f1563
    ]
  | 21 => #[
      0x14f3d5f341b20432e63363329214c173d123e310d25353e5c3f2622094a1357230a3f0c0640523216363e2335411a0f220014223850062a3e251b23055f640120,
      0x100531b040e071235405b17551e0d311a44555b4e27462b051404044137454225060b0f1a60594c090c1a080402251d5105165a180b4a363a430b3d3a2f1d342249,
      0x100002e2b093709184f065a3a2a54441d400f415f1e524630540f142b0316054f4b1b6232615752512b2407490b20243f355d4b0b222a5109452e235d3c4957353a02,
      0x1000000481c014e5f4e5f45504b1030592c5503134b230a380e5724374f47004a2f1e14570b56082b5d3d1f3501582a3d284230402d161620165c443b28320e133c3f5d,
      0x10000000032384c27070f27182c044f0d16324b352d2f55125c02522d552544382a102e27305913595509625960124045340b2c340a09321b47620b37264c2d4a3c621c44
    ]
  | 22 => #[
      0x12435611b00264903562d5718523c192e2b41283d5a243564582c2e0c170a16345c433c2a41021b211f2e373501383a381e60220527421c500a1f06051947111b,
      0x100623113430f276219565710373a1a540b34113c4c014a640d1206130346462d343a6140623b074d204c452f57410e32421d4a0a2c3c1d1c236245441948182a4f,
      0x10000241c3b61484f363442392e5522261c0957072c32324f12484954632c012113625950165d4e2f2e52375b076205332e0b34444e040816590224364b2b484a0245,
      0x10000002e06340837461c452e584e3f2a530b601b0d403e5e56361309131c2160490b3c3758060b200854534c0d1f62083452101621634d0b410d43085e202351565312,
      0x1000000003219262230182a1f0559045a4b285c0c150b363a221c5f151b48603d0c0b3722192d0d062f2537511b2a611d0c540e4f1a215061201f5049251d4b354d134611
    ]
  | 23 => #[
      0x12d623a2a17115517552449081e062461231615041a4d464523435e30614e03462c2100234d5729513050614b18324f0919625618161e1e2229331e255c554f43,
      0x1005e22003d363e08225f1e503e4c2d3f544116374452474e062d0c4342610c543a574f1901524b1f281b2e211331173f605952334727391e4f1b2a1d420b325458,
      0x10000305d615f5a564c1e3e353953223a3c4e21360e3d2b4243190e15604604431d4c10302e10372c4e313157284d23224f24045d180e40245c5219101825565b4944,
      0x10000003a42502a635b1a1862320e3b3b3b520539264f360e3e25533a58332e5e2843041642180431170e4a0a1642572740095512281113325628136357063e14516405,
      0x1000000005343230e2b374a450b142d2650225c5a424b0457144b093b0a2e37114f45583650480e5060202a36290f0e511a5c03330d095d39180b36624c011a2d64345947
    ]
  | 24 => #[
      0x128124b03341e1d1e075f445d093e014039095e4c561a0a4144411e010a45242b102c23144546075143435f39530b613a5f2164124400121d36513e455627292d,
      0x1003000361a5a5441641814164e05121b470c00600b1850433f230e0f455f126410004313525c49235e4413271e3008204558051b121a4c55474c215f584c0d3155,
      0x10000293f566152025a2f3e23525a5c43414507364d623c5f4a501950192d523b030b452b4c49210952440c4748172b2a593f480c093141092f3b393d1d4328641823,
      0x100000022345d041a18094d37565e08081c254505635e105e593840271a4e175227603b40353857461b5e292043454356461d615f290f100a374334013a1560360e452b,
      0x100000000645b050f040513116343625b645e354b170f593b5902333b2405312141600d3e574413580751260a552263563559323c18400a6329101e5427403d5f2f244f08
    ]
  | 25 => #[
      0x1283562363f1f52124c2c19015f3c3b59531f5c3d42253e364125605037645f3d372e0a474b0b5824544a52610a4f174f1c4140500a4c1e0259182f4353210e42,
      0x10011533c34553106504d5a2c4d1f3f552c181b02534e59555f4a163633093a5c014e122d47061650584e062f203b35521b09342f2425632e625d4d1b2c3d4d1348,
      0x100002420350c1a6049442946100d371c280c432c1517221e29595a0b43495b5c434f0d37175a161c3e29163f45605a16334e121c3f0028605c17455c29642e0d1804,
      0x100000064111a394d09510253542b3d5c15540f472539644a1b56372609503b441f162f0e144e0c5026133e29465c145138460c496412310b362f2b04465a0d0e443f02,
      0x1000000001053552305440d415856215d2631005924441d41255f1f2900342e02492758280d5b1f4a4745535230515e0a535d1b07321d4d0d274c611c4b285f1405121e27
    ]
  | 26 => #[
      0x10e3d2911404103245a0530541c520439423f616256411c2c070a405e4633041a0a502051134e3f401a4d530b575e24493823463654573d5e3b241e0547632d27,
      0x1005a150d3b3a1249614705402748212651173b060b1512474c085d62154f092b050a47021b630f55343624421922163a09003c4c3305311c5e2137564705471863,
      0x100002e332e1d04624508082b01524a191d37436043581622643030613c422d5a5c4d041724035d25222c3963173a025f0f3106206458503d484a4006611560493505,
      0x10000000a613b485464613b265b4f2d3558610307284f125918073041042c63325c512c39345b330401520f6146221d2b2a355001572247283b4e48152c144d64444d2e,
      0x1000000001e3f201658310e1f27043e360d35225a012e353c05370143060d1c424449512d451c45060f2b281d272a391e1b06001421372d0e080a0a1118365406412c643e
    ]
  | 27 => #[
      0x1601a234d0c534f64400a5363061c3c46032200000000296238151a5846073c630646132c25242a16511d1a0d11445e1e4b611e5410612f1f3b21251c45446435,
      0x1004c5e2f4a56441f2b245e3639174b540d0e360000002900561008045c3d3b2e3e105d0e222d0a1c455d51224e535c514d434f1a5404200c393c6017385103021a,
      0x100000260061762346364455344233f3a36471d29000029000052622c224f0b133c01463d153a375d534e412b623d2d341e23521b1f32324a1b0812044e1747335434,
      0x100000006474f255c0c3c00032129490f0c3503334100290000002c5307022358240016284140095834164727315e4739504c212c211a1d63026201310902062917302e,
      0x10000000029402951451d360b295c272028090e1a044f290000000041634159014e5d2f41235464184245383f07193813320d003a3a1c256246374b390d5333065f060331
    ]
  | 28 => #[
      0x1634a4e0c29160b20546238084d1d25490a4500000000571c4b132220603039242a185a216358593e2c2c093c552f602b584e28053a54646423365b5f4e151926,
      0x100613754503a18140b07180d373148594c462b00000057003826245c61441730034414261502432f1e042849333a29273b1750533b0a1e2d5c2f463b3706312561,
      0x100004455076455340952501a0c230f4e051c3e1d00005700003a16030e16504c405c28220f5d131f0c29635c0d255012365619555364255a1e142d58456150545717,
      0x10000002e501658340e1f384d5a155b2c2f053f553300570000003f5c605150064718213509275b311f1b165e6149185f04313a4c3f0c62404a1c08263100141d0f3c07,
      0x1000000000e0e3746065c303840534c4140004a21610657000000000606261e111923180d322f640d004b2b38113a64550643060c535a3b602c184b183d0c2029362d3e37
    ]
  | 29 => #[
      0x15d575a4b2b541f5c54320b10520b3631504a044b21105422413b0e310a162d0b0a2a03482b3a1b02152d3d2b4f1818420d0f0a401b54324458451c4a372c161e,
      0x1000150262c5d0634125e234e0d0306560315374c554c1e0a13455b154f3d2743330a07281039325b49132f162f493e195e585700542a3a4d2e4d5c2b2756032754,
      0x100001e0c185f0f0206383b5c4f124623611158342c3219543a55193e3d6015235009272b3132121a0e4c595b072a2461420b381a5c562c1a4b4342074c2358040131,
      0x10000000c24505320292a4d0b563b0f08170b5f0642292d1d641d383611205018540b3658470a49065255325a2041630e6352180e470b512521153b0f545e2c215e2445,
      0x1000000003929004f3413122942415b6231095e1f4d4f3333170e0a154612386027123742522e5c4e6327341f4f525e52063e202b335634222533015c523d25152b0b3843
    ]
  | 30 => #[
      0x1351c58552a13312144182402063535244239131e025c403553012a3f44610b0e2f1d1e53634c2b1d034c1308410d3b5d20102d636004600c3626562932092463,
      0x100474818205941584d004e5645363e05375a3b4e321117272246374127443d1f470d1143165b1932632e096344333735372c3b2a1f466252564d41602c61422758,
      0x10000363816124d2a21454527105e42405943252c151d3f573f4b07301e6146161634184561591413314f12540f092d32053762593b493057050c18454a523f4b0b56,
      0x10000000932060c3526050d5a143a28173d1e0164264a2d42315e2a1715515e48502c47261e27445f345f1e0a5e263e5f49013e2822152b0e2f1c27411f240059243c62,
      0x1000000004d4601155d5e45045d2e44505a0b2563272724040d5f30214a1d4815440c4e525919004c15412d5e570210344d5b05344b2108362f2f325627353025383c5a3e
    ]
  | 31 => #[
      0x14c1a4e5a36285b4c442c242d643d6019411a0b1a3934424d612f102d12210f2b000e5d295847474e5b093a410f1d5211231f09594b442b0b30071f3e1b55403a,
      0x100462b4630000d58540330352954214f3418505c230b4e241d011d00315a0d05144721144f00215f18570b2f093039372e370c56463347180f0f54035448362c52,
      0x100002c45614303164a620a4d42432351201d2f30495f49355153175229380e24305f1b04524e315c044a2b172963190221140b30515f19325e3e0636065113164626,
      0x1000000251d4258071a28282e5c221017252e4b07293541085e49244c5f60390a5a0b150341364015494217451913501f17292307495c38011346350227415d55623745,
      0x1000000004d231a1a132a222e2d524518103d1f350032154b5d07423d645846632e0b502e2006601f3d2f565e60542b15463663181c320a1044362a5834390b5f63281f0d
    ]
  | 32 => #[
      0x10036290e3d62182c6223081b3e6138260d331a0b1f452317400a4d1a3c434504312122273a6109573c4a08602907513c4d12606313255f3c3c3b570f5d310727,
      0x100264e003a2b0e4a225f2420484d41624d5e3b61503d3425055e5f1140204b49494d402c36191c31265c2b311a01525c620e353d16393248103e354531272f4122,
      0x100002b03153b20024b2d61211b1a2b5d504229194c2249514f03333142441d061b335f3e442b104e292e4e5c59350d55232e623d134c4759410b3d5d095f4d215e52,
      0x100000032250301023c3a02561d57333502271e2e323f1035193b451863635e3f170a463d0b31535b092c3c2437550b0962403c231a3b16273559052e1f1c4203424328,
      0x1000000000d1b47075112301c0e5f0f483c301d2323441b5425584d43345b494856295c0418455c520c0b4c1a3e5d06524038141117502d0f352e14123a2a2d575862505e
    ]
  | _ => #[]

private def localOpsRows : Array ℕ := #[
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3a393b3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343232313330312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373535343633343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2e2c2f2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3f403e3f3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e292d2f2c2e2b2d2a2c292b2828272726262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000
]

private def localPickRows : Array ℕ := #[
  0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4242424242403f3e3d3c3a3b39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4242424242403f3e3d3c3b3a39383736353432333130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383735363433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292e2f2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4242424242403f3e3d3c3b3a39383736353433323130292f2e2d2c2b2827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
]

private def block0 : Block where
  rowStart := 0
  rowCount := 104
  colStart := 0
  colCount := 95
  ops := 0x5e655d645c635b625a615960585f575e565d555c545b535a5259515850574f564e554d544c534b524a51494f484e474c464b454a444943484247414640453f443e433d423c413b403a3f393e383d373c363b353a343933383237313530342f322e312d302c2f2b2e2a2d292c282b272a26292528242723262225212420231f221e211d201c1f1b1e1a1d191b181a171816171516141513141213111210110f100e0f0d0e0c0d0b0c0a0b090a080907080607050104060305020401030000
  pick := 0x6564636261605f5e5d5c5b5a5958575655545352514f4e4c4b4a494847464544434241403f3e3d3c3b3a39383735343231302f2e2d2c2b2a292827262524232221201f1e1d1b1a1817161514131211100f0e0d0c0b0a090807010605040300
  tags := 0xffff5e5d5c5b5a595857565554535251504f4e4d4c4b4aff4948ff47464544434241403f3e3d3c3b3a3938373635343332ff3130ff2f2e2d2c2b2a292827262524232221201f1e1d1c1b1aff1918ff17161514131211100f0e0d0c0b0a0908070604030201ff0500

private def block1 : Block where
  rowStart := 104
  rowCount := 78
  colStart := 95
  colCount := 70
  ops := 0x454a444943484247414640453f443e433d423c413b403a3f393e383d373c363b353a343933383237313530342f322e312d302c2f2b2e2a2d292c282b272a26292528242723262225212420231f221e211d201c1f1b1e1a1d191b181a171816171516141513141213111210110f100e0f0d0e0c0d0b0c0a0b090a080907080607050104060305020401030000
  pick := 0x4a494847464544434241403f3e3d3c3b3a39383735343231302f2e2d2c2b2a292827262524232221201f1e1d1b1a1817161514131211100f0e0d0c0b0a090807010605040300
  tags := 0xffffff4544434241403f3e3d3c3b3a3938373635343332ff3130ff2f2e2d2c2b2a292827262524232221201f1e1d1c1b1aff1918ff17161514131211100f0e0d0c0b0a0908070604030201ff0500

private def cert : Cert 23 33 40 5 where
  px t := xRows[t]?.getD 0
  py t := yRows[t]?.getD 0
  pz t := zRows[t]?.getD 0
  free k := freeRows[k]?.getD 0
  basis k l := (basisRows k)[l]?.getD 0
  localOps k := localOpsRows[k]?.getD 0
  localPick k := localPickRows[k]?.getD 0
  blocks := [block0, block1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def localVerified : Verified (cert.localChecked) 33 := by
  let p := Verified.start (cert.localChecked)
  iterate 33 let p := p.step (len := 1) (by decide +kernel)
  exact p

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked0 : cert.blockSupport block0 = true ∧ cert.blockDetects block0 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block0
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked1 : cert.blockSupport block1 = true ∧ cert.blockDetects block1 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block1
  decide +kernel
private lemma coupledVerified : ∀ B ∈ cert.blocks, cert.blockSupport B = true ∧ cert.blockDetects B := by
  intro B h
  simp only [cert, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact blockChecked0
  · exact blockChecked1

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem covered : ∀ i : Fin 165, cert.blocks.any (fun B => B.covers i) = true := by
  decide +kernel

private theorem holds : ∃ x : Fin 40 → Fin 3 → K, ∃ y : Fin 40 → Fin 23 → K,
    ∃ z : Fin 40 → Fin 33 → K, ∀ H : Fin 3 → Fin 23 → Fin 33 → K,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) → H = 0 :=
  cert.checked (by decide) (by decide) localVerified coupledVerified covered

end Case23x33

namespace Case18x22

private def xRows : Array ℕ := #[
  0x72816, 0x4a1f12, 0x432a55, 0x10333,
  0x231057, 0x595851, 0x4e170d, 0x580505,
  0x3d5b01, 0x276204, 0x1f3b36, 0x31430b,
  0xe3d04, 0x630d2d, 0x252529, 0x342f01,
  0x3a343f, 0x23557, 0x25625c, 0x452720,
  0x58045b, 0x515411, 0x23403d, 0x190c16,
  0x473a49, 0x292809, 0x5e3f23, 0xa0a5f,
  0x370a5b
]

private def yRows : Array ℕ := #[
  0x74d5b3d0c37605a0d003f1e28304f5e6200, 0x659325701242e3a430e271c565224096249, 0x334c0039621310374f45464e3c5f272e5810, 0x27505625443257245d2b545a585e3161143f,
  0x3658525715611d591c4434382d273a070c0d, 0x1f2e0b643e53380f0f153c0e523c3812352e, 0x121235535033d310f2a543d1d0a2c2d6313, 0x1a362a1741182a2c02225a6320071b5b3c0a,
  0x5a5d3e460f234124415f0d31230d5e3d1311, 0xa3d112c57435823494e1f1f0c4f23372210, 0x84423564b12421114524536060a38195330, 0x4b5b5e323d3d1c020c415f162c300b3e2015,
  0x50563f49071e5f60010a403334582407531a, 0x350e5f192c25415038124825255f2a5d1804, 0x105b565d004f3c3122554e24021c4b1a2029, 0x625836582c131425164611224e0c10584f27,
  0x22273b470a4b0e0727062749046222345e23, 0x46110708462f63245e645663495f57631305, 0x536247035d322c3c5f430f39535c055e485f, 0x161425392e2e4c2b161911094e1221241334,
  0x39583d625d0e4e05360f2f102e4e3f57290c, 0x4331611f1d60071738146347086443410d2e, 0x182862484210574d5326460b564c5c15001b, 0x194e14360b392b3434452b50505a41290127,
  0x501746094e564a09400b5913501c060b2652, 0x2f071845160d402c3c0c4e55331b4d2f1b64, 0x5c460e5c13063e2e404c5c134753062a4532, 0x5d36580354493e57290649520c025a37180d,
  0x3c20101f1945420209574e06532c4c332c2f
]

private def zRows : Array ℕ := #[
  0x294f415d4b1b165c4e2c2c192c1c3064005d10, 0x56182708024e3924503418623906520f174c34, 0x16013a07402d3d57492008402d3e184d35232b, 0x4312195a5d363d01425563465f0836220c5c27,
  0x2319290c452643225c0060154f23645961281b, 0x590228271f27283f4b2d5c5a614232463d603b, 0x2d1f3b00000000000000000000000000000000000000
]

private def freeRows : Array ℕ := #[
  0x353433323130, 0x353433323130, 0x353433323130, 0x353433323130,
  0x353433323130, 0x353433323130, 0x353433323130, 0x353433323130,
  0x353433323130, 0x353433323130, 0x353433323130, 0x353433323130,
  0x353433323130, 0x353433323130, 0x353433323130, 0x353433323130,
  0x353433323130, 0x353433323130, 0x353433323130, 0x353433323130,
  0x353433323130, 0x353433323130
]

private def basisRows : ℕ → Array ℕ
  | 0 => #[
      0x14764573e3b08434f252d0e461c040f304a0e195d1262544d1002443c0f336039254e5f590a2f243251572e563e4a0557,
      0x10040192a1f2d493a561e42044b09234135221c1001353c331144073712210202135d17476018041c05484f0e0f13540317,
      0x100002a3d3446263b18504c0b224a37422d105f371d0048340a282902602c3b6001520a4342015a4d1b4c223c1c1a2844263b,
      0x10000004d2856163d4647516150572d10224323611f383b1b011812533e0102330c1a1e0b132c3f105262530f2e4f0d1b1a4d61,
      0x1000000001f3e1243312059362b3b4e370b0c593c1d592b233955502a04525b45643e510a1f2f551f5b240a5f122a4664372c4e3a,
      0x100000000003e215255173c2f3023340b260f3c093e3f31203c6027624104302007044a4e2f02190e434557541a431c411a49230325
    ]
  | 1 => #[
      0x148106357412e5e2e43171223355360253818475e5a5b4238092901174540311f03631b4e19082c5644604b0409331a04,
      0x100051962540c5d20503a5b5d190e102e5621134b124d0c33144410400c2736203321090c1d0d391426304d584659630560,
      0x1000051101530211c311c502a570f0c242309541b080516053447302f5f4249330d2750575b042e155945593c4b223f541002,
      0x1000000554e40181f5a351d351104061f260c293e3c0e3a58215b4d105c532e3c2b2a3a41245441083e17610208503b3c084740,
      0x10000000012091a5b1a4109384a4a00131d38626411203b57243c174a2b0e0c342006174f16290a0120204e32052b120f17640123,
      0x10000000000175032475445316005632230565a095d4e3643072c440e5d4438113217263d2f2319220841235960394e3f464444111d
    ]
  | 2 => #[
      0x121495b1e4b344411433c26153e341a5b14561e401f32292e49354e39020457562b640209614c5a11185655024b3c4c1d,
      0x1004e1d4c291555575e10041c5d00143c4e0f631924520f42211f48285c263f0002061c0c1440604f1c0f073041471f0f5e,
      0x100005f493f191324384f502a38323a16000e33483b5e2f44063d5e201e5a530f1a5300166058364f282559473437232e3d48,
      0x100000031395f45221125484a343532615c103f3934452606513a4d360e01090e0c285a024d24564d434f425041000a3c343f01,
      0x100000000575342163526194e53250c19522564025357580f583a585f2f0818621c0d595f0a514f2754410f371e372d204c413052,
      0x100000000005a2a3a0d1a1637112146621c544b1c3729412a3e2f4061386143162451431d3a17385f39141726340a4b3e404c48111c
    ]
  | 3 => #[
      0x1523f12470b4729072c2b05272d09205e255c45493f0a4b1023524745562c212f0a2a51341c2a5b0021410b645c05503e,
      0x1002f5e474c3956145d0709421432224a385a321a451941603122173702373a03633d44400335040b4011273b503c472b10,
      0x100003030342319224749552c041a2f36244d285d5f2011502405571d1b432806155057293f30290f613825032b54480f370d,
      0x10000003d3d0e3324471104401802555331633216512811394f38190031353d520807090a0346132a4f221e610b43013b5b0955,
      0x100000000124b042e63340b192d36424415254f2d60103616561434094a17071111104c4f1f211e052c15525b602c270e465d4547,
      0x100000000000027613b44480a3552620f4e1910143349292b3651172e1e235d5a435f083205526243392d021b2f5d50492b03080663
    ]
  | 4 => #[
      0x1044d3a052802190b1d524c4733133f53122943214963316153044540503f0f414842234700150c0337574e6148044162,
      0x10059282954280513151a1e0f394550454d63371e334d06270327350352094b324d32585e223e0e27573a34384d360a3713,
      0x100005d540c1557530331444443095b210a40155c04491814093c605e3e21341f035162361821644d2b61212609400a313d5e,
      0x10000004f011b04232d064c0d294f254e04274b0f5a1111594a43275c471540572911130b1c2e4a333a3d081b14306206351e3c,
      0x100000000155d2312450b516420305a1c3b5c4d352726126126440664502d5c5e26283556584b3b1d253e424164301b550c0b343a,
      0x10000000000572347102d12602e495e5f4c032f4f4f014c21631812501a4c3e571d2c5d2a612f2f1e3a2e4e274b261160380f5f5d33
    ]
  | 5 => #[
      0x1022a5a070a0f251e23233412395d5d423e032f55171b5f4c36163e081d59455656305b352c421b3608534a63465f3862,
      0x1000a634154075f082a0c2c3b480620161e374563292626083c5c3b27604003573c101f6429421407241f05615d175d1847,
      0x100002c09193f1e0c5312374b624c0401432f4717574e4c31091f0749224540053a410c5546510d374d613e08524438612925,
      0x1000000143e646314124b1f321b041a1e12615c370f3a5b4c5a3f344417571e1e521f3b021528421528204a2b10201646234516,
      0x100000000083a035c48461b283516580504500441123a460f0c21363d0f11351011613a083a543b21510b335a355546473c251628,
      0x1000000000004495229255463205b1f2e5344445846574f1f075d2b276110161c2a5360244d400564552158390308210b11082d4b09
    ]
  | 6 => #[
      0x1214e0915104b153d3a0e3b5b250c302c3f0b1b223b3f5763085d6308625d1448563e4b3c41276232162b175b2c41200c,
      0x10000324b221d2430123713393115232e2b52094100311248634a4a3250430319084a38523657032e05384b3721473f3c1b,
      0x1000006606149191f630319620e5e135f3a182d064b581a21413f231e631b14310d412d2544240a354f3f265b143d284f2421,
      0x10000004f46522f2830252216170351622d4e142057143c1b09415e630852524d5753443a135b1132294a4b314a452e39332824,
      0x1000000005e644400122d3441403353645a375f132460494b3e3a24313760280d46202315410d0e474c34412d071812553a4b1761,
      0x100000000005d2e0d515c4e034c1940511b1c4f100040450a1a60272c3819602b320b293d466000510a07525e330f461f1307115554
    ]
  | 7 => #[
      0x1414152331a2044282e59576134094744140e405d5329525806392d184e31315c1e21511d044c091f1a4c5a2f0e421b52,
      0x100343d445f065d365a57462a62525110025a371951572e565a365d5a40286213145563362e5a11096447472e280f11314c,
      0x1000014211b25531563513715080c1051620a1c552335596351315d3c4a2c0b6355140321491011353e4e362e175a45331e0d,
      0x10000004a2413514e5e26353f234d5b564a603b43164e352d185b5207144e0d2d440f1b302a224f4a5141191f150b25054e2207,
      0x1000000003b3f01045613551a41114c0d0a050329580c3750585d4b155a0b424d14545b26623c0d593a03384f58591e6102301047,
      0x1000000000025220a375c2d410948062027154e3c6421384b0419604d1628154156082816172901442d012c012f295f1c3f01473715
    ]
  | 8 => #[
      0x130043648132f6331633e5d355d2f343e170c5f090b14365b0d5b3957011e15420f0e1c3b2a303032583f322a56115e61,
      0x1003d5b13512e1b5d603d311744014643374e083c0b62250c24234910502a000a5e402d0c500a0d174b291a1e194b211b5e,
      0x100000313373d4e081301100e351d23270107532d184f154b5550061c5c053d4f2f570a09162e3923573b1f090c112d04031f,
      0x1000000281b462b5c4e315716041b1040475c181c5f2452363e552f2664564c4438220333264e292952071156371124170b2b59,
      0x10000000014284b4d44274213145e642a0215564a0e411d5a27065f5f363f6152382b14303421272c504c39092256314d35230f5a,
      0x10000000000493049431d0863124f10121925563a4a164f38314b07090b5d1e1f24212706344b2112532e572217261a2a0a245b284d
    ]
  | 9 => #[
      0x1420d5812070b5a423c2d063d005513210457554122193b02310e1509231300595a32030501171a144d472b4a3e495e4c,
      0x10058203b272a332864462e32190d5b3358223249381b602e5c234f2e1a3203232b0d4229581e2133141d010f453b4c370b,
      0x1000010643333205800631101511e644046063e343b4c56194d5c281a0045271b4b3002146127415c2f4d4a131e270b2a6238,
      0x10000003532111a183c143d6309521b2714614e34321059405d48442a401b536124040f3f0827584c3b3b5e164859224119385c,
      0x1000000004b3a39100f052d4f423335041f57491709272b3b0d2c3134063f053f50606305505d200408093c4f2a4260552a371721,
      0x1000000000008213441175e110e381c56216449293a3e0e280f4d4d063148120614225f2850385e613d352b511e3a04414f0e2d6002
    ]
  | 10 => #[
      0x1330810103024365c6162421a0f2c2133543a37495360032b1c604b3544484f175d066309401a033a5718023f0c470f47,
      0x1000000402f5f1a0e28555e5b0e0c2a61145e2d643425124a62433c39103b572b64352625235912072d3d504a053d34030b,
      0x100003256155b1f335006075d3d371d0b08042c41552b053a3e1138002f063f2c2d1f60441749000e4c5c330c3213620d390c,
      0x10000004c00564852424e021a26031141420f204a060b31021e33301d051b4e151449556351504824531b531e4e5a642450094b,
      0x1000000000f480c451e35141c2a114336361c292c60081151605e54553a52194014192a355817296064594f545d3c561d1d624143,
      0x10000000000401d3332145a210f511d1c5d33394b2b5e2133503960124d3d38532124561a4e5c0b115d4a19581f0a624f3f5b435340
    ]
  | 11 => #[
      0x11c3952232b5f645a03312d3f41212c4312301b5f1d19342464290e4f3e20360123334a62170309043d25542655515339,
      0x1005e2b032a212f454a383f365a335a0400080960454a2f5f5907583d640e134b435f00392550566032401d361956384547,
      0x10000155f640600605c461b161b4c5c2d5839333e1227515d1153364648395436405446224b0808533e161956054f2645140c,
      0x10000003f4337262c320215430a494b1a333d4a08114e12100a571925400e452f5d3e4b1c5b5919593322521b1d2028391f4424,
      0x1000000004e5a270f01565d3b01590539215705312a113e0e3854234908091c373304015a2b4e2619251c520043112a441b311059,
      0x1000000000005613d244a485833071d4e32423744362d59251a4d06142a320c0c36423e474564145412255903331a3926433d011f18
    ]
  | 12 => #[
      0x1455f19410a3d232113331f33192f1f3c42495b23354e415b4b1f113a1f493042075f36460c4459620928482b35303261,
      0x100022d5f021444245c13460708291d453a581231204c10454f07050b4c3c020658544b124f4f0b4a340e2f2d1f5e0a145d,
      0x10000596348635732081c1a1a515b06370b453859543c23253b220d3e48642c283c2d091e37524a01624a214001111700051f,
      0x10000000e392c073327593e233463311f27212a471a2907341e593c2d0d3c47604c07574a10033a3a163f173709580e17173a21,
      0x100000000170e2f3e455042546409323e5a38141e1f3e005a644c29030f521b0f41445c016362070e472b4e26113514151544473b,
      0x100000000003d2e0a4d5e255b475044370054534c3d13211d0b47072334324e441931394f163504591b1a32453515251e4d610c2d41
    ]
  | 13 => #[
      0x1544930080a594d565c4d07345a0148412f1124345d0a56232633342621314b553c4738311b4e53551020471910470233,
      0x1004e000b4f5d59442d581335551924485b3e1d566116234d5b622c3c005f09041e3c3b24291c403036262d3c0512272849,
      0x100002f195a46445f4a1a41202f2e503224553c2c3b514c41300312505527060621081e483203033f0012342e22610c352b19,
      0x10000005f5725050e5d4d503e0837622849393c5460004a1c243a402141173f0f18432c0f3246505e4f10131f2c3261292d2b43,
      0x1000000001b383c2c313b27062515604c010c17254348441c04244524146226491325551c240e273c0437060e51524f373a120a45,
      0x100000000001447301d54603956495a042841264103456345641b131b36013d26221c1759634735072040521c104638004364421c31
    ]
  | 14 => #[
      0x1081d003148500f4c4e305b5f321533370e1d55284b2a393525603b3b60280e12574c0c451658154e180d3b200222103a,
      0x1000715041425044f110c174c5221195232350746323d103b20325d1036084556071b0e030642206302270218331842480e,
      0x1000021084952191a2d4f51141f15375746250c485f141e473e321a0c0a5b320e4c593c2f440434182d3b595e204e4e17371e,
      0x10000005b0206634e490426591602153c252d312a0a2c1e36602f565e473b5f0f58254b192a24173a0d255f235d544f62391d4f,
      0x100000000635e1a440657630d150b394556054a3a173a4a480515035a074a34370f2d1022315d3f5d04632921335e3e594d470428,
      0x100000000002e1f043b312639104457414a52295a144e241843122c13240d44520d63426440052e26023c545b2d0f313c482a1c3613
    ]
  | 15 => #[
      0x12b2e0c474f10543e310b3b5654591c3d24205156074c0b3a0f08283821305c3b623e193c111e3908154e4e24101c1b27,
      0x100361921071c010e61451960422f29205e572d5b050c5038610e26544d56060d5d0b1a000656512b1135231c26271e3817,
      0x100000c4800645625584d01223f1f446064580527480c12191c0a252333410c5d24212f36445620233f59461e30074c19634d,
      0x100000012010133473d2159344e51434e3b18205c3a3d56554b304c4528232235484737200b1301232f5e550b175b395f024000,
      0x100000000323b0f0f13271143053a06234a212d29524d4b351e2d1212471d335e2764390d065d5511246120225537150146284d2d,
      0x100000000000b16560505391a0c1f313b323340293f0a4f0a174d5f351f4c4a230619304c165d45231845625a164d1719274c63645d
    ]
  | 16 => #[
      0x141140159075e1e43122b5f054e0563441642583b2d2f515745103d442a3e1b3c4d083e2c075a5f2e4f1202475f3f2b22,
      0x1002d030e020e005a0c450d0d491233270f173a52352a2163201d4e3c30522e0e06404f215a30081f0b08515c280c2b2f54,
      0x100005a3649482e1a32094404594409642f4d19490b22422f4c4c08103f0b620507593b4b62444e0c15242430421959453464,
      0x100000015202c11612b55433d144e481d51364822120c5c042b0c4e183e392a574e2d3f0138040e5b5f3e150552231101584404,
      0x100000000072f482d022e420235141e15093736402e5c480a492a5a02325d184c1b43070d2a3d2f5e480b2d4959390f18225c032c,
      0x100000000002e2d425b555f5b401a5e1d485a593c4a092f5341041f5c1e441719272f161d3a0d50073b132e454b2b000e4c2a305227
    ]
  | 17 => #[
      0x153575e3c544619523c44115951521c3f6046605a5423325d413d301c5e09535e05572e5c1d4f0e0439171a132e3a0c36,
      0x1005d614f5c6352612a3e212c0d193c294331393e5d103c313032310157400b49362f1e3f152e632b604d4e1e285c603d5e,
      0x100003326620e5e154b1525604e165e0501501507063545552e0b3c121c2d1d4b18370b001d4d1e45421c00170764442f3831,
      0x10000000a4136643c0c5b0f210c206002526323182d564b2a26393b23565a433112165e07523e5b185408562c585f441c4b3535,
      0x1000000005e0764130a4a35615b27085d5d533e581c344f2827271a502a4f511a300c0d214c3b05433c2561474761502e60033501,
      0x100000000001d4c4a0d3c45471430134c2743434b3555180f505b481a3b316201260a523b1e114e1a3e6136103a0618492a5a3c5c0d
    ]
  | 18 => #[
      0x1174c26575e4a075052534c105e2f2b2a134245462147304707004e554a10241235573d1b5e1f211f2d00045235426126,
      0x1000f1b2f4131413247611c2f315d0c2e2100524e2f5f0124072c065362485c4661345a3128021c531442122d2b0c3c3951,
      0x10000034050453e5d1b2407055712382112244807574c4f0248094c070c503f0d0f5a5f254d41112f16515509340b24320024,
      0x100000041505f2157490e0f564f271c47015e475e0f4a60160d49142b5f16090d400a43550a24603f3245404045201e201e3704,
      0x100000000045034033b111c1a5d5901496012081e343b2c563c213544253142544b3f452b1f5b320e0d5703234f240d0c5b5b1815,
      0x1000000000047222758441743602f31351615010d58432a55242a043750631d173159272a433f262d5754264f2330171252061c4c37
    ]
  | 19 => #[
      0x1232111455730571f495c3a50261d01142d103e2908162c1729075c1432353d0c54402b205c2b53632e3d610d18371058,
      0x1003d440b310f375e00452c144e39505d26580e12643131530448195c1a06442936233d14413a5557181258525014061321,
      0x100001b2c5e445f4d2b503f11130330195d3b5b214f26370c1151444c054659305d502308452d62044442080d63004f271560,
      0x1000000450f27171e110a162127473c2d150e5c23472822024e474a040f024f525b2b2f42340b05602b050a23482b4664095b1c,
      0x100000000210f33442e320a375635385e45360920351427560a5757383334562f2b34275d313e08404d44530352073450263e2012,
      0x1000000000049005d3b3b641d41493e332a28284b433128343e46465c57163849562a381c1b26494c1b62390e510a233b162c0e2c64
    ]
  | 20 => #[
      0x11d243b1d1b0f0711320f1c55493147551043322a2a232027163859241460093c5922434c35471f2f08571e470b050c27,
      0x1001f0613501c4f0e5229052e00182b4f081415034c563033520936494d2360326248542545483f286155152e10575f2363,
      0x10000022349495c583d162e5a2f3329383b4841543a54473c37371b1533153b2f4d53404e1a4a3d4f55144031530001350d03,
      0x1000000103d0a36205b3931152d1d4b5761493f5661204a5843123a2827513d5933373b26055f3b5d1502620610353f604d0822,
      0x1000000005704294d564708383c0e2232142263285637062f362e5d503849493b023b085350105f163d36275a57470c1120426264,
      0x1000000000063055f5002071e174445091a292d1c5228395034124c31183260191c411e05125c35102b4b550f581133523b3f49553b
    ]
  | 21 => #[
      0x12e314931314a2e49042b190b3255031359485c2310260511474d4325532d32550313595b39395a3c1b0924322a2e3534,
      0x100225f07330e10325c261f110e5c412d3a0b36133f18611d503558625640565c412d3a1e363b3238385d515e120c455431,
      0x1000041076159233c413c34453a3d3428091b57580b280e4b0d30024b0d501f423428092e575822482731484d19035c4e160d,
      0x1000000270055260a6462315e2c1c215b00512f4f5151232d0c164a1e575d0708385b00642f4f510e232c1b0a374a083d23234d,
      0x10000000006280a24343c52082e160b1e615b0c2f59134c2430523f50513e2843600461090c2f59135959243b2908170c05510245,
      0x100000000004a185b4449643d344d5c00035d04194531045b2e026008590542223764500b041945310453620e4b5246352c53566424
    ]
  | _ => #[]

private def localOpsRows : Array ℕ := #[
  0x2f302e2f2d2e2c2d2b2c2a2b292a282927282627251e242623252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826262527241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2c2b2d2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2e2d2f2c2d2b2c2a2b292a2828272926272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b292a2829272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001,
  0x2f302e2f2d2e2c2d2b2c2a2b2929282a272826272526241e23252224212320221f211e201d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201000001
]

private def localPickRows : Array ℕ := #[
  0x323232323232302f2e2d2c2b2a2928271e262524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292826271e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001,
  0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2c2d2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001,
  0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001,
  0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001,
  0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302e2f2d2c2b2a282927261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001,
  0x323232323232302f2e2d2c2b2a292827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001, 0x323232323232302f2e2d2c2b292a2827261e2524232221201d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020001
]

private def block0 : Block where
  rowStart := 0
  rowCount := 126
  colStart := 0
  colCount := 114
  ops := 0x717c707b6f7a6e796d786c776b766a7569746873677266716570646f636e626d616c606a5f695e675d665c655b645a63596258615760565f555e545d535c525b515a50594f584e574d554c544b524a514950484f474e464d454c444b434a4249414840473f463e453d443c433b423a40393f383d373c363b353a343933383237313630352f342e332d322c312b302a2f292e282d272b262a2528242723262225212420231f221e211d201c1f1b1e1a1d19161813171216111510140f130e120d111c101b0f1a0e190d180c150b0c0a0b090a080907080601050704060305020401030000
  pick := 0x7c7b7a797877767574737271706f6e6d6c6a6967666564636261605f5e5d5c5b5a59585755545251504f4e4d4c4b4a4948474645444342403f3d3c3b3a393837363534333231302f2e2d2b2a2827262524232221201f1e1d16131211100f0e0d1c1b1a1918150c0b0a090801070605040300
  tags := 0xff71706f6e6d6c6b6a696867666564636261ff605fff5e5d5c5b5a595857565554535251504f4eff4d4cff4b4a494847464544434241403f3e3d3c3bff3a39ff3837363534333231302f2e2d2c2b2a2928ff2726ff2524232221201f1e1d1c1b1a11100f0e0dff190cff181716151413120b0a0908070504030201ff0600

private def block1 : Block where
  rowStart := 126
  rowCount := 21
  colStart := 114
  colCount := 18
  ops := 0x111210110f100e0f0d0e0c0d0b0c0a0b090a080907080601050704060305020401030000
  pick := 0x1211100f0e0d0c0b0a090801070605040300
  tags := 0xffff11100f0e0d0c0b0a0908070504030201ff0600

private def cert : Cert 18 22 29 6 where
  px t := xRows[t]?.getD 0
  py t := yRows[t]?.getD 0
  pz t := zRows[t]?.getD 0
  free k := freeRows[k]?.getD 0
  basis k l := (basisRows k)[l]?.getD 0
  localOps k := localOpsRows[k]?.getD 0
  localPick k := localPickRows[k]?.getD 0
  blocks := [block0, block1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def localVerified : Verified (cert.localChecked) 22 := by
  let p := Verified.start (cert.localChecked)
  iterate 22 let p := p.step (len := 1) (by decide +kernel)
  exact p

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked0 : cert.blockSupport block0 = true ∧ cert.blockDetects block0 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block0
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked1 : cert.blockSupport block1 = true ∧ cert.blockDetects block1 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block1
  decide +kernel
private lemma coupledVerified : ∀ B ∈ cert.blocks, cert.blockSupport B = true ∧ cert.blockDetects B := by
  intro B h
  simp only [cert, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact blockChecked0
  · exact blockChecked1

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem covered : ∀ i : Fin 132, cert.blocks.any (fun B => B.covers i) = true := by
  decide +kernel

private theorem holds : ∃ x : Fin 29 → Fin 3 → K, ∃ y : Fin 29 → Fin 18 → K,
    ∃ z : Fin 29 → Fin 22 → K, ∀ H : Fin 3 → Fin 18 → Fin 22 → K,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) → H = 0 :=
  cert.checked (by decide) (by decide) localVerified coupledVerified covered

end Case18x22

namespace Case24x33

private def xRows : Array ℕ := #[
  0x376227, 0x4d552a, 0x363f48, 0x58104c,
  0xd360b, 0xd3631, 0x49603d, 0x543636,
  0xf3a03, 0x293809, 0x434d06, 0xa1554,
  0xd553a, 0x2b5415, 0xb375c, 0x304d62,
  0x534a16, 0x5e3016, 0x3d1a55, 0x173b4e,
  0x14322, 0x1b5621, 0xc270e, 0x625710,
  0x253c4b, 0x2a3a63, 0x1b1131, 0x113847,
  0x48364d, 0x4c3f19, 0xa2358, 0x203034,
  0x3b4038, 0x4e2b06, 0x492d14, 0x432117,
  0xa5e42, 0x1211d, 0x4a1316, 0x61445,
  0x2b0814
]

private def yRows : Array ℕ := #[
  0x442710071856504d5f63295f3a6035031e5e4f25271d4618, 0x16473b5b20460d63560c583b5722411b02410c3b5f124a58, 0x57644d3e61531d45044128071b5c20372f3b45321d645640, 0x5603032042392c193a1557102a48332b571e08332d053a37,
  0x4a5b5102524b59643746552958471542533c0c3c58472d07, 0x916103127290e50101b203a105f40040c4c452a585b5136, 0x21065e4527064129083651400630291f0e0a4c6246555d55, 0x5b3419180f270425032e570d4a48611f092718213c351d2f,
  0x6056574f34204b2f12020f1217545f3f0d6061154d072145, 0x37300317482b0f3051091619402e5c4c4f0f043a01074533, 0x6060395901030b1735203d0803002309314d5955060c271c, 0xe3e58060a4a081f4100202b21382e492b453b264819393d,
  0x552715031d0c1c1b1f544921000e620f4f5324233a5c5520, 0x5b561c6450014c5c0b302f121843422e3905351916172329, 0x152b403f2e5343540e4a3b0037481437425c39532d26441c, 0x1838134e0f5f33074309362150385e4422312d47644e6019,
  0x95e551a160d0737525339123a0e1952571c1c34492d341f, 0x5c0b242c0c064e5854035d426051535e0b241e055150552c, 0x473529634e5f064c105a290a454f185f395f143b64385416, 0x21110b241f3a1a343f01533f133118083633430f1b3f572e,
  0x364405431a511e491c0f1f5b52504459444256321f183c4f, 0x30124a4841095a1548060c19610a03540a5b431f52334046, 0x2d3f302c4e2704232424140d1f2e560f3957320b271d2011, 0x612e623a4d620e4d33494d2221110f111632092c26590f2a,
  0x23374b2c5d4f224a4f4d263f58553320356138582b1e1054, 0x4f4e1063524830633b1418360d39603027474d224e611e43, 0x3660615e551a4f3028042a484652252e5156110d635d151d, 0x46560a3c561d241f143d110548343534233b000612484450,
  0x5d12282b3f0c0a1e20141f142f0d364e2b00604c06474337, 0xa5c212c2e3b443b1b31461e5419381f1441261e493f4336, 0x4c384811150f06450a10305023261d50384e572d27352724, 0x3743253e2a01434a351c0e314b093b485c5228225407410d,
  0x17573b09110713562626610f424264512d0e2b1a5b2f2f12, 0xb5e20390b1348491342115b04021607605e3259523c210d, 0x3a432e59462963074c50015c2f404204313d5b16512b2063, 0x2d551d481006332724635e645045303f255119644c090f18,
  0x3e044b143608125b393f312a1f392a2c301d1f0b190b200e, 0x2a1412423b232d1147333340355c5c365a53502945520515, 0x1f6124194c575d1f4b3c6410043117631a1511132b401b5e, 0x2d1742040a0f0e1205001e2e0558000f3d150228193d4928,
  0x413716505a5c0d083347532c0f2b185e0d140217543f0c42
]

private def zRows : Array ℕ := #[
  0x311e1f04374144402217396142192e4f3f3211353944020142, 0x222700201d52041562561e23443b225947064443051f043105, 0x451d1640115015353b53224c034760455e1f5e3d1d043b3a45, 0x24003550245a03361a2b511d635b64243e022040230f2e4560,
  0x455c595623194744624d6016202821601148354b1717332512, 0x222164306331405a20402e35251e470a171e613c2223541b26, 0x645409522824371500000000000000000000000000000000000000000000000000, 0x522a322b0e62596300000000000000000000000000000000000000000000000000
]

private def freeRows : Array ℕ := #[
  0x474645444342, 0x474645444342, 0x474645444342, 0x474645444342,
  0x474645444342, 0x474645444342, 0x474645444342, 0x474645444342,
  0x474645444342, 0x474645444342, 0x474645444342, 0x474645444342,
  0x474645444342, 0x474645444342, 0x474645444342, 0x474645444342,
  0x474645444342, 0x474645444342, 0x474645444342, 0x474645444342,
  0x474645444342, 0x474645444342, 0x474645444342, 0x474645444342,
  0x474645444342, 0x474645444342, 0x474645444342, 0x474645444342,
  0x474645444342, 0x474645444342, 0x474645444342, 0x474645444342,
  0x474645444342
]

private def basisRows : ℕ → Array ℕ
  | 0 => #[
      0x1495533632b174734482b0a615c23104f2f185a464852182e59524f5f0c595525594e11271e5457131a2926345b544055502f4a5d3e4e0a3b542427130f544304102f,
      0x10006240621403f615412445c24421e493f2c48462d215a544a070e4a612c5b1a50352f4f2a081d0545073d34135826121d3e1c055d613a120c02590b455e5c3a210b2b,
      0x100000e323551493b30255048525b1b2f53182d2a03640f3b325431375f4a1b041d2a1c5455293c325c3c5f1e081f28564216290e4b08532c14411825435234503040060d,
      0x1000000054055132f1c4c3534234b5e0a490c5d44543c3c39591b453f301b1f422a302b08363a60044c223a221f3b3b2f4548532f4a234a59001a4731041752264f09345810,
      0x1000000001c042d411529301c3c52594a0d285a01565a264d3a4f50326136113b572d001650510626582062063b132221144c2d420c1b00202f390a0e075a4029303c240c313d,
      0x100000000004f1c3a14076307180a16323a2d3141015928493f371349260061590220055e5c12531f093020011f126338430c113c22580c273c5b3758520842335f31180c2d6003
    ]
  | 1 => #[
      0x1401207270e38501d4e635f5851064f0d172b3c15581b4f1732301d5f1c4b1e164e2e231f0a4c3703311a5f084844532b2e2b5c14564b56311f1a3a0e022a12171b61,
      0x1005d503c1a46431a4c603c344d3f235a29621841323f1901074c1137171a6314414f434c00625f4c4a18102c60183019462239240e624c55490837192c063d5a2a5e0f,
      0x10000612d41372b1f412b4b24620256635f1b3a213e16142f1f440c163a451635431a1c53275d5b485c4f303c0e126351074a3c57280039561d615c392a334f5416542555,
      0x1000000463e362836370360321d4b5f49585c175a034d25351a3e08023609475215254b3d0b51161041502f213f3f43283a0e503c385c620e190b452f28101d2b333b074045,
      0x1000000003a344e2433013846311d0819345b20241d0a371e0e5002300242192c3a40535a212017394d471d0251552d0c275d144c521a06472031361f37302f2423373f37215b,
      0x100000000003d3b350a5b0b4d12215e3b3a1433254c141a3e1442125a0e0b0f363b322e49563c1c3c055f41460d0c051d63364f5c270f1916212f134313554a470b26012b3a1024
    ]
  | 2 => #[
      0x16452624649625f42271925441c00334d23170c3e27355d1e5a593d5924221d495b1f5a434c57573e5f5528481d2a074a17320c3b2817114c1e5d2d0440584b5a5016,
      0x10029223f465b59095b3c4700145a54281e625d381a02272e503218570e32152a071b00284b5e514e253a3734354a1d3c1f4d04420b5a4f070e2d4942211b051c540215,
      0x100003b5c2448590e511a1543023c611c2a030d5d124c413b3624355f2f465c5d5927354354043f0e4d39633e3c5552244f13170c600b502f4c3c011e1a020b5d280b5d4e,
      0x10000004f3f4547193d59520c2903011223492b2e133f1d50643a2c0b4354562927305c0f1224502a170a015d07083f0540190c462101173b3b443c29042a054c2a581e1744,
      0x1000000002460282e19224a21406133270a6242423a4c124a430005394e46571c3e1c3604192702255d455160504e3c56370054591f5e3a2a1c334a6245203d34320545122601,
      0x100000000001160292f4a0a1f22123338374d4b0e052f4c136324545f5b1b0a4d554105584e32352a36243d481c522f471b134e5122346042044d1a1a53451d623f25044e625f42
    ]
  | 3 => #[
      0x1121e624f054a451739525e0f1633301c2a4b003c585b5d030e1a450e0527621e2935630507063d3d344200631822073e28624a5129272b54254043385a2e064d4450,
      0x1004b5a3d4e2d3a641b500c15554d5326462c4019170a525a4d3c1f330e06134c19625520460f3e0c63005c102b430431153c46091d25532106092036290e2d611f4242,
      0x100000c2d54085343240e214a430b281223392850574d4f390a241d60583313522a382b45304e55154229502858155f2843135122315146365d494b2608184a6114255b55,
      0x10000000927514f2b56311500563c3d0e583c390643051c02445c18591a1250030054171d1f172d5b302c20301e541a195c4750183d1e63181c00183f40205a375a01074431,
      0x1000000000a3f485c362f416214085e1c4c1718516430562e644c101525513b0c1d293c034a574a551d4818181061332540555746470b454d2b162d38296433384c160f322319,
      0x1000000000021543b2f1c0602132b113c2a0127482725545b032b4962362011133c1f3a1540175e540d33512532374c560a4c4b5b4f483022124e22491739134327144c3f281409
    ]
  | 4 => #[
      0x15c54475e62445b223e453b4d4731622d0d5c065c3e0b280b3e121f2a3c2b4a335003005c512850080f0b2c23112f18372e6115320c5519282745442d330c18520c4c,
      0x1000c12052d416115262b4e2400010651094f5e1f576446233f31510f4b2a645d272a022b0723153f4517313b203c2a1d3a551f3101141c2a552e641f551d0064493c22,
      0x1000049395248121a284f3c521144630b2e15475c0e41582d51074d3c5e58213e23171b0e40213c631d1e36314527492359550458422b5317263c4812214f14062a553712,
      0x100000010075c142e623e275e4703180a24280b0225323c393e5f104c492b165d0c13502b120a62204015031e451e24161139320c134b3428403f395b5e1e454f544609225f,
      0x100000000300a50625c1a5f345e113f4604091f372425401a1c36271c012e4205486129065b3e1e3f285f010f4d336340255d5425152f0d50342c11382734110c381c572d0b40,
      0x100000000000740533d36031b32630403311a1f5a613d632634343e1e2a4f5f5359144132415a2e5325534f57501c33330b0b1112053f401b61283f2c2326645e5b4c352d101437
    ]
  | 5 => #[
      0x161381f015e310434102c003a000d103564601036484954064145470c103645483c050d0219120c050236471943025f5a104a40032c0c3d502b5a40245c1420436131,
      0x1002c431c5a1314470b2949272339534c53315e16061237575308205d1846272a4c5c2256322e451316581e550e2a3d4d3b6153161c19602825410500101d05611e182b,
      0x100003b59344f104f5b1457315b4f5d5a0a2d0f24552b1e15282123465201533a54193b2b4c39421d031a27431e2146181a4d585d24513f0c2a613214394d33063c0d1362,
      0x1000000081a4b424f4d394252340d3219331d3f175127422c454845634811321e154a2f19312d3b5252124b54265b352c3c433c1f1732310e2b1b2a3e3c5342043d180e1932,
      0x10000000056342b5f613e07400450312a400a07421a6263403d461b0c081a394c24082b0662604d500854254e005b1d394b603f1c3928443a53333c1e5f2a200c012f2e2f3912,
      0x10000000000125f5d0b223a071d3b20045d495b193f1412262226052b194b4d002c254f5f401c4420025c0b3f4133001e0c374f215c1c5e63614e510d4026202a4649281b3a1737
    ]
  | 6 => #[
      0x1472f09041c381c17405e1f4730115118604a6308463a030c48515e3c1b19343c2c422f3a221f3b551f024c64431258120c0a58141929552551205127300c5f425836,
      0x10016343213525842603c192f3936543c581e1c0004594f200e141f5f2e2c3b58010529255d52441e03062a0032341c424a49265c571c504010475b42343a401e57363d,
      0x10000330d035b433a115c160433471523310f5a61635308234059170c1301394759394e5709600c39644f4e294c4e64355d3446325e4664311e205b046109045222440351,
      0x1000000174b030534355c0520631934154e051f2833503c23073d11632a39013c135e3c572d3114304e3e3e3e045b2b3525053d461240092f3b285a2d455a3432480e102855,
      0x100000000192a41132d38041213374416221142392e0e3855310f2758170b003251133d5c2e044313312e122e061a5e483924215a4462052448435357573e5d0a0d3062143f5d,
      0x100000000005a2038162a4538220f2c2b223e38615812594d462d0b5c3902422d52064b2e5c5b121301124918531a0c4943075727383f235928563d3360104942131423144d4611
    ]
  | 7 => #[
      0x1034216551e1a4c45232d021e22171e06021b304218095d37622c562a3e1a285f581128311f12135e282835234d5c081620595d271a393743520e0d273e2445410d13,
      0x1002d4c0655614821051715344107082c1f0f0e0800434a19445a3b4f5908331e151e3a030340185348180b5d00221b34212a24505d5827573d182c3e354757495d1439,
      0x100000628371a351c4a304605091c601a303246185c05072d34384f1d4d4d3e1d56456409405d53413e313e3709605e20312d501511065006395c2649172b251263404c4c,
      0x10000003708231c2b5a523159163b514a5d1d55332b0438022e5a0b090b133f2d532560173d312b024b482e4f64612d4b370b5a5564324922500f293f113221281028230a50,
      0x1000000003a203212205f3800535e4c3048446361014f0b4b5f002d2b41355c1d43412d5135622135646103204f3e5a020600383a3a58152c4a4f19144c463e075b592d40633e,
      0x100000000004d295a0e165a315c312d1b5a47015a025f2d3031514b4623316454363f3b381c2d051b16132c351c174b1d34141a1f42161b4f0e0f0351575c1a20285f2109191439
    ]
  | 8 => #[
      0x14e5d1009634b09444b241b04561b243e5644533f221f48083e4213071a3807132c2a080e5f535d4d3e5f2d5f104a164c3d4d18592e5b594314122f2e5a0b2a35154f,
      0x10056592e23113933223e0d420b0a1e26571b53470534202115312555051f571d14110c0f584c0b0a64105a4b264815406303120c415a351a530106571c3f4b58161b43,
      0x100003a443b2c021e332f1b3f245a321031452d17580a570f4f2c411f5540301a1e51512f621f451e0b131b49534c2308375c0225301848584a111016501c202f513e3d38,
      0x10000004a3d1e405e074924494f2114575e4d382f1f01294f055f5425121a5950530e3f1f26624e152e44373145303132260f5d5d36580d250a04100c0f5f0844153325611a,
      0x1000000000e310217023b2b553d2120621519032d1e3f0b391c222919120c303f391b126459094958560c35522c0317041f103159571c4851645c2b201c410b62542f044b2b1f,
      0x100000000001c0c433b0c48033441143e1e532e00202f2c211b1c3f1b033f10183411415b213b4625590a551731582f40541f5f542b3801095031210a0b531c3452410c5e473210
    ]
  | 9 => #[
      0x14a5e0641453361573c5161150a635323230d050d2508081b4c5c0d2737235260451416503b2e1c464f51194154282807632b04381c0a0d32262210231952140b3836,
      0x10002545a5728130448130349640a4016541e284f40101d5b4023560323243f6146202b161d1a6123554a5a5c11502c18111451093009044a1633213a473e46564c414d,
      0x100001c3c0b630f640d582e200b4e381b4c004b302a3d51045535624135084e05382e373a4f0e103d2f205a4f0802015e153f2512455e56341e4c2b2062555351013b2908,
      0x1000000015c183c370914430b6023396409550424222b55285e0a2d4c1d582822044d2f144d48055456414f5c150d154842321732555f5f63502f2a050f15012b5632555e60,
      0x10000000003530f1f48604e15065064482b175f334a4f213e0908562151090e111a2e61205d43284b243f5a503b1040512d281a40151a4538043e6062005e192f1d6206210e44,
      0x1000000000060634d1131621059161e43104b0016373d2a072c5c334c4f0f5b190f224f243749395e49531727396407081238354d5c080442143b48335e4a514b22060e050c410c
    ]
  | 10 => #[
      0x10c171e2643173d2b4743561d535c31560f183a182f5923131d0c4e15194607162d3b3e31232c072226311e6057352730530a4e1e2a2825600a4d3e5b26184633231d,
      0x100470a3b0b3e2961111f5448130217325609263221252802134b39021c4e4e0b1f01282a3230273b112f4a631f2f3b514c1d3149065b4937342d1e4748231130542528,
      0x10000313b3d071e42235851583209623d4b0a031a631d4b4511375b634e61264c58156245501c5b633c532e405d0f622e44120239125b13484f2c2b221f3e2c013b346421,
      0x1000000195c262b2c4060644c4d2f630a1806374f15104d3e2f0e5a59283f0f6306080936222e1e3b07205b60594005125738393c086144493247400700504b393f3d245b47,
      0x100000000222d043b43375362005936502d4b244363393d295e2e4a5b1c1f62213c3b063c39503f050444325e00392a2349535e3d454c4e60510917151a323502455b000f382e,
      0x100000000001818313110614536116334596163363c43140a1953384b0a2d0f3c46451d2a174520220839130559181f0c641d1662280d5f50131e1a365f02535e41251f175a2645
    ]
  | 11 => #[
      0x1143d385858415828191e1a460d5e2c324823460b17103d5e095c2729111e1a0026635c50531a4663492f214946610a570b015d2b3104484d1a2116271b1c2f15552b,
      0x1002c28294e2206594410373e513a522d3d0c6248064361050461581e173b470752033e5a1d22352254112a53313b0154640f374f03510e3d4619020b1e58540f03223e,
      0x1000040510f411b13335f10524d0a183222523e0d2d612d61293c1b14164e570a285647395a645c61081e483f0e010e3d0f564707245d3a4d1449085302460348120e4220,
      0x100000050115d013c161638233f00405c5035513520370c334a23221d56604d3b52032115495551284500215e3f3e621620432a472701421925522c64320407383d311d4c3d,
      0x1000000001419132c3c212a3026134e300f102546293d0e105002475b0b1d5d5f2325480c172752534b3c3c3a465e2f3851323a353d031f421f4d4e311b5f40063024545f4533,
      0x10000000000270b2f1609033d4f3340105c630608301d194e625a55531311642c3d2d395b3b361f260a0d0c461c3b0d5b1a1c043747261d5211315a4d3643465c0d0336082d5407
    ]
  | 12 => #[
      0x15a2a1a63455c2a42140c3211423e2b173b61180e3e422b11235b483b3819471238061b0e5715435c22481f4d263c55305736153e2f2a2d19045d2d3d33481c0f4e49,
      0x1004f502b3b1a371547050650484d19241b3322302c07330f210100404d0b3656361b071b25454d573c0e2c3e28591c251e2f613e3e2743492e16125e08075e023d1d08,
      0x100003e3b4f3c0d044b260753145e622c633c2c0a165104101a1740121c23521c450d070c12552e6149075425145c165d2a4c385b2c260b496209174d624f246126564c01,
      0x1000000404d203a40406121055f47362040544e242b59190537055543522b18111d4115171f022a2d3162043161235753324e0d201c2b123c19551c005a3f6136223208605c,
      0x100000000435037405e15283a225d210a6246454b4e5f0b5b575b5015003d613740043440644c0e0a3a5f1326623c0a33182e2441204f33430e1a52240d4b2804010e604f1462,
      0x100000000002946042b5351281c0c2a1c33050c0425000d05074a195908236443252906140716565d5a1445350a4f4353590357232c2c5c23415522071b504d602b22563b265150
    ]
  | 13 => #[
      0x11a2b5e5925012a082355045b03045a5a64615e3c264b4d3e484710555f641d04211c0c525d0f272d491a1c3f3203604d523855021e1a003b2029283a621c06535a0a,
      0x10043191449130d4c56332d39430857350833224f6433491f2b1645385b563a2e5a211f5f194532066222455804630b641e49480e1e4a364a11513a423d01621f574d44,
      0x1000034511502424e5b3311545d344d3d2a1663214d1b0c33321b075f0040641126003d125d4363221a370b11605e3514025e05593a5b2a20200b1d3b3a44565f0c3e0d34,
      0x1000000061e60090f461c03223c463b284a265f621107314141001800404c1e1021491329016358503b1e4f14384906412b00051f005b4e405f155b4f032125374f09393831,
      0x100000000151e582638242521205914512a5b254459155b104e1c422955573c543c48170355520822174c35474d14283b5c5a27261509506053640f073d0e041e18526100224f,
      0x10000000000392a0d390b2651194c3d61136317223e591f34353f40122137231c04315b2f481408154200401e35492c105b332f1d46184d491a2e444f3c4d621e35393016293201
    ]
  | 14 => #[
      0x1340a0f081a0f5f2b2f4a35470922581457601f4441313b4962435255645e00640e1a4b253c4b0c343c3f4222534b504d22555d0d5d633c182a513f422933231c451f,
      0x100114a1f4b2d3b08043327445d2636205f184a23131543415b2d0b261b5e4c0f5c15174d091c5d360f3c3d443c3d54496004170c1501364f06384c0f22263e0a115d30,
      0x1000056635857532e49512e55241e371d17612d3d5d1b294e5b155708155d42232b5a2c6024310b17075521116140471d603d2a185a230b0c312b43063e4e0b4b1a201537,
      0x10000004f0c53013f1f20073e491f360d47561c302c46163b18154d055e19592f1c244c60404f4b295e1e411400230b460c3d59471c295532070145220953352a2c40052341,
      0x100000000114427180e191d4f4e5737072f5422442b28271d0f6021294d094d280b513e5c4d3b0c3d2d230c54534d46373a30434714520253112b2c4010123e0b07244645425d,
      0x100000000002b2a5f5a62601203162f0a101d1b074e1f2829543d4d171d3633124e3b0d6121180f383b39265a500b0a3d2a51593e41013c4530090614255f5d1d155c344c443109
    ]
  | 15 => #[
      0x12e0653053b3862255a23593d443f3c354c2c570e0d35433d57182c4d0f4d1b240d1534344563514560270b5a6251462128054346104e2701175963371f0e095e2c59,
      0x100180b1b3d1d0d23036100013b16132c491d433423464b095d615f532607302d2223385c3e0b595b285e5a59172e062d400c164742041a634f3c39582c3e614d280f31,
      0x100000c47422f2c120d5d034754282e4d49085360063d39412d0238401c082f00600855365639120e4d513136351131012c552f12185219562e0a4b62325357092f561b5e,
      0x10000000f3b5f0706405e185f573a2e055f4e0d1226224b0e16104f2c065b4915223a111e3e635c5c2516182c4d1f06051a4a4b5a5855211d2d1e2e44582300330c3e10255d,
      0x1000000002a5d630664341f13134a2a11055100485f450a4f3d3a483638520b17274b4d5738491b3660571e5e1342155b11291e491618520d4c1e520c3a5f342a135f3f613747,
      0x10000000000322608524506170a552e0d5d55353424223e0145642221001e073f12452004325e00244c4248362f32060836081f2700372f1c392f2a213f021d1548184661632b23
    ]
  | 16 => #[
      0x1050a52324c5f535755324c041455234e0b402a06621f5d3b1d2a162f0c2043564b564160391d5c005b17185a383d52575117275e1f101127384912422d490d493d4c,
      0x1004c0a102d21062f410a5c4c2a4c1a10330c1e0d19233b194f1c00566316180c06041f562a543b232349095e48144d524a4564241036102c213b481e2800224f19031f,
      0x100003649312258430c29391a1d26641b220651313e100f4454513953343e23213f260d3354072f3528540c2915261714300352383a3a5c3637473a0f235159371f07515f,
      0x1000000274c2e0260193a3f3c3c50082125072a3956470b1b4826251f4f213e4c135c381f09010635530c263e1d37400b4641322f1a2e29501e2938371c07450e6430515653,
      0x1000000000f270b3a4e0c5c4b62382f15333564315d185f49405a2c2e3646494c620b26436230012006541a410e350b5f33253654331a5e031c534c261a4451545f494d331d19,
      0x100000000002d313f48042b14023931203f2f132d165e331f2056052c194e6317005f040b1b394c5d183b22501f602e474c4e4b36480438420d33563e150b0e63512a5e224f3959
    ]
  | 17 => #[
      0x1223b321f3f191d47634023400427071f0a4b0541231c105b03523e1a3b272c1c5f353545344d4952112123332b5f0b5b294a001634381c0c28462f516333160a0c55,
      0x100431e640d141d102859622b576143455d0e1230563d0a25454612424c0e4a0616641614091f520217442f21611746104f4207636456245d1d514b5e1f4e310d550360,
      0x10000230b1a0c502b402350374813242e60382656062509004d0c3743643f29642c5759013e021608561e28272a393f3c22543d12263225300753464b072b5c5964232350,
      0x100000023204b5e335156632822011b4e2c6246284a5660172b24024b1c180762451427260a120f1a4101500a4f61421363320e64601621095b3034285a55080e411d0d2e2c,
      0x10000000061073a30265a545f3f3d485056585a155814493e5e0532044b464b0b505e3012485c4f23114a0e00205f065a34232f1c5301421c0c6317452a3e19601b292c30322f,
      0x100000000001d211048130a02415a613c433e03281351094a08013f1f1a3d3c2e49625a590a031c2846303e25021234493807250f512e4d46540812241f44392a421008212b2560
    ]
  | 18 => #[
      0x1635e46263c0b4b0c4e480208034a1529474a0a540b4d51482e3f5a321b3a2a455539295b2d582e4431275c56513e124004522f3e3a5c07135201315a353b6208295d,
      0x10004462c0c17425e3b3545131d475b044e5b440d191a10020128272302022b5d17422645434c4658022e4c3b1c111a1a5a37020a3148453736004234312f3f20561804,
      0x1000025164419024964485d5e5b1b571f0026251c60562e1b383255464932522a552e3c171f0d64074e0f1026374064365b382154252c020c1b154311582a2e62332b5511,
      0x10000002b453e2b454561443c582d1e57395d475b59124d1507544f11410259213c02304833280c1a27613b4e05043e131856283b48194b141a5909441b0360345540204c4c,
      0x100000000302502581429253a37063a156238385d1a264a3f3a124e3d4805525b4e53560b1515260d454031134d4f5f3e450433246204025c012d162556392b3906411c0d622e,
      0x1000000000022410519154f490e4c25320a32353a612a5157010643313839243f42333d0d5a44496216205621450943005a2347435b606234462b5b1c56484009241c53623b6314
    ]
  | 19 => #[
      0x1003612091f00333a62213c5c1a2b36642013614b1f09224e0a1a011856314b5a373e01514b443e0f16513c572843602b3444033536492515510c2d590c21214d0510,
      0x1002f171d3424421445011e132a0f4156160b195f381b063342560805220b381b091f225329484c55231b325a45640b2c144604372f49221323291957212e2417020a53,
      0x100003464425a2e4357623e38453b5f454f34244e44513c4e5c055c183018051c052912122f1723014f1d21625b62092b221a562b352148330c595f5947114b3605152e16,
      0x10000004163142d0459314240622a04135e25632b5964070e2448482d4445543d1312625a0e61160a592d320f430f615e421f1f615960626306520a1b5a014e47484538145e,
      0x100000000472e241f5f5f2821262748470b5009505a3242092d37160854305b386338294c004638502b3b5d3f2013144420544a5217215564183f1f042664285349031c2c0e44,
      0x100000000000342095b531b1317250d2f620d575c3b1750432555510744510650375139622e380e170601393d64014606332662615b004d154a50514028050505086328564a0828
    ]
  | 20 => #[
      0x13d4853134e604b001e415b455d60404e375529275c49050a3b020a61060556074f2533212c4a301f5d4729275c4905074e5940284b143f075a2c511c44593a641d12,
      0x10033475d425e441500545e35183659395c3b31495234563f2e0b4c1a160d3807514a054220145c1c311217495234563c2e3c41321a22362d51181a083d3c1b3b4c2b4e,
      0x1000036302a144164534d5c2410591f0b421c23152c045f491d4e59421d47481d414915175c5d560b27540c362c045f461d4e1c17040b4f20122c30102c1c5e4f2b00085c,
      0x1000000422b035f3723532c0a3b0813320e2f5b450b604a01105b3633353e1109465d52214439642d091e533053604a63105b36371935232e422e33035d212b61445b0c2b32,
      0x100000000280d12244e3e0e2c372e13395c1d1b3f3f3d321337405323225f0808233f4c4459002d5d4f4c5c135d5d3210374053230f383701034f222519405917055a0b20050b,
      0x10000000000022f4a2b3806190849475a1d6423346405032200303c0c3e204c1749352d24391216161b385a1546324e1f00303c0c3e1a24032d571b3e21010b37293b5643492345
    ]
  | 21 => #[
      0x13a04592825443000323c26063b26402733626019572e560e18544a1a54571a5649550f305618512931373e5e0c4c554f5c5a47193f272e551d3f2848005a0c333637,
      0x1001122012b58420b0a2534452f3b5946063d272605144e3909102d622c1d1d595f2d284e58394f521156023627373f47324c0b075f21333b23525f504b6109510c5146,
      0x100003058214e335047400f50424b5a4d0006172540164a395b1c4b5219614a5a5514620a233a1a0803154f074b0a3447174d040243112f033615455611421e3c54173f1c,
      0x10000000b13212a52143318135724210f5e380148521401504c461b05162f3e4d576028211c4e2d1f0f1761262f371c080729311e164d03170e39481b0f06150b565450295c,
      0x1000000004108480c63131935503925124312464b3515513a174e403c33151a10202e452d3a64432430205a5762162e63263f4b40470308190758421710085c14440902465d02,
      0x10000000000513f1f0164525c5b5252575d632b200d14290934512544315b5a522c485153302561222d09171a00282c282a2e1a563b1548430a06225b1e0e4e521b460c04480b0e
    ]
  | 22 => #[
      0x1192854494a6326592d52363f0f094d0a400a1f3b6412512b37472333271334416324170a434b0d04133b5e100a16630231065313423927184411463035070626575e,
      0x1003605522c0d024136622010505e2c1f2164565a1f48101f3e644a6115230615214c014a23193652583d14095e582a155707060d0c0e615f47414e0b483b56302c4557,
      0x10000595414120233250260183906480d01191d16042d20534702010c304e2e12353702320f09195e561657433d37540662513a0a501b0024010b2a47204e311e4d4c2b2f,
      0x1000000061b281c0c1c265c124139540d1f2908424c2f21145b5051332b312b21584e3f1f50223b221b035d191f234a1e6408633e1718330605521b5d0a2c2d185d07015300,
      0x1000000001b493f604259474830453b194225094113325a1022105123511d095714022b531916603034473020610c0946402a63362f253a0020302b4b546056120f174b564344,
      0x10000000000351f2c1d203222301b31190b0a1519362d481e46425d0b29420a445206152b240b4a61524c161e5a1f281f072f505c5f103d2f5d1c4f114b281a215e194161062900
    ]
  | 23 => #[
      0x1580b0f33525d5c092d5342473246454a530c014c1132234b1e0209512914570c465a62552c095539053240104e4512094430110b1a1005454c58235e0a155159012e,
      0x100345501150706276259572c1004402d0c50304e3b1b285242431c3f1c094212535b0c3b2532504c221c0a2b270b2335535148313c42152a5b5a4716305f5238205a2b,
      0x1000040561e33501e2039153a385f2d57512d253f1446314212285e013c4b1660522e310c1d42115228535e614424052729234511601f094d02205b22632c110606642d02,
      0x100000054375339643c471a50181e4a512211011c3e1c146237385a2b5a591b530c152a5616120c5c15322307104b44435631034207181c032f261d4131222501321c4b180d,
      0x10000000043584a153b344c0e133941290707474d3a1b0614504e1a61402b0a3b52280e5a2800533c0e433b493e025118462b302f255c0a181a464d5e07111c1053292e480233,
      0x10000000000571946491206335b590a09051c590a465d1b47191362220b0b39391e3a5f2b15165f525a4e0d253136123855040a376207173f155c3b034311550456172f09384741
    ]
  | 24 => #[
      0x15f012f232b2e3437166437541f113c07111e26134f551d4d02441b3c3b2e001f476148124b26575c01080a053a2162524245011d07184a4c2001171d5907163f4d64,
      0x1000042470362244417240407564843343d321f511829545c3e1547284b37444b4646194b0012485515522410013036460b403003580a2d1d23030910442b09064d0464,
      0x10000442155293b0b444a060c0b114a411b1052633f444040053f1d562033275e3d07095f5b155115461b3f345b574634615b5618140926321424060b0c3d620540361d37,
      0x10000003922265d380b29002b3f5e0662634f6424095d1c552c573d08501f3c441e1d5b231d5d43114c1962504243120f565c20121f4f6059514308064b5c00003849516044,
      0x1000000003b1e1a620302450960374f2628185500360d391760045a5223081b1826371a602f0d481b456031051e5f0f0404111d6015644c3739151e2c0c32603e354d43610e5e,
      0x100000000002611642120221d2526504e344f452120564e3d342d0f385d552b3d035d325311504446271c543c031a120e13415924433803323261373a583c3d373f0a1841441b24
    ]
  | 25 => #[
      0x14e471f2a2b5d214b27600305255206052737492549323f07561a4e10431b321e1e16024f5e5e0d3e2f63613f612409165c17552112091615491c1449450463553d57,
      0x1001143235a3d5e524b0b2d3a403443372e1d301a374132453646571457003f475d310241561b155b0b4d352f5043240233405c024645402c1e245e4900396139490e14,
      0x100004b26161227571e5706365b55600c5d5a334d444a4c3c14173700326164355542460f3a6250172c5e06103519532c4b3d275b5e3c531f410423363a525e0a6247213d,
      0x10000005b58231523224627152c3e1c3b50484e1b11330352551f4126005d165b524a48300d3d570d155e4c141641574c295b43541e6345293e514f0f592951004361042456,
      0x100000000452e4633483f3f1e074148631a1613071b12002c3f5a5d121c5857083f28091e3836135a33562e4c2b400055095547112754365b063b455636022b2b051b101c610c,
      0x1000000000021531d3a501251421f0a1d0f4f5612443b1c25503a092a3e3d624e4d355f4a354257444c263f170f43115462423b065126282b115602095f2806385f2262232d3347
    ]
  | 26 => #[
      0x12a143323141d2e1402250329236459073726523a2640301e272a3e6057112f1815591c4c41515b183c6236555e342737571c4801214b0e1a48190111145c295f362c,
      0x1003b19602d194c5261245b18195c6106430353083300201959433e035e2432105540314d61224a34223f013949001a204225082d5b32534b105e053b44371a18093d18,
      0x1000002152b352217260137073b04223c210207600a323744343e59225543061836540e131f4d2d3145230e542e1c3330113f015a361e4a50543d044821020b353f603136,
      0x1000000110d3b2854511f3051482f26274f5d1f5e5e165c485c201d1d034725410445134f2314091c372d51133051641a641a5d60420f3e5e161b02402b1d4f2b3b3f3e160e,
      0x1000000001400414a154a3a2e233e3d0d1e261850633b0b5e040f614b2930495d543f24604e4b2630613a130d155e5b064f45162a54270b3f111a2662642f5147393e4b050028,
      0x100000000003f0408510c4200644f0338031a065f2c1e18203701014d645e0f4d54614d285262422e28581c125045272c332d2d1f380b284a57240753244b5f3024553760310942
    ]
  | 27 => #[
      0x11a1631003c3031543c3301631c48024d0b4146233262202e5d5e1406194e012d3f26061c0e565b4a182f61631a373509143c375c2f5c21475b5345042a2146250e00,
      0x1006437165d415e311e5b0b30053021473b551252190c5121354e2d0a50070b563c5f303c281254585444504f0d531e4f48071f55403c5e391c254f121b511835204048,
      0x1000060583e3b1d582e4f2a084a1b322443104c082540252c320c274e5c5a0206603f60151e58540a374918546005600c1a530651341725580a3a0125473725422b4e225e,
      0x1000000535b37110438093b550e185f403c5d593b2b2b375439093e35122f3827503f010a533a5d62592908523d57453542250852011c1e01063405320844316234483e2351,
      0x1000000005750041c09173a4e5d563a56054108631b2a484f0644561d246163204a64601d093217323c3b583254525e0a5c64490742550c0f561c251f13446044625358483d16,
      0x1000000000036371963542d3d0d23522d06225615432e623650511c092928646120220130604f2425354f043c155c2c62521e3b255a0b6425632518283e245047233b24215e1003
    ]
  | 28 => #[
      0x110644f433b44014d103e3022050b010e285a480643521b17032d0d58034b2b593b26223f2b1f37390a033d404b21565050492760075f180204134543241b332c5c64,
      0x100194e3d293941515a2618073938463153075a242e093345411c4f16512b0c355428493a1d351e2b132d255135602720142521514e5b142237020900093c19430e6119,
      0x1000015564e6129135616625c231312323558144e5744133e5d05145c0e41244f244f3456642c5b395f1c263f1334445c5357073d0d08023a2443070f1b3752335f185f62,
      0x10000005934141052090f2f5f0b3b5254042562350818182c413c585445175319064d12262c3e2a49023f481d583636011422613454243a4b5b5c1e111f405858434c346214,
      0x1000000006044114d08063818250c4127321c50492f3b395f4f5a111d4d0e4d22455e4b445b36642a4c4f090f4846022801330d2820546237354e3b172606103c1255214c0052,
      0x10000000000305c492e62612b38350b2e4a0b214e0a302e591100064d1721243b130b201d133d22021f2f444135020e4d0d00402f4d5c364a04293c4422453b5c0e3f3234176212
    ]
  | 29 => #[
      0x1000a3554462c131922063c13333a3e5464264e5749385a57021c395b102d5c1a0e3e3c4034220e004d413e070e49380864614b593e484a0c1b4c1e58192937540b38,
      0x100021f152b6360151023265b4154476109040249350c150b15622a0301350237070027111d39560b2f44220e185f282e28360a465d165f2c3f23452000051c29244756,
      0x10000594c421035460c3f2457340c402318075f271e631f1b2a1d5c5b4055463614285301561a4907352b46135601232650242b512218122b022b2d2409644e5230243c50,
      0x1000000144e0d4c3f0f3c2a02444f121b594c3a514f553d59634203631f4509125e4e6130080558532718451835081407014431150c1d153645152c4f401a4b2413404a4502,
      0x1000000003e5c4f051060194746633a334604041616275928512b64173150296328473f2d120042185a3856315f2506520a1d332758340806610a2c633d631927194d3e301947,
      0x100000000002759572b2a464a5b2815302503562939294a5f59061a2c26435652254c003e59392f560b6322340a533e040662584f52382e2e4b04462b613e30055204450f34322b
    ]
  | 30 => #[
      0x10f0c36521539473959154d46322d41571b5723560150001f5a2e501e23222218074b205e0a0510393552010e1a3c005c0d0156043851541740565b230b113e414e08,
      0x1005c2102304e1260502407404d1c333e3b0e4738120e171033291109220033045a3259064c1b50073b3e052a403d5d050d1209122b3c59263f262b0b170106330a6425,
      0x10000554b51011f5f251f1a3d37201b152548061918633e1b0a1e0d604b4c534f6050461342550e2f4d1e3f4a123161593a492e344632164c0f2d164312434a411a4a5120,
      0x10000002c51164f594b563b470c424d2a600d0c165252415f1a1f0c1761170d5b4d2d302f4a002d090a223f1e520b4a27466309582428581a3f3f1b12162b19295d5627142b,
      0x100000000341a1c0048531b39484a2c27422e2832623c254731285e62175f6261633e5317473861234b163d4d1f5235153e1e141720421d62321532621d1d5d1f4a305e241360,
      0x1000000000053335c5c1b3f0129374f2a3628534b531428242e1e200c232b315e455f4e564418513a222326291e3326145549180901200853273b48074325260201180324624b01
    ]
  | 31 => #[
      0x10a3b3c0c59244b27125648535d0108442924343c0a48055d3341370b195b051a46634f0b610c3764284c356454132a64281c5b633e393a3502514d203f42161d0020,
      0x1005a50225d460640254e51613057374a511123102c55145b194d3f0f0505052a20254d4c022b11133d2a065e0607433f083c304a4e1e0f554851320a17004345392c04,
      0x1000060361328632259225f07435f0d023814203c27163149174553382c192435132d0b3800572d115634641941033021480e2b56481e454634174f2d344743351a405a29,
      0x1000000014131624f5f3c2f52414d5724060b3f0f5f2024461e472a5c1b2d2d124f546330472656090925134b1d573c1c3233461f0506261c1848040e0b032637591d440708,
      0x1000000004b49295d62635e5644463a1f623e42280a122b3c1452111c0d07614213310c49294d51534a3b0914355c262d43023e0d04035f2d3e39010463314c53133715594d05,
      0x100000000004b6029441f5f3d304a15125542322a5736445e49021c572a1f1d054a2e140a4131255b4e0e1f300354404458250d2c4622360935375e3e1b125525003f605d446346
    ]
  | 32 => #[
      0x1465b4d291b272753534219334b534f240e2f2f4d5c20574a06492a604b5c614b1d3e2a223e4f3e434920040d4432101c184b2304444817094c3a61035a5b5d255d3c,
      0x1002b312d351f5963484151150c190b47503c2a3e301a1d135c462c30493b1647321f4e1b4f180d2a264d213b4b1c273e441c3721612e2628453545273f1f62511f3a01,
      0x100002b3245321460254e4d56274c392034143a334b18262625024e585f1f355d3e613f642c184e584127462d4958486201295b4a374329090b1b0b2c622c330a08390e4d,
      0x10000002e61174f254556544b62524156094f0f382f36121e283511542b5261122625362e49570816130d0e02466142230c1a605a14393512300f3b41371b243d443047531f,
      0x1000000005c393421521e420f5c0644025a625c503c445e332c2c45081b08255a62124e281e51463d222d3b554e16080b5e5e333f431e284d002653634e314828075710231c62,
      0x100000000001b074e6364240332401702244b3d12162c590b59351b63192360533e295c592d31623e48215a12163a1264391a633c3a381d2b07395f22335d520a5933621d0d0a39
    ]
  | _ => #[]

private def localOpsRows : Array ℕ := #[
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3a393b38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f302e312d2f2c2d2b2e2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3e3d3f3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3a393b38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f3f3e403d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333332343132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3b3a3c393a38383739363635373435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e2f2d302c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x414240413f403e3f3d3e3c3d3b3c3a3b393a38393738363735363435333432333132302a2f312e302d2f2c2e2b2d2a2c29292828272726262525242423232222212120201f1e1e1f1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000
]

private def localPickRows : Array ℕ := #[
  0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3a3b39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a30312f2d2e2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403e3f3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3a3b39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x44444444444442413f403e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4444444444444241403f3e3d3c3b3a39383736353334322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3b3c3a38393637353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x4444444444444241403f3e3d3c3b3a39383736353433322a312f302e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4444444444444241403f3e3d3c3b3a39383736353433322a31302f2e2d2c292827262524232221201e1f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
]

private def block0 : Block where
  rowStart := 0
  rowCount := 162
  colStart := 0
  colCount := 150
  ops := 0
  pick := 0
  tags := 0

private def block1 : Block where
  rowStart := 162
  rowCount := 54
  colStart := 150
  colCount := 48
  ops := 0x2f322e312d302c2f2b2e2a2d292c282b272a26292528242723252226212420231f221e211d201c1f1b1e1a1c191b1819171816171516141513141213111110120f100e0f0d0e0c0d0b0c0a0b090a080907080601050704060305020401030000
  pick := 0x3231302f2e2d2c2b2a292827252624232221201f1e1c1b191817161514131112100f0e0d0c0b0a090801070605040300
  tags := 0xffffff2f2e2d2c2b2a292827262524222321201f1e1d1c1bff1a19ff1817161514131210110f0e0d0c0b0a0908070504030201ff0600

private def cert : Cert 24 33 41 6 where
  px t := xRows[t]?.getD 0
  py t := yRows[t]?.getD 0
  pz t := zRows[t]?.getD 0
  free k := freeRows[k]?.getD 0
  basis k l := (basisRows k)[l]?.getD 0
  localOps k := localOpsRows[k]?.getD 0
  localPick k := localPickRows[k]?.getD 0
  blocks := [block0, block1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def localVerified : Verified (cert.localChecked) 33 := by
  let p := Verified.start (cert.localChecked)
  iterate 33 let p := p.step (len := 1) (by decide +kernel)
  exact p

private def selected0 : ℕ := 0xa09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a88878584838281807f7e7d7c7b7a797877767574737271706f6d6c6a696867666564636261605f5e5d5c5b5a59585756555452514f4e4d4c4b4a494847464544434241403f3e3d3c3b3a39373634333231302f2e2d2c2b2a292827262524232221201f1e1c1b191817161514131211100f0e0d0c0b0a090807060504030100

private def rawMatrix0 : Array ℕ := #[
  0xe000000040000002100000056000000070000000e0000005f00000054000000010000003900000039000000420000000a000000380000004e0000002500000026000000060000001b0000003e0000005b0000000e000000550000003f0000004e0000005b0000005d0000001100000058000000610000003c000000540000000300000059000000570000001d0000005d0000005800000044000000350000000e0000004f0000004000000021000000180000004f0000005a0000003f0000004a0000005e000000180000000c00000043000000460000003e000000270000006100000052000000160000005f00000020000000220000003c00000057000000150000005d000000380000004c0000003a000000150000002c00000028000000190000004e000000390000005a0000002c000000140000002c000000380000003a0000001e0000001f0000005a0000004b0000001e0000006300000022000000350000005b000000130000002b0000005a000000550000005b000000490000002d0000004b0000003b0000003b0000005a00000056000000210000004e0000004f000000440000002c000000580000000a000000450000002a000000210000000d00000063000000440000004f0000001700000061000000020000003b000000110000005c00000027000000380000002a00000052000000160000000d0000004b0000004b00000062000000200000005200000049000000100000001e000000010000005b00000010000000040000004d0000004300000034000000080000003c000000020000001d000000600000002500000001,
  0x3a0000001f0000004f0000000a0000001d0000003a0000005f0000005400000001000000390000003900000042000000010000002e0000001c0000002200000018000000290000000a000000080000000f0000005000000018000000390000001b0000005200000005000000020000002e000000350000000a0000000e000000330000006300000041000000590000001d00000055000000060000004900000019000000040000003d0000005d0000005600000027000000460000003100000022000000230000005200000029000000450000003600000052000000130000000b0000001b0000005b00000043000000550000005400000047000000070000002800000004000000150000004f0000002f00000047000000430000000f000000170000006000000008000000020000005d0000004f000000050000005900000002000000080000000f00000018000000110000001b0000004f000000470000004e0000005c00000017000000440000005d000000470000003900000063000000070000004f00000051000000510000000e000000410000005d0000001b0000002700000008000000170000002e000000480000000c0000003c0000004c000000210000001a000000490000000f0000002c00000043000000110000002f0000001c00000003000000580000000f00000057000000280000005e0000001c0000002d0000002d0000004f000000640000002b0000004a0000000100000041000000130000000c00000055000000610000001800000022000000310000005d000000430000002e0000003d000000570000002b00000017,
  0x5f00000028000000250000001500000013000000170000001d0000006300000061000000080000002c0000003e00000041000000400000003f0000003400000007000000140000005c000000520000001500000058000000340000002f0000001f0000003d0000000b00000003000000470000004a0000002b0000001b00000047000000260000000b0000000800000012000000300000003b0000001500000029000000560000004600000049000000230000002b0000001d0000001b0000004c0000005700000039000000630000003e0000005c000000550000005a000000030000002800000020000000040000005f0000001d00000062000000640000001f00000048000000070000001e000000300000004c0000001f000000470000005c00000024000000040000001d000000480000002f0000002c0000006100000061000000060000001300000056000000100000005c0000000300000015000000300000002f0000001100000005000000120000000800000050000000590000001a000000420000001b0000003d00000060000000110000002f0000002e0000004a0000001b0000000600000032000000300000005b000000240000000300000013000000360000005d000000180000001a00000058000000510000000a00000054000000080000005700000058000000090000000b000000550000005b000000600000003a0000000100000034000000190000005d0000002700000047000000620000003400000023000000200000001800000008000000180000000400000026000000260000001f00000046000000320000003f,
  0x25000000040000004200000046000000240000001f0000005a000000150000005a00000002000000310000003e000000620000002f00000059000000460000001500000012000000340000004800000058000000380000000e000000530000003500000060000000190000004d00000002000000390000000c0000002b0000005500000062000000620000002e0000000a0000002e000000000000003f000000350000004c0000003e00000031000000280000000f000000140000000900000060000000110000005500000010000000550000001d0000001c0000003f0000000d00000063000000060000000a000000300000003500000052000000530000002b0000002900000058000000570000005b000000240000001a00000027000000290000005100000012000000640000003a0000002c0000003f0000000b00000040000000270000000c00000020000000020000006300000015000000480000001d000000480000000200000053000000510000001300000018000000160000001000000046000000010000005a000000550000004b00000021000000240000004600000034000000330000002100000013000000620000001c0000000f000000530000003c00000052000000430000003500000050000000540000003d0000002a000000370000001300000008000000590000005b0000000c0000000800000029000000180000001b0000004b0000004700000016000000620000002b000000640000002e0000003300000055000000240000002b00000031000000170000003600000029000000260000003c000000340000005c,
  0x2e00000043000000240000005c00000039000000350000002b00000042000000570000005a0000001f0000000900000043000000560000004f0000005400000032000000120000001b000000300000001d0000004d000000220000002a0000000f0000002800000062000000180000002a000000460000004c00000010000000330000005c0000004100000017000000570000002e0000005b000000350000002f00000006000000070000002c00000003000000220000002e000000340000006100000034000000300000003d0000001a000000350000005f000000590000004f0000004d0000006400000032000000130000002d00000057000000000000002e0000000b00000030000000030000002e00000041000000490000003f000000590000001c0000002d0000000a0000001f000000180000003b0000005b000000110000001b00000018000000190000002a0000000600000028000000540000003d000000240000006300000007000000010000001100000025000000210000005b000000310000001b0000004b000000250000000f000000350000005400000023000000570000005f0000004b000000520000002f00000059000000260000005b0000005f0000005e0000002b00000004000000310000000c0000000a0000003100000030000000320000001a00000052000000460000001300000032000000040000004f000000250000002d00000015000000530000005400000030000000530000002a000000440000005d00000013000000300000004300000045000000300000003e00000057000000100000002300000016,
  0x430000004e00000034000000200000002d000000300000001e000000320000002600000016000000070000003e0000000900000009000000050000004e000000500000000500000008000000630000000c000000070000000d0000003200000024000000030000000e0000000800000033000000590000002500000034000000060000000e00000007000000570000000b000000340000003e00000010000000620000002a000000420000000700000017000000240000001e000000460000001c0000003f0000002e00000026000000200000006400000060000000550000003d000000570000005400000014000000370000005c0000002c000000250000005e0000002f0000004200000028000000270000000d000000460000000e0000002e00000017000000190000001c000000270000000e0000002700000049000000040000002000000062000000240000000b0000000a00000036000000400000005800000009000000280000000d0000004500000017000000000000002b00000047000000310000000700000015000000280000000e000000140000001e0000001d000000210000004400000053000000270000004b00000034000000290000000f000000270000005400000017000000480000005c000000570000002a0000002a000000300000002c00000059000000060000003c0000004a0000004d0000004c00000037000000520000005e000000140000000b0000004900000013000000350000004d0000005e000000510000003e00000055000000150000003200000016000000120000001e000000550000004a00000054,
  0x1d0000000300000050000000230000003d0000002a0000004f000000640000000500000043000000460000001000000052000000160000004e000000090000002e000000150000005600000018000000240000004b0000003d00000041000000050000002d0000003a0000005d0000004e00000013000000060000000f0000003800000056000000050000004900000020000000180000004f0000003200000059000000080000000400000043000000600000005f0000000c000000390000005c000000010000006000000017000000290000000b000000080000002f0000000d00000009000000340000003a0000004e0000005d0000003500000045000000580000002a00000038000000630000001000000009000000520000002d00000043000000160000001a0000003e0000002c000000360000004d00000064000000380000004700000003000000110000004d0000004c000000550000003a0000001f000000390000001c0000000700000013000000060000003e00000061000000530000000a000000530000000100000022000000020000001b000000600000000f0000000900000016000000160000005b0000003c0000001d000000570000003d00000044000000550000004600000051000000020000005e0000001700000014000000270000001a000000000000004a0000001e000000080000000f00000032000000070000002d0000004f0000001a0000004800000040000000160000001f000000360000000c0000004e000000430000000a0000000a0000003100000052000000170000000a00000016000000460000003f,
  0x48000000260000000c000000200000001b0000004d0000005f0000005c0000002f000000000000003c000000160000003200000000000000100000005c00000002000000630000004f000000580000004b0000002b00000026000000480000003b0000005c000000290000003f00000002000000440000003500000001000000420000006300000007000000630000001b0000001c0000003900000043000000420000002a0000000b000000300000005800000038000000350000006200000062000000570000006100000055000000310000000d00000058000000520000002500000014000000140000005600000022000000430000002c0000001c0000005c0000000500000040000000270000000d0000000b00000037000000070000000e0000004c0000001700000050000000640000003e00000015000000100000000f0000000300000026000000330000001f0000003300000030000000530000004a00000055000000320000002200000002000000160000003700000052000000490000004e0000003d0000000e0000004e0000000a00000016000000150000005200000043000000390000005e0000002e0000000f0000003d0000003c000000010000004a00000047000000170000000e00000026000000200000004e00000005000000280000001a000000490000003a0000004c0000004f0000004700000059000000200000002e00000037000000630000003a0000003c0000004e0000001a000000390000000f000000020000004b000000560000004a0000005e000000360000003500000009000000020000002700000005,
  0x4b000000480000004d00000061000000200000003e0000003e0000004c0000004300000026000000520000000c000000460000001100000039000000070000004e000000400000002200000043000000390000000e0000005800000027000000620000005c0000000b0000002e0000000200000000000000220000002a0000005000000052000000230000002a000000310000002b000000420000005d00000038000000120000004f000000480000003f000000070000000d0000001d000000170000001c0000001c000000480000003900000061000000300000000c0000005f00000005000000150000005500000014000000460000003b00000052000000260000004f000000200000004c000000090000000b000000610000002f000000640000002600000058000000250000005a0000000500000063000000060000001100000027000000080000005a00000000000000250000002b000000330000005e0000003400000063000000520000002b000000380000003a00000010000000400000000d0000000b000000080000001e0000001c0000002600000030000000090000003e0000001300000021000000510000002d0000006100000004000000600000001f0000000800000002000000400000000d000000110000002e000000000000005700000020000000440000004600000032000000350000002b0000004b0000004c0000005d000000460000002a0000005d0000001a0000002000000044000000380000003a000000480000002e000000110000000800000064000000410000002000000016000000570000003f00000030,
  0x400000060000000020000003a000000070000001a000000620000005f000000370000001a000000120000001100000032000000590000002600000034000000610000001a0000000e0000001a0000002f00000035000000640000002c0000003f00000036000000210000003f0000004e0000000b0000000a0000002a000000310000002f0000003b0000002000000019000000450000001f000000510000002b0000005f0000000d0000001a000000050000003e00000041000000480000002800000012000000150000000800000003000000520000000c0000002e0000002e00000030000000580000001f00000025000000180000004f0000001c000000490000002b0000002f0000004100000021000000380000002e000000470000004e000000180000000a0000002b000000560000003f000000000000004d00000041000000350000001d0000005700000002000000620000000f00000045000000220000004e0000001500000043000000350000000900000057000000640000003600000007000000410000002f000000060000000c000000260000001d00000051000000160000005f00000021000000470000003c0000004c00000043000000320000006100000002000000520000005300000005000000540000005500000037000000540000002000000013000000120000002b000000270000004c000000020000002c000000250000000f0000005b000000490000001c000000470000005b0000000d000000210000004d000000240000004f000000000000004800000037000000590000004600000044000000160000001e,
  0x2f0000000300000020000000600000000a0000003f000000360000005a000000240000003f0000002d0000001f0000003f0000000500000028000000170000005f00000039000000030000001c000000000000003c00000021000000070000005400000062000000120000006000000047000000040000001f000000640000002400000058000000250000003e000000620000001f000000560000005e0000001a0000001d0000005f0000002f0000000d000000520000002000000033000000010000003a0000001c00000017000000550000001300000046000000040000004400000051000000180000005d000000560000002d00000003000000430000001b00000046000000420000000a00000018000000550000002a0000000000000011000000530000000c0000003f000000090000005800000038000000020000003a0000000c0000004c0000005e0000002e000000070000001b000000280000002b0000000400000038000000280000000e000000190000000f000000040000002700000017000000640000000d00000052000000290000001d0000004d0000003400000031000000180000000900000043000000410000000c00000017000000570000000a0000005c000000580000006100000055000000580000000e000000640000006400000034000000200000004600000052000000560000004e0000001c00000013000000180000000d00000023000000540000000d0000000a00000022000000060000005c000000580000002e000000350000000d0000003b000000220000002e00000064000000190000003b0000003c,
  0x3700000015000000510000001b00000021000000530000001b0000003900000049000000380000004200000008000000180000005000000022000000040000005e0000001000000041000000470000001f0000003f0000002a000000430000002d000000540000001c0000001d0000000b00000011000000220000001a000000350000001700000027000000150000003e00000045000000020000003900000002000000140000003c0000002100000034000000170000003d0000004b00000063000000200000001b00000000000000410000004000000064000000090000000a000000090000004200000022000000360000001f0000000200000037000000190000005a000000580000005b0000002600000048000000010000000800000031000000570000000d000000430000004f000000400000005c000000390000004e00000031000000620000004b0000004600000023000000380000001a00000053000000580000004d00000064000000190000000b00000052000000420000003c00000050000000090000000900000017000000020000001b0000005c000000250000003800000002000000200000004800000018000000180000001b0000003e00000032000000240000000e00000040000000460000004a0000000e0000004600000019000000320000001500000055000000440000001a0000001a0000000600000054000000460000004f0000003a000000220000001200000045000000010000001d0000000800000010000000260000001f000000190000001d000000560000003b00000025000000320000003800000002,
  0x5f00000023000000440000000a00000036000000160000005f00000027000000320000000f0000004e0000004c000000280000001c0000004a00000003000000080000004f0000006300000053000000250000004c000000640000004200000021000000080000004100000048000000220000004f000000630000000f00000043000000440000005800000011000000100000004f000000640000003f0000002600000034000000010000001800000033000000000000004a0000004f0000004d0000005b0000005f0000000200000018000000040000001f000000500000003e0000005b000000100000000900000011000000580000000a0000001b00000064000000560000005b0000001d0000004c00000055000000030000002e000000490000004d000000590000002d0000003c000000550000002a000000170000004e0000005d0000003d0000004000000026000000570000003f000000450000000d0000004c0000005900000029000000380000004600000020000000230000001b00000031000000120000005b0000001d000000510000005e000000430000002b000000370000001d00000041000000130000000400000050000000470000004c0000003b0000003e00000029000000130000000d0000003f0000005c000000590000001a0000001100000059000000000000004c00000035000000350000003f000000210000005b0000004500000050000000020000000c00000032000000120000000d0000004100000016000000110000000400000047000000440000005b00000018000000060000005c000000300000002d,
  0x4a00000050000000340000006400000019000000110000000e000000540000005a0000001c000000200000003b0000005100000031000000140000000e0000001900000057000000110000002a0000003a0000005c00000039000000310000002b000000230000002a0000001d0000005d0000001900000058000000170000002e0000005e000000330000002f0000000500000043000000250000002300000062000000520000004c00000009000000060000004c00000059000000460000003d000000190000002f0000000c000000440000003700000050000000430000003c000000510000003c00000027000000010000000e000000410000005700000044000000050000006200000062000000140000003a0000001f00000058000000180000002f00000053000000550000000b0000001600000041000000070000002f0000000a0000002a000000440000001f0000005c00000007000000420000003f00000015000000200000004e0000003900000029000000500000005e0000001100000053000000120000005e0000002f000000490000004c00000038000000340000002b0000001d0000003300000041000000540000003a0000004000000004000000510000000600000046000000530000002200000049000000490000005a0000002900000040000000530000003200000018000000590000001c000000070000000e00000003000000260000005b000000070000002a0000005d000000320000002d0000003500000050000000490000002d00000041000000430000000d0000004f0000002c000000570000001b00000034,
  0x4f00000013000000590000004e000000570000001400000035000000280000000d0000002a000000290000003e000000440000003300000062000000540000004700000056000000210000005f0000001b0000000b00000027000000310000004f0000004f000000270000000e0000000400000005000000320000004f0000003b0000000500000006000000580000001a0000004f0000003b000000630000003b0000002c000000620000006300000037000000380000003600000015000000440000006100000006000000000000001b000000630000001f0000000400000015000000170000002e0000001a000000460000004c000000510000005b0000002200000042000000310000002a0000006400000032000000180000002c00000032000000480000006400000058000000290000002a0000001b0000001e000000300000003f00000021000000140000005a0000005d000000490000004f000000390000001b0000005e000000070000000700000014000000590000003e000000620000000600000015000000200000000a0000003d0000000a000000400000004700000022000000450000004a0000001f000000270000005d000000530000000e000000380000003c000000500000005b0000000400000059000000570000004d0000002c00000057000000620000002f000000430000003900000004000000270000003a0000001500000048000000500000002a0000002c000000280000004a00000005000000150000005e0000005b0000003e0000002900000040000000140000004900000021000000100000003700000060,
  0x28000000120000004e0000005700000061000000270000004f0000003c0000001c000000320000004c00000051000000560000006200000058000000640000005f0000005800000060000000630000005b0000004a00000007000000200000005c0000002b0000001200000060000000110000003e000000590000000e0000000e000000320000002a00000038000000640000003000000045000000050000003c000000560000004d0000003d0000001300000059000000600000000d00000013000000150000002a0000000b00000002000000590000003000000062000000540000005e0000000c00000049000000130000004f0000000c000000360000002900000010000000410000000b00000015000000550000001b00000050000000570000002c0000000300000057000000170000004e0000003200000063000000340000002a0000004700000049000000450000003800000029000000570000004e000000360000005d0000006100000047000000120000002d0000005f000000140000002900000041000000160000002a000000160000000f000000450000001f00000061000000170000002d000000450000004c0000002a000000100000001d0000001b0000000b0000005d00000036000000090000005b00000005000000570000000f0000001600000017000000180000003e00000062000000070000005f000000390000002200000060000000500000004a000000360000001f000000530000001000000024000000630000002d0000006100000060000000550000004c0000001b000000090000005e0000004e00000000,
  0x5b0000001900000028000000400000001d000000380000005900000058000000230000004c000000090000004b0000004f000000350000004e0000000a000000410000004c000000280000001a0000000400000012000000220000004f00000053000000470000003a000000620000002f0000000600000050000000630000005900000029000000440000003c000000260000002d000000470000000e0000000200000037000000090000003e0000001600000051000000370000001c000000500000000b00000050000000250000006000000007000000420000003800000019000000150000004f0000002d0000001100000016000000400000000a000000520000005b0000005e0000004c0000003a0000001500000028000000550000001800000018000000170000004400000061000000640000001a00000043000000590000001b000000140000001a000000350000003a0000000f000000010000003500000013000000360000005a0000004f000000140000001f0000001100000046000000600000003e00000011000000190000004900000045000000070000000b0000005a0000006200000008000000480000004500000062000000410000001800000062000000300000005d0000005d0000000c0000002f0000000f0000002e00000011000000240000003800000021000000280000005f0000005300000040000000510000003e000000130000002d000000590000003f0000000c000000230000005c000000510000004c0000005f00000056000000470000004c0000005600000026000000410000001d0000001a0000000a,
  0x190000002500000041000000200000005f00000049000000080000000000000030000000300000000f0000004e000000290000005600000035000000410000001c00000050000000210000003c0000001c0000002c0000004100000053000000360000003b000000260000000900000026000000480000004a0000003e0000000b00000004000000310000005300000034000000050000005200000057000000200000002d0000002200000013000000340000001e0000001f000000400000002e000000270000002c0000003000000047000000220000001a00000017000000410000001d0000002200000044000000220000000d000000100000000b000000290000000d0000005200000062000000280000002300000035000000120000004b0000005e0000005b0000005f0000000f000000460000003500000049000000520000001700000016000000290000002600000032000000520000004d0000003e0000002e00000023000000550000005500000034000000030000000700000013000000160000002000000005000000530000005a00000002000000310000002e00000025000000640000002c0000004f0000002a00000039000000540000005d000000250000001a0000001d0000005300000002000000520000002b0000001a000000190000001c0000001800000003000000510000004f00000059000000000000005400000018000000620000004a0000004c0000001600000003000000170000004a0000001700000018000000000000001b0000005a000000160000000000000023000000260000005a0000004c0000002d,
  0x8000000170000004d000000480000002b0000001b00000016000000630000001800000037000000190000005f00000030000000370000001b00000051000000290000004a000000640000001300000027000000610000001c000000500000003900000042000000100000002900000049000000550000002c000000560000000500000000000000270000004e000000390000006100000010000000130000001300000035000000420000000b0000003700000047000000550000004d0000004e000000530000003f0000002300000038000000640000004a00000041000000620000002a000000460000002a000000400000002a00000012000000250000001d0000005e00000024000000030000002200000056000000100000006000000036000000290000003e000000530000005f000000310000005100000050000000310000000d0000003c0000002a000000610000002900000033000000380000002d000000290000002a00000037000000140000001a0000002f000000030000004a000000440000004c000000270000005e0000001300000008000000190000000a0000001a00000035000000330000000f0000006400000052000000020000002c000000280000005400000001000000190000000f0000004b000000050000002600000041000000640000000f000000630000005e0000001f00000057000000150000004d0000003a0000000400000014000000050000001c0000002a0000002b000000260000002c00000051000000140000001d000000290000005a000000530000000900000064000000560000000a00000058,
  0x150000005e0000001a0000003700000027000000500000003e000000410000006200000022000000560000001100000027000000640000005d00000049000000310000004100000012000000340000003f00000060000000530000005b00000015000000100000001c0000001000000056000000260000000d0000002b000000490000002000000033000000350000003100000003000000400000000f0000001a00000056000000220000002b000000430000002c0000004f0000000a0000004a00000036000000470000003e0000001800000044000000030000002c0000001a000000490000003500000040000000440000004100000020000000120000005c0000002400000038000000270000000a0000001a000000160000003b0000004d000000300000001400000006000000030000005b0000002300000052000000430000002f000000150000001b000000290000004c00000007000000220000002000000005000000000000005c00000053000000020000000600000033000000420000003700000053000000510000004600000016000000450000003700000053000000640000001600000003000000450000002400000012000000490000001f0000002500000018000000020000005d0000004a00000058000000220000003b000000210000001b0000003a00000010000000100000001a0000000d000000120000006000000002000000100000002b00000047000000470000006400000005000000530000004500000034000000300000003b000000140000002d000000450000005300000025000000130000003d0000001f,
  0xe0000000800000046000000100000002b000000570000000f00000044000000560000001b0000005a0000000d00000007000000260000002400000039000000320000000e0000002f000000270000003f000000630000001500000047000000240000005c0000005a0000001d0000002b000000330000001100000002000000120000004d000000430000004c0000005400000029000000440000004b0000003400000031000000280000002d00000049000000220000002c0000005e0000001f000000350000003a000000380000000100000002000000000000003400000005000000490000000b0000001100000056000000260000006000000011000000280000001b000000110000000f0000005f0000004500000041000000030000001f0000005e000000270000001a0000005a00000056000000440000001c0000001a0000002200000009000000010000000f0000005600000022000000200000004f00000050000000530000001b0000002e000000190000002200000062000000280000004000000009000000300000004e00000043000000090000003f000000310000004b000000370000004c0000000a00000051000000410000004300000006000000100000004e0000005e00000056000000060000003d00000045000000100000004e0000003b0000004600000018000000140000002e0000004a00000063000000620000000200000053000000350000000b0000005a0000005c00000051000000590000001c0000006000000010000000230000000e0000000c00000007000000490000001a0000003a0000000300000050,
  0x30000005f0000004b0000004300000056000000190000001c0000003f0000003a00000062000000600000000b0000003d000000240000003a000000360000004c000000240000001800000052000000600000002c000000030000004200000014000000470000001100000052000000480000002a0000001b0000003800000012000000170000002c0000003b000000170000001000000019000000540000002d00000047000000470000000700000001000000210000002a0000004f000000630000006300000023000000580000004d000000530000002b000000020000004f0000004d0000002600000048000000090000004600000011000000280000003b000000430000002e00000022000000000000002600000024000000060000000400000007000000200000001900000035000000350000000a0000005400000003000000430000001c0000000b0000003e0000000a000000150000004c00000004000000020000003500000034000000640000002a0000001f000000500000003900000008000000150000004d0000001e00000033000000120000001a0000003400000030000000190000002f000000190000003c000000370000000d000000270000003b000000110000003c0000003b0000002c0000002f00000034000000620000005700000029000000020000003a000000610000004c000000420000001a0000001000000000000000440000003400000018000000240000002500000055000000020000004f00000004000000170000003e000000450000003900000030000000240000006200000049000000570000001f,
  0x640000005e0000001800000022000000370000001c00000033000000580000004b000000410000001b0000003b0000004b00000034000000120000002b000000340000000800000013000000510000000900000003000000510000002800000064000000490000005e000000370000004c000000580000006000000027000000090000004c000000340000004e000000320000001b0000003d0000002000000018000000410000001b0000001f00000004000000370000003e0000000c00000057000000330000003d00000062000000390000005f0000001d00000061000000600000003e0000003d00000042000000600000001400000005000000070000002300000006000000550000005e000000090000001f00000007000000390000003b000000250000003100000013000000540000004f00000041000000370000000f000000210000005c00000024000000540000004500000014000000360000003c0000005300000005000000500000001f0000004600000058000000500000002000000053000000210000005d0000005a0000002b0000004d000000000000003a0000003b0000002d00000056000000300000005d00000003000000620000000500000061000000380000004d00000056000000230000000a000000320000000e000000230000000e000000390000005e00000009000000240000003d0000001c0000001c0000000a0000005500000050000000000000004c00000006000000420000000c000000240000003b000000340000003c0000003200000036000000360000005100000023000000000000005b0000002f,
  0x6200000022000000490000005a000000040000005900000051000000360000001a0000004c0000002e0000000e0000003f0000003c0000000f000000030000002000000016000000580000001400000017000000260000000d00000001000000500000003a000000240000005b000000350000005600000061000000570000003c0000000f00000020000000210000000900000057000000170000004500000027000000430000005700000062000000240000004c000000370000000f0000002a0000002b0000001f0000003b00000003000000450000000e00000037000000450000000a0000001e000000140000003b000000290000005300000026000000110000002b0000003c0000001f0000004e000000620000003f0000002900000009000000480000005a00000042000000410000000d000000330000004f000000510000004c0000004b0000004d0000004a000000280000005e0000003e00000005000000140000000b0000005a0000001a000000020000003b00000043000000030000000300000047000000310000001400000053000000430000000a0000006100000016000000170000003d0000004d00000015000000620000005a000000430000001e0000003e000000390000001e00000021000000280000003b0000000f0000004e0000004c000000480000005b0000000e000000590000003b0000002900000056000000100000003c0000005c0000003b0000001a0000000900000032000000420000001f0000001c0000004800000028000000190000004b00000032000000100000005a000000200000001e0000005d,
  0xa0000001e00000034000000530000003b0000005d0000005000000027000000400000001600000007000000150000004c000000020000005200000014000000190000000f000000360000002700000024000000550000004f0000005c0000000000000042000000380000004a000000020000004100000055000000540000001b000000600000000e0000002c0000003400000056000000410000001c00000058000000190000005a0000006000000046000000580000000800000064000000480000005400000032000000240000001f000000400000002c000000440000003d000000370000000f0000000600000044000000010000000d0000005e000000190000001f0000000c000000410000000d000000450000004c00000056000000410000005f0000003b0000004a000000130000001d000000450000004e0000001b0000005c0000004000000032000000580000000c000000410000005e0000006400000024000000240000002c0000002a00000004000000220000001d000000390000002f0000000800000042000000210000002000000035000000090000004b0000003b000000000000005c0000001e0000000400000045000000320000002d0000005a00000062000000340000000c000000110000002f000000130000000f000000450000005f0000002c0000003e0000000b000000190000004700000041000000020000003900000060000000330000004e00000012000000520000002c00000023000000280000001a0000004a0000002c000000640000002a0000005e000000630000001b0000002d0000006000000052,
  0x10000000620000005e0000003e0000005e0000005b000000580000002f00000023000000250000003f0000001e000000000000000000000000000000000000000000000000000000610000004b0000000d00000045000000330000002d0000001e00000014000000240000001c00000024000000320000000a00000056000000640000001c0000002f000000300000001e000000470000004d000000050000005e00000030000000570000003d0000000b000000180000001f00000049000000490000000e000000360000001f0000001700000059000000050000002e000000150000001200000031000000540000005d000000230000005e00000018000000440000001000000003000000440000004900000049000000600000004e0000002d0000003000000041000000150000002d00000007000000560000004c0000004f0000000900000049000000430000003e000000500000002f000000280000004a00000058000000300000005b0000004c0000000c0000002e000000070000000a000000630000005e000000130000001300000043000000520000004f0000005b0000002f0000004d0000000e000000610000005f0000000f0000004100000016000000340000005b00000012000000410000000f000000330000003400000059000000230000003000000048000000210000004d00000025000000440000005a0000004e0000003f00000015000000560000006300000033000000540000003e000000090000001e0000002c0000005c000000080000005b000000390000005c0000004200000055000000000000005100000021,
  0x55000000030000000700000027000000070000000a000000250000004c00000030000000130000002e00000046000000000000000000000000000000000000000000000000000000270000000100000032000000090000002100000029000000410000004d0000004e0000001b0000004e0000002900000037000000450000002d00000035000000060000003e0000003300000032000000280000003b0000004f000000150000004500000018000000360000001a0000002a0000002500000006000000620000004b0000000f0000003c000000110000003200000038000000080000004f000000560000002000000039000000290000000c0000001f00000047000000580000005c0000006300000054000000540000000f00000045000000450000000d000000420000000c000000450000000400000053000000470000000e0000001f0000001b00000028000000340000001c000000480000000e0000002400000033000000540000002100000020000000150000001e000000580000003b000000450000005a00000001000000010000003e000000520000004f0000005b0000002f0000004d0000000e000000190000005800000053000000170000000e0000004f0000001b0000000c0000004d0000000a0000002200000001000000130000003600000019000000580000004a0000002600000039000000480000001800000029000000250000002e0000005d0000004900000007000000410000003c000000190000001d000000380000003e00000001000000180000002d000000640000002900000058000000000000000900000047,
  0x550000002d00000050000000580000002a0000004500000054000000460000000800000050000000580000002000000000000000000000000000000000000000000000000000000020000000040000003f000000640000000a0000001d0000005f000000270000000c000000150000001000000026000000200000004500000060000000300000000e000000130000002b000000090000002a0000000e000000150000000b0000002300000058000000200000005b000000110000003c000000060000001b0000002e0000003400000033000000220000004d00000060000000120000000b0000003b000000620000002e00000001000000140000004000000005000000530000001c000000410000005d0000001e00000026000000390000000600000036000000010000005f000000550000004d0000003d0000000900000024000000200000003100000028000000410000005b0000001e0000003e0000000c0000001f0000004f00000045000000480000001e0000005c00000057000000440000004700000009000000580000001f0000002c00000025000000000000005600000029000000550000003c0000004600000008000000200000001c00000002000000480000002500000002000000150000003a00000006000000600000005500000046000000310000002e00000035000000170000000500000047000000230000004a000000530000000c0000004d000000350000001b0000000f00000035000000290000001c000000530000000f00000026000000540000004600000007000000620000002f00000031000000430000003d,
  0x3000000490000005a0000004600000053000000210000000d00000045000000190000005600000040000000160000000000000000000000000000000000000000000000000000003a0000002400000056000000330000001a000000240000005400000056000000280000003d00000011000000640000003b000000320000001b000000140000004c0000003300000059000000020000001e0000005200000008000000070000004800000001000000630000003a000000150000004b00000000000000290000002d000000150000003f0000001c00000033000000470000005a00000030000000530000004d0000001e00000057000000040000003b000000560000002000000022000000530000000b00000004000000010000005400000010000000000000003a000000560000001700000010000000640000003f0000000200000043000000540000002500000059000000590000001e000000530000001a0000005b000000530000002f000000340000005a00000047000000640000003f0000005f00000047000000640000001e0000004f000000170000000f000000180000003d0000006200000005000000620000005e000000620000005e000000250000002a000000090000001f000000000000004400000015000000150000003f0000003500000049000000220000000e0000001c0000002d0000002c000000540000005100000001000000460000001b0000002400000060000000450000001c00000057000000370000003f0000005700000005000000500000001e0000004f0000004b0000003e00000014000000320000003e,
  0x4100000052000000210000004d00000039000000550000000800000064000000390000006200000012000000460000000000000000000000000000000000000000000000000000005c0000003e000000030000005d000000130000004b000000470000004d0000004a000000180000005c000000480000005300000035000000330000002800000007000000050000000e000000030000004d0000004200000013000000060000005c00000023000000050000001600000018000000220000005e0000003a00000002000000380000004f0000003300000036000000070000000e000000310000002b00000005000000380000000d000000410000003300000027000000050000000600000026000000140000005c00000039000000480000000f0000001300000032000000010000001600000049000000440000003d0000002a000000600000002b000000600000003e0000002b00000030000000110000002e000000510000004700000035000000600000004800000028000000040000002900000044000000500000003b000000180000003b000000170000001800000011000000570000002900000036000000380000002c0000002f000000220000002d0000003500000044000000080000002b0000004e000000090000004a0000003d0000004a00000023000000590000003400000040000000620000001e00000009000000380000000900000039000000630000001000000057000000620000001500000028000000130000001e0000003a000000630000000c0000000700000017000000570000004f0000004d000000060000004f,
  0x3100000012000000390000005000000059000000320000001f00000051000000190000003f000000360000003300000000000000000000000000000000000000000000000000000010000000560000002900000005000000270000000d00000003000000520000002200000017000000220000004a000000410000004f00000023000000370000005b0000002b0000000c000000290000002c000000290000004b0000002000000037000000000000002a0000003d000000070000004c0000001e000000440000001b000000280000003c0000002a00000017000000260000001100000024000000090000002c000000180000002f0000005f0000004a000000050000002c000000280000004c00000031000000090000001000000031000000500000003900000056000000070000000c00000020000000480000002b0000003b0000003000000062000000350000003d0000000a0000005a00000015000000410000002f000000500000003c0000002c00000011000000470000005a000000100000004e000000340000001f0000003d0000005400000044000000520000004d000000350000002b00000058000000550000004c00000044000000510000004f0000004d000000330000004f00000009000000560000002f0000003b0000003e00000028000000410000002b000000080000000e000000000000001f00000016000000390000003e000000550000003a000000530000003a00000022000000540000005b00000054000000480000001b000000310000005b000000190000000100000015000000020000002b0000002600000062,
  0x450000002e000000110000000b0000004d000000360000003d000000100000002c00000038000000290000004a000000000000000000000000000000000000000000000000000000320000003b0000005c00000011000000530000002500000023000000430000001700000024000000180000002b000000180000004100000053000000520000003900000046000000180000002d0000003f000000490000004b000000330000005b000000380000001f0000000f0000005e00000030000000340000002c0000002b0000005f00000039000000390000001d000000160000000d0000005b000000090000004d0000001c00000007000000210000004f0000001c000000440000003500000032000000380000004a0000004c000000100000001e0000000d00000059000000310000002100000060000000140000000c000000620000001600000026000000090000002700000055000000630000002f0000002e000000600000004d000000520000004f0000001500000061000000380000000f0000002000000012000000580000005e00000051000000110000005f000000520000005b00000016000000400000001d000000350000001a0000001d0000002e000000200000005100000023000000550000003e0000002b00000015000000320000005900000055000000180000002f000000070000000d0000005500000011000000510000001b00000060000000480000001a0000002d00000039000000110000004c0000006200000038000000330000000a0000002d000000170000000d00000019000000220000002d0000000b0000004f,
  0x56000000050000005100000021000000350000000f000000180000003a0000003a0000000f00000017000000130000000000000000000000000000000000000000000000000000003f000000580000003e000000260000005d0000004a0000002a00000052000000310000004d0000005400000021000000360000001c0000001e0000005e0000002c0000005b0000004d0000000500000005000000120000005f0000005600000046000000430000002700000054000000460000005e0000001c000000610000001d000000300000005e00000048000000090000004e0000002e0000003a00000052000000380000001700000012000000290000006000000061000000460000002e000000300000003c000000490000001e000000230000003300000019000000190000006200000013000000260000003200000063000000600000005c00000015000000410000001c000000640000001b000000030000005d00000047000000310000004300000027000000350000005e0000002a000000320000000e0000005c0000002f000000070000005000000039000000450000004f0000001000000051000000630000005700000042000000410000003700000025000000390000005e00000021000000360000002b00000013000000590000000b0000000100000041000000180000001e000000350000003b0000005e00000013000000330000002600000009000000080000001a000000090000002b0000000b00000009000000040000001b0000005a000000630000005d00000029000000070000003700000044000000490000002900000010,
  0x520000001a000000280000003a0000001500000010000000610000005600000012000000330000003f0000001c00000000000000000000000000000000000000000000000000000041000000200000005b000000510000006000000025000000100000002e0000001a0000005b000000520000002d0000001f00000030000000250000000b000000640000000500000040000000030000001000000032000000060000003c000000230000005f0000002b0000005c0000003f000000540000001400000050000000410000000d000000030000005100000060000000050000002c000000570000001e0000004e0000001e000000300000001600000052000000520000000e0000001200000012000000180000003600000035000000490000002000000020000000400000006200000029000000070000006100000053000000170000006200000060000000430000005d0000000f0000001a0000004c000000090000003d0000000e0000005600000034000000420000005c000000620000004e0000004000000018000000530000005c0000005800000040000000100000002b0000000d000000580000002b000000130000003900000057000000190000001d0000005d0000000100000015000000110000004c0000004c000000020000003d0000001400000025000000300000004c0000004e000000010000000e0000004e0000000c000000020000005c0000000f000000590000002b000000120000003f00000011000000010000000b0000001300000003000000600000001600000048000000440000004c000000270000006300000018,
  0x3100000028000000140000003f000000590000000d0000002c000000460000006400000000000000260000003b00000000000000000000000000000000000000000000000000000038000000630000004a000000170000005a00000016000000360000004e000000440000004c0000003e000000330000000500000046000000210000002d0000000d0000001b000000220000002f0000004d0000000400000009000000430000003d000000600000000600000004000000450000003a000000320000004000000004000000050000002c00000040000000090000004c0000003c000000040000005d000000340000003f0000001d000000130000000a0000004e0000005f000000150000002a000000200000005600000050000000370000002e000000440000002e0000005d0000004100000027000000060000002f0000000e0000004d0000001a000000120000004f000000140000002c0000001f0000003d000000020000000a000000290000003b0000002300000029000000050000001200000005000000140000001a0000003b0000002a0000001d0000002f0000001a0000002d00000013000000050000004b0000001c0000000f00000027000000450000001a000000120000006300000004000000460000005400000012000000520000002200000053000000450000003b00000037000000550000001f0000002f0000001c000000640000005300000026000000210000000a00000008000000390000000100000023000000320000005100000048000000290000002700000019000000250000000200000003000000240000003f,
  0x4a0000000f0000002c000000060000003d000000390000000600000001000000150000000000000014000000080000000000000000000000000000000000000000000000000000004f0000004e0000002e0000005300000062000000520000003e00000047000000220000004000000013000000110000000f0000003e000000070000004b0000000e000000530000004d0000005d000000460000001600000031000000360000001e0000003100000059000000040000001300000027000000560000000200000018000000370000001f0000001b0000000f00000044000000040000001b0000002c0000005500000008000000630000004f00000059000000380000001b000000080000001200000015000000380000004d000000040000003e0000001d000000140000004900000023000000550000005c000000210000004300000055000000390000001c0000002a0000003f0000001b0000004600000010000000420000003a000000380000000400000020000000430000004b0000002400000002000000000000000500000008000000090000002900000050000000440000003000000028000000170000005600000015000000120000001e000000180000002e00000008000000030000005b0000005300000025000000050000005f000000040000004c000000230000002300000024000000560000004b00000060000000210000002000000013000000580000001d0000004f000000580000000900000013000000280000002a000000210000000700000022000000470000004c0000005a0000004b000000610000003900000051,
  0x430000005b0000001d000000120000001b0000003f0000001f000000450000002700000010000000030000004a000000000000000000000000000000000000000000000000000000500000003e000000030000002700000060000000640000002b00000022000000160000002200000040000000270000000200000013000000410000004e0000003b000000560000005f000000380000004100000058000000560000005f0000005900000037000000010000000700000022000000550000004500000007000000500000003a0000005d000000120000001f000000300000003a00000040000000180000000600000012000000370000003300000039000000150000004b0000000c0000004e000000630000001c0000000e0000004f00000037000000510000003a00000053000000000000002f0000000a00000033000000580000000f000000180000004d0000003000000034000000500000003a0000005d0000004f000000050000004a0000004f000000500000005e000000280000005c00000027000000310000005400000030000000540000000a0000005d0000001e000000040000002e0000002e0000004700000062000000360000004f0000002c0000001b0000000c000000370000004e0000004100000011000000280000005a000000040000003c0000001b000000330000005a00000003000000590000001c000000470000001d0000003800000051000000180000005b0000006100000017000000460000002600000031000000390000000f000000190000000a00000010000000630000001a000000190000000a00000040,
  0x1900000043000000260000005c00000019000000580000002d0000002c00000042000000100000002c00000008000000000000000000000000000000000000000000000000000000110000000f0000003f0000002e000000350000004c000000440000002300000040000000550000004a0000004100000019000000290000002a0000001b0000003a0000003e000000640000003c0000001b0000004e0000002200000048000000060000001c0000004f0000002800000039000000360000000a000000190000001c0000000d0000002c000000180000001e0000005e00000038000000390000003c0000001e0000005f00000058000000350000004c000000080000003b000000040000000a0000005800000027000000540000004300000051000000260000001100000046000000640000004f00000044000000520000003a000000470000000d00000023000000030000003a000000420000005a0000002f0000001e000000420000005b0000005100000016000000640000002300000004000000140000001c000000170000002600000039000000130000001e000000550000005d0000001e0000005000000005000000310000002d00000031000000000000002e0000006000000026000000230000004a0000001d000000540000000f0000004a0000003c0000000e00000025000000090000005700000063000000350000001b000000090000002200000005000000100000003800000014000000420000000b000000250000004c0000005100000046000000630000005100000058000000060000003f00000040000000430000004d,
  0x300000002f0000005f0000004d0000002c000000080000005f0000001600000049000000200000002f0000004200000000000000000000000000000000000000000000000000000055000000140000002f0000001400000013000000240000001400000044000000330000005e00000003000000000000004500000063000000150000004f0000001e000000350000002800000043000000320000006300000007000000170000004f000000490000000600000014000000490000001d0000000a0000003a0000005c0000000a0000005c000000260000005a0000004b00000010000000550000004b00000018000000410000005c00000064000000480000001b00000022000000330000003e00000017000000270000004e000000470000000e000000370000001b00000018000000400000001b00000064000000640000000400000062000000610000001d0000002b0000002900000022000000050000004000000012000000390000004c00000011000000380000005600000027000000150000003b0000001800000039000000080000003a0000002c00000056000000220000003600000044000000570000004800000022000000140000005d000000490000001000000023000000400000003200000032000000450000004d00000035000000310000004d0000000f000000420000002f0000006300000022000000090000003d0000005800000036000000050000005000000048000000640000002a00000051000000540000001c0000004c0000000e0000001400000044000000540000002500000021000000580000001d00000055,
  0x19000000470000000c0000005c0000004b00000054000000340000002b0000004e0000002a0000000e0000003b000000000000000000000000000000000000000000000000000000560000005c00000045000000300000000d0000001c0000001900000016000000080000003300000062000000420000005f0000001f00000026000000000000004300000037000000130000000a00000001000000290000000a0000000400000048000000170000002d0000005c000000190000001700000021000000620000003a00000036000000290000004a000000220000005a0000001900000029000000040000003b000000640000001400000002000000360000005f00000051000000400000003600000052000000050000003a0000005b00000040000000290000004c0000005900000027000000400000004f0000002f00000063000000470000005200000012000000060000005f0000001c0000005f0000003e0000005c000000380000000a0000002e00000026000000580000004e000000610000001b000000290000001500000022000000420000003b0000003d00000017000000080000005c000000630000005c0000000e000000620000003300000053000000530000003e0000005500000010000000170000002700000005000000020000003e0000001a000000560000000400000046000000180000002a000000500000001a000000300000000b0000002a0000003c0000003c0000002d0000001f0000000e00000013000000090000005c0000002b0000003f0000002700000025000000560000004c00000046000000530000003e,
  0x1a0000000d0000002f000000340000004e0000003b000000470000004b000000150000005400000029000000410000000000000000000000000000000000000000000000000000002b000000220000000c0000002c0000005b0000003c00000013000000250000001b00000027000000320000000d00000033000000030000001500000008000000560000000a000000430000003f0000000e0000003300000009000000350000003b000000130000002d0000004a000000120000003200000005000000190000004a0000004c000000610000004c000000130000002e0000002f0000003d0000005e0000003a000000030000003b0000001d000000170000000c000000580000001300000035000000350000000a0000003d00000023000000060000003100000030000000290000001c0000004c0000001300000055000000400000006300000010000000640000002a0000004a0000002e00000050000000570000006100000003000000010000005f00000034000000150000006000000031000000460000004400000021000000260000003a000000410000005100000011000000400000003c0000004a00000004000000190000002a0000002a0000001c00000052000000540000000e0000005d0000002100000026000000290000001f00000024000000020000004b0000001b00000047000000230000002b00000016000000530000001b0000004e0000004e000000600000000800000040000000310000005a0000002f0000005f00000032000000190000003f000000390000004500000018000000000000000e0000002300000034,
  0x30000000e0000004200000048000000220000001a00000014000000320000000c0000001600000056000000020000000000000000000000000000000000000000000000000000005300000008000000260000004a000000550000001a0000005e00000045000000590000004c000000600000001b0000002000000064000000170000004a0000001900000054000000230000002f00000022000000180000000700000008000000100000005c0000003000000034000000190000001c00000010000000580000002c000000600000003c0000005d000000270000003f000000160000002a000000430000001b000000150000000c000000180000002b00000059000000540000003300000036000000090000001f00000043000000500000003f000000020000000c0000006400000031000000080000001d00000045000000550000004d000000560000004f0000002e0000000c0000004b0000000a000000580000005d00000054000000110000000000000015000000180000004200000028000000020000002d0000005d0000000c0000003a00000047000000570000003a000000490000000300000017000000180000002b0000001700000027000000620000004900000008000000430000004e0000000e000000180000002d0000004c000000330000004e00000052000000460000004e0000001d0000004d0000004b00000059000000050000004300000036000000100000004c0000003f00000004000000490000002b000000300000003a0000001a0000004f0000001d0000000e0000000200000064000000320000002b00000031,
  0xc0000003f0000001f000000160000005c0000004a0000000f0000005c0000002d0000003d0000001f0000003200000000000000000000000000000000000000000000000000000042000000420000001b00000018000000480000002900000030000000320000002100000001000000270000002d0000001100000030000000050000005b00000032000000060000005d000000330000003e0000000000000033000000000000002200000035000000290000001e00000003000000010000002d0000004a0000005300000050000000620000003f000000060000003d00000029000000040000004500000008000000280000004a0000002b0000002f000000270000004d0000002c00000018000000240000001600000018000000360000004f00000048000000360000003500000019000000020000005b0000000b0000000a00000039000000620000004e00000043000000000000001900000051000000430000006100000043000000090000003d0000001b0000006300000060000000620000002100000015000000290000000f00000036000000480000004900000063000000380000001a000000510000000a0000006300000010000000540000002e0000001500000006000000020000004e0000003b000000640000004d0000003b000000010000003500000009000000000000002c000000090000004600000042000000220000002a00000006000000040000004000000063000000590000002f000000370000002a0000002d0000003e0000002700000000000000470000003100000032000000630000002b0000003100000039,
  0x23000000450000000c0000001f0000003e000000170000004e000000170000001b000000550000003900000034000000000000000000000000000000000000000000000000000000340000002d000000340000000b000000430000002c000000560000003700000043000000600000002c000000080000000f00000051000000620000004f00000026000000320000004700000005000000240000005a0000002f000000640000002f000000240000005a00000046000000580000002f000000100000002b00000011000000330000005c00000034000000400000002b000000570000000600000032000000470000005200000059000000620000000e00000016000000210000005e000000620000005e000000210000002b000000070000005c0000004d000000530000002e00000002000000280000003d0000002f0000001c000000420000003b000000240000003e0000000d00000040000000230000000b000000200000001f00000016000000030000001f000000110000004200000000000000500000005f00000027000000480000005700000015000000010000005c0000005f000000080000003b000000410000000b000000640000004d0000003e000000460000000e00000062000000350000002400000061000000260000001d0000000f0000004a0000004f00000013000000470000003800000057000000280000005d0000002900000058000000290000004c0000004500000050000000180000001d0000003b0000005000000006000000110000003000000040000000100000003100000031000000080000000100000027,
  0x300000002f0000000b000000250000000100000015000000390000002b000000450000001c00000036000000640000000000000000000000000000000000000000000000000000005d0000002800000051000000540000005a0000003e0000004600000057000000130000003d00000043000000540000000b00000024000000310000003500000012000000470000005d00000048000000230000003c0000002a0000002500000014000000110000005200000033000000230000003f00000050000000000000000800000001000000500000001c000000060000000500000064000000040000005a000000040000000a000000400000003b0000000d00000057000000290000005f0000001c000000400000001a0000005c0000005200000061000000550000001e0000001c0000005b000000190000005f00000047000000200000002d0000002a000000620000006400000018000000360000000c00000010000000010000001000000001000000120000001b000000000000003c0000000c000000010000002a00000045000000300000003f0000000500000014000000390000001a00000041000000010000001c00000013000000280000006300000012000000340000000100000043000000640000002d000000300000005d0000004300000031000000010000001f000000450000000e000000240000005f000000180000004100000030000000160000002e000000410000002d000000190000004000000049000000060000002b00000060000000320000004f000000360000003f000000100000006000000023000000430000001d,
  0x5b0000003400000033000000030000001b00000009000000620000002f0000000300000023000000530000005c00000000000000000000000000000000000000000000000000000030000000640000002d0000000d0000000f000000210000000d00000016000000530000004b0000003400000025000000630000004d000000570000005600000004000000130000005900000017000000300000002f000000070000005b0000000a000000570000005e0000003b0000000b00000003000000520000003e00000055000000600000002d0000001d000000000000001c0000001a00000010000000250000002f0000004d000000510000005d0000000700000040000000560000004c000000490000005c000000350000002f0000005000000056000000310000001e000000140000004d0000003600000061000000220000002e000000630000002f0000000700000050000000150000000d00000024000000330000003900000001000000310000004c0000005e0000002b000000220000002e0000000d0000004c00000023000000130000005b00000063000000570000002200000011000000640000003300000064000000020000002c000000400000003c00000009000000590000004700000050000000450000002d0000003c00000034000000010000000f0000004c0000004e0000003a000000500000004c0000003a000000570000002b0000002c0000000b000000080000005d000000150000000d0000006200000006000000230000005a0000003a000000030000004e000000200000004a0000005a0000005c0000003900000019,
  0x460000003e0000002100000052000000350000000b0000003700000030000000310000002900000023000000120000000000000000000000000000000000000000000000000000002e000000490000005300000011000000470000004c0000006100000006000000250000001800000035000000200000005000000023000000570000001b000000640000006400000028000000290000005300000059000000050000003e0000002b0000001b0000004c000000540000005b0000002d0000000b0000000b0000003c0000001500000047000000630000003e000000470000001b00000039000000230000001f0000004b0000000b00000007000000400000001000000057000000450000003300000000000000390000004f0000000900000049000000340000004f0000001b0000005300000021000000290000000100000053000000020000002f000000230000005f000000570000000b00000023000000160000004e000000460000002a00000049000000410000004d000000120000000a0000005a0000000900000021000000030000005e00000061000000540000004300000017000000600000000c000000300000005f0000002d0000001d00000025000000550000002c000000540000001600000001000000090000005d000000420000000500000007000000390000001e00000058000000120000000500000036000000290000001b000000300000002f0000002d0000001100000052000000280000001d000000350000004900000029000000470000005300000005000000030000004e0000002c0000004a0000003900000054,
  0x2c00000005000000370000001200000004000000510000000a0000002b000000560000001500000023000000450000000000000000000000000000000000000000000000000000001c0000001d0000005d000000470000001d0000002b000000510000002e0000003e00000010000000050000002b0000003c000000250000005e00000013000000530000004a0000004100000019000000310000004f0000000b000000220000002000000021000000010000004500000042000000030000004d0000004900000012000000060000002800000021000000460000003c0000004b0000004f0000005f000000140000005d00000020000000080000003600000038000000320000004d0000002800000040000000150000003d000000230000005c0000002c0000003d0000001200000012000000350000000e0000004a0000000b0000001100000036000000570000002c000000410000004900000035000000110000000500000027000000120000003c0000003a000000280000001200000039000000320000002b0000001e0000003500000004000000270000000000000020000000420000005b000000250000004c000000150000001e00000015000000320000003d000000260000001b00000050000000490000000e00000046000000600000002600000060000000340000003500000004000000430000003100000061000000170000000d0000003c00000031000000000000005c000000380000003000000049000000330000005c000000280000002d000000360000001a00000010000000180000003b000000140000000c00000055,
  0x1f0000001300000013000000500000001a00000017000000040000004600000031000000050000000b0000004e00000000000000000000000000000000000000000000000000000022000000480000002a00000038000000430000002c0000005500000031000000280000000200000032000000030000003000000043000000090000001600000014000000080000002a000000020000002500000013000000510000004d0000002f0000004b0000002700000013000000270000001d0000004800000010000000150000001d000000220000004b0000005d000000540000004b00000034000000370000000300000036000000050000000e0000005100000007000000590000005a00000061000000290000002e0000002c0000000b00000026000000010000001a0000002b000000320000000a000000620000001f0000002000000031000000370000002b0000003a0000002d000000620000005f0000005e0000004900000005000000600000002600000038000000240000003a0000003b0000003b000000230000001500000017000000320000001e00000009000000500000002800000033000000410000003f00000008000000150000005c00000040000000620000000600000064000000420000001a00000038000000160000004a00000001000000260000002000000012000000600000002d00000006000000320000001f000000290000004e00000015000000620000002b00000050000000120000003000000056000000060000003e000000170000001b0000005100000029000000010000000d000000020000004100000032,
  0x410000005d00000023000000550000001e00000031000000550000000600000044000000240000002700000010000000000000000000000000000000000000000000000000000000350000002700000045000000030000002a000000080000000000000022000000090000004200000028000000580000005b00000018000000500000003c000000220000004e000000070000001c00000022000000610000004a0000005300000049000000360000004400000016000000020000001900000008000000530000001c0000000400000052000000340000002f0000005a0000005f000000540000004e0000000b0000001c000000040000002900000009000000280000005a000000120000004800000046000000350000000d0000001c000000320000005c0000005c0000005800000045000000640000005b0000003200000028000000360000001400000003000000630000001f0000000a0000001e0000003e0000005b0000006300000025000000410000000b0000002b000000040000000a000000440000005a000000560000002b000000390000004e00000015000000110000002b0000000000000002000000620000005b00000054000000600000002e0000005c0000001000000010000000250000002c00000056000000430000004a0000005b0000001f0000002a000000320000003d0000005300000059000000220000002b000000400000002c000000530000005a0000003b0000004e00000020000000350000001700000051000000580000006000000007000000090000004500000053000000080000002f000000060000002b,
  0xf0000003400000057000000280000004900000029000000150000002c00000002000000200000001c000000120000001e0000006000000030000000530000001a000000320000005600000019000000060000000f000000290000001600000035000000120000001d0000003900000010000000150000001b000000450000000f0000004d0000005900000030000000050000004c0000004b000000090000000f0000004b00000013000000410000004e000000000000002c00000044000000230000004f00000028000000470000003c00000024000000160000002d00000041000000090000003e0000003a000000070000000f0000002d0000003500000004000000550000000a00000053000000320000005100000047000000420000000b0000004d000000470000000b0000003e000000510000000e000000630000000f0000002f000000260000005b0000004f0000003800000019000000020000000d00000044000000510000000900000062000000210000005e000000120000001d0000001f0000003d0000000c0000000c0000002d000000350000001f00000005000000180000001700000007000000400000001600000062000000200000000d0000004d000000170000005500000021000000290000003900000051000000320000003400000018000000370000002d000000400000002e0000001e0000000e0000003b000000370000000e0000004f00000032000000410000001a000000100000005500000006000000360000002f000000300000001b0000005c00000047000000460000002f000000040000001600000048,
  0x1f0000005e0000006300000031000000610000004e0000005c0000000a0000001c0000002c0000005900000032000000210000002d000000490000003d0000004500000037000000050000003b0000006300000060000000140000003c0000001f0000000100000061000000140000003900000012000000070000004a0000003c00000005000000350000005b000000310000003a0000001c000000440000002e0000001c000000510000000600000058000000000000003c000000380000004c0000003b0000003a000000070000005700000020000000240000005c000000580000004f0000001c0000003100000062000000080000001800000023000000380000004f0000005d0000004b0000003d00000010000000180000001c000000590000001100000061000000590000000f0000001f0000004800000021000000050000005300000050000000400000002a000000280000005a00000058000000430000003f00000046000000130000003d000000240000004b000000260000004800000046000000280000005900000059000000380000000e0000000c0000001c0000005e00000030000000130000001100000009000000560000003b000000410000005200000043000000320000003d00000024000000570000000c000000090000004a0000004900000014000000630000003c0000006000000043000000260000005800000005000000260000002a0000004f00000020000000210000006200000003000000580000005500000010000000620000005d000000460000000a0000002c00000012000000420000003c0000004d,
  0x470000004f000000250000006300000054000000520000001700000011000000130000001c0000000d000000280000001e00000040000000630000000e0000004800000062000000500000004c000000640000001f0000004f000000200000001400000006000000400000005d0000001e0000003e000000610000005c0000005e0000004f0000004b000000030000004b000000280000003b0000000900000059000000150000003800000035000000510000003500000028000000170000003c0000005c0000000c0000003700000010000000240000005e0000005c0000001400000052000000530000002c000000600000003f0000004300000034000000200000000b000000500000003e00000045000000530000002800000003000000140000005300000033000000560000001a0000003100000017000000180000005c0000000f0000002e000000010000002e0000002d0000000b00000040000000350000002100000051000000140000000d000000500000005000000041000000450000001200000050000000620000005f000000030000002c000000190000005a0000000e0000004700000034000000120000001c0000003600000045000000450000004900000027000000220000003e0000002c000000630000003c0000006300000045000000610000000200000010000000640000002a0000005c0000003f00000063000000120000000e000000200000003c00000014000000060000001d000000220000003c0000002f00000042000000270000004a000000200000005f0000002200000010000000040000003000000025,
  0x5300000002000000510000001f0000000c00000039000000410000002e0000003000000041000000440000004700000062000000140000004a00000002000000390000002e0000005700000052000000600000003e00000040000000580000003d000000270000001500000021000000510000000800000030000000490000002a0000000900000045000000240000001c00000012000000210000004700000009000000240000000a00000037000000460000000c0000006200000051000000300000002900000038000000550000001500000021000000470000002e000000400000000800000029000000390000004e0000005a0000004f0000000e0000005b0000000100000007000000310000003a0000001f0000000c0000005d0000004e000000600000001a000000530000000300000003000000460000003600000042000000330000001c0000005a0000001e00000058000000350000000400000018000000200000005b0000001a0000005c0000001000000051000000620000004f00000034000000060000000500000064000000260000004d0000003e00000037000000000000004b000000050000002500000019000000460000005b0000005a000000040000001b0000005a0000001000000015000000090000005400000059000000500000001b0000004c0000005f0000002f0000001c0000000e0000003c0000003b0000005800000023000000400000004e000000120000004d000000360000000400000018000000400000002d000000590000005e0000000c00000062000000300000004d0000004d0000004000000057,
  0x530000005800000022000000380000002c0000002a0000004b000000300000001100000036000000220000002b00000007000000310000001a0000004b0000003c000000070000001b0000003d0000004c000000070000000b000000280000000e0000005900000047000000220000005a0000005f00000007000000570000006400000014000000520000004f00000057000000090000005e0000005d0000003b000000640000003f0000004200000022000000510000005c0000003b00000006000000030000004100000011000000430000003e0000005d00000055000000040000003b0000000d000000040000002e0000000900000020000000510000005e000000370000002d00000021000000470000005d000000360000002100000028000000300000003e00000002000000160000001400000058000000290000002c0000002a00000012000000090000000c0000000d0000005d00000003000000220000000e000000070000003000000047000000310000002200000064000000100000005f000000130000001f0000001700000033000000160000004300000062000000210000001d0000002300000050000000170000004b0000001b000000530000005f00000032000000130000003c0000004900000054000000020000004a00000026000000300000003b00000002000000020000001b000000550000002d0000003600000025000000100000000f0000003d0000001f000000010000000100000007000000360000002d000000060000002700000038000000520000004a0000003c00000030000000540000004c00000015,
  0x3200000009000000430000003c00000049000000280000002800000046000000480000005900000040000000480000002e0000000c000000640000003600000020000000190000003800000001000000460000006200000009000000530000002c0000000800000060000000270000004a0000005a000000390000003e00000054000000340000004c00000035000000060000001700000011000000080000003800000053000000230000004b00000056000000270000002f0000004d000000170000003e000000150000001f00000022000000020000005b000000210000000b00000054000000510000001e0000000c0000000e000000300000005300000005000000090000005500000018000000340000004e0000003700000047000000160000003500000027000000360000001d0000002600000000000000450000003200000063000000480000000d000000360000005c00000025000000040000000c0000002200000050000000420000004500000000000000240000003d00000038000000300000003f0000001300000028000000120000000f0000005e00000001000000600000005600000030000000510000000e000000430000003800000060000000320000002100000045000000400000005c000000310000000d0000005c000000270000004d000000080000003b0000005100000050000000480000003f0000002300000058000000380000005900000043000000170000003c00000025000000570000000600000058000000030000001100000049000000390000001e00000036000000140000002a0000002d00000032,
  0xe000000470000004d000000140000002500000052000000480000001b0000001a0000001b0000004c0000003c0000001a000000390000002a000000470000000f000000350000002b0000003400000057000000520000004300000056000000360000003c0000000c00000063000000150000001300000041000000260000003600000045000000590000003c00000021000000090000000d000000360000001b0000005300000044000000170000000700000064000000640000000b000000010000002c00000047000000280000004e0000003f0000004e0000004b00000056000000230000000a0000000c000000490000000c0000001c0000001c0000000b0000005a00000035000000160000000900000051000000550000004a0000001b000000640000003f0000005c0000002d000000100000000600000035000000560000001c0000004c000000110000001e0000003600000017000000510000004100000041000000330000005e00000009000000520000000f0000006100000057000000370000005300000011000000630000001a000000130000000f000000090000000b0000004e0000002c000000150000002200000040000000280000002800000003000000170000004800000029000000160000001e0000003f0000005d00000014000000470000001d000000290000005b0000003a0000001100000016000000390000001a00000007000000050000005a000000350000001c0000001c0000002e000000170000001100000015000000600000003e00000053000000260000000900000008000000380000003700000042,
  0x27000000190000005f0000000c00000006000000170000003e0000002d0000003a000000040000000900000054000000310000000e00000024000000610000000d00000004000000310000001d000000270000005b000000320000001500000012000000430000002100000012000000220000002b0000003d0000003f000000110000004e0000000400000052000000000000002200000004000000090000001f000000010000000e0000005900000039000000050000003c00000062000000110000000c000000250000004300000053000000120000003400000053000000120000001a00000030000000110000003d00000010000000570000005700000022000000620000004300000061000000050000004c00000002000000440000004f000000390000004500000048000000420000002f000000590000002a0000002e0000000a0000001d0000001b000000020000004100000037000000130000000a0000001a00000028000000310000003f0000000d00000008000000440000000a0000005a0000003b00000000000000200000005c000000100000005c00000028000000060000002900000057000000050000002100000000000000430000001900000054000000410000000c000000340000000f0000001200000019000000350000004f0000001e0000000c00000027000000110000003500000050000000120000004000000044000000330000004e0000006000000019000000470000001e0000005400000047000000120000005500000050000000220000002a0000005300000012000000640000003c0000002200000008,
  0x1f000000190000000c000000050000005a000000230000005b0000005d000000400000003400000026000000040000005a000000060000002d00000003000000530000004f0000005600000030000000080000005a00000040000000510000004a0000002900000012000000400000003700000053000000250000000900000020000000630000004f000000640000002a0000002100000023000000120000000300000017000000250000002a0000003b0000003f0000004f0000003e000000440000002600000054000000320000005a0000005d0000002b0000001b000000430000005e00000034000000240000005a000000460000002f0000005a0000005000000029000000060000001100000008000000160000002600000055000000090000002c0000005b0000002400000002000000170000001c00000014000000380000003a000000520000002200000049000000150000001700000052000000200000000f00000023000000600000002e0000002e000000400000004a0000002b0000002d00000063000000370000000200000008000000000000002100000015000000210000001600000038000000370000002d0000005b0000002800000049000000310000003400000046000000640000002b000000080000005e0000001300000053000000600000003800000043000000140000006100000028000000420000006400000026000000230000000400000020000000320000001e0000005f0000004b0000003d0000003700000009000000600000004b000000140000002a0000000700000021000000060000005700000046,
  0x3900000042000000530000003d0000004200000008000000350000005100000016000000590000004f000000280000002b000000610000004600000000000000360000000a00000045000000480000005a000000470000002a0000005f000000070000004d0000003a0000004f0000001a00000008000000360000002f0000003a0000004d0000004e0000000a00000064000000230000004500000017000000500000003300000009000000110000004c00000036000000430000003c00000023000000080000002a000000380000002d0000002800000062000000380000004b0000001a0000001c0000004300000012000000550000002b0000005d000000170000002200000001000000140000003a00000053000000620000005d0000002f000000490000001e000000280000005a000000480000003c0000004a000000330000004f0000005200000032000000600000003f00000058000000110000004a0000005800000028000000540000001500000026000000470000001e0000003b0000005c000000130000001100000036000000290000003e000000530000003a000000450000002a00000005000000430000004c00000026000000620000005d0000002c00000007000000630000005a00000058000000130000000d0000005e000000320000003b000000270000004800000009000000020000003c0000002a000000510000004a000000550000000a00000014000000460000005a0000005500000045000000540000002c00000061000000260000000f00000030000000560000003f0000005b000000260000005c0000004f,
  0x1e000000140000005c000000550000000c0000004d00000057000000520000004c000000020000001a000000410000001d000000080000004d00000025000000620000004200000032000000410000004b0000005e000000440000005e0000002f00000034000000090000004400000031000000580000005e00000013000000220000004d0000001800000032000000260000001a000000600000003c0000003a0000005a000000130000000b0000005000000017000000460000004f0000006100000046000000010000001c000000480000003a0000005700000043000000530000005e000000010000004d0000004c000000030000000d0000000400000039000000010000000a0000003300000047000000010000001e0000001600000031000000520000005e000000370000000a0000001e0000001a0000003c0000000b00000026000000060000000d000000560000001200000006000000450000005900000048000000600000001c0000004d0000000b0000001a000000450000002800000039000000220000005a0000003f000000080000003b000000530000001c000000200000005e0000002a0000000f0000003f0000002600000007000000080000003700000046000000000000001b000000410000000700000021000000150000005c000000140000000100000059000000320000001b00000002000000010000000f000000080000000f00000028000000140000002a0000005e000000410000003a000000440000001200000038000000560000004000000012000000180000003c0000001d000000490000003800000023,
  0x450000001d0000003700000052000000060000002f000000580000004c0000000e000000180000004c0000005700000033000000050000002d000000530000001000000003000000090000002e00000016000000490000005e0000005d0000000900000026000000450000006200000017000000360000002a0000005c00000050000000310000001e000000060000003f00000037000000050000004100000012000000600000005d000000470000000f0000004900000028000000380000003200000008000000580000004e000000140000006200000002000000040000003000000056000000630000003e000000240000003400000008000000050000000f0000004e0000005800000049000000310000004700000034000000530000000a0000003900000032000000330000002d0000002b00000002000000570000002e0000006400000027000000260000003e0000001c0000004a0000001c0000001f0000003d000000320000001c000000600000000d0000002e000000000000005d0000003800000064000000570000003f000000160000005c000000120000005e000000400000001b00000060000000480000005900000046000000270000004e00000006000000260000004900000044000000600000003f0000003d000000190000000e0000004a0000003a000000610000001f000000080000000d0000001d0000000800000038000000360000002a0000005700000045000000040000002900000047000000270000000900000034000000270000002600000042000000170000005a0000002d0000000e0000001300000060,
  0x390000003c0000001a0000003f00000054000000360000000700000058000000420000004a0000004600000034000000030000000d0000004e0000004100000064000000220000002800000022000000480000002b000000130000000f0000003a0000000e0000000a00000010000000310000006300000045000000460000002200000057000000420000000700000053000000280000004400000006000000610000002f0000003e00000036000000410000005700000020000000600000005c00000035000000420000000f000000050000005a0000001e0000001c0000005a0000003100000028000000260000004a00000023000000280000004100000046000000380000004600000025000000630000003b000000540000004d000000030000004c000000270000003400000042000000070000003c0000002600000031000000490000004c0000005d0000000f000000020000004b000000480000004d0000000d00000046000000330000001c00000013000000290000000b000000350000003a00000018000000280000000700000063000000460000003e0000002d0000002c0000000f0000000f0000004400000020000000090000002a0000002b00000064000000090000000a000000590000000100000053000000320000005c00000003000000480000005f0000005b00000030000000010000006200000041000000540000004f0000004c000000320000002600000001000000380000004200000032000000190000001a0000001a000000200000000800000059000000090000003b000000610000004f0000006400000025,
  0x5f000000540000001600000064000000030000005c0000002500000016000000510000004f00000013000000170000002e000000460000000600000061000000330000004b0000004d0000000e000000290000004e00000061000000610000005c00000041000000420000004a0000005c0000002500000055000000150000004c000000220000001b0000006400000004000000490000003e000000290000003e0000002e000000010000000b0000001d0000003900000059000000300000005400000028000000290000000900000001000000310000003a00000058000000330000003f0000003f00000011000000280000003300000029000000370000004a00000017000000020000000c000000510000001b0000003a0000003b000000640000003c0000005300000055000000610000005d00000002000000370000003a000000220000002f0000006300000004000000480000004400000014000000440000000b0000002000000032000000590000005d0000004300000054000000000000003e0000003f0000003d000000290000002100000044000000590000005e00000016000000420000001f0000002e0000003d000000040000004500000018000000380000001a0000004b0000002e000000600000004e0000002c0000004c000000210000005200000009000000380000005a0000001900000059000000510000000d0000004a00000022000000020000002f0000001b000000010000005f0000003e0000005c0000004a000000590000003d000000040000002a0000002100000014000000250000000c0000005b00000019,
  0x460000002f0000003a000000210000005c000000450000001500000041000000230000001a000000300000001b0000002c0000004900000018000000040000001c000000600000004200000009000000280000000e0000004d0000003e0000000e00000060000000020000004500000060000000520000002a000000070000000b000000400000004b00000046000000190000005600000018000000330000002c00000010000000230000005b00000000000000530000003600000014000000360000005800000051000000610000002e00000001000000000000000300000027000000380000005b0000004c0000000a0000003e0000002c0000001700000009000000070000002400000037000000480000002800000016000000390000001f00000030000000580000001c000000100000001d0000004a00000038000000410000005300000001000000050000001d0000005f00000064000000600000002f0000005200000003000000270000001000000002000000540000003a000000280000003f0000004900000060000000560000003c0000003900000044000000170000005a0000003400000029000000530000004700000027000000120000005b0000002b000000460000004b000000460000002c0000000f0000004c00000042000000560000004100000036000000310000005e0000004600000022000000470000000e00000022000000560000000a0000004600000062000000140000003a000000030000005b000000320000001e000000640000004b000000320000002700000051000000320000000b0000003800000054,
  0x3300000041000000490000005a0000004d000000210000002900000046000000020000005b00000051000000440000002a0000001d00000028000000550000002d000000600000003a0000001a000000460000003f0000002d000000370000004800000041000000200000004e0000005a0000001e00000029000000360000001e000000390000005d000000540000000b0000003b0000001d000000060000002d0000002f0000003e000000140000004c00000017000000390000001c0000000b00000012000000170000006300000014000000250000004100000005000000630000004900000010000000470000002d0000003b00000012000000260000005e000000250000002d0000004300000013000000330000000e0000003d0000002c00000025000000020000004d00000011000000200000000500000009000000540000004300000045000000210000000500000035000000150000004f000000200000000b0000002a0000003e00000039000000250000005c000000140000001d0000005f000000380000001000000046000000320000002a000000080000000800000041000000000000002e0000001000000001000000270000000b00000061000000260000004d0000003d00000010000000540000001b0000005500000032000000310000001d00000009000000310000000500000057000000240000005900000054000000600000000f00000053000000560000003600000046000000450000003500000037000000020000003400000014000000240000000f000000470000000a0000004500000019000000360000005f,
  0x4d000000610000005e000000560000005a000000260000001d000000350000001d00000031000000360000001a0000003a000000280000001700000040000000150000000f0000001c000000280000002100000041000000160000001a0000003d0000001d0000001a000000320000000f0000005b00000005000000460000000b0000004c00000038000000320000005800000019000000230000004c000000160000005e000000240000000300000028000000210000000700000044000000410000002a0000002100000011000000420000005c0000002500000051000000530000003f0000003d00000034000000040000001e00000025000000240000000c00000023000000010000000d000000400000006400000019000000200000001900000005000000190000004400000019000000150000000c0000001c0000002e000000360000004f0000000700000031000000090000002d000000470000005f00000032000000380000000c00000055000000530000002f000000240000003a0000006400000036000000050000002b000000210000004500000033000000190000005f000000600000004600000036000000030000000f000000390000005900000020000000330000003f0000005c00000058000000110000001f00000026000000630000003e0000005b0000005f00000032000000350000005f00000024000000430000004500000047000000530000002c00000047000000120000002600000008000000460000004600000058000000490000000d000000640000001f0000000e0000001f000000380000003d00000031,
  0x90000006100000037000000210000004c000000480000004e00000026000000340000003f0000004e0000000b00000028000000460000001600000047000000090000001f0000001d00000007000000060000001c0000004b00000048000000590000002300000027000000150000004d000000200000001d0000003f000000570000004e00000045000000040000003c00000006000000630000000b0000005d0000002c0000006100000035000000010000002c0000003e00000039000000570000004800000039000000300000004b0000002e000000130000000700000004000000580000002c000000350000005800000032000000130000005c000000180000001f0000000a00000005000000060000003600000013000000310000003700000026000000150000004900000043000000430000001100000034000000270000005b0000001e0000005d00000025000000530000003c0000004c0000005d0000001a0000000d00000028000000120000003700000038000000390000004100000010000000600000000b00000057000000640000001e0000001f00000011000000610000001f000000010000001100000014000000450000004e0000005a0000005f00000032000000420000001c0000003c000000130000003600000030000000170000003c000000020000005c0000001d00000024000000010000004f00000036000000480000003f0000004f0000005e0000001d000000550000003d00000049000000090000000800000023000000220000001c0000000200000006000000010000001e0000000d0000003200000010,
  0x45000000520000005d0000002b00000056000000640000005d0000005c000000070000001200000064000000380000005b00000013000000240000001a00000060000000120000000200000032000000210000005d00000050000000020000003600000007000000090000005f0000002e0000003e0000001200000003000000440000003f0000003a00000010000000100000005800000035000000300000001f0000005a0000003a000000240000003c000000160000005f0000002e000000400000000e0000004d0000003500000060000000050000002c0000005a00000033000000040000004d00000048000000280000003a000000450000003b0000001f00000061000000150000003c0000004700000001000000590000000c00000012000000620000004b0000001700000030000000440000004e000000490000001c00000010000000410000002b000000490000003900000028000000440000005d0000004900000057000000360000002c000000390000002d0000002300000009000000270000003200000024000000290000002e0000003e0000000b00000058000000380000003f00000014000000430000003c0000006300000031000000060000003800000040000000040000003d0000002c0000005d00000016000000010000003f0000005400000015000000320000000a0000005400000005000000030000005500000009000000560000005b0000004300000045000000200000000b0000005300000032000000560000002c00000027000000030000000c000000000000004b00000020000000370000002700000051,
  0x380000003c000000150000003e00000006000000330000000d000000450000001a000000380000000c00000018000000060000004b0000004e00000040000000610000004500000055000000540000005000000030000000610000000b00000060000000010000003200000048000000340000003b0000002c0000003a00000058000000090000002b000000480000005400000023000000520000002f000000140000005a0000000b00000059000000180000001400000025000000120000003d0000001b00000030000000010000002400000002000000090000006200000015000000480000004d0000000b0000002f0000004300000007000000230000001e0000004c00000052000000580000000100000063000000390000005700000061000000140000005b000000260000001f000000560000003f0000002b0000003e00000040000000090000003e000000080000005d0000002500000036000000610000002000000001000000280000005100000025000000570000000b0000003f0000000e0000003300000053000000510000004d0000000700000037000000190000001f0000003000000015000000080000005c00000013000000640000004a000000330000000d0000001a000000310000002d000000240000005a0000001a000000390000001100000024000000300000000b000000620000003900000006000000350000000800000032000000320000000c000000320000005a00000009000000540000003900000034000000410000006300000033000000330000004b0000000000000044000000490000004100000058,
  0x290000000900000003000000120000003d000000100000002a000000310000003b0000000f0000003200000020000000420000000c0000001600000012000000350000004700000034000000290000004a000000490000005c0000003a000000280000005b00000064000000150000003b0000005d00000019000000620000004a0000002400000033000000190000002a0000004700000022000000580000001a0000000100000056000000150000003d0000003f000000220000001e0000001e00000023000000040000004d0000000e000000280000000000000013000000610000005300000048000000040000002b00000013000000300000003b00000014000000450000005e0000004d000000320000001f000000620000003e0000005b00000064000000140000002f000000550000002d000000480000005f00000051000000240000003f000000240000000c0000005900000007000000420000002b000000640000003d0000003c0000005b0000004e000000620000002f0000003c000000600000004000000048000000100000005c0000002b000000630000004d000000590000004800000060000000250000001b00000059000000380000000200000016000000190000000c00000045000000210000005300000019000000630000004200000051000000430000006200000045000000360000001500000018000000240000004d00000005000000040000003a0000002b0000001a00000045000000460000002a0000002b0000001800000002000000150000001c0000005e0000001c0000004b0000002b000000620000002a,
  0x100000004500000061000000580000004e0000004200000026000000230000001500000020000000160000003300000063000000160000000d00000021000000400000001600000021000000250000001f0000000a0000000f0000000f0000000b000000220000004b00000023000000310000000d0000000a000000110000004a00000010000000490000003f0000003e000000080000003f0000002a0000006400000056000000570000000a000000580000004c0000006400000054000000490000004900000056000000140000005000000033000000060000003b0000003a00000064000000440000000300000037000000230000003b000000140000005500000054000000580000005700000000000000140000005a000000330000000f000000010000001300000012000000620000001600000046000000530000001500000041000000170000004d0000005a000000080000002500000051000000130000002a0000001c00000025000000090000001a0000002c00000058000000230000000c0000005200000041000000570000001a000000560000000c000000180000003d000000580000002d0000002a00000014000000340000002600000061000000570000002b0000001b000000480000002800000005000000540000000d0000001b0000003a00000019000000270000003300000062000000100000005c0000000a0000005c0000005d0000003f00000063000000620000002700000003000000540000004400000006000000550000005d0000003f000000230000003500000041000000030000001c0000002300000046,
  0x3e0000001e0000001b0000004600000018000000520000003e0000000400000008000000100000000f0000002c0000001d0000002b0000000b0000001b0000002b0000003d0000004000000017000000190000000f00000017000000370000003700000019000000520000004b0000003e000000080000003a0000005d000000250000001900000017000000550000001900000040000000510000002b0000000c0000005300000035000000010000003100000020000000020000002e00000006000000070000002e000000470000005b0000001100000062000000540000000400000045000000200000001c000000300000000a000000350000003b0000004400000003000000420000005c0000001a00000062000000090000001e0000005f0000003f00000007000000150000000c000000450000003300000052000000040000003a00000026000000320000002f00000023000000100000003b000000300000001a000000380000005800000018000000610000001000000058000000300000004a000000640000001e000000220000000e0000001400000000000000130000001a0000000d0000003f000000100000001f000000010000005300000045000000420000000500000046000000450000002800000037000000490000004a000000540000004a0000004d000000400000003e000000490000004c000000440000003b000000520000005b0000001b000000000000003d000000120000002d0000006400000036000000260000004e000000640000004b000000510000002f0000001400000042000000150000000a00000036,
  0x550000000d0000004c0000004c00000037000000250000002d0000001e0000001c0000001f0000003000000013000000590000000300000042000000560000002a0000005c000000140000004e0000005d0000001b000000510000000e0000002c0000002a000000090000002d0000000e000000110000000600000015000000310000001c0000003500000001000000370000005e0000005900000055000000460000005400000051000000270000004d000000160000005d0000000700000053000000610000002a000000120000002a000000390000000900000039000000170000005d0000004d00000055000000500000004700000061000000130000003b00000048000000050000000b0000002b0000001900000051000000600000003b000000440000003c00000060000000430000004a00000036000000300000005b0000001b000000140000002200000027000000200000005b0000005a0000000400000010000000020000006300000059000000530000004b00000003000000370000003700000062000000170000001e0000004a0000003e0000003b0000001c0000003100000041000000430000005d00000007000000530000001e000000380000000a000000260000003d0000003f0000001e000000120000004800000024000000420000003e0000005c0000004d0000004a0000002b00000064000000040000004f0000000a000000580000001a00000036000000320000004b000000500000002d000000610000002a000000110000003c000000580000003e000000330000005500000020000000450000004700000008,
  0x570000000f00000008000000050000004f0000005c00000016000000180000003a000000010000003c0000004f000000180000001e0000005f000000010000004d0000001a000000310000000e000000640000004f000000600000004c000000000000004c00000033000000470000005c0000003d000000180000000d0000000a0000003a00000050000000230000001a00000046000000530000000e0000002c0000003f0000002a000000040000006400000044000000620000000d000000630000004d0000005e000000640000001e00000058000000560000002c0000002000000039000000590000004c0000002200000038000000390000002f0000003f0000004200000001000000540000003c0000001f000000280000001800000043000000030000005f000000190000002e000000210000004f0000004600000058000000260000002c0000002f0000001e0000005600000034000000370000005000000031000000500000001c0000001a00000041000000620000002a000000230000003e0000000c00000063000000640000003000000028000000220000005900000023000000000000003a0000000a0000001200000017000000540000000f0000001e0000002200000053000000420000002b000000060000003600000024000000190000001a0000002d000000440000005700000003000000300000001c0000004d000000170000003c000000150000000c000000310000000a0000001e000000380000003c000000310000000a00000042000000310000003f00000007000000170000004a000000380000000500000013,
  0x90000004a0000000000000042000000210000002b00000000000000000000000000000000000000000000000000000053000000160000003b000000010000003d000000410000000e00000026000000010000002a000000050000000300000003000000380000002000000030000000080000002f0000002f000000540000005b000000540000004300000022000000230000001c0000005a0000003b000000390000001c000000150000005a0000004a0000003300000032000000610000004f000000170000001c000000240000002b000000560000005c000000520000001200000033000000330000004900000063000000020000001a000000030000004b000000580000003d0000002e0000000f00000006000000600000005900000000000000170000003a00000005000000280000002f0000001b000000070000004400000036000000410000004e0000003c0000001c0000004e0000002a0000000100000027000000170000002a000000010000003f0000004e00000033000000240000002000000047000000200000001b00000054000000570000002c000000340000003300000033000000620000002c000000210000000f000000070000002a000000380000002a000000290000002600000057000000470000002d0000003600000056000000040000002800000018000000430000001b000000490000004d0000002300000006000000160000005000000034000000400000003e0000004a000000140000002300000013000000110000001c0000003b00000064000000430000005100000057000000520000001400000013,
  0x3700000025000000000000002100000043000000480000000000000000000000000000000000000000000000000000002b0000001a000000210000005d0000001100000056000000180000005e0000002d000000480000001700000022000000580000005e000000610000005f00000064000000200000002800000032000000470000003200000064000000010000006200000026000000320000002c000000630000002600000062000000100000004c00000024000000410000000f000000220000005d000000150000001b000000070000000e0000003c0000005d0000005200000040000000400000003400000051000000140000003a0000001e0000002b000000480000001f0000001e000000010000003d0000004300000050000000000000002a0000003e0000004b0000005f000000630000003e0000002e0000000e0000001700000034000000160000001f000000010000000a0000003400000053000000050000001400000062000000240000002e00000051000000120000005b000000240000002a000000240000002b0000002c0000001a0000004d0000005b000000400000004000000014000000220000004c000000070000000a0000003c00000050000000590000002e00000012000000040000001700000010000000200000002400000033000000050000000300000015000000080000004a000000310000003b0000000d0000000e00000043000000590000005e000000090000000e0000002a00000012000000040000004e0000004b0000002700000025000000580000001c0000003c000000430000004900000022,
  0x4000000009000000640000000f0000002d0000000000000000000000000000000000000000000000000000005a000000270000005f0000000c0000006000000020000000440000005c0000002a0000000200000017000000360000001d000000100000002400000028000000140000001b00000048000000180000002f0000003f0000001c000000050000002200000004000000270000004b000000180000001300000007000000590000003e000000520000005b0000005a00000034000000030000001f000000200000004700000038000000370000000a0000003400000009000000590000005c000000030000000800000025000000610000004600000008000000350000001300000054000000010000003a0000004d000000100000002b00000046000000550000005c00000025000000340000003100000025000000450000005e0000005e0000000800000019000000460000001e0000001700000007000000360000002300000011000000120000002b0000003a000000260000005100000013000000220000001b000000590000000100000008000000150000002e0000004b0000004000000056000000290000000e000000120000000d000000150000001a0000000e000000510000002f0000005c000000060000001c0000001b0000003e00000040000000330000002300000061000000320000003e00000028000000220000005e00000016000000350000001a000000360000002f000000070000005d0000005f00000025000000090000004f000000070000004700000049000000590000000d000000000000004d,
  0x5400000062000000090000001f000000490000003300000000000000000000000000000000000000000000000000000019000000560000000a0000005600000029000000120000004500000016000000620000003f00000050000000190000002c0000000e0000004b000000010000006000000016000000150000004b000000550000001e00000049000000630000004500000054000000510000001e000000340000001c00000021000000090000004100000034000000160000001d0000002b0000005a0000001000000009000000200000004a000000000000001c000000110000000100000052000000530000002f000000210000001900000012000000140000000b000000230000000a0000002a000000330000001d000000600000000900000000000000140000003d0000005f000000090000001b0000000300000004000000170000004900000057000000140000003d0000002500000037000000130000001c000000030000005b0000000a0000001d00000029000000030000000c000000170000005b0000003f0000005a000000200000004d00000040000000160000003c0000004f000000550000000d00000053000000430000005a0000005e000000390000002a0000003c000000460000004400000059000000330000005a000000380000004f00000062000000190000000c000000520000006000000037000000160000001c000000560000001c00000025000000260000000b000000370000001d00000044000000470000004b000000640000000b00000015000000340000004e0000003c00000004000000470000002f,
  0x1a0000002b0000002b000000000000002c0000002f0000000000000000000000000000000000000000000000000000003a00000004000000000000003600000051000000570000005e000000090000001c0000002f0000003c00000049000000090000005f0000003900000016000000370000000f000000060000003f0000004d0000003500000023000000040000000d00000010000000380000002f00000023000000490000002d000000060000003b00000012000000380000004900000064000000330000005500000001000000620000000700000000000000000000002900000012000000370000002000000049000000000000001f0000003500000032000000360000002f000000370000001100000038000000460000005700000028000000110000004200000046000000190000003c000000530000000a000000110000000c00000016000000590000002a00000008000000220000004f0000004e000000340000000c000000320000004c0000000c00000015000000580000002c0000003200000030000000550000004500000001000000130000002a000000140000004c000000470000000b00000058000000500000001d0000001a0000002900000041000000380000005700000004000000330000000100000049000000020000002a00000045000000060000002a00000063000000020000002d00000000000000470000005b0000005d000000210000003d0000002c0000003c0000004300000026000000150000001c000000640000000f0000006100000034000000160000002600000010000000510000005b00000029,
  0x30000005800000034000000110000002a000000220000000000000000000000000000000000000000000000000000002e0000002c000000390000000e000000590000000b0000002a0000000000000021000000420000001a0000000f0000000b0000002f0000002b000000330000001b000000500000000d000000540000000300000019000000520000001900000031000000220000005d0000004d0000003f00000050000000570000002b000000370000000c000000100000003600000023000000520000005d0000000e0000002200000013000000060000005400000042000000620000004c0000005f0000003f0000002e00000056000000240000005000000060000000180000005c000000250000004b0000003b0000004a0000002d000000330000003d0000005600000020000000120000002000000004000000210000001a0000006400000053000000620000005b0000004d000000120000004e0000005a0000004a00000015000000030000000f0000001600000030000000390000004a0000004a000000170000003d000000640000001800000000000000040000001e0000003e00000031000000200000002e000000090000002c0000005a0000002000000010000000040000004100000025000000020000002e00000005000000510000004300000042000000000000002e000000640000004900000011000000290000004c00000045000000560000002e00000053000000120000001100000025000000560000003700000014000000010000002b0000001d000000610000004f0000002c000000610000000900000020,
  0x600000002b000000400000005c0000005a0000002e0000000000000000000000000000000000000000000000000000003a0000005e0000002b0000005f0000000300000011000000280000004100000017000000120000002b0000005800000021000000620000000d000000160000005600000019000000120000001d0000005e0000002e00000026000000510000003a0000004c0000002e0000005800000063000000230000001e00000020000000410000003800000028000000630000004800000023000000460000002e0000001c00000054000000000000006300000026000000640000001a000000390000003d00000045000000420000001a000000450000000a0000000300000030000000630000000b0000002e000000600000005000000001000000450000006100000058000000360000003300000032000000000000001700000040000000630000001a000000530000005f00000011000000200000001a00000061000000160000004000000037000000540000000d0000001f0000000a0000001200000033000000330000004c00000017000000220000005e00000043000000610000000b000000290000003900000049000000110000003f0000000400000048000000280000003a0000003c0000006400000062000000620000000e00000046000000140000005600000017000000430000006000000062000000460000005b0000002800000023000000420000003a0000002a000000400000005700000043000000050000005a00000033000000180000001d0000002a0000001900000008000000440000003d00000021,
  0x62000000170000005a000000090000001d000000070000000000000000000000000000000000000000000000000000000f0000005400000036000000040000005300000013000000430000002900000063000000030000001200000032000000440000002c0000005500000019000000060000002700000063000000070000003a0000000b0000005b0000003d000000090000003500000026000000170000002b0000002c0000002c0000005e0000004b0000003800000064000000140000001a000000360000001f000000560000001c0000002100000039000000070000001000000052000000020000005f0000001500000053000000120000003a0000005e000000330000002c00000012000000220000005600000018000000550000002300000021000000210000005d0000001100000022000000270000002f00000046000000280000000900000016000000110000004a00000056000000560000001a0000002600000027000000430000002a000000180000001f00000038000000000000003e000000540000005c00000019000000040000003b0000002100000042000000570000001f0000002f0000004a0000005a0000003f0000003900000006000000280000003100000059000000630000002f0000006300000048000000630000003f0000005700000060000000540000006400000033000000440000001e00000027000000640000003a0000000c000000020000003c0000003b0000005300000003000000480000000e00000003000000270000001c000000490000001a000000170000001c000000350000006200000055,
  0xa0000003e00000016000000150000001600000048000000000000000000000000000000000000000000000000000000080000001c0000003b00000056000000570000001c0000003e00000034000000470000004e0000000f0000002300000034000000140000004f00000059000000480000001e00000022000000050000004b000000080000001f00000052000000620000001c0000003e000000420000004b0000005a000000130000001e000000340000002d00000025000000140000000d000000390000000a0000002900000004000000420000003a0000003d00000043000000410000004e00000012000000410000005e000000240000000b000000610000000c0000001c0000004c000000470000001c0000000b0000003d0000001200000012000000240000005d0000002a000000560000005a000000500000000300000063000000570000001d0000001b0000000c0000001b0000003600000036000000060000004a000000110000001600000046000000220000003e0000005f0000005b00000049000000450000005100000008000000050000001f0000001500000056000000490000000c00000052000000440000004d000000180000004700000055000000610000000f00000025000000040000000f000000180000002200000015000000390000002b00000008000000580000000e0000000d00000064000000320000002300000064000000080000004c00000051000000400000005f000000220000001f0000002a000000270000002f0000006100000013000000010000003a00000052000000180000001d0000002a,
  0x17000000200000001d0000002e000000160000002f000000000000000000000000000000000000000000000000000000500000002f0000000a0000001d0000000b000000180000002100000009000000220000002b000000180000005c0000004d0000000f0000003e0000003a0000002c0000003e000000290000004c000000020000002100000016000000600000000c0000003f0000005e0000000a000000180000000d0000000f0000002f000000270000005d000000040000001b0000005200000027000000070000005f00000026000000220000000e00000032000000240000001c000000500000004b000000520000002b00000025000000200000000400000041000000530000000f00000026000000180000002e00000027000000590000000d000000590000002e00000005000000030000001f000000270000004e000000070000000b0000001a0000004f000000270000001a00000022000000270000001b000000400000004c0000000d000000350000004b00000019000000260000002a000000260000000700000031000000390000002b0000003300000018000000620000005c0000005500000016000000390000003400000063000000620000004d0000005d000000190000006300000025000000430000005e00000061000000240000001c0000002a0000002e00000047000000340000003a0000005700000002000000170000002a00000062000000350000002700000056000000280000001a0000002f000000560000002d0000004b0000000300000051000000240000005c00000053000000600000005a00000034,
  0x320000005500000038000000340000003d0000005f0000000000000000000000000000000000000000000000000000004f0000000a000000390000001b00000044000000540000001f0000001900000002000000060000002c0000002b00000060000000370000002c00000021000000160000002e0000003a00000008000000010000006400000037000000070000001c000000100000002f0000002f0000006300000032000000130000003f0000001400000056000000100000005d000000050000006400000061000000590000001a00000002000000480000005b00000022000000050000004c000000180000001c0000001a0000003600000022000000270000005a00000016000000040000000c00000009000000030000004c000000620000000a000000570000003c0000001a0000005c000000460000002b000000310000005f0000002d0000001b00000012000000060000004a00000056000000560000000e000000160000001f0000005e0000000e00000049000000420000002800000025000000270000000a000000210000004f00000014000000340000000c0000000f0000003f0000005600000063000000570000004800000025000000110000003c0000002d0000003f0000002f00000014000000580000003c00000029000000530000001c000000590000003a000000600000004d0000004000000053000000410000000c0000000100000003000000230000003b0000002100000047000000380000005800000025000000080000000a0000002800000044000000170000002a000000200000003a000000540000000c,
  0x2100000015000000090000000800000018000000060000000000000000000000000000000000000000000000000000003f0000001c00000034000000030000001c0000003a0000001800000034000000010000003a0000001e00000021000000520000000a000000590000004800000025000000050000002e0000002f000000540000002100000054000000610000003b0000003900000010000000320000000200000019000000310000002b0000000d0000004a00000055000000190000005c0000002b000000050000004a000000600000000b0000005f0000004b0000004f000000590000003d000000470000000c000000110000005f0000001a000000180000002b00000015000000020000001f0000004e0000000a0000003b0000000c0000000e0000001400000035000000000000003a0000000b000000590000002c000000090000005800000045000000500000006100000041000000440000003c000000380000000b000000230000005e0000001e0000004100000041000000160000002c000000090000005d000000060000003f000000470000002a0000004e000000430000004d0000005b0000001c0000002b0000002b0000003d00000045000000620000005a0000004900000043000000440000000e0000003b00000057000000630000004900000010000000150000004e0000004300000042000000260000002e0000000f0000004700000044000000590000001b0000004a000000570000001d000000090000005500000006000000440000004d0000003f0000000f0000000f0000005e000000450000005d0000004b,
  0x41000000410000000f00000013000000460000003a000000000000000000000000000000000000000000000000000000110000002f0000002f0000002c0000000e0000003000000062000000440000001c00000057000000120000004a0000003e0000003b000000000000002900000029000000150000003200000019000000600000004f0000000d00000032000000040000003000000057000000640000003d0000002f00000000000000250000001c00000024000000560000001a0000001d000000610000004800000025000000130000003d000000510000005100000007000000090000001b000000220000001800000042000000470000002600000013000000510000000a000000260000005d0000005a00000014000000010000000e000000220000004f000000340000001f0000004c000000510000003c0000005b000000340000000800000017000000110000004a0000005b000000640000003100000036000000210000002c0000003b0000004e000000350000005200000007000000380000003400000015000000330000001c000000040000005c000000630000001200000051000000060000000d000000180000004c000000160000003400000033000000300000003b0000001a000000380000000000000059000000090000002c0000004c000000190000000e000000610000000d00000022000000350000000c0000005d000000220000000b0000002500000049000000410000006200000026000000280000003b0000002100000007000000580000001c000000080000000200000045000000570000005e0000001f,
  0x48000000520000005f000000440000002f000000120000000000000000000000000000000000000000000000000000001800000058000000560000000b0000000f0000000b0000004b0000004b00000031000000060000000200000050000000530000000c0000005f0000000b000000000000005200000063000000570000005e00000051000000170000004400000058000000180000005800000061000000290000001b0000005f000000070000004a00000034000000500000002a000000050000003d0000000c000000530000005e0000004d0000001b0000003f0000002000000051000000470000003f0000002b0000002f0000002f000000420000003000000049000000140000001b00000040000000210000000a0000001f000000470000000c00000048000000400000002400000048000000330000003e0000002e000000360000000c0000002800000050000000110000004200000001000000160000001b000000620000002600000054000000240000000700000062000000360000004c000000020000001a000000550000006400000051000000350000004800000017000000080000002700000057000000640000002d000000510000001800000052000000420000005e0000000e00000038000000300000002a0000003e0000003900000042000000530000004e0000003f00000045000000190000002d000000270000006200000008000000120000001b000000240000004500000033000000170000005c0000002f0000003600000018000000380000004a0000003b00000039000000060000005f0000001200000040,
  0x1e0000005d000000570000005c0000001b0000004f0000000000000000000000000000000000000000000000000000001e0000000a00000056000000200000005d0000005400000053000000550000005d000000310000000c000000050000001c0000001a0000004a00000058000000640000001400000052000000260000002b0000004f0000002a0000003f000000120000000e00000064000000300000005e000000390000005100000052000000610000002b0000002c0000004f00000040000000190000005300000030000000040000004a00000022000000550000003d0000000f000000580000004300000033000000500000005f0000003c0000004e0000004a00000055000000470000006100000015000000080000003c000000240000002a000000440000004500000003000000240000002a000000510000001b000000600000004f0000001e0000002a0000004d0000002900000045000000410000002c000000630000005f0000000800000019000000400000004700000043000000350000002f0000004b000000230000003e0000003900000005000000580000002500000010000000040000005500000020000000350000005e0000005400000021000000440000001e0000000b0000001300000040000000540000003e0000000e0000001a0000004b00000061000000280000005900000053000000120000003900000060000000400000000f0000003e0000006400000006000000090000001f000000570000000e0000003700000064000000060000003c0000000200000006000000460000002a000000550000003d,
  0x5d00000050000000410000005e000000210000004a0000000000000000000000000000000000000000000000000000003f0000000f00000038000000350000003500000059000000360000004400000060000000460000002700000050000000020000001b00000049000000320000002e000000290000001f0000003200000035000000110000002d000000410000005e00000045000000550000002f000000390000005c0000000b00000015000000310000005b00000017000000600000003d0000005d00000027000000380000004e000000480000004f00000004000000540000004a00000000000000070000000a000000230000005e000000250000000c0000004500000053000000090000004b0000002c000000040000005200000010000000610000001b0000002a0000002900000044000000080000001c0000000c000000380000005d0000002e0000003c0000003c000000510000001900000051000000420000004f0000005700000010000000630000003000000029000000550000005400000020000000090000003100000045000000170000004d000000480000002e0000000b000000210000000a000000340000003200000060000000490000003d0000002b0000001200000003000000000000002d000000540000002f0000002f000000430000004100000050000000340000005c0000003600000064000000420000001b0000000b0000002600000057000000420000005000000028000000080000004d0000005b00000002000000400000003e000000290000001e000000130000005200000003000000400000001e,
  0x260000001d000000100000003e0000004b0000001b0000000000000000000000000000000000000000000000000000005b000000130000001e00000005000000240000004e0000004a0000001b0000004b00000048000000620000003d0000004b00000059000000390000005c00000000000000460000005b0000000c0000003c000000070000002d000000350000005e0000003a0000001e0000001d000000150000002c0000005700000033000000560000004a0000004f0000004c000000160000002100000002000000170000001d000000090000000b0000001d0000003400000026000000640000004b0000003a0000001100000032000000150000002e000000080000002200000035000000450000003d000000160000003d0000004300000027000000200000001f0000006100000037000000290000006400000009000000630000000b0000001e0000003b0000004800000023000000390000005e00000009000000430000002f0000005c00000018000000610000004d0000005d000000120000000d0000002d00000054000000640000003b00000005000000160000002000000004000000630000001c0000000a00000053000000570000002b0000005300000019000000360000004700000049000000560000003a00000001000000120000001900000033000000590000002b000000570000005c0000003800000053000000370000004a0000001f0000004a0000003800000029000000540000003a0000000b000000560000002f0000004e000000590000005c0000004c0000004800000038000000290000002a00000005,
  0x3000000013000000380000003f00000055000000450000000000000000000000000000000000000000000000000000005a0000001d0000000c0000002100000017000000530000002f000000240000000e0000002300000032000000220000006000000006000000520000002d000000560000003000000018000000120000004d0000004b000000590000003c000000210000002f0000000100000038000000280000001600000031000000240000003100000043000000070000001d0000000800000055000000320000005700000057000000060000000800000053000000440000005d0000003f0000005800000005000000250000002e0000003e0000002e000000340000002c0000000c000000270000002b00000012000000360000004c0000005b0000002b0000004a00000021000000270000000c000000070000005d0000000f0000006100000057000000030000002b000000160000003d0000003c0000002f000000480000004b0000005400000012000000030000000500000050000000090000004b000000410000001f0000005e0000002b0000003c000000410000002c000000500000006300000046000000320000002700000064000000350000001400000043000000350000005e00000025000000640000000a000000520000002e0000005600000041000000400000000e0000000e0000005e00000041000000390000005000000010000000110000001a0000003400000053000000310000003a0000005100000056000000070000001a0000000900000022000000470000003e0000005d000000400000002200000023,
  0x590000002d00000056000000410000001d0000000b0000000000000000000000000000000000000000000000000000003c000000640000001f00000005000000160000005b000000610000004d0000003e0000005e000000560000005a00000050000000460000000f000000310000003800000023000000150000001d0000001c0000001e0000001e000000160000005f000000500000000d000000420000003d0000003a000000640000004a00000057000000170000000400000051000000130000000000000003000000510000004c000000540000003a0000005f00000002000000210000005a00000034000000250000000e0000003c000000270000000c000000120000002c00000054000000330000001700000036000000640000004d00000025000000350000005900000027000000490000005c0000004b0000005d0000005d00000063000000540000003b000000030000002c0000004e0000005f000000020000005d00000003000000110000000d00000022000000070000002b000000410000005c0000001b0000003e0000005e00000037000000000000004c000000230000005d0000001d0000005a0000005f000000580000000c0000003e0000002600000045000000050000001d0000005a000000530000003d0000000a000000020000004a000000420000005b0000005f0000003a00000012000000520000001e0000003a0000000c00000005000000410000001d000000560000003a00000046000000390000005f0000002000000062000000200000001a00000037000000340000001100000039000000370000004e,
  0x4c00000064000000420000000f000000130000001a000000000000000000000000000000000000000000000000000000530000005e0000002c0000000b0000003000000015000000560000004d000000490000002f00000001000000550000005e0000003e000000570000000b000000530000000f00000031000000270000001b0000002100000015000000550000002d000000290000005b000000010000004600000045000000610000004c0000000f0000005100000013000000210000001900000051000000070000003100000033000000520000005c0000000a00000041000000560000001d0000003500000040000000450000003a000000270000002c000000340000005e0000002a00000046000000640000003700000059000000170000005c0000005000000029000000070000002100000056000000150000005e0000002700000041000000380000001900000031000000310000000f000000160000003b000000600000003e00000012000000470000001e0000000900000000000000270000000f0000004d0000005c00000051000000150000001c0000004a0000005000000021000000540000000a0000000e00000007000000220000005500000014000000280000001f000000040000005e0000000400000031000000340000001500000037000000440000004f00000032000000310000002100000009000000400000000d0000001a0000002c0000000d0000005a0000000b0000005b000000590000002f0000006300000000000000400000005e00000016000000250000003700000050000000090000005900000020,
  0xc0000004f0000003c0000003900000008000000300000000000000000000000000000000000000000000000000000003c00000042000000140000006300000027000000390000004400000007000000590000000a000000610000001400000055000000040000003d00000020000000250000001d0000004900000044000000060000005d000000380000001d0000004c0000005a00000064000000270000001700000050000000600000000700000036000000150000002d0000005b000000180000001c00000054000000010000005c00000028000000000000001e000000640000002e000000120000004a000000460000005c0000003900000059000000310000005800000015000000480000003400000008000000090000002d0000003d000000610000005000000057000000250000002b000000150000004a0000000b0000003d0000001f00000041000000380000002d0000006400000005000000420000005600000011000000190000005000000053000000180000005800000019000000280000005e0000001e0000004a0000005a00000029000000550000000a0000000500000047000000210000003c0000005200000057000000630000002400000060000000480000004f000000190000005b000000210000004500000030000000200000004c000000080000004800000047000000160000001f000000150000005200000050000000090000005b000000390000002c00000024000000500000001f000000350000001700000058000000290000004d00000044000000080000004500000049000000170000005a00000049,
  0x1100000043000000150000002b0000004c000000070000000000000000000000000000000000000000000000000000005a00000014000000150000001e0000004500000014000000520000005f0000001900000053000000390000004a000000240000002f0000004700000057000000570000000f0000000900000056000000060000004b0000003400000057000000100000004d0000000d0000004c000000560000002d0000001d000000250000003f0000003b0000002f0000001c00000012000000120000005900000010000000480000003d000000340000002800000041000000190000005a0000001a0000003b0000000a00000059000000310000000600000018000000270000002a00000000000000290000003e000000310000003c000000040000004c0000004800000035000000580000000c000000140000002c00000028000000390000005e0000001000000047000000260000004b0000000b0000005f0000004f000000070000001d0000005f0000000b00000003000000170000000500000033000000560000001d0000005f00000052000000600000005b00000054000000460000003900000031000000390000001b0000004e00000020000000330000002700000001000000460000005f00000048000000300000005c0000003b000000160000000600000054000000590000000a0000000e0000001e00000022000000160000005e0000005f000000050000003a000000360000002f0000005d00000051000000160000004c000000260000001c0000003d0000001a000000460000000b000000450000005100000015,
  0x1c0000005f00000023000000110000004c0000001800000000000000000000000000000000000000000000000000000008000000550000000a0000001100000055000000530000000600000064000000380000003900000064000000020000004f0000005b00000030000000100000003800000011000000200000000d000000030000001d000000330000001a0000001a0000000a0000003c0000003700000041000000360000005500000022000000320000003a0000004400000031000000190000002e00000039000000550000005d000000360000004b0000001500000001000000410000000800000007000000390000004b0000002c0000000d0000000500000049000000040000001b00000017000000260000004a0000000b0000004d000000320000001c00000030000000300000004a0000004e00000042000000120000003f00000046000000170000003300000060000000290000003f000000160000003600000039000000030000000a0000005c0000004a00000003000000140000000e00000008000000510000001f0000005a0000003b00000000000000330000004f0000000300000064000000560000003500000012000000530000001e0000004d0000004b00000028000000190000005c00000011000000550000002a000000040000002a00000051000000500000001b0000001a00000010000000090000001f00000061000000430000005400000000000000640000003c00000027000000350000006100000048000000540000001d000000490000005f000000040000000600000028000000610000000300000061,
  0x540000003a00000024000000050000005a00000021000000000000000000000000000000000000000000000000000000230000004300000050000000450000001d0000000100000041000000010000003a0000000c00000024000000600000002b000000400000000200000053000000370000004a000000420000001d0000005b000000050000004e0000000b000000250000001500000012000000300000005d000000330000001b0000000d00000049000000290000001f000000240000001a00000011000000520000004b0000004a000000560000004e0000005a00000003000000630000005f000000610000005f0000004e000000600000005c00000059000000230000005600000044000000010000001a0000003c0000000f00000022000000460000000200000051000000420000005e000000290000000e0000003c000000470000005a0000003400000051000000520000002c0000001000000056000000290000005500000010000000370000002b000000060000004d00000041000000410000002a000000120000003f0000000e0000005c000000440000005f000000590000000f0000001f0000003a000000190000005300000023000000630000004f0000004100000006000000210000002e00000044000000460000002d00000020000000250000000e000000470000002a00000019000000250000002e00000006000000220000004d00000024000000430000005100000041000000020000002700000013000000350000005f00000012000000570000003b000000560000004c00000046000000330000005c0000003f,
  0x170000001c0000003b0000006400000041000000160000000000000000000000000000000000000000000000000000001f000000540000004400000038000000460000002a000000210000004f0000001600000050000000090000002d0000000000000038000000140000000c0000002c000000100000003e0000006300000009000000200000004800000052000000170000004b000000360000003b000000460000000d0000000e0000000f000000430000005a00000064000000260000003b000000090000003700000050000000180000001e0000004800000054000000080000005a000000620000001300000035000000290000004a00000064000000120000005b00000062000000500000001600000008000000520000001d000000420000004d0000004d00000064000000530000001f00000002000000100000005d00000046000000610000003c00000027000000580000000700000015000000030000005e00000043000000260000005f000000560000001800000044000000170000001b00000005000000100000000800000014000000110000002a000000050000004e000000000000003c0000004f000000180000000a000000620000004400000023000000050000001e00000051000000270000005a000000020000002d00000010000000530000001f00000055000000210000005b000000220000004b000000500000003a00000002000000630000004b0000001d0000004c0000001a0000003e000000120000002c00000003000000280000002d0000001d0000005d0000002500000002000000250000003400000024,
  0x3500000031000000540000004300000045000000630000002e000000460000001a000000340000002c0000004a000000190000003b0000000300000002000000240000002a000000040000002400000012000000220000004e0000000200000009000000360000000800000035000000490000001c000000540000003d0000002a00000039000000560000001b000000640000005b000000130000003b00000029000000070000003c00000035000000100000001c0000005e0000003d0000000000000016000000420000003f000000640000003f000000140000003b00000002000000050000001f0000005e000000090000002400000026000000630000004900000026000000370000005c000000500000005f0000000100000060000000020000004f0000004f00000036000000610000003200000044000000430000005b00000000000000030000002d0000001200000042000000010000001d00000055000000360000003e000000300000005e0000001e0000001e00000020000000600000004f0000003000000056000000210000002a00000050000000290000002c0000005e0000004e0000002d0000004d000000540000000f0000000e0000005400000034000000380000002f000000060000000400000019000000050000003b0000004b0000003e0000000d000000370000003c0000003200000028000000120000003c0000002300000011000000460000002c0000006400000036000000580000005b0000002800000044000000140000005c00000042000000000000000000000000000000000000000000000000,
  0x290000002400000004000000080000003d000000190000001f000000220000004f00000039000000380000004200000060000000450000003c000000280000000d000000610000005b0000000b000000380000001000000007000000470000004300000063000000520000000d00000010000000210000006300000019000000640000004e000000160000004a000000010000000a000000520000002a0000003c000000350000000700000037000000310000000a000000300000003d0000000000000016000000420000003f00000064000000410000000300000018000000470000001a000000280000002300000038000000160000000c0000000a00000027000000560000004200000046000000600000000d00000052000000420000000e00000030000000300000004b0000004900000022000000160000005a0000004a00000000000000630000003e0000002d0000004000000035000000160000003d0000005e0000004e000000050000000e00000029000000290000001f0000005d00000056000000610000004d0000004900000006000000620000004e0000004000000064000000280000003d000000370000003c000000360000000a0000003c0000000a000000030000002c000000280000005e00000020000000540000003e00000030000000480000004d0000000f0000003100000018000000640000002d00000031000000250000001b0000001c0000003a000000280000003e0000000f00000055000000400000001c000000200000001a0000002d0000001800000025000000610000004d0000002700000004,
  0x200000005e0000001e0000003d0000006200000004000000460000005d000000540000006300000014000000030000003e000000480000002b0000004c0000003d0000003d000000620000002d000000180000003d0000005d000000010000002c000000140000002d00000024000000570000001c0000004800000046000000060000004900000028000000130000005e0000000c0000005b0000004e00000028000000420000004d000000530000000c000000260000004a0000001d0000004a0000005100000035000000350000003b0000000900000003000000500000001e00000063000000440000002a0000004d0000004800000033000000190000004e0000005300000023000000250000004d000000570000005e0000001300000045000000570000000b00000015000000200000001a000000140000002a000000400000000400000051000000630000003a0000000700000016000000180000001f000000600000001a0000002100000013000000080000002d00000033000000390000003b00000027000000460000005c0000004a000000520000003c000000640000000e0000000d00000003000000150000005500000037000000360000001d000000170000004e0000002300000007000000610000005f0000004c00000002000000220000002100000005000000110000003400000046000000620000001e0000000f0000005100000026000000030000004d000000000000001d00000061000000100000002b000000000000004c0000002e0000003a0000003a0000005800000005000000630000000b0000005300000020,
  0x540000003c0000000a0000005800000006000000440000002d000000230000005b000000000000006100000020000000550000003a000000100000001d000000150000000e0000003e0000001d00000031000000070000003c00000047000000190000003c000000600000004c0000002a000000010000001d000000100000004a00000043000000050000003400000036000000250000004d00000000000000230000002d000000580000002e0000001900000043000000520000004a00000001000000360000002e00000006000000330000005e000000350000002b0000004900000063000000400000005f0000000f0000003500000047000000480000001c0000003e0000006100000041000000560000004c0000005b00000003000000160000000b0000004f000000320000006400000056000000210000003900000026000000390000002b0000005200000049000000610000000f000000310000001d0000001a0000001e0000005600000062000000280000001f000000520000004d00000022000000380000001e00000015000000240000001a00000053000000370000003d0000004c000000110000005e0000004d000000230000003c00000029000000250000005b0000004f0000005700000064000000420000000d00000027000000310000002c00000013000000070000005e000000530000000f0000000f0000001a00000059000000290000001b0000005200000049000000090000001900000012000000260000002b000000540000003d000000440000004000000059000000390000005a0000004b0000005700000063,
  0x47000000300000002d000000300000003f00000003000000610000002a00000012000000330000001a000000510000000400000032000000620000005c0000002d0000001400000062000000640000005b0000000d0000000b0000003e0000004d000000460000001d0000001e00000064000000310000003f000000190000005b0000003200000046000000000000004000000010000000600000001d0000002c000000260000005000000021000000260000003d00000017000000630000005c0000005b0000004a0000002e000000410000005100000044000000230000002e0000001e000000230000003a0000005300000023000000190000002800000027000000570000002f000000110000003e0000004f0000004b000000250000002b0000005e000000040000002600000024000000010000004f000000540000002c000000230000002c0000005600000064000000370000001a0000005b000000200000005e0000005e000000290000004800000002000000580000000c0000000c0000000d000000350000004f000000300000005400000060000000030000001e0000002d000000320000002500000019000000550000002800000048000000080000005b0000003e000000350000000e000000320000004f000000470000005f0000002b0000003100000039000000430000005a0000004f00000000000000450000002c000000400000001d000000110000003c00000045000000290000004c0000005e00000012000000440000006300000021000000520000002600000007000000310000002c0000005d0000003b00000032,
  0x640000000f00000056000000350000004500000017000000050000001f0000000a00000042000000500000003b000000130000002000000019000000270000002b000000150000003c0000005b000000120000003400000057000000540000003100000063000000570000006400000058000000610000002500000058000000030000004b00000046000000450000000f000000590000001e0000000e0000003c000000480000001f0000004a0000002a00000055000000480000001000000061000000160000004500000008000000110000003b0000004d0000003e000000470000006200000023000000380000003400000016000000560000000a0000005500000050000000020000004d0000004e000000550000003200000055000000330000003a000000420000004d00000029000000290000005b000000390000004d0000004c0000002e00000008000000310000005800000063000000300000001e0000004c000000020000004200000053000000020000001b0000002c0000003b0000002a0000003d000000490000003100000040000000030000002d0000002700000029000000070000005200000057000000450000002000000051000000350000005a00000052000000300000002e000000020000005a000000050000002f0000000c000000140000004e0000001c0000000000000032000000590000005d000000030000002a00000061000000030000002f0000000d00000003000000610000004a0000003e0000003d00000040000000490000005900000007000000310000002e0000003e0000005f0000001200000050,
  0x2500000013000000310000005b0000001d000000640000002700000029000000010000003e0000000f000000030000001d0000006300000002000000360000004a0000004c000000150000004a0000000d0000005f000000550000000b0000003c0000003e0000000e000000340000001a0000005c0000001a0000001b00000008000000580000001e00000062000000220000000e0000003e00000002000000100000001700000049000000590000005a0000002a00000045000000500000000e0000001500000029000000580000000b000000110000002c000000590000003c0000005b0000000f000000180000005e000000630000004c00000020000000270000003a0000001a0000000a000000190000004f000000290000003900000029000000080000006400000025000000440000004c0000002900000061000000060000002e0000005b0000003e0000005f0000005f0000001a000000550000000a0000005900000021000000190000003c0000004900000058000000170000002d0000001c000000540000004b000000180000001a000000020000001e0000002b0000004d00000058000000080000000e00000060000000210000001d000000390000002400000034000000620000005a000000450000000f0000002c0000004b00000058000000590000000a0000001200000000000000310000003c0000000b0000003200000000000000310000005c00000030000000610000001c00000025000000230000000a0000006200000055000000080000002200000011000000620000002b0000001c0000005b0000002700000028,
  0x220000005e00000015000000170000005b0000001c000000470000004900000043000000070000000c00000020000000460000003c0000002e0000003c000000350000005c000000470000005e0000002f000000000000000b0000004c00000062000000370000004a00000057000000280000004d0000000300000062000000040000004e00000003000000140000001e0000005800000027000000490000000b000000310000003c0000004e000000350000001f00000064000000620000003c0000004e000000010000001e000000290000004e00000058000000090000005f000000280000001b0000000f000000250000000b000000080000003400000053000000440000003f00000008000000130000004100000004000000140000000900000042000000500000004e0000000e0000000d000000390000002b00000026000000220000000200000000000000570000003f000000330000000b0000005400000038000000080000002b000000090000005e000000020000001700000050000000180000001500000058000000220000002e00000037000000070000004a0000005b00000026000000190000003c000000140000000c00000046000000600000002a000000460000000a0000000b00000042000000060000005200000038000000210000002f000000340000004d00000044000000390000000e0000001a0000003900000048000000620000003a0000005d0000005700000056000000120000004b000000320000004b000000640000005a0000003800000052000000390000005f000000470000002c0000004000000024,
  0x5c000000000000003b0000003a000000610000004a0000004300000039000000330000004c0000004a000000520000001f000000520000004100000019000000130000005d000000240000004c0000000b00000023000000480000004d00000055000000290000001c0000004b0000001c0000004400000046000000540000003c00000033000000120000001b0000001d00000023000000360000004e0000003a0000002800000064000000570000004100000050000000510000003f00000054000000420000002d000000180000000d0000005e0000004f0000000900000041000000390000003c0000004a00000044000000150000004800000031000000590000001d00000023000000370000000d000000300000003f0000003f0000001800000030000000310000002400000011000000180000002c000000440000002400000056000000410000001300000017000000000000002e0000001f00000036000000050000000e0000002c0000003a000000180000004b00000002000000420000004100000043000000010000002000000062000000400000004b00000035000000480000003c000000240000001e0000004b0000006000000040000000470000000d0000003200000000000000150000003e0000005000000021000000110000003f0000003c000000130000005f0000000800000052000000610000002a0000001000000010000000520000000e000000470000005000000018000000090000002400000038000000460000005600000054000000420000004a0000001a0000003a0000000f0000000f0000000400000056,
  0x60000000c00000038000000520000003e0000002e0000004a0000004f000000360000005b0000004a00000032000000010000001c000000200000001000000006000000160000001c0000005b000000360000002d0000005d00000039000000320000003c0000001800000051000000340000004d00000028000000260000005b000000410000001200000004000000030000005b00000048000000090000000a0000002d0000000f000000510000001400000042000000400000004e0000003e000000560000003e000000420000003d000000350000005b00000061000000480000000b0000005d00000058000000270000004300000019000000280000001f000000290000003b0000000d000000210000000d00000014000000510000001d000000240000001a00000062000000210000003d0000003d0000003f00000054000000470000000d000000230000001a0000000b00000024000000410000000c000000060000002d000000520000003200000047000000120000001d0000004e000000380000003d0000005a000000090000002800000061000000180000002c0000003100000027000000110000006100000011000000190000004b0000004d000000510000003b000000260000004c0000002b000000270000004f0000001300000006000000600000004c0000000600000033000000260000001f0000005400000051000000580000005500000015000000220000002b0000002f0000000100000023000000190000001e000000440000003a0000002a0000000a000000520000005d00000023000000500000005700000021,
  0x1500000019000000490000005700000042000000600000000a00000064000000370000004500000031000000370000002e0000004e000000100000003000000035000000360000003100000063000000190000004800000008000000110000004a0000000b000000440000001d00000004000000530000002f0000001a000000420000004c0000003d0000004b00000012000000270000002700000014000000340000001d00000020000000410000001e0000003d0000000d0000002500000064000000480000001c00000020000000570000002200000017000000210000004a000000240000000800000047000000420000002f0000005c00000023000000270000003a00000055000000190000001500000026000000010000004e00000061000000130000000f0000001900000030000000030000002e000000200000001b00000046000000050000004c000000530000002a0000004c0000005900000064000000400000000b000000400000005d00000049000000170000003300000056000000530000003b000000050000000d0000001500000015000000390000000e0000002c000000030000002b000000460000004000000018000000360000005e0000001500000015000000220000002c0000005000000005000000200000006400000014000000150000004c000000130000005e0000004b000000010000001400000021000000530000003e0000003a0000002d000000160000003b0000005400000004000000090000002a000000380000000e0000001a0000003b000000110000000e0000003200000008000000340000002e,
  0x180000005d0000001f000000580000000f000000440000002d0000003c00000001000000590000005b0000004c000000550000005600000059000000040000002a000000140000001300000060000000100000001e000000500000005b00000013000000070000006400000029000000360000001b0000003000000012000000510000001f0000004e000000600000004600000003000000460000000d00000021000000210000005e0000000e0000001400000063000000150000002200000061000000400000002e0000003d00000061000000490000005c000000440000003b0000005d000000030000001200000020000000260000001d000000420000004e00000033000000480000001d0000000f000000250000006300000062000000580000004d000000060000004a000000020000003c0000002d0000004b000000540000000e000000440000000f000000300000005f00000028000000380000001e0000000f0000002a0000004e0000003d0000000e000000390000004c000000500000001d00000005000000380000004b00000041000000310000000f0000005e000000610000001e000000220000001300000032000000100000000800000036000000110000001b00000019000000430000000d0000004200000011000000540000005200000033000000050000001400000057000000060000002a00000063000000600000000b0000002c000000430000001f000000280000002900000011000000250000002e0000001400000007000000240000001400000057000000640000002500000039000000620000001900000028,
  0x630000000f000000050000003c000000190000001000000000000000130000001800000061000000040000003d0000004a0000003d0000000300000016000000390000005900000003000000350000001e00000003000000120000002b000000180000004700000032000000430000001e0000002800000039000000440000003e00000002000000540000001900000058000000180000004f00000054000000590000002c00000015000000090000002c000000070000005f00000014000000270000002500000000000000260000004d00000035000000290000003a000000000000001a0000001c00000002000000530000005c0000002c000000170000005a000000050000000000000062000000060000003c00000005000000130000000e0000001e0000001d000000420000004b000000520000003a0000003e00000052000000000000003a000000140000004f0000005e0000000d00000009000000340000005900000050000000640000003d0000002700000032000000080000004b000000600000000900000051000000600000000200000056000000620000005c00000025000000420000000f0000005b00000037000000180000001f000000120000000e000000070000003c0000001400000022000000210000004b000000640000004c0000003200000007000000070000001000000011000000450000000c0000000b000000410000002a0000002100000027000000050000003e0000003d000000430000000b000000000000005a0000003a000000110000000f0000000f0000004a0000001d000000370000003100000051,
  0xa00000042000000140000005c000000550000003d0000001a000000080000004900000056000000060000000500000050000000520000000d000000240000003e000000170000003f000000570000002c0000001e00000007000000210000002a000000410000003800000062000000380000003a0000003d000000210000004e000000340000005900000055000000470000003600000060000000380000004a0000004b0000003f000000080000002d00000023000000590000005100000016000000380000004f000000340000005f000000160000004d0000004d0000000c0000000d0000003c000000180000005e0000000b00000011000000500000004500000010000000340000000e000000310000000b000000420000003d0000000a0000004f000000210000003f000000380000000b000000530000002f0000004700000044000000210000003b000000060000004b00000025000000520000002c0000006400000012000000560000004b000000510000000a0000003a0000004e0000000b0000003a0000002b0000003a000000530000005600000025000000620000001a000000550000001400000007000000330000004e000000420000002e000000450000000c000000640000000d0000002d000000200000002b0000002f000000010000006000000008000000030000005d00000024000000580000002900000064000000540000000e0000004d0000005200000037000000560000005c0000000f000000330000003c0000001a00000058000000210000003f0000005a0000001800000016000000300000001700000018,
  0xb000000250000003e0000001e000000100000006100000041000000560000005c000000050000000c0000003800000035000000140000002a0000002100000002000000230000002900000049000000230000000b0000002a0000003700000002000000550000005a00000058000000400000002c00000048000000110000001e00000027000000530000001a0000004c000000400000002b0000001b000000380000004b0000004f00000002000000200000005d00000036000000480000004900000025000000500000000f00000034000000030000001600000050000000080000000900000023000000270000002800000047000000440000002000000028000000390000005f000000070000003800000021000000560000001b0000005000000025000000130000004c0000003f0000002c0000005100000064000000230000003a000000090000004d0000004a0000002800000025000000170000000a0000001c00000049000000090000001100000017000000280000005f0000001800000062000000010000000100000036000000570000000e000000020000003a0000001600000023000000380000001a00000000000000450000003d0000001e000000180000001b000000230000004e000000250000005800000007000000140000002c0000000f0000004a00000031000000610000004d0000000a00000032000000090000000c000000310000000a000000390000004100000001000000480000005500000063000000400000003e000000490000004e000000630000001f00000038000000000000002d0000001200000042,
  0x1a00000002000000370000002800000002000000130000000a0000002b0000001b0000005d000000240000005f00000014000000310000003400000029000000640000005a0000002c0000002000000027000000210000004400000031000000510000002b0000001a000000510000005d000000240000002c0000002e0000005b000000060000004e0000004e0000002f0000005a0000004d0000002a000000250000005d000000220000001f0000002900000015000000410000003800000054000000330000004b000000540000005f0000001c00000042000000460000000600000048000000420000000a000000550000005e000000200000001c0000004e00000054000000130000004f00000038000000320000004d0000002c00000061000000390000001f000000360000003b000000150000002e00000017000000630000005700000056000000510000002e000000200000003300000038000000340000002900000021000000160000003d000000250000001d000000360000003f000000060000004f00000028000000240000003e000000550000005000000010000000120000003c0000002b000000440000006100000036000000000000000700000046000000400000003b0000001e0000003000000053000000290000004c0000002b0000003400000016000000330000002e0000002d0000001400000054000000610000004500000030000000040000004e000000500000002e00000004000000310000000b00000052000000530000001b000000090000001b0000004d00000020000000340000004e0000003300000044,
  0x4e000000440000000f00000009000000220000000d000000010000003e00000011000000510000004b000000550000003e000000310000002400000001000000090000005b0000000e0000000d000000630000005100000052000000610000005e0000000100000006000000290000004b00000053000000620000005d0000004b0000001400000062000000480000004400000029000000520000002f0000004c000000380000002e000000290000000d000000040000004f000000080000004300000014000000560000001a00000055000000300000003a0000004000000032000000030000004800000040000000150000001f000000350000003400000003000000080000002900000032000000200000001f0000003500000001000000470000005e000000460000000a0000002b0000005b00000013000000030000004c0000001b0000005f0000003800000050000000480000000a00000029000000230000000a0000005f0000001e0000001e000000080000003d000000440000001a000000120000003a000000040000005f000000530000004b0000004400000011000000630000005c0000005a00000018000000420000005b00000020000000320000002f000000190000005e0000002e000000300000005d000000290000001e000000150000001d000000440000002f000000170000002f000000400000006200000000000000310000000c00000046000000540000004700000058000000480000002400000033000000280000000b0000001e0000001f000000170000002b0000006100000010000000640000000100000001,
  0xd00000011000000630000004a000000490000003f00000023000000100000005800000052000000030000001b00000016000000270000002c0000004f0000000f00000052000000600000002b0000000c000000010000002900000020000000520000002d0000004400000027000000030000001d0000002c0000002600000044000000570000005300000010000000070000002a0000004000000037000000490000001200000035000000020000001b0000001700000042000000110000004a0000000f000000430000003e00000016000000290000000d0000000f0000000a000000250000002f000000370000005400000029000000130000000d000000100000004f00000017000000510000000400000060000000210000002a000000250000001400000052000000060000002c000000630000002d00000001000000620000005e00000041000000000000006100000003000000500000003200000036000000590000003c0000002100000043000000520000004900000049000000340000002800000001000000240000002d000000260000002b000000060000003b000000060000003c0000002b00000003000000140000003a0000000700000026000000440000006400000007000000010000001b00000034000000090000005f00000005000000270000005e0000002e000000520000004c0000002d00000054000000030000003b000000360000001a00000018000000150000000e00000000000000440000006000000037000000620000005e00000022000000360000002100000000000000540000004f0000000c00000010,
  0x2f000000040000006100000057000000490000004a0000004900000062000000240000002f000000030000000a0000005e0000000e00000060000000340000003c000000140000002e000000620000003d0000002c000000030000000a000000120000004300000017000000350000005e000000170000000700000023000000520000002e0000004c000000570000004300000037000000120000004d00000047000000160000004600000031000000020000002d000000500000002a0000001b000000540000005c00000018000000390000004900000014000000330000003400000017000000540000005d0000002f00000015000000410000003a00000023000000020000000d0000004c0000003a00000048000000180000002f000000030000006400000001000000010000003c0000005c00000024000000250000003e000000570000003f0000000200000049000000070000000f000000510000000e000000420000004600000057000000040000000000000006000000200000004e0000003a0000005400000018000000240000000a00000059000000580000005100000058000000260000000600000021000000580000003b000000340000002700000033000000450000000d00000061000000100000001d000000640000000e000000230000004200000002000000350000006300000058000000460000000b000000150000004a000000290000005a000000290000003200000014000000430000003f000000370000000f0000002e0000004800000026000000460000003100000055000000100000004a0000002f00000020,
  0x480000002a0000005c00000007000000280000003a0000005200000016000000340000003a0000000300000016000000510000001b00000047000000430000002700000038000000360000003d00000042000000070000004a000000350000005d0000002a00000052000000580000002c00000047000000260000005200000060000000450000003b000000600000001a00000055000000260000003b00000062000000190000006000000014000000260000003800000064000000060000004d00000046000000620000005a0000005700000042000000570000001d000000150000000e0000006200000015000000160000004200000064000000200000005b0000003400000025000000160000000d000000170000005700000013000000150000001900000052000000210000002100000053000000060000001c0000000e000000430000002b0000005900000016000000510000001e0000000e00000041000000050000001a000000260000000100000028000000010000000500000064000000000000005d000000390000001d0000001a0000002a00000033000000100000003c0000003b0000000b0000003b00000016000000450000001e0000004f00000045000000150000002600000033000000360000003a00000029000000200000000d00000002000000450000001e000000420000003000000015000000250000003b000000150000002f0000006100000058000000180000004c0000002b00000000000000450000003a0000001900000003000000050000003c0000005a00000031000000200000003a000000440000005b,
  0x40000003c00000014000000130000004600000013000000290000001f0000003c0000005e0000002c0000000b0000005d000000480000001f000000070000000f000000280000004b0000001e000000400000000e000000370000006400000008000000630000001400000055000000200000000500000043000000610000004100000030000000440000000400000017000000630000000900000035000000600000004400000011000000390000004f0000004600000031000000190000003000000038000000430000000200000053000000140000000000000033000000450000003a00000047000000020000001f000000090000002c0000000c000000340000000f000000270000004c0000000a000000570000003c0000001c0000005d00000050000000100000004e00000044000000090000004d000000020000004a00000059000000500000000c0000005400000011000000310000003a000000630000000000000057000000150000002f000000620000000400000050000000380000001d000000350000002f000000590000003a000000510000003e00000025000000450000005b000000270000001a000000310000004400000035000000380000001900000052000000030000005d000000540000002e0000005a000000410000004d0000002c0000005f0000002f0000000b00000034000000090000004400000001000000210000001600000019000000090000005c0000000b00000002000000030000003a000000450000003e000000160000001d0000001800000015000000110000004e000000490000000900000002,
  0x490000003800000007000000300000003e000000240000005a00000033000000470000000c0000005300000039000000590000001f0000004e00000061000000630000001f00000022000000200000002300000060000000470000002b000000530000001b0000000f000000070000004d0000002b0000002f0000005a000000410000003700000044000000540000003a0000000e00000055000000170000000e000000640000003f00000038000000080000003e0000000d0000001a00000024000000240000004d00000020000000540000001500000030000000440000003c0000005d00000009000000180000002a0000005b0000000c00000034000000610000004d0000003a0000004e00000000000000040000004a0000005b0000000c00000015000000600000004b0000000b0000003a0000002c000000060000005e0000000c00000032000000080000001800000038000000390000003e000000270000005c0000001e0000001200000059000000640000005400000033000000640000005c0000005a0000001b000000570000001f0000003d00000020000000400000001c000000550000001300000041000000370000002a00000036000000040000000c0000002400000020000000120000000a00000055000000150000002000000052000000220000002e0000004d000000090000002a0000004f000000190000003e000000100000000b0000000f000000260000003900000043000000400000001400000029000000420000001a0000000d00000005000000520000002b000000070000005c00000011000000170000005d,
  0x2b000000630000004f0000004c0000003b00000008000000630000003400000003000000050000005e000000430000004900000038000000420000004f000000380000003f0000004500000027000000260000004700000027000000170000000b000000050000004d0000003e000000490000002a0000000a000000170000005300000004000000620000002e000000450000000b000000420000005b00000015000000130000000e0000002e00000020000000100000005c00000060000000320000005c0000000d0000000900000055000000070000004d00000042000000200000001100000036000000160000002c0000001a000000390000005a000000600000001c0000005e0000004f000000560000000f00000016000000060000004c0000000a0000002e0000000a00000032000000230000005400000028000000420000004800000015000000110000001a0000002b0000000b0000001000000021000000510000003c00000033000000450000002f0000002e0000003300000041000000600000001a0000003600000019000000280000005700000000000000110000005800000001000000430000002c0000003c0000001c000000100000000d0000001e0000004d000000440000005d00000012000000270000005e000000130000006200000013000000360000002900000005000000590000002f0000003a0000004a00000040000000270000005d0000000000000035000000520000003600000013000000590000000e000000320000000800000011000000530000003d0000002900000004000000410000004700000028,
  0x1c000000350000000f000000450000001e0000000b00000050000000570000003c00000064000000120000002d0000001d000000120000000a0000000b000000320000002f0000005b0000003e00000020000000250000000a0000005e0000001d0000004500000045000000090000001700000040000000080000001c00000024000000470000002500000023000000470000000d0000001400000049000000480000002e0000005a0000004d00000042000000020000002400000013000000340000002200000003000000310000002f00000047000000480000003400000035000000250000000a0000004a000000060000001700000007000000090000000c000000420000000100000053000000040000000500000061000000640000001b0000000e00000015000000610000005e0000002700000053000000550000003d0000005c0000001b00000038000000470000001600000026000000180000001c0000000b0000001f0000004600000018000000180000000100000061000000550000005500000003000000080000001c00000060000000620000005a0000001a00000061000000050000002c0000004f0000005f0000001000000020000000350000004e0000003c0000005b000000310000003a00000037000000120000002a0000004d00000057000000280000004900000013000000040000000e00000024000000050000003e000000510000000b00000055000000500000005a0000006000000036000000390000003a00000004000000360000003b0000004c000000310000003000000020000000600000005a0000004d,
  0x4b0000002e0000005700000043000000590000002900000054000000080000002f0000000d00000049000000110000002b0000006100000041000000060000003a000000370000001a00000015000000330000000b000000350000003f000000000000002a0000005b0000005f0000004f0000005d00000020000000590000002f0000000a000000490000000d000000600000000c000000130000004b0000004d000000550000000d000000290000003700000062000000400000005d000000110000003b000000090000003b000000300000003c000000520000001300000036000000340000000500000002000000300000003e0000001b00000001000000530000000a000000510000005d0000000c0000005700000008000000190000005e000000240000004c00000014000000390000005700000029000000440000002600000015000000130000001200000008000000030000003d0000005200000037000000280000001c000000260000006400000030000000040000002d000000640000001e0000005c000000340000001a00000041000000490000002a000000450000001a00000000000000140000004e0000000e000000260000001d00000010000000200000003b00000036000000430000002400000034000000400000002a0000001b00000040000000020000000c000000330000003b0000001a0000000c000000210000005200000045000000050000005f0000004f0000000c000000240000002f000000360000003500000009000000130000002200000057000000500000003b0000005100000022000000560000002c,
  0x25000000530000001900000041000000170000004d0000000c0000000d0000000a0000005400000005000000230000001a0000002b0000003c0000004300000020000000430000001400000013000000560000003200000059000000030000004400000008000000460000000c0000002e0000004c0000003a00000000000000400000004a0000003000000062000000030000000c00000013000000060000004b0000000b000000360000003000000024000000160000003f00000026000000160000002300000041000000170000002200000051000000010000006000000016000000420000004b000000360000002e000000170000004c00000048000000410000002e000000080000002f0000003d00000016000000060000001400000057000000040000000f000000150000000f0000000b0000001f0000001b000000580000000f000000270000005e000000560000004f0000001d0000004a0000004300000042000000290000000b0000003c00000033000000190000005d0000001b000000320000000d000000060000003f000000330000004e0000002e000000560000005800000053000000020000005c0000005d0000000600000057000000070000005d0000002900000060000000280000003e000000600000003b0000002c00000028000000340000005c00000030000000450000000000000000000000000000000000000000000000000000005300000044000000590000000c0000005600000001000000270000004a00000004000000310000000600000040,
  0x510000003d0000003500000054000000190000003b00000062000000610000001c0000005d000000320000003e0000004000000002000000570000002c0000005e000000340000006100000028000000540000000d000000410000000d0000002700000020000000610000002f00000011000000150000004b0000005c000000620000002500000018000000420000000100000000000000160000003900000043000000280000001d0000000f000000310000003a000000120000002700000042000000190000002c000000530000004d000000180000002d0000004300000009000000460000002a000000050000004f00000009000000150000003f000000430000001800000063000000640000002d00000020000000550000006300000055000000070000005000000039000000590000003d0000001a00000007000000010000003e000000010000005f0000004f0000002e00000013000000300000002c0000001200000003000000410000004b000000420000001b000000070000004d0000004100000018000000510000000a000000110000002b0000001f00000002000000200000002100000046000000370000005c000000470000004b000000410000000400000051000000480000002f0000001900000026000000480000000e000000120000003a00000064000000120000001e000000080000002c000000250000005100000049000000560000001a000000460000003100000030000000590000001e0000000000000000000000000000000000000000000000000000000f0000002c0000005700000051000000500000004f,
  0x500000003f0000005f0000000a00000009000000090000004f00000053000000530000004e0000004900000013000000490000001e00000031000000040000001c0000000a0000003b0000000a0000000a00000013000000330000001200000014000000540000005800000054000000390000005a0000001a00000062000000070000002c0000001e00000036000000410000001a000000640000002d0000002500000061000000550000003e0000004700000033000000420000003c00000064000000000000002b000000530000003f000000480000002900000059000000270000000a000000240000002f000000540000001c0000001600000008000000540000001b000000020000005a000000100000001a0000001a0000002300000034000000500000001f000000450000002c000000050000003e0000003800000035000000280000001800000037000000380000005600000012000000450000004b0000002c000000030000000300000049000000490000000a00000019000000630000005e00000014000000640000004b0000004900000056000000310000001c000000380000001c0000002500000021000000260000002f0000001e000000130000003a0000000a00000032000000110000003d000000580000000a00000047000000590000003c000000340000005400000001000000070000000f00000015000000580000000a000000490000004500000018000000100000003600000064000000170000002e0000004b0000000e0000002f0000001a0000001100000014000000300000004a000000290000003a00000020,
  0x3c0000004c0000002d0000002a000000410000000e000000100000003d000000610000003d00000001000000020000001b000000180000005700000002000000170000003b00000039000000130000005d0000005c00000048000000400000003e000000340000000a00000048000000040000004f0000002100000031000000300000003c00000035000000640000005b000000280000004300000038000000310000004e0000001d0000004c000000480000000b0000001b000000300000000900000056000000070000005d000000470000005a000000490000000e0000003b0000001e000000440000005c000000600000004e000000330000003e0000005d0000004a0000000800000019000000290000000900000022000000010000004500000051000000450000006300000049000000480000001f0000000d0000000800000028000000590000000000000039000000020000000d000000640000000f0000000d00000040000000430000003b0000000c0000003c000000030000001b00000023000000640000004b00000031000000460000003e0000004c000000120000000f0000005500000042000000460000004f0000001b0000005e00000034000000420000002d0000005d0000005f0000005d00000064000000220000004e0000004c00000033000000270000002b000000420000002a00000036000000200000001800000031000000530000003a000000030000002f0000000a00000030000000010000004600000012000000290000004e0000002700000043000000130000004900000044000000410000000c00000056,
  0x5f000000240000004f000000130000000e00000027000000140000002d0000003900000009000000170000004f000000140000003f0000002b0000006400000045000000410000006300000009000000310000000b0000006300000001000000210000003c000000140000002500000041000000300000004d0000002b000000500000001f00000050000000150000004300000056000000470000005b000000300000004c000000470000004b0000000f0000004a0000001600000034000000070000003d000000060000000d000000440000003b000000060000000c0000003b000000170000001a000000260000002e000000060000001a000000250000005d0000003c000000200000002d000000470000002b0000000c000000480000005a000000240000005200000025000000130000004c0000000d0000004a0000000e000000110000002e0000006000000050000000520000001c000000630000005600000038000000220000000400000007000000480000005a000000080000006100000056000000020000003a0000006200000030000000230000005a000000400000004d0000002d0000000d000000380000005c000000380000002300000004000000140000001300000004000000010000003b0000000b00000063000000360000001f0000005700000034000000100000002d0000001a000000220000004b0000004800000016000000450000001d0000001c0000000d0000003e00000061000000270000003b0000004f00000059000000280000005f000000440000005d000000060000001e000000560000002a0000002a,
  0x1500000003000000320000001e0000002f00000004000000110000003a000000460000005900000024000000150000005c0000000400000058000000200000002900000054000000630000002500000025000000230000000b0000004100000048000000030000001400000059000000180000005a00000008000000160000003c0000004c000000310000002600000011000000120000005c000000060000000f00000048000000640000001a0000003f0000004a0000003e000000520000003f0000004f0000005e000000020000003000000003000000480000002d000000460000001f000000180000000e000000180000000d000000210000001a000000630000002800000025000000020000003e000000460000004f00000061000000550000002f000000180000000f0000003c0000004600000011000000500000000f0000000a000000010000001f00000038000000360000005c0000002100000024000000040000002d0000002a000000610000002b00000024000000240000002d0000005c0000001d0000000c000000320000002e0000000e000000030000000f000000590000003a00000035000000180000004100000032000000350000002d0000002d0000006200000036000000450000003f00000011000000030000004700000060000000110000002c000000210000004600000019000000530000005f00000038000000620000001b00000036000000280000005c00000033000000420000005300000026000000550000001d000000630000004900000001000000120000001c00000041000000530000001a00000061,
  0x570000000e00000001000000380000001400000026000000290000005a00000054000000450000002f0000001e0000002000000035000000600000001a000000580000004e00000027000000080000002c000000350000002b0000000a0000002700000047000000300000002100000015000000480000004a00000060000000380000004b000000240000004e000000470000003a0000001d000000080000000c0000005d00000024000000290000000e0000002f0000005e0000000f000000230000000b000000100000002d0000004b0000001c0000005d00000063000000290000004000000046000000170000005500000040000000150000005b000000610000005d0000002500000008000000520000002e000000180000000d000000450000004600000005000000480000001a0000001400000030000000370000002c0000005e000000280000005500000010000000070000001d000000610000001b000000440000004d000000320000000500000001000000570000003200000006000000440000001c0000005a00000059000000160000005f00000043000000630000005f00000051000000260000002e0000004b00000063000000090000005a0000002800000021000000630000004c000000120000005800000004000000040000001300000018000000430000004f00000023000000530000003b000000520000002400000047000000020000006000000013000000630000000a000000130000005c0000005d0000001b0000005d00000010000000420000004900000041000000050000003f000000100000000600000016,
  0xb0000001c000000000000001b0000001100000007000000360000004e0000004c0000004c000000630000005f0000005e0000003c00000056000000580000003a0000005700000052000000440000002e0000003b0000005100000031000000460000001d000000370000001b00000015000000370000003b0000002b0000000a00000048000000110000005500000010000000470000002f0000004c000000310000001f0000004200000002000000020000005b00000014000000600000005700000002000000220000005500000035000000470000005e0000000d000000070000003600000024000000310000002e0000003b0000004d000000070000004d000000230000002600000020000000550000005e0000000f0000000a0000004e0000002c0000005c00000064000000070000004e000000010000004000000057000000220000004f0000003c0000002e0000002b0000004c000000560000002c00000051000000480000005f000000240000001300000017000000480000003b000000520000003e0000002c00000062000000100000003e0000003b000000150000001e000000010000002b00000021000000100000004e0000005f000000330000005d0000003b000000540000005400000051000000610000003800000029000000160000005600000006000000370000002e0000005c0000001a000000300000003800000005000000270000005000000059000000060000003e0000002a00000015000000420000003e0000001a00000009000000210000005c0000003b0000002000000037000000050000005000000004,
  0x270000003000000000000000390000005f0000002a0000004f00000050000000410000005e0000003a00000001000000040000004a000000380000005d0000000c000000330000001d000000150000002e000000290000004500000017000000310000002f0000005100000028000000160000001c000000640000001c0000005c0000003e000000640000002e000000410000005500000033000000080000003b00000027000000030000005100000013000000470000005e000000220000000e00000032000000400000004300000024000000490000003d0000005000000040000000620000002a0000000f000000160000000000000002000000420000005e0000002800000047000000460000003d0000001d0000001400000054000000370000005e0000006300000039000000560000005d00000039000000440000003d0000003b0000000a00000060000000570000001e000000380000000100000047000000270000003e000000640000001500000062000000590000003c0000002c000000110000003c00000004000000280000002c0000004d0000005b000000480000001d000000630000005000000005000000340000001900000055000000430000001e0000004b0000000e000000360000003a000000080000004e000000170000003b00000045000000080000001c00000055000000600000003d000000450000003e00000011000000330000006200000024000000130000003000000055000000600000002e000000500000003d00000058000000000000003f000000310000001d0000000a000000290000004300000046,
  0xa0000002d000000510000005e0000003a00000060000000290000000b0000003100000040000000190000004900000019000000630000001a0000002d0000006100000057000000000000000c0000000b0000005a0000002500000006000000590000002e0000002e0000004e0000000200000012000000490000000000000041000000150000004e0000003a0000005b0000004000000033000000090000003a0000003200000003000000230000000300000042000000540000004000000010000000380000002e00000037000000440000003e0000004d00000029000000350000001d0000001f00000031000000140000004a00000006000000060000002a00000034000000270000003a0000001900000011000000350000004c000000070000002a000000280000001d0000001700000005000000210000002d000000550000002f0000003a0000002e0000005a00000013000000380000005e0000002c0000004200000009000000260000003f000000440000003a0000005e0000002800000015000000060000002f000000610000000700000060000000590000000a0000001f0000000500000042000000120000001b0000002d000000190000005c000000150000005f0000002700000010000000110000000f000000110000004d00000011000000580000001700000029000000230000003000000036000000010000000f0000005a0000000c0000001d00000032000000630000001200000045000000460000002f00000032000000120000004c000000490000001300000053000000360000000b00000015000000150000004c,
  0x39000000370000002000000002000000140000005c00000035000000240000000700000017000000240000000600000034000000280000000f00000037000000260000002d00000015000000150000001f0000005e00000015000000200000005a000000480000002d0000003f00000005000000430000000d000000480000005f0000001e0000001b00000020000000060000005000000054000000430000000700000024000000490000002d000000410000006100000060000000510000005d00000059000000080000000f0000002f000000520000001b000000130000004c0000003b000000540000004a0000004500000007000000200000003d000000600000003e0000005700000015000000330000002e00000009000000130000004b0000003a0000002f0000000e0000002d0000003c0000000b000000340000002f0000002c000000590000004d0000006400000037000000410000001000000059000000130000002f0000005e0000005a0000001b0000004c0000000f00000012000000450000005400000016000000050000003800000017000000400000005c000000490000002c000000360000005b0000004f00000059000000210000003c00000062000000300000001f0000001100000050000000160000005e0000002e0000000f00000061000000370000002c000000050000004700000023000000260000004000000022000000420000005a0000003d000000600000000d000000230000000a0000006000000034000000510000006100000047000000640000000e000000640000003b00000021000000590000004c,
  0x420000005e0000002f0000002f0000004a0000000f0000004000000002000000250000000500000048000000580000002c00000054000000490000000e0000004b0000003c0000001c0000003000000030000000570000005c0000005000000053000000030000003f000000260000003e0000000b0000005b000000530000002d0000004b0000001a000000520000000e0000004a0000001c0000001b000000550000000000000034000000400000000f0000002400000047000000460000001400000054000000480000005e0000004f000000460000002300000047000000510000003b0000001a00000023000000030000002f000000640000002a0000004500000002000000370000001f000000080000000c0000003700000038000000130000003400000040000000560000004f0000001400000039000000310000001d000000420000006300000057000000570000002a00000001000000370000005c0000000a000000470000005c0000000b0000001000000032000000120000002d0000001e000000290000003e000000240000002c000000120000000a000000490000001d000000450000004f0000003f0000005b0000003700000037000000360000004c000000220000003900000017000000610000001e0000003a00000019000000320000003c0000003a00000030000000640000004300000044000000180000000e000000230000004800000028000000280000004b00000018000000460000000d0000002f00000029000000240000006000000028000000330000001f00000020000000360000000e0000003a0000000a,
  0x10000000080000001d000000500000005900000017000000130000005a000000530000004b0000005500000008000000490000001e00000057000000500000004d00000022000000290000004a000000020000005e0000002d0000001b0000002e000000530000002e0000003600000018000000200000004400000063000000370000000f00000046000000000000005e0000005d000000610000004a0000001c0000001e000000110000004f00000053000000020000003e00000009000000510000003e000000340000005c0000000a0000001f0000000f00000043000000210000003c0000002100000022000000290000005d000000600000003d0000000500000005000000210000001100000031000000290000000b00000043000000260000005d0000002b0000001000000021000000610000001c0000006200000042000000320000005600000026000000300000000a00000062000000470000003b000000250000001e0000003500000050000000540000000d0000005e000000110000002500000028000000420000001f0000004e00000048000000530000004a00000041000000030000003c00000031000000160000004f0000003d0000006100000015000000430000001b000000500000000b00000060000000100000003200000030000000230000002b0000003900000029000000610000004c0000005d0000001a0000004900000049000000490000001d0000001a0000001a0000002100000006000000400000001400000054000000110000005d0000003d0000003c0000004800000044000000280000005b0000003e,
  0x540000002100000003000000160000002a000000290000003c0000005f000000110000000d0000003c0000002b0000001e000000350000003f000000470000004a0000005900000028000000200000002800000007000000250000005100000052000000080000002300000008000000640000001e00000038000000550000001c0000003800000046000000140000005b00000007000000170000005800000012000000080000002e0000003a0000003200000026000000510000000e0000001d000000310000002d00000061000000580000005100000046000000510000001c0000004200000009000000080000002c0000004e00000004000000270000006400000062000000640000001a00000038000000630000000e000000070000006300000011000000040000001a000000160000002c0000003500000015000000220000002b00000024000000310000002f0000003100000050000000530000002c0000005d00000004000000070000004d0000005f000000620000001b000000270000005d0000004e000000610000001000000054000000260000001600000015000000240000001100000041000000540000000600000050000000070000003c0000004c0000005b00000017000000570000002b00000002000000590000001a000000440000003a00000049000000010000002300000009000000600000003d000000480000002200000030000000120000003b0000001000000006000000430000000400000005000000610000006200000047000000530000004a00000019000000110000001e00000019000000310000000f,
  0xa0000000d0000004f0000003700000064000000570000005d0000004c00000003000000500000004b0000004b000000150000006100000055000000290000001c0000003000000046000000410000002100000033000000140000005000000034000000030000003f0000003e0000004d0000004a0000001c0000001500000025000000510000003800000053000000290000000f00000020000000000000002a00000040000000040000005e00000025000000330000005a00000040000000450000000a0000003f0000005b00000044000000310000000c00000035000000470000005e0000005f000000200000000a00000024000000170000002d000000150000005e0000005e0000001a000000620000005000000032000000020000003d000000440000001f0000004300000054000000350000004b000000210000000c000000170000000600000010000000240000001f000000440000005b0000003b000000020000002f0000006000000049000000230000002c0000001d0000005800000062000000120000005c00000031000000060000005000000013000000290000002000000019000000460000001400000015000000620000005b00000000000000230000000000000026000000610000002400000006000000280000000500000061000000000000003a0000002100000030000000600000005d0000005200000047000000140000004a000000120000000c00000002000000110000004e0000002f0000006400000003000000480000001700000016000000540000001f00000064000000510000002d0000003e00000014,
  0x240000005d000000070000003e0000000b000000260000003a0000002e00000041000000350000003600000003000000210000005c0000004600000059000000550000000700000047000000510000003900000013000000470000002a0000000a000000170000006300000019000000380000004e0000001d000000200000003700000001000000630000000200000012000000560000003d0000005c0000001e000000090000005c0000002d0000003e0000004c0000004f0000003a0000000f000000570000005b0000001100000036000000120000002b0000000e0000002e0000003b00000059000000160000003f000000250000006400000046000000080000002f0000004b000000640000005600000050000000370000001d0000002f0000003600000057000000530000004800000009000000630000005c0000000f0000002f0000003d0000002800000058000000290000000d00000063000000260000004f000000310000000f0000003a0000006100000028000000000000001a00000020000000370000000a00000032000000190000000d000000050000001d0000003f0000001c000000150000002f0000002c000000330000003f000000120000005500000045000000190000002e00000039000000080000005d000000230000002b0000006200000010000000610000005b0000004f00000034000000280000001200000037000000480000001e00000042000000020000000100000027000000330000003800000045000000070000003d0000001100000060000000580000003f000000030000002e0000001d00000010,
  0x370000000a0000002d00000014000000100000002a000000140000003500000004000000340000005600000000000000070000001e0000001d0000001a000000140000004f00000003000000590000001c0000004c000000520000005a0000005d000000510000000f000000130000004500000018000000500000002e00000053000000360000005b000000020000004a0000003800000027000000410000005700000010000000280000001e000000570000000c0000002400000041000000460000001a0000005b00000042000000360000002a000000280000003100000011000000210000005f000000230000001300000042000000370000003f0000004f0000002b0000002d000000270000000700000020000000230000003b000000080000004e0000002c00000029000000060000000d0000005c00000038000000530000004000000057000000400000004d0000003d0000005500000006000000640000001400000022000000090000004f0000000f000000530000003b0000000200000062000000470000003e000000080000005400000061000000540000000200000019000000200000001400000062000000210000004c000000390000005b000000470000005d000000080000000e0000004e0000001b0000003e0000001300000049000000040000005a0000000a000000380000003500000019000000210000002f0000002f0000003700000060000000630000002f0000003e0000003e000000020000003a000000150000001b0000003100000032000000420000004d000000220000000b000000260000006100000015,
  0x370000001700000061000000160000004a0000005c000000120000000f0000005200000059000000320000004b0000004a00000034000000190000005a0000005500000050000000110000003600000002000000520000001b000000340000003d000000420000001300000051000000100000004a0000004400000031000000450000003d000000190000002e000000570000005c000000550000001d000000000000000f0000000e0000001600000011000000300000001c0000004a00000039000000380000004f0000000e0000004d00000052000000610000004f00000015000000320000000d000000490000005c0000004e000000320000002500000057000000620000004a000000620000000e000000050000003c000000640000005700000012000000220000000b00000054000000170000001700000005000000300000000b0000004a000000480000003b0000001f000000230000002700000056000000460000006000000036000000200000003c000000420000000d000000630000000a0000005c000000310000000600000007000000340000002d0000001b000000380000003200000040000000300000000f00000038000000010000005300000016000000120000002600000026000000630000000c0000003c0000002c0000001d0000001c0000004800000027000000300000001c0000005500000024000000030000004300000036000000450000004f000000180000005200000045000000560000000c0000001c00000002000000450000000100000055000000550000002800000019000000330000002b00000011,
  0x4a0000000900000018000000570000004900000056000000400000005e000000540000004a00000034000000290000000c000000000000000c000000020000000b000000030000000700000022000000580000001000000007000000100000005600000052000000100000005200000005000000620000003e0000000c0000005e0000001c000000100000000a000000350000005e0000004f00000027000000510000002700000027000000220000000e0000003a00000014000000330000000d000000640000004200000033000000310000003d00000023000000460000003b0000004a0000001a00000000000000040000001f0000002a0000001e0000004300000032000000530000001b0000000500000001000000600000000f0000000d00000064000000510000000c0000003000000012000000410000004e00000057000000010000001900000036000000030000001f0000005100000063000000200000002700000019000000450000004d00000009000000430000002d0000002e0000005d000000240000002800000005000000340000006300000035000000270000000a000000480000003c00000006000000190000005c0000001f000000110000003c000000570000001200000018000000020000001d000000490000005b00000029000000000000002900000006000000020000005e000000490000002200000019000000460000003f00000052000000220000005500000056000000600000005900000025000000520000000c0000003d0000000f0000004e0000001e00000058000000330000000d0000000e0000004b,
  0x10000000d00000028000000220000001e0000000c0000000b00000015000000210000005e0000002c000000480000001b0000004b00000033000000620000000a000000430000005b00000050000000430000000d000000600000002600000047000000060000000e00000013000000640000002c000000230000004c0000004400000050000000150000001300000056000000510000003100000026000000590000005100000054000000110000000c00000060000000030000003600000030000000180000003c0000004c000000250000002800000030000000220000004d0000000c00000034000000060000003600000043000000150000000e0000002c0000001b0000005500000026000000580000004d000000530000000e00000046000000140000001600000037000000240000003b000000310000001e00000004000000070000003a0000001c000000390000004d0000000e000000220000004000000014000000010000000a000000150000000a0000000600000050000000630000004300000002000000410000001b0000001c0000004e000000460000000f00000032000000310000000c00000055000000120000000b00000018000000580000001d0000004d000000550000001a000000520000001c0000005e0000001800000041000000370000003e000000550000000300000055000000220000004c000000130000004b000000480000002400000025000000400000002f0000001e0000002f000000510000004f0000004f000000460000004900000038000000590000001e0000003c0000002b0000001c00000054,
  0x30000002d0000000f0000005a000000020000004600000049000000010000001c0000005b000000220000002f0000003c000000420000001400000063000000270000004b000000210000005e0000000c0000005b0000000400000039000000430000003b000000100000004400000042000000490000000800000060000000380000003c0000005500000055000000520000001c0000004c00000042000000460000005f0000000c00000040000000200000005b0000005e0000003c000000240000002a000000190000003400000025000000030000000000000051000000440000000300000059000000230000001800000014000000080000005e000000250000005e0000000e000000300000000100000027000000060000005d0000001e00000003000000290000003d000000300000001d000000130000005b000000220000003c000000040000006400000012000000530000003d000000630000000e0000000d00000001000000310000004c0000005e0000002b000000250000002900000005000000250000001d00000055000000160000005200000045000000140000000a000000290000000e000000200000002500000006000000490000006400000024000000380000002700000062000000520000005d0000005d000000430000000b000000400000001c000000320000003c000000530000005e0000005d000000590000000800000007000000080000000f0000005600000034000000250000003b000000300000004e0000000d0000003c000000180000003200000007000000490000001a0000003a0000000300000018,
  0x500000002a00000051000000240000004d0000001b0000002a0000002c000000570000002e00000014000000430000005a00000014000000150000001e000000570000001400000013000000060000004c00000012000000140000001b0000001a0000003e0000000c0000002e000000460000005f000000540000003e000000380000005e0000004000000004000000610000000600000016000000520000002b0000000e0000005c0000005d000000470000001400000004000000360000001b0000001b00000053000000180000003300000029000000640000000700000018000000110000003a000000320000001a0000005a0000005e000000250000003f0000000e0000001a0000001c000000000000003d000000250000006400000038000000620000002c0000002f0000004800000023000000530000004700000023000000290000000b0000003d000000220000000c00000005000000470000002b0000003f000000460000002a00000049000000410000005000000012000000420000005900000013000000240000001b0000004b0000003f0000005b0000005100000043000000580000000d000000500000005b0000004b000000520000003100000007000000400000000c000000200000001d0000001c0000004700000013000000370000004d00000015000000370000003b000000010000003e00000003000000400000004f0000004600000019000000610000005f0000004e0000001a00000043000000140000004f000000190000003f0000005a00000028000000300000002400000062000000490000001f0000001f,
  0x700000031000000220000002500000013000000060000001a0000001f0000003e000000180000005b0000002600000008000000550000000a0000002300000055000000530000005f000000010000002d0000001400000001000000630000001d00000004000000010000003a000000120000004a0000003f000000360000001c0000005500000048000000070000002c00000030000000560000004c0000000900000025000000630000005000000052000000120000003b0000002c000000580000004500000023000000140000005900000051000000330000005700000021000000290000003e0000001d00000008000000450000005d000000190000002d00000033000000460000001200000031000000150000005300000029000000120000000d0000005000000000000000410000006000000055000000020000004a00000002000000610000001000000014000000020000001800000002000000480000002700000027000000120000003c0000003d0000002800000012000000350000001b000000010000005400000043000000570000001100000000000000010000000500000006000000630000005d00000023000000320000003800000010000000440000005c0000004c0000006200000042000000020000000a0000002e0000000e0000002e0000005f0000004e0000002c0000002b0000002a0000000b0000005a0000002800000025000000360000000000000015000000380000005a00000063000000040000001d00000011000000590000001c000000060000003600000051000000230000002d0000005b0000002f,
  0x1500000041000000430000004d00000049000000540000004700000051000000100000000d0000004500000015000000230000004300000062000000450000001d00000001000000240000006400000013000000590000004100000005000000030000002300000003000000580000004f0000001f0000000a00000023000000180000000d000000150000004500000010000000140000003c00000059000000020000003f000000100000005a000000530000002b0000004300000037000000270000004c000000420000003e0000000a0000001c00000031000000290000000f0000002300000004000000460000002f0000006000000041000000140000005e0000000c0000005b0000004f0000001e00000033000000280000000a0000001900000063000000550000000f00000001000000510000005a00000050000000390000002d000000430000001700000008000000300000003200000022000000060000001800000005000000600000002900000038000000240000003a0000002e0000002e000000100000004e000000470000001b0000005300000023000000250000004d0000001e0000003e000000040000002f000000380000005600000049000000600000004900000048000000410000002f0000000800000020000000060000000b0000002a00000031000000610000002e000000350000002200000029000000290000004000000026000000340000000700000013000000310000003b0000005a000000520000003000000017000000530000000e0000002a000000320000001000000022000000200000001e0000005d,
  0x1f0000004100000028000000190000005c00000038000000130000005600000060000000210000003d000000520000001f000000010000004400000038000000460000002a00000044000000630000004f000000150000005c00000038000000000000002a0000005d0000004c0000002b000000220000002800000041000000540000003f000000420000005c0000004600000047000000250000003d00000021000000160000001b0000000000000015000000570000003f0000001e00000026000000070000002000000013000000240000002d000000350000003e0000003e000000290000000200000015000000490000004b0000003c0000005c0000003d0000000b0000006300000031000000520000002700000015000000350000000100000036000000120000001a000000400000000200000062000000160000000c00000061000000060000000b0000002d0000005d0000004e0000002000000013000000170000006300000028000000410000000b0000002b0000000400000042000000340000005900000002000000010000003500000022000000200000000a0000003700000000000000130000006000000026000000270000003b0000002b000000560000003c0000001d0000003f0000004000000046000000180000000600000013000000260000003a0000002d00000041000000640000003c0000003a000000080000001a000000510000002a0000002c00000062000000140000003c0000000b000000530000004a000000620000003d00000038000000480000005e0000002b0000001b0000002d0000006000000052
]

private def rawWeights0 : Array ℕ := #[
  0x114505003e092611572853175e2e555f5d460d1a5a553b4354540927264c153640195e3600410c434d58112c1b0d4b3e58304c4b552a461c2c1f2d04560e46355a5513090c5f2f0e304b5e250720386407284f283d201456444a141624026348023e4d460a2a64552e260f501a2e0f295a4b21545c5b4c22454364155540270e06040d5e521761121f420d2a535412483f422d38640a,
  0x43511625470b46610849083c404120591a0d411345035c382f421e174a1252580864535e4e075314615642385c0228531062234e5f62615f0f57490c45141b19493b4f5c30454f08033e39593c11384a285d5d184e580c4b09225a53583240274d1f022c1800430d1c4e294d3b46373d35610b3f273f3f2b0b26401f0e632e48170e37311911612726315a51102926220c4459492750,
  0x1a452e055d622c5d3d2b49624d0019565e2d4a2018181153264e42242f350863105509481e2336593518282603015d0c493a0c271a431c441f2e2d634c2704184a3d1f1c2528130642145b25234b0103612c0c341d464c5b5530202c1b6224604b23073a1a3e09363b005f5f086215193f3c644a2f503f4b325f624109125b1b37006300313c082033063351511d581b365532461328,
  0x34463a474c2a2e380e3617171823242d5124631640051a643c511d553813413e153f2358483346435e3d4d4404103760281f2e45012d214331552d1d235c1b0d553a005b42233828082641121c595916271d3e4e2d3c3c163851480d54284c56254845233b0d1d613b1f071d5000400840531e57645f025b360b10132343494e514c0c0537432507592f373c410957233006023e4107,
  0x23075e5b5b5551131c130b0e1b132e2050614658435c115c29310d5b314c19204014122c2e3b3828602c52411d2c5d1328302b031c380e28073b0020610202290519060019392b2f482031640b2e00030f064706533a1c2444203c121f276206533e2b303f122e2b4c2a0f5c580f5d1629444f5b0108213c441a32433f422b161b3a60282d3b5d5e4800452a111f05363a4a2d203e2e,
  0x3e3738541a07430c2a62191f1b5f031229580105064d02583b38305d5109031c4c5f1906121937461e5c1438011408565927383d3a43490b324c5a1e23025d305a441033354e2a31590652245316374e382b3d24542749430e482661582b5e3214273e381c1442400434133d51520e3259452e2962495e010249550d3c382e603b64064259156353641b0749055c1b051d0b62462612,
  0x26625835622a041f100003394e1e165f07054c5e275213190a190547405430453e090c201a3c44364f4161020217145904542b4e4e540a261b5a1e5b0510274f643d4c116028412e325730241a435d37044a5d1b61135d0c531f203e61455f1e295020511a165d515430192340244551251f4f5e1c10610f4b48070437351c25592f45645b33590d3337354b1d234f1936081b2e3b11,
  0x5e4d295551312b3f2f60636339540012535039081a260a3943142e3d5e125a58020742100908074f5763145d250655290f10383a4e4057444b45090e31481202372e3b51482655330b1313050048371b4e280b55144051112f3e3240600a59331d1b56270e4e58532e38212745353b601d370a5e2d560a1e590601482f111d474b501a60582e484f0143052f56283d28594419581516,
  0x3c0d1a4d240c1655492e4d294f150a28471b03354c6029370357323a44230e254a3b424d5a2a215c221a522400255e461f2c12264a334c622a23542b523e44193e160852620f1541253400264714552e4b4c2e5f530c0a0f281642193d1a23625405333b22064362321b3e495e343861582a26545c175b59635b115a5e425e4b58120f043027234f442a4312372153335c471414384c,
  0x430324561e4f0c125341490724553a033b1221530045014b42420b594301586324335d322c19255c4e42534002512b1b563f175a345822392902265e3e245d2a5d615b172947000e4a5c34315d64103c25180a0432646443091f2a162f22192b000b56383346325533610464605f5e0a3e225e3f1053103f57634d0d5033132003240f37140d234a144f5c5a0963125b030e61432d35,
  0x2639435b644830522158151c013c0a46131d56392453445c101f48390f252a1f254727582f2f325318385a0a23192d040e183e30585f1a345222125834293e0148502a4e0339602c50504d453b1e0061543a17372208284d52322a272f3a3f0d374c3d12492a615f30000f15505e224a084219294f38114d072a5a5e3d58122c3e3f260a122a28091f3c010d393e2b120d3010022812,
  0x3f1808006256355a36014022281527472727202d4726014e212f111a3a104f412b223105194f3022544d36224f12410a1c0702174410585e264918042f5c265c134b462c490c5d5316242747072e135a2f455422103844053c0e494f5d3744550c29385052230e52062c255b624d3517154f39261b2853233a4244490c202e414d1a1d252827632b0b494e255c155452063a43465b32,
  0x31312e3a2c38514222232f36171e33050a59490136641811425d16584a37623e55295456215a1d2d250f1f034563150909625b1e3e4b12153232013b230d013c570253454654324c2356412c07514039553018645727303f4b2c162f464c5d0012052b18213737001b2c1e1a634d076341595d346218505c1e1e266136054c2e585a2a1d00093c063f131c381d2b0025085a5e14235a,
  0x4002562b463b6363164c4821314c4b232c5d08634c21221f245c01311f4527445e61525719155339011b19095b2619515b55091d4261250b564b450f48035a001814000743494d2c26352d46301c240d391730181d033a3a6317513f0724395f145e061811324b362c402e3b3c4831382c3c28241f1c1e5d3b4218412f293f11135b461c6424421014343a0b5b33425d1f552b132a14,
  0x1c4d3f574f004c2401393f38111a5a3155334f3c164a0c223f0f0344341d3e202f38353c00494b43441c442a01163d292a0f1c2e1e1b0a61375b0323102a552e2d18422f3f052f4f295a362755630e5a4a5d25314b0f5a461b3e2604590c1534611132464e094d4e4e510f161c4c6228212a014549222b215d0d2e61094d3660072d3016210213172b483b343e3b231c22231f2c1619,
  0x314c3b111d1a244118000940240b38373f15335e533d582d0c211e2d53593c5043524210212c1f603b5f0e4f39222c3702143d102f5f3d5f17144d3351511356153b074b2d5306633314195127361b3e2352585c5760416444180c32173e56240a4c3805500c112c4e4a272e4b3b40204f40312b2a421f1b30046040380b1b64550d330d3334293b5c204e29583b241c253d26634061,
  0xe4f634a62562b6308054518503b084863625c0d474e303a3a00402c2e2331171a270413194a21220053034b641c2e041a190c464b0840301044182c1b2c121d1b375229160743112e552c5752322e0f3044320a294a623c13125d2e421d0a1418095622402735465c120b31461550062b5120544c5a0720285d5f393137430c2505444021593f150a57310c2c09284d1a2d6348174d,
  0x3c3a444c47070100564a0b502b4a6053265f04621137000f221a2e5c42134f272d5c5958395a140d01634b0e2b064a085f1e0d6253012b13355f13281836433f45373820005f3218325e46453d15440f01464d39625f10374814462f273b540c412849325b5b31130f0f221b643d2d2a184900613249091f012c49032e582d30473c1b0f1a580f3d513b11201c423a12454b34271154,
  0x22560a4a4b05584e360b573f32423a042f2b251819444901483351555327305b21631a3f274a43074556140f2f43565540194b021e0c425a3604582f624b0004532201092b1d353c0b13284e1911192f0e2a203e3c154d223610361e1d5f0a0c620b631d642214402b42465e1e29040164151f6143163a5f370f19300e31255b4c535c1f0d02382d3525162a532945103513432c4609,
  0x340438041737640253523c345554094c3f27010b625d2537324d21343f133b643622460438552a535a552b535d28201f301b236455260c606234520d0257195f3b07461e323a0c173332352314344561163918500a2e0b2a4e580a493e6448555114582664521a1f34062554213c460b511858432a4944265f2e26062e6242283c1a105b59260f1b60400e3163481c29175112163d00,
  0x66338030328504c51492f0c602b482f4840484d1b40414c325f5b1c192f0b3b46024f3b4e1f012929354c4420512349435e5f193d63343f140a1d414a28284d2e0f1d0d2d5c501c534e5e585d145f3141571d0b4e4c325f59582225174f5d1561164604433a2243224f553e61075c1a15065a3f454b3d400c4d461725225046332b3c5b072f51244431351512502b50025a23200c22,
  0x485e2d261b3017501808103403440a46123d4f460540324046295b4d2d2c0f21502201274057453621462c14493e230529065f51560e08030513500c33255d4a550e4f0d4c21011c440c101c423c0547210e384e3f563a202e182d5f3a07435922630b572c351119364717300d433a5b2a212161333a5a0b140e50633e0761512b46294833494732195b5d3d242b13040f230f372b4d,
  0x510e4326312c2035495e2e55495c044b0d5b4d5a485230135f12575827165e03490b4651095a614f53281f08235b0510514603090c1143191d4d4c035b475548082911423635232f4f0e036408281f5617185d470e333d1f463e1c272d60071c3524180648353a02141716014902511646201f1205330207214b4f0e2244602c085f0147043d3a18300a192447330116166156100014,
  0x5804250103094d0d5100331439192d63021f2427051b3e494f3d02202f1d0b551d2a06420b53382b100b4c0d3f1a515a2453052e361c5747295b022a43615b581d3e20601b284d2a564636623333552d2415280304343a600b4259430e61593d4b505d3e17324a5741322737351233234d0c470c080d58545b123914453a1f5b5e5c5d545b511a4e31151e115b0f2a4313480a111a22,
  0x1a074a625631351a454a473b00530c280c263552043914460a5e3b3308595d382c4c3933350c06504c07123e3702513417521d024041476164350d52484a443034240a133e1f443935173f560d5046474626462230625e003e3b611d0b404f352f560336370e40535a2b07591e2c2b4b363c3f171061121f561a26241c41380a282a373a1d62595c4461495f09370b3b0e36534f060b,
  0x30291b29202e453b603b300c5d54622c294f0e6219573f071220550b5b020e2a1f12282e56101031214a573d101b21553126165c1f415515412b442a575f3105240f624731171145470c3e1b53632d532233112023193f374b532c43462756072f5a3f40111e334518272a4e0d6149584a360348184119293f383c2656053808455a061641555962371d10304c0d5f072b532b2b6241,
  0x62646245132c64123e5f571411350d190d42241c190152154e24042546590c044455605c12203f4020410e3432453d2224130e413416630a5f243b345d4f614927521e224c435c5636630f2a2352060e425e602649471808554b15120a57305d3425091f1031266322561f30123c363e4d56171b1933395a62051d0a232648635c53601a4422564d5241530d500f053f11530b5f3b12,
  0x5000240d314c5f5858130300300432142f613426403c3a3e15422a25572f293516193d4e5360142527451e3f3f433e330f45135f284334384d5b462c105c431f3b49262a4f60194a632d422e0a3515062f3b050f224c244f532c62503b4315252a24314e0b2d3b593560082635575d642307582c301c5e5d18372532073e591e32522904543643531a4b363d0c3200320c1b56326228,
  0x2625255e4a1d091d0f330a113c491506282b264a482d2d350a611907290028014f3e0c42371f421510305a1a4f4f0e1936490d3e23492b314e502d1121276254514d32365d3a33465e030a61513a0659320f640801355e330d0a28173d4c29545333253a21444f4a495d620d515714014a0a24376431170e274e4a3517432925433341471f5d3d484643553a2a48600b0d3c281e5910,
  0x461a133903144d082c13230555210d080862380d2a1b164953332c4f5a0b312332104e17484e430a3e602a1d1d61013814232c01541b0544320c155322315c0b4d392824412c3a481261393e541b433a1c3d561c6407504638520c3b610556190c3e3c4700450b14611c633e314e4a3a342c150001001d3834160e530000111c1718563406175953175202033e2212550b1d045e594c,
  0x582c1d194a040709264d5912603a0d4c0f1e2358440055474d3321490e643c034b191b0046035d223d012c114b464b1f29023c01120f140d091b0706143e3a263e034c4a37645e313d124e495b4d2523500445081133555a2e5d1f3c4537572327435414074547020a3129511a2d20150d5c421642261963422320422d582c1e513e0606271502204d0f1a0b3c28293a3a5d01575607,
  0x2d06572c204e16272860073c6163452e3a204c2a162818535621331c1c293d343634215c0421154a1662100e4b452826101c0c01464c45631435210024634a44274443384a10025e035e3f211b43500e343b2c2a5a3e5f04184751173a5a1d3e4f052f41351a352437613738262a32262f26492c24323c27533418060c644a310a570543302c1162424f070a19595b150a5e0130051d,
  0x290d1d5e07084d5c3d59464a292d62521c5e073642234e5907582c4f253b31610a38303e0d3b0e115e0b262e101f3e1a502d02602a1941040f080c39123050454f1b313f3742491314222f234b1c45605e4c421b45285322464e2620430a3612475d56265811373b2d52345a52101f413041521e351d11645307230619330524254c1321521d4b34124a0a3d0f4a413c3d3e161b095c,
  0x17540628562c303f334b511e331c2963181f04345b6407524a2749311e2a5a5e312e1035152541055a2d291940153b020f521f1c31055d252a4b261221551807224721574c3743344e3e5d0e4f5456023c551f273a0f0f114c5f330a633d3223364a5355300f0511300e5d4a2a1b3a385d3d43043c6344415e123b474313610458642a0c64151e40222d4358530626354b120d2c185b,
  0xb1b3948135c042f514b53101a473d0e4345165937261708012e24046058413f3b302830160e4237054d44302a200b384b2f4c030609102f3520180f3d565d5f07283e460f152d4a60616112044f3f0b51135c62410949262b052063005c6121121a3929270a131b00066207324063043e0a0c122f0a5452353c08395918071f202655512a3863602b465d0f4d5b524e002f0b351563,
  0x19254b5c413f01492e44055c212f190222376264205e503720164609082e3320035c2103095b38464f16620549135830401d2e62583902234560373d012e10530e5a521b46475461485618055328630a1a0e49365d381819413c4236212a5b2c25012056461b0b0a012d0b3f5b0c2b27550f1d1526170917151a5e441a1f543a3956122b5512641b6020160f4d1b202e60466134102b,
  0x1b0801423a492a5f4a433c4203403b62334e46393e5c593a2164584f412f3f4244534a3d26511a1b251d422c045a424e1f0b282c37231b225f173014283b25205e2752474a1200134022335902585c15640720410f051f3e2018532b1d4e2d3b3b233e52571b25480a5a0d64082b1d5239031e3f09284e4b1f415b05513f492f0f03445661053823164b10363c1b255a0615324c2e,
  0xb016250551d2b4a4e1d0a020c2648220627121a0c47563214252517290e23114664545f3a27304d120f581c023e5a4a235d062d16073421211a3524593b1e171f1000523c5104420643561e436039614b3b522a50252e1c5738265c532f6243494c274c393529645e34255e0c553c014861215034090f2d3a3d6330070859144d1c5b3745475208300404642a2b1722355d5b0d4e1a,
  0x1d054e1c4a10320b62565555431b49533752122a5e583d2e4913273b43450d1c3e2e0135572228625236202546403224644f2205141500405b56040c284b1c5c002f3f3121283e1c27491d285d24331c1c0b511d320a1a38002f2c560b1454275e31494821520a46491025252b5f603f400d4c17053861105f431f552644582053420b4129275314360c2a44393a2b52532547523f37,
  0x27291e014f2a1b57474b5f40642b1052025d53564b0c2b592c52453a431528075c625a361b1c633e220944553f4a03025140062443164207443f564619554159323922105c5e583c0e1812611d082740432733350814053c022d245e020d1022403834065b001c51351500635b43380d254814564f32315a285e1e54523e035952230924120b485d4b1a4f0f64313d36034050203162,
  0x1312836443305580a40063a2f5124293808173019513412155542583c164b473508060c2a3856082a0b3a06621f601c185d460527383225212a1120532624611832240e4e284156120c64080c644b18311a3c316261471a58220c151c2745601c2e430f402c2b4b253f2348190d3218541237332a63542f10282727445f0c2406162023516228424d484b600a3003143862172e3f5a,
  0x201a15383262173d000f57524143091e465d065a0a04631c0a4f1009194726460c423031271f494b1462374a28184e0832032a5c4b472a1937372a3b335c4311432d5c2138605f4d39480e41224c21261f224f54300c093a03211c5d024e632f3f1f640d5e52582300382a3b44292a5d583f41051c4d1b03561d3d3d291d5d383e384c2b31434d1228512313623a17160a4c4538331b,
  0x25485223235d6305163d5a2b0c1d0a2c194a49301b521d553c0d38150b3d180c512735620107571a2a2f2c324a375e0d2e49472b3402535e3b216153484d0d3c0d5a4d531e2c0c4a5223155b2e0945263d570e4516413436493828270f3f462b5e103b25272c0f33090c5d46423a16630b42150346640e1109132e422e475f1262500a2e1861615627622f414d431d1e1f36135626,
  0x142a14332f2923392106614a5d0226644161335d1008222043636161283805164c5658484740131b095b3a1a0c2e4a092a5a125315170a245d604a27404119021a1f1c2f03102e3754411a3c1e05115c1d37371c2e56013655390c3a341f31230401502e2f0d2d0a4f3d40522f3239480b1d0f541e0b04461f1a473b154b43311503130c022f1c12561657384f4a632358353d110d2f,
  0x442b124a031e1c0e1e560b3527503b0f1a0c08585a3b05295a42072d4c545a1e10641b2c143d200f60603b2f0835245232420001292c12143556222a201241283058015740242e07300b08403b1a2023351a23200c44501857231202250d1a25123c5c423a63154c155f02373f561352213533163e4b031122555d4a1719070b1e0e381a054948272f3e32181e560a5a234b0d411958,
  0x5f175505585b344f53560119551e413e1d420b613c261948566062444a19105b1c053f48101633143f47541c202530293b26472717102f514a170104394a2361613b4d5a2d563a3e131a43145528182b0d0a3b192e5e1430062d292e04225c5423312b402a323018434300213306294a63094f112049353d613936625b3e2839122919310d2942621f643b3c4e2a0e062d63523a2d54,
  0x5022014215410d3c3740576211132c460a2b52072d09590f4637172a37271040531e0143213e4755043b1005535a53564a2826593c4239425f0e1a4c071f0c5d6419560c2058160b2c36154d395463173308042c011036362a31191c493602582c1c510952451e23210e63622e2d3e41031e0f1963193f6143630f055c6026644a56044156503a3b37644a2000254736564c23353a47,
  0x1b2d2b490a40572462234a00472b562551145101584604563b304522606116125f3f5c4f6001251a0854063829575e2b44243043173223524f4e144c3f564d470847641345484a313e1f595a101e57313e072240370f5b064e5f2a192a1f370337044830645839343b623c0b2547360c43504156093733022534531945323f244c3e13421a1223324c560b2c4b4e4d1b1d115a2c423f,
  0x5554104308173f44233b490b250d44562c54615e29334b3b063d011d050a041c0b3a524f1e1e292156104b383f0f340c5d233e325947011d4c3c14043d4b334e4e5d29570e2a02173b1f631161202a323d02440015332610584c4949365555172c0a39493619115443100e0d000753004e4b0d563f643119443a3842220e1e482952140c3d5d440202464c0b2308603a094354045956,
  0x64255744535b5a2e1d144e32574e20635f2e4a485c062b5116364624270613470c004b051a5f002f232a1a593a4a1f1d1060206320224f4d5d032f561c425f3c13130e3a2f3860234234310f5d625f46610f0e2039053613133e3c302064030b3204332c561d0b274d15233f4c3a3e073d44070e38601645146455433a2131355c614c1a3f535d40526307243b1a5b2d3415022e3644,
  0x4e29421323072c1a00104f170c175b4a5b3d221c101b14562c64571b223f4c05644b425b030d12480c5859090706552500295a081d5e44244f304810060b4d54220d2c1f374026083c0d0c2b5b341c131a06025b29035d574b052e340f5842021257471b460e4f26354b4448505f0b194e274a5b5940494d0c224215272f4a5f1b574b174a5852440058475f5f375c4532061b082026,
  0x1662320146072a5b2d303f154b4d4a1459410c531754143c4739532c390b0e27603d3d50353732630c174d0c0a1e181e2f54055b00372b2e2d00234131401a582426510a4544451255344215532a5f1b1157451f1e4e4715510a5d59032202594e164f2552401e20304f571060621356140d32622e154e25033c514745411e631b2b4f5e5601092b4802611b5b191e620906210c5731,
  0xe131318635603441a2014062a21492c2f283c5c1a5e191b1e42095f2029354d456400604a4008626325123c12471b2d434c411c2d011702641948112b3b0103574a2f331137091945491a571a1b2c1019120a0b352f5c162e1419550f42014f400826521462211a400b56561c1302525810263c4a125c013348012c104e262748582610200013590e5e4741091758352b3a4a3a4f52,
  0x2a2940024d185948555a520f5e2a112e5d19624e063a3b310f574148091654151a344847512f140957491d594403363748072528423a4f311d4042201d002c632656252450144541311b562434550e2a10024f140a1d5a3f1d011361492a3d5c033f570c02105116423a3725265e33584f2c0a525f54105d5548641322184838601d0a0958445126464f4b2f5f371840540804620028,
  0x2a4910300752244635503051142a3c1c0c08564d3d4b21091e303a57361d64393b3a484a0617642a4634083f465f06380a5c3e033a553a5362182c623e1c5a0241103900601f422b0662154611525e562e500d1a441d222f294d3b29353c41572221183a0421231e31155e313d2f610a3b562505405f401b0c563e0759483c183b15024a0e0a2f3240084864372d55394c5b055e125d,
  0x4d35534f20273d4c0940563826424b59001c1f030a1e4f0b044c4f4f4c47025e48074f621f623a174f5741143f561c601a10095b015f3c4800460222371e3d5b45205c5a1634525c0902325e0c5f641105001e453153021a5b300c195b4d08581143043d220504000d041c232d640859603c495a4b11511014291d1902221c182f18003a2a5b40291c0f492416273c5134253e040241,
  0x3c5c0c34250f0f143d012309382d113060363818202a515910025430135026295262263c3d37543841622e4605552026231f02455707101c0825630a203854001c3e220564131632345f4b2c4a23054649633a045c14491733480203030410250f3756352431520649543838011f2c23185a1d37286348621651441d19305339401a5f5f1f4a291f612f1d321745561f12504900530f,
  0x53643e2b400b043d5f105f064a425310433a2945384b0243195061331718156041134757512105612c270d5060092a56165d384e61060b3414091c5c090a1c5b4419446429474e636159120a02033e114b630741111a15343928251c51492821220b57644a06583064585b290e0e4b1b432216595e3f59084a402f485f313c20294722350f4213011c4e0c4f17305c3f481b023a145e,
  0x202f5f4b103c4610230726204f404563425418310a0e2d604b142823622a2538540020253f4e531b1c2764544e3e182e28373c0b3c0622443c2a181c510c0b2800092c07200a344d215d485f5f0c10383c02524c51141a1e6428252a104133523602040a2903312856031b2102462f5f5557482f3c5a0f042e02610c051e59151e475e4c0834010e055f5d380e20015f570c52510e15,
  0x4b1a1224101401350a1935391e62586025063748065832360e2f10154d29332b5f43113d1e362a3841633d0c4239420c13032e2c35444b2210065a065a632e04453c143a08301b56013b0a28013a563b3f42561d05021d5a293b5d62572f0e0c0f191f160d2453122339041e172d572749411e61131029442f540139384a641a1f17303a0f5540471e2063234963002b102859456360,
  0x604b5a630a5135515b4c555a15055231114464231203140f47385f4d2431514b31575125074c0225470a0e075e342026565421431e050747124c630f5a074c2a0e0b19501b2a1603093d445742285f1358532c61365164095f470b43390b3b161f1f6042225f4f612342043101281245270a5e295b4d143d57402c2d50201f4f1830103f154063153e45166144293f0c000b56293948,
  0x59534a2e0b223a485501165a123e48335a173d1e1b6416231550014a5b40575b174b373b0f545f4c2115521f5f1049123f110646084f1b59085e5d4a61303d076218633350021959515a29590264211a424361011b51033346161b555617034c031d21241e16254d23333d44165228084d262f0926640b38475e624b1c540d114a611624322b0f554f1a29125b1b0d415504205f6129,
  0x63e2c2e5e321c4a0153635e2400135b0b3835612a0e6144003303081e334b57073d1908090a1d0829374c48425a255726381e5739000b3a2b41230d08343c1648511e573a0c36531c2a39523816155b2a343f2f0f62121a202f311750090516433d601f4b540d124c632e1d3c130d44285e3f2905644b41135544373537450c0a371a2a1e24444f360f2d2d09454210323c2d1b1854,
  0x602b372b090d3b60484a1a502a4e2b1530041c352c170905380b001c2a36524d604764032a110d38165a490b60011e3014203d2d5e36284b4d635e5e085a2a132f48012a644e1a340145420704534a534015464a5d5c1f540345171f033e0f601c11053b515d533e02474a18611763634c0c1106044407621349004460515e0e5b3719545b265c005751081f4a56021d5a08123d1b38,
  0x38250f1c262d2a4e46072a064d064f04301b341f0a0d4f440118092e2e5631012f270824261712071b334c532e4d2247075c42470d1239641d05371f3301483c270f3662615c625e342226483309113d6250490353341505160e575707400a473d5161134c304009153b00093815390d343737334a562802195a62575a121010032d1c045e2b542e2e1b3e235e1f1f2321345f4c124e,
  0x5f1656023c5f2f530d001626501b102d0b5d491d0c114841132b304950381f5d024f1a24265d49354729371253331d4935421e2424641c4d4662394d083f201c162611371c47413a64214d584716262134565f035a4d424e5f191e29161a2c2417165b16180264014c2e0a2c400b35543d2058101e47355541181b494f12621d19124a5b0e5953203b04643a04454704273223352a0c,
  0x4d140b3f102f17203e105508252a010a3d2460373f20331a4f1e6262185306322c0c2418630d214002411d4c2f0e414b364f2450105454285f04252d57163b48601436253c153045486215203c3446452507053b4e3e32581c0c621e3d2558455146106462195703564a1e6319191e4b1716413862220214312e4f275e003d5b3b104939062b50334b4d00373c611016643c1f630305,
  0x422d5c6049615c3512594f0e5f2656582b411b603c0e094312054931253c622c1a0f4f5b1144303c2f0b161848391b0611245431511d4d0f520e0a3a555f3334321419163d46104f2a0640601c2907382d1a361a343b201b2b640e4f3f450134531e3c2e015d1d1f3943275e1d5f26440f0e20184b19330d0a291a340254455b362d310237374b4e2d611136602b320d426058000859,
  0x850371251542a212c220a255a400922243b3c3b592b41113601601a2011213743292b04233d0a06492746330361263108471861082b3c3c35410636485e0c3333453e37123e2e1e045563101d5a5435343e0f50375a1309393d250919500a5e16313424150a561823364b58434e083726343605131b621f25502604142f532805450207033f0c1124203238150227175e55152d120f,
  0x365c41093430442a3c430619012d0a5f57534f4f1715034a5f1e0c445107232b474a580e4a00430e2a2431570d5229175a4f12184b33084436334a4b2f612333353e1617424d0f2e4f42301f1b0d2d5b042f450c1a1e4220632f123523003752194c61175c1e53041f5603023d3915475958182e47171e31141d360f27132f0f432d141e3816520b4c284e1a574a5930615944541f50,
  0x420c2f5b60355a35440538193c10321a5f375f294a4b38472b593931455b0f26465e611f0c40643839292f30125311472d3d10144e5721594b58304a09565d39360e17434b60575a6310554f1d3b2205324d2f145c2809021f172b0c2f594c6135521310435d0620015d4146483152260c5e572c053a5c2f1b0760342644412a07630f51375900290a1d2c5e3f5c415320004f601024,
  0x239072728294c543a5a191c004f610f2e401f4c581b48383410264c194949263b2159180b453d571e563f324f5d253211551357284a621c344903181325615c6453090e551c484432390d1a2125610c57381f054e1d1031030e5e095c2551324239320a5c5d3a565d241150514f464f5a3b33450a1d3038040e0428001f505f5004224950424e04601c3a4b130d260229383d2e5a0c,
  0x34422f1500446001290b39240b4a333e061b3f1b3b614d3c0428052b0f04555a3d4e1510054f1747535b0c023a464217101f2d401e436214645a1456413d5d0d52562d3142053317424922483025511c4a1e186247411709180a4121350b294b4b141162150e15262b023d5a195e4c04082d0a2f27151b0a055b5e18264e4d4e3e0a1a440b3f0211294222314c2734285c560f581114,
  0x1b2c4a0316423f4e37114017515b180e276029315a051660321b0426580d414533602e5536464c53221232483d62175d524d390804554c3b5a5b1a09151529350a1e4a645f4358461d5b3a3a35280b5e022f030a1d64592a1f2c213a05073d283a5d2a635d5662103c3b610a5b610709473b3b035c011a02604456063c094e2c6043295931285a1a5c1c05376363644b2a1a38203102,
  0x151d3d630929494f3e44351429095f4c48154b000e4c06301f52052b451f221b5e0f2043271c20520f05485e0c430f631b456128234120334f2e225e3d09193a59154449325a3c0c571e301d01172515151b3c545f1f4846395027064e3b264b5d0e262154623d60145428295b5f122b0a250447210b300d1c2d21140813203924472637051935184a61325653414f371557175a1712,
  0x5e3d2d0c2c3943375c0a123810363b0c3c092922281e35130c4350305b3d180c2a011e2e6436000a5c403e4b630f074251480225413a2f3a00191641490408051e31335b2a5f604d09241b0317611812274928203b5823112723573944502c03264e3f56391e3a292d301532541934073b40021c0140076454103e2a0e0e3b4f4c49332c182900226231622d064f593e40584e2929,
  0x6243644332490b1701022c235e330d626262455941175a072e4c031b091205232a0510045064010a141432590f393a12454e25132b370b494b19422d46335231273d1801000e4e2e043a3d401561644a50402d5715243e403505095c4028633c405f59475160124c16570d0b0b46411923000b303e0e31292b3028264423641d3f3d00324946514e4126605e2b1b5c52111427160d36,
  0x1d4922273a2c5154324d62552a3d4a21451e0d432b325042115b40562c443e333b02610b2633245a1f036413424f474e565d38441b4a1735186416510e494f1551592e622f4b4c37641f0e5926480e34363d350a39352d46461e094030302f1309431b5023102846571b5e0c56155f5722124016134b040f334658015156320d5e101a560508561f354a124d1a52115544493f42313b,
  0x210a3c620c49140220460d24044412133b3442581e093c3203211a4251282a3d5144480b284b0d14341761131323605f0a0a01273520394b2a2e19470c343d171f2b04143154094f235b5c1c220424330f58542c11220f635b4f2c3a465c4645284e5f091f3662334331261b34435a4c4647182d500e185c5540161a3a3535533f11281452562c55151f044611140f2053645d320c5c,
  0x5b4c605c241d34254d5436075f1144604c020c5d4b47504c501c271c640a2d0b2d0158132d011e61094c3b316443341148124638053810325216162915620b1726144b344a314b28441a53084e3e531f062c11340e4d272f39045f245f074f2b433a33034b0b0f33410434052f172f2d14213f3f62433f421d5a235b5f08353e2d4320482c430b191553314e0e152f28433611254d3a,
  0xe390f2b475e47155926374d4832055103231a3b381957261952160a10555c621c37251c324e531f24323f0e30620916074a534218601b46384f1b03333c17033b42095b1028303b2c4c561b2b382156142152490b47183f39593a11155334641e30314d1839510d12171c4e5820381525606260174a4e221458233614084c3405183d475c5c3a623d325236405b3751103b103d0e49,
  0x29191f3a50506105451a63012153491a6301532c251c382d612854405461581d331864443427342a4c360e28611d5a610207042c603d3d27414e594c35361c1d443d1b013d620d011d275745062d5b610055080e262649585d462f55365821170032590241305f0b584d271152482e5d0801072c4307592a1e1e1c271627180e17551001101b411e1959591b003c0e3733455a643b1a,
  0x1b44210e6303191662540f3e262c08014a422c334a15081d1f4b06413b290515460d1c514d2d351d1b5333263e304129640c29202e352c4214635b2759623851300802060758010b32314f34523c3d1a63490321175c5618350908183c215140185634602a3d372a16451d10620e2e5e18164347155e642a3015032d571800563d153a084e4b2944091b4210184c101a312e30584a44,
  0x29133a484f07145e053a2b4220350b14563a412c46444317491e5a38462f0a230e58506257570700171840543e40405f2716334f4a2d1207115d07630d4b1b1e3c1d5560352c255764344f3a2b4d1c5c5d3253644412551d101057582932263c573d1b071b581e5e3e17570506373a5b1d1a2b513841004d2c270d0a204b340741415744031a2d12162a07643f4b4a475c5a110d2100,
  0x5a5015555e5a54283f451b09084f625b570e500f0125191c1557173c644a481f4e1f0c29042302145e3f0722131c3b5e395c130c2a3d3d2c07184a025d372d3d2b2653064e48613d1c5f5c37151c294262391132410f10024a19205f064b495b26431f3c261b396054582e523a632d0105224d51464817351734344c531153305d0762293b533f1e3f4e00511e553e2c3e18642c5d64,
  0x602b22470528583f2b320a2e165d46431b0b17042e310c595e3f3416535f33365e4b631127222f2f64415b031d110c4e204e2a354e143a3f5f5d1836514c523a3e181d304f12225e195120180163065c42002d494147123950315c0c1a4a5206241d604f473800162c0f4b613c05083c28223942484e211d424e45534b44334a4b504c303e4d1532521b3c1427373122463a54280d58,
  0x4b2b1b5b332434370e0139021d163627594e08503c342d091e2a12335f1b55292c2d5d612d3a2b640b0f5f19091735280d03386007602e52250a3c39272707503649424755264b4a042f572d53023a232b3e2b2a4607425b39031716110919172b5c0f291f012e1a64300c050a132752253317610234151a240310372e5f1108220b033920012a195f3a50112760615d063840616142,
  0x334f1b524b56362b0c0b022f4250170a4815575c334d11303115311a33092a2c5b04142c3544182c22025e1350640254230044053a4f0c4054495e4f643c5409462f416348622e4a0a0e093253300b5c5048094a6134362b3c0a2f424520322d2e111756614e0b474b1b5239640b121a36301a3f021a090f1a17145161492c1132565c14613e4b0b393b3f565723192b5d573b5b2726,
  0x6319135b5b1c18311546600c4a425c2856061d042d06091c4413052c580d3f400d3e281824033e1e5d53595052642e1f3b3d6152524f1e413a504632073a4850625e4d4a5f3e11583d5c12274a11501b4e5d150d5b3e3501263a1e2f302f341a605b580326085e2d1d2752111d61391e270d0e051259411f4f011831440d403d0d06393c04254d5c10333a4f150f110b555e50175424,
  0xa515b4527170d1a3c1d534431462950124e4d432856366250230e530b3f165404561849515a1b495f63571f0444280d4e5a4d563f580d482e5218342f544419240f0d5e534d0563051c60482f4e3237255c3322460f161647064b60002f41040a4b516114215f500425082c292f383b3600025942041c4a07530f453a065e5a4b4b5d63310d0d54161f16294940124a56003c393e1e,
  0x5b3703063f146424371c1f325e5f04420028601e4c3c4b476241572c182829112038412a2b0d1c3907000542151f4421541e0d5e5c573f293142300d1e58221e58165214103558300a4c4d4d47502651084f4721120635645d5b114f0b112330051a44543725154f1f4c4b0e2b29271b5420243747320b41081b5146004d3664051d4347252d505704195d240f1f003f5a222c630c5e,
  0x2e020411180156310d42293f62373a34233c455a013e0c622f232b0e1a391b00570b18435a393c5a21501a4e1c184e4b3f155b084b2b61164b37426359504321354861034f5e1913051963305a5b4d27110838572c442c451a3b5d155c42223c1702645652075a1d1d525e21254012294e3833351f2f334f533c2f040c61396102495b613842500b4107371d522c4c1e5a44363e5f13,
  0x1370c49032108111c2a331c160a0f171f1b304c3b224653014e4d644e103a4120615344415e061a16361f423a025d5b512d024030312813420810140d5b1a0e55482c5f255d35345b3b372544134721345a4c13643e56543e4b253f35575a3207371e335424241c38341e61284707234b395e075a2f113b5b375c430912435723331d0d5d592410486161230a44371a3d0d0f643860,
  0x482623440e5a0d01015207611a493e2e552e13414e253e5d0854095b60044f4b570c231016475b56025f4c2a26161e1b0c114348341c1f34041b553540042346322d2e2d4a2407574c031f0303281a48490f5202033f3c1b0327093436003f59136303234337185f1f0c404d4f523763345f1a0620134c4e2d594d5b55501a1a0a0501334c54003c3c0f4240181a3f13251029493510,
  0x64171e5d56280e16281b6301351e3243475c131c4652184a1f624b300300360e135d29483840093c44572e051b485b5648600f4c4a2a5a2a1510021f0713615f142536544f1236003a45580c4a154f24433a644a356007374d3c2c3c4a51302c36355d02512a3a28464f250c1525024338202a09355c39000828053746510a2a3a3d4e491249065e58404c47170203060a3b5e21124e,
  0x5c3814163e3d1d45631e065f503f4331214f4a304342580f29493212570d2e2d14482a30104423463314141143165924630c392657536203052d51303e27095f5d3f501725295844165230062358354f183f305e50092f4b3406034a0a47064058593e06033c2f395a02375236543e515b2003242c4f2434481456213a37082e5c30063109635c1e522d5f151d47385c4a36204a2d31,
  0x214327591411525a303e191c175b490f63100b5332011d004a29040f34255c333a4f2d0953320c0e174b5928083b32304f373109592304045e5f07160c3526472f096431130338090a645c182d53580620175514062f5a332c0c4a07053543271823043c0d542422162c0a3e0f3e331f384d39345b575a241813033a43322c1e194a593e105828454130513715111001415519445d0e,
  0x523f210c02245b3c5e5e3b4114514c234227493c165b45091e1b461847403a043f413322502a1050395a3555106261073d0a5e5528452157255f422a303d404e15115f31302a4a1b51240a44634e2f0c1a521b4d6324444a560e13155b2c3b335301013b5f452c3e2d3a13621f313d3742232a57455c4a201944630b3a1425525161270119305f250e23450203033f1e5a3641431302,
  0x251f5d114f5a3c263d2218385d265834220917592022322d4657352b041f485458552b4e21284828400f1f07143c2c1923180d35610c1b2e0e3e1c201b492d0536294a44641a16143d520236470001282e49630250590809102643526412174c620c25314d2034104854395e130d112b103a143f4d0f23430d625b551d0c0506044d51091905384f42485529251d4e4e210131433759,
  0x562f2e02241d07044142604b0054435e3b1f2b573a520b2d3b36420e5d21173b0d0742622116621f2823625d233d2d0a2b013f611a42491c2209260a2b1a3260553a035a0c641c0059043f28624559192d1e4d1e635064431e141e6257495f293d091e2a223d25615117014e0d24180925444c1d152a1f3f240b4f543f4a3b1e4510535e0a0241273a0f2130013f36243030531a0b17,
  0x143d290d54475644643f4544011e1e634c2a553c260b10255e581b20422405360d1b535f2f5e3e512826323a2c30282b0537264c2b5353642d280828023c643f1e273a101316183d6017300d234a356149192a553e07270803083f605d570f0306030938281e0910260358033b2806421c582c621b2d25451653041912224b43634d11373a0a3b60582228385b120c632c254900093d,
  0x35304f3a4113412533431c1b642951513a3431423c41063e0c5d12175042122726431436151a0610572958192659413b31513d420220560925596341195436370f09234f263a422f2c21485a4210580311442650065931540c280529325d401007225f28461c442b106200085a541f374a503c000e535455090008086226164922081d282d3301224a44334933632b486030385d1f07,
  0x4501573e29444a3b1a0909515e5e6143205c1c46040c4f2f11035c085041412d642d515b1f050024501e1b374e2f183d2707561017253b5338280905612756064b060b3d1f181b6251363c350e2f432d4f5c5917131a34105651040507583529433f1d052c19485123181c13410b215854044d032c024e0f071d1a330949362300490231234d333804635f25600d4c28415f0c09332c,
  0x321e4532210241260956322e16350c1f320c331d1d085734435c422360124b583e0458393b49353d5e060e0f4f3e2c356122534e0d58570f145930295616404b1b215e4d6255063a1f3d4443335b2a1802135e193108523b0a355051185e40352100551416243c1c193a095a5f044e1b581e2e610f49605c412c212f1742632c005d2b1c5c47552648054318054f360237121410533c,
  0x20573d1c224b295e3d591a0f272c542139042c1c34165f053c574724404f123a4c52252b1a523163391f2f2027631012523d4c53071d523e3034554c24235c23120a5e432f23124d09561058454735312f29631759033a1a2f0942513220593a5f4456172f4e5b601d36393756331616154537232b5e46362b22495039204d07074c2a2f47023a1c244c604e154b431c312c451c1a5c,
  0x3b4b501f4d5d5f0b554b4b35001b543527254005422904124f62540c2b17545b002e470128572e101c5122293318502f422c37472a1718360d37435906184b113d20320f431164031551041b604f3d51024c1c502f4a284f122e2f2d2c420f0e5d35353827330b0f4647154e1c1a52581f3f475048554801393742203e202a335d24372844592e382004002c2d17354844612a071c5d,
  0x164c095117186413462b2132551e1936170321002a503f0200050c60015d072345055f513f1b51473913154b2a1e073154531602542d38624e53171f2326023739543752370f48150a2b030713361e201b4a4826412713235c0d313e143c4e0317062f4115500e2e3b3a00595c2342020d2c2922162a4d302d2236195c5b0b4753013e3a61152900090f3a20092b16430c0815210e40,
  0x2b282453571f50205a4f083a35103b25115c632d1e531d0d071f5b1d462b39061c0d6428224e5a1f2b495f45412f510c4f4454435918496335164a1a445002254d4e0f501b2314380a02064f351e29183f51415f182d2b271e3d0933104339270f5c56173059264e07393b1f15303e000e430a362f5f380d410350630a390f3f0e2c1355405a223e3e17614f485a593045525e55163e,
  0x5d480849565f14493559083f364b2328622a19624b1d1233571926024a2f483a4942551d4f3b1814521032365f403a582a45591e584d45612d3d3423155d0a0c215339572a202a5532510e38265f2d1956613e333a1e540c36220a00175164052a582e3e2d2d3c2a3c11430b5a2420021a322925501e3b1145551300321842454d52645634545f572d591a61120837493e281d28504b,
  0x3b4e601a37234a5f1f02542c2710623147104d2a4c483b4c4b5f1c5127320460592207152a314c3932450a1e05620b2c432a2d5e0b411e03023b1f1748464e0814012d463b0f285711275b0f1e0110265813254706484c3d5c424e524139193b153135256133214e223d2e5b382f563e0942471c12241e002b5f51150b1b5606574e5c1f2042084356271900561713283410194d5110,
  0x37024e254209046362520513443a4b3f333f0c4b426349440201241b17382726273d3a493e296021444a2b4a1e3f2e43245844103c200e285b4004634e515f115d543215360e1257495328053c51082660564f530b3d5b3a034b5d483407352a0f2618510d2e644b024c5a341411281e394b2e14521b0c4808121d572d5c5447500e1b310b640f5a4e5a025039380f193f484e084557,
  0x23072206134112515b0d5e23432201200e291f0024122d523219590928373d352d625e430e26033314505c0e4f2f582e330c152d58094c6343183e630a202440325a212f422b4507113b4d613710504e6255454544262536333c31590e1d38552e560a543163494a4e402c4f1a2d645b2a2248144d19332644104233135640042a5826145f30114e370a3c635e1b25090c1c444b5c3c,
  0x321804632e471e4b4944626462244b5e053b435d076252502a5d32000c0620511a53421c13545e623a26115f36261e3f6449173636443c243718610e0740296444480b0936561946313b485b62074b5f0f410d044e470c321131180d56093e26233428245a3c4355314d0a3c6246370e273e164403174658274630306423425546025345312410542d124b1b2b35093f3e3a283d0934,
  0x38523a40185608270a39443221404c0041334704495c3a59163b5921254f052942642e3f090b283c2a2f330d54325c5e5838603107141f391a010f1f3f3f1a47183c0f1f27522910090d5c6112040f0f3c5d1d3b2701043054251b17574b47440a593f10281d0d62285c1c62473a0f224f24461913420824133a48201a07425162095634343256582b1312604b162d224506570d3446,
  0x5a3b5b041d335c4c31135a0a0b4c0f1f5f62462d044b255b010b5c52175f525a393f420751274e152a341b1054443e0b27100e355058591b503a4d560b0745075d621606594c352b0d382c41634a043c342c34522e0c43364841464d574f5d6438051e4e5544605a066224042405140109355d392306081c3a4f1d634b1f28250b26212c4b192a1e0e056449552f61390c6342402b5d,
  0x6039372004333e2946303d280f45382b0b60551c4d2e1905615d0c261a425c174117314557423b5f032064532e2f013a1f644f3c124a463e22231202213661150c5e3f1d13102e0d0c4d172d5d372153153a052062584a441d600d3c2b26620b261d51324301331f5d115328311b2c1347095f5b1e045d190c4e572b0b184d110d076213171f31473f0a612e01381b4f5217510d3f5c,
  0x5e0b2c563c32415064405e4a3b532664451561041b3713371621571a601b30175e235d3047574e295c615c0a5b16614d45484c55601e564e624f0e3e070a234e0a1e533a122b190e58262c385d2744131b36500e1f292d0a14610b000730405421391a3245214005475d4d0a37260c382648484d2c5e280a32445e524a59474f345b37132b62545a5d39253200613a03565b35063a11,
  0x1e3819325a005a341d090524080d0718221039494e59134561531d1f4b0c5b58350541264252075d4b16005c0c1964325e54375f0e331352552d4b52470d493e2d5e5313614f312f2a14315d574d4c54065c55381826490a1649221d5546114e32373b563f3c23465d13480d51404f444e36612f4b0c171c5429081a4c1323400a28335c610804560656065f2c193a4654181e39411d,
  0xc612336444159100a2f341723441a541d2d0b351d164726211e214019505e18054c404f0e271f2650385f093611610243283630622f582f3b565832113b0908536439073f1c1d4b4711083a15244b4300054a3104281242210c24490d1b35451c202339482c1e1447420a504b04365b5b272c2a4959505d3a0c26484e4c5e3c502611480b1d3d5a3f3d634b3a582523472d4b570e25,
  0x3a4e2e4506443c484f324f001a2f51280e07565c43422000173e3e2126006261003a193d204c096260602c3c5f060e3f411162052d0b614f1e13420d0c37490e5517644c122d510a3f23263204365655200c5c25064c1c20500654132d0e515e624022311a4d231b1356151402055557160659555c1b4d1a28600900515d2b410d42564756035b1c1050133f446210323b4f07121040,
  0x543f1d63584b19396264404e56071c3d0a12292047401745144311125a2c1107325a1725580d155530042f312c1a57455956121c5c1e103d1b574a0d07501237344a1649030f173b5b2b5e5f23145213385658292f542d1d4f3b554337350843433257474e2637131f4e5d1c3d281a356421360e545444301a5d02306262193e1c3155253d2b24151309190e44364f261a4024325e32,
  0x31454017215f113704271c20181c5c24255b3b2653282904423c132f0749014c59065d0a0f3d322e02193622153950416023210e2e3a36531d1509020d300d3161080c50282203052c3a5c3c2f29441032250f2e60030a2848533b2b3f1260350b3940454e3b420a3239443e001a33261751460d1d5a4c3306511c3f08260c1763185507144935440d4b013d20491e014c2a4d124416,
  0x420c4f303a331a5a2f255a034f27393c0c44415c242910623c032c30480a4b2e4d2b0033223502535219000e5630356135184517435761601d07051949313f4d350a16384b6045371031155026445627390c1a36304b3d08385d3b58482a1604374d644f273828040b40044e12173c3017625645275e432c4f35115e49041a483c111b06254714172f35101e1d570d5223564b1c5b13,
  0x1d3e12204e5e5409094b4a0e27501f1222100d493d2845442507375f15261536290157100d5c1f451b121f113461261a544e363a4a1c1c50565b1a0522481f3e0448535e62594c2f183c043c07294f2612023f0d3f4d570b3e17405b0044614c3a202458123606272e5946142713091d342a1f64320b385d55304c5c08192b0d3630543a5808055c323d572b394d581014433431112f,
  0x222f1a15253959295c485338574d1825591320361325581143585e4f59112c07415b1a27150b1d4c4f3e2d47444f1a2a0e11264c3752165603143041023a1f5e43074220576014021b323d5723441506233f3f04135e4a043e213d0f2747004549321f1432205c201c1b25502e593d4c1a1b54393d3021284e3b120037515a403d361c5520440c023c410644053556380f053036224d,
  0x2e1b225519041f44481823323c473b4c3e185a4f4c5756535848372238631410294f03322213171739105f07454146631c4444554d1d2e073e5c3f2e42271929515b4d010d441f080d4a5e55591b0d341b5438604c194d263e4324055061115a29504f584f494f5e463a0a351c0b1b2731191e351c0c501326583a43321c0639215e5136534a394d175d3e3e421f473f21592515395e,
  0x380b3c293214061e27280a33184545402004053619093d150b5007371e404c4d302e312c1f365f3d482b181c5c56595b034f09562a3b0364130162535d17482c0b48335c60034c35090c3c2a154e0840121f320f2c4f6017593c314c2c1f0909224204371d0a0e2144283e4b5b1f0c310529362d41300c42615e4e2e64591144524d3028131d43154f5311560b3b08093a3b36355a10,
  0x80d4f143a4940303f164d57056413085c45335d0d163f64223c122e3622345b080c580b151f2a420a61214c4a360e413d236455301e4c296226561c1d234a0d3e45140a1b141c432255550d183145091d392d363d33155f3409601a441027423b5a0e3d3462010f31641300595e15121d2f5620522f1f5a56484d3f02045332365e0764033c3223064d532500104c422a3e0e221f41,
  0xb1f19001b4d36022c45463453280e38383c115d2c3d3e5124025000593a5a0e48414f0e0f430806162e013d3d561e511d193d0048190a041719304a31513005310b365116511d063e57382e561b51623915071e404d4d621331390e58092d1e075b591d4d040c4c42203e0125621d4022071611183513190e4d27285a54540f1d1f435a334e602958161b1a483d352f16113c39023f,
  0x55485b64435d386116354d614e56284f5a2a4e33083832585826242a3c372b272a3f30031a5842405f031c5a13545b63200d5d00153a1a192f3b63004c47313e3b2060410934220f3a265607120f1e2a1c4900382001085e4104025c49183d3a4d14533c4e5c1b41055f5e195b1d54113b500b526236591d233829352e2b1d520f323c1b0c3333495d082f522d5a4612320737012c3c,
  0xd3300520a6042350939450e37612805154f2f19370d3644163c38503004061858393e120727534d49053c42596062460b4c412236006203352c141d58394e0b3a10092604462a44445e273e39085e2b2d61374c621629564f4f54005d5b143c272e10254a541c5e632f5154350b22510c544b0f101f5a333f2f640c50243659052e2a03042a3b0c234c0f511f37370b002c632a1a4b,
  0x42f106259305d45254324244f450b433b1f52375258533a0c072d594e25100708283b5b2d324a1a344711541a331c4c415e59060a00302026301f293341274e3e434001501f0e334b592b421a104b46264756270a0a145409562f424c271749313b3c171f62143362510c2751483210483e1d34553a092f3728132c3e24130e010e615a295f5b5324523f4d02622e114e201c63205b,
  0x225c13341f095f2d1b42511a474424183959101447393c2b2b26643e454a2e5d50294f51634943633355421b44441b0b42111c214638120606183f34074926225b000534420251400b11333756211c46373703570b633b10480629201d23573d0e4c4b1807594a623f534211352e5c313a0709180f2908311b345a2150403b1043170129091713180143355e4b3c2a334131435b0f27,
  0x4516472c253f5a3f475d44010d4b2d302f4561593826545d6122203d6154561563000d4b5557191b6330571d0d1c3e03261e34623b1503450f5c1928540e40015d074d3b63355f01195d015c136464440a05342d5b3f4b13485f4d340f3f6224095d1a0d5462025a2922041b53153a5b5764560c482e5d05540d11385958334225540436173010175915162c64135a5f33184801250f,
  0x124c474117340313481e45153a010415542f084241124f12460816622c20616356395a574222524a11112830051250393a3c0f5d4329181919562103604c1725423b360006104e054648281d33404a285b33244941351b4a3c0e5d5e2613274a38621f582b49370653352b33312408582c5948064215362b0c4918122b590a36535537195d471f54490e013d4f335a1e18320711145e,
  0x490d551f3c140e1119495a614c0b464f4127410a5233334e59382e3b184b4e213d463e0b345f3738034f60400543273f193b0b0423534b0b5f5d036007404c53365b124b2b07406300235636293a5e33401f0e495e53160b29090c4f54633564484f444a1a2e26110b13344d294a1f2b0915400c16341b405918125c145e19504c08303e0729545c3a246030281814012b4b0d181e09,
  0x2c5d1a1432484d204c120a4838380c34252339184b2b0025274b5c102d5c224623184443413b48466445100230453c103410323b492c0c5b2c245a361d0258511b5a1a57374a100a2730175d2a262c5e230b2034142208082e371b14225c2e174d355a301e3e0e361e5c1832023c4815064561501a29453e39103363353c1c250b2a2c4c491b011e0a632f5e1902544e22170b181d1b,
  0x38403164511f4d5e01473806642f43073c2d640402466364364b62054c554d5b54050504603f3f0b112c571a3e594d602839576413091155511a446039160a1c063c3007294703121c113e053c2d482110044d4308545705474431114a510e24103e5d3a043b4d4809350a38092511350a2c573e2904383232140f4f163e51296045281707145d16315a3b2b3e50512a1e6406644853,
  0x49325c241d5442610f300d2d5d04211c6059645159155c19252c133a1c5f1c5e2008302b24032d611106003a2802346351445f593f333a64023001412e4a1a4f333412465e57444f29372e383247395b0e3b2312264108543b261d263d41603b001a46592b2502513e5a1d115d352438012f53432f29042f394534380f5e5c21344e4a0e262e590a0c5d24021e03350c33306237453c,
  0x5d591d6425214c314a51210e15465520552243146448475e311a2b44090d0e0f0b434d2939213c5948183d172230121d143e3652474d5646501a242f624d61644e043d474d271c5b0f5212593f2e603a5826315e15075602385c23351d5633305f2e1816564b450323151b2d44165964180d4d013e524e58522d5a3f3b195713305c522e0a2f093b140d253e525b2c44081a580e530e,
  0x1f1c360c4c5a0422254e293d222413623f2254612e07341c1d0a0a0d410c49491305394c392442494a2c4c131c0625251c6126163a373562185a53013c5306432a2211390d06431148154006483c5f372b632a474901401b3f083139250e180d070b4319523c31181c41604e09620d1f0d134520303204524c2129034f233f033061174f065328063c383f5a270c02035b2b53291030,
  0x31340b343b564e362d0c4f641c44245c5c374a2420514e395739412f503904030e424c055535244a084838575f0d4c04113a06245e642440124253471535145a5d1e5e511a24555127314a525401080a0b590d2a261153512f4312045635441a604036404717055e003626235034341e56192906232c173300633408443a1806594a343621061d344d464809163e3212222b56233659,
  0xc2c63054c5659511a4f646338385f414f4d234a3d472d5410471a2b0d1b3c2d480f4f102f4b062851311f2a5328370e3c360c091d050236113a074f2f0d33052951585a1228443334022154062905596434243f02335418006340284b535d5d1a403625185e4c0d04463c052c33472656505c4b62443e4530355b2d414c330a235c3953350b0e2859523d213f51522a120d22353b07,
  0x5253361833522508071415004d424d2f4454121a1d235f5f52093d594b343a644a25152c2d1141452d5f161a1b573c02271045154f5729404e181a4658004d614f476042092822151e6409344c5625015d261e3f10152a1e371905542f3c35230333470f514b5e464f505541592d151c4f4f294f5b3659475e0c5325313e4421333f544a391321342e233c1218501c0115502f4f2a5d,
  0x4213e4f09051d36523a3c2850624b15181623630d5d45195153264443240d005d2856371b164f4552440c065662003d172d1155611a4c173e0b413d500410415b180b366136021620351a09382f3b1338311d5217485c584c28222d204b04615a254d0b1855574c46055d5c254f513c0f3d4525184b4302021b1c3d5852285a57286040044835430a2e29411742134d630164550441,
  0x5c482d605d5719181635483e2a290c3b154b21462f2c1d2f412f5435502c1432595a2f425327495d48616334531a610d594e5d0a173001415b594d1e4c584a0d1940580a61133a374a590e28414d3b4c1d40414155484a3b3c5c494e05614c393a223c2d4c140f1507102555560b222c3a2f27035e544e0d48130449360862641f6038075b5f233a56374d120532311d48205d144349,
  0x2b2e3e2012572518163e5d5b251e072d01424a4f360e0f440d23543648510f26520c102e050a09353222080257582e533453351f36250d46642159581d4813154b0d00060922364b511850273533194d013e00403c2c4a1b456264093e364c574a391b5b540e123b36335a34424009521f4c0f2964563c325039611122332426141f4241070c2134092d0f644401513b305662370c35,
  0x5006133c232a154b4a531e640a203c3c4f110645070e051e001e031e2c202b474c471820061e5c111617025522085f3a38381c13561412024e3e5d385e0114212012632e56054307432c2a540c0a073b59235809065b4140055c3b13261d4f41563829262f181f104303400563013b1c082c21560c1b0559635c4e150e263b262e455627603f314b280533272e49610e393b4e2b4551,
  0x72d2e1453343c142f180e0d251217090e49412d1f01320a64560a02464e0d2248385756100f323656331e17613e513b3f016411161a5f02123c091c25501b524a4b4c3f466446213c0126213846436224514e2a1459215e00211c23133f605f4f1b1d1d3d2047422a62504745221c0b14094253033f4e5a185f272a3f311e0617125d4f584e470b5f1617120d505e2a0535011d3b5c,
  0x4c5c0e32180f09333613024057355845570761470a051f1803304a110b362232041d380b5624031e3e404b185c4c200f5118250f052304332c5f611a3e11231a3d2a1a2c2b4f2d231e420e322603561c03381415530e3a375a184958565a490c562d2b5c5537360610540511332e234a3c0d280c43545c25502b30350830012a2e4c593a1f0015231e2c0151190c04640613381c062c
]

private def packedMatrix0 (a : ℕ) := rawMatrix0[a]?.getD 0
private def weightMatrix0 (i : ℕ) := rawWeights0[i]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def aligned0 : Verified (cert.productAligned block0 selected0 packedMatrix0) 150 := by
  let p := Verified.start (cert.productAligned block0 selected0 packedMatrix0)
  iterate 75 let p := p.step (len := 2) (by decide +kernel)
  exact p

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def products0 : Verified (productChecked block0 packedMatrix0 weightMatrix0) 150 := by
  let p := Verified.start (productChecked block0 packedMatrix0 weightMatrix0)
  iterate 18 let p := p.step (len := 8) (by decide +kernel)
  exact p.step (len := 6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked0 : cert.blockSupport block0 = true ∧ cert.blockDetects block0 := by
  refine ⟨by decide +kernel, ?_⟩
  exact cert.detect_of_product block0 (by decide) (by decide)
    selected0 packedMatrix0 weightMatrix0 aligned0 products0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked1 : cert.blockSupport block1 = true ∧ cert.blockDetects block1 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block1
  decide +kernel
private lemma coupledVerified : ∀ B ∈ cert.blocks, cert.blockSupport B = true ∧ cert.blockDetects B := by
  intro B h
  simp only [cert, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact blockChecked0
  · exact blockChecked1

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem covered : ∀ i : Fin 198, cert.blocks.any (fun B => B.covers i) = true := by
  decide +kernel

private theorem holds : ∃ x : Fin 41 → Fin 3 → K, ∃ y : Fin 41 → Fin 24 → K,
    ∃ z : Fin 41 → Fin 33 → K, ∀ H : Fin 3 → Fin 24 → Fin 33 → K,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) → H = 0 :=
  cert.checked (by decide) (by decide) localVerified coupledVerified covered

end Case24x33

namespace Case23x29

private def xRows : Array ℕ := #[
  0x5e323c, 0x220413, 0xf6421, 0x18370b,
  0x130b51, 0x202e5b, 0x310242, 0x553254,
  0xa2924, 0x4a6443, 0x3a4801, 0x4f5318,
  0x273e0b, 0x4a292c, 0x552236, 0xf240f,
  0x122329, 0x360750, 0x482c1c, 0x552510,
  0x303c06, 0x28011d, 0x3c5744, 0x264d55,
  0xc0907, 0x54462b, 0x342d1d, 0x4a0b3c,
  0x4c2b0d, 0xd3f5f, 0x33614d, 0x70a50,
  0x2b4625, 0x201b5e, 0x5a240c, 0x133a56,
  0x1d3919, 0xd4425
]

private def yRows : Array ℕ := #[
  0x1e2a304d1a35395a3112162a18483b574e014a5600364b, 0x513a0c1c5045245a1c5f215d48383d102e283751123f15, 0x205437470f514a2b33374e4020085d3c141026003e3513, 0x1819553d2e485303632b2e5a353c263f102c0520043e33,
  0x441e2d22355a10030e2f16372b056236190a2c033e3748, 0x19553d422e520a621850234d1149551913495d1245484b, 0x4626194c10034a2223393a5a0151420a37524a2b635b52, 0x4e1900415a2e314e32412a1d124c49173e503448522c56,
  0x441d4a184d11083f1358022a105c145f56082044583d27, 0x32031444204d330563432a381e5f38581f3c4e28462906, 0x1b3c542e0216521f0f3b0743280d32052e483d57463e58, 0x5703411963025e2c47552128142c3901165236491d5038,
  0x17270b091a394b0849181e3b0c170939511d25464e614d, 0x32293b07572b1643353a264e0c0b4c591c2e1a1718573b, 0x1d072203502f233718103e43396154280c390050272840, 0xb4026542c454d291b344d016017075f0d075d3135633a,
  0x510a2d62244a424339255a13423c1a060d0d0e05375d64, 0x1f2f6343060c410a222940315c333d4a565d333a014851, 0x3032074d4e5151603b00303963342a4d35143a58325137, 0x290b5b425a025d3b3e2241073b07522b02260c590a3219,
  0xf4329511f4c581906205f494a435107533762314e5830, 0xf310e504745264c4b63571d6035553c0910370a4a333e, 0x4707303511364336401c3e0a2a523d2523081b13552960, 0x105b101943543c62531d5614435a5e0d1205491c37345e,
  0x3f081a351c1a1f2b1e611254354e0849014537505a183e, 0x1c1f481a3a59040f21374b5215172b41211051180a1e47, 0x180d34254f120f633d5405300f103a011b45241d4e0255, 0x412b4350413b5b213c4308021908603005121140215a4a,
  0x294e58591b4a3031082d1d372c2e16575b3e015233302a, 0x201c191e2523565a160a4e2e4e591b563a534a5a4c142c, 0x540a57624a0805440605334a53235b635318005b476432, 0x96234430e075258191c3c2c2e2e0b150e3f216011131a,
  0x15601d314047234148210a6457520806454f243a0a382b, 0xd0d27035b11096353155a40414a432d295f355c0f0406, 0x1c50151f3d4c4043412c066300440e313b574c64324d4e, 0x10352e3e122f265d11645e1f1b2a191d46444a274e2d52,
  0x4e11545121395a5d2c45282d3c42463d240c1342082f60, 0x4a1c51210e190a2619326249591b493c3a640e2e064319
]

private def zRows : Array ℕ := #[
  0xe3f30450d5f02501432, 0x3e3c3c510026461f0546, 0x2a3e6319555d0833053b, 0x5035542524383a5f5e2700000000000000000000,
  0x21310f5c072e255b3d2f00000000000000000000, 0xb291336423c2361370700000000000000000000, 0x3814403e2e1221114c0000000000000000000000000000000000000000, 0x3b184a2327080e074a0000000000000000000000000000000000000000,
  0x11142c3356215d58610000000000000000000000000000000000000000
]

private def freeRows : Array ℕ := #[
  0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e,
  0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e,
  0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e,
  0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e,
  0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e,
  0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e,
  0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e, 0x44434241403f3e,
  0x44434241403f3e
]

private def basisRows : ℕ → Array ℕ
  | 0 => #[
      0x109246464320d223601362d284d21212e3517392f2149553e1835153f3e486009433f444d463d532841032d1739454f41120b5842526241264f31621c5611,
      0x100082342090e284a1e2e4728310236454b5e271a3b5d301b2f3a084d562927334e60111f2b001c1b5a120c234a531c1352411044151e3e2644293b194d2f3e,
      0x1000049205126445e02281b00563f212702343d400216513a3f381058203031241f2539022c19272b38430e20310513634e333b232a180e3f4b0305460f441914,
      0x1000000572d34546116345444630d01021b200c001819331d325c3f39632310312f47055c161d5206275e0051611e3c5d3a5e54015543384e373d0e20522b540f33,
      0x100000000462e0059280c643535103e53532f220a1a4f2062261d08633a5905436040151c40612b515d3a320c341d35023c1b5e150a1221535d58633f585a5c623c0a,
      0x10000000000503f01222d0b130c0c0123370004592b2813122b2b2043163e542f172537274228274d041d54132217565252073e5c3735562d1a565007385112402f4626,
      0x10000000000004b5500052110302e45264d3d4628575b09410e4f3f1c55270d3f585e1042080e4b552e26071618411e1634632c2f343a630308025c1d1910183a1b532c3f
    ]
  | 1 => #[
      0x15319112d48475f4e066402241e50631a023e26322e3e4c011316371220493e29605a05573725614a485d2056482e201f324e501f063c4738145e1d1a2132,
      0x100305629154422215f176209445d2431281b6419190e175c1f4661161745145e454c02334255092b5a4010100d0447532c4760110f3b4c28001a2b1b18261f,
      0x1000025451b5a413d4e17230a4f2558394c145b4233282f1e474c133d221e4e3a414a5e456311245c1b2212454254640138205d475a020d5e3c3a4e6319122411,
      0x100000052411c2607603d440d11313a183c181a5a3c2e043559364c11491442394b2f5a1f553a4a034760626356082a3d4f120d5e4230525d6160501656555e4b0d,
      0x100000000544a3f272c370e4b1b533f5e436316020330013a121b48502a070b1e5f060c490e3e324730380b0a3b63193c5a26585218620039502c200827020e24021a,
      0x1000000000049291250640e59251025420d1b32403f0c193210050310151f61410b545e54340f335b2102375d284e2057540a5733353b5d2a25073158151420432b2c4b,
      0x10000000000005a19572c1f45275954455e44100714015114474a4c395b00580625645c41195b274e52413044231d21010b555922193b3d3943064c505b411c4f4059132c
    ]
  | 2 => #[
      0x1130f241a5f1d5d2b2a44141d1b202c3713624c32310d01574122141f0a06052340230c534d05021637581a4e1f155f26343247520d3322142c4f4f311749,
      0x1003425144b61025b1e0d11632e64391b222b603424524619081e314c2e3c1724553c103862412f4e573a172f4f450d2f1e17082b385e0f4028202a534a202a,
      0x100000c4255571d04335a07602c5c311d134f062353475c56642e44243914071761471730524754381c5c631b2d24493464465b36431d020b3337091c57485b45,
      0x100000017343e5c021c222a5359210b624f5c4f4a19434c4d161b5e0b52130007561e641e60014b4a16385b0d333c24440a175d3c482d401e5c33592b2c1600111b,
      0x100000000120d5f3f0f3b5a08621a2e2922056428081a4331534d4a2c0142552e3e3714442f250a250a245f593e174e1b245b2459454e10494a31533c1431352f4b00,
      0x100000000004f44010a4d3d221321201c1c0a3e045853373137302f194f5f163d5b4a352561603623541760581b294e451d510d2b18285351641d455c472c1663622f1e,
      0x10000000000000d3917003d10500e1b573d1b0a3b30220d09184929161a1901610236592a2d55633c24075b421a0325412a5a443e354545621d4b14604c5c14633f504813
    ]
  | 3 => #[
      0x1183f472e134f5b462810255d48621e583d123e141d0d470b1e3c2f61340542094515212d38640f630b5e013924380c596057345b063b214635524d020d24,
      0x100474e4e0f330d4f610f3e1249064a420215330619173939181d2e414f3b5f1238355e07394635526130474d5719124a620d533f634e541b443c483c436008,
      0x100000336283b2644080853370646361707585220314f3e21535b59533f0c495b275a43564f0a10460e5f2a3a0900255a47224362040a053f1e32105f19510229,
      0x100000032404d542b2058362a0c455426293e50520b334145354c5d3e56331a2e234225041e515b2a19025f2e30563b26185725081e465f253008401e520d4d062d,
      0x1000000001e320d631e51415b133202045a26215612601a5e0e2f3d4d3012374a554c2a644d1a0518245f340b194f231f44631b09010e2a294b172542560305563b27,
      0x10000000000082f6362584f232b49185a085115181f1f381c082f035e611248472806103a0b364b6443500a4c2f1e3e3d4456234c251e1c0c12400b3464353d1e321127,
      0x1000000000000520e181d4804423c1d1e4640293d215f590c5435132f171417300014542e4e1050625f400a43184329552606445746541d01000c1e1e160c004a444a6228
    ]
  | 4 => #[
      0x1285a31585b060d0a643b1036521f41014e180e14010e195a6124442d4841165b3943084b096344355e260b2e262d25351f145b0f263e272f2f56035f6003,
      0x10044470e2c103d39175a1362442b5513252d2b3e12083b0e475f0526516010133a215f034f00394d323b1814415e2626310b5d552344024d1009293605091b,
      0x100004d55555b0b5414494f1f135213253e4620412104253f4b31002e0928114831521a0e3d52244b1f3a3d03535c46105a050033584a634204453342303c551c,
      0x1000000153e1932320d340b0d4547432c48214535231e075663631b3d1c1b542b413d1a3e511d2b311c490e5f4319110909372f181b1724462c3e220b13143c4823,
      0x10000000002133d180c445c342126282a0f3316015406482c4d4540512f5919181d00305156042e4622241e1a4a5604072b0f0136105241192f60562b142d4e344749,
      0x100000000005d4e3b42261618644f0c4a2d6058364e64495a0f530f280b120b351f5244523314171a43260702371f6454515416365434062642281d5d53583416362837,
      0x10000000000001663425d250a4904161f2c5d5a010f4f464b4d52630204111a243b601e08263a5b2a36121906385f100723095c53054920285d1a6337491d4b0c372d3f14
    ]
  | 5 => #[
      0x116576124282e33253f29034f335e19230150022e4661583a3459151f5840294c110c422a023b5a2d415a321316040e35211e082f5e041a44550b0d070815,
      0x10062454f0f3b454f1c3443450e5f2c34540b4f23463b3a58113d202c4159035c434d6064022f264c5b143c131d4415083961080304041c0a0310145b361249,
      0x100000a26524442464e414830561950205c315751400408215b304b0d01561e0726642a0f0d2d4a160b4d09344f28473747026400153b64642c40153b3b3b2042,
      0x10000002546460914231e5b14424b102a58080354434b29131564232231510b6209015502562246153b262b562a0a2f24382525053a364e610d334f462e0c375f2b,
      0x100000000370e292f373b3f5f025b5e123d003d13534c242b281a5d4c00552d460a1a58513704354c50375d63575810533b2c3d41620e5e3563164c13613b3c411818,
      0x1000000000036301521325d1f385e270b2d54390a4a59182f0910103848231150320f482a2d124803083d390342355f010d0d60643404095703571d172e174d2b3b4859,
      0x100000000000033284d2e3a353e102a2c5b02585e4443590f0b5e49172b1f2e014e5863123b62181b4d3300231131455b59351910174d31012d133b3c3c1d48625c120f1e
    ]
  | 6 => #[
      0x11c32161604042e2136394c1f2c570729533a2313030d211954192d352538163f4c0f475e3b51474a57024f37463d065f26444b33073b3b0c263b294f0049,
      0x10007234f05482d20181f281d0a263b002e4a5547014c042e0f1a234c1b4d3218315a0e62320a1f030a4d38340d4445025834140a1b27091a5a013c0725614f,
      0x100000c0453006230202d595d2c41253524511e0c18604f4a4a522852560c242c611134600947443e482d12242b1d0a0a3b05111c22001e3927572c361b370250,
      0x100000026362911511f4c54524a37334c32224a311c0a5d5e5e3737285c535e0a2c5c57255957505d1247172a0f32282820414b36110c121f5e0d303b0a553a0e63,
      0x1000000002601481d2919194b0c574734441b02405526232c4a3803075329323c3c0f3c3f090f4c490a4b3c4d3940420a54375e231f370618075e51041f0521495512,
      0x100000000001f1c5b203263071438613600083c4a031248075a1742193e61096402295231120d5c543e2a3b391b453d22556358600d320d4959343341183419542e5113,
      0x100000000000034522c3710306403074e221b33081a1d34051f2a2c410e2d532d116007341a4e4408141a1d6317273a613f422f1509071234190710172e5a645846555e41
    ]
  | 7 => #[
      0x10a03123863460d0f484b26244529610626293333281530381b2323245e23103f401d202d292d47584f313152263f5423564a54443d1b4652025408522f13,
      0x10046275604154d541a4d140459192b142e0204275b465b1b2e53193d0f543c2e2d39584d084d5b3e5f59551e5d23140a2f34273c20265d301e3b0c00551d2c,
      0x100003a6132194b402f452e241e16573a13401b24021a3d24592c2c132c313b4001092f55374b554b35145e5f17185e2439325c5e1a2a2b270127612e0823483c,
      0x10000006238641d4e3b09640d574e05243d283b51284761590a5526010e5b2d2535415e5546625143532e3c525a11244730494b364a35535802564f4f2226033438,
      0x1000000005845602e57194502313c3a3e1c32120e27084d213b0b47594648192150133f290a513f63094220554d4d0219445a48223e362157561715442f142d155e4b,
      0x100000000003d520438272935014c3f13442b051918294b0243484b2e3f0944234c1f0c25623d3c315b1d07404f535f01574e400f50124a440b1b60561f105c2b27031d,
      0x10000000000005c2e505060611e421733240b4849432f3f3d2c3b415e365e4f2b53180920503712050b64502c47121346190715284d5e45320436365a336440163c180116
    ]
  | 8 => #[
      0x1214022141450561763391323464e5f5f4b193c025f08572e401b061c013536485512565c561913180864255b2f53112c3a53563a2a4e2a08401b59584d43,
      0x1004f5a263753034c5412552b3b024a053f4f02610d360e50233b2c23244b15363139370231322d3762251b595a60422a064a0f412846212b4d120f194a445b,
      0x100000741365730244a2e63492931241d243a360d322425532f150723412b062a1b5311125c2d193d2f5a59103c43470b05594d005c001b155e510d4e411c3a33,
      0x1000000052653340b3a2b425b374e17225c2c0c1d035d3f2c0f1d3762555d490c3314644a5e362c0114385205362b061952333f0c3e0c3c2d0f2e50224e1315425a,
      0x10000000015370b5e301e644d5862160137395154420a1e3139510b46590905043549401523543b4c1a3f2e095459305f22345e0428481b50312e214c5946104e2057,
      0x100000000004e0564545012260e584e5d0744610e5e1f4d4401443c41234a49600c391c4b152e3f4a5361315012642e452e642903313102095a51412137601a61495960,
      0x10000000000001a184a601d36260d0a45284d3636160034231a15280832642e5810622657524d44461c606302585c5c4d23212f10244646000f520b042f0a1b572c31570c
    ]
  | 9 => #[
      0x12a23644e2807495b121f500216273c0a3d195d5a261d1c241c15285417540d281701511313201b131a1821580e25190a121a2b476140262e526450105e12,
      0x1002a4e1f56263f473a2c053a042655040b4a0f6422350c175244622e5f0b1e0226241a172610612d513803642b5520592b1743470f112b3b5d480b28245c55,
      0x10000052a40450d0d31183d0e041f0c2b273b2048290f0b49390b033653311b444b3f33055433310a1d05574f3858541f431707140c4e4535151a414157062b53,
      0x10000002a2644261f242f1c0d3662041663304b58193a2430180705116452054d075a4b004e25452b2237271a1c0d3a1d501102320964550a58234609461f213216,
      0x10000000005201a53022845005314095b245b5a0a5061185611510a0510184e3c1b43312c5b07002a2c21213f0c312d323c4755572c0c3e0c44370d1a3a0259485500,
      0x1000000000024191c283220130e3645295436624e146051465d59583b1e5d4c48320e2b1459494548075323550f505d1824271918131d4f2a5d311205320732315f292c,
      0x1000000000000505d3615323b482b523d500f2f12635c6251012c332a1b00143c2064184d1b4a1a31315a065e4a1d3c6246314c1455535c155e626248041f273440275202
    ]
  | 10 => #[
      0x1053117335d21365824525c1c5347561f472619331f1443043e1e0732201e55195063130655312f275c12415b4b431c43294960183d5833593c2606404546,
      0x1003d2e512a40554a39083a613b2a573b28483a5046576318041f40222356470c0106073b095521284442620a63565a0c3157411e595a48462a1f062f2d3c34,
      0x1000034532b58122910042a065d23344b0f5d580226131e033e43275b4a631418592e136223164016531b3a5c2e04575126362c480914471a09014a602e1f472b,
      0x10000002c46261164265b4c185a4145340d53491f1a0d370d47213e131416060a555a111662392862045a5b2f4a164a2730361a5d381e050f140a40524b3f44315d,
      0x1000000002531380d471d4c114b13231b56073439121c5664110b1c411834014c13503e6302573f0b1d5c0e11040c485910042a4c4e53055121042443593b4e1f381d,
      0x10000000000262062483d63540635474e2156353c5c181537465349344d2b22522b1317262d4c482f094462025a2e500a54615e1d623114203d252f310559371409454b,
      0x10000000000003205240b2c4c3114220135563d2a543c584f0f6359554608503e06582e2b372d04464c400c5c5f46451f2b38290a3b0a0d290039151f283a432c23211253
    ]
  | 11 => #[
      0x1493d6435485b192a1b16452f40494003374241186334321f1a373a552e505b56210255094a461210644a1231271e06434a32363b181f40575a5a390d1b5c,
      0x1006448133052024c602b5463393c1d195a5d5759295a4f590d32205458121a1e45600a205f164b165f285c38114d5c5d3521063931053c0730493300016063,
      0x10000631d384f32530f14292e5952090e300836072651262c2d0b501e29413338463f0706165a0d1f575b514f5615213b635f3913022f513644272c3a001f2a51,
      0x1000000343e415e2362646255331b160203205f0d174309642a0f584c462354183e54271d021213475815235d194b4b525750614603355b3623171201004b381c56,
      0x10000000001574a1b531f0b625a3c4726054f4015170735260e2628342d2c27391903616121570b4019274c5d51074f3d4f1e523f543601402e461d043f013d071d33,
      0x10000000000185c011d4129042b1f0a00024e332a465b3d3014263507190e37350f5e03143b1d460c500e26542b0d240f4f4151424e3b643642302e2749025f5120432b,
      0x10000000000004424242023633344371a3a30294e2c01190e2d584436375e5654005a165212180a64582a2b1035573d3b42335b100f2f603f0752533b3c412c091b1c5607
    ]
  | 12 => #[
      0x1470a37484a5c2e2d152310315241605a57313d054714031040631a400f1b57121e164434625b3b212433520d19350711375e261e340248133a310d101325,
      0x1005809522a5b1b4a1f3a034a2760154c4538114a1c143a3d14115f1417313c2d6051190a255b0c2546612a23192e33100a5c17104e2144622f415a0225153d,
      0x1000052522f245d5313335e49424f6041285f502f4e174b23450d283d1901214f6229132d11533f5d2364542f362a453d2863443e57594b543c54644a0930291a,
      0x1000000341d4738576219374a0d4e16432b611a1d1936281a55460734022109356246213f0218603d3c1c0b06114a5351254636282f3646422c4b0c06350b495035,
      0x100000000040a2328112e3a4c5f5d3c43095c331719072d145b2d294b6154555746090263554256273b091806223719261f1a0d21241f251e413b055b3a315855634d,
      0x100000000001f42230725231932022e49263e3e504119440340291b5c473b3f25103c1d3a065702484626202706081d501a3b0e324323586406050a051a585d0a472912,
      0x1000000000000324e121e2c1f4231362b645843502a001d2b434e453f0b1b3208074115160218634a203d3f164b234f082f3d03272f42262f01262e110d46121f2b044c12
    ]
  | 13 => #[
      0x12b2e1c3f08393b3100475b133010156226162d2f1b3d1543365f3556502f1109602949172f10193d1e2b092e4a042a21091a0c1b621c313e243f461c2507,
      0x1002c095850204301535152633d586010094b1c5529281e37432841474960034216570b104f2d3501261d460a1b354b642c3c6409200738522d002218381b00,
      0x100003b62174e0a442f5a2435255b4e51180063192b0c4b1236043d4b192f27312d19042a584c26403222504d6360625c15013b3b54314b0b2f4d122d000c013b,
      0x1000000313d445353120c49170d5e240a1d1f0a0622061c3103334c4e5e07153e434f151d3e13524d0906641c64574c322a235b17310d5b3e3f443b37305f461d4a,
      0x1000000004e221a55542761566212521c48022e5c275705495036510c49271e6341644535521d2b1d2529532c244a48365c254e18254d3a2e584e243615552f5d3457,
      0x1000000000063590b5a60452930280745043c0c22085412532f2a13121b16350428393214303e2e4215103314573703095e51621f29280128030d145a3b59135d145f17,
      0x10000000000005e505a5b095e4228064c3160155a622e454b365361533c21431e12601b4b360b433d3f4633562a61265c0344035b2b434017012c1c593c2558351c0a5123
    ]
  | 14 => #[
      0x14c580c3c594849363546470329353330360c481c1e4e5b59141726302a19610f582e0337252e4c4347161f1a072c3c06132338333e1a0a64166456382e0f,
      0x1005049305d5828363535643849070c1e0f1d490e4a085256442a0d630636283e070a642263123a594f464211511058254615372913112c1e39065a2552150c,
      0x100000c015110245a42545205525a215c16100e5b45135b144453564c113926002228572e32370e2916421950032c33204706240957642a612c1d1d4623613f2f,
      0x10000001b1151452323323427564b082f4d2712080a3438502d22215c390315585a605f5211262f060d4b514c48510227104d5d212939291229310f133912223403,
      0x100000000082d2c09333263466346161550466460460b005149283f22601b0a2e0608190f0253003c5649321b17133246015f43090b2d2e1a2b054c0c3b6039043353,
      0x10000000000080a23481f2b091f3c312e59515e5d64085721431a1113444f574c1959485e360c3e581c145b6451364555240803532b5e4348275c33605d0c3937134b22,
      0x1000000000000263c0050266430185b3457563b4c64345c1858174a094120634a484e4c2208634f475e01492d1e5c29535e111c5a2422111b165e132011210b563a641404
    ]
  | 15 => #[
      0x12c35014f2a5f3a36014201386450585e050312605b5c1e575f424d5d43441f0d21442f3c261842590d4e0c183e1c1e1653133a1b010d594d3a0d3b33105b,
      0x10041232954151b240e573e2814102a382b222c4a4f0f60333310632b045f46344400060b3b4c190a50385549410b13374455231e30632b4927575f04125622,
      0x1000055585756251d4a3b15331544430c2c2f493036140e0047021e361d0f5c52405151261a596043082f0620351a00485c2a2e061c210c321b62090b53004e37,
      0x10000003a364725180f4c292c0f305d4d5e51643b295f620c46166012165b2e1d1f082404113b203e375f142b4b5734221c37183a58074d5c3d0b245d1c1c285a4c,
      0x1000000001e1d0637250f02642e304d090a0b472029294a2f06562a600126225911513b174756341f5f0a162b2b54451a2451530918190c192e1514183c3039400661,
      0x10000000000562d561f48334c30043e6122504a603f205756603b642f34600b383133035b183e314a32553b430449240c143f4548441d4d4945264d644830330219193b,
      0x10000000000001833644a61110b5c4c3509122e0954395a2041523f00383c084f043d1f335b115003371d0a355156042e5647000722334a4e64320821413a04342e440b5c
    ]
  | 16 => #[
      0x12721275315413e0253262f0033203f005e24531846280b432a2901422a580d23045b29575d41002615280e183945275f072c412c2b392f070f423d4f0800,
      0x100431b3e50590f604f41461e3809074a16195d190d513f224e0d48492e5e061a291c4b4d315a1a55171d1710162003050e004b435d025623474e17465f2204,
      0x100005625645f5a4e16004d583e5f5e0d331d11494052146430223b581b40223026191b1f204f005c2a3433471f315c1c311b0e1362574b27241b23400c0e050d,
      0x100000012365b5f5825130c2e211f1d12373414562f1a551a322c1d482429531d5c5d4c42172e550335084313201c202e5d1826122c1a3c38490b085531175e1c4e,
      0x100000000495529143c2e5b1e294c0d3d2924610b3b330706090e52334f2f4c331d0c201c61280b2c1741001a37213651191f57500154495d045f200747574b24634a,
      0x100000000005d3a5a4d575e0b073a2129362d4a4e045a5d18404004513d091e621c33645e482062035828145a02640e47472416523a5f57423f411e13053817303b3e54,
      0x1000000000000463d15111c1b370a09624f5358290d0e2d38635743055c1f1e035e25210e364e040b0a3f4e14594864534c622d1462380321635d5c551c193418304e5d4e
    ]
  | 17 => #[
      0x10c534b63561161212e445d121519614b31360e34314e0b075f50013b071e3c3f3d3f5b3f03335332124833321a582660380022162b4c606357434b163239,
      0x1003d3247160b11321d5d38345d2c432d60135d4d3b44244c56411d620e2a0e132c45632f1c3e3a22281f5d575a1d3b161e484639000d1c2f420830540f0a3d,
      0x10000555a070c36265b490135524b082c5c2855223e20315864243d365b50452e4f331d022a0d480a203e2d584e433f432b452442023f51592245304d49415633,
      0x100000045080d1b522f454c06015a57483e53384f56101541251b1a5c14630b130d57404161241b5044103c602718592e0925205d58331f64083805514d15255752,
      0x1000000002d41315845291915395345410c373e263d0c562d2b0b1d2f63640637161a221c361a064341384d36040c0f30474d281b5c540d1f6163020f25613a0e1d20,
      0x100000000005923193c3a0f114e4b315f250731110b450c381e43385f58522f31323900093d570e114222492d1715560a3856633d32033c3c4857101036476028462c00,
      0x100000000000046004123335e211627641d3c1d044015175d061c5f321e192a180737051c03114b211040433d1b5c1f022b63540a140e02190a3363481d0864312b171f3f
    ]
  | 18 => #[
      0x1082b27391c33241c3a59015e4d034f4c3f1e3b5b040e243b39554717415444140a20062d105b560219423b254f0d1f4a6210410c4034072c4d175c611d3b,
      0x100190d47360330210a1d2e095b0c08585a5d2d3a25021b5e1d5d4156023b60143f4d5e3a235c41051b58520e45380b14084c1d123a180f0e063c322c085a06,
      0x100001e373e070361125451393623205b17642837080802324f2b21120d515f172b2f42003943536221431d4a4a3408310e34484d433f21055d605c0800363d5f,
      0x1000000484c3b16420b391c405e07025e155061335c375f433e26612b052f2f1d185335611727125516095d2b1d4f27126334281c562d383d0e5452123121000519,
      0x1000000001b100d0b39601c0b253d492b601237362331315a043a02051e440e4b09273556383628075807122e18074b2552454338045e352a0b4c0f57102b4a034006,
      0x10000000000433c1539522c09095031233762060d0903171306574763060804251b4e06122c3307610b3d463235136405164c204e4054375d183640394400264d214939,
      0x1000000000000451c5844114b0e393d2113292f4e495a555d5a5541404b0e4000040537164a3a15105650130017251b4b3647570c110f135d23431045370c1b302a574815
    ]
  | 19 => #[
      0x1381856451c435f3a0731574455220361314b02172e2f4a132f4e400f52211a5f4b3506481717335f62085c53575f1f0a5f16585c193d542e615c46195f63,
      0x1000b5b3b4b494e36291502623b00513f40201b370832213e4b32260841530b2711320a57121420351b07122063202e085909061e06626059002503483c5a4a,
      0x10000602d3b44214d100f3f3f402b21245c584c1c1548076415265454616231245535175d232e484515010b54561d61542e4e5c3415473b34493620520f154147,
      0x100000014594f3400174b001d0e4d5540264b3a486024344c1f402744351536464041442456240d204e3256512b070117364b3a59230e001c3a6339111b0f415438,
      0x100000000271960181c400b0f2a1403104d09332b2008003f3d5f3e42061c333e3e1d2b1e40250854375e4c1b2001322a4d2e0031061a4a091a563d4a3230091b172c,
      0x100000000002748014352004e2246241b5a0e18533f41371c6311122a03172d2c4557001b5f514663115763243a130b5d444843333f5029372d4e292e39045252454b05,
      0x100000000000027611e56263125613e32312d4a0e2b151b10025728204049564d260f21353e34605d3b032660460840082d3b1b361c25232462502f2a441e114f56411763
    ]
  | 20 => #[
      0x1551d17425e05186440402d0530542f1d512454155f231e3a585663542c4f020c1a1b410b0a2f60632c455d3c36603564436218191c594b244d110b243f14,
      0x1005034241833411b290b47274534115b22071e16524a58151c170e4925054f1828060f3b1c3f09291f03535944155d5a3d4d581e240426114f2b460b2a5b19,
      0x10000494b0949443e1c234e4c390d30205c322217591c45186104552b563b0035230d27413e093a074a40491317093f28534103474e09364d360c05541f490248,
      0x10000005935524528414e0b145d104e5c0942475c6401123e171c644033440e5f58502a0c160e431855265a0a5b0e574917052f2e512d2d0b151a2d382c085c243e,
      0x100000000025336634d192c505f4927073b020551373337425e4d590c50534f385c17531e080428161a41573860302f46261342333322245c182d332b34310f1b1162,
      0x1000000000044512844303c564d3e36442c04412b10215a184259030f0d44584a3a071e393a0d605d242d325e4a013f2f13473421560c1d2e38161a232c0b1f0c28412b,
      0x10000000000003c394849493b286047155f0b445121475d2b0c340c020a373b153a2e323c0921205f4002553d1d484b52565251015141163043265a330b1107502a112333
    ]
  | 21 => #[
      0x14a1362223224242d4f59184d1c2821492f4a6238623f322f45380b005762334d49361362033b474b58150c15404d3c372c6327112948421549163b5b2b47,
      0x10054001e32491b161a511447470d4563272a4228454523295939472930261755601963372b4c535a092b171616511061055c371e342a0350531f24632d5041,
      0x100002125212e4a24003e5a17580e212f0331352f4b381b54481d5b4601473a300528124857644b1a0f214b510c241201330c43295e12444e496405103b33590c,
      0x1000000551a546217012c491029452a02194a4d0e2139311758260a2715050c2b144b2e3642150a5e331303480554295b25431644622919402b2e3c0e0b4d122016,
      0x1000000003932142e49084e275801084f1c4b3562063a355e073f551a3e174140405b1f40005e48404406183b63383134400b1209616213272e4a3d171f005f254242,
      0x100000000002c5b2e39043e5313601e485b2c4421423a21325708171a4c36073150352d10201e30592e173e29635f36622d29144c63643b252d4f16414c0738545a1613,
      0x10000000000001f5a180207380335255f6158641c095204291c404c41471e53631c0c1a48392646070b2c0b0637601006394a3208634b3d344d60460c504f3d1c493e4057
    ]
  | 22 => #[
      0x10f052816380654581e3e3a4b545d644961011a222109451d451d62260d35071c30402e1e1c004f1115290757582e435a274e00241104094a3f4a27605a26,
      0x1005950284a174e53461802550d5c355e4625102a351940633b44296044221b634e464b155608612c46214a02142a3b6156590241394215544e564f5b2c294e,
      0x1000048575d234a1b4f52495738052f171d4f26425a255223430d5358562f204a150840291b4b3305335b494846101c5e374a2b46543c641e3e4f3f10480b1415,
      0x10000001d4421421a2d3329641f642101361917071e45220c12451f03592c181c440345201427270c0d1b2e182312324b233d030a22534946091803054716262b0c,
      0x1000000004f15014f0e2a47093a08335404100c2f110035355912542f59193453564f27101a3f3a4606401236000d02334b2f26501f2a4f2e1009411c421564643e57,
      0x100000000001536624a1b64440f140525414f0804415b3744114e6117341e2c0a2e560a382f0e34250152143e5d370e3616114f0a0c530e334e311c602e554e525d3c62,
      0x1000000000000155e325638151b4e4a63075f3642140d4c45283a4547536040122e3f39095c061853631b1814545c232006234d1a1937135e140e523f1f4e025e32122259
    ]
  | 23 => #[
      0x12008063f30464e5e5d2c173d1c4f1c53595f4240040944426103613c012a62325d320f22450d64120902055f250e4e19232a185961330742442242152f55,
      0x1003b04232f3a4a5d512619503f192d302f4023615e4354543b275c5c565e4d5819203419501639330563063d335b4c2734543e223c11494e180b3135244f49,
      0x100004340353d561e320424360958322a1d343831122406075c5a531525631f5a460423412227461b4b114e4a2f0628403e4e0601513209381d0058392314290b,
      0x10000005a001c04615d29051845050c1c3f381308605d2a6043491118122a512b29225d051b0b51130b59593a0c353a332a3e415a62474463184544550c2e3a4200,
      0x100000000570f5d260a60542a3a591a0f134e304f1250433559310e3608031e26071014266102531d13264e4a524248124e500c0b1b145d42185f051c54325a51393a,
      0x10000000000430b020f2458511e533927633f2a5b06060c136056505b19411c2c2b49425e41254a1f606419255c62163a49520f0811593a15310506572a464b5e4c4155,
      0x1000000000000212c0c3b2555571b3e550c46471833443c1c033f214b3d564932050e4f3e63331e0a3838443d0b1a3b2e3901273c3f6004131d600004601240394838112c
    ]
  | 24 => #[
      0x15f18601c172a0f5016484e604d61162c0b2a27366010274f350b28280d630c191c1b380a411b2d3a2f162e5d424e35235110274631233c39303456522b0b,
      0x100445d26452223030822044f30060d192a0e31182441120a01481d302938580c3b063d0b473c0e47532663620304100c330d165b461a2b2748111356104552,
      0x10000223701121b5c1550163a1421416212215e560d0212130a072132322b055d524f64232c3c524a4c094d2954045b104d16234e5609202e054b413c642c4c5b,
      0x10000000b0c32613d00213f353d0228022540150b4b1846531006431f1b57512c640f1e2e2e5616411d203a13634334423261376061331e59115760185f1a373760,
      0x100000000450927575a4c2f34210e111a54535f0b64283c5d002d2f06014b21481a4c33563513251844324e3b4033440048374c2952615560430406512151381e2f36,
      0x100000000000b4d4c234d4b05031b3025191c014d2b45000b205d16422b4a136455585048170a4d2f4f5f075046383a1f440f2d632f04640412043d364e362926063d0b,
      0x10000000000006115485b41373c4d50520e62403963613f0913296135232e4e40205b3f2c4c17353559461530214c4b5b052204385c08364d5946391e5d3351233c225633
    ]
  | 25 => #[
      0x11e5605090937192032573e5360283c13185c585d4d0b1f1a2c5456291e38013f594043411e485616112f3c4f450b2807205242583e3a250e490d0c151f5d,
      0x100244e5f596310323e1941201f333e01170a0b3b28255e0d114f5c562a3a315f40293f5b2f02032f1a450c034c5e3603454745061b295d024362632f211361,
      0x100005810141a38010216414e47003c07262d58474f4e454006462e06213022203c1015342b601755182f1740151d193861104e4a2d272d3b0264521f35115115,
      0x1000000291b2615072f580f190b1b310f2c201b40463c522d4c483f1860171f3f09542b2b4f603d13441f195137531024421152315d3a40642b0821173340110a50,
      0x1000000000d24323c03533c0b1c4f2b4a1a20172302560229641d12631615000d542c422537642149554155563e4d2e3a2343641031421b25270c1a264b2e4d223f07,
      0x1000000000014053a38062a1c5e084e11424112535f271221021229581f375921404d000d5a64573e165b0e4d3d3a0556432e2f2a624906480433103d3f35343a0e3920,
      0x10000000000000a040b09252b0d35325b2517191c244d1307605b2753540d52125f04464b2c2c61521b463d23560063584b3d224d4138454129624e011c133e2d3a30464c
    ]
  | 26 => #[
      0x15806175b2e1e192e2c5a1562625861535b4f4a30260e3a4f0317085450504f054d3f174342392d133e151e3122332f022609182628545432540856014135,
      0x1003240515b280a0a161504141a5338440d58394c552222324e4e3b2c6129412b3b1926181948642d3717625b612406360807522009183d1f3e292d5b3f0551,
      0x10000401f331c12212b0d07054a2e295c1d625e0f0e5600601a241d5f4c5d59281255564552005e12315416224f283c5c07545c0608321c01444d0b30181b2364,
      0x10000003f1d06173a39502926363f4c210702383f4127092f02380b2226225e6364122952291c5a34542e341c25212a4d23412d57075152510a1241084e263c5248,
      0x10000000031033e4e40110c45104641120f16265249600e2d24392e40212d0053134d1863233b4a4e0b5810213c4a42491736511b155a31303d303a394a2244293c3a,
      0x100000000005851575f21565e48232620522c3d1037055747320f505f582c1c631709644e5842285f32531a062906390616324828560d572264231929155d13311e1907,
      0x100000000000048631c31104e44301b043505280a450b4d4f480c4c3b26240b303e565408362635041a18041833193e2d3a626431185b27040c5c633c121d345a6431301e
    ]
  | 27 => #[
      0x13445143a174d4a51175c2e310f273e025612624e31250b5b0f180d31033b4b12411b275f614a401c1b2e1017051645632d56631829350230291917393006,
      0x1002a2f521039321e4f544e1f4f551650032825432e080f27092a3c224f610e58140a33485261222e3c0532450c1c085d4524261c43550b58282d58230e5723,
      0x100004a24125730503b1723471b51094b4e33202c4d051d454a01541701595b4a4e4f40140a470901423042413a31350a3715534c2c15525c08201b0637164d1a,
      0x10000001f13425e4e1a630a2a1721064661631e590f3d4a385b121340451907033c4761584637122244205349294254561b62310c6456614f0a17062241081d5b0b,
      0x10000000000450f00234a5e562f104951572158344b1e64204262542d2e0f13142c0b3f200d26404a0929183e2d0430632e19115f044f47454f0c36390457225e5b13,
      0x10000000000423c3557304d2a1e1c2263324328121702433c5318155c4950186239495929172b2953410b274003055a4a245225122e4b46611c0b4b2564002e3e550647,
      0x10000000000004c384818503e2f4406625a03320d12430320454328063b2558364c59333563513930534b0713100a3035323c09261324492c1240234403453e2822524d27
    ]
  | 28 => #[
      0x14b413a5b5a09330d1f4f323b192b4a45092f0752365923265f0c29261b14065d136325131651114f1f2718463f1a030521565e1d3f2c373a5f3d5e29165c,
      0x10007293315034358483333525e0e33380d47251636494f1743294d3c131e0f5057236250355f1e2b062124462e623838345c4b4b5449255a3c14380730184d,
      0x100002d07351849440c453910263a541f152117361e141b60102c3a035f1539021330511e63565d414a38465f614401112a4e5c420133201f0d1b243830374a2c,
      0x100000003220a09461429131a5633581c0f202d505b5b47335f374e59215f1c300202440f5b2e055e5209550202270a525a2b4a514c2a04503d610745570e344631,
      0x100000000490b4444051b095d5c055352065c4c27124c504447641e246158514f4d384d103631570b1922083905112f06515f6351411a1c070340172153020e013921,
      0x100000000002d142e05375d00611531464f635f0429403e056060450762132b225e333003491e3c28081a3139443d64010143270b1e37253b31331d20604c4a5e130145,
      0x1000000000000154f17554e25453f565b524e425447020a085f125615002e3760494b210e2e535f3258324f224e1f3b523903100062473517223f20463637465c2f095e0a
    ]
  | _ => #[]

private def localOpsRows : Array ℕ := #[
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2e2c2f2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2c2a2d292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3c3b3d3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b2829272a26262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3d3c3e3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230302f312e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292a282b272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000,
  0x3d3e3c3d3b3c3a3b393a3839373836373536343533343233313230312f302e272d2f2c2e2b2d2a2c292b282a272926262525242423232222212120201f1f1e1e1d1d1c1c1b1b1a1a19191818171716161515141413131212111110100f0f0e0e0d0d0c0c0b0b0a0a0909080807070606050504040303020201010000
]

private def localPickRows : Array ℕ := #[
  0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272e2f2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2c2d2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3c3d3b3a39383736353433323130272f2e2d2c2b292a262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403d3e3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x404040404040403e3d3c3b3a39383736353433323031272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2a2b29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x404040404040403e3d3c3b3a39383736353433323130272f2e2d2c2b2a29262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
]

private def block0 : Block where
  rowStart := 0
  rowCount := 78
  colStart := 0
  colCount := 70
  ops := 0x454a444943484247414640453f443e433d423c413b403a3f393e383d373c363b353a343933383237313530342f322e312d302c2f2b2e2a2d292c282b272a26292527242823262225212420231f221e211d201c1f1b1e1a1d191b181a171816171516141513141213111210110f100e0f0d0e0c0d0b0c0a0b090a080907010608050704060305020401030000
  pick := 0x4a494847464544434241403f3e3d3c3b3a39383735343231302f2e2d2c2b2a292728262524232221201f1e1d1b1a1817161514131211100f0e0d0c0b0a090108070605040300
  tags := 0xffffff4544434241403f3e3d3c3b3a3938373635343332ff3130ff2f2e2d2c2b2a292827262425232221201f1e1d1c1b1aff1918ff17161514131211100f0e0d0c0b0a0908060504030201ff0700

private def block1 : Block where
  rowStart := 78
  rowCount := 78
  colStart := 70
  colCount := 70
  ops := 0x454a444943484247414640453f443e433d423c413b403a3f393e383d373c363b353a343933383237313530342f322e312d302c2f2b2e2a2d292c282b272a26292528242723262225212420231f221e211d201c1f1b1e1a1d191b181a171816171516141513141213111210110f100e0f0d0e0c0d0b0c0a0b090a080907010608050704060305020401030000
  pick := 0x4a494847464544434241403f3e3d3c3b3a39383735343231302f2e2d2c2b2a292827262524232221201f1e1d1b1a1817161514131211100f0e0d0c0b0a090108070605040300
  tags := 0xffffff4544434241403f3e3d3c3b3a3938373635343332ff3130ff2f2e2d2c2b2a292827262524232221201f1e1d1c1b1aff1918ff17161514131211100f0e0d0c0b0a0908060504030201ff0700

private def block2 : Block where
  rowStart := 156
  rowCount := 78
  colStart := 140
  colCount := 63
  ops := 0x3e433d423c413b403a3f393e383d373c363b353a343933383237313530342f322e312d302c2f2b2e2a2d292c282b272a26292528242723252226212420231f221e211d201c1f1b1e1a1d191b181a171816171516141513141213111210110f100e0f0d0e0c0d0b0c0a0b090a080907010608050704060305020401030000
  pick := 0x434241403f3e3d3c3b3a39383735343231302f2e2d2c2b2a292827252624232221201f1e1d1b1a1817161514131211100f0e0d0c0b0a090108070605040300
  tags := 0xffffffffffffffffffff3e3d3c3b3a3938373635343332ff3130ff2f2e2d2c2b2a292827262524222321201f1e1d1c1b1aff1918ff17161514131211100f0e0d0c0b0a0908060504030201ff0700

private def cert : Cert 23 29 38 7 where
  px t := xRows[t]?.getD 0
  py t := yRows[t]?.getD 0
  pz t := zRows[t]?.getD 0
  free k := freeRows[k]?.getD 0
  basis k l := (basisRows k)[l]?.getD 0
  localOps k := localOpsRows[k]?.getD 0
  localPick k := localPickRows[k]?.getD 0
  blocks := [block0, block1, block2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def localVerified : Verified (cert.localChecked) 29 := by
  let p := Verified.start (cert.localChecked)
  iterate 29 let p := p.step (len := 1) (by decide +kernel)
  exact p

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked0 : cert.blockSupport block0 = true ∧ cert.blockDetects block0 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block0
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked1 : cert.blockSupport block1 = true ∧ cert.blockDetects block1 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block1
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem blockChecked2 : cert.blockSupport block2 = true ∧ cert.blockDetects block2 := by
  refine ⟨by decide +kernel, ?_⟩
  apply cert.detect_of_replay block2
  decide +kernel
private lemma coupledVerified : ∀ B ∈ cert.blocks, cert.blockSupport B = true ∧ cert.blockDetects B := by
  intro B h
  simp only [cert, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact blockChecked0
  · exact blockChecked1
  · exact blockChecked2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem covered : ∀ i : Fin 203, cert.blocks.any (fun B => B.covers i) = true := by
  decide +kernel

private theorem holds : ∃ x : Fin 38 → Fin 3 → K, ∃ y : Fin 38 → Fin 23 → K,
    ∃ z : Fin 38 → Fin 29 → K, ∀ H : Fin 3 → Fin 23 → Fin 29 → K,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) → H = 0 :=
  cert.checked (by decide) (by decide) localVerified coupledVerified covered

end Case23x29

end OMA.ThreeSlice101

open OMA.ThreeSlice101 in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro b n r h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Case24x37.holds
  · exact Case16x20.holds
  · exact Case23x33.holds
  · exact Case18x22.holds
  · exact Case24x33.holds
  · exact Case23x29.holds
