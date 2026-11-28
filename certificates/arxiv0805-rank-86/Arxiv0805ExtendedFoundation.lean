import Arxiv0805Extended00
import Arxiv0805ExtendedV00
import Arxiv0805ExtendedV01
import Arxiv0805ExtendedV02
import Arxiv0805ExtendedV03
import Arxiv0805ExtendedV04
import Arxiv0805ExtendedV05
import Arxiv0805ExtendedV06
import Arxiv0805ExtendedV07
import Arxiv0805ExtendedV08
import Arxiv0805ExtendedV09
import Arxiv0805ExtendedV10
import Arxiv0805ExtendedV11
import Arxiv0805ExtendedV12
import Arxiv0805ExtendedV13
import Arxiv0805ExtendedV14
import Arxiv0805ExtendedR00
import Arxiv0805ExtendedR01
import Arxiv0805ExtendedR02
import Arxiv0805ExtendedR03
import Arxiv0805ExtendedR04
import Arxiv0805ExtendedR05
import Arxiv0805ExtendedR06
import Arxiv0805ExtendedR07
import Arxiv0805ExtendedR08
import Arxiv0805ExtendedR09
import Arxiv0805ExtendedR10

namespace RankCertificate
theorem allBelow_of_forall {f : ℕ → Bool} {n : ℕ} (h : ∀ i<n, f i = true) :
    allBelow f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true]
    exact ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

theorem vChecked : allBelow (fun k => allBelow (checkV k) 141) 75 = true := by
  apply allBelow_of_forall
  intro k hk
  let a := k / 5
  let b := k % 5
  have ha : a < 15 := by omega
  have hb : b < 5 := by omega
  have he : k = 5*a+b := by omega
  rw [he]
  generalize a = q at *
  interval_cases q
  · exact allBelow_spec vCut0 b hb
  · exact allBelow_spec vCut1 b hb
  · exact allBelow_spec vCut2 b hb
  · exact allBelow_spec vCut3 b hb
  · exact allBelow_spec vCut4 b hb
  · exact allBelow_spec vCut5 b hb
  · exact allBelow_spec vCut6 b hb
  · exact allBelow_spec vCut7 b hb
  · exact allBelow_spec vCut8 b hb
  · exact allBelow_spec vCut9 b hb
  · exact allBelow_spec vCut10 b hb
  · exact allBelow_spec vCut11 b hb
  · exact allBelow_spec vCut12 b hb
  · exact allBelow_spec vCut13 b hb
  · exact allBelow_spec vCut14 b hb

theorem residualWordsChecked : allBelow (fun r => decide (jointWord r = residualWords r)) 550 = true := by
  apply allBelow_of_forall
  intro k hk
  let a := k / 50
  let b := k % 50
  have ha : a < 11 := by omega
  have hb : b < 50 := by omega
  have he : k = 50*a+b := by omega
  rw [he]
  generalize a = q at *
  interval_cases q
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut0 b hb)).trans
      (fastResidualWords_eq (0+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut1 b hb)).trans
      (fastResidualWords_eq (50+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut2 b hb)).trans
      (fastResidualWords_eq (100+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut3 b hb)).trans
      (fastResidualWords_eq (150+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut4 b hb)).trans
      (fastResidualWords_eq (200+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut5 b hb)).trans
      (fastResidualWords_eq (250+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut6 b hb)).trans
      (fastResidualWords_eq (300+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut7 b hb)).trans
      (fastResidualWords_eq (350+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut8 b hb)).trans
      (fastResidualWords_eq (400+b)))
  · exact decide_eq_true_eq.mpr ((of_decide_eq_true (allBelow_spec rCut9 b hb)).trans
      (fastResidualWords_eq (450+b)))
  · exact allBelow_spec rCut10 b hb
end RankCertificate
