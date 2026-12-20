import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic

namespace Fredkin

noncomputable def centralRatio (a b : ℝ) : ℝ :=
  2-a*(a-1)/(b*(b+1))-b*(b-1)/(a*(a+1))

private noncomputable def ratioNum (C p : ℝ) : ℝ :=
  C^4-C^2-4*C^2*p+2*p^2+2*p

private noncomputable def ratioDen (C p : ℝ) : ℝ :=
  p*(p+C+1)

private theorem ratio_formula (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    centralRatio a b = 2-ratioNum (a+b) (a*b)/ratioDen (a+b) (a*b) := by
  unfold centralRatio ratioNum ratioDen
  have ha1 : a+1 ≠ 0 := by positivity
  have hb1 : b+1 ≠ 0 := by positivity
  have hd : a*b+a+b+1≠0 := by positivity
  field_simp [ha.ne',hb.ne',ha1,hb1,hd]
  ring

private theorem ratioNum_nonneg (a b : ℝ) (ha : 1≤a) (hb : 1≤b) :
    0≤ratioNum (a+b) (a*b) := by
  have he : ratioNum (a+b) (a*b)=a^2*(a^2-1)+b^2*(b^2-1) := by
    unfold ratioNum
    ring
  rw [he]
  apply add_nonneg
  · exact mul_nonneg (sq_nonneg _) (by nlinarith)
  · exact mul_nonneg (sq_nonneg _) (by nlinarith)

/-- Along a fixed sum a+b, the edge difference divided by its weight
strictly increases on the half interval a≤b. -/
theorem centralRatio_lt (a b c d : ℝ)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (hlt : a<c) (hcd : c≤d) (hs : a+b=c+d) :
    centralRatio a b < centralRatio c d := by
  let C := a+b
  let p := a*b
  let q := c*d
  have hp : 0<p := by dsimp [p]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  have hC : 2≤C := by dsimp [C]; linarith
  have hpq : p<q := by
    have h : 0<(c-a)*(d-a) :=
      mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (hlt.trans_le hcd))
    have he : q-p=(c-a)*(d-a) := by
      dsimp [p,q]
      linear_combination -a*hs
    linarith
  have hpp : 4*p≤C^2 := by
    dsimp [p,C]
    nlinarith only [sq_nonneg (a-b)]
  have hqq : 4*q≤C^2 := by
    dsimp [q,C]
    rw [hs]
    nlinarith only [sq_nonneg (c-d)]
  have hfactor : -4*C^2+2*(p+q)+2<0 := by
    nlinarith [sq_nonneg (C-2)]
  have hnDiff : ratioNum C q-ratioNum C p=
      (q-p)*(-4*C^2+2*(p+q)+2) := by
    unfold ratioNum
    ring
  have hnLt : ratioNum C q < ratioNum C p := by
    have h := mul_neg_of_pos_of_neg (sub_pos.mpr hpq) hfactor
    linarith only [hnDiff,h]
  have hnq : 0≤ratioNum C q := by
    rw [show C=c+d from hs]
    exact ratioNum_nonneg c d hc hd
  have hdP : 0<ratioDen C p := by unfold ratioDen; positivity
  have hdQ : 0<ratioDen C q := by unfold ratioDen; positivity
  have hdDiff : ratioDen C q-ratioDen C p=(q-p)*(q+p+C+1) := by
    unfold ratioDen
    ring
  have hdLt : ratioDen C p<ratioDen C q := by
    have h := mul_pos (sub_pos.mpr hpq) (show 0<q+p+C+1 by positivity)
    linarith only [hdDiff,h]
  have hr : ratioNum C q/ratioDen C q < ratioNum C p/ratioDen C p := by
    apply (div_lt_div_iff₀ hdQ hdP).2
    calc
      _ < ratioNum C p*ratioDen C p := mul_lt_mul_of_pos_right hnLt hdP
      _ ≤ _ := mul_le_mul_of_nonneg_left hdLt.le (hnq.trans hnLt.le)
  rw [ratio_formula a b (by linarith) (by linarith),
    ratio_formula c d (by linarith) (by linarith)]
  rw [←hs]
  change 2-ratioNum C p/ratioDen C p < 2-ratioNum C q/ratioDen C q
  linarith

theorem centralRatio_equal_pos (a : ℝ) (ha : 1≤a) :
    0<centralRatio a a := by
  have h : centralRatio a a=4/(a+1) := by
    unfold centralRatio
    field_simp [show a≠0 by positivity,show a+1≠0 by positivity]
    ring
  rw [h]
  positivity

theorem centralRatio_next_pos (a : ℝ) (ha : 1≤a) :
    0<centralRatio a (a+1) := by
  have h : centralRatio a (a+1)=1-a*(a-1)/((a+1)*(a+2)) := by
    unfold centralRatio
    field_simp [show a≠0 by positivity,show a+1≠0 by positivity,
      show a+1+1≠0 by positivity,show a+2≠0 by positivity]
    ring
  rw [h]
  have hh : a*(a-1)/((a+1)*(a+2))<1 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  linarith

end Fredkin
