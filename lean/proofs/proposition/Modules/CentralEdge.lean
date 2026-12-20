import CentralRatio

namespace Fredkin

noncomputable def centralEdgeWeight (N i : ℕ) : ℝ :=
  (N.choose i:ℝ)*(N.choose (i+1):ℝ)

noncomputable def centralEdgePrev (N i : ℕ) : ℝ :=
  if i=0 then 0 else centralEdgeWeight N (i-1)

noncomputable def centralEdgeDiff (N i : ℕ) : ℝ :=
  2*centralEdgeWeight N i-centralEdgePrev N i-centralEdgeWeight N (i+1)

theorem centralEdgeWeight_pos (N i : ℕ) (hi : i<N) :
    0<centralEdgeWeight N i := by
  unfold centralEdgeWeight
  exact mul_pos (by exact_mod_cast Nat.choose_pos (by omega : i≤N))
    (by exact_mod_cast Nat.choose_pos (by omega : i+1≤N))

theorem centralEdgeWeight_end (N : ℕ) : centralEdgeWeight N N=0 := by
  simp [centralEdgeWeight,Nat.choose_succ_self]

private theorem choose_step_real (N i : ℕ) (hi : i≤N) :
    (N.choose (i+1):ℝ)*((i:ℝ)+1) =
      (N.choose i:ℝ)*((N:ℝ)-(i:ℝ)) := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq N i)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi] using h

private theorem next_weight_mul (N i : ℕ) (hi : i<N) :
    centralEdgeWeight N (i+1)*(((i:ℝ)+1)*((i:ℝ)+2)) =
      centralEdgeWeight N i*(((N:ℝ)-(i:ℝ))*((N:ℝ)-(i:ℝ)-1)) := by
  have h1 := choose_step_real N i (by omega)
  have h2 := choose_step_real N (i+1) (by omega)
  push_cast at h2
  have h2' : (N.choose (i+1+1):ℝ)*((i:ℝ)+2) =
      (N.choose (i+1):ℝ)*((N:ℝ)-(i:ℝ)-1) := by
    convert h2 using 1 <;> ring
  unfold centralEdgeWeight
  calc
    _ = ((N.choose (i+1):ℝ)*((i:ℝ)+1)) *
        ((N.choose (i+1+1):ℝ)*((i:ℝ)+2)) := by ring
    _ = _ := by rw [h1,h2']; ring

theorem centralEdgeWeight_next (N i : ℕ) (hi : i<N) :
    centralEdgeWeight N (i+1) = centralEdgeWeight N i *
      (((N:ℝ)-(i:ℝ))*((N:ℝ)-(i:ℝ)-1)/(((i:ℝ)+1)*((i:ℝ)+2))) := by
  rw [← mul_div_assoc]
  exact (eq_div_iff (by positivity)).2 (next_weight_mul N i hi)

theorem centralEdgePrev_formula (N i : ℕ) (hi : i<N) :
    centralEdgePrev N i = centralEdgeWeight N i *
      (((i:ℝ)+1)*(i:ℝ)/(((N:ℝ)-(i:ℝ))*((N:ℝ)-(i:ℝ)+1))) := by
  by_cases hz : i=0
  · subst i
    simp [centralEdgePrev]
  · have hstep := next_weight_mul N (i-1) (by omega)
    have hi' : i-1+1=i := by omega
    have hi1 : 1 ≤ i := by omega
    rw [hi',Nat.cast_sub hi1,Nat.cast_one] at hstep
    have hden : 0<((N:ℝ)-(i:ℝ))*((N:ℝ)-(i:ℝ)+1) := by
      have hni : (i:ℝ)<N := by exact_mod_cast hi
      positivity
    simp only [centralEdgePrev,hz,ite_false]
    rw [←mul_div_assoc]
    apply (eq_div_iff hden.ne').2
    convert hstep.symm using 1 <;> ring

theorem centralEdgeDiff_formula (N i : ℕ) (hi : i<N) :
    centralEdgeDiff N i=centralEdgeWeight N i *
      centralRatio ((i:ℝ)+1) ((N:ℝ)-(i:ℝ)) := by
  rw [centralEdgeDiff,centralEdgePrev_formula N i hi,centralEdgeWeight_next N i hi]
  unfold centralRatio
  ring

theorem centralEdgeWeight_reflect (N i : ℕ) (hi : i<N) :
    centralEdgeWeight N (N-1-i)=centralEdgeWeight N i := by
  have h1 : N-1-i=N-(i+1) := by omega
  have h2 : N-1-i+1=N-i := by omega
  unfold centralEdgeWeight
  rw [h1,show N-(i+1)+1=N-i from by omega,
    Nat.choose_symm (by omega : i+1≤N),Nat.choose_symm hi.le]
  ring

private theorem centralEdgePrev_reflect (N i : ℕ) (hi : i<N) :
    centralEdgePrev N i=centralEdgeWeight N (N-1-i+1) := by
  by_cases hz : i=0
  · subst i
    rw [show N-1-0+1=N from by omega,centralEdgeWeight_end]
    simp [centralEdgePrev]
  · simp only [centralEdgePrev,hz,ite_false]
    rw [show N-1-i+1=N-1-(i-1) from by omega]
    exact (centralEdgeWeight_reflect N (i-1) (by omega)).symm

theorem centralEdgeDiff_reflect (N i : ℕ) (hi : i<N) :
    centralEdgeDiff N (N-1-i)=centralEdgeDiff N i := by
  have hj : N-1-i<N := by omega
  have hprev := centralEdgePrev_reflect N i hi
  have hnext := centralEdgePrev_reflect N (N-1-i) hj
  rw [show N-1-(N-1-i)+1=i+1 from by omega] at hnext
  unfold centralEdgeDiff
  rw [centralEdgeWeight_reflect N i hi,hnext,←hprev]
  ring

private theorem weight_step_before_center (N i : ℕ)
    (hN : 1≤N) (hi : i<(N-1)/2) :
    centralEdgeWeight N i < centralEdgeWeight N (i+1) := by
  have hiN : i<N := by omega
  have hr : (2:ℕ)*i+3≤N := by omega
  have hr' : (2:ℝ)*(i:ℝ)+3≤N := by exact_mod_cast hr
  have hf : 0<(N:ℝ)-2*(i:ℝ)-2 := by linarith
  have hprod := mul_pos hf (show 0<(N:ℝ)+1 by positivity)
  have hratio : 1<(((N:ℝ)-(i:ℝ))*((N:ℝ)-(i:ℝ)-1)/(((i:ℝ)+1)*((i:ℝ)+2))) := by
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith only [hprod]
  rw [centralEdgeWeight_next N i hiN]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hratio (centralEdgeWeight_pos N i hiN)

theorem centralEdgeWeight_le_center (N i : ℕ) (hN : 1≤N)
    (hi : i≤(N-1)/2) :
    centralEdgeWeight N i ≤ centralEdgeWeight N ((N-1)/2) := by
  have h : ∀ j, i≤j → j≤(N-1)/2 → centralEdgeWeight N i≤centralEdgeWeight N j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ j hj ih =>
      intro hjc
      exact (ih (by omega)).trans (weight_step_before_center N j hN (by omega)).le
  exact h _ hi le_rfl

private theorem central_ratio_pos_at_center (N : ℕ) (hN : 1≤N) :
    0<centralRatio ((((N-1)/2:ℕ):ℝ)+1) ((N:ℝ)-(((N-1)/2:ℕ):ℝ)) := by
  let c := (N-1)/2
  have ha : (1:ℝ)≤(c:ℝ)+1 := by linarith [show 0 ≤ (c:ℝ) by positivity]
  have h : N=2*c+1 ∨ N=2*c+2 := by dsimp [c]; omega
  rcases h with h|h
  · have h' : (N:ℝ)=2*(c:ℝ)+1 := by exact_mod_cast h
    have he : (N:ℝ)-(c:ℝ)=(c:ℝ)+1 := by linarith
    change 0<centralRatio ((c:ℝ)+1) ((N:ℝ)-(c:ℝ))
    rw [he]
    exact centralRatio_equal_pos _ ha
  · have h' : (N:ℝ)=2*(c:ℝ)+2 := by exact_mod_cast h
    have he : (N:ℝ)-(c:ℝ)=((c:ℝ)+1)+1 := by linarith
    change 0<centralRatio ((c:ℝ)+1) ((N:ℝ)-(c:ℝ))
    rw [he]
    exact centralRatio_next_pos _ ha

theorem centralEdgeDiff_pos_center (N : ℕ) (hN : 1≤N) :
    0<centralEdgeDiff N ((N-1)/2) := by
  rw [centralEdgeDiff_formula N _ (by omega)]
  exact mul_pos (centralEdgeWeight_pos N _ (by omega)) (central_ratio_pos_at_center N hN)

theorem centralEdgeDiff_before_center_lt (N i : ℕ) (hN : 1≤N)
    (hi : i<(N-1)/2) :
    centralEdgeDiff N i<centralEdgeDiff N ((N-1)/2) := by
  let c := (N-1)/2
  have hiN : i<N := by omega
  have hcN : c<N := by dsimp [c]; omega
  have hic : i<c := hi
  have hiN' : (i:ℝ)+1≤N := by exact_mod_cast (by omega : i+1≤N)
  have hcN' : (c:ℝ)+1≤N := by exact_mod_cast (by omega : c+1≤N)
  have hcHalf : 2*c+1≤N := by dsimp [c]; omega
  have hcHalf' : (2:ℝ)*(c:ℝ)+1≤N := by exact_mod_cast hcHalf
  have hlt : (i:ℝ)+1<(c:ℝ)+1 := by exact_mod_cast (Nat.succ_lt_succ hic)
  have hratio := centralRatio_lt ((i:ℝ)+1) ((N:ℝ)-(i:ℝ))
    ((c:ℝ)+1) ((N:ℝ)-(c:ℝ))
    (by linarith [show 0 ≤ (i:ℝ) by positivity]) (by linarith)
    (by linarith [show 0 ≤ (c:ℝ) by positivity]) (by linarith) hlt
    (by linarith) (by ring)
  have hcRatio : 0<centralRatio ((c:ℝ)+1) ((N:ℝ)-(c:ℝ)) :=
    central_ratio_pos_at_center N hN
  rw [centralEdgeDiff_formula N i hiN,centralEdgeDiff_formula N c hcN]
  calc
    _ < centralEdgeWeight N i * centralRatio ((c:ℝ)+1) ((N:ℝ)-(c:ℝ)) :=
      mul_lt_mul_of_pos_left hratio (centralEdgeWeight_pos N i hiN)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (centralEdgeWeight_le_center N i hN (by omega)) hcRatio.le

/-- The central edge and its reflection are the only maxima. -/
theorem centralEdgeDiff_noncentral_lt (N i : ℕ) (hN : 1≤N) (hi : i<N)
    (hcenter : i≠(N-1)/2) (hreflect : N-1-i≠(N-1)/2) :
    centralEdgeDiff N i<centralEdgeDiff N ((N-1)/2) := by
  by_cases h : i<(N-1)/2
  · exact centralEdgeDiff_before_center_lt N i hN h
  · rw [← centralEdgeDiff_reflect N i hi]
    exact centralEdgeDiff_before_center_lt N (N-1-i) hN (by omega)

end Fredkin
