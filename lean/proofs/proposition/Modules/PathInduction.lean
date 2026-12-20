import PathGenerate

open scoped BigOperators Matrix

namespace Fredkin

local instance (priority := 100) {K : Type*} [Field K] (N : ℕ) : LieRing (Matrix (Fin (N+1)) (Fin (N+1)) K) := LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {N : ℕ}

theorem pathEigen_formula (a : Fin N → K) (e : Fin N) :
    pathEigen a e = 2*(a e)^2 -
      (if e.val=0 then 0 else pathValue a (e.val-1)^2) -
      pathValue a (e.val+1)^2 := by
  simp only [pathEigen,pathDiag,Fin.val_succ,Fin.val_castSucc,
    Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,
    Nat.add_sub_cancel,pathValue_fin]
  ring

/-- Reflection implies equality of all weights with a given group label. -/
theorem pathGroup_value (a : Fin N → K)
    (ha : ∀ e : Fin N, a (pathReflect e) = a e) (i j : ℕ) :
    pathValue (pathGroupWeights a i) j =
      if j < N ∧ pathGroupNat N j = i then pathValue a i else 0 := by
  by_cases hj : j < N
  · let e : Fin N := ⟨j,hj⟩
    have hv : pathValue a j = a e := pathValue_fin a e
    have hv' : pathValue (pathGroupWeights a i) j =
        pathGroupWeights a i e := pathValue_fin _ e
    rw [hv']
    have hg : pathGroup e = pathGroupNat N j := rfl
    by_cases he : pathGroupNat N j = i
    · have he' : pathGroup e = i := hg.trans he
      simp only [hj,he,and_self,ite_true,pathGroupWeights,he']
      unfold pathGroupNat at he
      rw [Nat.min_def] at he
      split at he
      · rw [←he]
        exact hv.symm
      · have href : (pathReflect e).val = i := he
        rw [←href,pathValue_fin,ha]
    · have he' : pathGroup e ≠ i := by simpa only [hg] using he
      simp [pathGroupWeights,he',hj,he]
  · simp [pathValue,hj]

private theorem outer_left_iff (N i j : ℕ) (hj : j < N)
    (hi : i ≤ pathCenter N) (hg : pathGroupNat N j < i) :
    (j≠0 ∧ (j-1 < N ∧ pathGroupNat N (j-1)=i)) ↔
      N-1-j < j ∧ pathGroupNat N j+1=i := by
  unfold pathGroupNat pathCenter at *
  simp only [Nat.min_def] at *
  split_ifs at * <;> omega

private theorem outer_right_iff (N i j : ℕ) (hj : j < N)
    (hi : i ≤ pathCenter N) (hg : pathGroupNat N j < i) :
    (j+1 < N ∧ pathGroupNat N (j+1)=i) ↔
      j ≤ N-1-j ∧ pathGroupNat N j+1=i := by
  unfold pathGroupNat pathCenter at *
  simp only [Nat.min_def] at *
  split_ifs at * <;> omega

/-- On the outer edges, the commutator of one group sees exactly its
immediately outward neighboring group, with coefficient minus its square. -/
theorem pathEigen_group_outer (a : Fin N → K)
    (ha : ∀ e : Fin N, a (pathReflect e) = a e)
    (i : ℕ) (hi : i ≤ pathCenter N) (e : Fin N) (hg : pathGroup e < i) :
    pathEigen (pathGroupWeights a i) e =
      if pathGroup e+1=i then -(pathValue a i)^2 else 0 := by
  rw [pathEigen_formula]
  have hne : pathGroup e ≠ i := ne_of_lt hg
  simp only [pathGroupWeights,hne,ite_false,zero_pow (by decide : 2 ≠ 0),mul_zero]
  rw [pathGroup_value a ha, pathGroup_value a ha]
  have hl : (if e.val=0 then 0 else
      (if e.val-1 < N ∧ pathGroupNat N (e.val-1)=i then pathValue a i else 0)^2) =
      if e.val≠0 ∧ (e.val-1 < N ∧ pathGroupNat N (e.val-1)=i)
        then (pathValue a i)^2 else 0 := by
    split_ifs <;> simp_all
  have hr : (if e.val+1 < N ∧ pathGroupNat N (e.val+1)=i
      then pathValue a i else 0)^2 =
      if e.val+1 < N ∧ pathGroupNat N (e.val+1)=i
        then (pathValue a i)^2 else 0 := by split_ifs <;> simp
  rw [hl,hr]
  simp only [outer_left_iff N i e.val e.isLt hi hg,
    outer_right_iff N i e.val e.isLt hi hg]
  change 0 - (if N-1-e.val < e.val ∧ pathGroup e+1=i then (pathValue a i)^2 else 0) -
    (if e.val ≤ N-1-e.val ∧ pathGroup e+1=i then (pathValue a i)^2 else 0) = _
  by_cases hhalf : e.val ≤ N-1-e.val
  · have hh : ¬N-1-e.val < e.val := not_lt.mpr hhalf
    by_cases h : pathGroup e+1=i <;> simp [hhalf,hh,h]
  · have hh : N-1-e.val < e.val := lt_of_not_ge hhalf
    by_cases h : pathGroup e+1=i <;> simp [hhalf,hh,h]

def pathOuterWeights (a : Fin N → K) (i : ℕ) : Fin N → K :=
  fun e => if pathGroup e < i then a e else 0

def pathOuterRaise (a : Fin N → K) (i : ℕ) : PathMatrix K N :=
  pathRaise (pathOuterWeights a i)

def pathOuterLower (a : Fin N → K) (i : ℕ) : PathMatrix K N :=
  pathLower (pathOuterWeights a i)

private theorem outer_coeff (a : Fin N → K)
    (ha : ∀ e : Fin N, a (pathReflect e) = a e)
    (i : ℕ) (hi : i ≤ pathCenter N) (hi0 : 0 < i) :
    (fun e => pathEigen (pathGroupWeights a i) e * pathOuterWeights a i e) =
    (-(pathValue a i)^2) • pathGroupWeights a (i-1) := by
  funext e
  by_cases hg : pathGroup e < i
  · rw [pathEigen_group_outer a ha i hi e hg]
    have hiff : pathGroup e+1=i ↔ pathGroup e=i-1 := by omega
    by_cases h : pathGroup e=i-1
    · simp [pathOuterWeights,pathGroupWeights,h,hi0,Nat.sub_add_cancel (by omega : 1 ≤ i)]
    · have hh : ¬pathGroup e+1=i := fun he => h (hiff.mp he)
      simp [pathOuterWeights,hg,pathGroupWeights,h,hh]
  · have hh : pathGroup e ≠ i-1 := by omega
    simp [pathOuterWeights,hg,pathGroupWeights,hh]

theorem path_outward_raise (a : Fin N → K)
    (ha : ∀ e : Fin N, a (pathReflect e) = a e)
    (i : ℕ) (hi : i ≤ pathCenter N) (hi0 : 0 < i) :
    ⁅pathGroupH a i,pathOuterRaise a i⁆ =
      (-(pathValue a i)^2) • pathGroupRaise a (i-1) := by
  unfold pathGroupH pathOuterRaise pathGroupRaise
  rw [path_lie_diag_raise]
  change pathRaise (fun e => pathEigen (pathGroupWeights a i) e * pathOuterWeights a i e) = _
  rw [outer_coeff a ha i hi hi0]
  exact pathRaiseLinear.map_smul _ _

theorem path_outward_lower (a : Fin N → K)
    (ha : ∀ e : Fin N, a (pathReflect e) = a e)
    (i : ℕ) (hi : i ≤ pathCenter N) (hi0 : 0 < i) :
    ⁅pathGroupH a i,pathOuterLower a i⁆ =
      (pathValue a i)^2 • pathGroupLower a (i-1) := by
  unfold pathGroupH pathOuterLower pathGroupLower
  rw [path_lie_diag_lower]
  have h : (fun e : Fin N => (pathDiag (pathGroupWeights a i) e.castSucc -
      pathDiag (pathGroupWeights a i) e.succ) * pathOuterWeights a i e) =
        (pathValue a i)^2 • pathGroupWeights a (i-1) := by
    have h0 := congrArg (fun f : Fin N → K => -f) (outer_coeff a ha i hi hi0)
    funext e
    have hh := congrFun h0 e
    simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at hh
    simp only [Pi.smul_apply,smul_eq_mul]
    unfold pathEigen at hh
    linear_combination hh
  rw [h]
  exact pathLowerLinear.map_smul _ _

private theorem outer_start (a : Fin N → K) :
    pathOuterWeights a (pathCenter N) = a - pathGroupWeights a (pathCenter N) := by
  funext e
  have hle := pathGroup_le_center e
  by_cases he : pathGroup e = pathCenter N
  · simp [pathOuterWeights,pathGroupWeights,he]
  · have hlt := lt_of_le_of_ne hle he
    simp [pathOuterWeights,pathGroupWeights,he,hlt]

private theorem outer_step (a : Fin N → K) (i : ℕ) (hi : 0 < i) :
    pathOuterWeights a (i-1) = pathOuterWeights a i - pathGroupWeights a (i-1) := by
  funext e
  by_cases he : pathGroup e = i-1
  · have hlt : pathGroup e < i := by omega
    simp [pathOuterWeights,pathGroupWeights,he,hi]
  · by_cases hl : pathGroup e < i
    · have hl' : pathGroup e < i-1 := by omega
      simp [pathOuterWeights,pathGroupWeights,he,hl,hl']
    · have hl' : ¬ pathGroup e < i-1 := by omega
      simp [pathOuterWeights,pathGroupWeights,he,hl,hl']

theorem pathOuterRaise_start (a : Fin N → K) :
    pathOuterRaise a (pathCenter N) = pathRaise a - pathGroupRaise a (pathCenter N) := by
  unfold pathOuterRaise pathGroupRaise
  rw [outer_start]
  exact (pathRaiseLinear (K:=K) (N:=N)).map_sub _ _

theorem pathOuterLower_start (a : Fin N → K) :
    pathOuterLower a (pathCenter N) = pathLower a - pathGroupLower a (pathCenter N) := by
  unfold pathOuterLower pathGroupLower
  rw [outer_start]
  exact (pathLowerLinear (K:=K) (N:=N)).map_sub _ _

theorem pathOuterRaise_step (a : Fin N → K) (i : ℕ) (hi : 0 < i) :
    pathOuterRaise a (i-1) = pathOuterRaise a i - pathGroupRaise a (i-1) := by
  unfold pathOuterRaise pathGroupRaise
  rw [outer_step a i hi]
  exact (pathRaiseLinear (K:=K) (N:=N)).map_sub _ _

theorem pathOuterLower_step (a : Fin N → K) (i : ℕ) (hi : 0 < i) :
    pathOuterLower a (i-1) = pathOuterLower a i - pathGroupLower a (i-1) := by
  unfold pathOuterLower pathGroupLower
  rw [outer_step a i hi]
  exact (pathLowerLinear (K:=K) (N:=N)).map_sub _ _

/-- Generate each reflected edge group from the central group
and the two full path matrices. -/
theorem pathGroups_of_central
    (S : LieSubalgebra K (PathMatrix K N)) (a : Fin N → K)
    (ha : ∀ e : Fin N, a (pathReflect e) = a e)
    (hne : ∀ e : Fin N, a e ≠ 0)
    (hE : pathRaise a ∈ S) (hF : pathLower a ∈ S)
    (hEc : pathGroupRaise a (pathCenter N) ∈ S)
    (hFc : pathGroupLower a (pathCenter N) ∈ S) :
    ∀ i : ℕ, i ≤ pathCenter N →
      pathGroupRaise a i ∈ S ∧ pathGroupLower a i ∈ S ∧ pathGroupH a i ∈ S := by
  let c := pathCenter N
  let Good := fun i : ℕ => pathGroupRaise a i ∈ S ∧ pathGroupLower a i ∈ S ∧
    pathOuterRaise a i ∈ S ∧ pathOuterLower a i ∈ S
  have hc : Good c := by
    refine ⟨hEc,hFc,?_,?_⟩
    · rw [pathOuterRaise_start]
      exact S.sub_mem hE hEc
    · rw [pathOuterLower_start]
      exact S.sub_mem hF hFc
  have hstep : ∀ i : ℕ, i ≤ c → 0 < i → Good i → Good (i-1) := by
    intro i hi hi0 hg
    obtain ⟨he,hf,hoe,hof⟩ := hg
    have hH : pathGroupH a i ∈ S := by
      rw [←pathGroup_commutator]
      exact S.lie_mem he hf
    have hiN : i < N := by
      dsimp [c,pathCenter] at hi
      omega
    have hv : pathValue a i ≠ 0 := by
      let e : Fin N := ⟨i,hiN⟩
      exact (pathValue_fin a e).trans_ne (hne e)
    have hvalue : (pathValue a i)^2 ≠ 0 := pow_ne_zero _ hv
    have hr := S.lie_mem hH hoe
    rw [path_outward_raise a ha i hi hi0] at hr
    have hr' := S.smul_mem (-(pathValue a i)^2)⁻¹ hr
    rw [smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr hvalue),one_smul] at hr'
    have hl := S.lie_mem hH hof
    rw [path_outward_lower a ha i hi hi0] at hl
    have hl' := S.smul_mem ((pathValue a i)^2)⁻¹ hl
    rw [smul_smul,inv_mul_cancel₀ hvalue,one_smul] at hl'
    refine ⟨hr',hl',?_,?_⟩
    · rw [pathOuterRaise_step a i hi0]
      exact S.sub_mem hoe hr'
    · rw [pathOuterLower_step a i hi0]
      exact S.sub_mem hof hl'
  have hrec : ∀ r : ℕ, r ≤ c → Good (c-r) := by
    intro r
    induction r with
    | zero => intro _; simpa using hc
    | succ r ih =>
      intro hr
      have hh := hstep (c-r) (by omega) (by omega) (ih (by omega))
      have hsub : c-(r+1)=c-r-1 := by omega
      simpa only [Nat.succ_eq_add_one,hsub] using hh
  intro i hi
  have hh := hrec (c-i) (by omega)
  have hi' : i ≤ c := hi
  rw [show c-(c-i)=i by omega] at hh
  obtain ⟨he,hf,_,_⟩ := hh
  refine ⟨he,hf,?_⟩
  rw [←pathGroup_commutator]
  exact S.lie_mem he hf

/-- The full reflected weighted path generation theorem. The only spectral
input is uniqueness of the central adjoint eigenvalue among the edge groups. -/
theorem pathGroups_mem
    (S : LieSubalgebra K (PathMatrix K N)) (a : Fin N → K) (c : K)
    (ha : ∀ e : Fin N, a (pathReflect e) = a e)
    (hne : ∀ e : Fin N, a e ≠ 0)
    (hE : pathRaise a ∈ S) (hF : pathLower a ∈ S)
    (hcentral : ∀ e : Fin N, pathEigen a e = c ↔ pathGroup e = pathCenter N) :
    ∀ i : ℕ, i ≤ pathCenter N →
      pathGroupRaise a i ∈ S ∧ pathGroupLower a i ∈ S ∧ pathGroupH a i ∈ S := by
  obtain ⟨he,hf⟩ := pathCentral_mem S a c hE hF hcentral
  exact pathGroups_of_central S a ha hne hE hF he hf


end Fredkin
