import PathGenerate

open scoped BigOperators Matrix

namespace Fredkin

variable {K : Type*} [Field K] {N : ℕ}

/-- The index of a reflected edge group. -/
def pathGroupIndex (i : Fin N) : Fin ((N+1)/2) :=
  ⟨pathGroup i,by
    have h := pathGroup_le_center i
    unfold pathCenter at h
    have hi := i.isLt
    omega⟩

def pathGroupRep (_hN : 1≤N) (j : Fin ((N+1)/2)) : Fin N :=
  ⟨j.val,by have h := j.isLt; omega⟩

@[simp] theorem pathGroupIndex_reflect (i : Fin N) :
    pathGroupIndex (pathReflect i)=pathGroupIndex i := by
  apply Fin.ext
  exact pathGroup_reflect i

private theorem pathGroupRep_at_half (hN : 1≤N) (i : Fin N)
    (hi : i.val≤pathCenter N) :
    pathGroupRep hN (pathGroupIndex i)=i := by
  apply Fin.ext
  exact pathGroup_of_half i hi

/-- Weighted edge flux for a choice of coefficients on reflected groups. -/
def groupFlux (a : Fin N → K) (c : Fin ((N+1)/2) → K) : Fin N → K :=
  fun i => c (pathGroupIndex i)*a i^2

def fluxIncoming (f : Fin N → K) (k : Fin (N+1)) : K :=
  if k.val=0 then 0 else pathValue f (k.val-1)

def fluxDiag (f : Fin N → K) (k : Fin (N+1)) : K :=
  fluxIncoming f k-pathValue f k.val

private theorem groupFlux_value (a : Fin N → K) (c : Fin ((N+1)/2) → K) (k : ℕ) :
    (∑ j : Fin ((N+1)/2),c j*pathValue (pathGroupWeights a j.val) k^2)=
      pathValue (groupFlux a c) k := by
  classical
  by_cases hk : k<N
  · let i : Fin N := ⟨k,hk⟩
    have he : ∀ j : Fin ((N+1)/2),
        pathGroup i=j.val ↔ pathGroupIndex i=j := by
      intro j
      change (pathGroupIndex i).val=j.val ↔ pathGroupIndex i=j
      exact Fin.ext_iff.symm
    change (∑ j : Fin ((N+1)/2),c j*pathValue (pathGroupWeights a j.val) i.val^2)=
      pathValue (groupFlux a c) i.val
    simp only [pathValue_fin,pathGroupWeights,groupFlux]
    rw [Finset.sum_eq_single (pathGroupIndex i)]
    · simp [pathGroupIndex]
    · intro j _ hj
      have hn : ¬pathGroup i=j.val := fun h => hj ((he j).mp h).symm
      simp [hn]
    · simp
  · simp [pathValue_out _ (Nat.le_of_not_gt hk)]

/-- The matrix sum of weighted reflected commutators is the path
divergence of the group flux. -/
theorem pathGroupH_sum (a : Fin N → K) (c : Fin ((N+1)/2) → K) :
    (∑ j : Fin ((N+1)/2),c j • pathGroupH a j.val)=
      Matrix.diagonal (fluxDiag (groupFlux a c)) := by
  classical
  ext k l
  by_cases h : k=l
  · subst l
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pathGroupH,
      Matrix.diagonal_apply_eq,pathDiag,mul_sub,Finset.sum_sub_distrib,
      fluxDiag,fluxIncoming]
    rw [groupFlux_value]
    by_cases hk : k.val=0
    · simp [hk]
    · simp only [hk,ite_false]
      rw [groupFlux_value]
  · simp [Matrix.sum_apply,Matrix.smul_apply,pathGroupH,h]

/-- Reflection of a vertex of the path. -/
def vertexReflect (k : Fin (N+1)) : Fin (N+1) :=
  ⟨N-k.val,by omega⟩

@[simp] theorem vertexReflect_involutive (k : Fin (N+1)) :
    vertexReflect (vertexReflect k)=k := by
  apply Fin.ext
  change N-(N-k.val)=k.val
  have hk := k.isLt
  omega

private theorem flux_incoming_reflect (f : Fin N → K)
    (hf : ∀ i,f (pathReflect i)=f i) (k : Fin (N+1)) :
    fluxIncoming f (vertexReflect k)=pathValue f k.val := by
  by_cases hk : k.val=N
  · simp [fluxIncoming,vertexReflect,hk,pathValue]
  · have hk' : k.val<N := by omega
    let i : Fin N := ⟨k.val,hk'⟩
    have hr : (vertexReflect k).val≠0 := by dsimp [vertexReflect]; omega
    simp only [fluxIncoming,hr,ite_false]
    have he : (vertexReflect k).val-1=(pathReflect i).val := by
      dsimp [vertexReflect,pathReflect,i]
      omega
    rw [he,pathValue_fin,hf]
    exact (pathValue_fin f i).symm

theorem fluxDiag_reflect (f : Fin N → K)
    (hf : ∀ i,f (pathReflect i)=f i) (k : Fin (N+1)) :
    fluxDiag f (vertexReflect k)=-fluxDiag f k := by
  have hr := flux_incoming_reflect f hf (vertexReflect k)
  rw [vertexReflect_involutive] at hr
  unfold fluxDiag
  rw [flux_incoming_reflect f hf,← hr]
  ring

/-- Prefix coordinate of a diagonal function on the lower half of the path. -/
def lowerPrefix (d : Fin (N+1) → K) (k : ℕ) : K :=
  -(∑ j∈Finset.range (k+1),pathValue d j)

noncomputable def reflectedDiagCoeff (hN : 1≤N) (a : Fin N → K)
    (d : Fin (N+1) → K) (j : Fin ((N+1)/2)) : K :=
  lowerPrefix d j.val/(a (pathGroupRep hN j))^2

private theorem flux_prefix_at_half (hN : 1≤N) (a : Fin N → K)
    (ha : ∀ i,a i≠0) (d : Fin (N+1) → K) (k : ℕ)
    (hk : k≤pathCenter N) :
    pathValue (groupFlux a (reflectedDiagCoeff hN a d)) k=lowerPrefix d k := by
  have hkN : k<N := by unfold pathCenter at hk; omega
  let i : Fin N := ⟨k,hkN⟩
  change pathValue (groupFlux a (reflectedDiagCoeff hN a d)) i.val=lowerPrefix d i.val
  rw [pathValue_fin]
  unfold groupFlux reflectedDiagCoeff
  rw [pathGroupRep_at_half hN i hk]
  have hindex : (pathGroupIndex i).val=i.val := pathGroup_of_half i hk
  rw [hindex]
  field_simp [ha i]

private theorem fluxDiag_prefix_at_half (hN : 1≤N) (a : Fin N → K)
    (ha : ∀ i,a i≠0) (d : Fin (N+1) → K) (k : Fin (N+1))
    (hk : k.val≤pathCenter N) :
    fluxDiag (groupFlux a (reflectedDiagCoeff hN a d)) k=d k := by
  unfold fluxDiag fluxIncoming
  rw [flux_prefix_at_half hN a ha d k.val hk]
  by_cases hk0 : k.val=0
  · simp only [hk0,ite_true,lowerPrefix,Finset.range_one,Finset.sum_singleton,sub_neg_eq_add,zero_add]
    have he : k=⟨0,by omega⟩ := Fin.ext hk0
    rw [he]
    exact pathValue_fin d (⟨0,by omega⟩ : Fin (N+1))
  · simp only [hk0,ite_false]
    rw [flux_prefix_at_half hN a ha d (k.val-1) (by omega)]
    unfold lowerPrefix
    rw [show k.val-1+1=k.val from by omega,Finset.sum_range_succ]
    rw [pathValue_fin d k]
    ring

/-- Exact spanning of the reflected antisymmetric diagonal space, with
coordinates given by the lower-half prefix sums divided by squared edge weights. -/
theorem reflected_diagonal_sum [CharZero K] (hN : 1≤N) (a : Fin N → K)
    (ha : ∀ i,a i≠0) (hsym : ∀ i,a (pathReflect i)=a i)
    (d : Fin (N+1) → K) (hd : ∀ k,d (vertexReflect k)=-d k) :
    Matrix.diagonal d =
      ∑ j : Fin ((N+1)/2),reflectedDiagCoeff hN a d j • pathGroupH a j.val := by
  rw [pathGroupH_sum]
  let f := groupFlux a (reflectedDiagCoeff hN a d)
  have hf (i : Fin N) : f (pathReflect i)=f i := by
    simp [f,groupFlux,hsym]
  have hhalf (k : Fin (N+1)) (hk : k.val≤pathCenter N) :
      fluxDiag f k=d k := fluxDiag_prefix_at_half hN a ha d k hk
  have hanti := fluxDiag_reflect f hf
  congr 1
  funext k
  by_cases hk : k.val≤pathCenter N
  · exact (hhalf k hk).symm
  · by_cases hkr : (vertexReflect k).val≤pathCenter N
    · have he := hanti k
      rw [hhalf _ hkr,hd k] at he
      exact neg_injective he
    · have he : vertexReflect k=k := by
        apply Fin.ext
        change N-k.val=k.val
        change ¬ k.val≤(N-1)/2 at hk
        change ¬ N-k.val≤(N-1)/2 at hkr
        have hkN := k.isLt
        omega
      have h1 := hanti k
      have h2 := hd k
      rw [he] at h1 h2
      have hzero (x : K) (h : x=-x) : x=0 := by
        have h' : (2:K)*x=0 := by linear_combination h
        exact (mul_eq_zero.mp h').resolve_left (by norm_num)
      rw [hzero _ h1,hzero _ h2]

end Fredkin
