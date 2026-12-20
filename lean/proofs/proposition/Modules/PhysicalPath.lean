import CartanTransport
import CentralEdge
import PathInduction

open scoped BigOperators Matrix

namespace Fredkin

noncomputable def physicalEdge (N : ℕ) (i : Fin N) : ℂ :=
  (weightNorm N i.succ : ℂ) * (weightNorm N i.castSucc : ℂ)

theorem physicalEdge_ne_zero (N : ℕ) (i : Fin N) : physicalEdge N i ≠ 0 := by
  unfold physicalEdge
  apply mul_ne_zero <;> exact_mod_cast (weightNorm_pos N _).ne'

theorem physicalEdge_sq (N : ℕ) (i : Fin N) :
    (physicalEdge N i)^2 = (centralEdgeWeight N i.val : ℂ) := by
  unfold physicalEdge centralEdgeWeight
  rw [mul_pow]
  have h₁ : (weightNorm N i.succ : ℂ)^2 = (N.choose (i.val+1) : ℂ) := by
    exact_mod_cast weightNorm_sq N i.succ
  have h₂ : (weightNorm N i.castSucc : ℂ)^2 = (N.choose i.val : ℂ) := by
    exact_mod_cast weightNorm_sq N i.castSucc
  rw [h₁,h₂]
  push_cast
  ring

theorem pathValue_physical_sq (N j : ℕ) (hj : j ≤ N) :
    (pathValue (physicalEdge N) j)^2 = (centralEdgeWeight N j : ℂ) := by
  by_cases h : j < N
  · rw [show pathValue (physicalEdge N) j = physicalEdge N ⟨j,h⟩ from pathValue_fin (physicalEdge N) ⟨j,h⟩]
    exact physicalEdge_sq N ⟨j,h⟩
  · rw [pathValue_out _ (by omega)]
    have hEq : j=N := by omega
    subst j
    simp [centralEdgeWeight_end]

theorem physicalEdge_reflect (N : ℕ) (i : Fin N) :
    physicalEdge N (pathReflect i) = physicalEdge N i := by
  have hnorm (k : Weight N) : weightNorm N k.rev = weightNorm N k := by
    unfold weightNorm
    rw [Fin.val_rev]
    rw [show N+1-(k.val+1)=N-k.val by omega]
    congr 2
    exact Nat.choose_symm (Nat.le_of_lt_succ k.isLt)
  have h₁ : (pathReflect i).succ = i.castSucc.rev := by
    apply Fin.ext
    simp [pathReflect, Fin.val_rev]
    omega
  have h₂ : (pathReflect i).castSucc = i.succ.rev := by
    apply Fin.ext
    simp [pathReflect, Fin.val_rev]
    omega
  unfold physicalEdge
  rw [h₁,h₂,hnorm,hnorm,mul_comm]

theorem physical_pathRaise (N : ℕ) :
    pathRaise (physicalEdge N) = pathSigma N 1 := by
  ext k l
  by_cases h : k.val = l.val+1
  · have hl : l.val < N := by omega
    let e : Fin N := ⟨l.val,hl⟩
    have hk : k = e.succ := Fin.ext h
    have he : l = e.castSucc := Fin.ext rfl
    rw [hk,he,pathRaise_edge]
    unfold pathSigma physicalEdge
    simp
  · have hn : (k.val : ℤ) - (l.val : ℤ) ≠ 1 := by omega
    simp [pathRaise_apply,pathSigma,h,hn]

theorem physical_pathLower (N : ℕ) :
    pathLower (physicalEdge N) = pathSigma N (-1) := by
  ext k l
  by_cases h : l.val = k.val+1
  · have hk : k.val < N := by omega
    let e : Fin N := ⟨k.val,hk⟩
    have hl : l = e.succ := Fin.ext h
    have he : k = e.castSucc := Fin.ext rfl
    rw [hl,he,pathLower_edge]
    unfold pathSigma physicalEdge
    simp [mul_comm]
  · have hn : (k.val : ℤ) - (l.val : ℤ) ≠ -1 := by omega
    simp [pathLower_apply,pathSigma,h,hn]

theorem physical_pathEigen (N : ℕ) (i : Fin N) :
    pathEigen (physicalEdge N) i = (centralEdgeDiff N i.val : ℂ) := by
  rw [pathEigen_formula, physicalEdge_sq, pathValue_physical_sq _ _ (by omega)]
  unfold centralEdgeDiff centralEdgePrev
  push_cast
  by_cases h : i.val=0
  · simp [h, pathValue_physical_sq _ _ (by omega : 1 ≤ N)]
  · rw [ite_eq_right h,ite_eq_right h,pathValue_physical_sq _ _ (by omega)]

theorem physical_pathEigen_center (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    pathEigen (physicalEdge N) i = (centralEdgeDiff N (pathCenter N) : ℂ) ↔
      pathGroup i = pathCenter N := by
  rw [physical_pathEigen]
  constructor
  · intro h
    by_contra he
    have hc : i.val ≠ (N-1)/2 := by
      intro h
      apply he
      unfold pathGroup pathGroupNat pathCenter
      omega
    have hr : N-1-i.val ≠ (N-1)/2 := by
      intro h
      apply he
      unfold pathGroup pathGroupNat pathCenter
      omega
    have hlt := centralEdgeDiff_noncentral_lt N i.val hN i.isLt hc hr
    exact (ne_of_lt hlt) (Complex.ofReal_injective h)
  · intro he
    unfold pathGroup pathGroupNat pathCenter at he
    by_cases hh : i.val ≤ N-1-i.val
    · have h : i.val = pathCenter N := by simpa [Nat.min_eq_left hh,pathCenter] using he
      rw [h]
    · have h : N-1-i.val = pathCenter N := by
        simpa [Nat.min_eq_right (by omega : N-1-i.val ≤ i.val),pathCenter] using he
      rw [← centralEdgeDiff_reflect N i.val i.isLt,h]


end Fredkin
