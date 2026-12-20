import Mathlib.Algebra.Lie.Matrix
import Mathlib.Tactic

open scoped BigOperators Matrix

namespace Fredkin

local instance (priority := 100) {K : Type*} [Field K] (N : ℕ) : LieRing (Matrix (Fin (N+1)) (Fin (N+1)) K) := LieRing.ofAssociativeRing

abbrev PathMatrix (K : Type*) (N : ℕ) := Matrix (Fin (N+1)) (Fin (N+1)) K

variable {K : Type*} [Field K] {N : ℕ}

/-- Zero extension of the edge coefficients. -/
def pathValue (a : Fin N → K) (j : ℕ) : K :=
  if h : j < N then a ⟨j,h⟩ else 0

@[simp] theorem pathValue_fin (a : Fin N → K) (i : Fin N) :
    pathValue a i.val = a i := by
  simp [pathValue,i.isLt]

@[simp] theorem pathValue_out (a : Fin N → K) {j : ℕ} (hj : N ≤ j) :
    pathValue a j = 0 := by
  simp [pathValue,not_lt.mpr hj]

/-- Raising matrix with the coefficient of edge i at (i+1,i). -/
def pathRaise (a : Fin N → K) : PathMatrix K N :=
  fun k l => if k.val = l.val + 1 then pathValue a l.val else 0

def pathLower (a : Fin N → K) : PathMatrix K N := (pathRaise a)ᵀ

theorem pathRaise_apply (a : Fin N → K) (k l : Fin (N+1)) :
    pathRaise a k l = if k.val = l.val + 1 then pathValue a l.val else 0 := rfl

theorem pathLower_apply (a : Fin N → K) (k l : Fin (N+1)) :
    pathLower a k l = if l.val = k.val + 1 then pathValue a k.val else 0 := rfl

@[simp] theorem pathRaise_edge (a : Fin N → K) (i : Fin N) :
    pathRaise a i.succ i.castSucc = a i := by simp [pathRaise]

@[simp] theorem pathLower_edge (a : Fin N → K) (i : Fin N) :
    pathLower a i.castSucc i.succ = a i := by simp [pathLower_apply]

def pathRaiseLinear : (Fin N → K) →ₗ[K] PathMatrix K N where
  toFun := pathRaise
  map_add' a b := by
    ext k l
    by_cases h : k.val = l.val+1
    · have hl : l.val < N := by omega
      simp [pathRaise,h,pathValue,hl]
    · simp [pathRaise,h]
  map_smul' c a := by
    ext k l
    by_cases h : k.val = l.val+1
    · have hl : l.val < N := by omega
      simp [pathRaise,h,pathValue,hl]
    · simp [pathRaise,h]

def pathLowerLinear : (Fin N → K) →ₗ[K] PathMatrix K N where
  toFun := pathLower
  map_add' a b := by
    ext k l
    by_cases h : l.val = k.val+1
    · have hk : k.val < N := by omega
      simp [pathLower_apply,h,pathValue,hk]
    · simp [pathLower_apply,h]
  map_smul' c a := by
    ext k l
    by_cases h : l.val = k.val+1
    · have hk : k.val < N := by omega
      simp [pathLower_apply,h,pathValue,hk]
    · simp [pathLower_apply,h]

@[simp] theorem pathRaiseLinear_apply (a : Fin N → K) :
    pathRaiseLinear a = pathRaise a := rfl

@[simp] theorem pathLowerLinear_apply (a : Fin N → K) :
    pathLowerLinear a = pathLower a := rfl

private theorem pathRaise_mul_lower (a b : Fin N → K) :
    pathRaise a * pathLower b =
      Matrix.diagonal (fun k : Fin (N+1) =>
        if k.val = 0 then 0 else pathValue a (k.val-1) * pathValue b (k.val-1)) := by
  ext k l
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  by_cases hk : k.val = 0
  · have hz : ∀ j : Fin (N+1), ¬ k.val = j.val+1 := by
      intro j
      omega
    simp [pathRaise,hk]
  · let p : Fin (N+1) := ⟨k.val-1,by omega⟩
    have hp : k.val = p.val+1 := by dsimp [p]; omega
    rw [Finset.sum_eq_single p]
    · by_cases hkl : k=l
      · subst l
        rw [pathRaise_apply,pathLower_apply,ite_eq_left hp,ite_eq_left hp,ite_eq_left rfl,ite_eq_right hk]
      · have hv : ¬ l.val=p.val+1 := by
          intro hv
          apply hkl
          apply Fin.ext
          omega
        rw [pathRaise_apply,pathLower_apply,ite_eq_left hp,ite_eq_right hv,mul_zero,ite_eq_right hkl]
    · intro j _ hj
      have hn : ¬ k.val=j.val+1 := by
        intro h
        apply hj
        apply Fin.ext
        omega
      simp [pathRaise,hn]
    · simp

private theorem pathLower_mul_raise (a b : Fin N → K) :
    pathLower a * pathRaise b =
      Matrix.diagonal (fun k : Fin (N+1) => pathValue a k.val * pathValue b k.val) := by
  ext k l
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  by_cases hk : k.val < N
  · let p : Fin (N+1) := ⟨k.val+1,by omega⟩
    have hp : p.val=k.val+1 := rfl
    rw [Finset.sum_eq_single p]
    · by_cases hkl : k=l
      · subst l
        simp [pathLower_apply,pathRaise,hp]
      · have hv : ¬ p.val=l.val+1 := by
          intro hv
          apply hkl
          apply Fin.ext
          omega
        rw [pathLower_apply,pathRaise_apply,ite_eq_left hp,ite_eq_right hv,mul_zero,ite_eq_right hkl]
    · intro j _ hj
      have hn : ¬ j.val=k.val+1 := by
        intro h
        apply hj
        apply Fin.ext
        omega
      simp [pathLower_apply,hn]
    · simp
  · have hz : ∀ j : Fin (N+1), ¬ j.val=k.val+1 := by
      intro j
      omega
    simp [pathLower_apply,hz,pathValue, hk]

/-- The diagonal of the commutator of a path and its transpose. -/
def pathDiag (a : Fin N → K) (k : Fin (N+1)) : K :=
  (if k.val=0 then 0 else pathValue a (k.val-1)^2) - pathValue a k.val^2

theorem path_commutator (a : Fin N → K) :
    ⁅pathRaise a,pathLower a⁆ = Matrix.diagonal (pathDiag a) := by
  rw [LieRing.of_associative_ring_bracket,pathRaise_mul_lower,pathLower_mul_raise]
  ext k l
  by_cases h : k=l <;> simp [Matrix.sub_apply,pathDiag,h,pow_two]

/-- The edge eigenvalues under the adjoint action of its diagonal commutator. -/
def pathEigen (a : Fin N → K) (i : Fin N) : K :=
  pathDiag a i.succ - pathDiag a i.castSucc

theorem path_lie_diag_raise (h : Fin (N+1) → K) (a : Fin N → K) :
    ⁅Matrix.diagonal h,pathRaise a⁆ =
      pathRaise (fun i => (h i.succ - h i.castSucc)*a i) := by
  rw [LieRing.of_associative_ring_bracket]
  ext k l
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hkl : k.val=l.val+1
  · have hl : l.val < N := by omega
    let i : Fin N := ⟨l.val,hl⟩
    have hk : k=i.succ := Fin.ext hkl
    have hl' : l=i.castSucc := Fin.ext rfl
    rw [hk,hl']
    simp only [pathRaise_edge]
    ring
  · simp [pathRaise,hkl]

theorem path_lie_diag_lower (h : Fin (N+1) → K) (a : Fin N → K) :
    ⁅Matrix.diagonal h,pathLower a⁆ =
      pathLower (fun i => (h i.castSucc - h i.succ)*a i) := by
  rw [LieRing.of_associative_ring_bracket]
  ext k l
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hkl : l.val=k.val+1
  · have hk : k.val < N := by omega
    let i : Fin N := ⟨k.val,hk⟩
    have hl : l=i.succ := Fin.ext hkl
    have hk' : k=i.castSucc := Fin.ext rfl
    rw [hl,hk']
    simp only [pathLower_edge]
    ring
  · simp [pathLower_apply,hkl]

end Fredkin
