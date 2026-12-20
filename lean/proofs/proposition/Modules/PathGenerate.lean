import PathLie

open scoped BigOperators Matrix

namespace Fredkin

local instance (priority := 100) {K : Type*} [Field K] (N : ℕ) : LieRing (Matrix (Fin (N+1)) (Fin (N+1)) K) := LieRing.ofAssociativeRing

/-- Isolate the coordinates of a vector with a prescribed adjoint eigenvalue
using only Lie brackets, addition, and scalar multiplication. -/
theorem isolateLieCoordinates {K L ι : Type*} [Field K] [DecidableEq K] [LieRing L]
    [LieAlgebra K L] [Fintype ι] [DecidableEq ι]
    (S : LieSubalgebra K L) (A : (ι → K) →ₗ[K] L)
    (D : L) (d a : ι → K) (c : K)
    (hD : D ∈ S) (ha : A a ∈ S)
    (hAction : ∀ b : ι → K, ⁅D,A b⁆ = A (fun i => d i * b i)) :
    A (fun i => if d i = c then a i else 0) ∈ S := by
  classical
  let t : Finset ι := Finset.univ.filter (fun j => d j ≠ c)
  have aux : ∀ s : Finset ι,
      A (fun i => (∏ j ∈ s, (d i - d j)) * a i) ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ha
    | insert j s hjs ih =>
      let b : ι → K := fun i => (∏ l ∈ s, (d i - d l)) * a i
      have hB : A b ∈ S := ih
      have hmem := S.sub_mem (S.lie_mem hD hB) (S.smul_mem (d j) hB)
      rw [hAction, ← A.map_smul, ← A.map_sub] at hmem
      convert hmem using 1
      congr 1
      funext i
      simp [Finset.prod_insert hjs,b]
      ring
  let p : K := ∏ j ∈ t, (c - d j)
  have hp : p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have h : d j ≠ c := (Finset.mem_filter.mp hj).2
    exact sub_ne_zero.mpr (Ne.symm h)
  have hm := S.smul_mem p⁻¹ (aux t)
  rw [← A.map_smul] at hm
  convert hm using 1
  congr 1
  funext i
  by_cases hi : d i = c
  · simp [hi,p,hp]
  · have hit : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hz : (∏ j ∈ t, (d i-d j)) = 0 :=
      Finset.prod_eq_zero hit (sub_self _)
    simp [hi,hz]

variable {K : Type*} [Field K] {N : ℕ}

def pathGroupNat (N j : ℕ) : ℕ := min j (N-1-j)

def pathGroup (i : Fin N) : ℕ := pathGroupNat N i.val

def pathCenter (N : ℕ) : ℕ := (N-1)/2

def pathReflect (i : Fin N) : Fin N :=
  ⟨N-1-i.val,by omega⟩

theorem pathGroup_le_center (i : Fin N) : pathGroup i ≤ pathCenter N := by
  unfold pathGroup pathGroupNat pathCenter
  rw [Nat.min_def]
  split <;> omega

theorem pathGroup_of_half (i : Fin N) (hi : i.val ≤ pathCenter N) :
    pathGroup i = i.val := by
  unfold pathGroup pathGroupNat pathCenter at *
  apply min_eq_left
  omega

theorem pathGroup_reflect (i : Fin N) : pathGroup (pathReflect i) = pathGroup i := by
  unfold pathGroup pathGroupNat pathReflect
  simp only
  rw [show N-1-(N-1-i.val)=i.val by omega, min_comm]

def pathGroupWeights (a : Fin N → K) (j : ℕ) : Fin N → K :=
  fun i => if pathGroup i = j then a i else 0

def pathGroupRaise (a : Fin N → K) (j : ℕ) : PathMatrix K N :=
  pathRaise (pathGroupWeights a j)

def pathGroupLower (a : Fin N → K) (j : ℕ) : PathMatrix K N :=
  pathLower (pathGroupWeights a j)

def pathGroupH (a : Fin N → K) (j : ℕ) : PathMatrix K N :=
  Matrix.diagonal (pathDiag (pathGroupWeights a j))

theorem pathGroup_commutator (a : Fin N → K) (j : ℕ) :
    ⁅pathGroupRaise a j,pathGroupLower a j⁆ = pathGroupH a j :=
  path_commutator _

theorem pathCentral_mem (S : LieSubalgebra K (PathMatrix K N))
    (a : Fin N → K) (c : K)
    (hE : pathRaise a ∈ S) (hF : pathLower a ∈ S)
    (hcentral : ∀ i : Fin N, pathEigen a i = c ↔ pathGroup i = pathCenter N) :
    pathGroupRaise a (pathCenter N) ∈ S ∧
      pathGroupLower a (pathCenter N) ∈ S := by
  classical

  have hD : Matrix.diagonal (pathDiag a) ∈ S := by
    rw [←path_commutator]
    exact S.lie_mem hE hF
  constructor
  · have hm := isolateLieCoordinates S pathRaiseLinear
      (Matrix.diagonal (pathDiag a)) (pathEigen a) a c hD hE
      (fun b => path_lie_diag_raise (pathDiag a) b)
    rw [pathRaiseLinear_apply] at hm
    unfold pathGroupRaise
    convert hm using 1
    congr 1
    funext i
    by_cases hi : pathGroup i = pathCenter N <;> simp [pathGroupWeights,hcentral,hi]
  · have hm := isolateLieCoordinates S pathLowerLinear
      (Matrix.diagonal (pathDiag a)) (fun i => -pathEigen a i) a (-c) hD hF
      (fun b => by
        rw [pathLowerLinear_apply,path_lie_diag_lower,pathLowerLinear_apply]
        congr 1
        funext i
        unfold pathEigen
        ring)
    rw [pathLowerLinear_apply] at hm
    unfold pathGroupLower
    convert hm using 1
    congr 1
    funext i
    by_cases hi : pathGroup i = pathCenter N <;> simp [pathGroupWeights,hcentral,hi]

end Fredkin
