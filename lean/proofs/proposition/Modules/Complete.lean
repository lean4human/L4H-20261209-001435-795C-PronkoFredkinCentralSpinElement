import FrozenAssembly
import ReflectedDiagonal

open scoped BigOperators Matrix

namespace Fredkin

private theorem reflected_eq_rev {N : ℕ} (k : Weight N) :
    vertexReflect k = k.rev := by
  apply Fin.ext
  simp [vertexReflect, Fin.val_rev]

theorem physical_antisymmetric_diagonal_mem (N : ℕ) (hN : 1 ≤ N)
    (d : Weight N → ℂ) (hd : ∀ k, d k.rev = -d k) :
    Matrix.diagonal d ∈ pathLieAlgebra N := by
  have h := reflected_diagonal_sum hN (physicalEdge N)
    (physicalEdge_ne_zero N) (physicalEdge_reflect N) d (by simpa only [reflected_eq_rev] using hd)
  rw [h]
  apply sum_mem
  intro j _
  apply LieSubalgebra.smul_mem
  exact (physical_groups_mem N hN j.val (by have h := j.isLt; unfold pathCenter; omega)).2.2

theorem physical_cartan_surjective (N : ℕ) (hN : 1 ≤ N) :
    Function.Surjective (cartanRestrict N) := by
  intro y
  let d : Weight N → ℂ := fun i =>
    if h : i.val < (N+1)/2 then y ⟨i.val,h⟩
    else if hr : i.rev.val < (N+1)/2 then -y ⟨i.rev.val,hr⟩ else 0
  have hanti (i : Weight N) : d i.rev = -d i := by
    have hsum : i.val+i.rev.val=N := by simp only [Fin.val_rev]; omega
    by_cases hi : i.val < (N+1)/2
    · have hr : ¬i.rev.val < (N+1)/2 := by omega
      simp only [d, Fin.rev_rev, hi, hr, dite_true, dite_false]
    · by_cases hr : i.rev.val < (N+1)/2
      · simp only [d, Fin.rev_rev, hi, hr, dite_true, dite_false, neg_neg]
      · simp only [d, Fin.rev_rev, hi, hr, dite_false, neg_zero]
  let x : pathLieAlgebra N :=
    ⟨Matrix.diagonal d, physical_antisymmetric_diagonal_mem N hN d hanti⟩
  have hx : x ∈ pathCartan N := charge_zero_of_diagonal N d
  refine ⟨⟨x,hx⟩,?_⟩
  funext j
  change Matrix.diagonal d (lowerVertex j) (lowerVertex j) = y j
  simp [d,lowerVertex]



end Fredkin
