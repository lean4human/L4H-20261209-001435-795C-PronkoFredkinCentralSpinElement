import PhysicalPath

open scoped BigOperators Matrix

namespace Fredkin

theorem physical_groups_mem (N : ℕ) (hN : 1 ≤ N) (j : ℕ)
    (hj : j ≤ pathCenter N) :
    pathGroupRaise (physicalEdge N) j ∈ pathLieAlgebra N ∧
    pathGroupLower (physicalEdge N) j ∈ pathLieAlgebra N ∧
    pathGroupH (physicalEdge N) j ∈ pathLieAlgebra N := by
  apply pathGroups_mem (pathLieAlgebra N) (physicalEdge N)
    (centralEdgeDiff N (pathCenter N) : ℂ) (physicalEdge_reflect N) (physicalEdge_ne_zero N)
  · rw [physical_pathRaise]
    exact LieSubalgebra.subset_lieSpan (by simp)
  · rw [physical_pathLower]
    exact LieSubalgebra.subset_lieSpan (by simp)
  · exact physical_pathEigen_center N hN
  · exact hj


end Fredkin
