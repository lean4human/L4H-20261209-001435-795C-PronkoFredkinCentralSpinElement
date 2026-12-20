import PhysicalGroups
import CartanBasis
import ResidualCentral

open scoped BigOperators Matrix

namespace Fredkin

/-- Once the lower-half restrictions are attained, the full original
conjecture follows from the exact lift and the Cartan equivalence. -/
theorem frozen_of_cartan_surjective
    (hs : ∀ N : ℕ, 3 ≤ N → Function.Surjective (cartanRestrict N)) :
    (∀ N : ℕ, 3 ≤ N →
      (fredkinSpinCartan N).IsCartanSubalgebra ∧
      ∃ h : Module.Basis (Fin ((N + 1) / 2)) ℂ (fredkinSpinCartan N),
        ∃ α : Fin ((N + 1) / 2) → ℂ,
          let p := fredkinSpinZ N -
            ∑ i, α i • ((h i : fredkinGeneratedLieAlgebra N) : FredkinSpinEnd N)
          p ≠ 0 ∧ ⁅p, fredkinSigma N 1⁆ = 0 ∧ ⁅p, fredkinSigma N (-1)⁆ = 0) := by
  intro N hN
  have hsur := hs N hN
  have hcartan := pathCartan_isCartan_of_surjective N hsur
  refine ⟨cartan_transport N hcartan, ?_⟩
  let B := pathCartanBasis N hsur
  let Z : pathCartan N :=
    ⟨⟨pathZ N,pathZ_mem_of_surjective N hsur⟩,lie_self _⟩
  let H := B.map (cartanEquiv N).toLinearEquiv
  let α := B.repr Z
  refine ⟨H, fun i => α i, ?_⟩
  have hsumB : ∑ i, α i • B i = Z := B.sum_repr Z
  have hsum : ∑ i, α i • ((H i : fredkinGeneratedLieAlgebra N) : FredkinSpinEnd N) =
      liftEnd N (pathZ N) := by
    let f : pathCartan N →ₗ[ℂ] FredkinSpinEnd N :=
      (weightLiftLinear N).comp ((pathLieAlgebra N).toSubmodule.subtype.comp
        (pathCartan N).toSubmodule.subtype)
    have hf (x : pathCartan N) : f x =
        liftEnd N (x.val.val : Matrix (Weight N) (Weight N) ℂ) := rfl
    have h := congrArg f hsumB
    simp only [map_sum,map_smul] at h
    change ∑ i, α i • ((H i : fredkinGeneratedLieAlgebra N) : FredkinSpinEnd N) = f Z
    exact h
  change (fredkinSpinZ N - ∑ i, α i • ((H i : fredkinGeneratedLieAlgebra N) : FredkinSpinEnd N)) ≠ 0 ∧ _
  rw [hsum]
  exact centralResidual_certificate N hN


end Fredkin
