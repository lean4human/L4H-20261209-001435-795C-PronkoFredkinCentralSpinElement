import WeightLift

open scoped BigOperators Matrix

namespace Fredkin

instance pathLieRing (N : ℕ) : LieRing (Matrix (Weight N) (Weight N) ℂ) :=
  LieRing.ofAssociativeRing

noncomputable def pathLieAlgebra (N : ℕ) :
    LieSubalgebra ℂ (Matrix (Weight N) (Weight N) ℂ) :=
  LieSubalgebra.lieSpan ℂ _ {pathSigma N 1, pathSigma N (-1)}

noncomputable def liftLie (N : ℕ) :
    Matrix (Weight N) (Weight N) ℂ →ₗ⁅ℂ⁆ FredkinSpinEnd N where
  toLinearMap := weightLiftLinear N
  map_lie' := by
    intro X Y
    change liftEnd N (X*Y-Y*X) = liftEnd N X * liftEnd N Y - liftEnd N Y * liftEnd N X
    have h := (weightLiftLinear N).map_sub (X*Y) (Y*X)
    change liftEnd N (X*Y-Y*X) = liftEnd N (X*Y) - liftEnd N (Y*X) at h
    rw [h, liftEnd_mul, liftEnd_mul]

theorem liftLie_apply (N : ℕ) (X : Matrix (Weight N) (Weight N) ℂ) :
    liftLie N X = liftEnd N X := rfl

theorem liftLie_injective (N : ℕ) : Function.Injective (liftLie N) :=
  liftEnd_injective N

theorem pathLieAlgebra_map (N : ℕ) :
    (pathLieAlgebra N).map (liftLie N) = fredkinGeneratedLieAlgebra N := by
  unfold pathLieAlgebra fredkinGeneratedLieAlgebra
  rw [LieSubalgebra.map_lieSpan, Set.image_pair]
  simp only [liftLie_apply, lift_pathSigma]

noncomputable def pathZ (N : ℕ) : Matrix (Weight N) (Weight N) ℂ :=
  Matrix.diagonal fun k : Weight N => (k.val : ℂ) - (N : ℂ)/2

private theorem lie_Z_lift_matrix (N : ℕ) (X : Matrix (Weight N) (Weight N) ℂ) :
    (Matrix.diagonal fun x : SpinWord N => (fredkinUpCount x : ℂ) - (N : ℂ)/2) *
      weightLift N X -
      weightLift N X * (Matrix.diagonal fun x : SpinWord N => (fredkinUpCount x : ℂ) - (N : ℂ)/2)
    = weightLift N (pathZ N * X - X * pathZ N) := by
  ext x y
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, weightLift_apply,
    weightLift_apply]
  simp only [pathZ, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change _ = (weightNorm N (weight x) : ℂ)⁻¹ *
    (((fredkinUpCount x : ℂ) - (N : ℂ)/2) * X (weight x) (weight y) -
      X (weight x) (weight y) * ((fredkinUpCount y : ℂ) - (N : ℂ)/2)) *
      (weightNorm N (weight y) : ℂ)⁻¹
  ring

theorem lie_Z_lift (N : ℕ) (X : Matrix (Weight N) (Weight N) ℂ) :
    ⁅fredkinSpinZ N, liftEnd N X⁆ = liftEnd N ⁅pathZ N, X⁆ := by
  change fredkinSpinZ N * liftEnd N X - liftEnd N X * fredkinSpinZ N = _
  unfold fredkinSpinZ liftEnd
  simp only [Module.End.mul_eq_comp]
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub]
  congr 1
  exact lie_Z_lift_matrix N X

theorem lie_Z_lift_zero_iff (N : ℕ) (X : Matrix (Weight N) (Weight N) ℂ) :
    ⁅fredkinSpinZ N, liftEnd N X⁆ = 0 ↔ ⁅pathZ N, X⁆ = 0 := by
  rw [lie_Z_lift]
  change weightLiftLinear N ⁅pathZ N, X⁆ = 0 ↔ _
  rw [← (weightLiftLinear N).map_zero]
  exact (liftEnd_injective N).eq_iff


end Fredkin
