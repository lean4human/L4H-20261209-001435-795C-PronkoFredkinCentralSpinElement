import WeightBasis

open scoped BigOperators Matrix

namespace Fredkin

noncomputable def weightLift (N : ℕ) (X : Matrix (Weight N) (Weight N) ℂ) :
    Matrix (SpinWord N) (SpinWord N) ℂ :=
  weightFrame N * X * (weightFrame N)ᴴ

noncomputable def liftEnd (N : ℕ) (X : Matrix (Weight N) (Weight N) ℂ) :
    FredkinSpinEnd N :=
  Matrix.toLin' (weightLift N X)

theorem weightLift_apply (N : ℕ) (X : Matrix (Weight N) (Weight N) ℂ)
    (x y : SpinWord N) :
    weightLift N X x y =
      (weightNorm N (weight x) : ℂ)⁻¹ * X (weight x) (weight y) *
        (weightNorm N (weight y) : ℂ)⁻¹ := by
  classical
  have h (k : Weight N) : (weightFrame N)ᴴ k y =
      if k = weight y then (weightNorm N k : ℂ)⁻¹ else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases hk : k = weight y
    · subst k
      simp [weightFrame]
    · simp [weightFrame, hk, Ne.symm hk]
  have h' (k : Weight N) : weightFrame N x k =
      if k = weight x then (weightNorm N k : ℂ)⁻¹ else 0 := by
    simp [weightFrame, eq_comm]
  unfold weightLift
  rw [Matrix.mul_apply]
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply]
  simp only [h', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem weightLift_mul (N : ℕ) (X Y : Matrix (Weight N) (Weight N) ℂ) :
    weightLift N (X*Y) = weightLift N X * weightLift N Y := by
  unfold weightLift
  calc
    _ = weightFrame N * X * ((weightFrame N)ᴴ * weightFrame N) * Y *
        (weightFrame N)ᴴ := by simp only [weightFrame_adjoint_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem weightLift_injective (N : ℕ) : Function.Injective (weightLift N) := by
  intro X Y h
  have he (Z : Matrix (Weight N) (Weight N) ℂ) :
      (weightFrame N)ᴴ * weightLift N Z * weightFrame N = Z := by
    unfold weightLift
    calc
      _ = ((weightFrame N)ᴴ * weightFrame N) * Z *
          ((weightFrame N)ᴴ * weightFrame N) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [weightFrame_adjoint_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← he X, ← he Y, h]

noncomputable def weightLiftLinear (N : ℕ) :
    Matrix (Weight N) (Weight N) ℂ →ₗ[ℂ] FredkinSpinEnd N where
  toFun := liftEnd N
  map_add' := by
    intro X Y
    simp [liftEnd, weightLift, Matrix.mul_add, Matrix.add_mul]
  map_smul' := by
    intro a X
    simp [liftEnd, weightLift, Matrix.mul_smul, Matrix.smul_mul]

theorem liftEnd_injective (N : ℕ) : Function.Injective (liftEnd N) :=
  Matrix.toLin'.injective.comp (weightLift_injective N)

theorem liftEnd_mul (N : ℕ) (X Y : Matrix (Weight N) (Weight N) ℂ) :
    liftEnd N (X*Y) = liftEnd N X * liftEnd N Y := by
  rw [liftEnd, weightLift_mul, Matrix.toLin'_mul]
  rfl

noncomputable def pathSigma (N : ℕ) (charge : ℤ) :
    Matrix (Weight N) (Weight N) ℂ :=
  fun x y => if (x.val : ℤ) - (y.val : ℤ) = charge then
    (weightNorm N x : ℂ) * (weightNorm N y : ℂ) else 0

theorem lift_pathSigma (N : ℕ) (charge : ℤ) :
    liftEnd N (pathSigma N charge) = fredkinSigma N charge := by
  unfold liftEnd fredkinSigma
  congr 1
  ext x y
  rw [weightLift_apply]
  have hx : (weightNorm N (weight x) : ℂ) ≠ 0 := by
    exact_mod_cast (weightNorm_pos N (weight x)).ne'
  have hy : (weightNorm N (weight y) : ℂ) ≠ 0 := by
    exact_mod_cast (weightNorm_pos N (weight y)).ne'
  change (_ : ℂ) = if (fredkinUpCount x : ℤ) - (fredkinUpCount y : ℤ) = charge then 1 else 0
  by_cases h : (fredkinUpCount x : ℤ) - (fredkinUpCount y : ℤ) = charge
  · have h' : ((weight x).val : ℤ) - ((weight y).val : ℤ) = charge := h
    rw [ite_eq_left h]
    simp only [pathSigma, h', ite_true]
    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul, mul_inv_cancel₀ hy]
  · simp [pathSigma,weight,h]


end Fredkin
