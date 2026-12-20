import WeightLie

open scoped BigOperators Matrix

namespace Fredkin

/-- The part of the original total spin omitted by its lift from the
weight-sum subspace. -/
noncomputable def centralResidual (N : ℕ) : FredkinSpinEnd N :=
  fredkinSpinZ N-liftEnd N (pathZ N)

theorem centralResidual_lie_lift (N : ℕ) (X : Matrix (Weight N) (Weight N) ℂ) :
    ⁅centralResidual N,liftEnd N X⁆=0 := by
  have he : ⁅liftEnd N (pathZ N),liftEnd N X⁆ =
      liftEnd N ⁅pathZ N,X⁆ := by
    change ⁅liftLie N (pathZ N),liftLie N X⁆ = liftLie N ⁅pathZ N,X⁆
    exact ((liftLie N).map_lie (pathZ N) X).symm
  unfold centralResidual
  rw [sub_lie,lie_Z_lift,he,sub_self]

theorem centralResidual_lie_sigma (N : ℕ) (c : ℤ) :
    ⁅centralResidual N,fredkinSigma N c⁆=0 := by
  rw [← lift_pathSigma N c]
  exact centralResidual_lie_lift N (pathSigma N c)

def oneUpWord {N : ℕ} (i : Fin N) : SpinWord N :=
  fun j => decide (j=i)

theorem oneUpWord_upCount {N : ℕ} (i : Fin N) :
    fredkinUpCount (oneUpWord i)=1 := by
  unfold fredkinUpCount
  have he : Finset.univ.filter (fun j => oneUpWord i j=true) = {i} := by
    ext j
    simp [oneUpWord]
  rw [he]
  simp

theorem oneUpWord_injective (N : ℕ) : Function.Injective (oneUpWord (N:=N)) := by
  intro i j he
  have h := congrFun he i
  simpa [oneUpWord] using h

/-- For N≥3 the residual has a nonzero entry between two distinct
weight-one words. -/
theorem centralResidual_ne_zero (N : ℕ) (hN : 3≤N) :
    centralResidual N≠0 := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let x := oneUpWord i
  let y := oneUpWord j
  have hij : i≠j := by
    intro he
    have hh := congrArg Fin.val he
    simp [i,j] at hh
  have hxy : x≠y := fun he => hij ((oneUpWord_injective N) he)
  have hx : fredkinUpCount x=1 := oneUpWord_upCount i
  have hy : fredkinUpCount y=1 := oneUpWord_upCount j
  have hw : weight x=weight y := Fin.ext (hx.trans hy.symm)
  have hc : (1:ℂ)-(N:ℂ)/2≠0 := by
    have hNr : (3:ℝ)≤(N:ℝ) := by exact_mod_cast hN
    have hr : (1:ℝ)-(N:ℝ)/2≠0 := by
      intro he
      linarith
    have hcr : (((1:ℝ)-(N:ℝ)/2):ℂ)≠0 := by exact_mod_cast hr
    push_cast at hcr
    exact hcr
  have hnorm : (weightNorm N (weight x):ℂ)≠0 := by
    exact_mod_cast (weightNorm_pos N (weight x)).ne'
  intro hzero
  have he : fredkinSpinZ N=liftEnd N (pathZ N) := sub_eq_zero.mp hzero
  unfold fredkinSpinZ liftEnd at he
  have hmat := Matrix.toLin'.injective he
  have hentry := congrArg (fun M : Matrix (SpinWord N) (SpinWord N) ℂ => M x y) hmat
  change (Matrix.diagonal fun z : SpinWord N => (fredkinUpCount z:ℂ)-(N:ℂ)/2) x y =
    weightLift N (pathZ N) x y at hentry
  rw [Matrix.diagonal_apply_ne _ hxy,weightLift_apply,←hw,pathZ,Matrix.diagonal_apply_eq] at hentry
  change 0=(weightNorm N (weight x):ℂ)⁻¹*
    ((fredkinUpCount x:ℂ)-(N:ℂ)/2)*(weightNorm N (weight x):ℂ)⁻¹ at hentry
  rw [hx,Nat.cast_one] at hentry
  exact (mul_ne_zero (mul_ne_zero (inv_ne_zero hnorm) hc) (inv_ne_zero hnorm)) hentry.symm

/-- The exact nontriviality and two commutators for the specified residual. -/
theorem centralResidual_certificate (N : ℕ) (hN : 3≤N) :
    (fredkinSpinZ N-liftEnd N (pathZ N))≠0 ∧
    ⁅fredkinSpinZ N-liftEnd N (pathZ N),fredkinSigma N 1⁆=0 ∧
    ⁅fredkinSpinZ N-liftEnd N (pathZ N),fredkinSigma N (-1)⁆=0 :=
  ⟨centralResidual_ne_zero N hN,centralResidual_lie_sigma N 1,
    centralResidual_lie_sigma N (-1)⟩

end Fredkin
