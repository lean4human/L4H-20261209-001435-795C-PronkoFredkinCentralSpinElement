import WeightLie

open scoped BigOperators Matrix

namespace Fredkin

noncomputable def pathEquiv (N : ℕ) :
    pathLieAlgebra N ≃ₗ⁅ℂ⁆ fredkinGeneratedLieAlgebra N :=
  ((pathLieAlgebra N).equivMapOfInjective (liftLie N) (liftLie_injective N)).trans
    (LieEquiv.ofEq _ _ (by rw [pathLieAlgebra_map]))

theorem pathEquiv_apply (N : ℕ) (x : pathLieAlgebra N) :
    ((pathEquiv N x : fredkinGeneratedLieAlgebra N) : FredkinSpinEnd N) =
      liftEnd N (x : Matrix (Weight N) (Weight N) ℂ) := rfl

def pathCartan (N : ℕ) : LieSubalgebra ℂ (pathLieAlgebra N) where
  carrier := {x | ⁅pathZ N, (x : Matrix (Weight N) (Weight N) ℂ)⁆ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ⁅pathZ N, (x : Matrix (Weight N) (Weight N) ℂ)⁆ = 0 at hx
    change ⁅pathZ N, (y : Matrix (Weight N) (Weight N) ℂ)⁆ = 0 at hy
    change ⁅pathZ N, (x : Matrix (Weight N) (Weight N) ℂ) + (y : Matrix (Weight N) (Weight N) ℂ)⁆ = 0
    rw [lie_add, hx, hy, add_zero]
  smul_mem' := by
    intro c x hx
    change ⁅pathZ N, (x : Matrix (Weight N) (Weight N) ℂ)⁆ = 0 at hx
    change ⁅pathZ N, c • (x : Matrix (Weight N) (Weight N) ℂ)⁆ = 0
    rw [lie_smul, hx, smul_zero]
  lie_mem' := by
    intro x y hx hy
    change ⁅pathZ N, (x : Matrix (Weight N) (Weight N) ℂ)⁆ = 0 at hx
    change ⁅pathZ N, (y : Matrix (Weight N) (Weight N) ℂ)⁆ = 0 at hy
    change ⁅pathZ N, ⁅(x : Matrix (Weight N) (Weight N) ℂ), (y : Matrix (Weight N) (Weight N) ℂ)⁆⁆ = 0
    rw [leibniz_lie, hx, hy, zero_lie, lie_zero, add_zero]

theorem pathCartan_map (N : ℕ) :
    (pathCartan N).map (pathEquiv N : _ →ₗ⁅ℂ⁆ _) = fredkinSpinCartan N := by
  ext y
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ⁅pathZ N, (x : Matrix (Weight N) (Weight N) ℂ)⁆ = 0 at hx
    change ⁅fredkinSpinZ N, ((pathEquiv N x : fredkinGeneratedLieAlgebra N) : FredkinSpinEnd N)⁆ = 0
    rw [pathEquiv_apply]
    exact (lie_Z_lift_zero_iff N _).mpr hx
  · intro hy
    let x := (pathEquiv N).symm y
    have hxy : pathEquiv N x = y := (pathEquiv N).apply_symm_apply y
    refine ⟨x,?_,hxy⟩
    change ⁅pathZ N, (x : Matrix (Weight N) (Weight N) ℂ)⁆ = 0
    apply (lie_Z_lift_zero_iff N _).mp
    rw [← pathEquiv_apply, hxy]
    exact hy

noncomputable def cartanEquiv (N : ℕ) : pathCartan N ≃ₗ⁅ℂ⁆ fredkinSpinCartan N :=
  (pathEquiv N).ofSubalgebras _ _ (pathCartan_map N)

theorem cartanEquiv_apply (N : ℕ) (x : pathCartan N) :
    (((cartanEquiv N x : fredkinSpinCartan N) : fredkinGeneratedLieAlgebra N) : FredkinSpinEnd N) =
      liftEnd N ((x : pathLieAlgebra N) : Matrix (Weight N) (Weight N) ℂ) := rfl

theorem cartan_transport (N : ℕ) (h : (pathCartan N).IsCartanSubalgebra) :
    (fredkinSpinCartan N).IsCartanSubalgebra := by
  let _ : (pathCartan N).IsCartanSubalgebra := h
  refine ⟨(cartanEquiv N).nilpotent_iff_equiv_nilpotent.mp inferInstance, ?_⟩
  apply le_antisymm _ (fredkinSpinCartan N).le_normalizer
  intro y hy
  let x := (pathEquiv N).symm y
  have hxy : pathEquiv N x = y := (pathEquiv N).apply_symm_apply y
  have hx : x ∈ (pathCartan N).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro z hz
    have hz' : pathEquiv N z ∈ fredkinSpinCartan N := by
      rw [← pathCartan_map]
      exact (LieSubalgebra.mem_map _ _ _).mpr ⟨z,hz,rfl⟩
    have h' := ((LieSubalgebra.mem_normalizer_iff (fredkinSpinCartan N) y).mp hy) _ hz'
    rw [← hxy, ← LieEquiv.map_lie] at h'
    rw [← pathCartan_map, LieSubalgebra.mem_map] at h'
    obtain ⟨a,ha,heq⟩ := h'
    exact (pathEquiv N).injective heq ▸ ha
  rw [h.self_normalizing] at hx
  rw [← hxy, ← pathCartan_map]
  exact (LieSubalgebra.mem_map _ _ _).mpr ⟨x,hx,rfl⟩


end Fredkin
