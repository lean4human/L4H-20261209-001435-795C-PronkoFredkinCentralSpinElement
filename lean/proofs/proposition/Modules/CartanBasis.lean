import PathForm

open scoped Matrix BigOperators

namespace Fredkin

abbrev HalfWeight (N : ℕ) := Fin ((N+1)/2)

def lowerVertex {N : ℕ} (i : HalfWeight N) : Weight N :=
  ⟨i.val,by omega⟩

theorem pathCartan_diagonal (N : ℕ) (x : pathCartan N) :
    let X : CartanMatrix N := x.val.val
    X = Matrix.diagonal (fun i => X i i) ∧ ∀ i, X i.rev i.rev = -X i i := by
  exact charge_zero_antisymmetric N x.val.val
    (path_lieSpan_le_formLie N x.val.property) x.property

/-- On antisymmetric diagonals, the lower half determines every entry,
including the zero value of the central vertex in the even case. -/
theorem antisymmetric_ext (N : ℕ) (d e : Weight N → ℂ)
    (hd : ∀ i, d i.rev = -d i) (he : ∀ i, e i.rev = -e i)
    (h : ∀ i : HalfWeight N, d (lowerVertex i) = e (lowerVertex i)) : d=e := by
  funext k
  by_cases hk : k.val < (N+1)/2
  · exact h ⟨k.val,hk⟩
  · by_cases hr : k.rev.val < (N+1)/2
    · have hx := h ⟨k.rev.val,hr⟩
      change d k.rev=e k.rev at hx
      rw [hd,he] at hx
      exact neg_injective hx
    · have hf : k.rev=k := by
        apply Fin.ext
        simp only [Fin.val_rev] at hr ⊢
        omega
      have h₁ := hd k
      have h₂ := he k
      rw [hf] at h₁ h₂
      linear_combination (h₁-h₂)/2

/-- The linear restriction of the exact compressed charge-zero subalgebra. -/
def cartanRestrict (N : ℕ) : pathCartan N →ₗ[ℂ] (HalfWeight N → ℂ) where
  toFun x i := x.val.val (lowerVertex i) (lowerVertex i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cartanRestrict_injective (N : ℕ) : Function.Injective (cartanRestrict N) := by
  intro x y h
  obtain ⟨hx,hxa⟩ := pathCartan_diagonal N x
  obtain ⟨hy,hya⟩ := pathCartan_diagonal N y
  have hd := antisymmetric_ext N (fun i => x.val.val i i) (fun i => y.val.val i i)
    hxa hya (fun i => congrFun h i)
  apply Subtype.ext
  apply Subtype.ext
  rw [hx,hy,hd]

/-- If lower coordinates are attained, every antisymmetric diagonal belongs
to the generated Lie algebra. -/
theorem antisymmetric_diagonal_mem (N : ℕ)
    (hs : Function.Surjective (cartanRestrict N))
    (d : Weight N → ℂ) (hd : ∀ i, d i.rev = -d i) :
    Matrix.diagonal d ∈ pathLieAlgebra N := by
  obtain ⟨x,hx⟩ := hs (fun i => d (lowerVertex i))
  obtain ⟨hX,hanti⟩ := pathCartan_diagonal N x
  have he := antisymmetric_ext N (fun i => x.val.val i i) d hanti hd
    (fun i => congrFun hx i)
  have heq : x.val.val = Matrix.diagonal d := hX.trans (congrArg Matrix.diagonal he)
  rw [← heq]
  exact x.val.property

noncomputable def pathCartanBasis (N : ℕ) (hs : Function.Surjective (cartanRestrict N)) :
    Module.Basis (HalfWeight N) ℂ (pathCartan N) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (cartanRestrict N)
    ⟨cartanRestrict_injective N,hs⟩)

theorem pathZ_mem_of_surjective (N : ℕ) (hs : Function.Surjective (cartanRestrict N)) :
    pathZ N ∈ pathLieAlgebra N := by
  unfold pathZ
  apply antisymmetric_diagonal_mem N hs
  intro i
  have hi : i.rev.val+i.val=N := by simp only [Fin.val_rev]; omega
  have hc : (i.rev.val:ℂ)+(i.val:ℂ)=(N:ℂ) := by exact_mod_cast hi
  linear_combination hc

theorem pathCartan_isAbelian (N : ℕ) : IsLieAbelian (pathCartan N) := by
  constructor
  intro x y
  obtain ⟨hx,_⟩ := pathCartan_diagonal N x
  obtain ⟨hy,_⟩ := pathCartan_diagonal N y
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val*y.val.val-y.val.val*x.val.val=0
  rw [hx,hy,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [mul_comm]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Distinct entries of Z force the normalizer of the compressed Cartan
to be diagonal as soon as Z belongs to the generated algebra. -/
theorem pathCartan_isCartan_of_Z (N : ℕ) (hZ : pathZ N ∈ pathLieAlgebra N) :
    (pathCartan N).IsCartanSubalgebra := by
  let : IsLieAbelian (pathCartan N) := pathCartan_isAbelian N
  refine ⟨inferInstance,?_⟩
  apply le_antisymm _ (pathCartan N).le_normalizer
  intro x hx
  let z : pathLieAlgebra N := ⟨pathZ N,hZ⟩
  have hz : z ∈ pathCartan N := by
    change ⁅pathZ N,pathZ N⁆=0
    exact lie_self _
  have hn := ((LieSubalgebra.mem_normalizer_iff (pathCartan N) x).mp hx) z hz
  let y : pathCartan N := ⟨⁅x,z⁆,hn⟩
  obtain ⟨hy,_⟩ := pathCartan_diagonal N y
  change ⁅pathZ N,x.val⁆=0
  ext i j
  rw [lie_pathZ_apply,Matrix.zero_apply]
  by_cases hij : i=j
  · subst j
    simp
  · have hd := congrFun (congrFun hy i) j
    change (x.val*pathZ N-pathZ N*x.val) i j = _ at hd
    rw [Matrix.diagonal_apply_ne _ hij] at hd
    simp only [pathZ,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul] at hd
    linear_combination -hd

theorem pathCartan_isCartan_of_surjective (N : ℕ)
    (hs : Function.Surjective (cartanRestrict N)) :
    (pathCartan N).IsCartanSubalgebra :=
  pathCartan_isCartan_of_Z N (pathZ_mem_of_surjective N hs)


end Fredkin
