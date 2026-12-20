import Target
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators Matrix

namespace Fredkin

abbrev Weight (N : ℕ) := Fin (N+1)
abbrev SpinWord (N : ℕ) := FredkinSpinWord N

def upSet {N : ℕ} (x : SpinWord N) : Finset (Fin N) :=
  Finset.univ.filter fun i => x i = true

theorem upCount_le {N : ℕ} (x : SpinWord N) : fredkinUpCount x ≤ N := by
  exact (Finset.card_filter_le _ _).trans (by simp)

def weight {N : ℕ} (x : SpinWord N) : Weight N :=
  ⟨fredkinUpCount x, Nat.lt_succ_of_le (upCount_le x)⟩

def wordSetEquiv (N : ℕ) : SpinWord N ≃ Finset (Fin N) where
  toFun := upSet
  invFun := fun s i => decide (i ∈ s)
  left_inv := by
    intro x
    funext i
    cases h : x i <;> simp [upSet, h]
  right_inv := by
    intro s
    ext i
    simp [upSet]

private def fiber_equiv (N : ℕ) (k : Weight N) :
    {x : SpinWord N // weight x = k} ≃ {s : Finset (Fin N) // s.card = k.val} := by
  apply Equiv.subtypeEquiv (wordSetEquiv N)
  intro x
  change weight x = k ↔ (upSet x).card = k.val
  exact Fin.ext_iff

theorem weight_card (N : ℕ) (k : Weight N) :
    Fintype.card {x : SpinWord N // weight x = k} = N.choose k.val := by
  rw [Fintype.card_congr (fiber_equiv N k)]
  simp

theorem weight_surjective (N : ℕ) : Function.Surjective (weight (N:=N)) := by
  intro k
  have h : 0 < Fintype.card {x : SpinWord N // weight x = k} := by
    rw [weight_card]
    exact Nat.choose_pos (by omega)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
  exact ⟨x.val,x.property⟩

noncomputable def weightNorm (N : ℕ) (k : Weight N) : ℝ :=
  Real.sqrt (N.choose k.val : ℝ)

theorem weightNorm_pos (N : ℕ) (k : Weight N) : 0 < weightNorm N k := by
  apply Real.sqrt_pos.2
  exact_mod_cast (Nat.choose_pos (by omega : k.val ≤ N))

theorem weightNorm_sq (N : ℕ) (k : Weight N) :
    weightNorm N k ^ 2 = (N.choose k.val : ℝ) :=
  Real.sq_sqrt (by positivity)

noncomputable def weightFrame (N : ℕ) : Matrix (SpinWord N) (Weight N) ℂ :=
  fun x k => if weight x = k then ((weightNorm N k : ℂ)⁻¹) else 0

theorem weightFrame_adjoint_mul (N : ℕ) :
    (weightFrame N)ᴴ * weightFrame N = 1 := by
  classical
  ext k l
  rw [Matrix.mul_apply]
  by_cases hkl : k = l
  · subst l
    have hn : (weightNorm N k : ℂ) ≠ 0 := by
      exact_mod_cast (weightNorm_pos N k).ne'
    have hf : ∀ x : SpinWord N,
        ((weightFrame N)ᴴ k x) * weightFrame N x k =
          if weight x = k then ((weightNorm N k : ℂ) ^ 2)⁻¹ else 0 := by
      intro x
      rw [Matrix.conjTranspose_apply]
      by_cases hx : weight x = k
      · simp [weightFrame,hx,pow_two]
      · simp [weightFrame,hx]
    simp_rw [hf]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, Matrix.one_apply_eq]
    have hc : (Finset.univ.filter fun x : SpinWord N => weight x = k).card = N.choose k.val := by
      rw [← Fintype.card_subtype]
      exact weight_card N k
    rw [hc]
    have hs : (weightNorm N k : ℂ)^2 = (N.choose k.val : ℂ) := by
      exact_mod_cast weightNorm_sq N k
    rw [← hs, mul_inv_cancel₀ (pow_ne_zero _ hn)]
  · rw [Matrix.one_apply_ne hkl]
    apply Finset.sum_eq_zero
    intro x _
    rw [Matrix.conjTranspose_apply]
    by_cases hx : weight x = k
    · have hy : weight x ≠ l := fun h => hkl (hx.symm.trans h)
      simp [weightFrame,hy]
    · simp [weightFrame,hx]


end Fredkin
