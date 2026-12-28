import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Matrix LinearMap
namespace AntLS
variable {I J : Type*} [Fintype I] [Fintype J]

private theorem definite (w v : I → ℚ) (hw : ∀ i, 0 < w i)
    (h : (fun i => w i * v i) ⬝ᵥ v = 0) : v = 0 := by
  have hn : ∀ i ∈ Finset.univ, 0 ≤ w i * v i * v i := by
    intro i _
    rw [mul_assoc]
    exact mul_nonneg (hw i).le (mul_self_nonneg _)
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h i (Finset.mem_univ i)
  simpa [(hw i).ne'] using hi

theorem normal (A : Matrix I J ℚ) (w b : I → ℚ) (hw : ∀ i, 0 < w i) :
    ∃ x : J → ℚ, Aᵀ *ᵥ (fun i => w i * ((A *ᵥ x) i - b i)) = 0 := by
  classical
  let T := Aᵀ.mulVecLin
  let S := LinearMap.range T
  let D := (Matrix.diagonal w).mulVecLin
  let F : S →ₗ[ℚ] S := (T.comp (D.comp A.mulVecLin)).restrict
    (fun x _ => ⟨D (A.mulVecLin x), rfl⟩)
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : Aᵀ *ᵥ (diagonal w *ᵥ (A *ᵥ x.val)) = 0 :=
      congrArg Subtype.val hx
    have hv : A *ᵥ x.val = 0 := by
      apply definite w _ hw
      have hd : (fun i => w i * (A *ᵥ x.val) i) = diagonal w *ᵥ (A *ᵥ x.val) :=
        funext fun i => by rw [mulVec_diagonal]
      rw [hd, dotProduct_mulVec, ← mulVec_transpose, hz, zero_dotProduct]
    apply Subtype.ext
    change x.val = 0
    apply definite (fun _ => 1) _ (fun _ => zero_lt_one)
    obtain ⟨y, hy⟩ := x.property
    change Aᵀ *ᵥ y = x.val at hy
    simp only [one_mul]
    calc
      x.val ⬝ᵥ x.val = (Aᵀ *ᵥ y) ⬝ᵥ x.val := by rw [hy]
      _ = 0 := by rw [mulVec_transpose, ← dotProduct_mulVec, hv, dotProduct_zero]
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi ⟨T (D b), D b, rfl⟩
  have he : Aᵀ *ᵥ (diagonal w *ᵥ (A *ᵥ x.val)) = Aᵀ *ᵥ (diagonal w *ᵥ b) :=
    congrArg Subtype.val hx
  refine ⟨x.val, ?_⟩
  have hd : (fun i => w i * ((A *ᵥ x.val) i - b i)) = diagonal w *ᵥ ((A *ᵥ x.val) - b) :=
    funext fun i => by rw [mulVec_diagonal]; rfl
  rw [hd, mulVec_sub, mulVec_sub, he, sub_self]

noncomputable def cost (A : Matrix I J ℚ) (w b : I → ℚ) (x : J → ℝ) : ℝ :=
  ∑ i, (w i : ℝ) * ((∑ j, (A i j : ℝ) * x j) - (b i : ℝ)) ^ 2

theorem rational_min (A : Matrix I J ℚ) (w b : I → ℚ) (hw : ∀ i, 0 < w i) :
    ∃ (x : J → ℚ) (q : ℚ), cost A w b (fun j => x j) = (q : ℝ) ∧
      ∀ y : J → ℝ, (q : ℝ) ≤ cost A w b y := by
  obtain ⟨x,hx⟩ := normal A w b hw
  let r : I → ℚ := fun i => (A *ᵥ x) i - b i
  refine ⟨x, ∑ i, w i * r i ^ 2, ?_, ?_⟩
  · simp [cost, r, Matrix.mulVec, dotProduct, Rat.cast_sum]
  intro y
  let d : I → ℝ := fun i => ∑ j, (A i j : ℝ) * (y j - (x j : ℝ))
  have hh : ∀ j, ∑ i, (A i j : ℝ) * ((w i : ℝ) * (r i : ℝ)) = 0 := by
    intro j
    have hj : ∑ i, A i j * (w i * r i) = 0 := congrFun hx j
    simpa [Rat.cast_sum] using congrArg (fun z : ℚ => (z : ℝ)) hj
  have cross : ∑ i, (w i : ℝ) * (r i : ℝ) * d i = 0 := by
    simp only [d, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _ = (∑ i, (A i j : ℝ) * ((w i : ℝ) * (r i : ℝ))) * (y j - (x j : ℝ)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hh, zero_mul]
  have split : cost A w b y = ∑ i, ((w i : ℝ) * (r i : ℝ)^2 +
      2 * ((w i : ℝ) * (r i : ℝ) * d i) + (w i : ℝ) * d i ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    have he : (∑ j, (A i j : ℝ) * y j) - (b i : ℝ) = (r i : ℝ) + d i := by
      simp only [r, Matrix.mulVec, dotProduct, d, Rat.cast_sub, Rat.cast_sum,
        Rat.cast_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [he]
    ring
  rw [split, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    cross, mul_zero, add_zero]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (Rat.cast_nonneg.mpr (hw i).le) (sq_nonneg _)

end AntLS
#print axioms AntLS.rational_min
