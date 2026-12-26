import MarkedEdges
namespace Ant.Site
open Finset
noncomputable section
def row (N : ℕ) (ω : Env) (f : Point → ℤ) (j : ℕ) :=
  ∑ i ∈ range (N-1), line N ω f (i,j) (i+1,j)
theorem rowStep {N : ℕ} {ω : Env} {f : Point → ℤ} (h : sep N ω f)
    (left : ∀ j : ℕ, j < N → f (0,j) = 0)
    (right : ∀ j : ℕ, j < N → f (((N-1:ℕ):ℤ),j) = 1)
    (j : ℕ) (hj : j+1 < N) : row N ω f j = row N ω f (j+1) := by
  let v := fun i : ℕ => line N ω f (i,j) (i,j+1)
  have z := sum_congr (s₁ := range (N-1)) rfl (fun i hi =>
    curl h i j (by have := mem_range.mp hi; omega) hj)
  rw [sum_add_distrib,sum_add_distrib] at z
  have t := sum_range_sub v (N-1)
  rw [sum_sub_distrib] at t
  have a : v 0 = 0 := by
    unfold v line
    simp only [Nat.cast_zero,← Nat.cast_succ,left j (by omega),left (j+1) hj,sub_self,ite_self]
  have b : v (N-1) = 0 := by
    unfold v line
    simp only [← Nat.cast_succ,right j (by omega),right (j+1) hj,sub_self,ite_self]
  rw [a,b,sub_zero,sub_eq_zero] at t
  unfold row
  unfold v at t
  simp only [Nat.cast_succ] at t ⊢
  linarith
theorem footMark {N i : ℕ} {ω : Env} (hi : i < N)
    (h : ω (i,0) = false) : mark N ω (i,0) :=
  ⟨_,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,.start h⟩
theorem rowStart {N : ℕ} {ω : Env} {f : Point → ℤ} (h : sep N ω f) :
    row N ω f 0 = f (((N-1:ℕ):ℤ),0) - f (0,0) := by
  unfold row
  have t := sum_range_sub (fun i : ℕ => f (i,0)) (N-1)
  simp only [Nat.cast_zero,Nat.cast_succ] at t ⊢
  rw [← t]
  apply sum_congr rfl
  intro i hi
  have l := mem_range.mp hi
  unfold line
  split
  · rfl
  rename_i u
  have a : ω (i,0) = true := by
    cases e : ω (i,0)
    · exact False.elim (u (.inl (footMark (by omega) e)))
    · rfl
  have b : ω (i+1,0) = true := by
    cases e : ω (i+1,0)
    · apply False.elim
      apply u
      right
      rw [← Nat.cast_succ]
      apply footMark (by omega)
      simpa using e
    · rfl
  rw [h _ (by simp [square];omega) _ (by simp [square];omega)
    (by simp [adj]) a b,sub_self]
#print axioms rowStart
#print axioms rowStep
end
end Ant.Site
