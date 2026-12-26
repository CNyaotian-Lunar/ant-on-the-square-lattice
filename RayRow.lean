import BandCritical
namespace Ant.Site
open Finset
noncomputable section
def clearRay (ω : Env) := ∀ i : ℕ, ¬spans false ((i:ℤ),0) i ω
theorem unmarked {ω : Env} (a : clearRay ω) (N j : ℕ) : ¬mark N ω (0,j) := by
  rintro ⟨y,m,t⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact a i ⟨_,(unlitTrail _ _ _).mpr t,by simp [radius]⟩
theorem rayStep {N : ℕ} {ω : Env} {f : Point → ℤ} (h : sep N ω f)
    (left : clearRay ω)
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
    simp only [Nat.cast_zero,← Nat.cast_succ,unmarked left N j,unmarked left N (j+1),or_self,if_false]
  have b : v (N-1) = 0 := by
    unfold v line
    simp only [← Nat.cast_succ,right j (by omega),right (j+1) hj,sub_self,ite_self]
  rw [a,b,sub_zero,sub_eq_zero] at t
  unfold row
  unfold v at t
  simp only [Nat.cast_succ] at t ⊢
  linarith

theorem rayContradiction {ω : Env} (a : clearRay ω) {f : Point → ℤ}
    (t : f (0,0) = 0) (N : ℕ) (h : sep (N+1) ω f)
    (right : ∀ j : ℕ, j < N+1 → f (N,j) = 1)
    (top : ∀ i : ℕ, i < N+1 → f (i,N) = 1) : False := by
  have m (j : ℕ) (hj : j ≤ N) : row (N+1) ω f j = row (N+1) ω f 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (rayStep h a right j (by omega)).symm.trans (ih (by omega))
  have l := m N le_rfl
  rw [rowStart h,t,Nat.add_sub_cancel,show f (N,0) = 1 by simpa using right 0 (by omega)] at l
  have k : row (N+1) ω f N = 0 := by
    unfold row
    apply sum_eq_zero
    intro i hi
    have d := mem_range.mp hi
    simp only [line,← Nat.cast_succ,top i (by omega),top (i+1) (by omega),sub_self,ite_self]
  omega
#print axioms rayContradiction
end
end Ant.Site
