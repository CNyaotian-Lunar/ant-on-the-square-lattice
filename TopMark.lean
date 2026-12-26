import Rows
namespace Ant.Site
open Finset
noncomputable section
theorem bottomToTop {N : ℕ} {ω : Env} (hn : 0 < N) (h : ¬ crosses N ω ∅) :
    ∃ i : ℤ, mark N ω (i,((N-1:ℕ):ℤ)) := by
  classical
  unfold crosses at h
  push_neg at h
  obtain ⟨S,l,r,k⟩ := h
  let f := fun x => if x ∈ S then (0:ℤ) else 1
  have cut : sep N ω f := by
    intro x hx y hy e a b
    by_cases u : x ∈ S <;> by_cases v : y ∈ S <;> simp [f,u,v]
    · exact k x hx y hy u v (by simp) (by simp) a b e
    · have z : adj y x := by unfold adj at *; omega
      exact k y hy x hx v u (by simp) (by simp) b a z
  have left (j : ℕ) (hj : j < N) : f (0,j) = 0 :=
    if_pos (l _ (by simp [square];omega) rfl)
  have right (j : ℕ) (hj : j < N) : f (((N-1:ℕ):ℤ),j) = 1 :=
    if_neg (r _ (by simp [square];omega) (by dsimp;omega))
  have t (j : ℕ) (hj : j < N) : row N ω f j = 1 := by
    induction j with
    | zero =>
      have a := left 0 hn
      have b := right 0 hn
      simp only [Nat.cast_zero] at a b
      rw [rowStart cut,a,b,sub_zero]
    | succ j ih => rw [← rowStep cut left right j hj, ih (by omega)]
  by_contra! z
  have w := t (N-1) (by omega)
  simp [row,line,z] at w

theorem missArm {N : ℕ} {ω : Env} (hn : 0 < N) (h : ¬ crosses N ω ∅) :
    ∃ x ∈ foot N, reaches ω x N := by
  obtain ⟨i,x,hx,k⟩ := bottomToTop hn h
  refine ⟨x,hx,?_⟩
  rcases le_or_gt N 1 with a|a
  · exact Or.inl a
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact Or.inr ⟨_,k,by simp only [near]; omega⟩
#print axioms missArm
end
end Ant.Site
