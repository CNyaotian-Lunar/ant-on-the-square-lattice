import BandNet
namespace Ant.Site
open Finset
noncomputable section
attribute [local irreducible] meshAt
theorem findShell {b : Bool} {ω : Env} {u v : Point} {r : ℕ}
    (l : radius origin u ≤ r) (h : trail b ω u v) (a : r ≤ radius origin v) :
    ∃ z, radius origin z = r ∧ trail b ω u z := by
  induction h with
  | start t => exact ⟨_,le_antisymm l a,.start t⟩
  | @more i j t w k ih =>
    by_cases q : r ≤ radius origin i
    · exact ih q
    have y := linkNear w
    exact ⟨j,by unfold radius near at *; omega,t.more w k⟩
def covered (b : Bool) (n : ℕ) (ω : Env) := ∃ x ∈ mesh n, band b x n ω
theorem radTriangle (x y z : Point) : radius x z ≤ radius x y + radius y z := by
  unfold radius
  omega
theorem bandSplit {n : ℕ} (hn : 0 < n) {b : Bool} {ω η : Env}
    (h : band b origin (20*n) (splice (block origin (30*n)) ω η)) :
    covered b n ω ∧ covered b n η := by
  obtain ⟨u,m,v,t,r⟩ := h
  rw [inBlock] at m
  have mu : radius origin u ≤ 20*n := by unfold radius; unfold near at m; omega
  have l : radius origin u ≤ 40*n := by omega
  have a : 40*n ≤ radius origin v := by
    have := radTriangle u origin v
    have c : radius u origin ≤ 20*n := by unfold radius; unfold near at m; omega
    omega
  obtain ⟨z,j,p⟩ := findShell l t a
  have d : 4*n ≤ radius z u := by
    have := radTriangle origin u z
    have k : radius u z = radius z u := by unfold radius; omega
    omega
  constructor
  · obtain ⟨x,w,e⟩ := meshCover hn l
    refine ⟨x,w,u,e,spanLocal b u (4*n) (by omega) _ ω ?_ ⟨v,t,by omega⟩⟩
    intro i k
    have y : i ∈ block origin (30*n) := by
      rw [inBlock] at k ⊢
      unfold near at k m ⊢
      omega
    simp [splice,y]
  · obtain ⟨x,w,e⟩ := meshCover hn j.le
    refine ⟨x,w,z,e,spanLocal b z (4*n) (by omega) _ η ?_ ⟨u,p.rev,d⟩⟩
    intro i k
    have y : i ∉ block origin (30*n) := by
      rw [inBlock] at k ⊢
      have := radTriangle origin i z
      unfold radius at this j
      unfold near at k ⊢
      omega
    simp [splice,y]
#print axioms bandSplit
end
end Ant.Site
