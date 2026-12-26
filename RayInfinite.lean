import RayRow
namespace Ant.Site
open Finset
noncomputable section
theorem rayInfinite {ω : Env} (h : clearRay ω) :
    (cluster (fun i => ω i = true)).Infinite := by
  classical
  rw [escapeFin]
  intro s
  by_contra d
  have root : ω origin = true := by
    cases z : ω origin
    · exact (h 0 ⟨origin,.start (by simpa [origin] using z),Nat.zero_le _⟩).elim
    · rfl
  let f := fun i => if trail true ω origin i then (0:ℤ) else 1
  have t : f (0,0) = 0 := if_pos (trail.start root)
  let N := s.sup (radius origin) + 1
  have sepF : sep (N+1) ω f := by
    intro x _ y _ a l r
    have e : trail true ω origin x ↔ trail true ω origin y :=
      ⟨fun u => u.more a r,fun u => u.more (linkRev (b := true) a) l⟩
    unfold f
    simp only [e]
  have outside (i : Point) (v : N ≤ radius origin i) : f i = 1 := by
    apply if_neg
    intro r
    apply d
    exact ⟨i,fun m => (Nat.not_succ_le_self _) (v.trans (le_sup (f := radius origin) m)),
      (litTrail _ _ _).mp r⟩
  apply rayContradiction h t N sepF
  · intro j _
    exact outside _ (by simp [radius,origin])
  · intro i _
    exact outside _ (by simp [radius,origin])
#print axioms rayInfinite
end
end Ant.Site
