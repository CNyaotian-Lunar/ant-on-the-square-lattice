import ConnectTrace
namespace Ant.Site
open Finset
noncomputable section
def offBox (k w h : ℕ) := Icc (k:ℤ) (k+w) ×ˢ Icc (0:ℤ) h
def shiftBox (k : ℕ) (z : Point) : Point := (z.1+k,z.2)
theorem shiftInjective (k : ℕ) : Function.Injective (shiftBox k) := by
  intro u v e; simpa [shiftBox,Prod.ext_iff] using e
theorem shiftTrail {k w h : ℕ} {x y : Point} {b : Bool} {ω : Env}
    (t : trail b (mask (axisBox w h) b (ω ∘ shiftBox k)) x y) :
    trail b (mask (offBox k w h) b ω) (shiftBox k x) (shiftBox k y) := by
  apply trailMap _ _ t
  · intro i j a; simpa [link,near,adj,shiftBox] using a
  · intro i e
    simp only [axisBox,offBox,shiftBox,mem_product,mem_Icc] at *
    omega
theorem overlap {b : Bool} {ω : Env} {k r t h : ℕ}
    (left : axisCross b (k+r) h ω)
    (right : axisCross b (r+t) h (ω ∘ shiftBox k))
    (bridge : axisCross b h r (ω ∘ (shiftBox k ∘ Prod.swap))) :
    axisCross b (k+r+t) h ω := by
  obtain ⟨d,e,l,u,p⟩ := left
  obtain ⟨i,j,m,v,q⟩ := right
  obtain ⟨x,y,a,c,z⟩ := bridge
  have g : trail b (mask (axisBox r h) b (ω ∘ shiftBox k)) x.swap y.swap := by
    apply trailMap (T := Prod.swap) _ _ z
    · intro s w l; simpa [link,adj,near,add_comm,and_comm] using l
    · intro s w; simpa [axisBox,and_comm] using w
  have f := shiftTrail g
  have s := shiftTrail q
  let R := axisBox (k+r+t) h
  have gR : offBox k r h ⊆ R := by
    intro w; simp only [R,axisBox,offBox,mem_product,mem_Icc]; omega
  have lR : axisBox (k+r) h ⊆ R := by
    intro w; simp only [R,axisBox,mem_product,mem_Icc]; omega
  have rR : offBox k (r+t) h ⊆ R := by
    intro w; simp only [R,axisBox,offBox,mem_product,mem_Icc]; omega
  have L := connectTrace f p (by
    intro w; simp only [offBox,mem_product,mem_Icc]; omega) (by
    intro w; simp only [axisBox,mem_product,mem_Icc,shiftBox,Prod.snd_swap]; omega) gR lR
  have H := connectTrace f s (by
    intro w; simp only [offBox,mem_product,mem_Icc,shiftBox]; omega) (by
    intro w; simp only [offBox,mem_product,mem_Icc,shiftBox,Prod.snd_swap]; omega) gR rR
  exact ⟨d,shiftBox k j,l,by simp only [shiftBox]; omega,(L.rev.join H).join (trailExpand s rR)⟩
#print axioms overlap
end
end Ant.Site
