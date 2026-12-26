import EasyLower
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem axisTrace {w h : ℕ} {b : Bool} {ω : Env} {u v : Point}
    (t : trail b (mask (axisBox w h) b ω) u v) :
    traceOn (fun i => i ∈ axisBox w h ∧ ω i = b) (link b) u v := by
  have k (i) (a : mask (axisBox w h) b ω i = b) : i ∈ axisBox w h ∧ ω i = b := by
    by_cases z : i ∈ axisBox w h
    · simpa [mask,z] using a
    · cases b <;> simp [mask,z] at a
  induction t with
  | start a => exact .start (k _ a)
  | more _ l a ih => exact ih.more l (k _ a)
theorem axisExclude {w h : ℕ} {ω : Env} (a : axisCross false w h ω)
    (g : axisCross true h w (ω ∘ Prod.swap)) : False := by
  obtain ⟨u,v,l,r,k⟩ := a
  obtain ⟨x,y,q,s,t⟩ := g
  have z : trail true (mask (axisBox w h) true ω) x.swap y.swap := by
    apply trailMap _ _ t
    · intro i j e; simpa [link,adj,add_comm] using e
    · intro i e; simpa [axisBox,and_comm] using e
  apply fluxExclude (axisTrace z) (axisTrace k)
  · rintro i j e m rfl
    exact (by decide : true ≠ false) (e.2.symm.trans m.2)
  · rintro i ⟨e,_⟩
    rw [l,r]
    exact (mem_Icc.mp (mem_product.mp e).1)
  · rintro i ⟨e,_⟩
    simp only [Prod.snd_swap,q,s]
    exact (mem_Icc.mp (mem_product.mp e).2)
theorem axisDual (p : unitInterval) (w h : ℕ) :
    prob p (axisCross false w h) + prob p (axisCross true h w) ≤ 1 := by
  have e := mapBound (p := p) (axisLocal true h w) (T := Prod.swap) Prod.swap_injective
    (Q := fun ω => ¬axisCross false w h ω) (fun _ t a => axisExclude a t)
  rw [(negGain p (axisLocal false w h)).1] at e
  linarith
#print axioms axisDual
end
end Ant.Site
