import HookProb
namespace Ant.Site
open Finset
noncomputable section
def viaPort (b : Bool) (k t h : ℕ) (top : Bool) (ω : Env) :=
  ∃ l i j : Point, l.1 = 0 ∧ i.1 = k ∧ j.1 = (k:ℤ)+t ∧
    (if top then 2*i.2 ≤ h else (h:ℤ) ≤ 2*i.2) ∧
    trail b (mask (axisBox (k+t) h) b ω) l i ∧ trail b (mask (offBox k t h) b ω) i j
theorem lastPort {b : Bool} {k t h : ℕ} {ω : Env} (a : axisCross b (k+t) h ω) :
    viaPort b k t h true ω ∨ viaPort b k t h false ω := by
  obtain ⟨l,j,e,f,r⟩ := a
  have u : ∃ i : Point, i.1 = k ∧ trail b (mask (axisBox (k+t) h) b ω) l i ∧
      trail b (mask (offBox k t h) b ω) i j := by
    have m : (k:ℤ) ≤ j.1 := by omega
    clear f
    have z (x : Point) (d : mask (axisBox (k+t) h) b ω x = b) (w : (k:ℤ) ≤ x.1) :
        mask (offBox k t h) b ω x = b := by
      obtain ⟨y,p⟩ := rawMark d
      have v : x ∈ offBox k t h := by
        simp only [axisBox,offBox,mem_product,mem_Icc] at y ⊢; omega
      simp [mask,v,p]
    induction r with
    | start d => exact ⟨l,by omega,.start d,.start (z l d m)⟩
    | @more x y q p d ih =>
      by_cases g : (k:ℤ) ≤ x.1
      · obtain ⟨i,v,o,s⟩ := ih g
        exact ⟨i,v,o,s.more p (z y d m)⟩
      have l := linkNear p
      unfold near at l
      exact ⟨y,by omega,q.more p d,.start (z y d m)⟩
  obtain ⟨i,w,o,s⟩ := u
  rcases le_total (2*i.2) (h:ℤ) with c|c
  · exact .inl ⟨l,i,j,e,w,by omega,c,o,s⟩
  · exact .inr ⟨l,i,j,e,w,by omega,c,o,s⟩
#print axioms lastPort
end
end Ant.Site
