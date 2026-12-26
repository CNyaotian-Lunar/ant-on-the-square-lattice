import FoldSafe
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
open Finset
variable {n : ℕ} {ω η : Env}
theorem rimStep (u : inside B i) (v : inside B j) (p : C i) (q : ¬ C j)
    (t : link b i j) : ∃ z, rim B b C z ∧ (z = j ∨ link b z j) := by
  by_cases a : adj i j
  · exact ⟨_,⟨v,q,i,u,p,sideLink _ a⟩,.inl rfl⟩
  obtain ⟨k,w,l,r⟩ := diagParts u v (linkNear t) (fun e => q (e ▸ p)) a
  by_cases s : C k
  · exact ⟨_,⟨v,q,k,w,s,sideLink _ r⟩,.inl rfl⟩
  exact ⟨k,⟨w,s,i,u,p,sideLink _ l⟩,.inr (sideLink _ r)⟩
theorem basinFloor (h : i ∈ wide n) (e : i.2 = 0) :
    ∃ z, basin n b ω z ∧ link b z (foldAt n i) := by
  let z : Point := ((foldAt n i).1,-1)
  have a : inside (small n) z := by
    have m := foldMem h
    simp only [inside,small,z] at m ⊢
    omega
  exact ⟨z,wet a rfl (fun _ t l => wet ((inner n).sub _ t) l (grounded (soil n b ω) b)),
    sideLink _ (by simp [adj,z,foldAt,e])⟩
theorem freshStart (t : Path b (within (wide n) b η) i j) (e : i.2 = 0)
    (a : ¬ basin n b ω (foldAt n j)) :
    ∃ x z, Path b (fresh n b ω η) x j ∧ sand n b ω z ∧ (z = foldAt n x ∨ link b z (foldAt n x)) := by
  have r (u v : Point) (m : within (wide n) b η v) (h : basin n b ω u)
      (d : ¬ basin n b ω (foldAt n v)) (l : link b u (foldAt n v)) :
      ∃ x z, Path b (fresh n b ω η) x v ∧ sand n b ω z ∧ (z = foldAt n x ∨ link b z (foldAt n x)) := by
    obtain ⟨z,k,f⟩ := rimStep h.last.1 (foldMem m.1) h d l
    exact ⟨v,z,.start ⟨m,d⟩,k,f⟩
  induction t with
  | start m =>
    obtain ⟨z,h,l⟩ := basinFloor (b := b) (ω := ω) m.1 e
    exact r _ _ m h a l
  | @more u v t l m ih =>
    by_cases k : basin n b ω (foldAt n u)
    · exact r _ _ m k a (foldStep n l)
    obtain ⟨x,z,s,y,d⟩ := ih k
    exact ⟨x,z,s.more l ⟨m,a⟩,y,d⟩
#print axioms freshStart
end
end Ant.Site.Grid
