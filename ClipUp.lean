import Stretch
namespace Ant.Site
noncomputable section
def upShift (a : ℤ) (z : Point) : Point := (z.2,z.1+a)
def upPt (a : ℤ) (z : Point) : Point := (z.2-a,z.1)
theorem rawMark {s : Finset Point} {b : Bool} {ω : Env} {i : Point} (a : mask s b ω i = b) :
    i ∈ s ∧ ω i = b := by
  by_cases e : i ∈ s
  · simpa [mask,e] using a
  · cases b <;> simp [mask,e] at a
theorem clipUp {w h m : ℕ} {ω : Env} {b : Bool} {x y : Point} {a : ℤ}
    (t : trail b (mask (axisBox w h) b ω) x y)
    (l : x.2 < a) (r : a+m < y.2) :
    axisCross b m w (ω ∘ upShift a) := by
  let η := mask (axisBox m w) b (ω ∘ upShift a)
  have q (z : Point) (e : mask (axisBox w h) b ω z = b)
      (u : a ≤ z.2) (v : z.2 ≤ a+m) : η (upPt a z) = b := by
    obtain ⟨i,j⟩ := rawMark e
    have k : upPt a z ∈ axisBox m w := by
      simp only [axisBox,Finset.mem_product,Finset.mem_Icc,upPt] at i ⊢; omega
    simp only [η,mask,if_pos k]
    simp [upShift,upPt,j]
  suffices z : axisCross b m w (ω ∘ upShift a) ∨ y.2 < a ∨
      (y.2 < a+m ∧ ∃ u : Point, u.1 = 0 ∧ trail b η u (upPt a y)) by
    rcases z with e|e|e
    · exact e
    · omega
    · omega
  clear r
  induction t with
  | start => exact .inr (.inl l)
  | @more i j _ d e ih =>
    by_cases v : j.2 < a
    · exact .inr (.inl v)
    have p := linkNear d
    unfold near at p
    rcases ih with g|g
    · exact .inl g
    have u : j.2 ≤ a+m := by rcases g with z|z <;> omega
    have k : ∃ v : Point, v.1 = 0 ∧ trail b η v (upPt a j) := by
      rcases g with z|⟨_,v',l',t'⟩
      · exact ⟨_,by simp only [upPt]; omega,.start (q j e (by omega) u)⟩
      exact ⟨v',l',t'.more (by simpa [upPt,link,near,adj,and_comm,add_comm] using d)
        (q j e (by omega) u)⟩
    rcases u.eq_or_lt with z|z
    · obtain ⟨v',l',t'⟩ := k
      exact .inl ⟨v',_,l',by simp only [upPt]; omega,t'⟩
    exact .inr (.inr ⟨z,k⟩)
#print axioms clipUp
end
end Ant.Site
