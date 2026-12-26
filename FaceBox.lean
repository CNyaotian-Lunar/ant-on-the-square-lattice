import HarrisEvent
namespace Ant.Site
open Finset
noncomputable section
inductive Face where | east | west | north | south
def side (x y : Point) : Face → ℤ
| .east => y.1-x.1
| .west => x.1-y.1
| .north => y.2-x.2
| .south => x.2-y.2
theorem sideStep (x : Point) {y z : Point} {b : Bool} (l : link b y z) (f : Face) :
    side x z f ≤ side x y f + 1 := by
  have a := linkNear l
  unfold near at a
  cases f <;> simp only [side] <;> omega
theorem faceAt {x y : Point} {r : ℕ} (a : radius x y = r) :
    ∃ f : Face, side x y f = r := by
  unfold radius at a
  by_cases h : y.1-x.1 = r
  · exact ⟨.east,h⟩
  by_cases k : x.1-y.1 = r
  · exact ⟨.west,k⟩
  by_cases u : y.2-x.2 = r
  · exact ⟨.north,u⟩
  exact ⟨.south,by simp only [side]; omega⟩
theorem firstFace {x y : Point} {b : Bool} {ω : Env} {r : ℕ} (h : trail b ω x y) :
    (radius x y < r ∧ trail b (mask (block x r) b ω) x y) ∨
    ∃ z, radius x z = r ∧ trail b (mask (block x r) b ω) x z := by
  induction h with
  | start a =>
    have t : trail b (mask (block x r) b ω) x x := .start (by simp [mask,inBlock,near,a])
    by_cases k : r = 0
    · exact .inr ⟨x,by simp [radius,k],t⟩
    exact .inl ⟨by simp [radius]; omega,t⟩
  | @more u v _ l a ih =>
    rcases ih with ⟨m,t⟩|e
    · have i := linkNear l
      have q : radius x v ≤ r := by unfold radius near at *; omega
      have w : v ∈ block x r := by rw [inBlock]; unfold radius near at *; omega
      have z := t.more l (by simp [mask,w,a])
      rcases q.eq_or_lt with e|e
      · exact .inr ⟨_,e,z⟩
      · exact .inl ⟨e,z⟩
    · exact .inr e
#print axioms firstFace
end
end Ant.Site
