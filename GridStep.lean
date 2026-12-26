import GridSquare
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {i j : Point}
theorem diagParts (u : inside B i) (v : inside B j) (n : near i j 1)
    (e : i ≠ j) (a : ¬ adj i j) :
    ∃ k, inside B k ∧ adj i k ∧ adj k j := by
  refine ⟨(i.1,j.2),?_⟩
  simp only [inside,near,Ne,Prod.ext_iff,adj] at *
  omega
abbrev V (B : Box) (C : Point → Prop) (f : Point → ℤ) := pot B (edge C f)
theorem jump (l : labels B b C f) (u : inside B i) (v : inside B j)
    (c : C i) (n : link (!b) i j) :
    V B C f j - V B C f i = f j - f i := by
  by_cases e : i = j
  · simp [e]
  by_cases a : adj i j
  · exact (grad (rimCurl l) (revEdge _ _) u v a).trans (by simp [edge,c])
  obtain ⟨k,w,d,r⟩ := diagParts u v (linkNear n) e a
  have x := grad (rimCurl l) (revEdge _ _) u w d
  have y := grad (rimCurl l) (revEdge _ _) w v r
  simp only [edge,c,true_or,if_true] at x
  unfold V
  by_cases z : C k ∨ C j
  · rw [edge,if_pos z] at y; omega
  rw [edge,if_neg z] at y
  have t := l k j ⟨w,(not_or.mp z).1,i,u,c,sideLink _ d⟩ ⟨v,(not_or.mp z).2,i,u,c,n⟩ (sideLink _ r)
  omega
theorem level (l : labels B b C f) (u : inside B i) (v : inside B j)
    (c : ¬ C i) (d : ¬ C j) (n : link b i j) : V B C f i = V B C f j := by
  by_cases e : i = j
  · rw [e]
  by_cases a : adj i j
  · have m := grad (rimCurl l) (revEdge _ _) u v a
    simp [edge,c,d] at m
    exact (sub_eq_zero.mp m).symm
  obtain ⟨k,w,r,s⟩ := diagParts u v (linkNear n) e a
  have x := grad (rimCurl l) (revEdge _ _) u w r
  have y := grad (rimCurl l) (revEdge _ _) w v s
  unfold V
  by_cases z : C k
  · have t := l i j ⟨u,c,k,w,z,linkRev (sideLink _ r)⟩ ⟨v,d,k,w,z,sideLink _ s⟩ n
    simp [edge,z] at x y
    omega
  simp [edge,c,d,z] at x y
  omega
#print axioms level
end
end Ant.Site.Grid
