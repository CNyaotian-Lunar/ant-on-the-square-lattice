import GridCurl
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
theorem sideLink {i j : Point} (b : Bool) (a : adj i j) : link b i j := by
  cases b
  · exact linkNear (b := true) a
  · exact a
theorem pairLabel (l : labels B b C f) {i j k m : Point}
    (u : inside B i) (v : inside B j) (w : inside B k) (z : inside B m)
    (a : adj i j) (d : adj j k) (e : adj k m)
    (h : C i) (t : ¬ C j) (r : ¬ C k) (s : C m) : f j = f k :=
  l _ _ ⟨v,t,i,u,h,sideLink _ a⟩ ⟨w,r,m,z,s,linkRev (sideLink _ e)⟩ (sideLink _ d)
set_option maxHeartbeats 1500000 in
theorem rimCurl (l : labels B b C f) : Curl B (edge C f) := by
  intro x y a d e g
  have u0 : inside B (x,y) := by simp only [inside]; omega
  have u1 : inside B (x+1,y) := by simp only [inside]; omega
  have u2 : inside B (x+1,y+1) := by simp only [inside]; omega
  have u3 : inside B (x,y+1) := by simp only [inside]; omega
  have p0 := pairLabel l u0 u1 u2 u3 (by simp [adj]) (by simp [adj]) (by simp [adj])
  have q0 : C (x,y) → ¬ C (x+1,y) → ¬ C (x,y+1) → ¬ C (x+1,y+1) → f (x+1,y) = f (x,y+1) := by
    intro h t r s
    apply corner l u0 u1 u3 (by simp [near]) (by simp [adj]) (by simp [adj]) h t r
    · simp only [inside]; omega
    · convert s using 2 <;> congr 1 <;> ring
  have p1 := pairLabel l u1 u2 u3 u0 (by simp [adj]) (by simp [adj]) (by simp [adj])
  have q1 : C (x+1,y) → ¬ C (x+1,y+1) → ¬ C (x,y) → ¬ C (x,y+1) → f (x+1,y+1) = f (x,y) := by
    intro h t r s
    apply corner l u1 u2 u0 (by simp [near]) (by simp [adj]) (by simp [adj]) h t r
    · simp only [inside]; omega
    · convert s using 2 <;> congr 1 <;> ring
  have p2 := pairLabel l u2 u3 u0 u1 (by simp [adj]) (by simp [adj]) (by simp [adj])
  have q2 : C (x+1,y+1) → ¬ C (x,y+1) → ¬ C (x+1,y) → ¬ C (x,y) → f (x,y+1) = f (x+1,y) := by
    intro h t r s
    apply corner l u2 u3 u1 (by simp [near]) (by simp [adj]) (by simp [adj]) h t r
    · simp only [inside]; omega
    · convert s using 2 <;> congr 1 <;> ring
  have p3 := pairLabel l u3 u0 u1 u2 (by simp [adj]) (by simp [adj]) (by simp [adj])
  have q3 : C (x,y+1) → ¬ C (x,y) → ¬ C (x+1,y+1) → ¬ C (x+1,y) → f (x,y) = f (x+1,y+1) := by
    intro h t r s
    apply corner l u3 u0 u2 (by simp [near]) (by simp [adj]) (by simp [adj]) h t r
    · simp only [inside]; omega
    · convert s using 2 <;> congr 1 <;> ring
  unfold edge
  by_cases h0 : C (x,y) <;> by_cases h1 : C (x+1,y) <;> by_cases h2 : C (x+1,y+1) <;> by_cases h3 : C (x,y+1) <;>
    simp only [h0,h1,h2,h3,not_true_eq_false,not_false_eq_true,or_true,true_or,false_or,or_false,if_true,if_false,true_implies,false_implies] at p0 p1 p2 p3 q0 q1 q2 q3 ⊢ <;> omega
#print axioms rimCurl
end
end Ant.Site.Grid
