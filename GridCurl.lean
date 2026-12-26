import GridPot
namespace Ant.Site.Grid
open Classical
noncomputable section
def edge (C : Point → Prop) (f : Point → ℤ) (i j : Point) :=
  if C i ∨ C j then f j - f i else 0
def rim (B : Box) (b : Bool) (C : Point → Prop) (i : Point) :=
  inside B i ∧ ¬ C i ∧ ∃ z, inside B z ∧ C z ∧ link (!b) z i
def labels (B : Box) (b : Bool) (C : Point → Prop) (f : Point → ℤ) :=
  ∀ i j, rim B b C i → rim B b C j → link b i j → f i = f j
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
theorem revEdge (C : Point → Prop) (f : Point → ℤ) (i j : Point) :
    edge C f i j = -edge C f j i := by
  by_cases a : C i ∨ C j
  · simp [edge,a,a.symm]
  · simp [edge,not_or.mp a]
theorem corner (l : labels B b C f) {x y z : Point}
    (u : inside B x) (v : inside B y) (w : inside B z)
    (yz : near y z 1) (a : adj x y) (d : adj x z) (k : C x) (p : ¬ C y) (q : ¬ C z)
    (m : inside B (y.1+z.1-x.1,y.2+z.2-x.2)) (nt : ¬ C (y.1+z.1-x.1,y.2+z.2-x.2)) : f y = f z := by
  cases b
  · exact l _ _ ⟨v,p,x,u,k,a⟩ ⟨w,q,x,u,k,d⟩ yz
  · have r : rim B true C y := ⟨v,p,x,u,k,linkNear (b := true) a⟩
    have s : rim B true C z := ⟨w,q,x,u,k,linkNear (b := true) d⟩
    let t : Point := (y.1+z.1-x.1,y.2+z.2-x.2)
    have e : ¬ C t := nt
    · by_cases g : y = z
      · rw [g]
      have o : rim B true C t := ⟨m,e,x,u,k,by
        simp only [link,Bool.not_true,Bool.false_eq_true,if_false,near,t]
        simp only [adj,Prod.ext_iff] at a d g
        omega⟩
      exact (l _ _ r o (by simp [link,adj,t]; unfold adj at d; omega)).trans
        (l _ _ o s (by simp [link,adj,t]; unfold adj at a; omega))
#print axioms corner
end
end Ant.Site.Grid
