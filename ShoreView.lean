import ShoreBox
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
open Finset
variable {n : ℕ} {ω η : Env}
def sight (n : ℕ) (b : Bool) (ω : Env) :=
  (axisBox (16*n) (17*n)).filter (viewed (big n) b (lit b ω))
theorem sightMem (a : viewed (big n) b (lit b ω) i) (u : 0 ≤ i.2) : i ∈ sight n b ω := by
  refine mem_filter.mpr ⟨?_,a⟩
  have z : inside (big n) i := a.elim (fun h => h.last.1) (fun h => h.1)
  simp only [axisBox,mem_product,mem_Icc,inside,big] at z ⊢; push_cast; omega
theorem sightStable (e : ∀ i ∈ sight n b ω, ω i = η i) :
    sight n b ω = sight n b η := by
  have a : ∀ z, viewed (big n) b (lit b ω) z → (lit b ω z ↔ lit b η z) := by
    intro z u
    by_cases h : 0 ≤ z.2
    · simp [lit,e z (sightMem u h)]
    · simp [lit,h]
  unfold sight
  congr 1
  exact stableView (soil n b ω) a
def sewn (n : ℕ) (b : Bool) (ω η : Env) := splice (sight n b ω) ω η
theorem shoreSewn (h : coastLine n b ω i) (η : Env) : sewn n b ω η i = b := by
  obtain ⟨a,d⟩ := coastMark h
  simp [sewn,splice,sightMem (n := n) (b := b) (ω := ω) (.inr h) a,d]
theorem portWitness (a : lowPort b n ω) :
    ∃ l x y : Point, l.1 = 0 ∧ x.1 = 2*n ∧ 2*x.2 ≤ 17*(n:ℤ) ∧ y.1 = 16*n ∧
    Path b (coastLine n b ω) l x ∧ Path b (sand n b ω) x y := by
  obtain ⟨l,i,j,u,v,w,t,p,q⟩ := a
  have r : west (big n) b (lit b ω) i := by
    refine ⟨l,u,lift (asPath p) ?_⟩
    rintro z ⟨m,e⟩
    simp only [axisBox,mem_product,mem_Icc] at m; push_cast at m
    exact ⟨by simp only [inside,big]; omega,m.2.1,e⟩
  have h : Path b (fun z => inside (small n) z ∧ lit b ω z) i j := by
    apply lift (asPath q)
    rintro z ⟨m,e⟩
    simp only [offBox,mem_product,mem_Icc] at m; push_cast at m
    exact ⟨by simp only [inside,small]; omega,m.2.1,e⟩
  obtain ⟨x,y,d,k,s,⟨z,c,m⟩,f⟩ := lowBeach (inner n) (soil n b ω) h r
  simp only [if_true] at t
  push_cast at v w t
  exact ⟨z,x,y,c,by omega,by omega,by omega,m,f⟩
#print axioms portWitness
end
end Ant.Site.Grid
