import Pool
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
def west (B : Box) (b : Bool) (P : Point → Prop) (i : Point) :=
  ∃ j, j.1 = B.l ∧ Path b (fun z => inside B z ∧ P z) j i
def bottom (B : Box) (b : Bool) (P : Point → Prop) :=
  pool B b (fun z => ¬ west B b P z)
def shore (B : Box) (b : Bool) (P : Point → Prop) :=
  bank B b (fun z => ¬ west B b P z)
def Ground (B : Box) (P : Point → Prop) := ∀ i, inside B i → i.2 = B.d → ¬ P i
theorem grounded (g : Ground B P) (b : Bool) (i : Point) (a : inside B i) (u : i.2 = B.d) :
    ¬ west B b P i := by
  rintro ⟨_,_,t⟩; exact g _ a u t.last.2
theorem coast (h : shore B b P i) : west B b P i := not_not.mp (bankOut h)
theorem coastMark (h : shore B b P i) : P i := by
  obtain ⟨_,_,t⟩ := coast h; exact t.last.2
theorem westPath (h : Path b (fun z => inside B z ∧ P z) j i) (x : j.1 = B.l) :
    Path b (fun z => inside B z ∧ ¬ bottom B b P z) j i := by
  induction h with
  | start h => exact .start ⟨h.1,fun a => a.last.2 ⟨_,x,.start h⟩⟩
  | more t l e ih => exact ih.more l ⟨e.1,fun a => a.last.2 ⟨_,x,t.more l e⟩⟩
theorem coastPath (g : Ground B P) (h : shore B b P i) :
    ∃ j, j.1 = B.l ∧ Path b (shore B b P) j i := by
  obtain ⟨u,x,t⟩ := coast h
  have r := westPath t x
  obtain ⟨v,e,_,a,s⟩ := slide b (first r).1 (first r).2 (grounded g b)
  exact ⟨_,e.trans x,bankJoin (traceJoin s r) a h⟩
theorem noExit (u : bottom B b P i) (v : inside B j) (a : P i) (n : link b i j)
    (e : ¬ bottom B b P j) : False := by
  have m (z) (w : inside B z) (l : link (!b) i z) (k : link b i z) : bottom B b P z := by
    by_contra d
    obtain ⟨x,r,t⟩ := coast (B := B) (b := b) (P := P) (i := z) ⟨w,d,i,u.last.1,u,l⟩
    exact u.last.2 ⟨x,r,t.more (linkRev k) ⟨u.last.1,a⟩⟩
  by_cases d : adj i j
  · exact e (m j v (sideLink _ d) n)
  obtain ⟨k,w,l,r⟩ := diagParts u.last.1 v (linkNear n) (fun t => e (t ▸ u)) d
  have t := m k w (sideLink _ l) (sideLink _ l)
  obtain ⟨x,z,p⟩ := coast (B := B) (b := b) (P := P) (i := j) ⟨v,e,k,w,t,sideLink _ r⟩
  exact u.last.2 ⟨x,z,p.more (linkRev n) ⟨u.last.1,a⟩⟩
#print axioms noExit
end
end Ant.Site.Grid
