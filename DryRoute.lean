import FirstBasin
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
open Finset
variable {n : ℕ} {ω η : Env}
theorem sandSafe (h : sand n b ω i) : dry n b ω i := ⟨h.1,h.2.1⟩
theorem sandSpan (h : sand n b ω i) : inside (spanBox n) i := by
  have a := h.1
  have d := (coastMark (beachSub (inner n) h)).1
  simp only [inside,spanBox,small] at a ⊢
  omega
theorem topClear (h : sand n b ω i) (e : i.1 = 16*n) (d : j.2 = 17*n) :
    ¬ water n b ω j := dryTop (coast (beachSub (inner n) h)) e d
theorem toRoof {R : Box} (h : sand n b ω i) (e : i.1 = 16*n)
    (v : inside R j) (d : j.2 = 17*n) (u : inside R i) :
    Path b (fun z => inside R z ∧ ¬ water n b ω z) i j := by
  have m : i.2 ≤ j.2 := h.1.2.2.2.trans_eq d.symm
  have t : Path b (fun z => inside R z ∧ ¬ water n b ω z) i (i.1,j.2) := by
    apply along b (fun y => (i.1,y)) _ _ m
    · intro y a c
      exact ⟨by simp only [inside] at u v ⊢; omega,eastClear (inner n) h e _ e a⟩
    · intro y; simp [adj]
  apply traceJoin t
  rcases le_total i.1 j.1 with l|l
  · apply along b (fun x => (x,j.2)) _ _ l
    · intro x a c
      exact ⟨by simp only [inside] at u v ⊢; omega,topClear h e d⟩
    · intro x; simp [adj]
  · apply reverse
    apply along b (fun x => (x,j.2)) _ _ l
    · intro x a c
      exact ⟨by simp only [inside] at u v ⊢; omega,topClear h e d⟩
    · intro x; simp [adj]
theorem sandReach {z : Point} (h : sand n b ω i) (e : i.1 = 16*n)
    (t : Path b (fresh n b ω η) k j) (d : j.2 = 17*n)
    (u : sand n b ω z) (a : z = foldAt n k ∨ link b z (foldAt n k)) :
    Path b (sand n b ω) i z := by
  have p := foldFresh t
  have q : Path b (dry n b ω) z (foldAt n j) := by
    rcases a with rfl|l
    · exact p
    · exact p.pre (sandSafe u) l
  have r := toRoof h e q.last.1 (show (foldAt n j).2 = 17*n from d) h.1
  exact bankJoin (traceJoin (lift r (Q := dry n b ω) (fun _ m => ⟨m.1,fun v => m.2 v.last.2⟩))
    (reverse q)) h u
#print axioms sandReach
end
end Ant.Site.Grid
