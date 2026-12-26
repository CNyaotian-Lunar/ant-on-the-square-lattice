import AntWindows
import Mathlib.Data.Real.Archimedean

namespace Ant.Site
open Direction
def offset (x : Point) (d : Direction) : Point :=
  (x.1+(step d).1, x.2+(step d).2)
def adj (x y : Point) : Prop := (x.1-y.1).natAbs + (x.2-y.2).natAbs = 1
theorem directions (x y : Point) : adj x y ↔ ∃ d, offset x d = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  constructor
  · intro h
    simp only [adj] at h
    by_cases e : a+1 = c
    · exact ⟨east,by simp only [offset,step,Prod.mk.injEq]; omega⟩
    by_cases w : a-1 = c
    · exact ⟨west,by simp only [offset,step,Prod.mk.injEq]; omega⟩
    by_cases n : b+1 = d
    · exact ⟨north,by simp only [offset,step,Prod.mk.injEq]; omega⟩
    exact ⟨south,by simp only [offset,step,Prod.mk.injEq]; omega⟩
  · rintro ⟨k,h⟩
    cases k <;> simp only [offset,step,Prod.mk.injEq,adj] at * <;> omega

def trace (x : Point) : List Direction → Point
  | [] => x
  | d::ds => trace (offset x d) ds

def live (U : Point → Prop) (x : Point) : List Direction → Prop
  | [] => U x
  | d::ds => U x ∧ live U (offset x d) ds

def paths (U : Point → Prop) (x y : Point) :=
  ∃ ds, trace x ds = y ∧ live U x ds

theorem equiv (U : Point → Prop) (x y : Point) :
    paths U x y ↔ U x ∧ Relation.ReflTransGen (fun i j => adj i j ∧ U j) x y := by
  constructor
  · rintro ⟨ds,rfl,h⟩
    induction ds generalizing x with
    | nil => exact ⟨h,.refl⟩
    | cons d ds ih =>
      obtain ⟨hx,h'⟩ := h
      obtain ⟨hy,r⟩ := ih (offset x d) h'
      exact ⟨hx,r.head ⟨(directions _ _).mpr ⟨d,rfl⟩,hy⟩⟩
  · rintro ⟨hx,h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[],rfl,hx⟩
    | head h _ ih =>
      obtain ⟨d,e⟩ := (directions _ _).mp h.1
      obtain ⟨ds,g,l⟩ := ih h.2
      exact ⟨d::ds,by rw [trace,e,g],hx,by rw [e]; exact l⟩

def cluster (U : Point → Prop) : Set Point := {y | paths U origin y}
def relative (ω : Env) (x : Point) : Env :=
  fun y => ω (x.1+y.1,x.2+y.2)
def nextSite (ω : Env) (x : Point) (d : Direction) : Point :=
  if ω x && ω (offset x d) then offset x d else x

theorem localStep (ω : Env) (x : Point) (d : Direction) :
    move (relative ω x) d = relative ω (nextSite ω x d) := by
  unfold move nextSite
  have e : relative ω x origin = ω x := by simp [relative,origin]
  rw [e,show relative ω x (step d) = ω (offset x d) from rfl]
  split
  · funext y
    unfold tr relative offset
    congr 1
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  · rfl

def follow (ω : Env) (x : Point) : List Direction → Point
  | [] => x
  | d::ds => follow ω (nextSite ω x d) ds

theorem stays (ω : Env) (x : Point) (ds : List Direction) (hx : ω x = true) :
    paths (fun y => ω y = true) x (follow ω x ds) := by
  induction ds generalizing x with
  | nil => exact ⟨[],rfl,hx⟩
  | cons d ds ih =>
    rw [follow]
    unfold nextSite
    split
    · rename_i h
      obtain ⟨ws,e,w⟩ := ih (offset x d) (Bool.and_eq_true_iff.mp h).2
      exact ⟨d::ws,e,hx,w⟩
    · exact ih x hx

theorem canFollow (ω : Env) (x : Point) (ds : List Direction)
    (h : live (fun y => ω y = true) x ds) : follow ω x ds = trace x ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hx,h⟩ := h
    have e : ω (offset x d) = true := by
      cases ds with
      | nil => exact h
      | cons => exact h.1
    rw [follow,trace,nextSite,if_pos (Bool.and_eq_true_iff.mpr ⟨hx,e⟩)]
    exact ih _ h

theorem endpoints (ω : Env) (y : Point) :
    y ∈ cluster (fun p => ω p = true) ↔
    ω origin = true ∧ ∃ ds, follow ω origin ds = y := by
  constructor
  · intro h
    have e := ((equiv _ _ _).mp h).1
    obtain ⟨ds,rfl,t⟩ := h
    exact ⟨e,ds,canFollow ω _ ds t⟩
  · rintro ⟨ho,ds,rfl⟩
    exact stays _ _ _ ho

#print axioms equiv
#print axioms localStep
#print axioms endpoints
end Ant.Site
