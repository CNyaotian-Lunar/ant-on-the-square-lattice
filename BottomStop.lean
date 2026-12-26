import FoldProb
namespace Ant.Site
open Finset
noncomputable section
open Classical
def bottomSeen (s : Finset Point) (b : Bool) (ω : Env) (i : Point) :=
  ∃ x : Point, x.2 = 0 ∧ trail (!b) (mask s (!b) ω) x i
def scan (s : Finset Point) (b : Bool) (ω : Env) :=
  s.filter (fun i => i.2 = 0 ∨ ∃ j, bottomSeen s b ω j ∧ link (!b) j i)
theorem seenScan {s : Finset Point} {b : Bool} {ω : Env} {i : Point}
    (h : bottomSeen s b ω i) : i ∈ scan s b ω := by
  obtain ⟨x,a,r⟩ := h
  refine mem_filter.mpr ⟨(rawMark r.last).1,?_⟩
  cases r with
  | start => exact .inl a
  | more t l _ => exact .inr ⟨_,⟨x,a,t⟩,l⟩
theorem bottomEq {s : Finset Point} {b : Bool} {ω η : Env}
    (e : ∀ i ∈ scan s b ω, ω i = η i) (i : Point) :
    bottomSeen s b ω i ↔ bottomSeen s b η i := by
  have l (z : Point) (h : z ∈ scan s b ω) : mask s (!b) ω z = mask s (!b) η z := by
    simp [mask,e z h]
  constructor
  · rintro ⟨x,u,t⟩
    refine ⟨x,u,?_⟩
    induction t with
    | start a => exact .start ((l x (seenScan ⟨x,u,.start a⟩)).symm.trans a)
    | more r k a ih => exact ih.more k ((l _ (seenScan ⟨x,u,r.more k a⟩)).symm.trans a)
  · rintro ⟨x,u,t⟩
    refine ⟨x,u,?_⟩
    induction t with
    | start a => exact .start ((l x (mem_filter.mpr ⟨(rawMark a).1,.inl u⟩)).trans a)
    | more r k a ih =>
      exact ih.more k ((l _ (mem_filter.mpr ⟨(rawMark a).1,.inr ⟨_,⟨x,u,ih⟩,k⟩⟩)).trans a)
theorem scanStable {s : Finset Point} {b : Bool} {ω η : Env}
    (e : ∀ i ∈ scan s b ω, ω i = η i) : scan s b ω = scan s b η := by
  ext i
  simp only [scan,mem_filter,bottomEq e]
#print axioms scanStable
end
end Ant.Site
