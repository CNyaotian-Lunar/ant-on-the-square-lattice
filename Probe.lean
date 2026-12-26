import AvgTree
namespace Ant.Site
open Finset
noncomputable section
def agreesOff (s : Finset Point) (ω η : Env) := ∀ x ∉ s, ω x = η x
def forces (s : Finset Point) (f : Field) (q : Point → Field) :=
  ∀ t ⊆ s, ∀ ω η, agreesOff t ω η → f ω ≠ f η →
    ∃ x ∈ t, ∀ u, agreesOff t ω u → 1 ≤ q x u
theorem pinForces {s : Finset Point} {f : Field} {q : Point → Field}
    (h : forces s f q) (x : Point) (b : Bool) :
    forces (s.erase x) (pin f x b) (fun y => pin (q y) x b) := by
  intro t sub ω η a d
  have e : agreesOff t (put ω x b) (put η x b) := by
    intro y hy
    simp [put,a y hy]
  obtain ⟨y,hy,z⟩ := h t (sub.trans (erase_subset _ _)) _ _ e d
  refine ⟨y,hy,fun u hu => z (put u x b) ?_⟩
  intro i hi
  simp [put,hu i hi]
theorem pinLocal {s : Finset Point} {f : Field} (h : depends s.toList f)
    (x : Point) (b : Bool) : depends (s.erase x).toList (pin f x b) := by
  intro ω η e
  apply h
  intro y hy
  by_cases a : y = x
  · simp [a,put]
  · simp [put,e y (by simpa [a] using hy)]
theorem forcedRoot {s : Finset Point} {f : Field} {q : Point → Field}
    (h : forces s f q) (hf : depends s.toList f)
    (hq : ∀ y ∈ s, depends s.toList (q y))
    {ω η : Env} (d : f ω ≠ f η) : ∃ x ∈ s, ∀ u, 1 ≤ q x u := by
  let m : Env → Env := fun u i => if i ∈ s then u i else ω i
  have a (u) : agreesOff s ω (m u) := by intro i hi; simp [m,hi]
  have b (u) : ∀ i ∈ s.toList, m u i = u i := by
    intro i hi; simp [m,mem_toList.mp hi]
  obtain ⟨x,hx,l⟩ := h s (Subset.refl _) ω (m η) (a η) (by rwa [hf _ _ (b η)])
  exact ⟨x,hx,fun u => (l (m u) (a u)).trans_eq (hq x hx _ _ (b u))⟩
#print axioms forcedRoot
end
end Ant.Site
