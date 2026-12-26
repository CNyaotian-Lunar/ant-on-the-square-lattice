import Lattice
import Mathlib.Data.Set.Finite.Basic
namespace Ant.Site
theorem escape (U : Point → Prop) : (cluster U).Infinite ↔
    ∀ s : Set Point, s.Finite → ∃ y, y ∉ s ∧ paths U origin y := by
  constructor
  · intro h s hs
    by_contra hn
    exact h (hs.subset (fun y hy => by
      by_contra e
      exact hn ⟨y,e,hy⟩))
  · intro h hf
    obtain ⟨_,ho,hi⟩ := h _ hf
    exact ho hi


theorem escapeFin (U : Point → Prop) : (cluster U).Infinite ↔
    ∀ s : Finset Point, ∃ y, y ∉ s ∧ paths U origin y := by
  rw [escape]
  constructor
  · intro h s; exact h _ s.finite_toSet
  · intro h s hs
    obtain ⟨y,h1,h2⟩ := h hs.toFinset
    exact ⟨y,fun e => h1 (hs.mem_toFinset.mpr e),h2⟩

theorem infiniteEndpoints (ω : Env) :
    (cluster (fun p => ω p = true)).Infinite ↔
    ω origin = true ∧ ∀ s : Finset Point, ∃ ds, follow ω origin ds ∉ s := by
  rw [escapeFin]
  constructor
  · intro h
    obtain ⟨_,_,k⟩ := h ∅
    refine ⟨((endpoints ω _).mp k).1,?_⟩
    intro s
    obtain ⟨y,hy,hp⟩ := h s
    obtain ⟨ds,rfl⟩ := ((endpoints ω y).mp hp).2
    exact ⟨ds,hy⟩
  · rintro ⟨ho,h⟩ s
    obtain ⟨ds,e⟩ := h s
    exact ⟨_,e,stays _ _ _ ho⟩

theorem clusterMono {U V : Point → Prop} (h : ∀ x, U x → V x) :
    cluster U ⊆ cluster V := by
  rintro y ⟨ds,rfl,g⟩
  refine ⟨ds,rfl,?_⟩
  suffices aux : ∀ x, live U x ds → live V x ds from aux origin g
  clear g
  induction ds with
  | nil => exact h
  | cons d ds ih =>
    rintro x ⟨hx,hds⟩
    exact ⟨h x hx,ih _ hds⟩

#print axioms infiniteEndpoints
#print axioms clusterMono
end Ant.Site
