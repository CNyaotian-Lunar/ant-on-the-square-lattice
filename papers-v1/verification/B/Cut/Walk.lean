import Schur
open AntW AntFlow
noncomputable section
namespace AntCut
open scoped Classical
variable {s t : Shape} {p q x y z : Site} {N : ℕ}
def Adj (x y : Site) := ∃ d, x + step d = y ∨ y + step d = x
lemma flipAdj (h : Adj x y) : Adj y x := by
  obtain ⟨d,h⟩ := h; exact ⟨d,h.symm⟩
inductive Walk (s : Shape) (x : Site) : Site → Prop
  | start : x ∈ s → Walk s x x
  | next {u v : Site} : Walk s x u → v ∈ s → Adj u v → Walk s x v

lemma endMem (h : Walk s x y) : y ∈ s := by cases h <;> assumption
lemma startMem (h : Walk s x y) : x ∈ s := by induction h <;> assumption
lemma append (a : Walk s x y) (b : Walk s y z) : Walk s x z := by
  induction b with
  | start => exact a
  | next _ hv ha ih => exact .next ih hv ha
lemma reverseWalk (a : Walk s x y) : Walk s y x := by
  induction a with
  | start h => exact .start h
  | next h hv ha ih => exact append (.next (.start hv) (endMem h) (flipAdj ha)) ih
lemma subWalk (a : Walk s x y) (hs : s ⊆ t) : Walk t x y := by
  induction a with
  | start h => exact .start (hs h)
  | next _ hv ha ih => exact .next ih (hs hv) ha
lemma translateWalk (a : Walk s x y) (q : Site) : Walk (view q s) (x-q) (y-q) := by
  have h (p : Site) (hp : p ∈ s) : p-q ∈ view q s :=
    Finset.mem_image_of_mem _ hp
  induction a with
  | start hx => exact .start (h _ hx)
  | next _ hv ha ih =>
    refine .next ih (h _ hv) ?_
    obtain ⟨d,h⟩ := ha
    use d
    rcases h with rfl|rfl
    · left; abel
    right; abel

def comp (s : Shape) (x : Site) := s.filter (Walk s x)
lemma memComp : y ∈ comp s x ↔ Walk s x y := by
  simp only [comp,Finset.mem_filter,and_iff_right_of_imp endMem]
lemma sameComp (h : Walk s x y) : comp s x = comp s y := by
  ext z
  rw [memComp,memComp]
  exact ⟨append (reverseWalk h),append h⟩
lemma shiftComp (s : Shape) (x q : Site) : comp (view q s) (x-q) = view q (comp s x) := by
  ext z
  rw [memComp]; simp only [view,Finset.mem_image]
  constructor
  · intro h
    have h' := translateWalk h (-q)
    change Walk (view (-q) (view q s)) _ _ at h'
    rw [AntConstruct.back,sub_neg_eq_add,sub_add_cancel] at h'
    exact ⟨_,memComp.mpr h',by simp⟩
  rintro ⟨u,hu,rfl⟩
  exact translateWalk (memComp.mp hu) _

lemma nearWalk (a : Walk (insert 0 s) 0 y) (hs : s.card ≤ N) : near N y := by
  have hi (b : Bool) (k : ℤ)
      (hk : 0 < k ∧ k ≤ AntConstruct.axis b y ∨ AntConstruct.axis b y ≤ k ∧ k < 0) :
      k ∈ s.image (AntConstruct.axis b) := by
    induction a with
    | start => simp [AntConstruct.axis] at hk; omega
    | @next u v _ hv ha ih =>
      by_cases he : AntConstruct.axis b v = k
      · rcases Finset.mem_insert.mp hv with rfl|h
        · simp [AntConstruct.axis] at he; omega
        exact Finset.mem_image.mpr ⟨v,h,he⟩
      apply ih
      obtain ⟨d,h⟩ := ha
      rcases h with rfl|rfl <;> cases b <;> cases d <;>
        simp [AntConstruct.axis,step] at hk he ⊢ <;> omega
  have hh (b : Bool) : -(N:ℤ) ≤ AntConstruct.axis b y ∧ AntConstruct.axis b y ≤ N := by
    have h1 : Finset.Icc 1 (AntConstruct.axis b y) ⊆ s.image (AntConstruct.axis b) := by
      intro k hk; rw [Finset.mem_Icc] at hk; exact hi b k (Or.inl (by omega))
    have h2 : Finset.Icc (AntConstruct.axis b y) (-1) ⊆ s.image (AntConstruct.axis b) := by
      intro k hk; rw [Finset.mem_Icc] at hk; exact hi b k (Or.inr (by omega))
    have hx := (Finset.card_le_card h1).trans (Finset.card_image_le.trans hs)
    have hy := (Finset.card_le_card h2).trans (Finset.card_image_le.trans hs)
    rw [Int.card_Icc] at hx hy
    omega
  exact ⟨(hh true).1,(hh true).2,hh false⟩
lemma compRestrict (h : comp s x ⊆ t) (ht : t ⊆ s) : comp s x = comp t x := by
  ext z
  rw [memComp,memComp]
  refine ⟨?_,fun a => subWalk a ht⟩
  intro a
  induction a with
  | start hx => exact .start (h (memComp.mpr (.start hx)))
  | next a hv ha ih => exact .next ih (h (memComp.mpr (.next a hv ha))) ha
lemma away (hs : s.card ≤ N) (hp : ¬near N p) :
    comp (insert 0 s) 0 = comp (insert 0 (s.erase p)) 0 := by
  apply compRestrict
  · intro y hy
    have hh := nearWalk (memComp.mp hy) hs
    rcases Finset.mem_insert.mp (endMem (memComp.mp hy)) with rfl|h
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hp (e ▸ hh),h⟩)
  exact Finset.insert_subset (Finset.mem_insert_self _ _)
    ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
#print axioms away
end AntCut
