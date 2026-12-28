import FinalBound
open AntW AntFlow AntConstruct
noncomputable section
namespace AntMean
open scoped Classical
variable {s t : Shape} {p q f g : Site}

def around (p : Site) : Shape :=
  Finset.Icc (p.1-1) p.1 ×ˢ Finset.Icc (p.2-1) p.2
def corners (f : Site) : Shape :=
  Finset.Icc f.1 (f.1+1) ×ˢ Finset.Icc f.2 (f.2+1)
lemma memAround : f ∈ around p ↔ Touch p f := by
  simp [around,Touch,axis,Bool.forall_bool]; omega
lemma memCorners : p ∈ corners f ↔ Touch p f := by
  simp [corners,Touch,axis,Bool.forall_bool]; omega
lemma aroundSize (p : Site) : (around p).card = 4 := by
  simp [around,Int.card_Icc]
lemma cornerSize (p : Site) : (corners p).card = 4 := by
  simp [corners,Int.card_Icc,show ∀ x : ℤ, x+1+1-x = 2 by intro; omega]

def part (s : Shape) (f : Site) := (insert f (s.biUnion around)).filter (Path s f)
lemma memPart : g ∈ part s f ↔ Path s f g := by
  rw [part,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  cases h with
  | refl => exact Finset.mem_insert_self _ _
  | hop _ hz _ hv => exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,hz,memAround.mpr hv⟩)
lemma partSize (s : Shape) (f : Site) : (part s f).card ≤ s.card*4+1 := by
  refine (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_biUnion_le.trans ?_)))
  simp [aroundSize]
lemma partPos (s : Shape) (f : Site) : 0 < (part s f).card :=
  Finset.card_pos.mpr ⟨f,memPart.mpr .refl⟩
lemma rev (h : Path s f g) : Path s g f := by
  induction h with
  | refl => exact .refl
  | hop _ hz hu hv ih => exact concat (.hop .refl hz hv hu) ih
lemma join (h : Path s f g) : part s f = part s g := by
  ext
  rw [memPart,memPart]
  exact ⟨concat (rev h),concat h⟩
lemma partMove (s : Shape) (f y : Site) : part (view y s) (f-y) = view y (part s f) := by
  ext z
  rw [memPart,view,view,Finset.mem_image]
  constructor
  · intro h
    change Path (view y s) (f-y) z at h
    have hh := move h (-y)
    rw [AntConstruct.back,sub_neg_eq_add,sub_add_cancel] at hh
    exact ⟨_,memPart.mpr hh,by simp⟩
  rintro ⟨_,hu,rfl⟩
  exact move (memPart.mp hu) y

lemma distance (h : Path s f g) (hq : Touch q f) : near (s.card+1) (g-q) := by
  cases h with
  | refl =>
    have h₁ := hq true
    have h₂ := hq false
    simp [near,axis] at *
    omega
  | @hop u v z h hz hu hv =>
    have hh := bounded h hz hu hq
    have h₁ := hv true
    have h₂ := hv false
    simp [near,axis] at *
    omega
#print axioms distance
end AntMean





