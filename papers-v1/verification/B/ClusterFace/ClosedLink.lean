import FaceProjection
open AntW AntTrial AntMean AntConstruct AntFace
noncomputable section
namespace AntClosed
open scoped Classical
variable {w v : World} {f g z x : Site} {s : Shape} {M : ℕ}
inductive Link (w : World) (f : Site) : Site → Prop
  | start : Link w f f
  | via {u v z : Site} : Link w f u → w z = false → Touch z u → Touch z v → Link w f v

def active (w : World) (f : Site) : Set Site :=
  {z | w z = false ∧ ∃ u, Link w f u ∧ Touch z u}

lemma reflTouch (z : Site) : Touch z z := fun _ => ⟨le_rfl,by omega⟩

lemma chain (h : Link w f g) (k : Link w g x) : Link w f x := by
  induction k with
  | start => exact h
  | via _ hz hu hv ih => exact .via ih hz hu hv
lemma symmetric (h : Link w f g) : Link w g f := by
  induction h with
  | start => exact .start
  | via _ hz hu hv ih => exact chain (.via .start hz hv hu) ih
lemma same (h : Link w f g) : active w f = active w g := by
  ext z
  exact ⟨fun ⟨hz,u,hu,ht⟩ => ⟨hz,u,chain (symmetric h) hu,ht⟩,
    fun ⟨hz,u,hu,ht⟩ => ⟨hz,u,chain h hu,ht⟩⟩
lemma activePath (ha : active w f = ↑s) (h : Link w f g) : Path s f g := by
  induction h with
  | start => exact .refl
  | via h hz hu hv ih =>
    exact .hop ih (show _ ∈ (s : Set Site) by rw [← ha]; exact ⟨hz,_,h,hu⟩) hu hv

lemma linkMove (h : Link w f g) (y : Site) : Link (shift y w) (f-y) (g-y) := by
  induction h with
  | start => exact .start
  | @via u v z _ hz hu hv ih =>
    exact .via ih (by rw [shiftVal,sub_add_cancel];exact hz : shift y w (z-y) = false)
      (moveTouch hu y) (moveTouch hv y)
lemma shiftBack (w : World) (y : Site) : shift (-y) (shift y w) = w := by
  funext z
  simp [shiftVal,add_assoc]
lemma memShift (w : World) (y z f : Site) :
    z-y ∈ active (shift y w) (f-y) ↔ z ∈ active w f := by
  constructor
  · rintro ⟨hz,u,h,ht⟩
    have hh := linkMove h (-y)
    have hu := moveTouch ht (-y)
    rw [shiftBack,sub_neg_eq_add,sub_add_cancel] at hh
    rw [sub_neg_eq_add,sub_add_cancel] at hu
    rw [shiftVal,sub_add_cancel] at hz
    exact ⟨hz,_,hh,hu⟩
  rintro ⟨hz,u,h,ht⟩
  exact ⟨by rw [shiftVal,sub_add_cancel];exact hz,_,linkMove h y,moveTouch ht y⟩

lemma activeMove (ha : active w f = ↑s) (y : Site) :
    active (shift y w) (f-y) = ↑(AntFlow.view y s) := by
  ext z
  have hh := memShift w y (z+y) f
  rw [add_sub_cancel_right,ha] at hh
  rw [hh]
  change z+y ∈ s ↔ z ∈ s.image (fun a => a-y)
  rw [Finset.mem_image]
  refine ⟨fun h => ⟨_,h,add_sub_cancel_right _ _⟩,?_⟩
  rintro ⟨a,h,rfl⟩
  simpa using h

inductive Eight (w : World) (z : Site) : Site → Prop
  | start : w z = false → Eight w z z
  | next {a b : Site} : Eight w z a → w b = false → AntFlow.near 1 (b-a) → Eight w z b
def cluster8 (w : World) : Set Site := {z | Eight w 0 z}

lemma touchingNear (h : Touch z f) (k : Touch x f) : AntFlow.near 1 (x-z) := by
  have h₁ := h true
  have h₂ := h false
  have k₁ := k true
  have k₂ := k false
  simp [AntFlow.near,axis] at *
  omega
lemma inEight (hz : w z = false) (ht : Touch z f) (h : Link w f g) :
    ∀ x, w x = false → Touch x g → Eight w z x := by
  induction h with
  | start => exact fun _ hx hu => .next (.start hz) hx (touchingNear ht hu)
  | via _ hy hu hv ih =>
    exact fun _ hx hq => .next (ih _ hy hu) hx (touchingNear hv hq)
lemma toCluster (hz : w z = false) (ht : Touch z f) :
    active (shift z w) (f-z) ⊆ cluster8 (shift z w) := by
  rintro x ⟨hx,u,h,hu⟩
  have hh := moveTouch ht z
  rw [sub_self] at hh
  exact inEight (by simpa [shiftVal] using hz) hh h x hx hu
#print axioms toCluster
end AntClosed

