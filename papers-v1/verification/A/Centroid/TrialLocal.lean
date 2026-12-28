import ExploreRadial
open Finset AntCycle
noncomputable section
namespace AntTrial
abbrev World := Plane → Bool
inductive Reach (w : World) : Plane → Prop
  | start : Reach w 0
  | next {x y : Plane} : Reach w x → Near x y → w y = true → Reach w y

def Exact (w : World) (S : Finset Plane) := ∀ x, x ∈ S ↔ Reach w x
def Small (w : World) (R : ℕ) := ∃ S, Exact w S ∧ S.card ≤ R
variable {w v : World} {S T : Finset Plane} {R : ℕ}

theorem uniq (hs : Exact w S) (ht : Exact w T) : S = T := by
  ext x
  rw [hs,ht]

theorem step_span {x y : Plane} (h : Near x y) : spanBox y ≤ spanBox x + 1 := by
  unfold Near at h
  unfold spanBox
  omega

theorem profile_mem (hs : Exact w S) {x : Plane} (h : Reach w x) :
    range (spanBox x+1) ⊆ S.image spanBox := by
  induction h with
  | start =>
    intro i hi
    simp [spanBox] at hi
    exact mem_image.mpr ⟨0,(hs _).mpr Reach.start,by simp [spanBox,hi]⟩
  | @next x y hx hn ho ih =>
    intro i hi
    by_cases he : i = spanBox y
    · exact mem_image.mpr ⟨y,(hs _).mpr (hx.next hn ho),he.symm⟩
    · apply ih
      rw [mem_range] at hi ⊢
      have hle := step_span hn
      omega

theorem bounded (hs : Exact w S) {x : Plane} (h : Reach w x) : spanBox x < S.card := by
  have e := (card_le_card (profile_mem hs h)).trans card_image_le
  rwa [card_range] at e

theorem in_box {x : Plane} : x ∈ offsets R ↔ spanBox x ≤ R := by
  simp only [offsets,mem_product,mem_Icc,spanBox]
  omega

theorem local_exact (hs : Exact w S) (hl : S.card ≤ R)
    (h : ∀ x ∈ offsets R, x ≠ 0 → w x = v x) : Exact v S := by
  intro x
  rw [hs]
  constructor
  · intro hx
    induction hx with
    | start => exact Reach.start
    | @next x y hx hn ho ih =>
      by_cases he : y = 0
      · rw [he]; exact Reach.start
      have hm : y ∈ offsets R := in_box.mpr ((bounded hs (hx.next hn ho)).le.trans hl)
      exact ih.next hn ((h y hm he).symm.trans ho)
  · intro hx
    induction hx with
    | start => exact Reach.start
    | @next x y hx hn ho ih =>
      by_cases he : y = 0
      · rw [he]; exact Reach.start
      have hm : y ∈ offsets R := in_box.mpr
        ((step_span hn).trans ((bounded hs ih).trans_le hl))
      exact ih.next hn ((h y hm he).trans ho)

theorem local_small (h : ∀ x ∈ offsets R, x ≠ 0 → w x = v x) :
    Small w R ↔ Small v R := by
  constructor
  · rintro ⟨S,hs,hl⟩
    exact ⟨S,local_exact hs hl h,hl⟩
  · rintro ⟨S,hs,hl⟩
    exact ⟨S,local_exact hs hl (fun x hx he => (h x hx he).symm),hl⟩

def view (w : World) (z : Plane) : World := fun x => w (x+z)
theorem reach_view {z : Plane} (hn : Near 0 z) (h0 : w 0 = true) (hz : w z = true)
    (x : Plane) : Reach (view w z) x ↔ Reach w (x+z) := by
  constructor
  · intro h
    induction h with
    | start => rw [zero_add]; exact Reach.start.next hn hz
    | @next x y _ h ho ih =>
      apply ih.next _ ho
      simp only [Near,Prod.fst_add,Prod.snd_add] at h ⊢
      omega
  · have aux (t : Plane) (ht : Reach w t) : Reach (view w z) (t-z) := by
      induction ht with
      | start =>
        apply Reach.start.next
        · simp [Near] at hn ⊢
          omega
        · simp [view,h0]
      | @next x y _ h ho ih =>
        apply ih.next
        · simp only [Near,Prod.fst_sub,Prod.snd_sub] at h ⊢
          omega
        · simp [view,ho]
    intro hx
    simpa using aux _ hx
end AntTrial
#print axioms AntTrial.local_exact
#print axioms AntTrial.reach_view
