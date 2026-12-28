import Rooted
open AntW AntFlow
noncomputable section
namespace AntPot
variable {s t : Shape} {p : Site} {N R : ℕ}
def F (s : Shape) : ℝ := H (insert 0 s) 0
def c (s : Shape) := (-1:ℝ)^s.card * AntConstruct.alt s F
lemma zero : c ∅ = 0 := by simp [c,AntConstruct.alt,F,single]
lemma far (hs : s.card ≤ R) (hp : p ∈ s) (hn : ¬near R p) : c s = 0 := by
  have h := AntConstruct.insertAlt F (Finset.notMem_erase p s)
  rw [Finset.insert_erase hp] at h
  rw [c,h]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro t ht
  have hu := Finset.mem_powerset.mp ht
  have hc := (Finset.card_le_card (Finset.insert_subset hp (hu.trans (Finset.erase_subset _ _)))).trans hs
  unfold F
  rw [ignoreFar hc (Finset.mem_insert_self p t) hn,
     Finset.erase_insert (show p ∉ t from fun h => Finset.notMem_erase _ _ (hu h)),sub_self,mul_zero]

lemma combine (hp : p ∉ s) : c s + c (insert p s) =
    (-1:ℝ)^s.card * AntConstruct.alt s (fun t => F (insert p t)) := by
  rw [c,c,AntConstruct.insertAlt F hp,Finset.card_insert_of_notMem hp,pow_succ]
  simp only [AntConstruct.alt,mul_sub,Finset.sum_sub_distrib]
  ring

lemma face (d : Bool) (s : Shape) :
    F (insert (-step d) (view (step d) s)) =
    F (insert (step d) s) - ((step d).1:ℝ) := by
  have ht : AntConstruct.Touch (step d) 0 := by
    intro b; cases b <;> cases d <;> simp [AntConstruct.axis,step]
  let t := insert (0:Site) (insert (step d) s)
  have hh : H t (step d) = H t 0 :=
    heightJoin (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (selfTouch _) ht
  have hm := heightMove t (step d) (step d)
  rw [sub_self,hh] at hm
  have hv : view (step d) t = insert 0 (insert (-step d) (view (step d) s)) := by
    simp [t,view,Finset.insert_comm]
  rw [hv] at hm
  unfold F
  rw [hm,Int.cast_sub]

lemma shiftAlt (s : Shape) (x : Site) (a : Shape → ℝ) :
    AntConstruct.alt (view x s) a = AntConstruct.alt s (fun t => a (view x t)) := by
  have h : (view x s).powerset = s.powerset.image (view x) := by
    ext t
    rw [Finset.mem_powerset,Finset.mem_image]
    constructor
    · intro ht
      have hk := AntConstruct.viewSub (-x) ht
      rw [AntConstruct.back] at hk
      exact ⟨_,Finset.mem_powerset.mpr hk,by simpa using AntConstruct.back (-x) t⟩
    rintro ⟨u,hu,rfl⟩
    exact AntConstruct.viewSub x (Finset.mem_powerset.mp hu)
  have hi := Function.LeftInverse.injective (g:=view (-x)) (AntConstruct.back x)
  unfold AntConstruct.alt
  rw [h,Finset.sum_image hi.injOn]
  apply Finset.sum_congr rfl
  intro t _
  have hc : (view x t).card = t.card := Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  rw [hc]

lemma constantAlt (s : Shape) (r : ℝ) :
    AntConstruct.alt s (fun _ => r) = if s = ∅ then r else 0 := by
  by_cases h : s = ∅
  · simp [h,AntConstruct.alt]
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
  have hh := AntConstruct.insertAlt (fun _ => r) (Finset.notMem_erase p s)
  rw [Finset.insert_erase hp] at hh
  simp [hh,h]

lemma cardView (x : Site) (s : Shape) : (view x s).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
lemma noView (x p : Site) (s : Shape) (hp : p ∉ s) : p-x ∉ view x s := by
  intro h
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
  exact hp (sub_left_inj.mp he ▸ hq)

lemma edge (d : Bool) (s : Shape) (hz : (0:Site) ∉ s) (he : step d ∉ s) :
    (field (d,s):ℝ) + ((c (view (step d) s) + c (insert (-step d) (view (step d) s))) -
      (c s + c (insert (step d) s))) = 0 := by
  have hn : -step d ∉ view (step d) s := by simpa using noView (step d) 0 s hz
  rw [combine hn,combine he,cardView,shiftAlt]
  have h : AntConstruct.alt s (fun t => F (insert (-step d) (view (step d) t))) =
      AntConstruct.alt s (fun t => F (insert (step d) t)) -
      AntConstruct.alt s (fun _ => ((step d).1:ℝ)) := by
    simp only [AntConstruct.alt,face,mul_sub,Finset.sum_sub_distrib]
  rw [h,constantAlt]
  cases d <;> by_cases hs : s = ∅ <;> simp [field,step,hs]
end AntPot
