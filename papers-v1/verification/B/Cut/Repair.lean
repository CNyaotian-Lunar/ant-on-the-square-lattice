import Average
open AntW AntFlow
noncomputable section
namespace AntCut
variable {s t : Shape} {p : Site} {N R D : ℕ}
variable (a : Col N D → ℝ)
def coeff (s : Shape) := (-1:ℝ)^s.card * AntConstruct.alt s (F a)
lemma zero : coeff a ∅ = 0 := by simp [coeff,AntConstruct.alt,emptyF]
lemma far (hs : s.card ≤ N) (hp : p ∈ s) (hn : ¬near (D+N) p) : coeff a s = 0 := by
  have h := AntConstruct.insertAlt (F a) (Finset.notMem_erase p s)
  rw [Finset.insert_erase hp] at h
  rw [coeff,h]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro t ht
  have hu := Finset.mem_powerset.mp ht
  have hc := (Finset.card_le_card (Finset.insert_subset hp (hu.trans (Finset.erase_subset _ _)))).trans hs
  rw [forgetF a hc hn,
     Finset.erase_insert (show p ∉ t from fun h => Finset.notMem_erase _ _ (hu h)),sub_self,mul_zero]
lemma combine (hp : p ∉ s) : coeff a s + coeff a (insert p s) =
    (-1:ℝ)^s.card * AntConstruct.alt s (fun t => F a (insert p t)) := by
  rw [coeff,coeff,AntConstruct.insertAlt (F a) hp,Finset.card_insert_of_notMem hp,pow_succ]
  simp only [AntConstruct.alt,mul_sub,Finset.sum_sub_distrib]
  ring
lemma edge (d : Bool) (s : Shape) (hz : (0:Site) ∉ s) (he : step d ∉ s) :
    (field (d,s):ℝ) + ((coeff a (view (step d) s) + coeff a (insert (-step d) (view (step d) s))) -
      (coeff a s + coeff a (insert (step d) s))) = 0 := by
  have hn : -step d ∉ view (step d) s := by simpa using AntPot.noView (step d) 0 s hz
  rw [combine a hn,combine a he,AntPot.cardView,AntPot.shiftAlt]
  have h : AntConstruct.alt s (fun t => F a (insert (-step d) (view (step d) t))) =
      AntConstruct.alt s (fun t => F a (insert (step d) t)) -
      AntConstruct.alt s (fun _ => ((step d).1:ℝ)) := by
    simp only [AntConstruct.alt,face,mul_sub,Finset.sum_sub_distrib]
  rw [h,AntPot.constantAlt]
  cases d <;> by_cases hs : s = ∅ <;> simp [field,step,hs]

lemma select (hr : D+N ≤ R) (hs : s.card ≤ N) (hz : (0:Site) ∉ s) :
    (∑ t ∈ cols N R, if t = s then coeff a t else 0) = coeff a s := by
  by_cases hc : s ∈ cols N R
  · simp [hc]
  simp only [Finset.sum_ite_eq',if_neg hc]
  by_cases he : s = ∅
  · rw [he,zero a]
  by_contra hn
  apply hc
  rw [col_spec]
  refine ⟨?_,Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he),hs⟩
  intro z hz'
  refine ⟨fun h => hz (h ▸ hz'),?_⟩
  change near R z
  exact by_contra fun h => hn (far a hs hz' (by unfold near at *; omega)).symm

lemma fiber (hr : D+N ≤ R) (hs : s.card < N) (hz : (0:Site) ∉ s)
    (hp : p ∉ s) (hn : p ≠ 0) :
    (∑ t ∈ cols N R, if t.erase p = s then coeff a t else 0) = coeff a s + coeff a (insert p s) := by
  have hi : (insert p s).card ≤ N := by rw [Finset.card_insert_of_notMem hp]; omega
  have ho : (0:Site) ∉ insert p s := by simp [Ne.symm hn,hz]
  rw [← select a hr hs.le hz,← select a hr hi ho,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : t = s
  · subst t; simp [Finset.erase_eq_of_notMem hp,show s ≠ insert p s from
      fun e => hp (e.symm ▸ Finset.mem_insert_self p s)]
  by_cases hu : t = insert p s
  · rw [hu,Finset.erase_insert hp,if_pos rfl,if_pos rfl,if_neg (by exact hu ▸ he),zero_add]
  have hk : t.erase p ≠ s := by
    intro h
    by_cases hm : p ∈ t
    · exact hu (by rw [← h,Finset.insert_erase hm])
    exact he (by rwa [Finset.erase_eq_of_notMem hm] at h)
  simp [hk,he,hu]


def repair (R : ℕ) (x : Col N R) := coeff a x.val
theorem low (hr : D+N ≤ R) : AntExact.Low (repair a R) := by
  rintro ⟨⟨d,s⟩,hm⟩ hs
  have ht := supported (⟨(d,s),hm⟩ : Row N R)
  change s.card < N at hs
  have hz : (0:Site) ∉ s := ht.2.1
  have he : step d ∉ s := ht.2.2
  have hn : step d ≠ 0 := by cases d <;> simp [step,Prod.ext_iff]
  have hv : (0:Site) ∉ view (step d) s := by simpa using AntPot.noView (step d) _ s he
  have hk : -step d ∉ view (step d) s := by simpa using AntPot.noView (step d) _ s hz
  change residual (repair a R) (d,s) = 0
  unfold residual repair
  rw [← Finset.sum_subtype (cols N R) (fun _ => Iff.rfl)
    (fun t => (entry (d,s) t : ℝ) * coeff a t)]
  have e (t : Shape) : (entry (d,s) t : ℝ) * coeff a t =
      (if t.erase (-step d) = view (step d) s then coeff a t else 0) -
      (if t.erase (step d) = s then coeff a t else 0) := by
    simp only [entry,AntPot.rightEq,left]
    split_ifs <;> simp
  simp only [e,Finset.sum_sub_distrib]
  rw [fiber a hr (by rwa [AntPot.cardView]) hv hk (neg_ne_zero.mpr hn),fiber a hr hs hz he hn]
  exact edge a d s hz he


#print axioms low
end AntCut
