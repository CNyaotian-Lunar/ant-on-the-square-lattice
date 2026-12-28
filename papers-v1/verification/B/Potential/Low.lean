import Coeff
open AntW AntFlow AntPair
noncomputable section
namespace AntPot
variable {s t : Shape} {p : Site} {N R D : ℕ}
lemma select (hr : N ≤ R) (hs : s.card ≤ N) (hz : (0:Site) ∉ s) :
    (∑ t ∈ cols N R, if t = s then c t else 0) = c s := by
  by_cases hc : s ∈ cols N R
  · simp [hc]
  simp only [Finset.sum_ite_eq',if_neg hc]
  by_cases he : s = ∅
  · rw [he,zero]
  by_contra hn
  apply hc
  rw [col_spec]
  refine ⟨?_,Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he),hs⟩
  intro z hz'
  refine ⟨fun h => hz (h ▸ hz'),?_⟩
  change near R z
  exact by_contra fun h => hn (far (hs.trans hr) hz' h).symm

lemma fiber (hr : N ≤ R) (hs : s.card < N) (hz : (0:Site) ∉ s)
    (hp : p ∉ s) (hn : p ≠ 0) :
    (∑ t ∈ cols N R, if t.erase p = s then c t else 0) = c s + c (insert p s) := by
  have hi : (insert p s).card ≤ N := by rw [Finset.card_insert_of_notMem hp]; omega
  have ho : (0:Site) ∉ insert p s := by simp [Ne.symm hn,hz]
  rw [← select hr hs.le hz,← select hr hi ho,← Finset.sum_add_distrib]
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

lemma rightEq (d : Bool) (s t : Shape) :
    right d t = s ↔ t.erase (-step d) = view (step d) s := by
  have h : right d t = view (-step d) (t.erase (-step d)) := by simp [right,view]
  rw [h]
  constructor
  · rintro rfl; simpa using (AntConstruct.back (-step d) (t.erase (-step d))).symm
  intro he
  rw [he,AntConstruct.back]

def witness (N R : ℕ) (x : Col N R) := c x.val
theorem low (hr : N ≤ R) : AntExact.Low (witness N R) := by
  rintro ⟨⟨d,s⟩,hm⟩ hs
  have ht := supported (⟨(d,s),hm⟩ : Row N R)
  change s.card < N at hs
  have hz : (0:Site) ∉ s := ht.2.1
  have he : step d ∉ s := ht.2.2
  have hn : step d ≠ 0 := by cases d <;> simp [step,Prod.ext_iff]
  have hv : (0:Site) ∉ view (step d) s := by simpa using noView (step d) _ s he
  have hk : -step d ∉ view (step d) s := by simpa using noView (step d) _ s hz
  change residual (witness N R) (d,s) = 0
  unfold residual witness
  rw [← Finset.sum_subtype (cols N R) (fun _ => Iff.rfl)
    (fun t => (entry (d,s) t : ℝ) * c t)]
  have e (t : Shape) : (entry (d,s) t : ℝ) * c t =
      (if t.erase (-step d) = view (step d) s then c t else 0) -
      (if t.erase (step d) = s then c t else 0) := by
    simp only [entry,rightEq,left]
    split_ifs <;> simp
  simp only [e,Finset.sum_sub_distrib]
  rw [fiber hr (by rwa [cardView]) hv hk (neg_ne_zero.mpr hn),fiber hr hs hz he hn]
  exact edge d s hz he

theorem exists_iff : (potentials N R).Nonempty ↔ N ≤ R := by
  constructor
  · rintro ⟨_,x,h,_⟩; exact AntExact.necessary h
  exact fun h => ⟨_,witness N R,low h,rfl⟩

theorem product (hd : N ≤ D) (hr : N ≤ R) :
    1 ≤ sInf (potentials N D) * sInf (flows N R) :=
  AntConstruct.paired (exists_iff.mpr hd) hr
#print axioms exists_iff
#print axioms product
end AntPot
