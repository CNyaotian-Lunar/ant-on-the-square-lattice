import TerminalZeta
open Finset AntW OpenStep
noncomputable section
namespace LastStep
variable {N R : ℕ} {b : ℝ}
abbrev Data := AntTrial.Data

def mask (R : ℕ) (s : Shape) (i : Data R) : Bool := decide (i.val ∈ s)
def raw (R : ℕ) (f : Shape → ℝ) (u : Col N R) := f u.val

lemma value (N R : ℕ) (s : Shape) (hs : s.card ≤ N) (f : Shape → ℝ) :
    eval (raw (N := N) R f) s =
      (∑ t ∈ (s ∩ box R).powerset, f t) - f ∅ := by
  rw [← sum_erase_eq_sub (mem_powerset.mpr (empty_subset _))]
  unfold eval raw
  rw [← sum_subtype (cols N R) (fun _ => Iff.rfl) (fun t => if t ⊆ s then f t else 0)]
  rw [← sum_filter]
  congr 1
  ext u
  simp only [mem_filter,cols,mem_powerset,mem_erase,subset_inter_iff,card_pos,nonempty_iff_ne_empty]
  constructor
  · rintro ⟨⟨hu,h0,_⟩,ht⟩
    exact ⟨h0,ht,hu⟩
  · rintro ⟨h0,ht,hu⟩
    exact ⟨⟨hu,h0,(card_le_card ht).trans hs⟩,ht⟩

lemma mono_eval (s : Shape) (T : Finset (Data R)) :
    Site.chi 0 T (mask R s) = if T.map (Site.labels (box R)) ⊆ s then 1 else 0 := by
  unfold Site.chi
  split
  · rename_i h
    apply prod_eq_one
    intro i hi
    have hm : i.val ∈ s := h (mem_map_of_mem _ hi)
    simp [Site.xi,mask,hm]
  · rename_i h
    obtain ⟨x,hx,hxs⟩ := not_subset.mp h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    apply prod_eq_zero hi
    change i.val ∉ s at hxs
    simp [Site.xi,mask,hxs]

lemma boolean (s : Shape) (A : Finset (Data R) → ℝ) :
    Site.series 0 A (mask R s) =
      ∑ t ∈ (s ∩ box R).powerset, A (shrinkSet R t) := by
  let g := fun u : Shape => if u ⊆ s then A (shrinkSet R u) else 0
  have he := Site.changeIndex (Site.labels (box R)) g
  rw [Site.labels_ok] at he
  calc
    _ = ∑ T : Finset (Data R), g (T.map (Site.labels (box R))) := by
      unfold Site.series
      apply sum_congr rfl
      intro T _
      simp [g,mono_eval,shrink_map]
    _ = _ := by
      rw [he]
      unfold g
      rw [← sum_filter]
      congr 1
      ext u
      simp [subset_inter_iff,and_comm]

def fix (N R : ℕ) (G : Shape → ℝ) : Col N R → ℝ := raw R (mob G)

theorem endpoint (hb : 0 < b) (hu : b < 1) (F : (Data R → Bool) → ℝ)
    (G : Shape → ℝ) (s : Shape) (hs : s.card ≤ N) :
    eval (finish N b F (fix N R G)) s =
      K 0 b F (mask R s) + G (s ∩ box R) -
        (Site.coef b F ∅ + G ∅) := by
  have he : finish N b F (fix N R G) = raw (N := N) R
      (fun u => Site.coef b F (shrinkSet R u) + mob G u) := rfl
  rw [he,value N R s hs,sum_add_distrib,inversion,normal le_rfl hb hu,boolean]
  have e : shrinkSet R ∅ = ∅ := by ext;simp [shrinkSet]
  rw [e]
  simp [mob,AntConstruct.alt]

#print axioms value
#print axioms boolean
#print axioms endpoint
end LastStep

