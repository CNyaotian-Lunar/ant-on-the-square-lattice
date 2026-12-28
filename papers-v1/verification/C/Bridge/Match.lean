import AntW
import Cutoff
open Finset
noncomputable section
namespace AntBridge
open AntW
variable {N R : ℕ}

def trans (d : Bool) : AntW.Site ≃ AntW.Site := Equiv.addRight (step d)
def imposed (d : Bool) : ℝ := if d then 1 else 0

theorem trans_zero (d : Bool) : trans d 0 = step d := zero_add _
theorem trans_neg (d : Bool) : trans d (-step d) = 0 := neg_add_cancel _
theorem trans_inv (d : Bool) : (trans d).symm 0 = -step d := by
  rw [← trans_neg d, Equiv.symm_apply_apply]

def coeff (x : Col N R → ℝ) (S : Shape) : ℝ :=
  if h : S ∈ cols N R then x ⟨S,h⟩ else 0

theorem padded (x : Col N R → ℝ) :
    Site.pad (box R) (coeff x) = coeff x := by
  funext S
  by_cases h : S ∈ cols N R
  · have hs := mem_powerset.mp (mem_filter.mp h).1
    simp [Site.pad, hs]
  · simp [Site.pad, coeff, h]

theorem truncated (x : Col N R → ℝ) :
    Site.truncate N (coeff x) = coeff x := by
  funext S
  by_cases h : S ∈ cols N R
  · have hs := (mem_filter.mp h).2.2
    simp [Site.truncate, hs]
  · simp [Site.truncate, coeff, h]

theorem extract (x : Col N R → ℝ) (S : Shape) :
    ∑ s : Col N R, (if s.val = S then x s else 0) = coeff x S := by
  by_cases h : S ∈ cols N R
  · rw [sum_eq_single (⟨S,h⟩ : Col N R)]
    · simp [coeff,h]
    · intro s _ hs
      exact if_neg (fun e => hs (Subtype.ext e))
    · simp
  · rw [coeff, dif_neg h]
    apply sum_eq_zero
    intro s _
    exact if_neg (fun e : s.val = S => h (e ▸ s.property))

theorem erase_preimages (x : Col N R → ℝ) (v : AntW.Site)
    (T : Shape) (ht : v ∉ T) :
    ∑ s : Col N R, (if s.val.erase v = T then x s else 0) =
      coeff x T + coeff x (insert v T) := by
  rw [← extract, ← extract, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hm : v ∈ s.val
  · have hne : s.val ≠ T := fun e => ht (e ▸ hm)
    have he : s.val.erase v = T ↔ s.val = insert v T := by
      constructor
      · intro h
        rw [← h, insert_erase hm]
      · intro h
        rw [h, erase_insert ht]
    simp only [hne, if_false, zero_add, if_congr he rfl rfl]
  · have hne : s.val ≠ insert v T := fun e => hm (e.symm ▸ mem_insert_self v T)
    simp only [erase_eq_of_notMem hm, hne, if_false, add_zero]

theorem right_iff (d : Bool) (S T : Shape) :
    right d S = T ↔ S.erase (-step d) = T.map (trans d).symm.toEmbedding := by
  have h : right d S = (S.erase (-step d)).map (trans d).toEmbedding := by
    rw [map_eq_image]
    rfl
  rw [h]
  constructor
  · intro he
    rw [← he, Site.undo]
  · intro he
    rw [he]
    exact Site.undo (trans d).symm T

theorem row_eq (x : Col N R → ℝ) (d : Bool) (T : Shape)
    (hx : (0 : AntW.Site) ∉ T) (hy : step d ∉ T) :
    AntW.residual x (d,T) =
      Site.residual (imposed d) 0 (trans d) (Site.pad (box R) (coeff x)) T := by
  have hf : (field (d,T) : ℝ) = if T = ∅ then imposed d else 0 := by
    cases d <;> by_cases ht : T = ∅ <;> simp [field, imposed, ht]
  have hz : -step d ∉ T.map (trans d).symm.toEmbedding := by
    simpa only [mem_map_equiv, Equiv.symm_symm, trans_neg] using hx
  rw [AntW.residual, hf, Site.residual, padded]
  congr 1
  have ha (s : Col N R) : (entry (d,T) s.val : ℝ) * x s =
      (if s.val.erase (-step d) = T.map (trans d).symm.toEmbedding then x s else 0) -
      (if s.val.erase (step d) = T then x s else 0) := by
    simp [entry, right_iff, left, sub_mul]; split_ifs <;> simp
  simp only [ha]
  rw [sum_sub_distrib, erase_preimages x _ _ hz, erase_preimages x _ _ hy]
  unfold Site.keep Site.drop Site.shift
  rw [map_insert, Equiv.toEmbedding_apply, trans_inv, trans_zero]
  ring

end AntBridge

