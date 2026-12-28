import Repair
open AntW AntFlow
noncomputable section
namespace AntCut
variable {N D : ℕ} {s t : Shape} {p : Site}

lemma evalCol (a : Col N D → ℝ) (s : Shape) : evalSet a s =
    ∑ i : Col N D, if i.val ⊆ s then a i else 0 := by
  have h (t : Shape) : ext a t = ∑ i ∈ cols N D, if i = t then ext a i else 0 :=
    (pick a t).symm
  unfold evalSet
  rw [Finset.sum_congr rfl (fun t _ => h t),Finset.sum_comm]
  rw [Finset.sum_subtype (p:=fun t => t ∈ cols N D) (F:=inferInstanceAs (Fintype (Col N D)))
    (cols N D) (fun _ => Iff.rfl)]
  simp [ext]

lemma erFit (hp : p ∈ s) (hz : (0:Site) ∉ t) :
    t.erase p ⊆ (s.erase 0).erase p ↔ t ⊆ s := by
  constructor
  · intro h z ha
    by_cases he : z = p
    · exact he.symm ▸ hp
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (h (Finset.mem_erase.mpr ⟨he,ha⟩)))
  intro h z ha
  obtain ⟨he,ht⟩ := Finset.mem_erase.mp ha
  exact Finset.mem_erase.mpr ⟨he,Finset.mem_erase.mpr ⟨fun e => hz (e ▸ ht),h ht⟩⟩

lemma rtFit (d : Bool) (hz : (0:Site) ∈ s) (ht : (0:Site) ∉ t) :
    right d t ⊆ trim d s ↔ t ⊆ view (step d) s := by
  constructor
  · intro h z ha
    by_cases he : z = -step d
    · exact Finset.mem_image.mpr ⟨0,hz,by simp [he]⟩
    have hh := h (Finset.mem_image_of_mem (fun z => z+step d) (Finset.mem_erase.mpr ⟨he,ha⟩))
    exact Finset.mem_image.mpr ⟨_,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh),by simp⟩
  intro h z ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hn,hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp (h hu)
  exact Finset.mem_erase.mpr ⟨fun e => ht (add_right_cancel (e.trans (zero_add _).symm) ▸ hu),
    Finset.mem_erase.mpr ⟨fun e => hn (eq_neg_of_add_eq_zero_left e),by rwa [← he,sub_add_cancel]⟩⟩

theorem sumEdge (a : Col N D → ℝ) (d : Bool) (hz : (0:Site) ∈ s) (hp : step d ∈ s) :
    U a s (step d) - U a s 0 = ∑ t ∈ (trim d s).powerset, residual a (d,t) := by
  have hh : view 0 s = s := by simp [view]
  rw [U,U,hh,Prod.fst_zero,Int.cast_zero,zero_add,add_sub_assoc,evalCol,evalCol]
  unfold residual
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := (trim d s).powerset)]
  congr 1
  · cases d <;> simp [field,step,apply_ite (Rat.cast : ℚ → ℝ)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn : (0:Site) ∉ i.val := fun h => ((col_spec _).mp i.property |>.1 _ h).1 rfl
  simp only [entry,Rat.cast_sub,apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_one,Rat.cast_zero,
    sub_mul,Finset.sum_sub_distrib,AntExact.indicator,rtFit d hz hn,left]
  simp only [trim,erFit hp hn]

theorem sumAt (a : Col N D → ℝ) (d : Bool) (hx : p ∈ s) (hp : p+step d ∈ s) :
    U a s (p+step d) - U a s p =
      ∑ t ∈ (trim d (view p s)).powerset, residual a (d,t) := by
  have hz : (0:Site) ∈ view p s := Finset.mem_image.mpr ⟨p,hx,sub_self _⟩
  have he : step d ∈ view p s := Finset.mem_image.mpr ⟨_,hp,by abel⟩
  rw [← sumEdge a d hz he]
  have h := shiftU a s (p+step d) p
  rw [show p+step d-p = step d by abel] at h
  have k := shiftU a s p p
  rw [sub_self] at k
  linarith
#print axioms sumAt
end AntCut
