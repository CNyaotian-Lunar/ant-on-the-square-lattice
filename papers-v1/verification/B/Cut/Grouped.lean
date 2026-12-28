import PathBound
open AntW AntFlow AntConstruct
noncomputable section
namespace AntCut
variable {N D : ℕ} {s P : Shape}
def parts (s : Shape) := s.powerset.image fun t => comp (insert 0 t) 0
def changeAt (a : Col N D → ℝ) (t : Shape) := F a t - U a (insert 0 t) 0
def groupAvg (a : Col N D → ℝ) (s P : Shape) :=
  (∑ y ∈ P, (G a s P y - G a s P 0)) / P.card

lemma groupEq (a : Col N D → ℝ) (s P : Shape) : groupAvg a s P =
    alt s (fun t => if comp (insert 0 t) 0 = P then changeAt a t else 0) := by
  simp only [groupAvg,G,alt,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : comp (insert 0 t) 0 = P
  · have hc : (0:ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr ⟨0,h ▸ (rooted t).1⟩
    simp only [if_true,changeAt,F,avg,h,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]
    field_simp
  simp [h]

theorem grouped (a : Col N D → ℝ) (s : Shape) :
    alt s (changeAt a) = ∑ P ∈ parts s, groupAvg a s P := by
  simp only [groupEq,alt]
  rw [Finset.sum_comm (s:=parts s)]
  apply Finset.sum_congr rfl
  intro t ht
  have hm : comp (insert 0 t) 0 ∈ parts s := Finset.mem_image_of_mem _ ht
  rw [← Finset.mul_sum]
  simp [hm]

lemma groupBound (a : Col N D → ℝ) (hs : s.card ≤ N) (hm : P ∈ parts s) :
    |groupAvg a s P| ≤ ((N:ℝ)+1) * stepBound a s := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hm
  let V := comp (insert 0 t) 0
  have hp := rooted t
  have hv : V ⊆ insert (0:Site) s := fun _ h =>
    Finset.insert_subset_insert 0 (Finset.mem_powerset.mp ht) (endMem (memComp.mp h))
  have hc : V.card ≤ N+1 :=
    (Finset.card_le_card hv).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs))
  have hl : 0 ≤ stepBound a s := by unfold stepBound; positivity
  have he : ∀ x ∈ V, ∀ z ∈ V, Adj x z → |G a s V z - G a s V x| ≤ stepBound a s := by
    rintro x hx z hz ⟨d,h|h⟩
    · subst z; exact posEdge a hs hp hc hv hx hz
    subst x; rw [abs_sub_comm]; exact posEdge a hs hp hc hv hz hx
  have hb : (0:ℝ) < V.card := by exact_mod_cast Finset.card_pos.mpr ⟨0,hp.1⟩
  rw [groupAvg,abs_div,abs_of_pos hb,div_le_iff₀ hb,mul_comm _ (V.card:ℝ)]
  apply absBound (by positivity) le_rfl
  intro y hy
  exact (pathBound _ hl (hp.2 _ hy) he).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hl)

theorem changeBound (a : Col N D → ℝ) (hs : s.card ≤ N) :
    |alt s (changeAt a)| ≤ 2^N * (((N:ℝ)+1) * stepBound a s) := by
  rw [grouped]
  have hc : (parts s).card ≤ 2^N := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) hs
  have h := absBound (by unfold stepBound; positivity) hc (fun _ h => groupBound a hs h)
  simpa using h
#print axioms changeBound
end AntCut
