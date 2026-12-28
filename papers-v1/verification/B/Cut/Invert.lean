import JointRepair
open AntW AntFlow AntConstruct
noncomputable section
namespace AntCut
variable {s t u b : Shape} {p : Site} {N D M R : ℕ}
lemma cancel (f : Shape → ℝ) (hp : p ∈ s)
    (h : ∀ t ⊆ s.erase p, f (insert p t) = f t) : alt s f = 0 := by
  have e := insertAlt f (Finset.notMem_erase p s)
  rw [Finset.insert_erase hp] at e
  rw [e]
  exact Finset.sum_eq_zero fun t ht => by rw [h t (Finset.mem_powerset.mp ht),sub_self,mul_zero]

def interval (u b : Shape) (r : ℝ) (t : Shape) :=
  if u ⊆ t ∧ Disjoint t b then r else 0

lemma kill (r : ℝ) (hp : p ∈ s) (hu : p ∉ u) (hb : p ∉ b) :
    alt s (interval u b r) = 0 := by
  apply cancel _ hp
  intro t _
  have h : u ⊆ insert p t ↔ u ⊆ t := by
    refine ⟨fun h x hx => ?_,fun h => h.trans (Finset.subset_insert _ _)⟩
    exact (Finset.mem_insert.mp (h hx)).resolve_left (fun e => hu (e ▸ hx))
  simp [interval,h,Finset.disjoint_insert_left,hb]

theorem survives {r : ℝ} (h : alt s (interval u b r) ≠ 0) :
    ∃ B ∈ b.powerset, s = u ∪ B := by
  have hu : u ⊆ s := by
    by_contra hn
    apply h
    apply Finset.sum_eq_zero
    intro t ht
    have hh : ¬ u ⊆ t := fun e => hn (e.trans (Finset.mem_powerset.mp ht))
    simp [interval,hh]
  refine ⟨s \ u,Finset.mem_powerset.mpr ?_,(Finset.union_sdiff_of_subset hu).symm⟩
  intro p hp
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  exact by_contra fun hn => h (kill r ha hb hn)

lemma diagonal (hu : u ⊆ s) (r : ℝ) :
    alt s (interval u ∅ r) = if u = s then (-1:ℝ)^s.card * r else 0 := by
  split
  next h =>
    subst u
    rw [alt,Finset.sum_eq_single_of_mem s (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
    · simp [interval]
    intro t ht hn
    have hh : ¬s ⊆ t := fun e => hn (Finset.Subset.antisymm (Finset.mem_powerset.mp ht) e)
    simp [interval,hh]
  next hn =>
    by_contra h
    obtain ⟨B,hb,he⟩ := survives h
    simp at hb
    simp [hb] at he
    exact hn he.symm

lemma inversion (a : Col N D → ℝ) (s : Shape) :
    (-1:ℝ)^s.card * alt s (evalSet a) = ext a s := by
  have hh (t : Shape) (ht : t ∈ s.powerset) :
      evalSet a t = ∑ u ∈ s.powerset, interval u ∅ (ext a u) t := by
    simp only [interval,Finset.disjoint_empty_right,and_true,← Finset.sum_filter]
    have he : s.powerset.filter (fun u => u ⊆ t) = t.powerset := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (Finset.mem_powerset.mp ht),h⟩⟩
    rw [he,evalSet]
  rw [alt,Finset.sum_congr rfl (fun t ht => by rw [hh t ht,Finset.mul_sum]),Finset.sum_comm]
  have h := Finset.sum_congr (s₁ := s.powerset) rfl
    (fun u hu => diagonal (Finset.mem_powerset.mp hu) (ext a u))
  unfold alt at h
  rw [h]
  simp [← mul_assoc,← mul_pow]

theorem actualChange (x : Col M D → ℝ) (i : Col N R) :
    delta N R x i = (-1:ℝ)^i.val.card * alt i.val
      (fun t => F (cut N D x) t - U (cut N D x) (insert 0 t) 0) := by
  have h : ext (cut N D x) i.val = ext x i.val := by
    unfold ext cut
    split
    · rfl
    next hn =>
      have he : i.val ∉ cols M D := fun e => hn (larger _ e ((col_spec _).mp i.property).2.2 le_rfl)
      simp [he]
  change coeff (cut N D x) i.val - ext x i.val = _
  rw [← h,← inversion]
  simp only [coeff,alt,atRoot,mul_sub,Finset.sum_sub_distrib]
#print axioms actualChange
#print axioms survives
end AntCut
