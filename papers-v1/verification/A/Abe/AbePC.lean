import AbeCover
open AntTrial AntCycle MeasureTheory Filter Topology Finset
noncomputable section
namespace AntAbe
variable {p : ℝ}
instance q_prob (hp : 0 ≤ p) (hu : p ≤ 1) : IsProbabilityMeasure (Q hp hu) := by
  letI : IsProbabilityMeasure (coin p) := normalized hp hu
  unfold Q
  infer_instance

theorem prob_bits (hp : 0 ≤ p) (hu : p ≤ 1) (s : Finset Plane) (b : Bool) :
    (Q hp hu).real {w | ∀ z ∈ s, w z = b} = bit p b ^ s.card := by
  letI : IsProbabilityMeasure (coin p) := normalized hp hu
  have e : {w : World | ∀ z ∈ s, w z = b} = (↑s : Set Plane).pi (fun _ => ({b} : Set Bool)) := by
    ext w
    simp [Set.mem_pi]
  rw [e,measureReal_def]
  unfold Q
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton b),ENNReal.toReal_prod]
  have h : ((coin p) {b}).toReal = bit p b := atom hp hu b
  simp only [h,prod_const]

theorem percolation_le (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) :
    (Q hp hu).real {w | (cluster w).Infinite} ≤ 4*p^2*(3*p)^n := by
  refine (measureReal_mono (μ:=Q hp hu) (inf_cover n)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ = ∑ _s ∈ paths (n+1), p^(n+1+1) := by
      apply sum_congr rfl
      intro s hs
      rw [lit,prob_bits,(summary_path hs).2.1]
      rfl
    _ = ((paths (n+1)).card:ℝ) * p^(n+1+1) := by simp
    _ ≤ (4*3^n:ℝ) * p^(n+1+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count_paths n) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem lower_pc (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : 0 < (Q hp hu).real {w | (cluster w).Infinite}) : 1/3 ≤ p := by
  by_contra! he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 3*p by positivity)
    (by linarith)).const_mul (4*p^2)
  rw [mul_zero] at ht
  exact h.not_ge (ge_of_tendsto ht (Eventually.of_forall (percolation_le hp hu)))

theorem full (S : Set World) (h : (fun _ => true) ∈ S) :
    (Q (p:=1) zero_le_one le_rfl).real S = 1 := by
  let μ := Q (p:=1) zero_le_one le_rfl
  have hn (z : Plane) : μ {w | w z = false} = 0 := by
    apply (measureReal_eq_zero_iff).mp
    simpa [μ,bit] using prob_bits (p:=1) zero_le_one le_rfl {z} false
  have he : Sᶜ ⊆ ⋃ z : Plane, {w : World | w z = false} := by
    intro w hw
    by_contra hm
    have e : w = (fun _ => true) := by
      funext z
      exact Bool.eq_true_of_not_eq_false (fun hz => hm (Set.mem_iUnion.mpr ⟨z,hz⟩))
    exact hw (e.symm ▸ h)
  have hzero := measure_mono_null he (measure_iUnion_null hn)
  have hle := measure_union_le (μ:=μ) S Sᶜ
  rw [Set.union_compl_self,measure_univ,hzero,add_zero] at hle
  have e : μ S = 1 := le_antisymm prob_le_one hle
  change μ.real S = 1
  rw [measureReal_def,e,ENNReal.toReal_one]

theorem full_inf : (cluster (fun _ => true)).Infinite := by
  intro hf
  let s := cluster (fun _ => true)
  have h₀ : 0 ∈ s := ⟨rfl,Reach.start⟩
  obtain ⟨z,hz,hm⟩ := hf.toFinset.exists_max_image Prod.fst ⟨0,hf.mem_toFinset.mpr h₀⟩
  have h := (hf.mem_toFinset.mp hz).2
  have h' : (z.1+1,z.2) ∈ s := ⟨rfl,h.next (by simp [Near]; omega) rfl⟩
  exact (lt_add_one z.1).not_ge (hm _ (hf.mem_toFinset.mpr h'))

theorem pc_bounds : 1/3 ≤ pc ∧ pc ≤ 1 := by
  let s := {p : ℝ | ∃ (hp : 0 ≤ p) (hu : p ≤ 1), 0 < (Q hp hu).real {w | (cluster w).Infinite}}
  have h : 1 ∈ s := ⟨zero_le_one,le_rfl,by rw [full _ full_inf]; norm_num⟩
  have h' : ∀ x ∈ s, 1/3 ≤ x := by
    rintro x ⟨hp,hu,hx⟩
    exact lower_pc hp hu hx
  exact ⟨le_csInf ⟨1,h⟩ h',csInf_le ⟨_,h'⟩ h⟩
end AntAbe
#print axioms AntAbe.pc_bounds
