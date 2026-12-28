import AbePC
import Moment
open AntW AntCut AntTrial AntRoot AntUpper Finset AntBridge AntAbe
noncomputable section
namespace AntVolume
variable {M R : ℕ} {p : ℝ} {a : Shape → ℝ}

lemma mass_le (hp : 0 < p) (hu : p < 1) (ha : Represents p R a) (M : ℕ) :
    AntUpper.moment (rate p) (takeCol M R a) ≤ AntTrial.moment p R := by
  rw [← energy_eq hp hu ha]
  have ho : (rate p)⁻¹ = Site.odds p := by simp [rate,Site.odds]
  unfold AntUpper.moment AntUpper.weighted mass
  simp only [ho,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ s ∈ cols M R, Site.odds p ^ s.card * a s ^ 2 := by
      apply sum_congr rfl
      intro s hs
      have hh : s.card ∈ range (M+1) := mem_range.mpr (Nat.lt_succ_of_le ((col_spec _).mp hs).2.2)
      simp [hh,AntCut.ext,hs,takeCol]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s _ _ =>
      mul_nonneg (pow_nonneg (div_nonneg hp.le (sub_pos.mpr hu).le) _) (sq_nonneg _))

lemma top_zero (a : Shape → ℝ) (hM : (box R).card < M) :
    layer M (takeCol M R a) = 0 := by
  have he : powersetCard M (box R) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨hs,hh⟩ := mem_powersetCard.mp hs
    exact hM.not_ge (hh ▸ card_le_card hs)
  apply le_antisymm _ (layerPos _ _)
  rw [layer_eq]
  apply sum_nonpos
  intro d _
  rw [cost_same]
  have h := Site.cost_top (box R) 0 (trans d) (imposed d) a ((Nat.zero_le _).trans_lt hM)
  simpa [he] using h

lemma output_le (hp : 0 < p) (hu : p < 1) (ha : Represents p R a)
    (hM : (box R).card < M) :
    output (rate p) (takeCol M R a) ≤ AntCycle.avg p (AntCycle.hit (bad R)) / p^2 := by
  have ho : (rate p)⁻¹ = AntP1.odds p := by simp [rate,AntP1.odds]
  unfold output AntUpper.weighted
  simp only [sum_range_succ,top_zero a hM,mul_zero,add_zero,ho]
  exact low_bound hp hu ha

theorem centroid {c : ℝ} (hc : c ≤ 1) (hv : VolumeTail c) : AntUpper.Centroid c := by
  intro p hp' hpc
  have hp : 0 < p := by linarith
  have hu := hpc.trans_le hc
  obtain ⟨C,k,hC,hk,h⟩ := hv p hp hu.le hpc
  have ht : Tail p (C/p) k := by
    intro R
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm,← root_prob hp.le hu.le]
    exact h R
  obtain ⟨B,hB,hm⟩ := uniform hp.le hu.le (by positivity : 0 < C/p) hk ht
  refine ⟨B,C/p/p^2,k,hB,by positivity,hk,Filter.Eventually.of_forall fun R => ?_⟩
  obtain ⟨a,ha⟩ := represent hp hu R
  refine ⟨(box R).card+1,takeCol _ R a,(mass_le hp hu ha _).trans (hm R),
    (output_le hp hu ha (Nat.lt_succ_self _)).trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (ht R) (sq_nonneg _)

theorem pc_centroid (hv : AntAbe.VolumeTail AntAbe.pc) : AntUpper.Centroid AntAbe.pc :=
  centroid pc_bounds.2 hv
end AntVolume
#print axioms AntVolume.pc_centroid


