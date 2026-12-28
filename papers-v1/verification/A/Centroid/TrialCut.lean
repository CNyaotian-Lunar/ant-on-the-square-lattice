import CrossActual
open Finset AntW AntBridge ActualP1
noncomputable section
namespace AntTrial
variable {N R : ℕ} {p : ℝ}

def takeCol (N R : ℕ) (a : Shape → ℝ) (s : Col N R) := a s.val

theorem same (N R : ℕ) (a : Shape → ℝ) {s : Shape} (hs : s ≠ ∅) :
    Site.pad (box R) (coeff (takeCol N R a)) s = Site.pad (box R) (Site.truncate N a) s := by
  by_cases h : s ⊆ box R
  · by_cases hn : s.card ≤ N <;> simp [Site.pad,h,Site.truncate,coeff,cols,hs,hn,takeCol]
  · simp [Site.pad,h]

theorem cost_same (N R : ℕ) (a : Shape → ℝ) (d : Bool) (j : ℕ) :
    Site.cost (box R) 0 (trans d) (imposed d) (coeff (takeCol N R a)) j =
    Site.cost (box R) 0 (trans d) (imposed d) (Site.truncate N a) j := by
  unfold Site.cost
  apply sum_congr rfl
  intro s _
  have he : Site.keep (trans d) (Site.pad (box R) (coeff (takeCol N R a))) s =
      Site.keep (trans d) (Site.pad (box R) (Site.truncate N a)) s := by
    by_cases hs : s = ∅
    · simp [hs,Site.keep_zero]
    · unfold Site.keep Site.shift
      rw [same N R a hs,same N R a (by simpa using hs)]
  unfold Site.residual
  rw [he]
  unfold Site.drop Site.shift
  rw [same N R a (by simp),same N R a (by simp)]

theorem top (hp : 0 < p) (hu : p < 1) (hn : 0 < N) (a : Shape → ℝ) :
    AntP1.odds p ^ N * layer N (takeCol N R a) ≤
      8 * ∑ s ∈ (box R).powerset, Site.odds p ^ s.card * a s ^ 2 := by
  have ht (d : Bool) := Site.cost_top (box R) 0 (trans d) (imposed d) a hn
  have ho : 0 ≤ Site.odds p := div_nonneg hp.le (sub_pos.mpr hu).le
  have h : Site.odds p ^ N * (∑ s ∈ powersetCard N (box R), a s ^ 2) ≤
      ∑ s ∈ (box R).powerset, Site.odds p ^ s.card * a s ^ 2 := by
    rw [mul_sum]
    calc
      _ = ∑ s ∈ powersetCard N (box R), Site.odds p ^ s.card * a s ^ 2 := by
        apply sum_congr rfl
        intro s hs
        rw [(mem_powersetCard.mp hs).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1)
        (fun _ _ _ => mul_nonneg (pow_nonneg ho _) (sq_nonneg _))
  rw [layer_eq,Fintype.sum_bool,cost_same,cost_same]
  change Site.odds p ^ N * _ ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left (ht true) (pow_nonneg ho N),
    mul_le_mul_of_nonneg_left (ht false) (pow_nonneg ho N)]

theorem low_dir (hp : 0 < p) (hu : p < 1) (a : Shape → ℝ) (d : Bool) :
    (∑ j ∈ range N, Site.odds p ^ j *
      Site.cost (box R) 0 (trans d) (imposed d) (coeff (takeCol N R a)) j) ≤
      Site.mse p (box R) 0 (trans d) (imposed d) a := by
  rw [Site.by_degree hp hu (trans d) (show (0:AntW.Site) ∉ box R from notMem_erase _ _)]
  let W := Site.window (box R) 0 (trans d)
  let f := fun j => Site.odds p ^ j * Site.cost (box R) 0 (trans d) (imposed d) a j
  have ho : 0 ≤ Site.odds p := div_nonneg hp.le (sub_pos.mpr hu).le
  calc
    _ = ∑ j ∈ range N, f j := by
      apply sum_congr rfl
      intro j hj
      rw [cost_same,Site.cost_low _ _ _ _ _ (mem_range.mp hj)]
    _ ≤ ∑ j ∈ range (W.card+1), f j := by
      rcases le_total N (W.card+1) with h|h
      · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun j _ _ =>
          mul_nonneg (pow_nonneg ho _) (sum_nonneg fun _ _ => sq_nonneg _))
      · apply le_of_eq
        symm
        apply sum_subset (range_mono h)
        intro j _ hj
        have hl := Nat.le_of_not_lt (mt mem_range.mpr hj)
        unfold f Site.cost
        rw [sum_eq_zero,mul_zero]
        intro s hs
        obtain ⟨he,hj'⟩ := mem_powersetCard.mp hs
        exact False.elim ((Nat.not_le_of_lt hl) (hj' ▸ card_le_card he))
end AntTrial
#print axioms AntTrial.top
#print axioms AntTrial.low_dir
