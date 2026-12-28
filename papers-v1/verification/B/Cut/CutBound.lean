import Top
open AntW AntPair
noncomputable section
namespace AntCut
variable {M N D R : ℕ}
def lowEnergy (N : ℕ) (x : Col M D → ℝ) := ∑ j ∈ Finset.range N, layer j x
def normSq (x : Col M D → ℝ) := ∑ i, x i ^ 2
lemma lowerCut (x : Col M D → ℝ) (hd : D ≤ R) :
    lowEnergy N (cut N R x) = lowEnergy N x :=
  Finset.sum_congr rfl (fun _ h => lowerLayer x hd (Finset.mem_range.mp h))

lemma mass_le (x : Col M D → ℝ) (j : ℕ) : mass x j ≤ normSq x := by
  trans ∑ s ∈ cols M D, ext x s ^ 2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  apply le_of_eq
  rw [Finset.sum_subtype (p:=fun s => s ∈ cols M D) (F:=inferInstanceAs (Fintype (Col M D)))
    (cols M D) (fun _ => Iff.rfl)]
  simp [normSq,ext]

lemma addTop (x y : Col N R → ℝ) (hn : 0 < N) :
    layer N (x+y) ≤ 2 * layer N x + 2 * layer N y := by
  rw [layerSum,layerSum,layerSum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  have hc := (Finset.mem_filter.mp he).2
  have hh : e ≠ (true,∅) := by rintro rfl; simp at hc; omega
  have hu : residual (x+y) e = residual x e + residual y e := by
    simp [residual,field,hh,mul_add,Finset.sum_add_distrib]
  rw [hu]
  nlinarith [sq_nonneg (residual x e - residual y e)]

theorem minimum {g : Col N R → ℝ} (hg : AntExact.Low g) :
    sInf (potentials N R) ≤ layer N g := by
  exact csInf_le (show BddBelow (potentials N R) from by
    refine ⟨0,?_⟩
    rintro _ ⟨x,_,rfl⟩
    rw [layerSum]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ⟨g,hg,rfl⟩

theorem corrected (x : Col M D → ℝ) (y : Col N R → ℝ) (hn : 0 < N)
    (hd : D ≤ R) (hg : AntExact.Low (cut N R x + y)) {L : ℝ}
    (hy : normSq y ≤ L * lowEnergy N (cut N R x)) :
    sInf (potentials N R) ≤ 16 * (mass x N + L * lowEnergy N x) := by
  rw [lowerCut x hd] at hy
  refine le_trans (minimum hg) (le_trans (addTop _ _ hn) ?_)
  linarith [topCut x hn hd,top y hn,mass_le y N]

theorem weighted (x : Col M D → ℝ) (hn : 0 < N) (hd : D ≤ R) :
    energy (cut N R x) ≤ 8 * mass x N + 8^N * lowEnergy N x := by
  change layer N (cut N R x) + 8^N * lowEnergy N (cut N R x) ≤ _
  rw [lowerCut x hd]
  exact add_le_add (topCut x hn hd) le_rfl
#print axioms corrected
#print axioms weighted
end AntCut
