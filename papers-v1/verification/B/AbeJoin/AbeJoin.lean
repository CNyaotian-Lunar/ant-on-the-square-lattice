import ExactRoot
import AbeLimit

open AntGlue Filter Topology AntW AntBridge AntCycle AntRoot
namespace AntUpper
variable {c p : ℝ} {N D : ℕ} {R : ℕ → ℕ}

/-- The two endpoint-conditioned edge averages are exactly the full output. -/
theorem rho_output (hp : 0 < p) (hu : p < 1) (x : Col N D → ℝ) :
    rho (R:=D) p (pot p (coeff x)) = output (rate p) x := by
  unfold rho
  simp only [condition_eq p hp]
  rw [total_energy hp hu x]
  simp only [output,weighted,rate,inv_div,Site.odds]

/-- Uniform over all finite vectors, before imposing any low-degree constraint. -/
theorem all_outputs (hc : 0 ≤ c) (ha : AntAbe.Abe c) (hp : c < p) (hu : p < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ N D : ℕ, ∀ x : Col N D → ℝ, K ≤ output (rate p) x := by
  obtain ⟨η,hη,hl⟩ := AntAbe.many_of_abe hc ha p hp hu
  have h0 := hc.trans_lt hp
  refine ⟨η^2/(2*p^2),by positivity,?_⟩
  intro n d x
  rw [← rho_output h0 hu x]
  exact pack_limit h0 hu.le hη.le hl _

theorem crossing_of_abe (hc : 0 ≤ c) (ha : AntAbe.Abe c) : Crossing R c := by
  intro p hp hu
  obtain ⟨K,hK,h⟩ := all_outputs hc ha hp hu
  exact ⟨K,hK,Eventually.of_forall fun n x _ => h n (R n) x⟩

theorem limit_of_abe (h : Growth R) (hc : 1/4 < c) (hu : c < 1)
    (ht : Centroid c) (ha : AntAbe.Abe c) :
    Tendsto (root (value R)) atTop (𝓝 ((1-c)/c)) :=
  limitRoot h hc hu ht (crossing_of_abe (by linarith) ha)
#print axioms rho_output
#print axioms all_outputs
#print axioms crossing_of_abe
#print axioms limit_of_abe
end AntUpper
