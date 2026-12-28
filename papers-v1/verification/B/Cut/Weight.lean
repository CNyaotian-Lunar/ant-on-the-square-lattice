import Candidates
import Mathlib.Data.Real.Sqrt
open AntW AntFlow
noncomputable section
namespace AntCut
variable {N D R : ℕ} {s u : Shape}
def weight (a : Col N D → ℝ) (s : Shape) : ℝ :=
  ∑ i : LowIdx N D, if s ∈ candidates (N+1) i.2.val.2 then lowVec a i ^ 2 else 0

lemma wpos (a : Col N D → ℝ) (s : Shape) : 0 ≤ weight a s :=
  Finset.sum_nonneg fun _ _ => by split <;> first | exact sq_nonneg _ | exact le_rfl
lemma point (a : Col N D → ℝ) (d : Bool) (hc : u.card < N)
    (hs : s ∈ candidates (N+1) u) : |residual a (d,u)| ≤ Real.sqrt (weight a s) := by
  by_cases he : (d,u) ∈ outputs N D
  · let i : LowIdx N D := (⟨u.card,hc⟩,⟨(d,u),he⟩)
    have h : (if s ∈ candidates (N+1) i.2.val.2 then lowVec a i ^ 2 else 0) ≤ weight a s :=
      Finset.single_le_sum (f := fun j : LowIdx N D =>
        if s ∈ candidates (N+1) j.2.val.2 then lowVec a j ^ 2 else 0)
        (fun _ _ => by dsimp only; split <;> first | exact sq_nonneg _ | exact le_rfl) (Finset.mem_univ i)
    simpa [i,lowVec,hs,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h
  rw [outside a _ he,abs_zero]
  exact Real.sqrt_nonneg _

def multiplicity (N : ℕ) : ℝ := 16^(N+1) * ((N+1:ℝ) * 2^((N+1)*4))
lemma weightSum (a : Col N D → ℝ) (R : ℕ) :
    (∑ i : Col N R, weight a i.val) ≤ multiplicity N * lowEnergy N a := by
  rw [← Finset.sum_subtype (cols N R) (fun _ => Iff.rfl) (weight a)]
  unfold weight
  rw [Finset.sum_comm,← lowSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : ((cols N R).filter fun s => s ∈ candidates (N+1) i.2.val.2) ⊆
      candidates (N+1) i.2.val.2 := fun _ hs => (Finset.mem_filter.mp hs).2
  unfold multiplicity
  exact_mod_cast (Finset.card_le_card h).trans (count _ _)
#print axioms weightSum
#print axioms point
end AntCut
