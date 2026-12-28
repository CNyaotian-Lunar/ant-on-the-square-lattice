import FaceBlocks
open AntW AntFlow AntConstruct
noncomputable section
namespace AntMean
variable {s : Shape} {N : ℕ} {E : ℝ} {a : Field}
def Control (a : Field) (N : ℕ) (E : ℝ) :=
  ∀ S : Finset Shape, (∀ t ∈ S, t.card ≤ N) → ∑ t ∈ S, (a t)^2 ≤ E

lemma columnBound (hn : 0 < N) (u : Shape) :
    ((columns (N*4+1) u).card:ℝ) ≤ 2^(45*N) := by
  let k := N*4+1
  have h : ((columns k u).card:ℝ) ≤ (16:ℝ)^k * ((k:ℝ) * 2^(k*4)) := by
    exact_mod_cast count k u
  have hk : (k:ℝ) ≤ 2^k := by linarith [AntCut.poly k]
  refine h.trans ?_
  rw [show (16:ℝ)=2^4 by norm_num,← pow_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk
    (by positivity : (0:ℝ) ≤ 2^(k*4))) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
lemma allMass (hn : 0 < N) (ha : Control a N E) (S : Finset Shape) (hs : ∀ s ∈ S, s.card ≤ N) :
    ∑ s ∈ S, mass a s N ≤ (2:ℝ)^(45*N) * E := by
  let T := S.biUnion fun s => allowed s N
  have hT : ∀ u ∈ T, u.card ≤ N := by
    intro u hu
    obtain ⟨s,h,h'⟩ := Finset.mem_biUnion.mp hu
    exact sizeAllowed (hs s h) h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha T hT) (by positivity : (0:ℝ) ≤ 2^(45*N)))
  have he (s : Shape) (h : s ∈ S) :
      mass a s N = ∑ u ∈ T, if u ∈ allowed s N then (a u)^2 else 0 := by
    rw [← Finset.sum_filter]
    have e : T.filter (· ∈ allowed s N) = allowed s N := by
      ext u
      rw [Finset.mem_filter]
      exact ⟨And.right,fun hu => ⟨Finset.mem_biUnion.mpr ⟨s,h,hu⟩,hu⟩⟩
    rw [e]; rfl
  rw [Finset.sum_congr rfl he,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : S.filter (fun s => u ∈ allowed s N) ⊆ columns (N*4+1) u :=
    fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
  exact (Nat.cast_le.mpr (Finset.card_le_card h)).trans (columnBound hn u)

end AntMean

