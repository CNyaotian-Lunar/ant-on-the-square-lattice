import Operator
open AntW AntFlow AntConstruct AntPair
noncomputable section
namespace AntMean
open scoped Classical
variable {N R M : ℕ} {E H : ℝ} {a b : Field}
def TopMass (b : Field) (N : ℕ) (H : ℝ) :=
  ∀ S : Finset Shape, (∀ t ∈ S, t.card = N) → ∑ t ∈ S, (b t)^2 ≤ H

lemma individual (hn : 0 < N) (ha : Control (a-b) N E) (hb : fixed b N)
    (ht : TopMass b N H) (f : Site) (S : Finset Shape) (hs : ∀ s ∈ S, s.card = N) :
    ∑ s ∈ S, (repaired a s f)^2 ≤ 2 * (((2:ℝ)^51)^N * E + H) := by
  let T := S.image (view f)
  have hi : Function.Injective (view f) :=
    Function.LeftInverse.injective (g:=view (-f)) (AntConstruct.back f)
  have hc : ∀ t ∈ T, t.card = N := by
    intro t hm
    obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp hm
    rw [viewCard,hs s h]
  have hh := add_le_add (operatorBound hn ha T (fun t h => (hc t h).le)) (ht T hc)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  unfold T
  rw [← Finset.sum_add_distrib,Finset.sum_image hi.injOn,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s h
  have he : s ≠ ∅ := Finset.card_pos.mp (by rw [hs s h]; exact hn) |>.ne_empty
  rw [← deltaEq,preserves hb (hs s h).le,input,if_neg he,Int.cast_zero,add_zero]
  nlinarith [sq_nonneg (repaired a s f - 2*b (view f s))]

lemma directionCost (hn : 0 < N) (ha : Control (a-b) N E) (hb : fixed b N)
    (ht : TopMass b N H) (d : Bool) (R : ℕ) :
    ∑ s ∈ rows N R d, (flowM a N d s)^2 ≤ 8 * (((2:ℝ)^51)^N * E + H) := by
  have hc : ∀ t ∈ rows N R d, t.card = N := fun _ h => (Finset.mem_filter.mp h).2.1
  have hh := add_le_add (individual hn ha hb ht (L d 0) _ hc) (individual hn ha hb ht (U d 0) _ hc)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s h
  rw [flowM,if_pos (hc s h).le,curlRepaired]
  nlinarith [sq_nonneg (repaired a s (L d 0) + repaired a s (U d 0))]

theorem finiteBound (hn : 0 < N) (hl : Local a M) (he : a ∅ = 0) (hr : M+N+1 ≤ R)
    (ha : Control (a-b) N E) (hb : fixed b N) (ht : TopMass b N H) :
    sInf (flows N R) ≤ 16 * (((2:ℝ)^51)^N * E + H) := by
  have hf : cost N R (flowM a N) ∈ flows N R :=
    ⟨_,feasible a he hl hr,empty a he N false,rfl⟩
  have hu : BddBelow (flows N R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨J,_,_,rfl⟩
    unfold cost
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intros <;> positivity
  refine (csInf_le hu hf).trans ?_
  unfold cost
  linarith [directionCost hn ha hb ht true R,directionCost hn ha hb ht false R]
#print axioms finiteBound
end AntMean

