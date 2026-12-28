import ColumnsF
open AntW AntFlow AntConstruct
noncomputable section
namespace AntMean
variable {s t P : Shape} {p : Site} {N : ℕ}
def deltaV (a : Field) (t : Shape) (p : Site) := alt t (fun u => a (view p u))
def deltaA (a : Field) (t : Shape) :=
  (∑ p ∈ part t 0, deltaV a t p) / (part t 0).card
def block (a : Field) (s P : Shape) (p : Site) :=
  alt s (fun t => if part t 0 = P then deltaV a t p else 0)
def meanBlock (a : Field) (s P : Shape) := (∑ p ∈ P, block a s P p) / P.card

lemma expand (a : Field) (s P : Shape) (p : Site) :
    block a s P p = ∑ u ∈ s.powerset, alt s (termF P u ((-1:ℝ)^u.card * a (view p u))) := by
  unfold block alt
  rw [Finset.sum_comm (s:=s.powerset) (t:=s.powerset) (f:=fun u t =>
    (-1:ℝ)^t.card * termF P u ((-1:ℝ)^u.card * a (view p u)) t)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.mul_sum]
  by_cases h : part t 0 = P
  · simp only [h,if_true,termF,true_and,← Finset.sum_filter]
    have he : s.powerset.filter (fun u => u ⊆ t) = t.powerset := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨And.right,fun e => ⟨e.trans (Finset.mem_powerset.mp ht),e⟩⟩
    rw [he]; rfl
  simp [termF,h]
lemma meanEq (a : Field) (s P : Shape) : meanBlock a s P =
    alt s (fun t => if part t 0 = P then deltaA a t else 0) := by
  unfold meanBlock block alt
  rw [Finset.sum_comm,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : part t 0 = P
  · simp only [deltaA,h,if_true,← Finset.mul_sum,div_eq_mul_inv,mul_assoc]
  simp [h]
lemma grouped (a : Field) (s : Shape) :
    alt s (deltaA a) = ∑ P ∈ partsF s, meanBlock a s P := by
  simp only [meanEq,alt]
  rw [Finset.sum_comm (s:=partsF s)]
  apply Finset.sum_congr rfl
  intro t ht
  have hm : part t 0 ∈ partsF s := Finset.mem_image_of_mem _ ht
  rw [← Finset.mul_sum]
  simp [hm]
lemma groupBound (a : Field) (hs : s.card ≤ N) (hm : P ∈ partsF s) :
    |meanBlock a s P| ≤ 2^N * (2^N * Real.sqrt (mass a s N)) := by
  have hp : (0:ℝ) < P.card := by exact_mod_cast (sizePart hs hm).2.2
  rw [meanBlock,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (P.card:ℝ)]
  apply AntCut.absBound (by positivity) le_rfl
  intro p hx
  rw [expand]
  have he : s.powerset.card ≤ 2^N := by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) hs
  have h := AntCut.absBound (by positivity) he
    (fun _ hu => singleBound a hs hm hx (Finset.mem_powerset.mp hu))
  simpa using h
theorem row (a : Field) (hs : s.card ≤ N) :
    |alt s (deltaA a)| ≤ 2^N * (2^N * (2^N * Real.sqrt (mass a s N))) := by
  rw [grouped]
  have hc : (partsF s).card ≤ 2^N := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) hs
  have h := AntCut.absBound (by positivity) hc (fun _ h => groupBound a hs h)
  simpa using h
#print axioms row
end AntMean
