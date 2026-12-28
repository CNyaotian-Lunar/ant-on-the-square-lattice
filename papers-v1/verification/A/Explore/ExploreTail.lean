import ExplorePath
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
namespace AntCycle
noncomputable section

theorem power_tail {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) (N : ℕ) :
    (1-a) * (∑ i ∈ Finset.range N, ((i:ℝ)+1)^(-a)) ≤ (N:ℝ)^(1-a) := by
  induction N with
  | zero => simp [Real.zero_rpow (sub_pos.mpr hu).ne']
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,Nat.cast_succ]
    let x := (n:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have h : -1 ≤ -1 / x := by
      rw [le_div_iff₀ hx]
      unfold x
      linarith [(Nat.cast_nonneg (α:=ℝ) n)]
    have h1 := rpow_one_add_le_one_add_mul_self h (sub_nonneg.mpr hu.le) (by linarith : 1-a ≤ 1)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le (1-a))
    have he : x * (1 + -1 / x) = (n:ℝ) := by field_simp; unfold x; ring
    rw [← Real.mul_rpow hx.le (by linarith), he] at h2
    have hi : x^(1-a) * (1+(1-a)*(-1/x)) = x^(1-a) - (1-a)*x^(-a) := by
      rw [show 1-a = 1 + -a by ring,Real.rpow_add hx,Real.rpow_one]
      field_simp
      ring
    rw [hi] at h2
    change _ + (1-a)*x^(-a) ≤ x^(1-a)
    linarith

def slot {m : ℕ} {d : Bool} (z : Site m d) : Fin (2*m+1) × Fin (2*m+1) :=
  let h := panel_spec z
  (⟨(depth z).toNat, by unfold depth; split <;> split_ifs at h <;> omega⟩,
   ⟨(if d then z.val.2 else z.val.1).toNat, by split <;> split_ifs at h <;> omega⟩)

theorem slot_inj {m : ℕ} {d : Bool} : Function.Injective (@slot m d) := by
  intro z y e
  have h := panel_spec z
  have g := panel_spec y
  have h1 := congrArg (fun t => t.1.val) e
  have h2 := congrArg (fun t => t.2.val) e
  apply Subtype.ext
  cases d <;> simp [slot,depth,Prod.ext_iff] at h1 h2 ⊢ <;> omega

private theorem inj_sum {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (u : I → J) (hu : Function.Injective u) (g : I → ℝ) (f : J → ℝ)
    (hf : ∀ t, 0 ≤ f t) (h : ∀ i, g i ≤ f (u i)) : ∑ i, g i ≤ ∑ t, f t := by
  calc
    _ ≤ ∑ i, f (u i) := Finset.sum_le_sum fun i _ => h i
    _ = ∑ t ∈ Finset.univ.image u, f t := (Finset.sum_image hu.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hf t)

theorem query_bound {a C c : ℝ} {m : ℕ} {d : Bool} (ha : 0 ≤ a) (hu : a < 1)
    (hc : 0 ≤ c) (hv : c ≤ 1) (hC : 0 ≤ C)
    (hs : ∀ z : Site m d, avg c (hit (sideArm z)) ≤ C * ((depth z).toNat + (1:ℝ)) ^ (-a)) :
    (1-a) * (avg c (credit (@frontierMark m d) Finset.univ) * c) ≤
      C * (↑(2*m+1 : ℕ) : ℝ)^(2-a) := by
  let N := 2*m+1
  let f := fun t : Fin N × Fin N => C * ((t.1.val:ℝ)+1)^(-a)
  have he : avg c (credit (@frontierMark m d) Finset.univ) =
      ∑ z : Site m d, avg c (hit (frontierMark z)) := by
    simp only [avg, credit, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hsum : avg c (credit (@frontierMark m d) Finset.univ) * c ≤ ∑ t, f t := by
    rw [he,Finset.sum_mul]
    refine inj_sum (@slot m d) slot_inj _ f ?_ (fun z => (charge hc hv z).trans (hs z))
    intro t
    dsimp [f]
    exact mul_nonneg hC (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
  refine (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hu.le)).trans ?_
  have e : ∑ t, f t = (N:ℝ) * (C * ∑ i ∈ Finset.range N, ((i:ℝ)+1)^(-a)) := by
    rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)+1)^(-a))]
    simp [f,Finset.mul_sum]
  rw [e]
  change _ ≤ C * (N:ℝ)^(2-a)
  have hn : 0 < (N:ℝ) := by unfold N; positivity
  rw [show 2-a = 1+(1-a) by ring,Real.rpow_add hn,Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left (power_tail ha hu N) (mul_nonneg hC hn.le)]
end
end AntCycle
#print axioms AntCycle.query_bound


