import Exact
import Mathlib.Tactic.FieldSimp
namespace AntExact
noncomputable section
open AntW
variable {R N : ℕ}

def family (R k : ℕ) : Finset Shape :=
  (Finset.range (k+1)).biUnion (fun l => (free l (R-l)).powerset)

lemma inFamily (R k : ℕ) (t : Shape) :
    t ∈ family R k ↔ ∃ i ≤ k, t ⊆ free i (R-i) := by
  simp [family,Nat.lt_succ_iff]

lemma succFamily (R k : ℕ) :
    family R (k+1) = family R k ∪ (free (k+1) (R-(k+1))).powerset := by
  ext t
  rw [inFamily,Finset.mem_union,inFamily,Finset.mem_powerset]
  constructor
  · rintro ⟨i,hi,ht⟩
    rcases hi.eq_or_lt with rfl|h
    · exact Or.inr ht
    exact Or.inl ⟨i,by omega,ht⟩
  · rintro (⟨i,hi,ht⟩|ht)
    · exact ⟨i,by omega,ht⟩
    exact ⟨_,le_rfl,ht⟩

lemma meet (R k : ℕ) :
    family R k ∩ (free (k+1) (R-(k+1))).powerset = (free k (R-1-k)).powerset := by
  ext t
  rw [Finset.mem_inter,inFamily,Finset.mem_powerset,Finset.mem_powerset]
  constructor
  · rintro ⟨⟨i,hi,ht⟩,hs⟩ z hz
    have h := (memFree _ _ _).mp (ht hz)
    have g := (memFree _ _ _).mp (hs hz)
    rw [memFree]
    omega
  · intro h
    constructor
    · refine ⟨k,le_rfl,?_⟩
      intro z hz
      have := (memFree _ _ _).mp (h hz)
      rw [memFree]
      omega
    · intro z hz
      have := (memFree _ _ _).mp (h hz)
      rw [memFree]
      omega

def H (g : Shape → ℝ) (R k : ℕ) :=
  ∑ l ∈ Finset.range k, ∑ t ∈ (free l (R-l)).powerset, g t

lemma telescope (g : Shape → ℝ) (R k : ℕ) :
    (∑ t ∈ family R k, g t) = H g R (k+1) - H g (R-1) k := by
  induction k with
  | zero => simp [H,family]
  | succ k ih =>
    have h := Finset.sum_union_inter (s₁ := family R k) (s₂ := (free (k+1) (R-(k+1))).powerset) (f := g)
    rw [meet,ih,← succFamily] at h
    unfold H at h ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ (n := k) (f := fun l => ∑ t ∈ (free l (R-1-l)).powerset, g t)]
    linarith

theorem mass (x : Col N R → ℝ) : ∑ t ∈ family R R, residual x (true,t) = 1 := by
  rw [telescope (fun t => residual x (true,t))]
  simpa only [intervalSum,H,Nat.add_sub_cancel] using certificate x

lemma sizeFree (l r : ℕ) : (free l r).card = l+r := by
  unfold free
  rw [Finset.card_product,Finset.card_singleton,mul_one,Finset.card_union_of_disjoint,
    Int.card_Icc,Int.card_Icc]
  · omega
  · rw [Finset.disjoint_left]
    intro z hz hw
    rw [Finset.mem_Icc] at hz hw
    omega

lemma countH (R k j : ℕ) (hk : k ≤ R+1) :
    H (fun t => if t.card = j then 1 else 0) R k = (k:ℝ) * R.choose j := by
  unfold H
  calc
    _ = ∑ _l ∈ Finset.range k, (R.choose j : ℝ) := by
      apply Finset.sum_congr rfl
      intro l hl
      have he : l+(R-l) = R := by have := Finset.mem_range.mp hl; omega
      rw [← Finset.sum_filter,← Finset.powersetCard_eq_filter,Finset.sum_const,
        Finset.card_powersetCard,sizeFree,he]
      simp
    _ = _ := by simp

theorem count (R j : ℕ) :
    ((family R R).filter (fun t => t.card = j)).card = (j+1) * R.choose j := by
  have h := telescope (fun t => if t.card = j then 1 else 0) R R
  rw [countH _ _ _ (by omega),countH _ _ _ (by omega),
      ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h]
  push_cast
  cases R with
  | zero => cases j <;> simp
  | succ r =>
    rw [Nat.succ_sub_one]
    by_cases hj : j ≤ r+1
    · have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq r j)
      push_cast [Nat.cast_sub hj] at he
      push_cast
      linarith
    · rw [Nat.choose_eq_zero_of_lt (by omega : r < j),
        Nat.choose_eq_zero_of_lt (by omega : r+1 < j)]
      simp


def D (R j : ℕ) : ℝ := ↑((j+1)*R.choose j)
def S (x : Col N R → ℝ) (j : ℕ) :=
  ∑ t ∈ (family R R).filter (fun t => t.card = j), residual x (true,t)

lemma split (x : Col N R → ℝ) : S x N + ∑ j ∈ Finset.range N, S x j = 1 := by
  rw [add_comm,← Finset.sum_range_succ,← mass x]
  unfold S
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : (true,t) ∈ outputs N R
  · have h : t.card < N+1 := Nat.lt_succ_of_le (supported (⟨(true,t),ht⟩ : Row N R)).1
    simp [h]
  · simp [outside x _ ht]

lemma subsetEnergy (x : Col N R → ℝ) (j : ℕ) :
    (∑ t ∈ (family R R).filter (fun t => t.card = j), residual x (true,t)^2) ≤ layer j x := by
  let U := ((family R R).filter (fun t => t.card = j)).image (fun t => (true,t))
  let f : Edge → ℝ := fun e => if e.2.card = j then residual x e ^ 2 else 0
  have hh : (∑ e ∈ U, f e) = ∑ t ∈ (family R R).filter (fun t => t.card = j),
      residual x (true,t)^2 := by
    unfold U
    rw [Finset.sum_image (by intro a _ b _ he; exact congrArg Prod.snd he)]
    apply Finset.sum_congr rfl
    intro t ht
    simp [f,(Finset.mem_filter.mp ht).2]
  rw [← hh]
  have he : layer j x = ∑ e ∈ outputs N R, f e := by
    exact (Finset.sum_subtype (outputs N R) (p := fun e => e ∈ outputs N R) (fun _ => Iff.rfl) f).symm
  rw [he]
  calc
    _ = ∑ e ∈ U ∩ outputs N R, f e := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro e he' hne
      have ho : e ∉ outputs N R := fun h => hne (Finset.mem_inter.mpr ⟨he',h⟩)
      simp [f,outside x _ ho]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      intro e _ _
      unfold f
      split
      · exact sq_nonneg _
      · exact le_rfl

lemma dual (x : Col N R → ℝ) (j : ℕ) (a : ℝ) :
    2*a*S x j ≤ layer j x + D R j * a^2 := by
  let T := (family R R).filter (fun t => t.card = j)
  have hd : D R j * a^2 = ∑ _t ∈ T, a^2 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    simp only [T,count,D]
  rw [hd]
  refine le_trans ?_ (add_le_add (subsetEnergy x j) le_rfl)
  unfold S
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  nlinarith [sq_nonneg (a - residual x (true,t))]

def Z (N R : ℕ) := D R N + ((8:ℝ)^N)⁻¹ * ∑ j ∈ Finset.range N, D R j

lemma optimize {d e : ℝ} (h : ∀ a : ℝ, 2*a ≤ e + d*a^2) : d⁻¹ ≤ e := by
  by_cases hd : d = 0
  · simpa [hd] using h 0
  have he : d * (d⁻¹)^2 = d⁻¹ := by field_simp
  have ht := h d⁻¹
  rw [he] at ht
  linarith

theorem lower (x : Col N R → ℝ) : (Z N R)⁻¹ ≤ energy x := by
  apply optimize
  intro a
  let w := (8:ℝ)^N
  have hw : 0 < w := pow_pos (by norm_num) _
  have h : ∀ j : ℕ, 2*a*S x j ≤ w * layer j x + w⁻¹ * D R j * a^2 := by
    intro j
    have h0 := mul_le_mul_of_nonneg_left (dual x j (a/w)) hw.le
    convert h0 using 1 <;> field_simp
  have hl := Finset.sum_le_sum (s := Finset.range N) (fun j _ => h j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum] at hl
  have ht := add_le_add (dual x N a) hl
  rw [← mul_add,split,mul_one] at ht
  unfold Z energy
  dsimp [w] at ht
  linarith

theorem exactLower {x : Col N R → ℝ} (h : Low x) :
    (D R N)⁻¹ ≤ layer N x := by
  have hh : ∑ j ∈ Finset.range N, S x j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro t ht
    by_cases he : (true,t) ∈ outputs N R
    · apply h ⟨(true,t),he⟩
      exact ((Finset.mem_filter.mp ht).2).trans_lt (Finset.mem_range.mp hj)
    · exact outside _ _ he
  have hs := split x
  rw [hh,add_zero] at hs
  apply optimize
  intro a
  simpa [hs] using dual x N a

#check count
#check lower
#check exactLower
#print axioms count
#print axioms lower
#print axioms exactLower
end
end AntExact

namespace AntExact
open AntW
variable {R N : ℕ}

lemma binomial (R N : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    ∑ j ∈ Finset.range (N+1), t^j * R.choose j ≤ (1+t)^R := by
  let g := fun j => t^j * (R.choose j:ℝ)
  have h : (1+t)^R = ∑ j ∈ Finset.range (R+1), g j := by
    rw [add_comm,add_pow]
    simp [g]
  rw [h]
  change (∑ j ∈ Finset.range (N+1), g j) ≤ _
  rcases le_total N R with hnr|hnr
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnr))
    intro i _ _
    unfold g
    positivity
  · suffices h : ∑ j ∈ Finset.range (R+1), g j = ∑ j ∈ Finset.range (N+1), g j from h.ge
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnr))
    intro i _ hi
    have hlt : R < i := by simp only [Finset.mem_range] at hi; omega
    simp [g,Nat.choose_eq_zero_of_lt hlt]

lemma denomBound (N R : ℕ) {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ 8) :
    Z N R * t^N ≤ ((N:ℝ)+1) * (1+t)^R := by
  have hn : 0 < t := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (binomial R N t ht) (by positivity))
  rw [Finset.sum_range_succ,mul_add,add_comm]
  unfold Z
  rw [add_mul]
  apply add_le_add
  · simp only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  · rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hw : ((8:ℝ)^N)⁻¹ * t^N ≤ t^i := by
      rw [← div_eq_inv_mul]
      exact (div_le_one_of_le₀ (pow_le_pow_left₀ hn.le hu N) (by positivity)).trans (one_le_pow₀ ht)
    have hj : (i:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (Finset.mem_range.mp hi).le
    simp only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ = ((i:ℝ)+1) * ((((8:ℝ)^N)⁻¹ * t^N) * R.choose i) := by ring
      _ ≤ _ := mul_le_mul hj (mul_le_mul_of_nonneg_right hw (by positivity)) (by positivity) (by positivity)

theorem tLower (x : Col N R → ℝ) {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ 8) :
    t^N / (((N:ℝ)+1)*(1+t)^R) ≤ energy x := by
  have hz : 0 < Z N R := by
    cases N with
    | zero => simp [Z,D]
    | succ n =>
      unfold Z
      refine add_pos_of_nonneg_of_pos (by unfold D; positivity) (mul_pos (by positivity) ?_)
      apply Finset.sum_pos'
      · intro j _
        unfold D
        positivity
      · exact ⟨0,by simp,by simp [D]⟩
  refine le_trans ?_ (lower x)
  rw [← one_div,div_le_div_iff₀ (by positivity) hz,mul_comm,one_mul]
  exact denomBound N R ht hu

#check tLower
#print axioms tLower
end AntExact
