import AntLS
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

namespace AntW
abbrev Site := ℤ × ℤ
abbrev Shape := Finset Site
abbrev Edge := Bool × Shape
def step (d : Bool) : Site := if d then (1,0) else (0,1)
def box (R : ℕ) : Shape :=
  let t := Finset.Icc (-(R : ℤ)) (R : ℤ)
  (t ×ˢ t).erase 0
def cols (N R : ℕ) : Finset Shape :=
  (box R).powerset.filter (fun s => 0 < s.card ∧ s.card ≤ N)
abbrev Col (N R : ℕ) := ↥(cols N R)

def left (d : Bool) (s : Shape) : Shape := s.erase (step d)
def right (d : Bool) (s : Shape) : Shape :=
  (s.erase (-step d)).image (fun z => z + step d)
def outputs (N R : ℕ) : Finset Edge :=
  let pairs := (Finset.univ : Finset Bool) ×ˢ cols N R
  insert (true, ∅) (pairs.image (fun p => (p.1, left p.1 p.2)) ∪
    pairs.image (fun p => (p.1, right p.1 p.2)))
abbrev Row (N R : ℕ) := ↥(outputs N R)
variable {N R : ℕ}

theorem col_spec (s : Shape) : s ∈ cols N R ↔
    (∀ z ∈ s, z ≠ 0 ∧ -(R : ℤ) ≤ z.1 ∧ z.1 ≤ R ∧ -(R : ℤ) ≤ z.2 ∧ z.2 ≤ R) ∧
    0 < s.card ∧ s.card ≤ N := by
  simp only [cols, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    box, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, and_assoc]

theorem endpoints (d : Bool) (s : Col N R) :
    (d, left d s.val) ∈ outputs N R ∧ (d, right d s.val) ∈ outputs N R := by
  have h : (d,s.val) ∈ (Finset.univ : Finset Bool) ×ˢ cols N R := Finset.mem_product.mpr (And.intro (Finset.mem_univ d) s.property)
  constructor
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))

def entry (r : Edge) (s : Shape) : ℚ :=
  (if right r.1 s = r.2 then 1 else 0) - (if left r.1 s = r.2 then 1 else 0)
def field (r : Edge) : ℚ := if r = (true, ∅) then 1 else 0
noncomputable def residual (x : Col N R → ℝ) (r : Edge) : ℝ :=
  (field r : ℝ) + ∑ s, (entry r s.val : ℝ) * x s

theorem outside (x : Col N R → ℝ) (r : Edge) (h : r ∉ outputs N R) :
    residual x r = 0 := by
  obtain ⟨d,t⟩ := r
  have hn : (d,t) ≠ (true, ∅) := fun e => h (e.symm ▸ Finset.mem_insert_self _ _)
  unfold residual
  rw [field, if_neg hn, Rat.cast_zero, zero_add]
  apply Finset.sum_eq_zero
  intro s _
  have hl : left d s.val ≠ t := by
    intro e
    exact h (e ▸ (endpoints d s).1)
  have hr : right d s.val ≠ t := by
    intro e
    exact h (e ▸ (endpoints d s).2)
  simp [entry, hl, hr]

theorem degree (d : Bool) (s : Shape) :
    (left d s).card = (if step d ∈ s then s.card - 1 else s.card) ∧
    (right d s).card = (if -step d ∈ s then s.card - 1 else s.card) := by
  unfold left right
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  constructor
  · split
    · exact Finset.card_erase_of_mem (by assumption)
    · rw [Finset.erase_eq_of_notMem (by assumption)]
  · split
    · exact Finset.card_erase_of_mem (by assumption)
    · rw [Finset.erase_eq_of_notMem (by assumption)]

theorem supported (r : Row N R) : r.val.2.card ≤ N ∧
    (0 : Site) ∉ r.val.2 ∧ step r.val.1 ∉ r.val.2 := by
  have h := r.property
  simp only [outputs, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, true_and] at h
  rcases h with he | ⟨⟨d,s⟩,hs,he⟩ | ⟨⟨d,s⟩,hs,he⟩
  · rw [he]
    simp
  · rw [← he]
    obtain ⟨hb,_,hn⟩ := (col_spec _).mp hs
    change (left d s).card ≤ N ∧ (0 : Site) ∉ left d s ∧ step d ∉ left d s
    refine ⟨(Finset.card_le_card (Finset.erase_subset _ _)).trans hn, ?_, Finset.notMem_erase _ _⟩
    exact fun e => (hb _ (Finset.mem_of_mem_erase e)).1 rfl
  · rw [← he]
    obtain ⟨hb,_,hn⟩ := (col_spec _).mp hs
    change (right d s).card ≤ N ∧ (0 : Site) ∉ right d s ∧ step d ∉ right d s
    refine ⟨?_, ?_, ?_⟩
    · rw [(degree d s).2]
      change s.card ≤ N at hn; split <;> omega
    · intro e
      obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp e
      exact (Finset.mem_erase.mp hz).1 (eq_neg_of_add_eq_zero_left heq)
    · intro e
      obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp e
      exact (hb z (Finset.mem_of_mem_erase hz)).1 (add_right_cancel (heq.trans (zero_add _).symm))

noncomputable def layer (j : ℕ) (x : Col N R → ℝ) :=
  ∑ r : Row N R, if r.val.2.card = j then residual x r.val ^ 2 else (0 : ℝ)
noncomputable def energy (x : Col N R → ℝ) :=
  layer N x + (8 : ℝ)^N * ∑ j ∈ Finset.range N, layer j x
def mat (N R : ℕ) : Matrix (Row N R) (Col N R) ℚ := Matrix.of fun r s => entry r.val s.val
def wt (r : Row N R) : ℚ := if r.val.2.card = N then 1 else 8^N
def rhs (r : Row N R) : ℚ := -field r.val

theorem convert_cost (x : Col N R → ℝ) :
    energy x = AntLS.cost (mat N R) wt rhs x := by
  unfold energy layer AntLS.cost
  rw [Finset.sum_comm (s := Finset.range N), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h : ∑ j ∈ Finset.range N, (if r.val.2.card = j then residual x r.val ^ 2 else (0 : ℝ)) =
      if r.val.2.card < N then residual x r.val ^ 2 else 0 := by
    simp
  rw [h]
  have he : (∑ j, ((mat N R) r j : ℝ) * x j) - (rhs r : ℝ) = residual x r.val := by
    simp [mat, rhs, residual, sub_eq_add_neg, add_comm]
  rw [he]
  rcases (supported r).1.eq_or_lt with ht|ht
  · simp [wt, ht]
  · simp [wt, ht, ht.ne]

theorem rational_W (N R : ℕ) :
    ∃ (x : Col N R → ℚ) (q : ℚ), energy (fun j => (x j : ℝ)) = (q : ℝ) ∧
      ∀ y : Col N R → ℝ, (q : ℝ) ≤ energy y := by
  have hw : ∀ r : Row N R, 0 < wt r := by
    intro r
    unfold wt
    split
    · exact zero_lt_one
    · exact pow_pos (by decide : (0:ℚ) < 8) _
  simpa only [convert_cost] using AntLS.rational_min (mat N R) wt rhs hw
end AntW
#print axioms AntW.rational_W
