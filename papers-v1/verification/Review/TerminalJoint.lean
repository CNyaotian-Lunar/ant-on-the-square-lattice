import TerminalEdge
open Finset AntW OpenStep
noncomputable section
namespace LastStep
variable {N R : ℕ}

def domain (R : ℕ) (d : Bool) := box R ∪ (box R).image (fun i => i + step d)

def firstIn (R : ℕ) (d : Bool) : Data R ↪ ↥(domain R d) where
  toFun i := ⟨i.val,mem_union_left _ i.property⟩
  inj' := by intro i j h;exact Subtype.ext (congrArg (fun z : ↥(domain R d) => z.val) h)

def secondIn (R : ℕ) (d : Bool) : Data R ↪ ↥(domain R d) where
  toFun i := ⟨i.val + step d,mem_union_right _ (mem_image_of_mem _ i.property)⟩
  inj' := by
    intro i j h
    exact Subtype.ext (add_right_cancel (congrArg (fun z : ↥(domain R d) => z.val) h))

def extra (R : ℕ) (d : Bool) (y : ↥(domain R d) → Bool) : Shape :=
  (univ.filter (fun i => y i = true)).image Subtype.val

lemma extra_mem (d : Bool) (y : ↥(domain R d) → Bool) (i : ↥(domain R d)) :
    i.val ∈ extra R d y ↔ y i = true := by
  simp [extra]

lemma viewmem (i z : Site) (s : Shape) :
    i ∈ AntFlow.view z s ↔ i + z ∈ s := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simpa using hj
  · intro hi
    exact mem_image.mpr ⟨_,hi,add_sub_cancel_right _ _⟩

lemma proj1 (d : Bool) (s : Shape) (y : ↥(domain R d) → Bool) :
    fill (mask R (lhs d s)) (y ∘ firstIn R d) =
      mask R (lhs d (s ∪ extra R d y)) := by
  funext i
  have h : i.val ∈ extra R d y ↔ y (firstIn R d i) = true :=
    extra_mem d y (firstIn R d i)
  apply Bool.eq_iff_iff.mpr
  simp [fill,mask,lhs,h,or_assoc]

lemma proj2 (d : Bool) (s : Shape) (y : ↥(domain R d) → Bool) :
    fill (mask R (rhs d s)) (y ∘ secondIn R d) =
      mask R (rhs d (s ∪ extra R d y)) := by
  funext i
  have h : i.val + step d ∈ extra R d y ↔ y (secondIn R d i) = true :=
    extra_mem d y (secondIn R d i)
  apply Bool.eq_iff_iff.mpr
  simp [fill,mask,rhs,viewmem,h,or_assoc]

lemma integrate (a b : ℝ) (f : (Data R → Bool) → ℝ) (x : Data R → Bool)
    (d : Bool) (e : Data R ↪ ↥(domain R d)) :
    K a b f x = ∑ y, Site.law (rate a b) y * f (fill x (y ∘ e)) :=
  (AntCycle.marginal (rate a b) (fun z => f (fill x z)) e e.injective).symm

def Good (F : (Data R → Bool) → ℝ) :=
  ∀ d s, ((step d).1:ℝ) + (F (mask R (rhs d s)) - F (mask R (lhs d s))) =
    ((step d).1:ℝ)*Y R (mask R (lhs d s))

lemma transported (a b : ℝ) (d : Bool) (s : Shape)
    (F : (Data R → Bool) → ℝ) (h : Good F) :
    K a b (Y R) (mask R (rhs d s)) = K a b (Y R) (mask R (lhs d s)) ∧
    ((step d).1:ℝ) + (K a b F (mask R (rhs d s)) - K a b F (mask R (lhs d s))) =
      ((step d).1:ℝ) * K a b (Y R) (mask R (lhs d s)) := by
  constructor
  · rw [integrate a b _ _ d (secondIn R d),integrate a b _ _ d (firstIn R d)]
    apply sum_congr rfl
    intro y _
    rw [proj1,proj2,Y_edge]
  · rw [integrate a b F _ d (secondIn R d),integrate a b F _ d (firstIn R d),
      integrate a b (Y R) _ d (firstIn R d)]
    have hc : ((step d).1:ℝ) = ∑ y : ↥(domain R d) → Bool,
        Site.law (rate a b) y * ((step d).1:ℝ) := by
      rw [← sum_mul,Site.law_sum,one_mul]
    conv => lhs;arg 1;rw [hc]
    rw [← sum_sub_distrib,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [proj1,proj2,← mul_sub,← mul_add,h,mul_left_comm]

theorem all_steps (R N i : ℕ) : Good (iterate N (X R) i) := by
  induction i with
  | zero => exact X_edge R
  | succ i ih =>
    intro d s
    obtain ⟨he,hg⟩ := transported (p N (i+1)) (p N i) d s _ ih
    rw [iterate]
    unfold OpenStep.next
    rw [he]
    linear_combination hg + K (p N (i+1)) (p N i) (Y R) (mask R (lhs d s)) * X_edge R d s +
      ((step d).1:ℝ) * absorb (p N (i+1)) (p N i) (mask R (lhs d s))

#print axioms transported
#print axioms all_steps
end LastStep
