import OpenSchedule
import Low
open Finset AntW AntFlow
noncomputable section
namespace LastStep
variable {N R : ℕ}

def eval (x : Col N R → ℝ) (s : Shape) :=
  ∑ u : Col N R, if u.val ⊆ s then x u else 0
def lhs (d : Bool) (s : Shape) := insert (step d) s
def rhs (d : Bool) (s : Shape) := insert (-step d) (AntFlow.view (step d) s)

lemma eraseTest (u s : Shape) (p : Site) :
    u.erase p ⊆ s ↔ u ⊆ insert p s := by
  constructor
  · intro h i hi
    by_cases he : i = p
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨he,hi⟩)))
  · intro h i hi
    obtain ⟨hn,hu⟩ := mem_erase.mp hi
    exact (mem_insert.mp (h hu)).resolve_left hn

lemma rightTest (d : Bool) (u s : Shape) :
    right d u ⊆ s ↔ u ⊆ rhs d s := by
  unfold rhs
  rw [← eraseTest]
  constructor
  · intro h i hi
    have h' := h (mem_image_of_mem (fun z => z + step d) hi)
    exact mem_image.mpr ⟨_,h',add_sub_cancel_right _ _⟩
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (h hj)
    simpa using hk

lemma sumEdge (x : Col N R → ℝ) (d : Bool) (s : Shape) :
    (∑ t ∈ s.powerset, AntW.residual x (d,t)) =
      ((step d).1:ℝ) + (eval x (rhs d s) - eval x (lhs d s)) := by
  unfold AntW.residual
  rw [sum_add_distrib,sum_comm (s := s.powerset)]
  congr 1
  · cases d <;> simp [field,step,apply_ite (Rat.cast : ℚ → ℝ)]
  · unfold eval
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    simp only [entry,Rat.cast_sub,apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_one,Rat.cast_zero,
      sub_mul,sum_sub_distrib,AntExact.indicator,rightTest,left,eraseTest,lhs]

lemma recover {f : Shape → ℝ} {s : Shape}
    (h : ∀ t ⊆ s, ∑ u ∈ t.powerset, f u = 0) : f s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hh := h s (Subset.refl _)
    rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl _))] at hh
    · exact hh
    intro t ht he
    have hts := mem_powerset.mp ht
    exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hts,he⟩) (fun u hu => h u (hu.trans hts))

theorem low (x : Col N R → ℝ)
    (h : ∀ d s, s.card < N →
      ((step d).1:ℝ) + (eval x (rhs d s) - eval x (lhs d s)) = 0) :
    AntExact.Low x := by
  rintro ⟨⟨d,s⟩,_⟩ hs
  change s.card < N at hs
  apply recover (s := s) (f := fun t => AntW.residual x (d,t))
  intro t ht
  rw [sumEdge]
  exact h d t ((card_le_card ht).trans_lt hs)

def mob (G : Shape → ℝ) (s : Shape) := (-1:ℝ)^s.card * AntConstruct.alt s G

lemma pair {i : Site} {s : Shape} (hi : i ∉ s) (G : Shape → ℝ) :
    mob G s + mob G (insert i s) = mob (fun u => G (insert i u)) s := by
  unfold mob
  rw [AntConstruct.insertAlt G hi,card_insert_of_notMem hi,pow_succ]
  simp only [AntConstruct.alt,mul_sub,sum_sub_distrib]
  ring

theorem inversion (G : Shape → ℝ) (s : Shape) :
    ∑ t ∈ s.powerset, mob G t = G s := by
  induction s using Finset.induction_on generalizing G with
  | empty => simp [mob,AntConstruct.alt]
  | @insert i s hi ih =>
    have hn (t : Shape) (ht : t ∈ s.powerset) : i ∉ t :=
      fun h => hi (mem_powerset.mp ht h)
    have hd : Disjoint s.powerset (s.powerset.image (insert i)) := by
      rw [disjoint_left]
      intro t ht hu
      obtain ⟨u,_,rfl⟩ := mem_image.mp hu
      exact hn _ ht (mem_insert_self _ _)
    rw [powerset_insert,sum_union hd,sum_image,← sum_add_distrib]
    · apply Eq.trans _ (ih (fun u => G (insert i u)))
      exact sum_congr rfl fun t ht => pair (hn t ht) G
    intro t ht u hu he
    have := congrArg (fun z : Shape => z.erase i) he
    simpa [hn t ht,hn u hu] using this

#print axioms low
#print axioms inversion
end LastStep


