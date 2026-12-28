import AbeActual
open AntCycle AntTrial MeasureTheory
namespace AntAbe
theorem local_measurable (s : Finset Plane) (A : (↥s → Bool) → Prop) :
    MeasurableSet {w : World | A (fun z => w z.val)} := by
  have h : Measurable (fun w : World => fun z : ↥s => w z.val) :=
    measurable_pi_lambda _ (fun z => measurable_pi_apply z.val)
  exact h (Set.toFinite {x | A x}).measurableSet

theorem measurable_volume (R : ℕ) :
    MeasurableSet {w : World | (R:ℕ∞) < (cluster w).encard} := by
  let A := fun x : Offset R → Bool => joint R (fun i => x (chooseSite i))
  have he : {w | (R:ℕ∞) < (cluster w).encard} =
      {w : World | A (fun z => w z.val)} := by
    ext w
    rw [Set.mem_setOf_eq,tail_event]
    change _ ↔ w 0 = true ∧ ¬ Small (world R (fun z => w z.val)) R
    apply and_congr_right
    intro _
    apply not_congr
    apply local_small
    intro z hz hn
    exact (world_val (R:=R) (fun i => w i.val) ⟨z,Finset.mem_erase.mpr ⟨hn,hz⟩⟩).symm
  rw [he]
  exact local_measurable _ A

theorem measurable_infinite : MeasurableSet {w : World | (cluster w).Infinite} := by
  have e : {w : World | (cluster w).Infinite} =
      ⋂ R : ℕ, {w : World | (R:ℕ∞) < (cluster w).encard} := by
    ext w
    simp only [Set.mem_iInter,Set.mem_setOf_eq,← Set.encard_eq_top_iff]
    constructor
    · intro h R
      rw [h]
      exact WithTop.coe_lt_top _
    · intro h
      by_contra hn
      obtain ⟨n,hn⟩ := ENat.exists_nat_gt hn
      exact (h n).not_ge hn.le
  rw [e]
  exact MeasurableSet.iInter measurable_volume

theorem measurable_horizontal (a b : ℕ) :
    MeasurableSet {w : World | horizontal a b (fun z => w z.val)} :=
  local_measurable (rectangle a b) (horizontal a b)
theorem measurable_disjoint (n : ℕ) (η : ℝ) :
    MeasurableSet {w : World | disjointCrossings η n (fun z => w z.val)} :=
  local_measurable (panel n false) (disjointCrossings η n)
end AntAbe
#print axioms AntAbe.measurable_infinite
#print axioms AntAbe.measurable_horizontal
#print axioms AntAbe.measurable_disjoint
