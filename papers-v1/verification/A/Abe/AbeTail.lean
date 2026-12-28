import AbeLaw
open AntTrial AntCycle MeasureTheory Filter Classical
noncomputable section
namespace AntAbe
variable {p : ℝ} {R : ℕ}

def cluster (w : World) : Set Plane := {x | w 0 = true ∧ Reach w x}
def pc := sInf {p : ℝ | ∃ (hp : 0 ≤ p) (hu : p ≤ 1),
  0 < (Q hp hu).real {w | (cluster w).Infinite}}

theorem tail_event (w : World) (R : ℕ) :
    (R:ℕ∞) < (cluster w).encard ↔ w 0 = true ∧ ¬ Small w R := by
  by_cases h : w 0 = true
  · rw [and_iff_right h,lt_iff_not_ge]
    apply not_congr
    constructor
    · intro he
      obtain ⟨hf,hl⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp he
      refine ⟨hf.toFinset,fun x => ?_,?_⟩
      · simp [cluster,h]
      · rwa [← Set.ncard_eq_toFinset_card _ hf]
    · rintro ⟨S,hs,hl⟩
      have e : cluster w = (↑S : Set Plane) := by ext x; simp [cluster,h,hs x]
      rw [e,Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hl
  · have e : cluster w = ∅ := by ext x; simp [cluster,h]
    simp [h,e]

def chooseSite : Option (Data R) → Offset R
  | none => origin R
  | some z => ⟨z.val,(Finset.mem_erase.mp z.property).2⟩

theorem choose_inj (R : ℕ) : Function.Injective (@chooseSite R) := by
  intro x y h
  have e := congrArg (fun a : Offset R => a.val) h
  cases x <;> cases y
  · rfl
  · rename_i i
    exact False.elim ((Finset.mem_erase.mp i.property).1 e.symm)
  · rename_i i
    exact False.elim ((Finset.mem_erase.mp i.property).1 e)
  · exact congrArg some (Subtype.ext e)

def joint (R : ℕ) (x : Option (Data R) → Bool) :=
  x none = true ∧ bad R (fun z => x (some z))

theorem joint_prob (p : ℝ) (R : ℕ) : avg p (hit (joint R)) = p * avg p (hit (bad R)) := by
  rw [split_avg]
  have ht (x : Data R → Bool) : hit (joint R) (liftBit true x) = hit (bad R) x := by
    unfold hit
    have e : joint R (liftBit true x) ↔ bad R x := and_iff_right rfl
    exact if_congr e rfl rfl
  have hf (x : Data R → Bool) : hit (joint R) (liftBit false x) = 0 :=
    if_neg (fun h => Bool.false_ne_true h.1)
  simp only [ht,hf,avg,mul_zero,Finset.sum_const_zero,add_zero]

theorem root_prob (hp : 0 ≤ p) (hu : p ≤ 1) (R : ℕ) :
    (Q hp hu).real {w | (R:ℕ∞) < (cluster w).encard} = p * avg p (hit (bad R)) := by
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
  rw [he,cylinder_law hp hu (offsets R) A,← joint_prob]
  exact marginal p (hit (joint R)) chooseSite (choose_inj R)

def VolumeTail (c : ℝ) := ∀ (p : ℝ) (hp : 0 < p) (hu : p ≤ 1), p < c →
  ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ R : ℕ,
    (Q hp.le hu).real {w | (R:ℕ∞) < (cluster w).encard} ≤ C * Real.exp (-k*R)

theorem size_of_volume {c : ℝ} (hc : c < 1) (hv : VolumeTail c) : SizeDecay c := by
  intro p hp' hpc
  have hp : 0 < p := by linarith
  have hu := (hpc.trans hc).le
  obtain ⟨C,k,hC,hk,h⟩ := hv p hp hu hpc
  refine ⟨C/p,k,by positivity,hk,fun R => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm,← root_prob hp.le hu]
  exact h R
end AntAbe
#print axioms AntAbe.size_of_volume

