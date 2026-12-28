import TrialCut
import TrialBary
open Finset AntCycle AntW Classical
noncomputable section
namespace AntTrial
abbrev Data (R : ℕ) := ↥(box R)
def world (R : ℕ) (x : Data R → Bool) : World := Site.extendOpen (Site.labels (box R)) x
def trial (R : ℕ) (x : Data R → Bool) := cen R (world R x)
def bad (R : ℕ) (x : Data R → Bool) := ¬ Small (world R x) R
def Tail (p C k : ℝ) := ∀ R : ℕ, avg p (hit (bad R)) ≤ C * Real.exp (-k * R)
def SizeDecay (c : ℝ) := ∀ p : ℝ, 1/4 < p → p < c → ∃ C k, 0 < C ∧ 0 < k ∧ Tail p C k
variable {R : ℕ} {p : ℝ}
theorem world_val (x : Data R → Bool) (z : Data R) : world R x z.val = x z :=
  (Site.labels (box R)).injective.extend_apply x (fun _ => true) z
def shrink (z : Data R) : Data (R+1) :=
  ⟨z.val,mem_erase.mpr ⟨(mem_erase.mp z.property).1,in_box.mpr
    ((in_box.mp (mem_erase.mp z.property).2).trans (Nat.le_succ R))⟩⟩

theorem bound (w : World) : |cen R w| ≤ (R:ℝ) := by
  by_cases h : Small w R
  · obtain ⟨S,hs,hl⟩ := h
    rw [cen_eq hs hl]
    exact (bary_bound hs).trans (by exact_mod_cast hl)
  · simp [cen,h]

def moment (p : ℝ) (R : ℕ) := avg p (fun x => trial R x ^ 2)
theorem point (R : ℕ) (x : Data (R+1) → Bool) :
    trial (R+1) x ^ 2 ≤ trial R (x ∘ shrink) ^ 2 + ((R:ℝ)+1)^2 * hit (bad R) (x ∘ shrink) := by
  let y := x ∘ (@shrink R)
  change trial (R+1) x ^ 2 ≤ trial R y ^ 2 + _ * hit (bad R) y
  by_cases hb : bad R y
  · rw [hit,if_pos hb,mul_one]
    have h := bound (R:=R+1) (world (R+1) x)
    push_cast at h
    exact le_add_of_nonneg_of_le (sq_nonneg _) (sq_le_sq.mpr (h.trans (le_abs_self _)))
  · rw [hit,if_neg hb,mul_zero,add_zero]
    obtain ⟨S,hs,hl⟩ := not_not.mp (show ¬¬ Small (world R y) R from hb)
    have hw : Exact (world (R+1) x) S := by
      apply local_exact hs hl
      intro z hz hne
      let i : Data R := ⟨z,mem_erase.mpr ⟨hne,hz⟩⟩
      exact (world_val y i).trans (world_val x (shrink i)).symm
    unfold trial
    rw [cen_eq hw (hl.trans (Nat.le_succ R)),cen_eq hs hl]
theorem linear {I : Type} [Fintype I] [DecidableEq I] (f g : (I → Bool) → ℝ) (a : ℝ) :
    avg p (fun x => f x + a * g x) = avg p f + a * avg p g := by
  simp only [avg,mul_add,sum_add_distrib,mul_sum]
  simp only [mul_left_comm]

theorem reduce {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hp : 0 ≤ p) (hu : p ≤ 1) (f : (J → Bool) → ℝ) (g h : (I → Bool) → ℝ) (a : ℝ)
    (e : I → J) (he : Function.Injective e)
    (hh : ∀ x, f x ≤ g (x ∘ e) + a * h (x ∘ e)) :
    avg p f ≤ avg p g + a * avg p h := by
  rw [← linear,← marginal p _ e he]
  exact avg_mono hp hu hh

theorem shr_inj (R : ℕ) : Function.Injective (@shrink R) := by
  intro x y h
  have h' := congrArg (fun a : Data (R+1) => a.val) h
  exact Subtype.ext h'

theorem step (hp : 0 ≤ p) (hu : p ≤ 1) (R : ℕ) :
    moment p (R+1) ≤ moment p R + ((R:ℝ)+1)^2 * avg p (hit (bad R)) :=
  reduce hp hu (fun x => trial (R+1) x ^ 2) (fun x => trial R x ^ 2)
    (hit (bad R)) (((R:ℝ)+1)^2) shrink (shr_inj R) (point R)
end AntTrial
#print axioms AntTrial.step
