import TrialMoment
open Finset AntCycle AntW AntGlue AntBridge
noncomputable section
namespace AntTrial
variable {R : ℕ} {p : ℝ} {a : Shape → ℝ}
def Represents (p : ℝ) (R : ℕ) (a : Shape → ℝ) :=
  ∀ w : World, Site.cylinder p (box R) a w = cen R w

theorem represent (hp : 0 < p) (hu : p < 1) (R : ℕ) : ∃ a, Represents p R a := by
  obtain ⟨a,h⟩ := Site.all_cylinders hp hu (Site.labels (box R)) (trial R)
  rw [Site.labels_ok] at h
  refine ⟨a,fun w => (h w).trans ?_⟩
  apply cen_local
  intro z hz hn
  exact world_val (w ∘ Site.labels (box R)) ⟨z,mem_erase.mpr ⟨hn,hz⟩⟩

theorem energy_eq (hp : 0 < p) (hu : p < 1) (ha : Represents p R a) :
    (∑ s ∈ (box R).powerset, Site.odds p ^ s.card * a s ^ 2) = moment p R := by
  have h := Site.cyl_energy hp hu (Site.labels (box R)) a
  rw [Site.labels_ok] at h
  rw [← h]
  simp only [show ∀ w, Site.cylinder p (box R) a w = cen R w from ha]
  rfl

def pull (z : Data R) : Offset (R+1) := inside ⟨z.val,(mem_erase.mp z.property).2⟩
theorem pull_inj (R : ℕ) : Function.Injective (@pull R) := by
  intro x y h
  have e := congrArg (fun a : Offset (R+1) => a.val) h
  exact Subtype.ext e

def ambient (x : Offset R → Bool) : World := Site.extendOpen (Site.labels (offsets R)) x
theorem ambient_val (x : Offset R → Bool) (z : Offset R) : ambient x z.val = x z :=
  (Site.labels (offsets R)).injective.extend_apply x (fun _ => true) z
theorem bad_iff (x : Offset (R+1) → Bool) :
    bad R (x ∘ pull) ↔ ¬ Small (ambient x) R := by
  apply not_congr
  apply local_small
  intro z hz hn
  let i : Data R := ⟨z,mem_erase.mpr ⟨hn,hz⟩⟩
  exact (world_val (x ∘ pull) i).trans (ambient_val x (pull i)).symm

theorem residual (ha : Represents p R a) (d : Bool) (x : Offset (R+1) → Bool) :
    planeCost (R:=R) (pot p a) d x ≤ (if d then (1:ℝ) else 0) * hit (bad R) (x ∘ pull) := by
  unfold planeCost
  split
  · rename_i hop
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hop
    have h0 : ambient x 0 = true := (ambient_val x (inside (origin R))).trans h₁
    have hz : ambient x (dir d) = true := by
      have h : ambient x (dir d + 0) = true := (ambient_val x (along d (origin R))).trans h₂
      rwa [add_zero] at h
    have hn : Near 0 (dir d) := by cases d <;> norm_num [Near,dir]
    have hv (z : Offset R) (_ : z.val ≠ 0) : x (along d z) = view (ambient x) (dir d) z.val := by
      rw [view,add_comm z.val (dir d)]
      exact (ambient_val x (along d z)).symm
    rw [pot_eq p a _ _ hv,pot_eq p a _ (ambient x) (fun z _ => (ambient_val x (inside z)).symm),
        ha _,ha _,hit]
    by_cases hb : bad R (x ∘ pull)
    · rw [if_pos hb]
      have h := (bad_iff x).mp hb
      have h' := mt (small_view hn h0 hz).mp h
      cases d <;> simp [cen,h,h']
    · rw [if_neg hb,mul_zero]
      have h := not_not.mp (mt (bad_iff x).mpr hb)
      have he : (if d then (1:ℝ) else 0) = ((dir d).1:ℝ) := by cases d <;> simp [dir]
      rw [he,cancel_view hn h0 hz h]
      norm_num
  · unfold hit
    split_ifs <;> norm_num
end AntTrial
#print axioms AntTrial.residual
#print axioms AntTrial.energy_eq
