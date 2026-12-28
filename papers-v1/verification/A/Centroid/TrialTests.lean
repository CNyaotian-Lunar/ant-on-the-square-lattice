import TrialActual
open AntCycle Finset
namespace AntTrial
theorem zero_bad (x : Data 0 → Bool) : bad 0 x := by
  rintro ⟨S,hs,hl⟩
  exact Nat.not_lt_of_ge hl (card_pos_exact hs)

theorem open_bad : bad 1 (fun _ => true) := by
  rintro ⟨S,hs,hl⟩
  let z : Plane := (1,0)
  have hz : z ∈ offsets 1 := in_box.mpr (by decide)
  have ho := world_val (R:=1) (fun _ => true) ⟨z,mem_erase.mpr ⟨by decide,hz⟩⟩
  have hr : Reach (world 1 (fun _ => true)) z := Reach.next Reach.start (by norm_num [Near,z]) ho
  have h := bounded hs hr
  exact Nat.not_lt_of_ge (hl.trans (show 1 ≤ spanBox z by decide)) h

theorem closed_small : Small (fun _ => false) 1 := by
  refine ⟨{0},?_,by simp⟩
  intro x
  rw [mem_singleton]
  constructor
  · rintro rfl
    exact Reach.start
  · intro h
    cases h with
    | start => rfl
    | next _ _ hf => contradiction

theorem closed_good : ¬ bad 1 (fun _ => false) := by
  have h : Small (world 1 (fun _ => false)) 1 := by
    apply (local_small (w:=world 1 (fun _ => false)) (v:=fun _ => false) ?_).mpr closed_small
    intro z hz hn
    exact world_val (R:=1) (fun _ => false) ⟨z,mem_erase.mpr ⟨hn,hz⟩⟩
  exact fun hn => hn h
end AntTrial
#print axioms AntTrial.closed_good
#print axioms AntTrial.open_bad
