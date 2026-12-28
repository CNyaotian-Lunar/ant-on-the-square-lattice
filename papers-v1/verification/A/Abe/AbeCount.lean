import AbeTail
open AntCycle AntTrial Finset
namespace AntAbe
abbrev State := Plane × Finset Plane
def neighbors (x : Plane) : Finset Plane :=
  {(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)}
theorem adjacent_iff (x y : Plane) : y ∈ neighbors x ↔ Near x y ∧ y ≠ x := by
  simp only [neighbors,mem_insert,mem_singleton,Near,ne_eq,Prod.ext_iff]
  omega

def grow (s : State) := (neighbors s.1 \ s.2).image (fun z => (z,insert z s.2))
def paths : ℕ → Finset State
  | 0 => {(0,{0})}
  | n+1 => (paths n).biUnion grow

variable {n : ℕ} {s : State} {w : World} {x y : Plane}
theorem prev {u : State} (h : u ∈ grow s) :
    u.1 ∈ neighbors s.1 ∧ u.1 ∉ s.2 ∧ u.2 = insert u.1 s.2 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2,rfl⟩

theorem summary_path (h : s ∈ paths n) :
    s.1 ∈ s.2 ∧ s.2.card = n+1 ∧ ∀ z ∈ s.2, spanBox z ≤ n := by
  induction n generalizing s with
  | zero =>
    rw [paths,mem_singleton] at h
    subst s
    simp [spanBox]
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
    obtain ⟨hz,hc,hl⟩ := ih hu
    obtain ⟨ha,hb,hs⟩ := prev he
    rw [hs,card_insert_of_notMem hb,hc]
    refine ⟨mem_insert_self _ _,rfl,fun z h => ?_⟩
    rcases mem_insert.mp h with rfl|hm
    · exact (step_span ((adjacent_iff _ _).mp ha).1).trans (Nat.succ_le_succ (hl _ hz))
    · exact (hl z hm).trans (Nat.le_succ n)

theorem neigh_card (x : Plane) : (neighbors x).card ≤ 4 := by
  unfold neighbors
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

theorem grow_bound (h : s ∈ paths (n+1)) : (grow s).card ≤ 3 := by
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
  obtain ⟨ha,_,hs⟩ := prev he
  have h₁ : u.1 ∈ neighbors s.1 := by
    rw [adjacent_iff] at ha ⊢
    simp only [Near] at ha ⊢
    tauto
  have h₂ : u.1 ∈ s.2 := by rw [hs]; exact mem_insert_of_mem (summary_path hu).1
  have hsub : neighbors s.1 \ s.2 ⊆ (neighbors s.1).erase u.1 := by
    intro z hz
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hz
    exact mem_erase.mpr ⟨fun h => h₄ (h.symm ▸ h₂),h₃⟩
  exact card_image_le.trans ((card_le_card hsub).trans (by
    rw [card_erase_of_mem h₁]; have := neigh_card s.1; omega))

theorem count_paths (n : ℕ) : (paths (n+1)).card ≤ 4*3^n := by
  induction n with
  | zero =>
    simp only [paths,Finset.singleton_biUnion,pow_zero,mul_one]
    exact card_image_le.trans ((card_le_card sdiff_subset).trans (neigh_card _))
  | succ n ih =>
    rw [paths]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s ∈ paths (n+1), 3 := sum_le_sum fun _ h => grow_bound h
      _ = (paths (n+1)).card * 3 := by simp
      _ ≤ _ := by rw [pow_succ,← mul_assoc]; exact Nat.mul_le_mul_right 3 ih
end AntAbe
#print axioms AntAbe.count_paths
