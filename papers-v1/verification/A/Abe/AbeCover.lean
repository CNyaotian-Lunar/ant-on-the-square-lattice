import AbeCount
open AntCycle AntTrial Finset
namespace AntAbe
variable {n : ℕ} {s : State} {w : World} {x y : Plane}
def lit (s : State) := {w : World | ∀ z ∈ s.2, w z = true}

theorem prev_lit {u : State} (he : u ∈ grow s) (ho : w ∈ lit u) : w ∈ lit s :=
  fun z hz => ho z (by rw [(prev he).2.2]; exact mem_insert_of_mem hz)

theorem loop_cut (h : s ∈ paths n) (ho : w ∈ lit s) (hy : y ∈ s.2) :
    ∃ m t, t ∈ paths m ∧ w ∈ lit t ∧ t.1 = y := by
  induction n generalizing s with
  | zero =>
    refine ⟨0,s,h,ho,?_⟩
    rw [paths,mem_singleton] at h
    subst s
    simpa [eq_comm] using hy
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
    rw [(prev he).2.2,mem_insert] at hy
    exact hy.elim (fun e => ⟨n+1,s,h,ho,e.symm⟩) (ih hu (prev_lit he ho))

theorem simple (h0 : w 0 = true) (h : Reach w x) :
    ∃ n s, s ∈ paths n ∧ w ∈ lit s ∧ s.1 = x := by
  induction h with
  | start => exact ⟨0,(0,{0}),by simp [paths],by simp [lit,h0],rfl⟩
  | @next x y hx hn hy ih =>
    obtain ⟨n,s,hs,ho,rfl⟩ := ih
    by_cases he : y ∈ s.2
    · exact loop_cut hs ho he
    have hne : y ≠ s.1 := fun e => he (e.symm ▸ (summary_path hs).1)
    refine ⟨n+1,(y,insert y s.2),mem_biUnion.mpr ⟨s,hs,mem_image.mpr
      ⟨y,mem_sdiff.mpr ⟨(adjacent_iff _ _).mpr ⟨hn,hne⟩,he⟩,rfl⟩⟩,?_,rfl⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact hy
    · exact ho _ h

theorem prefix_lit (h : s ∈ paths n) (ho : w ∈ lit s) {m : ℕ} (hm : m ≤ n) :
    ∃ t ∈ paths m, w ∈ lit t := by
  induction n generalizing s with
  | zero => obtain rfl : m = 0 := by omega
            exact ⟨s,h,ho⟩
  | succ n ih =>
    by_cases e : m = n+1
    · exact ⟨s,e.symm ▸ h,ho⟩
    obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
    exact ih hu (prev_lit he ho) (by omega)

theorem inf_cover (n : ℕ) : {w | (cluster w).Infinite} ⊆ ⋃ s ∈ paths (n+1), lit s := by
  intro w hw
  have h : ¬ cluster w ⊆ ↑(offsets n) := fun hn => hw ((offsets n).finite_toSet.subset hn)
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp h
  obtain ⟨m,s,hs,ho,rfl⟩ := simple hz.1 hz.2
  have e := (summary_path hs).2.2 _ (summary_path hs).1
  have hmn : n+1 ≤ m := by
    have hh := mt (in_box (x:=s.1) (R:=n)).mpr hz'
    omega
  simpa only [Set.mem_iUnion,exists_prop] using prefix_lit hs ho hmn
end AntAbe
#print axioms AntAbe.inf_cover
