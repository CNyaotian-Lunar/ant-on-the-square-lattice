import AbeLimit
open AntCycle AntAbe
noncomputable section
namespace Press
variable {n : ℕ} {w : Square n → Bool}
def rot (x : Square n) : Square n := ⟨x.val.swap,by
  have e := panel_spec x
  simp [panel] at e ⊢; omega⟩
def flip (w : Square n → Bool) := fun z => !(w (rot z))
lemma trace (x : Square n) (t : List (Square n)) (hc : (x::t).IsChain adjacent)
    (ho : ∀ y ∈ x::t, w y = true) :
    ∃ r : ℕ → Square n, r 0 = x ∧ r t.length = (x::t).getLast (by simp) ∧
      (∀ i < t.length, Near (r i).val (r (i+1)).val) ∧ (∀ i ≤ t.length, w (r i) = true) := by
  induction t generalizing x with
  | nil => exact ⟨fun _ => x,rfl,rfl,by simp,fun _ _ => ho x (by simp)⟩
  | cons y t ih =>
    rw [List.isChain_cons_cons] at hc
    obtain ⟨r,h0,hl,hn,hw⟩ := ih y hc.2 (fun z hz => ho z (List.mem_cons_of_mem _ hz))
    refine ⟨fun i => Nat.casesOn i x r,rfl,?_,?_,?_⟩
    · rw [List.getLast_cons_cons]; exact hl
    · rintro (_|i) hi
      · change Near x.val (r 0).val
        rw [h0]
        obtain ⟨d,he|he⟩ := hc.1 <;> cases d <;> simp [he,Near,dir] <;> omega
      · exact hn i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_|i) hi
      · exact ho x (by simp)
      · exact hw i (Nat.le_of_succ_le_succ hi)
lemma path {η : ℝ} (he : 0 < η) (hn : 0 < n) (hd : disjointCrossings η n w) :
    ∃ k, ∃ r : ℕ → Square n, (r 0).val.1 = 0 ∧ (r k).val.1 = n ∧
      (∀ i < k, Near (r i).val (r (i+1)).val) ∧ (∀ i ≤ k, w (r i) = true) := by
  obtain ⟨l,h,hl,_⟩ := hd
  cases l with
  | nil =>
    simp at h
    exact (not_le.mpr (by positivity) h).elim
  | cons a l =>
    obtain ⟨x,t,rfl,hx,ht,hc,ho⟩ := hl a (by simp)
    obtain ⟨r,h0,he',g⟩ := trace x t hc ho
    exact ⟨_,r,by rw [h0,hx],by rw [he',ht],g⟩
theorem incompatible {η : ℝ} (he : 0 < η) (hn : 0 < n)
    (h : disjointCrossings η n w) (g : disjointCrossings η n (flip w)) : False := by
  obtain ⟨k,r,h0,hk,hr,hw⟩ := path he hn h
  obtain ⟨l,s,g0,gl,gs,gw⟩ := path he hn g
  have hy (j : ℕ) (hj : j < l) : Near (rot (s j)).val (rot (s (j+1))).val := by
    simpa [rot,Near,or_comm] using gs j hj
  have lr (j : ℕ) (_ : j ≤ l) : (r 0).val.1 ≤ (rot (s j)).val.1 ∧ (rot (s j)).val.1 ≤ (r k).val.1 := by
    rw [h0,hk]; exact (panel_spec (s j)).2.2
  have bt (i : ℕ) (_ : i ≤ k) : (rot (s 0)).val.2 ≤ (r i).val.2 ∧ (r i).val.2 ≤ (rot (s l)).val.2 := by
    simpa [rot,g0,gl] using (panel_spec (r i)).2.2
  obtain ⟨i,hi,j,hj,e⟩ := meet (fun i => (r i).val) (fun j => (rot (s j)).val) k l hr hy lr bt
  have h' := hw i hi
  rw [show r i = rot (s j) from Subtype.ext e] at h'
  simpa [flip,h'] using gw j hj
end Press
