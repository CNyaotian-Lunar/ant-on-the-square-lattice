import Ratios
open Filter Topology
noncomputable section
namespace AntPole.Moving
def Blocks (q : ℕ) (P : ℕ → Prop) := ∀ N : ℕ, ∃ n ≥ N, ∀ j < q, P (n+j)
lemma Blocks.weaken {q r : ℕ} {P Q : ℕ → Prop} (b : Blocks q P)
    (l : r ≤ q) (imp : ∀ᶠ n in atTop, P n → Q n) : Blocks r Q := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp imp
  intro N
  obtain ⟨n,hn,h⟩ := b (N+A)
  exact ⟨n,by omega,fun j hj => hA _ (by omega) (h j (by omega))⟩

theorem no_blocks (s : Finset ℂ) (hs : s.Nonempty) (hn : ∀ i ∈ s, i ≠ 0)
    (f : ℂ → ℕ → ℂ) (hf : ∀ i ∈ s, Regular (f i) i) :
    ¬ Blocks s.card (fun n => ∑ i ∈ s, f i n = 0) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp at hs
  | @insert a s ha ih =>
    intro b
    have hna := hn a (Finset.mem_insert_self _ _)
    have hfa := hf a (Finset.mem_insert_self _ _)
    obtain ⟨A,hA⟩ := eventually_atTop.mp (nz hna hfa)
    rw [Finset.card_insert_of_notMem ha] at b
    by_cases h : s.Nonempty
    · apply ih h (fun i hi => hn i (Finset.mem_insert_of_mem hi)) (fun i => cut (f a) (f i))
      · intro i hi
        exact step (hf i (Finset.mem_insert_of_mem hi)) hfa
          (hn i (Finset.mem_insert_of_mem hi)) (fun e => ha (e ▸ hi))
      intro N
      obtain ⟨n,hn',h⟩ := b (N+A)
      refine ⟨n,by omega,?_⟩
      intro j hj
      have h0 := h j (by omega)
      have h1 := h (j+1) (by omega)
      dsimp only at h0 h1
      rw [Finset.sum_insert ha] at h0
      rw [← Nat.add_assoc,Finset.sum_insert ha] at h1
      simp only [cut,Finset.sum_sub_distrib,← Finset.mul_sum]
      rw [eq_neg_of_add_eq_zero_right h0,eq_neg_of_add_eq_zero_right h1,ratio]
      have hx := hA (n+j) (by omega)
      field_simp
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp h] at b
      obtain ⟨n,hn',h⟩ := b A
      exact hA n hn' (by simpa using h 0 (by simp))
end AntPole.Moving
#print axioms AntPole.Moving.no_blocks
