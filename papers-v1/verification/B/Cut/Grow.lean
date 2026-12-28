import Boundary
open AntW AntFlow
noncomputable section
namespace AntCut
open scoped Classical
variable {P A Q : Shape} {k : ℕ}
def grow : ℕ → Shape → Shape → Finset Shape
| 0,A,Q => {A ∪ Q}
| k+1,A,Q =>
  if h : Q.Nonempty then
    let x := h.choose
    (nb x).powerset.biUnion fun B => grow k (insert x A) (Q.erase x ∪ B)
  else {A}
lemma growCard (k : ℕ) (A Q : Shape) : (grow k A Q).card ≤ 16^k := by
  induction k generalizing A Q with
  | zero => simp [grow]
  | succ k ih =>
    rw [grow]
    split
    next h =>
      let x := h.choose
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum (fun B _ => ih (insert x A) (Q.erase x ∪ B))).trans ?_
      rw [Finset.sum_const,smul_eq_mul,Finset.card_powerset,pow_succ,mul_comm (16^k)]
      exact Nat.mul_le_mul_right _ (show 2^(nb x).card ≤ 2^4 from Nat.pow_le_pow_right (by decide) (nbCard x))
    simp only [Finset.card_singleton]
    exact Nat.one_le_pow _ _ (by decide)

def Frontier (P A Q : Shape) := A ⊆ P ∧ Q ⊆ P ∧ Disjoint A Q ∧ (0:Site) ∈ A ∪ Q ∧
  ∀ x ∈ A, ∀ y ∈ P, Adj x y → y ∈ A ∪ Q

lemma exactSeen (hp : Rooted P) (h : Frontier P A Q) (hq : ¬ Q.Nonempty) : P = A := by
  refine Finset.Subset.antisymm ?_ h.1
  have e : A ∪ Q ⊆ A := fun y hy => (Finset.mem_union.mp hy).resolve_right fun ha => hq ⟨_,ha⟩
  intro y hy
  have hw := hp.2 y hy
  clear hy
  induction hw with
  | start => exact e h.2.2.2.1
  | next _ hv ha ih => exact e (h.2.2.2.2 _ ih _ hv ha)

theorem growMem (hp : Rooted P) (h : Frontier P A Q) (hc : P.card ≤ A.card + k) :
    P ∈ grow k A Q := by
  induction k generalizing A Q with
  | zero =>
    have he := Finset.eq_of_subset_of_card_le h.1 hc
    have hh : Q ⊆ A := he.symm ▸ h.2.1
    rw [grow,Finset.union_eq_left.mpr hh,he,Finset.mem_singleton]
  | succ k ih =>
    rw [grow]
    split
    next hq =>
      let x := hq.choose
      let B := nb x ∩ (P \ insert x A)
      have hx : x ∈ Q := hq.choose_spec
      obtain ⟨ha,hb,hd,hz,hf⟩ := h
      have hn : x ∉ A := Finset.disjoint_right.mp hd hx
      have ha' := Finset.insert_subset (hb hx) ha
      have hi : A ∪ Q ⊆ insert x A ∪ (Q.erase x ∪ B) := by
        intro y hy
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
        rcases Finset.mem_union.mp hy with he|he
        · exact .inl (.inr he)
        by_cases e : y = x
        · exact .inl (.inl e)
        exact .inr (.inl ⟨e,he⟩)
      refine Finset.mem_biUnion.mpr ⟨B,Finset.mem_powerset.mpr Finset.inter_subset_left,ih
        ⟨ha',?_,?_,hi hz,?_⟩ ?_⟩
      · intro z hz'
        rcases Finset.mem_union.mp hz' with e|e
        · exact hb (Finset.mem_of_mem_erase e)
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp e).2).1
      · apply Finset.disjoint_right.mpr
        intro z hz'
        rcases Finset.mem_union.mp hz' with e|e
        · obtain ⟨he,hm⟩ := Finset.mem_erase.mp e
          simp [he,Finset.disjoint_right.mp hd hm]
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp e).2).2
      · intro z hz' y hy had
        rcases Finset.mem_insert.mp hz' with rfl|e
        · by_cases he : y ∈ insert x A
          · exact Finset.mem_union_left _ he
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨memNb.mpr had,Finset.mem_sdiff.mpr ⟨hy,he⟩⟩))
        exact hi (hf _ e _ hy had)
      rw [Finset.card_insert_of_notMem hn]
      omega
    next hq => exact Finset.mem_singleton.mpr (exactSeen hp h hq)

theorem rootMem (hp : Rooted P) (hc : P.card ≤ k) : P ∈ grow k ∅ {0} := by
  apply growMem hp
  · simp [Frontier,hp.1]
  simpa
#print axioms rootMem
#print axioms growCard
end AntCut
