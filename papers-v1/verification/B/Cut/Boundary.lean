import Invert
open AntW AntFlow AntConstruct
noncomputable section
namespace AntCut
open scoped Classical
variable {s t u P : Shape} {p x y : Site}
def nb (x : Site) : Shape := {x+step true,x+step false,x-step true,x-step false}
lemma memNb : y ∈ nb x ↔ Adj x y := by
  simp only [nb,Finset.mem_insert,Finset.mem_singleton,Adj,eq_sub_iff_add_eq]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨true,.inl h.symm⟩
    · exact ⟨false,.inl h.symm⟩
    · exact ⟨true,.inr h⟩
    exact ⟨false,.inr h⟩
  rintro ⟨d,h⟩
  cases d <;> rcases h with h|h <;> simp [h]
def boundary (P : Shape) := (P.biUnion nb) \ P
lemma memBd : y ∈ boundary P ↔ (∃ x ∈ P, Adj x y) ∧ y ∉ P := by
  simp [boundary,Finset.mem_biUnion,memNb]
lemma nbCard (x : Site) : (nb x).card ≤ 4 := by
  unfold nb
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))
lemma bdCard (P : Shape) : (boundary P).card ≤ P.card * 4 := by
  refine (Finset.card_le_card (Finset.sdiff_subset : boundary P ⊆ P.biUnion nb)).trans
    (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s:=P) (fun x _ => nbCard x)

def Rooted (P : Shape) := (0:Site) ∈ P ∧ ∀ y ∈ P, Walk P 0 y
theorem rooted (s : Shape) : Rooted (comp (insert 0 s) 0) := by
  refine ⟨memComp.mpr (.start (Finset.mem_insert_self _ _)),?_⟩
  intro y hy
  have he := compRestrict (Finset.Subset.refl (comp (insert 0 s) 0)) (Finset.filter_subset _ _)
  exact memComp.mp (he ▸ hy : y ∈ comp (comp (insert 0 s) 0) 0)

lemma compEq (hp : Rooted P) : comp s 0 = P ↔ P ⊆ s ∧ Disjoint s (boundary P) := by
  constructor
  · intro h
    subst P
    refine ⟨Finset.filter_subset _ _,Finset.disjoint_left.mpr ?_⟩
    intro y hy hb
    obtain ⟨⟨x,hx,ha⟩,hn⟩ := memBd.mp hb
    exact hn (memComp.mpr (.next (memComp.mp hx) hy ha))
  rintro ⟨hs,hb⟩
  apply Finset.Subset.antisymm
  · intro y hy
    have h := memComp.mp hy
    clear hy
    induction h with
    | start => exact hp.1
    | @next x y _ hv ha ih =>
      by_contra hn
      exact Finset.disjoint_left.mp hb hv (memBd.mpr ⟨⟨x,ih,ha⟩,hn⟩)
  exact fun y hy => memComp.mpr (subWalk (hp.2 y hy) hs)

theorem edgeInterval (hp : Rooted P) (u t : Shape) (r : ℝ) :
    (if comp (insert 0 t) 0 = P ∧ u ⊆ insert 0 t then r else 0) =
      interval ((P ∪ u).erase 0) (boundary P) r t := by
  have hz : (0:Site) ∉ boundary P := fun h => (memBd.mp h).2 hp.1
  have hh : (P ∪ u).erase 0 ⊆ t ↔ P ∪ u ⊆ insert 0 t := by
    constructor
    · intro h x hx
      exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun e => h (Finset.mem_erase.mpr ⟨e,hx⟩))
    intro h x hx
    exact (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hx))).resolve_left (Finset.mem_erase.mp hx).1
  simp only [compEq hp,Finset.disjoint_insert_left,hz,not_false_eq_true,true_and,interval,hh,
    Finset.union_subset_iff]
  split_ifs <;> first | rfl | tauto
#print axioms edgeInterval
end AntCut
