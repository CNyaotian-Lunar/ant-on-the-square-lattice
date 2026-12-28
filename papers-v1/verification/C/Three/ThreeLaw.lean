import AxialRate
open AntCycle AntTrial AntAbe MeasureTheory Axis Finset
noncomputable section
namespace Three
abbrev Ev := Set World
def yes (D : Finset Plane) : Ev := {w | ∀ z ∈ D, w z = true}
def ask (D : Finset Plane) (A B : Ev) := (yes D ∩ A) ∪ (B \ yes D)
def Fresh (q : Param) (U : Set Plane) (E : Ev) (v : ℝ) : Prop :=
  MeasurableSet E ∧ ∀ S : Finset Plane, (↑S : Set Plane) ⊆ U →
    (Q q.hp.le q.hu.le).real (yes S ∩ E) = q.p ^ S.card * v
variable {q : Param} {U : Set Plane} {A B : Ev} {a b : ℝ}
lemma yes_m (D : Finset Plane) : MeasurableSet (yes D) := by
  have h := local_measurable D (fun x => ∀ i, x i = true)
  simpa [yes,Subtype.forall] using h
lemma dead : Fresh q U ∅ 0 := by
  refine ⟨MeasurableSet.empty,fun S _ => ?_⟩
  simp
lemma done : Fresh q U Set.univ 1 := by
  refine ⟨MeasurableSet.univ,fun S _ => ?_⟩
  rw [Set.inter_univ,mul_one,yes,prob_bits]
  rfl
lemma Fresh.mono {V : Set Plane} (h : Fresh q V A a) (hu : U ⊆ V) : Fresh q U A a :=
  ⟨h.1,fun S hs => h.2 S (hs.trans hu)⟩
lemma test {D : Finset Plane} {n : ℕ} (hd : ∀ z ∈ D, z ∉ U) (hn : D.card = n)
    (ha : Fresh q (U ∪ ↑D) A a) (hb : Fresh q (U ∪ ↑D) B b) :
    Fresh q U (ask D A B) (q.p^n * a + (1-q.p^n)*b) := by
  refine ⟨((yes_m D).inter ha.1).union (hb.1.diff (yes_m D)),fun S hs => ?_⟩
  have hj : Disjoint S D := Finset.disjoint_left.mpr fun z hz h => hd z h (hs hz)
  have hsu : (↑(S ∪ D : Finset Plane) : Set Plane) ⊆ U ∪ ↑D := by
    rw [coe_union]; exact Set.union_subset_union hs (Set.Subset.refl _)
  have e : yes (S ∪ D) = yes S ∩ yes D := by
    ext w
    simp [yes,or_imp,forall_and]
  have e' : yes S ∩ ask D A B =
      (yes (S ∪ D) ∩ A) ∪ ((yes S ∩ B) \ (yes (S ∪ D) ∩ B)) := by
    rw [e,ask]; ext w; simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_diff]; tauto
  have hd' : Disjoint (yes (S ∪ D) ∩ A) ((yes S ∩ B) \ (yes (S ∪ D) ∩ B)) := by
    exact Set.disjoint_left.mpr fun w hw hg => hg.2 ⟨hw.1,hg.1.2⟩
  have sub : yes (S ∪ D) ∩ B ⊆ yes S ∩ B := by rw [e]; exact fun w h => ⟨h.1.1,h.2⟩
  have hm := (yes_m (S ∪ D)).inter hb.1
  rw [e',measureReal_union hd' (((yes_m S).inter hb.1).diff hm),
    measureReal_diff sub hm,ha.2 _ hsu,hb.2 S (hs.trans Set.subset_union_left),
    hb.2 _ hsu,card_union_of_disjoint hj,hn,pow_add]
  ring
end Three
