import NearSquare
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
def active (b : Bool) (i : Point) (ω : Env) := ω i = b
theorem activeLocal (b : Bool) (i : Point) : localEvent (active b i) {i} := by
  intro ω η e t
  exact (e i (by simp)).symm.trans t
theorem activeSome (b : Bool) : ∃ i, 0 < prob critMark (active b i) := by
  by_contra! h
  have k : {u | axisCross b 1 6 (config critMark u)} ⊆
      ⋃ i ∈ axisBox 1 6, {u | active b i (config critMark u)} := by
    rintro u ⟨x,y,_,_,t⟩
    obtain ⟨j,l⟩ := rawMark t.last
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨j,l⟩⟩
  have w := ((div_pos seedPos (by norm_num : (0:ℝ)<4)).trans_le
    (easyLower b 1 (by decide))).trans_le (measureReal_mono k (measure_ne_top _ _))
  exact (not_lt.mpr ((measureReal_biUnion_finset_le _ _).trans
    (sum_nonpos (fun i _ => h i)))) w
theorem allLikely (b : Bool) (s : Finset Point) :
    ∃ c : ℝ, 0 < c ∧ Likely critMark b (fun ω => ∀ i ∈ s, ω i = b) c := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,zero_lt_one,⟨∅,by intro ω η _ _; simp⟩,by intro i ω _; simp,zero_le_one,?_⟩
    simp [prob]
  | @insert i s hi ih =>
    obtain ⟨c,l,a⟩ := ih
    obtain ⟨z,u⟩ := activeSome b
    let T := slide (i.1-z.1,i.2-z.2)
    have inj : Function.Injective T := by
      intro v w e; simpa [T,slide,Prod.ext_iff] using e
    have e := sameProb critMark inj (activeLocal b z) (activeLocal b i)
      (by intro ω; simp [active,T,slide,add_comm])
    have v : Likely critMark b (active b i) (prob critMark (active b z)) :=
      ⟨⟨_,activeLocal b i⟩,by intro j ω; by_cases w : i=j <;> simp [active,put,w],u.le,e.le⟩
    refine ⟨_,mul_pos u l,?_⟩
    simpa [active] using v.both a
#print axioms allLikely
end
end Ant.Site
