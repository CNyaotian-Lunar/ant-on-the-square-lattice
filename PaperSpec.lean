import WalkPaper
namespace Ant.Site.Paper
open MeasureTheory Finset Ant.BV
noncomputable section
abbrev Vertex := ℤ × ℤ
def sites (p : unitInterval) (u : Vertex → unitInterval) : Set Vertex :=
  {y | u (0,0) ≤ p ∧ Relation.ReflTransGen
    (fun i j : Vertex => (i.1-j.1).natAbs + (i.2-j.2).natAbs = 1 ∧ u j ≤ p) (0,0) y}
def critical : unitInterval :=
  sInf {p : unitInterval | 0 < (Measure.infinitePi
    (fun _ : Vertex => (volume : Measure unitInterval))).real
      {u | (sites p u).Infinite}}
theorem root_eq (p : unitInterval) (u : Marks) :
    sites p u = cluster (openAt p.val u) := by
  ext y
  exact (Ant.Site.equiv (openAt p.val u) origin y).symm
theorem critical_eq : (critical : ℝ) = pc := by
  let S := {p : unitInterval | 0 < theta p.val}
  have e : critical = sInf S := by
    unfold critical S theta survives
    simp only [root_eq]
    rfl
  rw [e]
  obtain ⟨l,r,x,y⟩ := pcSpec
  apply le_antisymm
  · by_contra! k
    obtain ⟨u,a,d⟩ := exists_between k
    let z : unitInterval := ⟨u,l.trans a.le,d.le.trans (sInf S).property.2⟩
    exact d.not_ge (show sInf S ≤ z from sInf_le (show z ∈ S from y u a z.property.2))
  · change (⟨pc,l,r⟩ : unitInterval) ≤ sInf S
    apply le_sInf
    intro u m
    change 0 < theta u.val at m
    change pc ≤ u.val
    exact le_of_not_gt (fun h => m.ne' (x u u.property.1 h))
theorem fullStatement :
    HasSum increment (critical : ℝ) ∧ Summable (fun n => |increment n|) ∧
    (∀ n, increment n = (term (n+1) : ℝ)) ∧
    ¬ Summable (fun n => (layer (n+1) : ℝ)) := by
  rw [critical_eq]
  exact ⟨walkThreshold.1,walkThreshold.2,increment_eq,notWordAbsolute⟩
#check fullStatement
#print axioms fullStatement
#print axioms model
#print axioms Ant.exhaustive
#print axioms Ant.distinctWords
end
end Ant.Site.Paper
