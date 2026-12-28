import FixedFlow
open AntW AntFlow AntConstruct AntCut
noncomputable section
namespace AntMean
open scoped Classical
variable {s t P : Shape} {p q f g : Site}
lemma rootPart (s : Shape) : Rooted (part s 0) := by
  refine ⟨memPart.mpr .refl,fun y hy => ?_⟩
  have h := memPart.mp hy
  clear hy
  induction h with
  | refl => exact .start (memPart.mpr .refl)
  | @hop u v z h hz hu hv ih =>
    let w : Site := (v.1,u.2)
    have hw : Touch z w := by
      intro b
      cases b
      · exact hu false
      exact hv true
    have hw' : w ∈ part s 0 := memPart.mpr (.hop h hz hu hw)
    have hv' : v ∈ part s 0 := memPart.mpr (.hop h hz hu hv)
    have hh : Walk (part s 0) 0 w := by
      by_cases he : u = w
      · exact he ▸ ih
      refine .next ih hw' ⟨true,?_⟩
      have h₁ := hu true
      have h₂ := hv true
      simp [Prod.ext_iff,w,axis,step] at he h₁ h₂ ⊢
      omega
    by_cases he : w = v
    · exact he ▸ hh
    refine .next hh hv' ⟨false,?_⟩
    have h₁ := hu false
    have h₂ := hv false
    simp [Prod.ext_iff,w,axis,step] at he h₁ h₂ ⊢
    omega

def influence (P : Shape) := P.biUnion corners
lemma inflSize (P : Shape) : (influence P).card ≤ P.card * 4 := by
  refine Finset.card_biUnion_le.trans ?_
  simp [cornerSize]

lemma toggle (hn : p ∉ influence P) : part (insert p s) f = P ↔ part s f = P := by
  have sub : part s f ⊆ part (insert p s) f :=
    fun _ h => memPart.mpr (AntConstruct.mono (memPart.mp h) (Finset.subset_insert _ _))
  have go (h : part s f ⊆ P) : part (insert p s) f = part s f := by
    refine Finset.Subset.antisymm ?_ sub
    intro z hz
    have hh := memPart.mp hz
    clear hz
    induction hh with
    | refl => exact memPart.mpr .refl
    | hop _ hx hu hv ih =>
      rcases Finset.mem_insert.mp hx with he|he
      · exact (hn (Finset.mem_biUnion.mpr ⟨_,h ih,memCorners.mpr (he ▸ hu)⟩)).elim
      exact memPart.mpr (.hop (memPart.mp ih) he hu hv)
  constructor
  · intro h
    exact (go (h ▸ sub)).symm.trans h
  intro h
  exact (go (by rw [h])).trans h
#print axioms rootPart
#print axioms toggle
end AntMean

