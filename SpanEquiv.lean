import VisitSum
namespace Ant.Site
noncomputable section
theorem litTrail (ω : Env) (x y : Point) : trail true ω x y ↔ light ω x y := by
  unfold light
  rw [equiv]
  constructor
  · intro h
    induction h with
    | start t => exact ⟨t,.refl⟩
    | more _ l e ih => exact ⟨ih.1,ih.2.tail ⟨l,e⟩⟩
  · rintro ⟨a,t⟩
    induction t with
    | refl => exact .start a
    | tail _ l ih => exact ih.more l.1 l.2
theorem unlitTrail (ω : Env) (x y : Point) : trail false ω x y ↔ dark ω x y := by
  constructor
  · intro h
    induction h with
    | start t => exact .start t
    | more _ l e ih => exact ih.more l e
  · intro h
    induction h with
    | start t => exact .start t
    | more _ l e ih => exact ih.more l e
theorem litSpan (ω : Env) (x : Point) (n : ℕ) : spans true x (n+1) ω ↔ bright x n ω := by
  unfold spans bright
  apply exists_congr
  intro y
  rw [litTrail]
  apply and_congr_right
  intro _
  unfold radius near
  omega
theorem unlitSpan (ω : Env) (x : Point) (n : ℕ) (h : 1 < n) :
    spans false x (n-1) ω ↔ shade x n ω := by
  unfold shade reaches
  rw [or_iff_right (not_le.mpr h)]
  unfold spans longDark
  apply exists_congr
  intro y
  rw [unlitTrail]
  apply and_congr_right
  intro _
  unfold radius near
  omega
#print axioms litSpan
#print axioms unlitSpan
end
end Ant.Site
