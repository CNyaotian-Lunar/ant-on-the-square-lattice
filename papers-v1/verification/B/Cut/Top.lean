import Trunc
open AntW AntFlow
noncomputable section
namespace AntCut
variable {M N D R : ℕ}
lemma eqErase (s t : Shape) (p : Site) (hs : s.card = N) (hp : p ∉ s)
    (ht : t.card ≤ N) : t.erase p = s ↔ t = s := by
  constructor
  · intro he
    by_cases hm : p ∈ t
    · have h := Finset.card_pos.mpr ⟨p,hm⟩
      have hk := Finset.card_erase_of_mem hm
      rw [he] at hk
      omega
    rwa [Finset.erase_eq_of_notMem hm] at he
  rintro rfl
  exact Finset.erase_eq_of_notMem hp
lemma pick (x : Col N R → ℝ) (s : Shape) :
    (∑ t ∈ cols N R, if t = s then ext x t else 0) = ext x s := by
  rw [Finset.sum_ite_eq']
  by_cases h : s ∈ cols N R
  · rw [if_pos h]
  simp [ext,h]

theorem topRow (x : Col N R → ℝ) (hn : 0 < N) {e : Edge} (he : e ∈ bySize N R N) :
    residual x e = ext x (view (step e.1) e.2) - ext x e.2 := by
  obtain ⟨d,s⟩ := e
  obtain ⟨ho,hc⟩ := Finset.mem_filter.mp he
  obtain ⟨_,hz,hp⟩ := supported (⟨(d,s),ho⟩ : Row N R)
  change s.card = N at hc
  change (0:Site) ∉ s at hz
  change step d ∉ s at hp
  have hs : s ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
  have hv : -step d ∉ view (step d) s := by simpa using AntPot.noView (step d) 0 s hz
  have hi (t : Shape) (ht : t ∈ cols N R) : (entry (d,s) t:ℝ) * ext x t =
      (if t = view (step d) s then ext x t else 0) - (if t = s then ext x t else 0) := by
    have hb := ((col_spec _).mp ht).2.2
    simp only [entry,AntPot.rightEq,left,eqErase _ _ _ hc hp hb,
      eqErase _ _ _ ((AntPot.cardView _ _).trans hc) hv hb]
    split_ifs <;> simp
  rw [row,Finset.sum_congr rfl hi,Finset.sum_sub_distrib,pick,pick]
  simp [field,hs]

def mass (x : Col M D → ℝ) (j : ℕ) :=
  ∑ s ∈ (cols M D).filter (fun s => s.card = j), ext x s ^ 2

lemma imageMass (x : Col M D → ℝ) (j : ℕ) (A : Finset Edge) (f : Edge → Shape)
    (hi : Set.InjOn f A) (hc : ∀ e ∈ A, (f e).card = j) :
    (∑ e ∈ A, ext x (f e)^2) ≤ mass x j := by
  let B := (cols M D).filter fun s => s.card = j
  rw [← Finset.sum_image hi (f:=fun t => ext x t ^ 2)]
  trans ∑ s ∈ A.image f ∩ B, ext x s ^ 2
  · apply le_of_eq; symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro s hs hn
    have hz : s ∉ cols M D := by
      intro hm
      apply hn
      refine Finset.mem_inter.mpr ⟨hs,Finset.mem_filter.mpr ⟨hm,?_⟩⟩
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
      exact hc e he
    simp [ext,hz]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)
lemma direction (x : Col N R → ℝ) (hn : 0 < N) (d : Bool) :
    (∑ e ∈ bySize N R N, if e.1 = d then residual x e ^ 2 else 0) ≤ 4 * mass x N := by
  let A := (bySize N R N).filter (fun e => e.1 = d)
  have hd {e : Edge} (he : e ∈ A) : e.1 = d := (Finset.mem_filter.mp he).2
  have hc (e : Edge) (he : e ∈ A) : e.2.card = N :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hi : Set.InjOn Prod.snd (↑A : Set Edge) := fun _ ha _ hb hh =>
    Prod.ext ((hd ha).trans (hd hb).symm) hh
  have hv : Function.Injective (view (step d)) :=
    Function.LeftInverse.injective (g:=view (-step d)) (AntConstruct.back _)
  have hl := imageMass x N A Prod.snd hi hc
  have hr := imageMass x N A (fun e => view (step d) e.2)
    (fun _ ha _ hb he => hi ha hb (hv he)) (fun e h => by rw [AntPot.cardView,hc e h])
  rw [← Finset.sum_filter]
  trans ∑ e ∈ A, (2*ext x (view (step d) e.2)^2 + 2*ext x e.2 ^ 2)
  · apply Finset.sum_le_sum
    intro e he
    rw [topRow x hn (Finset.mem_filter.mp he).1,hd he]
    nlinarith [sq_nonneg (ext x (view (step d) e.2)+ext x e.2)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith

theorem top (x : Col N R → ℝ) (hn : 0 < N) : layer N x ≤ 8 * mass x N := by
  have h := add_le_add (direction x hn true) (direction x hn false)
  rw [← Finset.sum_add_distrib] at h
  rw [layerSum]
  convert h using 1
  · apply Finset.sum_congr rfl
    intro e _
    cases e.1 <;> simp
  ring

theorem topCut (x : Col M D → ℝ) (hn : 0 < N) (hd : D ≤ R) :
    layer N (cut N R x) ≤ 8 * mass x N := by
  refine le_trans (top _ hn) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold mass
  apply le_of_eq
  symm
  trans ∑ s ∈ (cols N R).filter (fun s => s.card = N), ext x s ^ 2
  · apply Finset.sum_subset
    · intro s hs
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨larger _ ha hb.le hd,hb⟩
    intro s hs hh
    have hz : s ∉ cols M D :=
      fun h => hh (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp hs).2⟩)
    simp [ext,hz]
  apply Finset.sum_congr rfl
  intro s hs
  simp [ext,cut,(Finset.mem_filter.mp hs).1]
#print axioms topCut
end AntCut
