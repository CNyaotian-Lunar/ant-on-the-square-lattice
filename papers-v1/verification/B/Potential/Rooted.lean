import Finite
open AntW AntFlow AntConstruct
noncomputable section
namespace AntPot
variable {s t : Shape} {f g p q : Site}
lemma maximum (s : Shape) (f : Site) :
    ∃ m : ℤ, (∃ g, Path s f g ∧ g.1 = m) ∧ ∀ g, Path s f g → g.1 ≤ m := by
  let P := fun m : ℤ => ∃ g, Path s f g ∧ g.1 = m
  have hb : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨f.1 + s.card,?_⟩
    rintro _ ⟨g,h,rfl⟩
    have hi : Finset.Icc (f.1+1) g.1 ⊆ s.image (axis true) := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      exact between h true z (Or.inl ⟨by change f.1 < z; omega,hz.2⟩)
    have := (Finset.card_le_card hi).trans Finset.card_image_le
    rw [Int.card_Icc] at this
    omega
  obtain ⟨m,hm,hu⟩ := Int.exists_greatest_of_bdd (P:=P) hb ⟨_,f,.refl,rfl⟩
  exact ⟨m,hm,fun g h => hu _ ⟨g,h,rfl⟩⟩
def H (s : Shape) (f : Site) := (maximum s f).choose
lemma attained (s : Shape) (f : Site) : ∃ g, Path s f g ∧ g.1 = H s f :=
  (maximum s f).choose_spec.1
lemma heightLe (h : Path s f g) : g.1 ≤ H s f := (maximum s f).choose_spec.2 g h
lemma heightEq (h : ∀ z, Path s f z ↔ Path t g z) : H s f = H t g := by
  obtain ⟨u,hu,eu⟩ := attained s f
  obtain ⟨v,hv,ev⟩ := attained t g
  exact le_antisymm (eu ▸ heightLe ((h u).mp hu)) (ev ▸ heightLe ((h v).mpr hv))

lemma heightJoin (hp : p ∈ s) (hf : Touch p f) (hg : Touch p g) : H s f = H s g :=
  heightEq (fun _ => ⟨concat (.hop .refl hp hg hf),concat (.hop .refl hp hf hg)⟩)

lemma heightMove (s : Shape) (f x : Site) : H (view x s) (f-x) = H s f - x.1 := by
  obtain ⟨u,hu,eu⟩ := attained s f
  obtain ⟨v,hv,ev⟩ := attained (view x s) (f-x)
  have hi := heightLe (move hu x)
  have hk := move hv (-x)
  rw [AntConstruct.back,sub_neg_eq_add,sub_add_cancel] at hk
  have hj := heightLe hk
  simp only [Prod.fst_sub,Prod.fst_neg] at hi hj
  omega

lemma rootBound (h : Path (insert q s) f g) (hp : p ∈ s) (ht : Touch p g) (hq : Touch q f) :
    near s.card (p-q) := by
  have hh (b : Bool) : -(s.card:ℤ) ≤ axis b p - axis b q ∧
      axis b p - axis b q ≤ s.card := by
    have h1 := ht b
    have h2 := hq b
    have hi : Finset.Icc (min (axis b p) (axis b q)+1) (max (axis b p) (axis b q)-1)
        ⊆ (s.erase p).image (axis b) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (between h b a (by omega))
      have hz : z ∈ s := by
        rcases Finset.mem_insert.mp hz with rfl|hz
        · omega
        exact hz
      exact Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨by intro he'; subst z; omega,hz⟩,he⟩
    have hc := (Finset.card_le_card hi).trans Finset.card_image_le
    rw [Int.card_Icc,Finset.card_erase_of_mem hp] at hc
    have := Finset.card_pos.mpr ⟨p,hp⟩
    omega
  exact ⟨(hh true).1,(hh true).2,hh false⟩


lemma selfTouch (q : Site) : Touch q q := by intro b; omega
lemma ignoreFar (hs : s.card ≤ R) (hp : p ∈ s) (hn : ¬near R p) :
    H (insert 0 s) 0 = H (insert 0 (s.erase p)) 0 := by
  apply heightEq
  intro z
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @hop u v a h ha hu hv ih =>
      refine .hop ih ?_ hu hv
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact Finset.mem_insert_self _ _
      have he : a ≠ p := by
        rintro rfl
        have hh := rootBound h hp hu (selfTouch 0)
        rw [sub_zero] at hh
        unfold near at *
        omega
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,ha⟩)
  exact fun h => AntConstruct.mono h (Finset.insert_subset (Finset.mem_insert_self _ _)
    ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _)))

lemma single : H {0} 0 = 0 := by
  obtain ⟨g,h,he⟩ := attained {0} 0
  have hl := heightLe (Path.refl (s:={0}) (f:=0))
  change (0:ℤ) ≤ H {0} 0 at hl
  cases h with
  | refl => exact he.symm
  | hop _ hz _ hv =>
    rw [Finset.mem_singleton] at hz
    subst_vars
    have hi := hv true
    simp [axis] at hi
    omega
end AntPot
