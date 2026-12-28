import Optima
open AntW AntFlow
noncomputable section
namespace AntConstruct
variable {s t : Shape} {f g p q : Site}
def axis (b : Bool) (z : Site) := if b then z.1 else z.2
def Touch (p f : Site) := ∀ b, axis b f ≤ axis b p ∧ axis b p ≤ axis b f + 1
inductive Path (s : Shape) (f : Site) : Site → Prop
  | refl : Path s f f
  | hop {u v z : Site} : Path s f u → z ∈ s → Touch z u → Touch z v → Path s f v

lemma concat (h : Path s f g) (k : Path s g p) : Path s f p := by
  induction k with
  | refl => exact h
  | hop _ hz hu hv ih => exact .hop ih hz hu hv

lemma mono (h : Path s f g) (hs : s ⊆ t) : Path t f g := by
  induction h with
  | refl => exact .refl
  | hop _ hz hu hv ih => exact .hop ih (hs hz) hu hv

lemma between (h : Path s f g) (b : Bool) (a : ℤ)
    (ha : (axis b f < a ∧ a ≤ axis b g) ∨ (axis b g < a ∧ a ≤ axis b f)) :
    a ∈ s.image (axis b) := by
  induction h with
  | refl => omega
  | @hop u v z _ hz hu hv ih =>
    by_cases he : axis b z = a
    · exact Finset.mem_image.mpr ⟨z,hz,he⟩
    have := hu b
    have := hv b
    apply ih; omega

lemma bounded (h : Path s f g) (hp : p ∈ s) (ht : Touch p g) (hq : Touch q f) :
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
      exact Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨by intro he'; subst z; omega,hz⟩,he⟩
    have hc := (Finset.card_le_card hi).trans Finset.card_image_le
    rw [Int.card_Icc,Finset.card_erase_of_mem hp] at hc
    have := Finset.card_pos.mpr ⟨p,hp⟩
    omega
  exact ⟨(hh true).1,(hh true).2,hh false⟩

lemma forget (hs : s.card ≤ R) (hp : p ∈ s) (hq : Touch q f)
    (hn : ¬near R (p-q)) (h : Path s f g) : Path (s.erase p) f g := by
  induction h with
  | refl => exact .refl
  | @hop u v z h hz hu hv ih =>
    have he : z ≠ p := by
      rintro rfl
      have hh := bounded h hp hu hq
      unfold near at *
      omega
    exact .hop ih (Finset.mem_erase.mpr ⟨he,hz⟩) hu hv

lemma maximum (s : Shape) (f : Site) :
    ∃ m : ℤ, (∃ g, Path s f g ∧ g.2 = m) ∧ ∀ g, Path s f g → g.2 ≤ m := by
  let P := fun m : ℤ => ∃ g, Path s f g ∧ g.2 = m
  have hb : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨f.2 + s.card,?_⟩
    rintro _ ⟨g,h,rfl⟩
    have hi : Finset.Icc (f.2+1) g.2 ⊆ s.image (axis false) := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      exact between h false z (Or.inl ⟨by change f.2 < z; omega,hz.2⟩)
    have := (Finset.card_le_card hi).trans Finset.card_image_le
    rw [Int.card_Icc] at this
    omega
  obtain ⟨m,hm,hu⟩ := Int.exists_greatest_of_bdd (P:=P) hb ⟨_,f,.refl,rfl⟩
  exact ⟨m,hm,fun g h => hu _ ⟨g,h,rfl⟩⟩
def H (s : Shape) (f : Site) := (maximum s f).choose
lemma attained (s : Shape) (f : Site) : ∃ g, Path s f g ∧ g.2 = H s f :=
  (maximum s f).choose_spec.1
lemma heightLe (h : Path s f g) : g.2 ≤ H s f := (maximum s f).choose_spec.2 g h
lemma heightEq (h : ∀ z, Path s f z ↔ Path t g z) : H s f = H t g := by
  obtain ⟨u,hu,eu⟩ := attained s f
  obtain ⟨v,hv,ev⟩ := attained t g
  exact le_antisymm (eu ▸ heightLe ((h u).mp hu)) (ev ▸ heightLe ((h v).mpr hv))

lemma heightEmpty (f : Site) : H ∅ f = f.2 := by
  obtain ⟨g,h,e⟩ := attained ∅ f
  cases h with
  | refl => exact e.symm
  | hop _ hz _ _ => simp at hz

lemma heightJoin (hp : p ∈ s) (hf : Touch p f) (hg : Touch p g) : H s f = H s g :=
  heightEq (fun _ => ⟨concat (.hop .refl hp hg hf),concat (.hop .refl hp hf hg)⟩)

lemma heightForget (hs : s.card ≤ R) (hp : p ∈ s) (hq : Touch q f)
    (hn : ¬near R (p-q)) : H s f = H (s.erase p) f :=
  heightEq (fun _ => ⟨forget hs hp hq hn,fun h => mono h (Finset.erase_subset _ _)⟩)

lemma moveTouch (h : Touch p f) (x : Site) : Touch (p-x) (f-x) := by
  intro b
  have := h b
  cases b <;> simp [axis] at * <;> omega
lemma move (h : Path s f g) (x : Site) : Path (view x s) (f-x) (g-x) := by
  induction h with
  | refl => exact .refl
  | hop _ hz hu hv ih =>
    exact .hop ih (Finset.mem_image_of_mem (fun z => z-x) hz) (moveTouch hu x) (moveTouch hv x)
lemma back (x : Site) (s : Shape) : view (-x) (view x s) = s := by
  simp [view,Finset.image_image,Function.comp_def]
lemma heightMove (s : Shape) (f x : Site) : H (view x s) (f-x) = H s f - x.2 := by
  obtain ⟨u,hu,eu⟩ := attained s f
  obtain ⟨v,hv,ev⟩ := attained (view x s) (f-x)
  have hi := heightLe (move hu x)
  have hk := move hv (-x)
  rw [back,sub_neg_eq_add,sub_add_cancel] at hk
  have hj := heightLe hk
  simp only [Prod.snd_sub,Prod.snd_neg] at hi hj
  omega
#print axioms heightMove
end AntConstruct
