import Total
import Mathlib.Data.Fintype.Pi
open AntW AntExact
noncomputable section
namespace AntFlow
open scoped Classical
variable {R j : ℕ} {s t : Shape}
def code (p : Site) : Site := (if p.2 < 0 then p.2 else p.2+1,0)
def height (z : Site) := if z.1 < 0 then z.1 else z.1-1
def dot (f : ↥t → Bool) (z : ↥t) : Site := (if f z then 1 else 0,height z.val)
def draw (t : Shape) (f : ↥t → Bool) := t.attach.image (dot f)
def colors (t : Shape) := Finset.univ.image (draw t)
def level (R j : ℕ) := (family R R).filter fun t => t.card = j

lemma back (ht : t ∈ level R j) (f : ↥t → Bool) (z : ↥t) :
    code (dot f z) = z.val := by
  obtain ⟨l,_,hl⟩ := (inFamily _ _ _).mp (Finset.mem_filter.mp ht).1
  have h := (memFree _ _ _).mp (hl z.property)
  apply Prod.ext
  · simp only [code,dot,height]; split_ifs <;> omega
  exact h.1.symm

lemma shadow (ht : t ∈ level R j) (f : ↥t → Bool) :
    (draw t f).image code = t := by
  ext z
  simp only [draw,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨x,_,rfl⟩,rfl⟩
    rw [back ht]; exact x.property
  intro h
  exact ⟨_,⟨⟨z,h⟩,Finset.mem_attach _ _,rfl⟩,back ht _ _⟩

lemma coloring (ht : t ∈ level R j) : Function.Injective (draw t) := by
  intro f g he
  funext z
  have hm : dot f z ∈ draw t g := he ▸ Finset.mem_image_of_mem (dot f) (Finset.mem_attach _ _)
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hm
  have hwz : w = z := Subtype.ext ((back ht g w).symm.trans ((congrArg code hw).trans (back ht f z)))
  subst w
  have := congrArg Prod.fst hw
  simp only [dot] at this
  cases hf : f z <;> cases hg : g z <;> simp_all

lemma painted (ht : t ∈ level R j) (f : ↥t → Bool) : draw t f ∈ clean R j := by
  obtain ⟨l,hl,hs⟩ := (inFamily _ _ _).mp (Finset.mem_filter.mp ht).1
  have hb (z : ↥t) : -(l:ℤ) ≤ height z.val ∧ height z.val ≤ (R:ℤ)-l ∧ height z.val ≠ 0 := by
    have := (memFree _ _ _).mp (hs z.property)
    unfold height; split <;> omega
  rw [memClean]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    have := hb z
    simp only [dot]; split <;> omega
  · intro p hp q hq he
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hq
    have eq : z = w := by
      apply Subtype.ext
      rw [← back ht f z,← back ht f w]
      simp only [code,he]
    rw [eq]
  · intro p hp q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hq
    have := hb z; have := hb w
    simp only [dot]; omega
  · apply Nat.le_antisymm
    · exact Finset.card_image_le.trans (by rw [Finset.card_attach,(Finset.mem_filter.mp ht).2])
    rw [← (Finset.mem_filter.mp ht).2]
    exact (congrArg Finset.card (shadow ht f)).symm.le.trans Finset.card_image_le
  · intro p hp
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    exact (hb z).2.2
lemma cover (hs : s ∈ clean R j) : s ∈ (level R j).biUnion colors := by
  obtain ⟨⟨hc,hi,hd⟩,hj,h0⟩ := (memClean _).mp hs
  have de (p : Site) : height (code p) = p.2 := by
    simp only [height,code]; split_ifs <;> omega
  let t := s.image code
  have ht : t ∈ level R j := by
    rw [level,Finset.mem_filter,inFamily]
    constructor
    · obtain ⟨u,hu,hm⟩ := Finset.exists_max_image (insert (0:Site) s) (fun p => -p.2)
        (Finset.insert_nonempty _ _)
      have hm0 := hm 0 (Finset.mem_insert_self _ _)
      simp only [Prod.snd_zero] at hm0
      have hR : -(R:ℤ) ≤ u.2 := by
        rcases Finset.mem_insert.mp hu with rfl|h
        · simp
        exact (hc u h).2.1
      refine ⟨(-u.2).toNat,by omega,?_⟩
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      have ha := hm p (Finset.mem_insert_of_mem hp)
      have hb : p.2-u.2 ≤ R := by
        rcases Finset.mem_insert.mp hu with rfl|h
        · simpa using (hc p hp).2.2
        exact hd p hp u h
      have := h0 p hp
      rw [memFree]; refine ⟨rfl,?_⟩; simp only [code]; split <;> omega
    unfold t
    rw [Finset.card_image_of_injOn,hj]
    intro p hp q hq he
    exact hi p hp q hq (by rw [← de p,← de q,he])
  have ht' : ∀ z : ↥t, ∃ p ∈ s, code p = z.val := fun z => Finset.mem_image.mp z.property
  choose a ha he using ht'
  let f := fun z : ↥t => decide ((a z).1 = 1)
  refine Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩⟩
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    have ez : dot f z = a z := by
      apply Prod.ext
      · rcases (hc _ (ha z)).1 with h|h <;> simp [dot,f,h]
      simp only [dot,← he z,de]
    rw [ez]; exact ha z
  rw [hj,((memClean _).mp (painted ht f)).2.1]

theorem size (R j : ℕ) : (clean R j).card = 2^j * ((j+1)*R.choose j) := by
  have h : clean R j = (level R j).biUnion colors := by
    apply Finset.Subset.antisymm (fun _ => cover)
    intro s hs
    obtain ⟨t,ht,hc⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hc
    exact painted ht f
  rw [h,Finset.card_biUnion]
  · calc
      _ = ∑ _t ∈ level R j, 2^j := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [colors,Finset.card_image_of_injective _ (coloring ht),Finset.card_univ,
          Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,(Finset.mem_filter.mp ht).2]
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,level,AntExact.count,mul_comm]
  intro t ht u hu hne
  apply Finset.disjoint_left.mpr
  intro s hs hs'
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨g,_,he⟩ := Finset.mem_image.mp hs'
  exact hne (by rw [← shadow ht f,← shadow hu g,he])
#print axioms size
end AntFlow
