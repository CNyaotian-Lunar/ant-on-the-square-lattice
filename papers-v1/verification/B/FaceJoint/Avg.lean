import Faces
open AntW AntFlow AntConstruct
noncomputable section
namespace AntMean
open scoped Classical
abbrev Field := Shape → ℝ
variable {s t : Shape} {p q f g : Site} {N M R : ℕ} {a : Field}
def V (a : Field) (s : Shape) (f : Site) : ℝ := f.2 + alt (view f s) a
def avg (a : Field) (s : Shape) (f : Site) : ℝ :=
  (∑ g ∈ part s f, V a s g) / (part s f).card
def Local (a : Field) (M : ℕ) := ∀ t, a t ≠ 0 → ∀ p ∈ t, near M p

lemma avgJoin (hp : p ∈ s) (hf : Touch p f) (hg : Touch p g) :
    avg a s f = avg a s g := by
  unfold avg
  rw [join (.hop .refl hp hf hg)]
lemma avgEmpty (ha : a ∅ = 0) (f : Site) : avg a ∅ f = f.2 := by
  have h : part ∅ f = {f} := by
    ext g
    rw [memPart,Finset.mem_singleton]
    constructor
    · intro hh
      cases hh with
      | refl => rfl
      | hop _ hz _ _ => simp at hz
    rintro rfl
    exact .refl
  simp [avg,h,V,alt,view,ha]
lemma viewComp (s : Shape) (g y : Site) : view (g-y) (view y s) = view g s := by
  simp [view,Finset.image_image,Function.comp_def]
lemma viewCard (s : Shape) (y : Site) : (view y s).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
lemma avgMove (a : Field) (s : Shape) (f y : Site) :
    avg a (view y s) (f-y) = avg a s f - y.2 := by
  have hc : ((part s f).card : ℝ) ≠ 0 := by exact_mod_cast (partPos s f).ne'
  unfold avg
  rw [partMove,viewCard,show view y (part s f) = (part s f).image (fun z => z-y) from rfl,Finset.sum_image
    (show Function.Injective (fun z : Site => z-y) from fun _ _ e => sub_left_inj.mp e).injOn]
  have he (z : Site) : V a (view y s) (z-y) = V a s z - y.2 := by
    unfold V
    rw [viewComp,Prod.snd_sub,Int.cast_sub]; ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  field_simp

lemma eraseV (hl : Local a M) (hp : p ∈ s) (hn : ¬ near M (p-g)) :
    V a s g = V a (s.erase p) g := by
  have hm : p-g ∈ view g s := Finset.mem_image_of_mem (fun z => z-g) hp
  have he : view g (s.erase p) = (view g s).erase (p-g) := by
    ext z
    simp only [view,Finset.mem_image,Finset.mem_erase]
    constructor
    · rintro ⟨u,⟨hu,hw⟩,rfl⟩
      exact ⟨fun e => hu (sub_left_inj.mp e),_,hw,rfl⟩
    rintro ⟨hu,u,hw,rfl⟩
    exact ⟨_,⟨fun h => hu (h ▸ rfl),hw⟩,rfl⟩
  have hi := insertAlt a (Finset.notMem_erase (p-g) (view g s))
  rw [Finset.insert_erase hm] at hi
  rw [V,V,he,hi,alt]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have h : a (insert (p-g) t) = 0 :=
    by_contra fun h => hn (hl _ h _ (Finset.mem_insert_self _ _))
  rw [h,sub_zero]
lemma avgForget (hl : Local a M) (hs : M+s.card+1 ≤ R) (hp : p ∈ s) (hq : Touch q f)
    (hn : ¬near R (p-q)) : avg a s f = avg a (s.erase p) f := by
  have he : part s f = part (s.erase p) f := by
    ext z
    rw [memPart,memPart]
    exact ⟨forget (by omega) hp hq hn,fun h => AntConstruct.mono h (Finset.erase_subset _ _)⟩
  unfold avg
  rw [← he]
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  apply eraseV hl hp
  have := distance (memPart.mp hg) hq
  simp only [near,Prod.fst_sub,Prod.snd_sub,Nat.cast_add,Nat.cast_one] at *
  omega
#print axioms avgForget
end AntMean

