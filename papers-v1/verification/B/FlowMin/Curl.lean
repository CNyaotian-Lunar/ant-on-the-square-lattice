import Reach
open AntW AntFlow
noncomputable section
namespace AntConstruct
variable {s t : Shape} {x p q : Site} {d : Bool}
def L (d : Bool) (x : Site) := if d then x else x-step true
def U (d : Bool) (x : Site) := if d then x-step false else x
def curl (s : Shape) (d : Bool) (x : Site) : ℝ := H s (L d x) - (H s (U d x) : ℝ)
lemma touches (d : Bool) (x : Site) (hp : p = x ∨ p = x + step d) :
    Touch p (L d x) ∧ Touch p (U d x) := by
  rcases hp with rfl|rfl <;> cases d <;> constructor <;> intro b <;> cases b <;>
    simp [L,U,axis,step]
lemma cancel (hp : p ∈ s) (he : p = x ∨ p = x+step d) : curl s d x = 0 := by
  obtain ⟨hl,hu⟩ := touches d x he
  rw [curl,heightJoin hp hl hu,sub_self]
lemma ignore (hs : s.card ≤ R) (hp : p ∈ s) (he : q = x ∨ q = x+step d)
    (hn : ¬near R (p-q)) : curl s d x = curl (s.erase p) d x := by
  obtain ⟨hl,hu⟩ := touches d x he
  rw [curl,heightForget hs hp hl hn,heightForget hs hp hu hn]; rfl
lemma shiftCurl (s : Shape) (d : Bool) (x y : Site) :
    curl (view y s) d (x-y) = curl s d x := by
  have hl : L d (x-y) = L d x - y := by cases d <;> simp [L,sub_right_comm]
  have hu : U d (x-y) = U d x - y := by cases d <;> simp [U,sub_right_comm]
  rw [curl,hl,hu,heightMove,heightMove,curl]; push_cast; ring
lemma divCurl (s : Shape) (x : Site) :
    curl s true x + curl s false x =
      curl s true (x-step true) + curl s false (x-step false) := by
  simp only [curl,L,U,if_true,Bool.false_eq_true,if_false]
  rw [sub_right_comm x (step true) (step false)]
  ring

def alt (s : Shape) (a : Shape → ℝ) :=
  ∑ t ∈ s.powerset, (-1:ℝ)^t.card * a t

lemma insertAlt (a : Shape → ℝ) (hp : p ∉ s) :
    alt (insert p s) a = ∑ t ∈ s.powerset, (-1:ℝ)^t.card * (a t - a (insert p t)) := by
  have hn (t : Shape) (ht : t ∈ s.powerset) : p ∉ t :=
    fun h => hp (Finset.mem_powerset.mp ht h)
  have hd : Disjoint s.powerset (s.powerset.image (insert p)) := by
    rw [Finset.disjoint_left]
    intro t ht hu
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hu
    exact hn _ ht (Finset.mem_insert_self _ _)
  rw [alt,Finset.powerset_insert,Finset.sum_union hd,Finset.sum_image,← Finset.sum_add_distrib]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.card_insert_of_notMem (hn t ht),pow_succ]; ring
  intro t ht u hu he
  have := congrArg (fun z : Shape => z.erase p) he
  simpa [hn t ht,hn u hu] using this

def A (s : Shape) (d : Bool) (x : Site) := alt s (fun t => curl t d x)
lemma dropEnd (s : Shape) (he : p = x ∨ p = x+step d) : A (s.erase p) d x = A s d x := by
  by_cases hp : p ∈ s
  · have h := insertAlt (fun t => curl t d x) (Finset.notMem_erase p s)
    rw [Finset.insert_erase hp] at h
    unfold A
    rw [h,alt]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only
    rw [cancel (Finset.mem_insert_self p t) he,sub_zero]
  rw [Finset.erase_eq_of_notMem hp]
lemma vanish (hs : s.card ≤ R) (hp : p ∈ s) (he : q = x ∨ q = x+step d)
    (hn : ¬near R (p-q)) : A s d x = 0 := by
  have h := insertAlt (fun t => curl t d x) (Finset.notMem_erase p s)
  rw [Finset.insert_erase hp] at h
  rw [A,h]
  apply Finset.sum_eq_zero
  intro t ht
  have hu := Finset.mem_powerset.mp ht
  have hc := (Finset.card_le_card (Finset.insert_subset hp (hu.trans (Finset.erase_subset _ _)))).trans hs
  dsimp only
  rw [ignore hc (Finset.mem_insert_self p t) he hn,
     Finset.erase_insert (show p ∉ t from fun h => Finset.notMem_erase _ _ (hu h)),sub_self,mul_zero]

lemma viewSub (y : Site) (h : s ⊆ t) : view y s ⊆ view y t :=
  Finset.image_mono (fun z => z-y) h
lemma shiftA (s : Shape) (d : Bool) (x y : Site) :
    A (view y s) d (x-y) = A s d x := by
  have h : (view y s).powerset = s.powerset.image (view y) := by
    ext t
    rw [Finset.mem_powerset,Finset.mem_image]
    constructor
    · intro ht
      have hk := viewSub (-y) ht
      rw [back] at hk
      exact ⟨_,Finset.mem_powerset.mpr hk,by simpa using back (-y) t⟩
    rintro ⟨u,hu,rfl⟩
    exact viewSub y (Finset.mem_powerset.mp hu)
  have hi : Function.Injective (view y) := Function.LeftInverse.injective (g:=view (-y)) (back y)
  unfold A alt
  rw [h,Finset.sum_image hi.injOn]
  apply Finset.sum_congr rfl
  intro t _
  have hc : (view y t).card = t.card := Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  dsimp only
  rw [hc,shiftCurl]

lemma divA (s : Shape) (x : Site) :
    A s true x + A s false x = A s true (x-step true) + A s false (x-step false) := by
  unfold A alt
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_add,← mul_add,divCurl]
#print axioms vanish
#print axioms shiftA
end AntConstruct
