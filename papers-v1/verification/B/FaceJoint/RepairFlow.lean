import Avg
open AntW AntFlow AntPair AntConstruct
noncomputable section
namespace AntMean
variable {s t : Shape} {x p q : Site} {d : Bool} {N M R : ℕ}
variable (a : Field)
def curlM (s : Shape) (d : Bool) (x : Site) : ℝ := avg a s (L d x) - avg a s (U d x)
lemma cancel (hp : p ∈ s) (he : p = x ∨ p = x+step d) : curlM a s d x = 0 := by
  obtain ⟨hl,hu⟩ := touches d x he
  rw [curlM,avgJoin hp hl hu,sub_self]
lemma ignore (hlocal : Local a M) (hs : M+s.card+1 ≤ R) (hp : p ∈ s) (he : q = x ∨ q = x+step d)
    (hn : ¬near R (p-q)) : curlM a s d x = curlM a (s.erase p) d x := by
  obtain ⟨hl,hu⟩ := touches d x he
  rw [curlM,avgForget hlocal hs hp hl hn,avgForget hlocal hs hp hu hn]; rfl
lemma shiftCurl (s : Shape) (d : Bool) (x y : Site) :
    curlM a (view y s) d (x-y) = curlM a s d x := by
  have hl : L d (x-y) = L d x - y := by cases d <;> simp [L,sub_right_comm]
  have hu : U d (x-y) = U d x - y := by cases d <;> simp [U,sub_right_comm]
  rw [curlM,hl,hu,avgMove,avgMove,curlM]; ring
lemma divCurl (s : Shape) (x : Site) :
    curlM a s true x + curlM a s false x =
      curlM a s true (x-step true) + curlM a s false (x-step false) := by
  simp only [curlM,L,U,if_true,Bool.false_eq_true,if_false]
  rw [sub_right_comm x (step true) (step false)]
  ring

def coeffM (s : Shape) (d : Bool) (x : Site) := alt s (fun t => curlM a t d x)
lemma dropEnd (s : Shape) (he : p = x ∨ p = x+step d) : coeffM a (s.erase p) d x = coeffM a s d x := by
  by_cases hp : p ∈ s
  · have h := insertAlt (fun t => curlM a t d x) (Finset.notMem_erase p s)
    rw [Finset.insert_erase hp] at h
    unfold coeffM
    rw [h,alt]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only
    rw [cancel a (Finset.mem_insert_self p t) he,sub_zero]
  rw [Finset.erase_eq_of_notMem hp]
lemma vanish (hl : Local a M) (hs : M+s.card+1 ≤ R) (hp : p ∈ s) (he : q = x ∨ q = x+step d)
    (hn : ¬near R (p-q)) : coeffM a s d x = 0 := by
  have h := insertAlt (fun t => curlM a t d x) (Finset.notMem_erase p s)
  rw [Finset.insert_erase hp] at h
  rw [coeffM,h]
  apply Finset.sum_eq_zero
  intro t ht
  have hu := Finset.mem_powerset.mp ht
  have hc := (Finset.card_le_card (Finset.insert_subset hp (hu.trans (Finset.erase_subset _ _))))
  dsimp only
  rw [ignore a hl (show M+(insert p t).card+1 ≤ R by omega) (Finset.mem_insert_self p t) he hn,
     Finset.erase_insert (show p ∉ t from fun h => Finset.notMem_erase _ _ (hu h)),sub_self,mul_zero]

lemma shiftA (s : Shape) (d : Bool) (x y : Site) :
    coeffM a (view y s) d (x-y) = coeffM a s d x := by
  have h : (view y s).powerset = s.powerset.image (view y) := by
    ext t
    rw [Finset.mem_powerset,Finset.mem_image]
    constructor
    · intro ht
      have hk := viewSub (-y) ht
      rw [AntConstruct.back] at hk
      exact ⟨_,Finset.mem_powerset.mpr hk,by simpa using AntConstruct.back (-y) t⟩
    rintro ⟨u,hu,rfl⟩
    exact viewSub y (Finset.mem_powerset.mp hu)
  have hi : Function.Injective (view y) := Function.LeftInverse.injective (g:=view (-y)) (AntConstruct.back y)
  unfold coeffM alt
  rw [h,Finset.sum_image hi.injOn]
  apply Finset.sum_congr rfl
  intro t _
  have hc : (view y t).card = t.card := Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  dsimp only
  rw [hc,shiftCurl]

lemma divA (s : Shape) (x : Site) :
    coeffM a s true x + coeffM a s false x = coeffM a s true (x-step true) + coeffM a s false (x-step false) := by
  unfold coeffM alt
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_add,← mul_add,divCurl]
def flowM (N : ℕ) : ArrayJ := fun d s => if s.card ≤ N then coeffM a s d 0 else 0

lemma restore (s : Shape) (hs : s.card ≤ N) (d : Bool) (x : Site) :
    K (flowM a N) s d x = coeffM a s d x := by
  rw [K,flowM,if_pos ((viewSize s x d).trans hs),trim,
    dropEnd a _ (Or.inr (zero_add _).symm),dropEnd a _ (Or.inl rfl)]
  simpa using shiftA a s d x x

lemma empty (ha : a ∅ = 0) (N : ℕ) (d : Bool) : flowM a N d ∅ = if d then 1 else 0 := by
  cases d <;> simp [flowM,coeffM,alt,curlM,avgEmpty ha,L,U,step]

theorem feasible (ha : a ∅ = 0) (hl : Local a M) (h : M+N+1 ≤ R) : Feasible N R (flowM a N) := by
  constructor
  · exact empty a ha N true
  · intro d t _ _ ht hn p hp
    rw [flowM,if_pos ht] at hn
    constructor
    · by_contra hh
      exact hn (vanish a hl (show M+t.card+1 ≤ R by omega) hp (q:=0) (Or.inl rfl) (by simpa using hh))
    · by_contra hh
      exact hn (vanish a hl (show M+t.card+1 ≤ R by omega) hp (Or.inr (zero_add _).symm) hh)
  · intro s hs x
    simp only [restore a s hs]
    exact divA a s x


#print axioms feasible
end AntMean

