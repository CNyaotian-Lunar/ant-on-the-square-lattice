import Horizontal
open AntW
noncomputable section
namespace AntFlow
abbrev ArrayJ := Bool → Shape → ℝ
variable {R N j : ℕ} {J : ArrayJ}
def near (R : ℕ) (p : Site) : Prop :=
  -(R:ℤ) ≤ p.1 ∧ p.1 ≤ R ∧ -(R:ℤ) ≤ p.2 ∧ p.2 ≤ R
def trim (d : Bool) (s : Shape) : Shape := (s.erase 0).erase (step d)
def view (x : Site) (s : Shape) := s.image (fun p => p - x)
def K (J : ArrayJ) (s : Shape) (d : Bool) (x : Site) := J d (trim d (view x s))
structure Feasible (N R : ℕ) (J : ArrayJ) : Prop where
  unit : J true ∅ = 1
  localize : ∀ d t, 0 ∉ t → step d ∉ t → t.card ≤ N → J d t ≠ 0 →
    ∀ p ∈ t, near R p ∧ near R (p - step d)
  div : ∀ s : Shape, s.card ≤ N → ∀ x : Site,
    K J s true x + K J s false x =
      K J s true (x-step true) + K J s false (x-step false)
def Good (R : ℕ) (s : Shape) :=
  (∀ p ∈ s, (p.1 = 0 ∨ p.1 = 1) ∧ -(R:ℤ) ≤ p.2 ∧ p.2 ≤ R) ∧
  (∀ p ∈ s, ∀ q ∈ s, p.2 = q.2 → p = q) ∧
  (∀ p ∈ s, ∀ q ∈ s, p.2 - q.2 ≤ R)
open scoped Classical
def pool (R j : ℕ) : Finset Shape :=
  ((({0,1} : Finset ℤ) ×ˢ Finset.Icc (-(R:ℤ)) (R:ℤ)).powerset).filter
    fun s => Good R s ∧ s.card = j
def clean (R j : ℕ) := (pool R j).filter fun s => ∀ p ∈ s, p.2 ≠ 0

lemma memPool (s : Shape) : s ∈ pool R j ↔ Good R s ∧ s.card = j := by
  rw [pool,Finset.mem_filter,and_iff_right_of_imp]
  intro h
  rw [Finset.mem_powerset]
  intro p hp
  simpa only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc] using h.1.1 p hp

lemma viewSize (s : Shape) (x : Site) (d : Bool) :
    (trim d (view x s)).card ≤ s.card := by
  unfold trim view
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
    ((Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le)

lemma support (h : Feasible N R J) {s : Shape} (hs : s.card ≤ N)
    {x : Site} {d : Bool} (hn : K J s d x ≠ 0) {p : Site} (hp : p ∈ s) :
    p-x = 0 ∨ p-x = step d ∨ (near R (p-x) ∧ near R (p-x-step d)) := by
  by_cases h0 : p-x = 0
  · exact Or.inl h0
  by_cases he : p-x = step d
  · exact Or.inr (Or.inl he)
  refine Or.inr (Or.inr (h.localize d _ ?_ (Finset.notMem_erase _ _)
    ((viewSize s x d).trans hs) hn _ ?_))
  · exact fun hg => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase hg)
  · exact Finset.mem_erase.mpr ⟨he,Finset.mem_erase.mpr ⟨h0,Finset.mem_image_of_mem _ hp⟩⟩
def shift (k : ℤ) (s : Shape) : Shape := s.image (fun p => (p.1,p.2+k))
lemma reverse (k : ℤ) (s : Shape) : shift (-k) (shift k s) = s := by
  simp [shift,Finset.image_image,Function.comp_def]
lemma shiftGood {s : Shape} (hs : s ∈ pool R j) (k : ℤ)
    (hh : ∀ p ∈ s, -(R:ℤ) ≤ p.2+k ∧ p.2+k ≤ R) :
    shift k s ∈ pool R j := by
  obtain ⟨⟨hc,hi,hd⟩,hj⟩ := memPool s |>.mp hs
  rw [memPool]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hc q hq).1,hh q hq⟩
  · intro p hp q hq he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    rw [hi a ha b hb (add_right_cancel he)]
  · intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    simpa using hd a ha b hb
  · unfold shift
    rw [Finset.card_image_of_injective,hj]
    intro a b he
    simp at he; exact Prod.ext he.1 he.2

lemma vert (h : Feasible N R J) (hr : 0 < R) (hj : j ≤ N) (a : ℤ) :
    ∑ s ∈ pool R j, K J s false (a,-1) = ∑ s ∈ pool R j, K J s false (a,0) := by
  let F := fun s => K J s false (a,0)
  have he (s : Shape) : K J s false (a,-1) = F (shift 1 s) := by
    simp [F,K,view,shift,Finset.image_image,Prod.sub_def,Function.comp_def]
  let A := pool R j
  let B := A.image (shift 1)
  have hi : Function.Injective (shift 1) := Function.LeftInverse.injective (g := shift (-1)) (reverse 1)
  have hm : ∀ s ∈ B, F s ≠ 0 → s ∈ A := by
    intro s hs hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    apply shiftGood ht
    intro p hp
    have hl : (shift 1 t).card ≤ N :=
      Finset.card_image_le.trans (((memPool t).mp ht).2.le.trans hj)
    have hg := support h hl (d:=false) (x:=(a,0)) hn
      (p := (p.1,p.2+1)) (Finset.mem_image_of_mem (fun p : Site => (p.1,p.2+1)) hp)
    simp [near,step,Prod.ext_iff] at hg
    omega
  have hk : ∀ s ∈ A, F s ≠ 0 → s ∈ B := by
    intro s hs hn
    refine Finset.mem_image.mpr ⟨shift (-1) s,shiftGood hs _ ?_,?_⟩
    · intro p hp
      have hg := support h (((memPool s).mp hs).2.le.trans hj) (d:=false) (x:=(a,0)) hn hp
      simp [near,step,Prod.ext_iff] at hg
      omega
    · simpa using reverse (-1) s
  simp only [he]
  change ∑ s ∈ A, F (shift 1 s) = ∑ s ∈ A, F s
  rw [← Finset.sum_image hi.injOn]
  calc
    _ = ∑ s ∈ B ∩ A, F s := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro s hs hn
      exact by_contra fun hne => hn (Finset.mem_inter.mpr ⟨hs,hm s hs hne⟩)
    _ = _ := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro s hs hn
      exact by_contra fun hne => hn (Finset.mem_inter.mpr ⟨hk s hs hne,hs⟩)


theorem flux (h : Feasible N R J) (hr : 0 < R) (hj : j ≤ N) (hp : 0 < j) :
    ∑ s ∈ pool R j, J true (trim true s) = 0 := by
  let F (x : ℤ) := ∑ s ∈ pool R j, K J s true (x,0)
  have he (x : ℤ) : F x = F (x-1) := by
    have hs := Finset.sum_congr (s₁ := pool R j) rfl
      (fun s hm => h.div s (((memPool s).mp hm).2.le.trans hj) (x,0))
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hs
    simp only [step,if_true,Bool.false_eq_true,if_false,Prod.sub_def,sub_zero,zero_sub] at hs
    rw [vert h hr hj x] at hs
    exact add_right_cancel hs
  have hi (n : ℕ) : F 0 = F (-(n:ℤ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih,he (-(n:ℤ))]
      push_cast
      ring_nf
  have hz : F (-((R+2:ℕ):ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨hg,hc⟩ := (memPool s).mp hs
    obtain ⟨p,hp'⟩ := Finset.card_pos.mp (hp.trans_eq hc.symm)
    have hx := (hg.1 p hp').1
    by_contra hn
    have hk := support h (hc.le.trans hj) hn hp'
    simp [near,step,Prod.ext_iff] at hk
    omega
  rw [← hi] at hz
  simpa [F,K,view,show ((0,0):Site) = 0 from rfl] using hz
#print axioms flux
end AntFlow

