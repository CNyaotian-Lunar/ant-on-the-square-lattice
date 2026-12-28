import AntW
open AntW
noncomputable section
namespace AntExact
variable {N R : ℕ}

def free (l r : ℕ) : Shape :=
  (Finset.Icc (-(l:ℤ)) (-1) ∪ Finset.Icc 2 ((r:ℤ)+1)) ×ˢ ({0} : Finset ℤ)

lemma freeCard (l r : ℕ) : (free l r).card ≤ l+r := by
  unfold free
  rw [Finset.card_product,Finset.card_singleton,mul_one]
  refine (Finset.card_union_le _ _).trans ?_
  rw [Int.card_Icc,Int.card_Icc]
  omega

lemma memFree (l r : ℕ) (z : Site) :
    z ∈ free l r ↔ z.2 = 0 ∧ -(l:ℤ) ≤ z.1 ∧ z.1 ≤ (r:ℤ)+1 ∧ z.1 ≠ 0 ∧ z.1 ≠ 1 := by
  simp only [free,Finset.mem_product,Finset.mem_union,Finset.mem_Icc,Finset.mem_singleton]
  omega

def fits (l r : ℕ) (s : Shape) :=
  ∀ z ∈ s, z.2 = 0 ∧ -(l:ℤ) ≤ z.1 ∧ z.1 ≤ (r:ℤ)

lemma leftFit (l r : ℕ) (s : Col N R) :
    left true s.val ⊆ free l r ↔ fits l (r+1) s.val := by
  constructor
  · intro h z hz
    by_cases he : z = step true
    · subst z
      simp [step]
    · have hh := (memFree l r z).mp (h (Finset.mem_erase.mpr ⟨he,hz⟩))
      push_cast
      exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · intro h z hz
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hz
    obtain ⟨h0,h1,h2⟩ := h z hs
    have hn := ((col_spec _).mp s.property).1 z hs |>.1
    rw [memFree]
    push_cast at h2
    exact ⟨h0,h1,h2,fun he => hn (Prod.ext he h0),fun he => hne (Prod.ext he h0)⟩

lemma rightFit (l r : ℕ) (s : Col N R) :
    right true s.val ⊆ free l r ↔ fits (l+1) r s.val := by
  constructor
  · intro h z hz
    by_cases he : z = -step true
    · subst z
      simp [step]
    · have hh := (memFree l r (z + step true)).mp
        (h (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨he,hz⟩)))
      simp [step] at hh
      omega
  · intro h z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hy
    obtain ⟨h0,h1,h2⟩ := h y hs
    have hn := ((col_spec _).mp s.property).1 y hs |>.1
    have hn0 : y.1 ≠ 0 := fun he => hn (Prod.ext he h0)
    have hn1 : y.1 ≠ -1 := fun he => hne (Prod.ext he h0)
    rw [memFree]
    simp [step]
    omega

open scoped Classical
def V (x : Col N R → ℝ) (l r : ℕ) :=
  ∑ s : Col N R, if fits l r s.val then x s else 0

lemma indicator (S T : Shape) (u : ℝ) :
    (∑ t ∈ S.powerset, (if T = t then (1:ℝ) else 0) * u) =
      if T ⊆ S then u else 0 := by
  simp [ite_mul,Finset.mem_powerset]

lemma edge (x : Col N R → ℝ) (l r : ℕ) :
    (∑ t ∈ (free l r).powerset, residual x (true,t)) =
      1 + (V x (l+1) r - V x l (r+1)) := by
  unfold residual
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := (free l r).powerset)]
  congr 1
  · simp [field,apply_ite (Rat.cast : ℚ → ℝ)]
  · unfold V
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [entry,Rat.cast_sub,apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_one,Rat.cast_zero,
      sub_mul,Finset.sum_sub_distrib,indicator,leftFit,rightFit]

def Low (x : Col N R → ℝ) :=
  ∀ e : Row N R, e.val.2.card < N → residual x e.val = 0

lemma diff {x : Col N R → ℝ} (h : Low x) (l r : ℕ) (hs : l+r < N) :
    1 + (V x (l+1) r - V x l (r+1)) = 0 := by
  rw [← edge]
  apply Finset.sum_eq_zero
  intro t ht
  by_cases he : (true,t) ∈ outputs N R
  · apply h ⟨(true,t),he⟩
    exact lt_of_le_of_lt ((Finset.card_le_card (Finset.mem_powerset.mp ht)).trans (freeCard l r)) hs
  · exact outside _ _ he

lemma constant {x : Col N R → ℝ} (h : Low x) (l r : ℕ) (hs : l+r ≤ N) :
    (l:ℝ) + V x l r = V x 0 (l+r) := by
  induction l generalizing r with
  | zero => simp
  | succ l ih =>
    have hh := ih (r+1) (by omega)
    rw [show l.succ+r = l+(r+1) by omega]
    push_cast
    linarith [diff h l r (by omega)]


lemma endpoints (x : Col N R → ℝ) :
    V x 0 (R+1) = V x 0 R ∧ V x (R+1) 0 = V x R 0 := by
  constructor
  · apply Finset.sum_congr rfl
    intro s _
    have hf : fits 0 (R+1) s.val ↔ fits 0 R s.val := by
      constructor
      · intro h z hz
        exact ⟨(h z hz).1,(h z hz).2.1,(((col_spec _).mp s.property).1 z hz).2.2.1⟩
      · intro h z hz
        have := h z hz
        omega
    simp only [hf]
  · apply Finset.sum_congr rfl
    intro s _
    have hf : fits (R+1) 0 s.val ↔ fits R 0 s.val := by
      constructor
      · intro h z hz
        exact ⟨(h z hz).1,(((col_spec _).mp s.property).1 z hz).2.1,(h z hz).2.2⟩
      · intro h z hz
        have := h z hz
        omega
    simp only [hf]

theorem necessary {x : Col N R → ℝ} (h : Low x) : N ≤ R := by
  by_contra! hl
  have hs := constant h R 0 (by omega)
  have hb := constant h (R+1) 0 (by omega)
  rw [Nat.add_zero] at hs hb
  rw [(endpoints x).1,(endpoints x).2] at hb
  push_cast at hb
  linarith

theorem infeasible (hl : R < N) (x : Col N R → ℝ) :
    ∃ e : Row N R, e.val.2.card < N ∧ residual x e.val ≠ 0 := by
  by_contra! h
  exact hl.not_ge (necessary (x := x) h)

#check necessary
#check infeasible
#print axioms necessary
#print axioms infeasible
end AntExact

namespace AntExact

/-- Sum of horizontal residuals on an interval of L edges. -/
def intervalSum (x : Col N R → ℝ) (L : ℕ) :=
  ∑ l ∈ Finset.range L,
    ∑ t ∈ (free l (L-1-l)).powerset, residual x (true,t)

lemma path (x : Col N R → ℝ) (L : ℕ) :
    intervalSum x L = (L:ℝ) + (V x L 0 - V x 0 L) := by
  let W := fun l => V x l (L-l)
  have ht : intervalSum x L = ∑ l ∈ Finset.range L, (1 + (W (l+1) - W l)) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [edge]
    have := Finset.mem_range.mp hl
    dsimp [W]
    rw [show L-1-l = L-(l+1) by omega,show L-(l+1)+1 = L-l by omega]
  rw [ht,Finset.sum_add_distrib,Finset.sum_range_sub W]
  simp [W]

theorem certificate (x : Col N R → ℝ) : intervalSum x (R+1) - intervalSum x R = 1 := by
  rw [path,path,(endpoints x).1,(endpoints x).2]
  push_cast
  ring

#check certificate
#print axioms certificate
end AntExact
