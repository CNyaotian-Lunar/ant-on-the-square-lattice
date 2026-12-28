import AbeLaw
open AntCycle Filter MeasureTheory
noncomputable section
namespace AntAbe
variable {p : ℝ} {n a b : ℕ}

def rectangle (a b : ℕ) : Finset Plane := Finset.Icc 0 (a:ℤ) ×ˢ Finset.Icc 0 (b:ℤ)
abbrev Rect (a b : ℕ) := ↥(rectangle a b)
theorem spec (z : Rect a b) : 0 ≤ z.val.1 ∧ z.val.1 ≤ a ∧ 0 ≤ z.val.2 ∧ z.val.2 ≤ b := by
  simpa only [rectangle,Finset.mem_product,Finset.mem_Icc,and_assoc] using z.property

def horizontal (a b : ℕ) (w : Rect a b → Bool) :=
  ∃ (t : ℕ) (r : ℕ → Rect a b), (r 0).val.1 = 0 ∧ (r t).val.1 = a ∧
    (∀ i < t, Near (r i).val (r (i+1)).val) ∧ (∀ i ≤ t, w (r i) = true)
def H (hp : 0 ≤ p) (hu : p ≤ 1) (a b : ℕ) :=
  (Q hp hu).real {w | horizontal a b (fun z => w z.val)}
def RSW (hp : 0 ≤ p) (hu : p ≤ 1) :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n →
    δ ≤ H hp hu (a*n) (b*n) ∧ H hp hu (a*n) (b*n) ≤ 1-δ

theorem H_eq (hp : 0 ≤ p) (hu : p ≤ 1) (a b : ℕ) :
    H hp hu a b = avg p (hit (horizontal a b)) := cylinder_law hp hu _ _

def put (d : Bool) (z : Rect ((if d then 2 else 1)*n) n) : AntCycle.Site n d :=
  ⟨if d then z.val else z.val.swap,by
    have h := spec z
    cases d <;> simp [panel] at h ⊢
    omega⟩

theorem put_inj (d : Bool) (n : ℕ) : Function.Injective (@put n d) := by
  intro x y h
  have e := congrArg (fun i : AntCycle.Site n d => i.val) h
  apply Subtype.ext
  cases d <;> simpa [put] using e

theorem put_cross (d : Bool) (w : AntCycle.Site n d → Bool)
    (h : horizontal ((if d then 2 else 1)*n) n (fun z => w (put d z))) :
    planarCross n d w := by
  obtain ⟨t,r,hx,hy,hn,ho⟩ := h
  refine ⟨t,fun i => put d (r i),?_,ho,?_⟩
  · intro i hi
    have e := hn i hi
    cases d <;> simp [put,Near] at e ⊢ <;> tauto
  · cases d <;> simp [put,hx] at hy ⊢ <;> omega

theorem lower (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) (d : Bool) :
    H hp hu ((if d then 2 else 1)*n) n ≤ crossProb p n d := by
  rw [H_eq,← marginal p _ (put d) (put_inj d n)]
  apply avg_mono hp hu
  intro w
  unfold hit
  by_cases h : horizontal ((if d then 2 else 1)*n) n (fun i => w (put d i))
  · rw [if_pos h,if_pos (put_cross d w h)]
  · rw [if_neg h]
    by_cases e : planarCross n d w <;> simp [e]

def turn (n : ℕ) (z : Plane) : Plane := (z.2-n,z.1+2*(n:ℤ))
def into (z : Band n) : Rect n (4*n) :=
  ⟨turn n z.val, by
    have h := z.property
    simp only [band,offsets,rectangle,turn,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
    omega⟩

theorem into_inj (n : ℕ) : Function.Injective (@into n) := by
  intro x y h
  have e := congrArg (fun i : Rect n (4*n) => i.val) h
  apply Subtype.ext
  simpa [into,turn,Prod.ext_iff,and_comm] using e

theorem turn_cross (w : Rect n (4*n) → Bool) (h : shortCross n (fun z => w (into z))) :
    horizontal n (4*n) w := by
  obtain ⟨t,r,hx,hy,hn,ho⟩ := h
  let s : ℕ → Rect n (4*n) := fun i => if h : r i ∈ band n then into ⟨r i,h⟩
    else ⟨0,by simp [rectangle]⟩
  have e (i : ℕ) (hi : i ≤ t) : (s i).val = turn n (r i) ∧ w (s i) = true := by
    obtain ⟨h,h'⟩ := ho i hi
    simp only [s,dif_pos h,h',and_true]
    rfl
  refine ⟨t,s,?_,?_,?_,fun i hi => (e i hi).2⟩
  · rw [(e 0 (by omega)).1]
    simp [turn,hx]
  · rw [(e t le_rfl).1]
    simp [turn,hy]; ring
  · intro i hi
    rw [(e i hi.le).1,(e (i+1) hi).1]
    have hh := hn i hi
    simp only [Near,turn] at hh ⊢
    omega

theorem upper (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) :
    avg p (hit (shortCross n)) ≤ H hp hu n (4*n) := by
  rw [H_eq,← marginal p (hit (shortCross n)) into (into_inj n)]
  apply avg_mono hp hu
  intro w
  unfold hit
  split
  · rename_i h
    rw [if_pos (turn_cross w h)]
  · split <;> norm_num
end AntAbe
#print axioms AntAbe.lower
#print axioms AntAbe.upper
