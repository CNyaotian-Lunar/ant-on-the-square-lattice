import CoupleDelta
open AntCycle AntTrial Classical Finset Axis
noncomputable section
namespace Fuse
def wrap (t z : Plane) : Plane := (z.1 % t.1, z.2 - z.1 / t.1 * t.2)
theorem periodic (t z : Plane) (ht : 0 < t.1) : wrap t (z+t) = wrap t z := by
  simp only [wrap,Prod.fst_add,Prod.snd_add,Int.add_emod_right,Int.add_ediv_of_dvd_right
    (dvd_refl t.1),Int.ediv_self ht.ne']
  congr 1
  ring
theorem wrap_id (t z : Plane) (h : 0 ≤ z.1) (g : z.1 < t.1) : wrap t z = z := by
  simp [wrap,Int.emod_eq_of_lt h g,Int.ediv_eq_zero_of_lt h g]
theorem wrap_inj (t z y : Plane) (ht : 0 < t.1) (h₁ : z.1-y.1 < t.1) (h₂ : y.1-z.1 < t.1)
    (e : wrap t z = wrap t y) : z = y := by
  simp only [wrap,Prod.mk.injEq] at e
  have h := Int.emod_add_mul_ediv z.1 t.1
  have g := Int.emod_add_mul_ediv y.1 t.1
  have eq : z.1 / t.1 = y.1 / t.1 := by
    rcases lt_trichotomy (z.1 / t.1) (y.1 / t.1) with l|l|l
    · have k := mul_le_mul_of_nonneg_left (show z.1/t.1+1 ≤ y.1/t.1 by omega) ht.le
      rw [mul_add,mul_one] at k; omega
    · exact l
    · have k := mul_le_mul_of_nonneg_left (show y.1/t.1+1 ≤ z.1/t.1 by omega) ht.le
      rw [mul_add,mul_one] at k; omega
  rw [eq] at h
  rw [eq] at e
  exact Prod.ext (by omega) (by omega)
variable (S : Finset Plane) (t : Plane) (x : ↥S → Bool)
def world : Field := fun z => if h : wrap t z ∈ S then some (x ⟨wrap t z,h⟩) else none
theorem world_per (ht : 0 < t.1) (z : Plane) : world S t x (z+t) = world S t x z := by
  simp only [world,periodic t z ht]
def index {r : ℕ} (u : Plane) (k n : ℕ) (z : Offset r) : ↥S ⊕ Offset r :=
  if h : visible k n z.val ∧ wrap t (u+z.val) ∈ S then Sum.inl ⟨_,h.2⟩ else Sum.inr z
theorem index_inj {r : ℕ} (u : Plane) (k n : ℕ) (ht : (n:ℤ) < t.1) :
    Function.Injective (index S t u k n (r:=r)) := by
  intro a b e
  unfold index at e
  split_ifs at e with h g g
  · have hh := congrArg Subtype.val (Sum.inl.inj e)
    apply Subtype.ext
    apply add_left_cancel (a:=u)
    apply wrap_inj t _ _ (by omega) _ _ hh
    all_goals
      simp only [visible,Prod.fst_add] at h g ⊢
      omega
  · exact Sum.inr.inj e
theorem patch_eq {r : ℕ} (u : Plane) (k n : ℕ) (y : Config r) :
    patch (world S t x) u k n y = fun z => Sum.elim x y (index S t u k n z) := by
  funext z
  by_cases h : visible k n z.val <;> by_cases e : wrap t (u+z.val) ∈ S <;>
    simp [patch,world,h,e,index]
end Fuse
#print axioms Fuse.index_inj

