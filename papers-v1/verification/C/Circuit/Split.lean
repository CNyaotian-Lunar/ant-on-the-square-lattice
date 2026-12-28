import TorusBound
import Rows
open Finset AntCycle AntBridge AntW
noncomputable section
namespace AntGlue
variable {R N L : ℕ}

theorem factor {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : ℝ) (g : (I → Bool) → ℝ) (f : (J → Bool) → ℝ) :
    avg p (fun w : I ⊕ J → Bool => g (w ∘ Sum.inl) * f (w ∘ Sum.inr)) =
    avg p g * avg p f := by
  let b := Equiv.sumArrowEquivProdArrow I J Bool
  calc
    _ = ∑ y : (I → Bool) × (J → Bool), (mass p y.1 * g y.1) * (mass p y.2 * f y.2) := by
      apply Fintype.sum_equiv b
      intro x
      have h : mass p x = mass p (x ∘ Sum.inl) * mass p (x ∘ Sum.inr) := by
        unfold mass
        rw [Fintype.prod_sum_type]
        rfl
      rw [h]
      exact mul_mul_mul_comm _ _ _ _
    _ = _ := by simp only [Fintype.sum_prod_type,avg, sum_mul,mul_sum]; rw [sum_comm]

abbrev W (R : ℕ) (d : Bool) := Site.window (box R) 0 (trans d)

theorem within (d : Bool) (u : ↥(W R d)) : u.val ∈ offsets (R+1) := by
  have h := mem_of_mem_erase (mem_of_mem_erase u.property)
  rcases mem_union.mp h with h|h
  · exact (inside (⟨u.val,mem_of_mem_erase h⟩ : Offset R)).property
  · obtain ⟨z,hz,he⟩ := mem_map.mp h
    rw [← he]
    change z + step d ∈ offsets (R+1)
    rw [add_comm z]
    exact (along d (⟨z,mem_of_mem_erase hz⟩ : Offset R)).property

def free (R : ℕ) (d : Bool) (u : ↥(W R d)) : Offset (R+1) := ⟨u.val,within d u⟩
def pick (R : ℕ) (d : Bool) := Sum.elim (ends R d) (free R d)

theorem separate (d : Bool) (i : Bool) (u : ↥(W R d)) : ends R d i ≠ free R d u := by
  intro h
  have he := (congrArg Subtype.val h).symm
  cases i
  · exact (mem_erase.mp (mem_of_mem_erase u.property)).1 he
  · change u.val = dir d + (0:Plane) at he
    rw [add_zero] at he
    apply (mem_erase.mp u.property).1
    rw [trans_zero]
    exact he

theorem pick_inj (R : ℕ) (d : Bool) : Function.Injective (pick R d) := by
  rintro (i|u) (j|v) h
  · exact congrArg Sum.inl (distinct R d h)
  · exact False.elim (separate d i v h)
  · exact False.elim (separate d j u h.symm)
  · have hv := congrArg Subtype.val (show free R d u = free R d v from h)
    exact congrArg Sum.inr (Subtype.ext hv)

def pot (p : ℝ) (a : Shape → ℝ) (x : Offset R → Bool) :=
  Site.cylinder p (box R) a (Site.extendOpen (Site.labels (offsets R)) x)

theorem pot_eq (p : ℝ) (a : Shape → ℝ) (x : Offset R → Bool) (ω : Plane → Bool)
    (h : ∀ z : Offset R, z.val ≠ 0 → x z = ω z.val) :
    pot p a x = Site.cylinder p (box R) a ω := by
  unfold pot Site.cylinder
  apply sum_congr rfl
  intro S hS
  apply congrArg (fun v : ℝ => a S * v)
  apply prod_congr rfl
  intro z hz
  obtain ⟨hne,hm⟩ := mem_erase.mp (mem_powerset.mp hS hz)
  let u : Offset R := ⟨z,hm⟩
  have ht : Site.extendOpen (Site.labels (offsets R)) x ((Site.labels (offsets R)) u) = x u :=
    (Site.labels (offsets R)).injective.extend_apply _ _ _
  exact congrArg (Site.xi p) (ht.trans (h u hne))

end AntGlue
