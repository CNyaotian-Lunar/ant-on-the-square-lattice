import TorusEnergy
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
namespace AntCycle
abbrev Plane := ℤ × ℤ
variable {L : ℕ}
def proj (L : ℕ) (z : Plane) : V L := (z.1,z.2)
def dir (d : Bool) : Plane := if d then (1,0) else (0,1)
theorem proj_add (L : ℕ) (z y : Plane) : proj L (z+y) = proj L z + proj L y := by
  ext <;> simp [proj]
theorem proj_dir (L : ℕ) (z : Plane) (d : Bool) :
    proj L (z+dir d) = tip (proj L z,d) := by
  rw [proj_add]
  cases d <;> simp [tip,dir,proj,unitStep]
theorem period (L : ℕ) (z : Plane) : proj L (z + ((L:ℤ),0)) = proj L z := by
  rw [proj_add]
  simp [proj]

inductive Path (w : V L → Bool) : Plane → Plane → Prop
  | stay (x : Plane) (hx : w (proj L x) = true) : Path w x x
  | plus (x y : Plane) (d : Bool) (hx : w (proj L x) = true)
      (hy : w (proj L (x+dir d)) = true) (h : Path w (x+dir d) y) : Path w x y
  | minus (x y : Plane) (d : Bool) (hx : w (proj L x) = true)
      (hy : w (proj L (x+dir d)) = true) (h : Path w x y) : Path w (x+dir d) y

variable {w : V L → Bool} {x y : Plane}
theorem project_path (h : Path w x y) :
    ∃ l, Walk w (proj L x) l (proj L y) ∧ shift l = y.1-x.1 := by
  induction h with
  | stay x hx => exact ⟨[],rfl, by simp [shift]⟩
  | plus x y d hx hy h ih =>
    obtain ⟨l,hw,hs⟩ := ih
    rw [proj_dir] at hy hw
    refine ⟨((proj L x,d),true)::l, ⟨rfl, ⟨hx,hy⟩,hw⟩,?_⟩
    unfold shift at hs
    cases d <;> simp [shift,dx,hs,dir]; omega
  | minus x y d hx hy h ih =>
    obtain ⟨l,hw,hs⟩ := ih
    rw [proj_dir] at hy ⊢
    refine ⟨((proj L x,d),false)::l, ⟨rfl, ⟨hx,hy⟩,hw⟩,?_⟩
    unfold shift at hs
    cases d <;> simp [shift,dx,hs,dir]; omega

def Connect (w : V L → Bool) := ∃ x, Path w x (x+((L:ℤ),0))

theorem winding [NeZero L] (h : Connect w) : Winding w := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨l,hw,hs⟩ := project_path hx
  rw [period] at hw
  exact ⟨_,l,hw,by rw [hs]; simp [NeZero.ne L]⟩

def offsets (R : ℕ) : Finset Plane :=
  let a := Finset.Icc (-(R : ℤ)) (R : ℤ)
  a ×ˢ a
abbrev Offset (R : ℕ) := ↥(offsets R)
variable {R : ℕ}
theorem offset_le (u : Offset R) :
    -(R:ℤ) ≤ u.val.1 ∧ u.val.1 ≤ R ∧ -(R:ℤ) ≤ u.val.2 ∧ u.val.2 ≤ R := by
  simpa only [offsets,Finset.mem_product,Finset.mem_Icc,and_assoc] using u.property

theorem injective_pair (hl : 2*R+2 < L) (v : V L) :
    Function.Injective (fun u : Offset (R+1) => v + proj L u.val) := by
  have no_wrap (a b : ℤ)
      (ha : -((R:ℤ)+1) ≤ a) (ha' : a ≤ R+1)
      (hb : -((R:ℤ)+1) ≤ b) (hb' : b ≤ R+1)
      (he : (a : ZMod L) = (b : ZMod L)) : a = b := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  intro u t h
  have e := add_left_cancel h
  obtain ⟨a,b,c,d⟩ := offset_le u
  obtain ⟨i,j,k,l⟩ := offset_le t
  simp only [Nat.cast_add,Nat.cast_one] at a b c d i j k l
  exact Subtype.ext (Prod.ext (no_wrap _ _ a b i j (congrArg Prod.fst e))
    (no_wrap _ _ c d k l (congrArg Prod.snd e)))

def localPot (F : (Offset R → Bool) → ℝ) (w : V L → Bool) (v : V L) : ℝ :=
  F (fun z => w (v + proj L z.val))

theorem periodicPot (F : (Offset R → Bool) → ℝ) (x : Plane) (w : V L → Bool) :
    localPot F w (proj L (x+((L:ℤ),0))) = localPot F w (proj L x) := by rw [period]

theorem local_bound [NeZero L] (F : (Offset R → Bool) → ℝ) (h : Connect w) :
    1 ≤ total w (localPot F w) := winding_bound (winding h) _
end AntCycle
#print axioms AntCycle.local_bound
#print axioms AntCycle.injective_pair
