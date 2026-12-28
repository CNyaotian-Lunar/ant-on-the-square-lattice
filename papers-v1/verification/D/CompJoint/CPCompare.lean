import CPEliminate
noncomputable section
namespace AntPole.Comp
open PowerSeries
variable {R L : Type*} [Field R] [Field L] {J : Type}
abbrev LS (R : Type*) [Field R] := FractionRing (PowerSeries R)
abbrev push : PowerSeries R →+* LS R := algebraMap _ _
def scalar : R →+* LS R := push.comp C
variable (f : R →+* L)
def base : LS R →+* LS L := JetField.lift (PowerSeries.map f) (PowerSeries.map_injective _ f.injective)
lemma base_push (u : PowerSeries R) : base f (push u) = push (PowerSeries.map f u) := by
  unfold base JetField.lift push
  rw [IsFractionRing.lift_algebraMap]
  rfl
lemma base_scalar (r : R) : base f (scalar r) = scalar (f r) := by
  rw [scalar,RingHom.comp_apply,base_push,map_C]
  rfl

lemma common (s : Finset J) (v : J → LS R) :
    ∃ d : PowerSeries R, d ≠ 0 ∧ ∃ u : J → PowerSeries R, ∀ i ∈ s, v i * push d = push (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun _ => 0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,hd,u,hu⟩ := ih
    obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective (A := PowerSeries R) (v i)
    have hn := mem_nonZeroDivisors_iff_ne_zero.mp hq
    have eq : v i * push q = push p :=
      ((div_eq_iff ((map_ne_zero_iff push (IsFractionRing.injective _ _)).mpr hn)).mp he).symm
    refine ⟨d*q,mul_ne_zero hd hn,fun j => if i = j then p*d else u j*q,?_⟩
    intro j hj
    dsimp only
    rcases Finset.mem_insert.mp hj with rfl|hs
    · rw [if_pos rfl,mul_comm d,map_mul,← mul_assoc,eq,map_mul]
    · rw [if_neg (show i ≠ j by rintro rfl;exact hi hs),map_mul,← mul_assoc,hu j hs,map_mul]

theorem coefficient (s : Finset J) (a : J → L) (v : J → LS R)
    (h : ∑ i ∈ s, scalar (a i)*base f (v i) = 0)
    (i : J) (hi : i ∈ s) (hne : v i ≠ 0) :
    ∃ r : J → R, r i ≠ 0 ∧ ∑ k ∈ s, a k*f (r k) = 0 := by
  obtain ⟨d,hd,u,hu⟩ := common s v
  have hn : u i ≠ 0 := by
    intro hz
    have e := hu i hi
    rw [hz,map_zero] at e
    exact mul_ne_zero hne ((map_ne_zero_iff push (IsFractionRing.injective _ _)).mpr hd) e
  obtain ⟨n,nh⟩ : ∃ n, coeff n (u i) ≠ 0 := by
    by_contra! hh
    exact hn (by ext k; rw [hh,map_zero])
  have he : ∑ k ∈ s, C (a k)*PowerSeries.map f (u k) = 0 := by
    apply IsFractionRing.injective (PowerSeries L) (LS L)
    change push _ = push (0 : PowerSeries L)
    rw [map_zero,map_sum]
    apply Eq.trans _ (show (∑ i ∈ s, scalar (a i)*base f (v i))*base f (push d) = 0 by rw [h,zero_mul])
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_mul,mul_assoc,← map_mul (base f),hu k hk,base_push]
    rfl
  refine ⟨fun j => coeff n (u j),nh,?_⟩
  simpa only [map_sum,coeff_C_mul,coeff_map,map_zero] using congrArg (coeff n) he
end AntPole.Comp
#print axioms AntPole.Comp.coefficient
