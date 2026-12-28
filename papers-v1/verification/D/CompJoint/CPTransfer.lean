import CPCompare
noncomputable section
namespace AntPole.Comp
open MvPolynomial
variable {R L B I : Type*} [Field R] [Field L] [Field B]
variable (f : R →+* L) (g : B →+* LS R)
abbrev together := joinField scalar ((base f).comp g)

lemma evaluate (x : I → LS R) (q : MvPolynomial I B) :
    eval (base f ∘ x) (MvPolynomial.map ((base f).comp g) q) = base f (eval₂Hom g x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C,eval_C,eval₂Hom_C];rfl
  | add _ _ hu hv => rw [map_add,map_add,hu,hv,map_add,map_add]
  | mul_X _ i hu => rw [map_mul,map_mul,hu,MvPolynomial.map_X,eval_X,map_mul,eval₂Hom_X',map_mul];rfl


lemma recover {T : Type*} [Field T] (c : L →+* T) (b : B →+* T) (z : I → T)
    (elim : ∀ (J : Type) (a : J → L) (s : Finset J) (q : J → MvPolynomial I B),
      eval z (∑ i ∈ s, C (c (a i)) * MvPolynomial.map b (q i)) = 0 →
      ∑ i ∈ s, C (c (a i)) * MvPolynomial.map b (q i) = 0)
    (p : MvPolynomial I ↥(joinField c b))
    (hp : eval₂Hom (joinField c b).subtype z p = 0) : p = 0 := by
  let e := (joinField c b).subtype
  obtain ⟨d,hd,_,J,s,a,q,eq⟩ := polynomial c b p
  have zero := elim J a s q (by
    rw [← eq,map_mul,← eval₂_eq_eval_map]
    exact mul_eq_zero_of_right _ hp)
  rw [← eq] at zero
  have he := (mul_eq_zero.mp zero).resolve_left ((map_ne_zero_iff C (C_injective I T)).mpr hd)
  exact MvPolynomial.map_injective e e.injective (he.trans (map_zero _).symm)

set_option maxHeartbeats 850000
lemma pullCoeff (incl : ∀ r, ∃ a, g a = scalar r)
    (x : I → LS R) (ind : ∀ q, eval₂Hom g x q = 0 → q = 0)
    {J : Type} (a : J → L) (t : Finset J) (u : J → MvPolynomial I B)
    (he : eval (base f ∘ x) (∑ i ∈ t, C (scalar (a i)) * MvPolynomial.map ((base f).comp g) (u i)) = 0)
    (i : J) (hi : i ∈ t) (hn : u i ≠ 0) :
    ∃ w : J → B, w i ≠ 0 ∧ ∑ k ∈ t, scalar (a k)*((base f).comp g) (w k) = 0 := by
    simp only [map_sum,map_mul,eval_C,evaluate] at he
    obtain ⟨r,hr,rel⟩ := coefficient f t a (fun j => eval₂Hom g x (u j)) he i hi
      (fun hz => hn (ind _ hz))
    let w := fun k => Classical.choose (incl (r k))
    have hw (k) : g (w k) = scalar (r k) := Classical.choose_spec (incl (r k))
    refine ⟨w,fun e0 => hr ((scalar (R:=R)).injective (by rw [← hw,e0,map_zero,map_zero])),?_⟩
    simp only [RingHom.comp_apply,hw,base_scalar,← map_mul,← map_sum,rel,map_zero]
theorem transfer (incl : ∀ r, ∃ a, g a = scalar r)
    (x : I → LS R) (ind : ∀ q, eval₂Hom g x q = 0 → q = 0)
    (p : MvPolynomial I ↥(together f g))
    (hp : eval₂Hom (together f g).subtype (base f ∘ x) p = 0) : p = 0 := by
  apply recover (scalar (R:=L)) ((base f).comp g) (base f ∘ x)
  · intro J a
    apply eliminate (scalar (R:=L)) ((base f).comp g) (base f ∘ x) a
    exact pullCoeff f g incl x ind a
  · exact hp
end AntPole.Comp
#print axioms AntPole.Comp.transfer
