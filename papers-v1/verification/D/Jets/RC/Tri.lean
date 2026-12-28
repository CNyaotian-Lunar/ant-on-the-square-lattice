import Connect
noncomputable section
namespace Tri
open MvPolynomial

variable {R S T I : Type*} [CommRing R] [CommRing S] [Field T]
variable (f : R →+* S) (k : R →+* T)

inductive Lower (x : ℕ → S) (a : ℕ) : S → Prop
  | zero : Lower x a 0
  | var (j : ℕ) (hj : j < a) : Lower x a (x j)
  | add {u v} : Lower x a u → Lower x a v → Lower x a (u+v)
  | scale (c : R) {u} : Lower x a u → Lower x a (f c * u)

structure Closed (P : S → T → Prop) : Prop where
  const (r : R) : P (f r) (k r)
  add {a b c d} : P a b → P c d → P (a+c) (b+d)
  mul {a b c d} : P a b → P c d → P (a*c) (b*d)
  divide {r : R} (hr : r ≠ 0) {a b} : P (f r*a) (k r*b) → P a b

variable {f} {x y : ℕ → S} {a : ℕ} {w : S}

lemma Lower.lift (h : Lower f x a w) (z : ℕ → T) :
    ∃ t : T, ∀ P : S → T → Prop, Closed f k P →
      (∀ j < a, P (x j) (z j)) → P w t := by
  induction h with
  | zero =>
    refine ⟨0, fun P hp _ => ?_⟩
    simpa only [map_zero] using hp.const 0
  | var j hj => exact ⟨z j, fun _ _ h => h j hj⟩
  | add _ _ hu hv =>
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := hv
    exact ⟨u+v,fun P hp h => hp.add (hu P hp h) (hv P hp h)⟩
  | scale c _ hu =>
    obtain ⟨u,hu⟩ := hu
    exact ⟨k c*u,fun P hp h => hp.mul (hp.const c) (hu P hp h)⟩

def Triangular (f : R →+* S) (x y : ℕ → S) :=
  ∀ a, ∃ (b c : R) (w : S), b ≠ 0 ∧ c ≠ 0 ∧ Lower f x a w ∧ f b * y a = f c * x a + w

lemma solve (hk : Function.Injective k) (tri : Triangular f x y) (target : ℕ → T) (N : ℕ) :
    ∃ z : ℕ → T, ∀ a < N, ∀ P : S → T → Prop, Closed f k P →
      (∀ j ≤ a, P (x j) (z j)) → P (y a) (target a) := by
  induction N with
  | zero => exact ⟨fun _ => 0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨b,c,w,hb,hc,low,eq⟩ := tri N
    obtain ⟨t,ht⟩ := low.lift k z
    let r := (k b * target N - t) / k c
    have e : k b * target N = k c * r + t := by
      unfold r
      rw [mul_div_cancel₀ _ ((map_ne_zero_iff k hk).mpr hc),sub_add_cancel]
    refine ⟨fun j => if j=N then r else z j,?_⟩
    intro a ha P hp hu
    by_cases h : a = N
    · subst a
      apply hp.divide hb
      rw [eq,e]
      apply hp.add (hp.mul (hp.const c) (by simpa using hu N le_rfl))
      apply ht P hp
      exact fun j hj => by simpa [hj.ne] using hu j hj.le
    · apply hz a (by omega) P hp
      intro j hj
      simpa [show j ≠ N by omega] using hu j hj

variable (f) (u : I → S) (v : I → T)
def Pair (s : S) (t : T) :=
  ∃ (p : MvPolynomial I R) (d : R), d ≠ 0 ∧ eval₂Hom f u p = f d * s ∧ eval₂Hom k v p = k d * t

variable [IsDomain R]

lemma paired : Closed f k (Pair f k u v) := by
  constructor
  · intro r
    exact ⟨C r,1,one_ne_zero,by simp,by simp⟩
  · rintro a b c d ⟨p,e,he,ea,eb⟩ ⟨q,l,hl,ec,ed⟩
    refine ⟨C l*p+C e*q,e*l,mul_ne_zero he hl,?_,?_⟩
    · rw [map_add,map_mul,map_mul,eval₂Hom_C,eval₂Hom_C,ea,ec,map_mul]; ring
    · rw [map_add,map_mul,map_mul,eval₂Hom_C,eval₂Hom_C,eb,ed,map_mul]; ring
  · rintro a b c d ⟨p,e,he,ea,eb⟩ ⟨q,l,hl,ec,ed⟩
    refine ⟨p*q,e*l,mul_ne_zero he hl,?_,?_⟩
    · rw [map_mul,ea,ec,map_mul]; ring
    · rw [map_mul,eb,ed,map_mul]; ring
  · rintro r hr a b ⟨p,d,hd,ha,hb⟩
    exact ⟨p,d*r,mul_ne_zero hd hr,by rw [ha,map_mul,mul_assoc],by rw [hb,map_mul,mul_assoc]⟩

lemma paired_var (i : I) : Pair f k u v (u i) (v i) :=
  ⟨X i,1,one_ne_zero,by simp,by simp⟩

lemma transport (hk : Function.Injective k)
    (hi : ∀ q : MvPolynomial I R, eval₂Hom f u q = 0 → q = 0)
    (w : I → S) (z : I → T) (h : ∀ i, Pair f k u v (w i) (z i))
    (p : MvPolynomial I R) (he : eval₂Hom f w p = 0) : eval₂Hom k z p = 0 := by
  have hp : Pair f k u v (eval₂Hom f w p) (eval₂Hom k z p) := by
    clear he
    induction p using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C,eval₂Hom_C]; exact (paired f k u v).const _
    | add p q ip iq => rw [map_add,map_add]; exact (paired f k u v).add ip iq
    | mul_X p j ip =>
      rw [map_mul,map_mul,eval₂Hom_X',eval₂Hom_X']
      exact (paired f k u v).mul ip (h j)
  obtain ⟨q,d,hd,hq,eq⟩ := hp
  rw [he,mul_zero] at hq
  rw [hi q hq,map_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left ((map_ne_zero_iff k hk).mpr hd)

variable {β γ : Type*}

omit [IsDomain R] in
lemma independent_target (j : MvPolynomial I R →+* T) (hj : Function.Injective j)
    (p : MvPolynomial I R) (h : eval₂Hom (j.comp C) (fun i => j (X i)) p = 0) :
    p = 0 := by
  have e : eval₂Hom (j.comp C) (fun i => j (X i)) p = j p := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add,hp,hq,map_add]
    | mul_X p i hp => rw [map_mul,hp,eval₂Hom_X',map_mul]
  exact hj (by rw [← e,h,map_zero])

theorem change_jets (N : ℕ) (x y : β → γ → ℕ → S)
    (tri : ∀ i j, Triangular f (x i j) (y i j))
    (hi : ∀ p : MvPolynomial (β × γ × Fin N) R,
      eval₂Hom f (fun t => x t.1 t.2.1 t.2.2.val) p = 0 → p = 0)
    (p : MvPolynomial (β × γ × Fin N) R)
    (he : eval₂Hom f (fun t => y t.1 t.2.1 t.2.2.val) p = 0) :
    p = 0 := by
  classical
  let B := MvPolynomial (β × γ × Fin N) R
  let j := algebraMap B (FractionRing B)
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let t := j.comp (C (σ := β × γ × Fin N))
  have ht : Function.Injective t := hj.comp (C_injective _ _)
  let goal := fun (b : β) (i : γ) (a : ℕ) =>
    if h : a < N then j (X (b,i,⟨a,h⟩)) else 0
  choose z hz using fun (b : β) (i : γ) => solve t ht (tri b i) (goal b i) N
  let old := fun a : β × γ × Fin N => x a.1 a.2.1 a.2.2.val
  let new := fun a : β × γ × Fin N => z a.1 a.2.1 a.2.2.val
  apply independent_target j hj
  refine transport f t old new ht hi _ _ ?_ p he
  rintro ⟨b,i,a⟩
  have hz' := hz b i a.val a.isLt (Pair f t old new) (paired f t old new)
    (fun l hl => paired_var f t old new (b,i,⟨l,lt_of_le_of_lt hl a.isLt⟩))
  simpa only [goal,dif_pos a.isLt] using hz'

end Tri
#print axioms Tri.change_jets

