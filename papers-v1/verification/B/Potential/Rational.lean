import Low
import Mathlib.Algebra.Module.Rat
open Matrix
noncomputable section
namespace AntMin
scoped instance : Module ℚ ℝ := Module.compHom ℝ (Rat.castHom ℝ)
abbrev L := ℝ →ₗ[ℚ] ℚ
lemma test {r : ℝ} (hr : r ≠ 0) : ∃ l : L, l r = 1 := by
  let f := LinearMap.toSpanSingleton ℚ ℝ r
  have h : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    change q • r = 0 at hq
    exact (smul_eq_zero.mp hq).resolve_right hr
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective f h
  refine ⟨l,?_⟩
  have he : l ((1:ℚ) • r) = 1 := LinearMap.congr_fun hl 1
  simpa using he

lemma separate {r : ℝ} (h : ∀ l : L, l 1 = 1 → l r = 0) : r = 0 := by
  obtain ⟨l,hl⟩ := test one_ne_zero
  by_contra hn
  obtain ⟨k,hk⟩ := test hn
  have he := h (k + (1-k 1) • l) (by simp [hl])
  simp [hk,h l hl] at he

lemma mapQ (l : L) (hl : l 1 = 1) (q : ℚ) : l (q:ℝ) = q := by
  have h := l.map_smul q (1:ℝ)
  simpa [Rat.smul_def,hl] using h

lemma mapProd (l : L) (q : ℚ) (r : ℝ) : l (q*r) = q * l r := by
  simpa [Rat.smul_def] using l.map_smul q r

variable {I : Type} [Fintype I]
lemma project (S : Submodule ℚ (I → ℚ)) (a : I → ℚ) :
    ∃ u : I → ℚ, u ∈ S ∧ ∀ v ∈ S, v ⬝ᵥ (a+u) = 0 := by
  let B := Module.finBasis ℚ S
  let A : Matrix I (Fin (Module.finrank ℚ S)) ℚ := Matrix.of fun i j => (B j).val i
  obtain ⟨x,hx⟩ := AntLS.normal A (fun _ => 1) (-a) (fun _ => zero_lt_one)
  let y : S := ∑ j, x j • B j
  have he : y.val = A *ᵥ x := by
    unfold y
    rw [Submodule.coe_sum]
    funext i
    rw [Finset.sum_apply]
    simp [A,mulVec,dotProduct,mul_comm]
  refine ⟨y.val,y.property,?_⟩
  intro v hv
  have hh (j) : (B j).val ⬝ᵥ (a+y.val) = 0 := by
    have e := congrFun hx j
    rw [he]
    simpa [A,mulVec,dotProduct,sub_neg_eq_add,add_comm] using e
  have hv' : v = ∑ j, (B.repr ⟨v,hv⟩) j • (B j).val := by
    have hh' := congrArg Subtype.val (B.sum_repr ⟨v,hv⟩)
    rw [Submodule.coe_sum] at hh'
    exact hh'.symm
  rw [hv',sum_dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  rw [smul_dotProduct,hh,smul_zero]
def liftQ (a : I → ℚ) : I → ℝ := fun i => a i
def projQ (l : L) (x : I → ℝ) : I → ℚ := fun i => l (x i)
def mix (q : ℚ) (x y z : I → ℝ) : I → ℝ := fun i => x i + (q:ℝ) * (y i - z i)
def ss (x : I → ℝ) := ∑ i, x i ^ 2

theorem rational (Y : Set (I → ℝ)) (hne : Y.Nonempty)
    (hp : ∀ x ∈ Y, ∀ l : L, l 1 = 1 → liftQ (projQ l x) ∈ Y)
    (hm : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, ∀ q, mix q x y z ∈ Y) :
    ∃ a : I → ℚ, liftQ a ∈ Y ∧ ∀ y ∈ Y, ss (liftQ a) ≤ ss y := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨k,hk⟩ := test one_ne_zero
  let a := projQ k x
  have ha : liftQ a ∈ Y := hp x hx k hk
  let S : Submodule ℚ (I → ℚ) := {
    carrier := {u | liftQ (a + u) ∈ Y}
    zero_mem' := by simpa using ha
    add_mem' := by
      intro u v hu hv
      change liftQ (a+(u+v)) ∈ Y
      have e : liftQ (a+(u+v)) = mix 1 (liftQ (a+u)) (liftQ (a+v)) (liftQ a) := by
        funext i; simp [liftQ,mix]; ring
      rw [e]
      exact hm _ hu _ hv _ ha 1
    smul_mem' := by
      intro q u hu
      change liftQ (a+q • u) ∈ Y
      have e : liftQ (a+q • u) = mix q (liftQ a) (liftQ (a+u)) (liftQ a) := by
        funext i; simp [liftQ,mix]
      rw [e]
      exact hm _ ha _ hu _ ha q
  }
  obtain ⟨u,hu,ho⟩ := project S a
  let b := a+u
  refine ⟨b,hu,?_⟩
  intro y hy
  have hc : (∑ i, (b i:ℝ) * (y i - b i)) = 0 := by
    apply separate
    intro l hl
    have hv : projQ l y - b ∈ S := by
      have hw : projQ l y - a ∈ S := by
        change liftQ (a + (projQ l y - a)) ∈ Y
        rw [add_sub_cancel]
        exact hp y hy l hl
      rw [show projQ l y - b = projQ l y - a - u by unfold b; abel]
      exact S.sub_mem hw hu
    have he := ho _ hv
    rw [map_sum]
    simp only [mapProd,map_sub,mapQ l hl]
    simpa only [dotProduct,Pi.sub_apply,projQ,b,mul_comm] using he
  have ht : ss y = ss (liftQ b) + 2*(∑ i, (b i:ℝ) * (y i - b i)) +
      ∑ i, (y i - b i)^2 := by
    rw [ss,ss,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold liftQ
    ring
  rw [ht,hc,mul_zero,add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
#print axioms rational
end AntMin
namespace AntMin
variable {I X : Type} [Fintype I]
theorem attain (P : X → Prop) (f : X → I → ℝ) (T : Set ℝ) (Q : X → Prop)
    (ht : ∀ r, r ∈ T ↔ ∃ x, P x ∧ ss (f x) = r) (hne : T.Nonempty)
    (hp : ∀ x, P x → ∀ l : L, l 1 = 1 → ∃ z, P z ∧ Q z ∧ f z = liftQ (projQ l (f x)))
    (hm : ∀ x, P x → ∀ y, P y → ∀ z, P z → ∀ q, ∃ w, P w ∧ f w = mix q (f x) (f y) (f z)) :
    ∃ (x : X) (q : ℚ), P x ∧ Q x ∧ ss (f x) = (q:ℝ) ∧ sInf T = (q:ℝ) := by
  let Y : Set (I → ℝ) := {v | ∃ x, P x ∧ f x = v}
  have hy : Y.Nonempty := by
    obtain ⟨r,hr⟩ := hne
    obtain ⟨x,hx,_⟩ := (ht r).mp hr
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨a,⟨x,hx,he⟩,hmin⟩ := rational Y hy (by
    rintro _ ⟨x,hx,rfl⟩ l hl
    obtain ⟨z,hz,_,h⟩ := hp x hx l hl
    exact ⟨z,hz,h⟩) (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ q
    exact hm x hx y hy z hz q)
  obtain ⟨l,hl⟩ := test one_ne_zero
  obtain ⟨z,hz,hq,hf⟩ := hp x hx l hl
  rw [he,show projQ l (liftQ a) = a from funext fun i => mapQ l hl (a i)] at hf
  have hv : ss (liftQ a) = ((∑ i, a i ^ 2 : ℚ):ℝ) := by simp [ss,liftQ,Rat.cast_sum]
  refine ⟨z,∑ i, a i ^ 2,hz,hq,?_,?_⟩
  · rw [hf,hv]
  rw [← hv]
  apply IsLeast.csInf_eq
  refine ⟨(ht _).mpr ⟨z,hz,by rw [hf]⟩,?_⟩
  intro r hr
  obtain ⟨w,hw,rfl⟩ := (ht r).mp hr
  exact hmin _ ⟨w,hw,rfl⟩
#print axioms attain
end AntMin
