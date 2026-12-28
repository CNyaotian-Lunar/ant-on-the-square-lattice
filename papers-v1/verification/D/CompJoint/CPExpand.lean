import JetsLaurent
noncomputable section
namespace AntPole.Comp
open MvPolynomial
variable {L B T I : Type*} [Field L] [Field B] [Field T]
variable (c : L →+* T) (b : B →+* T)
def Expanded (p : MvPolynomial I T) :=
  ∃ (J : Type) (s : Finset J) (a : J → L) (q : J → MvPolynomial I B),
    p = ∑ i ∈ s, C (c (a i)) * MvPolynomial.map b (q i)
namespace Expanded
variable {c b} {p q : MvPolynomial I T}
lemma single (a : L) (u : MvPolynomial I B) :
    Expanded c b (C (c a) * MvPolynomial.map b u) :=
  ⟨Unit,{()},fun _ => a,fun _ => u,by simp⟩
lemma left (a : L) : Expanded c b (C (c a) : MvPolynomial I T) := by
  simpa using (single (c:=c) (b:=b) a (1 : MvPolynomial I B))
lemma right (u : MvPolynomial I B) : Expanded c b (MvPolynomial.map b u) := by
  simpa using (single (c:=c) (b:=b) 1 u)
lemma add (hp : Expanded c b p) (hq : Expanded c b q) : Expanded c b (p+q) := by
  obtain ⟨J,s,a,u,rfl⟩ := hp
  obtain ⟨H,t,d,v,rfl⟩ := hq
  refine ⟨J ⊕ H,s.disjSum t,Sum.elim a d,Sum.elim u v,?_⟩
  rw [Finset.sum_disjSum]
  rfl
lemma mul (hp : Expanded c b p) (hq : Expanded c b q) : Expanded c b (p*q) := by
  obtain ⟨J,s,a,u,rfl⟩ := hp
  obtain ⟨H,t,d,v,rfl⟩ := hq
  refine ⟨J × H,s ×ˢ t,fun k => a k.1*d k.2,fun k => u k.1*v k.2,?_⟩
  rw [Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul]
  ring
lemma neg (hp : Expanded c b p) : Expanded c b (-p) := by
  simpa using (left (c:=c) (b:=b) (-1)).mul hp
end Expanded

def joinField : Subfield T := Subfield.closure (Set.range c ∪ Set.range b)

variable (I) in
def Clear (p : MvPolynomial I T) :=
  ∃ d : T, d ≠ 0 ∧ Expanded c b (C d : MvPolynomial I T) ∧ Expanded c b (C d*p)
namespace Clear
variable {c b} {p q : MvPolynomial I T}
lemma of_exp (hp : Expanded c b p) : Clear I c b p :=
  ⟨1,one_ne_zero,by simpa using (Expanded.left (I:=I) (c:=c) (b:=b) 1),by simpa⟩
lemma add (hp : Clear I c b p) (hq : Clear I c b q) : Clear I c b (p+q) := by
  obtain ⟨d,hd,hD,hp⟩ := hp
  obtain ⟨e,he,hE,hq⟩ := hq
  refine ⟨d*e,mul_ne_zero hd he,by rw [map_mul];exact hD.mul hE,?_⟩
  rw [map_mul,show C d * C e * (p+q) = C e * (C d*p) + C d * (C e*q) by ring]
  exact (hE.mul hp).add (hD.mul hq)
lemma mul (hp : Clear I c b p) (hq : Clear I c b q) : Clear I c b (p*q) := by
  obtain ⟨d,hd,hD,hp⟩ := hp
  obtain ⟨e,he,hE,hq⟩ := hq
  refine ⟨d*e,mul_ne_zero hd he,by rw [map_mul];exact hD.mul hE,?_⟩
  rw [map_mul,mul_mul_mul_comm]
  exact hp.mul hq
lemma neg (hp : Clear I c b p) : Clear I c b (-p) := by
  obtain ⟨d,hd,hD,hp⟩ := hp
  exact ⟨d,hd,hD,by rw [mul_neg];exact hp.neg⟩
lemma inv {x : T} (hp : Clear I c b (C x)) : Clear I c b (C x⁻¹) := by
  by_cases h : x = 0
  · rw [h,inv_zero,← h]
    exact hp
  obtain ⟨d,hd,hD,hp⟩ := hp
  refine ⟨d*x,mul_ne_zero hd h,by rw [map_mul];exact hp,?_⟩
  rw [← map_mul,mul_inv_cancel_right₀ h]
  exact hD
end Clear
theorem polynomial (p : MvPolynomial I ↥(joinField c b)) :
    Clear I c b (MvPolynomial.map (joinField c b).subtype p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C]
    change Clear I c b (C a.val)
    obtain ⟨a,ha⟩ := a
    change Clear I c b (C a)
    unfold joinField at ha
    induction ha using Subfield.closure_induction with
    | mem x hx =>
      rcases hx with (⟨l,rfl⟩|⟨r,rfl⟩)
      · exact Clear.of_exp (Expanded.left _)
      · apply Clear.of_exp
        simpa using (Expanded.right (b:=b) (c:=c) (C r : MvPolynomial I B))
    | one => exact Clear.of_exp (by simpa using (Expanded.left (I:=I) (c:=c) (b:=b) 1))
    | add _ _ _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact hx.mul hy
    | neg _ _ hx => rw [map_neg]; exact hx.neg
    | inv _ _ hx => exact hx.inv
  | add _ _ hp hq => rw [map_add];exact hp.add hq
  | mul_X _ i hp =>
    rw [map_mul,MvPolynomial.map_X]
    apply hp.mul
    apply Clear.of_exp
    simpa using (Expanded.right (b:=b) (c:=c) (X i : MvPolynomial I B))
end AntPole.Comp
#print axioms AntPole.Comp.polynomial
