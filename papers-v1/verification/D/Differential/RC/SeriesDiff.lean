import Concrete
noncomputable section
namespace AntPole.Differential
open PowerSeries JetFormula Mixed Bounded
variable {K : Type*} [Field K]
lemma Dmul (f g : Rat K) : D (f*g) = D f*g + f*D g := by
  obtain ⟨p,q,hq,he⟩ := rep f
  obtain ⟨u,v,hv,hg⟩ := rep g
  have e : f*g * ι (q*v) = ι (p*u) := by
    rw [map_mul,map_mul,← he,← hg]
    ring
  apply mul_right_cancel₀ (nz (mul_ne_zero hq hv))
  rw [rule _ _ _ e,Polynomial.derivative_mul,Polynomial.derivative_mul]
  simp only [map_add,map_mul,← he,← hg]
  linear_combination -(g*ι v) * (rule _ _ _ he) - (f*ι q) * (rule _ _ _ hg)

lemma Dfin {I : Type*} (s : Finset I) (f : I → Rat K) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dscalar (0 : Rat K) 0
  | @insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,Dadd,ih]

lemma dx_mul (u v : PowerSeries (Rat K)) : dx (u*v) = dx u*v + u*dx v := by
  ext k
  simp only [dx,coeff_mk,coeff_mul,map_add,Dfin,Dmul,Finset.sum_add_distrib]

lemma dx_add (u v : PowerSeries (Rat K)) : dx (u+v) = dx u + dx v := by
  ext k
  simp only [dx,coeff_mk,map_add,Dadd]

lemma dx_mem (u : PowerSeries (Rat K)) (hu : u ∈ finiteRing K) : dx u ∈ finiteRing K := by
  obtain ⟨s,hs⟩ := hu
  refine ⟨s,fun x hx k => ?_⟩
  rw [dx,coeff_mk]
  exact (hs x hx k).diff

lemma dy_mem (u : PowerSeries (Rat K)) (hu : u ∈ finiteRing K) : dy u ∈ finiteRing K := by
  obtain ⟨s,hs⟩ := hu
  refine ⟨s,fun x hx k => ?_⟩
  rw [dy,coeff_derivative]
  exact (hs x hx _).mul (by simpa using Reg.poly x ((k : Polynomial K)+1))

lemma commute (u : PowerSeries (Rat K)) : dx (dy u) = dy (dx u) := by
  ext k
  simp only [dx,dy,coeff_derivative,coeff_mk]
  simpa using Dscalar (coeff (k+1) u) ((k : K)+1)
end AntPole.Differential
#print axioms AntPole.Differential.commute
