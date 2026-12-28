import SeriesDiff
noncomputable section
namespace AntPole.Differential
open PowerSeries JetFormula Mixed Bounded
variable {K : Type*} [Field K]
local notation "S" => PowerSeries (Rat K)
local notation "L" => FractionRing (PowerSeries (Rat K))
structure Diff (K : Type*) [Field K] where
  d : PowerSeries (Rat K) → PowerSeries (Rat K)
  mul : ∀ u v, d (u*v) = d u*v + u*d v
  add : ∀ u v, d (u+v) = d u + d v
  closed : ∀ u ∈ finiteRing K, d u ∈ finiteRing K
namespace Diff
variable (δ : Diff K)
lemma nzj {v : S} (h : v ≠ 0) : j v ≠ 0 :=
  (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr h
lemma reprF (z : L) : ∃ u v : S, v ≠ 0 ∧ z*j v = j u := by
  obtain ⟨u,v,hv,e⟩ := IsFractionRing.div_surjective (A := S) z
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hv
  exact ⟨u,v,hn,((div_eq_iff (nzj hn)).mp e).symm⟩
lemma existsExt (z : L) : ∃ w : L, ∀ p q : S, z*j q = j p →
    w*j q = j (δ.d p) - z*j (δ.d q) := by
  obtain ⟨u,v,hv,he⟩ := reprF z
  refine ⟨(j (δ.d u) - z*j (δ.d v))/j v,?_⟩
  intro p q h
  have hh : u*q = p*v := by
    apply IsFractionRing.injective (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K)))
    change j (u*q) = j (p*v)
    rw [map_mul,map_mul,← h,← he]
    ring
  have h' := congrArg (fun t => j (δ.d t)) hh
  simp only [δ.mul,map_add,map_mul] at h'
  rw [← he,← h] at h'
  rw [div_mul_eq_mul_div,div_eq_iff (nzj hv)]
  linear_combination h'
def extD (z : L) := Classical.choose (δ.existsExt z)
lemma quotient (z : L) (p q : S) (h : z*j q = j p) :
    δ.extD z*j q = j (δ.d p) - z*j (δ.d q) :=
  Classical.choose_spec (δ.existsExt z) p q h
lemma onSeries (p : S) : δ.extD (j p) = j (δ.d p) := by
  have e := δ.mul 1 1
  simp only [one_mul,mul_one] at e
  have h : δ.d 1 = 0 := by simpa using (add_left_cancel (show δ.d 1 + δ.d 1 = δ.d 1 + 0 by rw [add_zero]; exact e.symm))
  simpa [h] using δ.quotient (j p) p 1 (by simp)
lemma extMul (f g : L) : δ.extD (f*g) = δ.extD f*g + f*δ.extD g := by
  obtain ⟨p,q,hq,he⟩ := reprF f
  obtain ⟨u,v,hv,hg⟩ := reprF g
  have e : f*g * j (q*v) = j (p*u) := by
    rw [map_mul,map_mul,← he,← hg]
    ring
  apply mul_right_cancel₀ (nzj (mul_ne_zero hq hv))
  rw [δ.quotient _ _ _ e,δ.mul,δ.mul]
  simp only [map_add,map_mul,← he,← hg]
  linear_combination -(g*j v) * (δ.quotient _ _ _ he) - (f*j q) * (δ.quotient _ _ _ hg)
lemma extAdd (f g : L) : δ.extD (f+g) = δ.extD f + δ.extD g := by
  obtain ⟨p,q,hq,he⟩ := reprF f
  obtain ⟨u,v,hv,hg⟩ := reprF g
  have hf : f * j (q*v) = j (p*v) := by rw [map_mul,← mul_assoc,he,map_mul]
  have ht : g * j (q*v) = j (u*q) := by rw [map_mul,mul_comm (j q),← mul_assoc,hg,map_mul]
  have a := δ.quotient (f+g) (p*v+u*q) (q*v) (by rw [add_mul,hf,ht,map_add])
  apply mul_right_cancel₀ (nzj (mul_ne_zero hq hv))
  rw [add_mul,a,δ.quotient _ _ _ hf,δ.quotient _ _ _ ht,δ.add,map_add]
  ring
end Diff
end AntPole.Differential
#print axioms AntPole.Differential.Diff.extMul
#print axioms AntPole.Differential.Diff.extAdd
