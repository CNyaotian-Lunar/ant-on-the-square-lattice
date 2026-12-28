import SPPositive
import PPUniversal
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
namespace AntPole.Sparse
open Polynomial Filter
variable {L : Type*} [Field L] [Algebra ℂ L]

lemma project (φ : L →ₗ[ℂ] ℂ) (p : Polynomial L) :
    ∃ q : Polynomial ℂ, ∀ n : ℕ, q.eval (n:ℂ) = φ (p.eval (n:L)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    exact ⟨a+b,fun n => by rw [eval_add,ha,hb,eval_add,map_add]⟩
  | monomial k x =>
    refine ⟨monomial k (φ x), fun n => ?_⟩
    rw [eval_monomial,eval_monomial,mul_comm x,mul_comm (φ x)]
    simpa only [Algebra.smul_def,map_pow,map_natCast,smul_eq_mul] using
      (φ.map_smul ((n:ℂ)^k) x).symm

def Pos (x : ℂ) := 0 < x.re ∧ (x.re : ℂ) = x
lemma eventual (s : Finset ℂ) (pos : ∀ z ∈ s, Pos z)
    (P : ℂ → Polynomial L) (c : ℕ → L)
    (rep : ∀ n, c n = ∑ z ∈ s, algebraMap ℂ L z ^ n * (P z).eval (n:L))
    (a : ℕ) (ha : c a ≠ 0) :
    ∃ N, ∀ n ≥ N, c n ≠ 0 := by
  classical
  obtain ⟨φ,hφ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ (c a)).mp ha)
  choose q hq using fun z => project φ (P z)
  let u := fun z : ↥s => z.val.re
  have hu : Function.Injective u := by
    intro i j e
    apply Subtype.ext
    exact (pos i i.property).2.symm.trans ((congrArg Complex.ofReal e).trans (pos j j.property).2)
  have eq (n : ℕ) : φ (c n) =
      ∑ z : ↥s, (u z : ℂ)^n * (q z.val).eval (n:ℂ) := by
    rw [rep,map_sum,← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro z _
    rw [hq,show (u z : ℂ) = z.val from (pos z z.property).2]
    simpa only [Algebra.smul_def,map_pow,smul_eq_mul] using
      φ.map_smul (z.val^n) ((P z.val).eval (n:L))
  have hp : ∃ z : ↥s, z ∈ Finset.univ ∧ q z.val ≠ 0 := by
    by_contra! no
    apply hφ
    rw [eq]
    exact Finset.sum_eq_zero (fun z hz => by rw [no z hz,eval_zero,mul_zero])
  obtain ⟨N,hN⟩ := eventually_atTop.mp (PositiveBases.eventual_ne_zero Finset.univ u
    (fun z _ => (pos z z.property).1) hu (fun z => q z.val) hp)
  exact ⟨N,fun n hn he => hN n hn (by rw [← eq,he,map_zero])⟩
end AntPole.Sparse
#print axioms AntPole.Sparse.eventual
