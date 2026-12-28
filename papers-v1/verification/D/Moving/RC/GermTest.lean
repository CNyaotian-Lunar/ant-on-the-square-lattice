import GermRatio
open Filter Topology Polynomial
noncomputable section
namespace AntPole.Moving

def atGerm (P : Bi) (ψ : ℂ → ℂ) (t : ℂ) := (P.eval (C t⁻¹)).eval (ψ t)

def Trans (ψ : ℂ → ℂ) :=
  ∀ P : Bi, P ≠ 0 → ¬ ∀ᶠ t in 𝓝[≠] (0:ℂ), atGerm P ψ t = 0

lemma polyMer (P : Polynomial ℂ) {ψ : ℂ → ℂ} (h : MeromorphicAt ψ 0) :
    MeromorphicAt (fun t => P.eval (ψ t)) 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [eval_add]
    exact hP.add hQ
  | monomial n a =>
    simp only [eval_monomial]
    exact (MeromorphicAt.const a 0).mul (h.pow n)

lemma biMer (P : Bi) {ψ : ℂ → ℂ} (h : MeromorphicAt ψ 0) :
    MeromorphicAt (atGerm P ψ) 0 := by
  unfold atGerm
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [eval_add]
    exact hP.add hQ
  | monomial n a =>
    simp only [eval_monomial,eval_mul,eval_pow,eval_C]
    exact (polyMer a h).mul ((MeromorphicAt.id (0:ℂ)).inv.pow n)

theorem germTest {ψ : ℂ → ℂ} (h : MeromorphicAt ψ 0) (tr : Trans ψ) :
    Test (fun n => ψ (invN n)) := by
  intro P hp
  have eq : (fun n => sample P n (ψ (invN n))) = fun n => atGerm P ψ (invN n) := by
    funext n
    simp only [sample,atGerm,invN,inv_inv,map_natCast]
  rw [eq]
  exact germRatio (biMer P h) (tr P hp)
end AntPole.Moving
#print axioms AntPole.Moving.germTest
