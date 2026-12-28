import Rational
open AntW AntExact AntPair
noncomputable section
namespace AntMin
variable {N R : ℕ}
def pr (l : L) (x : Col N R → ℝ) := fun i => (l (x i) : ℝ)
lemma prRes (x : Col N R → ℝ) (l : L) (hl : l 1 = 1) (e : Edge) :
    residual (pr l x) e = (l (residual x e) : ℝ) := by
  simp only [residual,map_add,map_sum,mapQ l hl,mapProd,pr,Rat.cast_add,Rat.cast_sum,Rat.cast_mul]

lemma mixRes (x y z : Col N R → ℝ) (q : ℚ) (e : Edge) :
    residual (mix q x y z) e = residual x e + (q:ℝ) * (residual y e - residual z e) := by
  simp only [residual,mix,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_left_comm _ (q:ℝ)]
  ring
def vec (x : Col N R → ℝ) (e : Row N R) :=
  if e.val.2.card = N then residual x e.val else 0
lemma sqVec (x : Col N R → ℝ) : ss (vec x) = layer N x := by
  apply Finset.sum_congr rfl
  intro i _
  unfold vec; split <;> simp

theorem potential (h : N ≤ R) :
    ∃ (x : Col N R → ℝ) (q : ℚ), Low x ∧ (∀ i, ∃ a : ℚ, x i = a) ∧
    layer N x = (q:ℝ) ∧ sInf (potentials N R) = (q:ℝ) := by
  simp_rw [← sqVec]
  apply attain Low vec (potentials N R) (fun x => ∀ i, ∃ a : ℚ, x i = a) _
    (AntPot.exists_iff.mpr h)
  · intro x hx l hl
    refine ⟨pr l x,?_,fun i => ⟨l (x i),rfl⟩,?_⟩
    · intro e he
      rw [prRes x l hl,hx e he,map_zero,Rat.cast_zero]
    funext e
    simp only [vec,liftQ,projQ,prRes x l hl]
    split <;> simp
  · intro x hx y hy z hz q
    refine ⟨mix q x y z,?_,?_⟩
    · intro e he
      rw [mixRes,hx e he,hy e he,hz e he]; ring
    funext e
    unfold vec
    change _ = vec x e + (q:ℝ) * (vec y e - vec z e)
    simp only [vec,mixRes]
    split <;> simp
  intro r
  simp only [potentials,Set.mem_setOf_eq,sqVec]
#print axioms potential
end AntMin
