import Obstruction
open Polynomial Filter
noncomputable section
namespace AntPole.Moving
lemma force {I : Type*} [Fintype I] (Z : I → Rat ℂ)
    (F : ℕ → Rat ℂ) (c : ℕ → ℕ → Rat ℂ) (B : ℕ)
    (hc : ∀ n b, ∃ w, c n b = Comb Z w)
    (T : Finset ℂ) (hT : ∀ z ∈ T, z ≠ 0)
    (Q : ℂ → Polynomial (Rat ℂ))
    (rep : ∀ n : ℕ, c n B = ∑ z ∈ T, algebraMap ℂ (Rat ℂ) z ^ n * (Q z).eval (n:Rat ℂ))
    (x : ℕ → ℂ) (test : Test x) (l : ℕ) (le : T.card ≤ l)
    (b : Blocks l (fun n => New F n (x n)))
    (t : Finset ℂ) (r : ℕ)
    (hp : ∀ n ≥ r, ∀ a ∉ t, New F n a →
      Reg a (∑ i ∈ Finset.range (B+1), c n i * D^[i] (F n))) : ∀ n, c n B = 0 := by
  classical
  obtain ⟨q,hq,P,he⟩ := common Z
  choose w hw using hc
  let R := fun n j => ∑ i, C (w n j i) * P i
  have hm (n j) : ι q * c n j = ι (R n j) := by
    rw [hw]
    unfold Comb R
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,← he,mul_left_comm]
  have eq (n : ℕ) : ι (R n B) =
      ∑ z ∈ T, algebraMap ℂ (Rat ℂ) z ^ n * (C (ι q) * Q z).eval (n:Rat ℂ) := by
    rw [← hm,rep,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,mul_left_comm]
  have hb : Blocks l (fun n => (R n B).eval (x n) = 0) := by
    obtain ⟨N,hN⟩ := Progressions.tail F t
    apply b.weaken le_rfl
    apply eventually_atTop.mpr
    refine ⟨N+r,?_⟩
    intro n hn hnew
    have hout := hN n (by omega) (x n) ((Modulus.allNew_iff _ _ _).mpr hnew)
    apply highest hnew.1 (R n) B
    have h := (Reg.poly (x n) q).mul (hp n (by omega) (x n) hout hnew)
    rw [Finset.mul_sum] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,hm]
  have zero := obstruction T hT (fun z => C (ι q)*Q z) (fun n => R n B) eq x test l le hb
  intro n
  have en := hm n B
  dsimp only at zero
  rw [zero,map_zero] at en
  exact (mul_eq_zero.mp en).resolve_left (AntPole.nz hq)
end AntPole.Moving
#print axioms AntPole.Moving.force
