import PPRankOrders
noncomputable section
namespace AntPole.Bell28
open Polynomial
def BellZeroSet (K : Type*) [Field K] : Prop :=
  ∀ (f : ℕ → K) (r : ℕ), 0 < r → ∀ c : ℕ → K,
    (∀ n : ℕ, f (n+r) = ∑ j ∈ Finset.range r, c j * f (n+j)) →
    ∃ (E : Finset ℕ) (A : Finset (ℕ × ℕ)), (∀ q ∈ A, 0 < q.2) ∧
      ∀ n : ℕ, f n = 0 ↔ n ∈ E ∨ ∃ q ∈ A, ∃ k : ℕ, n = q.1 + q.2*k

def HasRec28 {K : Type*} [Field K] (f : ℕ → K) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ c : ℕ → K, ∀ n : ℕ, f (n+r) = ∑ j ∈ Finset.range r, c j * f (n+j)

theorem liftRec28 : ∀ {K : Type*} [Field K] (f : ℕ → K) (a : K), HasRec28 (fun n => f (n+1) - a * f n) → HasRec28 f := by
  intro K _ f a h
  obtain ⟨r,_,c,hc⟩ := h
  let d := fun j => if j = r then a else -(a * c j)
  let e : ℕ → K := fun j => if j = 0 then 0 else c (j-1)
  refine ⟨r+1,Nat.succ_pos _,fun j => d j + e j,?_⟩
  intro n
  simp only [add_mul,Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun j => d j * f (n+j)),Finset.sum_range_succ' (fun j => e j * f (n+j))]
  have hd : ∑ j ∈ Finset.range r, d j * f (n+j) = ∑ j ∈ Finset.range r, -(a*c j)*f (n+j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [d,ne_of_lt (Finset.mem_range.mp hj)]
  rw [hd]
  have hx := hc n
  change f (n+r+1) - a*f (n+r) = ∑ j ∈ Finset.range r, c j * (f (n+j+1) - a*f (n+j)) at hx
  rw [Nat.add_assoc] at hx
  rw [sub_eq_iff_eq_add.mp hx]
  simp only [d,e,if_pos rfl,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,zero_mul,add_zero,
    ← Nat.add_assoc,mul_sub,Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib]
  have he : ∑ j ∈ Finset.range r, c j * (a*f (n+j)) = ∑ j ∈ Finset.range r, a*c j*f (n+j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring

theorem expRec28 : ∀ {K I : Type*} [Field K] (s : Finset I) (a : I → K), (∀ i, a i ≠ 0) → ∀ P : I → K[X], HasRec28 (fun n => ∑ i ∈ s, a i ^ n * (P i).eval (n:K)) := by
  intro K I _ s a ha P
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => exact ⟨1,Nat.one_pos,fun _ => 0,by simp⟩
  | @insert i s his ih =>
    generalize hd : (P i).degree = d
    induction d using WellFoundedLT.induction generalizing P with
    | ind d smaller =>
      by_cases hp : P i = 0
      · simpa only [Finset.sum_insert his,hp,eval_zero,mul_zero,zero_add] using ih P
      let Q := fun j => Progression.delta (a j) (a i) 1 (P j)
      have hq : (Q i).degree < d := (Progression.lower 1 _ (ha i) _ hp).trans_eq hd
      apply liftRec28 _ (a i)
      have eq : (fun n : ℕ => (∑ j ∈ insert i s, a j ^ (n+1) * (P j).eval (↑(n+1:ℕ))) -
          a i * ∑ j ∈ insert i s, a j ^ n * (P j).eval (n:K)) =
          (fun n : ℕ => ∑ j ∈ insert i s, a j ^ n * (Q j).eval (n:K)) := by
        funext n
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Q,Progression.delta,eval_sub,eval_mul,eval_C,eval_comp,eval_add,eval_X,
          pow_succ,Nat.cast_add,Nat.cast_one]
        ring
      rw [eq]
      exact smaller _ hq Q rfl

theorem bellSML28 : ∀ {K I : Type*} [Field K] [CharZero K] [Fintype I], BellZeroSet K → ResidueRank.SML K I := by
  intro K I _ _ _ bell a P ha hz
  obtain ⟨r,hr,c,hc⟩ := expRec28 Finset.univ a ha P
  obtain ⟨E,A,hA,H⟩ := bell (fun n => ∑ i, a i ^ n * (P i).eval (n:K)) r hr c hc
  obtain ⟨n,hn,hz'⟩ := hz (E.sup id + 1)
  rcases (H n).mp hz' with he | ⟨q,hq,_⟩
  · exact False.elim (Nat.not_succ_le_self _ (hn.trans (Finset.le_sup (f:=id) he)))
  · exact ⟨q.2,q.1,hA q hq,fun k => (H _).mpr (Or.inr ⟨q,hq,k,rfl⟩)⟩

theorem oneSML28 : ∀ {K I : Type*} [Field K] [CharZero K] [Fintype I] [Subsingleton I], ResidueRank.SML K I := by
  intro K I _ _ _ _ a P ha hz
  classical
  have hp (i : I) : P i = 0 := by
    apply (P i).eq_zero_of_infinite_isRoot
    let k := fun n => (hz n).choose
    have hk (n : ℕ) : n ≤ k n := (hz n).choose_spec.1
    have hi : Set.Infinite (Set.range k) := by
      intro hf
      obtain ⟨b,hb⟩ := hf.bddAbove
      exact Nat.not_succ_le_self b ((hk (b+1)).trans (hb (Set.mem_range_self _)))
    apply (hi.image (Nat.cast_injective (R:=K)).injOn).mono
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    have h := (hz n).choose_spec.2
    rw [Finset.sum_eq_single i (fun j _ hji => (hji (Subsingleton.elim j i)).elim)
      (fun hi => (hi (Finset.mem_univ _)).elim)] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (ha i))
  exact ⟨1,0,Nat.one_pos,fun k => by simp [hp]⟩
end AntPole.Bell28
namespace AntPole.Progressions
open MvPolynomial AntPole.Bell28
variable {γ : Type*}
open Modulus Fourier Bounded Comp Differential PowerSeries
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [DecidableEq γ] [Fintype γ]
set_option maxHeartbeats 1500000
attribute [local instance] AntPole.Connect.ratChar
theorem T4Bell (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (m : ℕ) (hm : 0 < m) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    Common D v m →
    BellZeroSet (Rat K) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum K),
    eval₂Hom (compositum K).subtype (family F g) p = 0 → p = 0 := by
  intro D v cm H
  exact T4 F g hg hn hz m hm cm (fun d => bellSML28 H)

theorem T4Single (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (m : ℕ) (hm : 0 < m) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    Common D v m →
    (∀ d, Subsingleton ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum K),
    eval₂Hom (compositum K).subtype (family F g) p = 0 → p = 0 := by
  intro D v cm H
  exact T4 F g hg hn hz m hm cm (fun d => @oneSML28 _ _ _ _ _ (H d))

end AntPole.Progressions
#print axioms AntPole.Bell28.liftRec28
#print axioms AntPole.Bell28.expRec28
#print axioms AntPole.Bell28.bellSML28
#print axioms AntPole.Bell28.oneSML28
#print axioms AntPole.Progressions.T4Bell
#print axioms AntPole.Progressions.T4Single
