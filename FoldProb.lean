import FoldTrace
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem foldProb (p : unitInterval) {n : ℕ} {P : Point → Prop} {b : Bool} {x y : Point}
    (h : traceOn P (link b) x y) (a : x.1 = 2*(n:ℤ)) (c : y.1 = 16*(n:ℤ))
    (t : ∀ z, P z → 0 ≤ z.2 ∧ z.2 ≤ 17*(n:ℤ))
    {A : Env → Prop} {s : Finset Point} (g : localEvent A s)
    (e : ∀ ω, topTouch n b P ω → A ω) :
    prob p (axisCross b (17*n) (18*n))/2 ≤ prob p A := by
  let V := fun ω : Env => A (ω ∘ reflectX n)
  have m : prob p A = prob p V := sameProb p (refInj n) g (pullLocal g _) (fun _ => Iff.rfl)
  have sub : {u | upright n b (config p u)} ⊆
      {u | A (config p u)} ∪ {u | V (config p u)} := by
    intro u v
    exact (foldHit h a c t v).imp (e _) (e _)
  have w := ((uprightBound p n b).trans (measureReal_mono sub (measure_ne_top _ _))).trans
    (measureReal_union_le _ _)
  unfold prob at *
  linarith
def upperHook (b : Bool) (n : ℕ) :=
  hookAt b (2*n) (16*n) (17*n) true (((17*n:ℕ):ℤ)/2)
def lowPort (b : Bool) (n : ℕ) := viaPort b (2*n) (14*n) (17*n) true
def Shield (b : Bool) (n : ℕ) (s : Finset Point) (ω : Env) :=
  ∃ (P : Point → Prop) (x y : Point), traceOn P (link b) x y ∧ x.1 = 2*(n:ℤ) ∧
    y.1 = 16*(n:ℤ) ∧ (∀ z, P z → 0 ≤ z.2 ∧ z.2 ≤ 17*(n:ℤ)) ∧
    ∀ η, topTouch n b P η → upperHook b n (splice s ω η)
def exploration (b : Bool) (n : ℕ) :=
  ∃ (L : Finset (Finset Point)) (E : Finset Point → Env → Prop),
    (∀ i ∈ L, localEvent (E i) i) ∧ (∀ i ∈ L, ∀ j ∈ L, ∀ ω, E i ω → E j ω → i = j) ∧
    (∀ ω, lowPort b n ω → ∃ i ∈ L, E i ω) ∧
    (∀ i ∈ L, ∀ ω, E i ω → Shield b n i ω)
theorem attachFromExplore {b : Bool} (z : ∀ n : ℕ, 0 < n → exploration b n) : attachTop b := by
  intro n hn
  obtain ⟨L,E,l,d,c,w⟩ := z n hn
  obtain ⟨t,a⟩ := (hookLikely critMark b (2*n) (16*n) (17*n) true (((17*n:ℕ):ℤ)/2)).loc
  rw [mul_div_assoc]
  apply stopCover critMark L id E a l d c (div_nonneg measureReal_nonneg (by norm_num))
  intro i m ω g
  obtain ⟨P,x,y,h,u,v,r,e⟩ := w i m ω g
  exact foldProb critMark h u v r (spliceEvent a i ω) e
theorem byExploration (z : ∀ b n, 0 < n → exploration b n) :
    HasSum Ant.BV.series pc ∧ Summable (fun n => |Ant.BV.series n|) :=
  byAttach (fun b => attachFromExplore (z b))
#print axioms byExploration
end
end Ant.Site
