import ExploreStep
namespace AntCycle
noncomputable section
open Classical
variable {I : Type} [Fintype I] [DecidableEq I]
def hit (A : (I → Bool) → Prop) (w : I → Bool) : ℝ := if A w then 1 else 0
def credit (M : I → (I → Bool) → Prop) (S : Finset I) (w : I → Bool) :=
  ∑ i ∈ S, hit (M i) w

def Reveals (A : (I → Bool) → Prop) (M : I → (I → Bool) → Prop) : Prop :=
  ∀ (S : Finset I) (x : I → Bool), (∃ y, A (patch S x y)) → (∃ y, ¬A (patch S x y)) →
    ∃ i ∈ S, ∀ y, M i (patch S x y)

theorem cond_const (p : ℝ) (S : Finset I) (x : I → Bool) (f : (I → Bool) → ℝ)
    (r : ℝ) (h : ∀ y, f (patch S x y) = r) : condAvg p S x f = r := by
  simp only [condAvg, avg,h,← Finset.sum_mul,mass_one,one_mul]

theorem cond_bounds {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (S : Finset I) (x : I → Bool) (A : (I → Bool) → Prop) :
    0 ≤ condAvg p S x (hit A) ∧ condAvg p S x (hit A) ≤ 1 := by
  have h0 := cond_const p S x (fun _ => 0) 0 (fun _ => rfl)
  have h1 := cond_const p S x (fun _ => 1) 1 (fun _ => rfl)
  constructor
  · rw [← h0]
    apply avg_mono hp hu
    intro y
    simp only [hit]
    split <;> simp
  · rw [← h1]
    apply avg_mono hp hu
    intro y
    simp only [hit]
    split <;> simp

theorem spend (c : ℝ) (S : Finset I) (x : I → Bool) (M : I → (I → Bool) → Prop)
    (i : I) (hi : i ∈ S) (hm : ∀ y, M i (patch S x y)) :
    condAvg c S x (credit M S) = 1 + condAvg c S x (credit M (S.erase i)) := by
  have h (y : I → Bool) : credit M S (patch S x y) = 1 + credit M (S.erase i) (patch S x y) := by
    unfold credit
    rw [← Finset.add_sum_erase _ _ hi]
    simp [hit,hm y]
  simp only [condAvg,avg,h,mul_add,mul_one,Finset.sum_add_distrib,mass_one]

theorem adaptive_transfer {p c : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hc : 0 ≤ c) (hv : c ≤ 1)
    {A : (I → Bool) → Prop} {M : I → (I → Bool) → Prop} (hr : Reveals A M) :
    varBit c * avg c (hit A) ≤ varBit c * (2 * avg p (hit A)) +
      (p-c)^2 * avg c (credit M Finset.univ) := by
  have hd : 0 ≤ varBit c := mul_nonneg hc (sub_nonneg.mpr hv)
  have main (S : Finset I) (x : I → Bool) :
      varBit c * condAvg c S x (hit A) ≤ varBit c * cap (condAvg p S x (hit A)) +
        (p-c)^2 * condAvg c S x (credit M S) := by
    induction S using Finset.strongInductionOn generalizing x with
    | _ S ih =>
      have nn : 0 ≤ (p-c)^2 * condAvg c S x (credit M S) := by
        apply mul_nonneg (sq_nonneg _)
        rw [← cond_const c S x (fun _ => 0) 0 (fun _ => rfl)]
        apply avg_mono hc hv
        intro y
        apply Finset.sum_nonneg
        intro i _
        unfold hit
        split <;> simp
      by_cases hy : ∃ y, A (patch S x y)
      · by_cases hn : ∃ y, ¬A (patch S x y)
        · obtain ⟨i,hi,hm⟩ := hr S x hy hn
          let X := fun b => Function.update x i b
          have H (b : Bool) := ih (S.erase i) (Finset.erase_ssubset hi) (X b)
          have B (b : Bool) := cond_bounds hp hu (S.erase i) (X b) A
          have st := cap_step hp hu hc hv (B true).1 (B true).2 (B false).1 (B false).2
          rw [spend c S x M i hi hm,cond_split c S x (hit A) i hi,
            cond_split p S x (hit A) i hi,cond_split c S x (credit M (S.erase i)) i hi]
          have h1 := mul_le_mul_of_nonneg_left (H true) hc
          have h2 := mul_le_mul_of_nonneg_left (H false) (sub_nonneg.mpr hv)
          unfold mix at st ⊢
          dsimp only [X] at h1 h2 st
          linarith only [st,h1,h2]
        · push Not at hn
          have hh (y) : hit A (patch S x y) = 1 := by simp [hit,hn y]
          rw [cond_const c S x _ 1 hh,cond_const p S x _ 1 hh]
          norm_num [cap]
          linarith
      · push Not at hy
        have hh (y) : hit A (patch S x y) = 0 := by simp [hit,hy y]
        rw [cond_const c S x _ 0 hh,cond_const p S x _ 0 hh]
        simpa [cap] using nn
  have h := main Finset.univ (fun _ => false)
  have he (y : I → Bool) : patch Finset.univ (fun _ => false) y = y := by funext i; simp [patch]
  simp only [condAvg,he] at h
  unfold cap at h
  linarith only [h,mul_nonneg hd (sq_nonneg (avg p (hit A)))]
end
end AntCycle
#print axioms AntCycle.adaptive_transfer
