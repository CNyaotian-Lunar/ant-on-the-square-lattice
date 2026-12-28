import ExploreTransfer
import HarrisPlane
namespace AntCycle
noncomputable section
open Classical
variable {m : ℕ} {d : Bool}
def depth (z : Site m d) := if d then z.val.1 else z.val.2
def frontierMark (z : Site m d) (w : Site m d → Bool) : Prop :=
  ∃ (n : ℕ) (r : ℕ → Site m d), r n = z ∧ depth (r 0) = 0 ∧
    (∀ i < n, Near (r i).val (r (i+1)).val) ∧ (∀ i < n, w (r i) = true)
def sideArm (z : Site m d) (w : Site m d → Bool) : Prop :=
  ∃ (n : ℕ) (r : ℕ → Site m d), r n = z ∧ depth (r 0) = 0 ∧
    (∀ i < n, Near (r i).val (r (i+1)).val) ∧ (∀ i ≤ n, w (r i) = true)

theorem crossing_reveals (m : ℕ) (d : Bool) : Reveals (planarCross m d) frontierMark := by
  intro S x hy hn
  obtain ⟨y,n,r,hstep,ho,hend⟩ := hy
  obtain ⟨v,hv⟩ := hn
  have ex : ∃ i, i ≤ n ∧ r i ∈ S := by
    by_contra! h
    apply hv
    refine ⟨n,r,hstep,?_,hend⟩
    intro i hi
    simpa [patch,h i hi] using ho i hi
  obtain ⟨hk,hs⟩ := Nat.find_spec ex
  refine ⟨r (Nat.find ex),hs,?_⟩
  intro w
  refine ⟨Nat.find ex,r,rfl,?_,fun i hi => hstep i (lt_of_lt_of_le hi hk),?_⟩
  · cases d <;> simp [depth] at hend ⊢ <;> exact hend.1
  · intro i hi
    have hl := le_trans hi.le hk
    have he : r i ∉ S := fun h => Nat.find_min ex hi ⟨hl,h⟩
    simpa [patch,he] using ho i hl

def onBit {I : Type} (i : I) (w : I → Bool) : ℝ := if w i then 1 else 0
theorem on_mean {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) (i : I) :
    avg p (onBit i) = p := by
  have h := marginal p (onBit ()) (fun _ : Unit => i) (fun a b _ => Subsingleton.elim a b)
  change avg p (onBit i) = avg p (onBit ()) at h
  rw [h]
  let e : (Unit → Bool) ≃ Bool := Equiv.funUnique Unit Bool
  calc
    _ = ∑ b : Bool, bit p b * (if b then 1 else 0) := by
      apply Fintype.sum_equiv e
      intro w
      simp [mass,onBit,e,Equiv.funUnique]
    _ = _ := by simp [bit]

theorem charge {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) (z : Site m d) :
    avg c (hit (frontierMark z)) * c ≤ avg c (hit (sideArm z)) := by
  have hm : Monotone (hit (frontierMark z)) := by
    intro w u h
    by_cases hw : frontierMark z w
    · have hz : frontierMark z u := by
        obtain ⟨n,r,a,b,g,k⟩ := hw
        refine ⟨n,r,a,b,g,?_⟩
        intro i hi
        have e := h (r i)
        rw [k i hi] at e
        exact le_antisymm (by cases u (r i) <;> decide) e
      simp [hit,hw,hz]
    · simp [hit,hw]
      split <;> simp
  have hb : Monotone (onBit z) := by
    intro w u h
    have e := h z
    unfold onBit
    cases hw : w z <;> cases hu' : u z <;> simp_all only [Bool.false_eq_true,if_true,if_false,le_refl,zero_le_one]
    exact absurd e (by decide)
  have h := harris hc hu _ _ hm hb
  rw [on_mean] at h
  refine h.trans (avg_mono hc hu ?_)
  intro w
  by_cases ht : frontierMark z w ∧ w z = true
  · have a : sideArm z w := by
      obtain ⟨n,r,i,j,k,l⟩ := ht.1
      refine ⟨n,r,i,j,k,?_⟩
      intro t ht'
      rcases ht'.eq_or_lt with h'|h'
      · rw [h',i,ht.2]
      · exact l t h'
    simp [hit,onBit,ht.1,ht.2,a]
  · unfold hit onBit
    split_ifs <;> norm_num; tauto
end
end AntCycle
#print axioms AntCycle.charge



