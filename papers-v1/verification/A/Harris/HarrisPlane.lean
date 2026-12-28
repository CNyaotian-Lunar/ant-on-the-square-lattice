import HarrisChain
namespace AntCycle
noncomputable section
variable {L k m R : ℕ} {d : Bool}
def panel (m : ℕ) (d : Bool) : Finset Plane :=
  Finset.Icc 0 ((if d then 2 else 1)*(m:ℤ)) ×ˢ Finset.Icc 0 (m:ℤ)
abbrev Site (m : ℕ) (d : Bool) := ↥(panel m d)

theorem panel_spec (z : Site m d) : 0 ≤ z.val.1 ∧ z.val.1 ≤ (if d then 2 else 1)*(m:ℤ)
    ∧ 0 ≤ z.val.2 ∧ z.val.2 ≤ m := by
  simpa only [panel, Finset.mem_product, Finset.mem_Icc, and_assoc] using z.property

def planarCross (m : ℕ) (d : Bool) (w : Site m d → Bool) : Prop :=
  ∃ (n : ℕ) (r : ℕ → Site m d), (∀ i < n, Near (r i).val (r (i+1)).val) ∧
    (∀ i ≤ n, w (r i) = true) ∧
    (if d then (r 0).val.1 = 0 ∧ (r n).val.1 = 2*(m:ℤ)
      else (r 0).val.2 = 0 ∧ (r n).val.2 = m)

open Classical in
def crossProb (p : ℝ) (m : ℕ) (d : Bool) : ℝ :=
  avg p (fun w => if planarCross m d w then 1 else 0)

def place (L a : ℕ) (z : Site m d) := proj L (((a:ℤ),0) + z.val)

theorem place_inj (hL : 2*m < L) (a : ℕ) :
    Function.Injective (place (m:=m) (d:=d) L a) := by
  intro z t he
  simp only [place,proj_add,add_right_inj] at he
  have h (x y : ℤ) (hx : 0 ≤ x) (hx' : x ≤ 2*(m:ℤ))
      (hy : 0 ≤ y) (hy' : y ≤ 2*(m:ℤ)) (heq : (x : ZMod L) = y) : x = y := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  obtain ⟨i,j,k,l⟩ := panel_spec z
  obtain ⟨b,c,e,f⟩ := panel_spec t
  apply Subtype.ext
  apply Prod.ext
  · exact h _ _ i (by split at j <;> omega) b (by split at c <;> omega) (congrArg Prod.fst he)
  · exact h _ _ k (by omega) e (by omega) (congrArg Prod.snd he)

theorem place_cross (a : ℕ) (w : V L → Bool)
    (h : planarCross m d (fun z => w (place L a z))) : crossing a m d w := by
  obtain ⟨n,r,hn,ho,he⟩ := h
  refine ⟨n,fun i => ((a:ℤ),0) + (r i).val,⟨?_,ho⟩,?_,?_⟩
  · intro i hi
    have ht := hn i hi
    simp only [Near,Prod.fst_add,Prod.snd_add] at *
    omega
  · intro i _
    have ht := panel_spec (r i)
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  · cases d <;> simp at he ⊢ <;> omega

variable [NeZero L] {p b : ℝ}
theorem planar_to_torus (hL : 2*m < L) (hp : 0 ≤ p) (hu : p ≤ 1) (a : ℕ) (d : Bool) :
    crossProb p m d ≤ prob p (crossing (L:=L) a m d) := by
  classical
  unfold crossProb prob
  rw [← marginal p _ _ (place_inj (d:=d) hL a)]
  apply avg_mono hp hu
  intro w
  by_cases h : planarCross m d (fun z => w (place L a z))
  · simp [h,place_cross a w h]
  · simp [h]
    split <;> simp

theorem planar_periodic (hk : 0 < k) (hl : k*m=L) (hL : 2*m < L)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b) (hm : ∀ d, b ≤ crossProb p m d) :
    b ^ (2*k) ≤ prob p (Connect (L:=L)) :=
  periodic_lower hk hl hp hu hb
    (fun j => (hm j.2).trans (planar_to_torus hL hp hu (j.1.val*m) j.2))

theorem planar_energy (hk : 0 < k) (hl : k*m=L) (hL : 2*m < L) (hr : 2*R+2 < L)
    (hp : 0 < p) (hu : p ≤ 1) (hb : 0 ≤ b) (hm : ∀ d, b ≤ crossProb p m d)
    (F : (Offset R → Bool) → ℝ) :
    b ^ (2*k) ≤ (L:ℝ)^2 * p^2 * rho p F :=
  (planar_periodic hk hl hL hp.le hu hb hm).trans (P1 hr hp hu F)
end
end AntCycle
#print axioms AntCycle.planar_energy
#check AntCycle.planar_energy
