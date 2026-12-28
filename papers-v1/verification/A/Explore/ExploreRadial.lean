import ExploreScale
namespace AntCycle
noncomputable section
variable {m k : ℕ} {d : Bool}

def spanBox (x : Plane) : ℕ := max x.1.natAbs x.2.natAbs
def radial (k : ℕ) (w : Offset k → Bool) : Prop :=
  ∃ (n : ℕ) (r : ℕ → Plane), r 0 = 0 ∧ spanBox (r n) = k ∧
    (∀ i < n, Near (r i) (r (i+1))) ∧
    (∀ i ≤ n, ∃ h : r i ∈ offsets k, w ⟨r i,h⟩ = true)

theorem leave_box (r : ℕ → Plane) (n : ℕ) (hz : r 0 = 0) (he : k ≤ spanBox (r n))
    (h : ∀ i < n, Near (r i) (r (i+1))) :
    ∃ t ≤ n, spanBox (r t) = k ∧ ∀ i ≤ t, r i ∈ offsets k := by
  have ex : ∃ i, i ≤ n ∧ k ≤ spanBox (r i) := ⟨n,le_rfl,he⟩
  let t := Nat.find ex
  obtain ⟨ht,hl⟩ := Nat.find_spec ex
  have lt (i : ℕ) (hi : i < t) : spanBox (r i) < k :=
    lt_of_not_ge (fun e => Nat.find_min ex hi ⟨hi.le.trans ht,e⟩)
  have hh : spanBox (r t) = k := by
    change k ≤ spanBox (r t) at hl
    change t ≤ n at ht
    by_cases e : t = 0
    · rw [e,hz] at hl ⊢
      simp [spanBox] at hl ⊢
      omega
    · have hs := h (t-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hs
      have hk := lt (t-1) (by omega)
      unfold spanBox at hl hk ⊢
      unfold Near at hs
      omega
  refine ⟨t,ht,hh,?_⟩
  intro i hi
  have hle : spanBox (r i) ≤ k := by
    rcases hi.eq_or_lt with h' | h'
    · rw [h',hh]
    · exact (lt i h').le
  unfold spanBox at hle
  simp only [offsets,Finset.mem_product,Finset.mem_Icc]
  omega

def recenter (z y : Site m d) : Offset (2*m) :=
  ⟨y.val - z.val,by
    have h := panel_spec z
    have g := panel_spec y
    simp only [offsets,Finset.mem_product,Finset.mem_Icc,Prod.fst_sub,Prod.snd_sub,Nat.cast_mul,Nat.cast_ofNat]
    split_ifs at h g <;> omega⟩

def widen (h : k ≤ 2*m) (x : Offset k) : Offset (2*m) :=
  ⟨x.val,by
    have e := offset_le x
    simp only [offsets,Finset.mem_product,Finset.mem_Icc]
    omega⟩

theorem depth_le (z : Site m d) : (depth z).toNat ≤ 2*m := by
  have h := panel_spec z
  unfold depth
  split <;> split_ifs at h <;> omega

theorem arm_radial (z : Site m d) (w : Offset (2*m) → Bool)
    (hs : sideArm z (fun y => w (recenter z y))) :
    radial (depth z).toNat (fun x => w (widen (depth_le z) x)) := by
  obtain ⟨n,r,hz,h0,hstep,ho⟩ := hs
  let s := fun i : ℕ => (r (n-i)).val - z.val
  have hs0 : s 0 = 0 := by simp [s,hz]
  have he : (depth z).toNat ≤ spanBox (s n) := by
    simp only [s,Nat.sub_self,spanBox,Prod.fst_sub,Prod.snd_sub]
    cases d <;> simp only [depth,Bool.false_eq_true,if_false,if_true] at h0 ⊢ <;> rw [h0] <;> omega
  have h (i : ℕ) (hi : i < n) : Near (s i) (s (i+1)) := by
    have h' := hstep (n-(i+1)) (by omega)
    rw [show n-(i+1)+1=n-i by omega] at h'
    unfold Near at h'
    simp only [Near,s,Prod.fst_sub,Prod.snd_sub]
    omega
  obtain ⟨t,ht,hk,hb⟩ := leave_box s n hs0 he h
  refine ⟨t,s,hs0,hk,fun i hi => h i (hi.trans_le ht),?_⟩
  intro i hi
  exact ⟨hb i hi,ho (n-i) (Nat.sub_le _ _)⟩

theorem radial_bound {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) (z : Site m d) :
    avg c (hit (sideArm z)) ≤ avg c (hit (radial (depth z).toNat)) := by
  have hi : Function.Injective (recenter z) := by
    intro x y e
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val e : x.val-z.val=y.val-z.val))
  have hj : Function.Injective (widen (depth_le z)) := by
    intro x y e
    have hh := congrArg Subtype.val e
    exact Subtype.ext hh
  rw [← marginal c (hit (sideArm z)) _ hi, ← marginal c (hit (radial (depth z).toNat)) _ hj]
  apply avg_mono hc hu
  intro w
  by_cases hs : sideArm z (fun y => w (recenter z y))
  · simp [hit,hs,arm_radial z w hs]
  · simp [hit,hs]
    split <;> simp

open Filter in
theorem from_critical {a c C b : ℝ} (ha : 0 ≤ a) (hu : a < 1) (hc : 0 < c) (hv : c < 1)
    (hC : 0 ≤ C) (hb : 0 < b)
    (hbox : ∀ᶠ m : ℕ in atTop, ∀ d : Bool, b ≤ crossProb c m d)
    (harm : ∀ k : ℕ, avg c (hit (radial k)) ≤ C * ((k:ℝ)+1)^(-a)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ d : Bool,
      b/4 ≤ crossProb (c - ε / (m:ℝ)^(1-a/2)) m d := by
  apply near_critical ha hu hc hv hC hb hbox
  exact Eventually.of_forall fun _ _ z => (radial_bound hc.le hv.le z).trans (harm _)
end
end AntCycle
#print axioms AntCycle.from_critical

