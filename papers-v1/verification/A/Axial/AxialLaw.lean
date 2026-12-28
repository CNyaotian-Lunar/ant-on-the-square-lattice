import AxialPath
open AntCycle AntTrial AntAbe AntBK MeasureTheory Filter Classical
open scoped Topology
noncomputable section
namespace Axis
structure Param where
  p : ℝ
  hp : 0 < p
  hu : p < 1
variable (q : Param) (S : Finset Plane) (a b c : Plane)
def live (w : ↥S → Bool) (i : Plane) := ∃ h : i ∈ S, w ⟨i,h⟩ = true
def access (w : ↥S → Bool) := Conn (live S w) a b
def F := avg q.p (hit (access S a b))
def T := (Q q.hp.le q.hu.le).real {w | Conn (fun i => w i = true) a b}
theorem liveUp {x y : ↥S → Bool} (h : x ≤ y) (i : Plane) (hi : live S x i) : live S y i := by
  obtain ⟨hi,e⟩ := hi
  exact ⟨hi,by have g := h ⟨i,hi⟩; rw [e] at g; cases t : y ⟨i,hi⟩ <;> simp [t] at *; exact (by decide : ¬ true ≤ false) g⟩
theorem accessUp : Up (access S a b) := fun _ _ h t => Conn.mono t (liveUp S h)
theorem hitLe {α : Type} {β : Type} {A : Event α} {B : Event β} {x : α → Bool} {y : β → Bool} (h : A x → B y) : hit A x ≤ hit B y := by
  unfold hit
  split_ifs <;> first | contradiction | norm_num; done | tauto
theorem hitUp {I : Type} {A : Event I} (h : Up A) : Monotone (hit A) := by
  intro x y e
  by_cases t : A x
  · simp [hit,t,h e t]
  · simp [hit,t]; split <;> norm_num
theorem F_eq : F q S a b = (Q q.hp.le q.hu.le).real
    {w | Conn (fun i => i ∈ S ∧ w i = true) a b} := by
  unfold F
  rw [← cylinder_law q.hp.le q.hu.le S]
  have h (w : Plane → Bool) : live S (fun z => w z.val) = (fun i => i ∈ S ∧ w i = true) := by funext i; simp [live]
  simp [access,h]
theorem F_le : F q S a b ≤ T q a b := by
  rw [F_eq]
  exact measureReal_mono fun _ h => Conn.mono h fun _ hi => hi.2
theorem F_lim : Tendsto (fun n => F q (offsets n) a b) atTop (𝓝 (T q a b)) := by
  let E := fun n : ℕ => {w : Plane → Bool | Conn (fun i => i ∈ offsets n ∧ w i = true) a b}
  have hm : Monotone E := fun _ _ h _ g =>
    Conn.mono g fun _ hi => ⟨in_box.mpr ((in_box.mp hi.1).trans h),hi.2⟩
  have he : (⋃ n, E n) = {w | Conn (fun i => w i = true) a b} := by
    ext w
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,h⟩
      exact Conn.mono h fun _ hi => hi.2
    · change Conn _ a b → ∃ n, Conn (fun i => i ∈ offsets n ∧ w i = true) a b
      intro h
      clear hm E
      induction h with
      | @stay x h => exact ⟨spanBox x,.stay ⟨in_box.mpr le_rfl,h⟩⟩
      | @step x y b h e _ ih =>
        obtain ⟨n,t⟩ := ih
        exact ⟨max n (spanBox x),.step ⟨in_box.mpr (le_max_right _ _),h⟩ e
          (t.mono fun _ hi => ⟨in_box.mpr (le_max_of_le_left (in_box.mp hi.1)),hi.2⟩)⟩
  simp_rw [F_eq]
  unfold T
  rw [← he]
  exact (ENNReal.tendsto_toReal (measure_ne_top (Q q.hp.le q.hu.le) _)).comp
    (tendsto_measure_iUnion_atTop hm)
theorem T_join : T q a b * T q b c ≤ T q a c := by
  apply le_of_tendsto_of_tendsto' ((F_lim q a b).mul (F_lim q b c)) (F_lim q a c)
  intro n
  apply (harris q.hp.le q.hu.le _ _ (hitUp (accessUp _ _ _)) (hitUp (accessUp _ _ _))).trans
  apply avg_mono q.hp.le q.hu.le
  intro x
  simp only [hit]
  split_ifs with h g t <;> first | norm_num; done | exact (t (Conn.join h g)).elim
theorem T_map (f : Plane → Plane) (hf : Function.Injective f)
    (he : ∀ x y, Near x y → Near (f x) (f y)) : T q a b ≤ T q (f a) (f b) := by
  apply le_of_tendsto' (F_lim q a b)
  intro n
  let e : Offset n → ↥((offsets n).image f) := fun i => ⟨f i,Finset.mem_image_of_mem f i.property⟩
  apply le_trans _ (F_le q ((offsets n).image f) (f a) (f b))
  unfold F
  rw [← marginal q.p _ e (fun i j h => Subtype.ext (hf (congrArg Subtype.val h)))]
  apply avg_mono q.hp.le q.hu.le
  intro x
  apply hitLe
  intro h
  apply Conn.map h f he
  rintro z ⟨hz,g⟩
  exact ⟨Finset.mem_image_of_mem f hz,g⟩
end Axis
#print axioms Axis.T_map
#print axioms Axis.T_join


