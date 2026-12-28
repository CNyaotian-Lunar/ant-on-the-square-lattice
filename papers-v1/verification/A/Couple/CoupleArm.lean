import CoupleWind
open AntCycle AntTrial Classical Finset Axis Real
noncomputable section
namespace Fuse
variable {R : ℕ} (q : Param) (f : Config R → ℝ)
theorem last {r : ℕ} {a b : Plane} (x : Config r)
    (h : access (offsets r) a b x) (ha : a.1 ≤ 0) (hb : 0 ≤ b.1) :
    ∃ z ∈ offsets r, z.1 = 0 ∧ through z b r x := by
  have rev := Conn.rev h
  suffices aux : ∀ {y : Plane}, Conn (live (offsets r) x) y a → 0 ≤ y.1 →
      ∃ z ∈ offsets r, z.1 = 0 ∧ through z y r x from aux rev hb
  intro y h'
  clear h rev hb
  induction h' with
  | stay h =>
    intro hi
    exact ⟨_,h.choose,by omega,.stay ⟨h,hi⟩⟩
  | @step y z _ h e _ ih =>
    intro hi
    by_cases t : y.1 = 0
    · exact ⟨y,h.choose,t,.stay ⟨h,hi⟩⟩
    obtain ⟨u,hu,k,g⟩ := ih ha (by unfold Near at e; omega)
    exact ⟨u,hu,k,Conn.rev (.step ⟨h,hi⟩ e (Conn.rev g))⟩
theorem F_pos (b : Plane) (hb : b.1 = (R:ℤ)+1) :
    F q (offsets (R+1)) 0 b ≤ ((offsets (R+1)).card:ℝ)*(loss (R+1)*q.p^2*rho q.p f) := by
  let S := offsets (R+1)
  let D := fun a : Plane => fun x : ↥S → Bool => a.1 = 0 ∧ through a b (R+1) x
  have g (x : ↥S → Bool) (h : access S 0 b x) : ∃ a ∈ S, D a x :=
    last x h (by simp) (by omega)
  apply (unionLe q S S _ D g).trans
  let z := loss (R+1)*q.p^2*rho q.p f
  change _ ≤ S.card * z
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a _
  by_cases e : a.1 = 0
  · simpa [D,e] using through_le q f a b e hb
  · have ht := through_le q f 0 b (by rfl) hb
    apply le_trans _ ht
    apply avg_mono q.hp.le q.hu.le
    intro x
    exact hitLe (fun g => (e g.1).elim)
theorem F_map (r : ℕ) (b : Plane) (g : Plane → Plane) (h : Function.Injective g)
    (e : ∀ x y, Near x y → Near (g x) (g y)) (h0 : g 0 = 0)
    (hs : ∀ z, spanBox (g z) = spanBox z) :
    F q (offsets r) 0 b ≤ F q (offsets r) 0 (g b) := by
  let j : Offset r → Offset r := fun i => ⟨g i,in_box.mpr ((hs i).trans_le (in_box.mp i.property))⟩
  have hj : Function.Injective j := by
    intro i k eq
    have t := congrArg Subtype.val eq
    exact Subtype.ext (h t)
  unfold F
  rw [← marginal q.p (hit (access (offsets r) 0 b)) j hj]
  apply avg_mono q.hp.le q.hu.le
  intro x
  apply hitLe
  intro c
  have t := Conn.map (Q:=live (offsets r) x) c g e (by
    rintro z ⟨hz,k⟩; exact ⟨(j ⟨z,hz⟩).property,k⟩)
  rwa [h0] at t
def K (r : ℕ) := ((offsets r).card:ℝ)*(loss r*q.p^2*rho q.p f)
theorem F_abs (b : Plane) (hb : b.1.natAbs = R+1) : F q (offsets (R+1)) 0 b ≤ K q f (R+1) := by
  by_cases t : 0 ≤ b.1
  · exact F_pos q f b (by omega)
  apply (F_map q _ b (fun x => -x) neg_injective
    (by simp only [Near,Prod.fst_neg,Prod.snd_neg]; intros; omega) neg_zero
    (by simp [spanBox])).trans
  exact F_pos q f (-b) (by rw [Prod.fst_neg]; omega)
theorem arm_cost : arm q (R+1) ≤ (8*((R:ℝ)+1))* K q f (R+1) := by
  have h : arm q (R+1) ≤ ∑ b ∈ rim (R+1), F q (offsets (R+1)) 0 b := by
    apply unionLe q (offsets (R+1)) (rim (R+1)) _ (access (offsets (R+1)) 0)
    rintro w ⟨z,hz,g⟩
    exact ⟨z,(memR (by omega)).mpr (by simpa using hz),g⟩
  have g : (∑ _b ∈ rim (R+1), K q f (R+1)) = 8*((R:ℝ)+1)*K q f (R+1) := by
    rw [sum_const,nsmul_eq_mul,cardR (by omega)]; push_cast; rfl
  apply h.trans
  apply le_trans _ g.le
  apply sum_le_sum
  intro b hb
  have e := (memR (by omega)).mp hb
  unfold spanBox at e
  by_cases t : b.1.natAbs = R+1
  · exact F_abs q f b t
  apply (F_map q _ b Prod.swap Prod.swap_injective
    (by simp only [Near,Prod.fst_swap,Prod.snd_swap]; tauto) rfl
    (by simp [spanBox,max_comm])).trans
  exact F_abs q f b.swap (by rw [Prod.fst_swap]; omega)
end Fuse
#print axioms Fuse.arm_cost

