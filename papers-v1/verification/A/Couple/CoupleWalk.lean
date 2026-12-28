import CoupleBill
open AntCycle AntTrial Classical Finset Axis Real
noncomputable section
namespace Fuse
variable {R : ℕ} (q : Param) (f : Config R → ℝ) (S : Finset Plane) (t : Plane) (x : ↥S → Bool)
def coord (a : Plane) := (a.1:ℝ) + phi q f (world S t x) a
def unit := 2*((R:ℝ)+2) * sqrt (bill q f S t x)
theorem aggregate_abs (u : Plane) (hu : u ∈ S) (d : Bool) (n : ℕ)
    (hn : n = R ∨ n = R+1) (h : world S t x u = some true)
    (g : world S t x (u+dir d) = some true) :
    |aggregate q f (world S t x) u d n| ≤ ((R:ℝ)+2)*sqrt (bill q f S t x) := by
  unfold aggregate
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ range (n+1-step d), sqrt (bill q f S t x) := by
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      have e := (diff_sq q f _ u d k n h g (by omega)).trans
        (bill_le q f S t x u hu d k n (by omega) hn)
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt e
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      exact_mod_cast (show n+1-step d ≤ R+2 by omega)
theorem edge_abs (u : Plane) (hu : u ∈ S) (d : Bool) (h : world S t x u = some true)
    (g : world S t x (u+dir d) = some true) :
    |coord q f S t x (u+dir d) - coord q f S t x u| ≤ unit q f S t x := by
  have e : ((dir d).1:ℝ) = (step d:ℝ) := by cases d <;> simp [step,dir]
  rw [coord,coord,Prod.fst_add,Int.cast_add,e,
    show ∀ a b c d : ℝ, a+b+c-(a+d)=b+(c-d) by intros; ring,cancel]
  apply (abs_sub _ _).trans
  unfold unit
  rw [mul_assoc,two_mul]
  exact add_le_add (aggregate_abs q f S t x u hu d _ (.inr rfl) h g)
    (aggregate_abs q f S t x u hu d _ (.inl rfl) h g)
theorem unit_nn : 0 ≤ unit q f S t x := by unfold unit; positivity
theorem adjacent (a b : Plane) (ha : a ∈ S) (hb : b ∈ S)
    (h : world S t x a = some true) (g : world S t x b = some true) (e : Near a b) :
    |coord q f S t x a - coord q f S t x b| ≤ unit q f S t x := by
  by_cases z : a = b
  · rw [z,sub_self,abs_zero]; exact unit_nn ..
  have m : (∃ d, b = a+dir d) ∨ (∃ d, a = b+dir d) := by
    obtain ⟨⟨d,l⟩,eq⟩ := jump_exists a b e z
    cases l
    · right; exact ⟨d,by rw [eq]; cases d <;> ext <;> simp [dir,jumps]⟩
    · left; exact ⟨d,by rw [eq]; cases d <;> rfl⟩
  rcases m with ⟨d,rfl⟩|⟨d,rfl⟩
  · rw [abs_sub_comm]; exact edge_abs q f S t x a ha d h g
  · exact edge_abs q f S t x b hb d g h
theorem walk_bound {P : Plane → Prop} {a b : Plane} (h : Simple P a b)
    (g : ∀ z, P z → z ∈ S ∧ world S t x z = some true)
    (A : Finset Plane) (ha : ∀ z, P z → z ∈ A) :
    |coord q f S t x a - coord q f S t x b| ≤ A.card * unit q f S t x := by
  induction h generalizing A with
  | stay =>
    rw [sub_self,abs_zero]
    exact mul_nonneg (by positivity) (unit_nn ..)
  | @step P a y b hp e tail ih =>
    have hy := tail.conn.start.1
    have h₁ := g a hp
    have h₂ := g y hy
    have k := ih (fun z hz => g z hz.1) (A.erase a) (fun z hz => mem_erase.mpr ⟨hz.2,ha z hz.1⟩)
    apply (abs_sub_le _ (coord q f S t x y) _).trans
    apply (add_le_add (adjacent q f S t x a y h₁.1 h₂.1 h₁.2 h₂.2 e) k).trans
    have hc : ((A.erase a).card:ℝ)+1 = A.card := by
      exact_mod_cast card_erase_add_one (ha a hp)
    rw [← hc]; exact le_of_eq (by ring)
end Fuse
#print axioms Fuse.walk_bound

