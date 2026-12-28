import WindowRadial
open AntCycle AntTrial Classical Finset
noncomputable section
namespace Axis
variable {R : ℕ}
def piece (w : Offset R → Bool) := (offsets R).filter (fun z => access (offsets R) 0 z w)
def center (w : Offset R → Bool) := bary (piece w)
theorem central (w : Offset R → Bool) : |center w| ≤ (R:ℝ) := by
  by_cases h : (piece w).card = 0
  · simp [center,bary,h]
  have hp : 0 < ((piece w).card:ℝ) := by positivity
  rw [center,bary,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ piece w, (R:ℝ) := by
      apply sum_le_sum
      intro i hi
      have g := in_box.mp (mem_filter.mp hi).1
      unfold spanBox at g
      have e : |i.1| ≤ (R:ℤ) := by rw [← Int.natCast_natAbs]; omega
      exact_mod_cast e
    _ = _ := by simp [mul_comm]
theorem restricted {P : Plane → Prop} {a b : Plane} (h : Conn P a b)
    (g : ∀ i, Conn P a i → dist a i ≤ R) :
    Conn (fun i => P i ∧ dist a i ≤ R) a b := by
  suffices hh : ∀ x y, Conn P x y → Conn P a x → Conn (fun i => P i ∧ dist a i ≤ R) x y from
    hh a b h (.stay h.start)
  intro x y t
  induction t with
  | stay e => exact fun l => .stay ⟨e,g _ l⟩
  | step e k b ih => exact fun l => .step ⟨e,g _ l⟩ k (ih (l.join (.step e k (.stay b.start))))
theorem piece_iff {S : Finset Plane} {a : Plane} (x : ↥S → Bool) (w : Offset R → Bool)
    (hw : ∀ i : Offset R, live S x (i.val+a) ↔ w i = true)
    (hb : ¬ray S a (R+1) x) (z : Plane) :
    z ∈ piece w ↔ access S a (z+a) x := by
  have bound (i : Plane) (h : Conn (live S x) a i) : dist a i ≤ R := by
    by_contra! t
    obtain ⟨j,hj,k⟩ := cut a (R+1) h (by simp) t
    exact hb ⟨j,hj,k.mono fun _ g => g.1⟩
  rw [piece,mem_filter]
  constructor
  · rintro ⟨_,h⟩
    have g := Conn.map (Q:=live S x) h (fun i => i+a)
      (by simp only [Near,Prod.fst_add,Prod.snd_add]; intros; omega)
      (by rintro i ⟨hi,e⟩; exact (hw ⟨i,hi⟩).mpr e)
    simpa [access] using g
  · intro h
    have g := (restricted h bound).map (Q:=live (offsets R) w) (fun i => i-a)
      (by simp only [Near,Prod.fst_sub,Prod.snd_sub]; intros; omega)
      (by
        rintro i ⟨hi,e⟩
        refine ⟨in_box.mpr e,(hw ⟨i-a,in_box.mpr e⟩).mp ?_⟩
        simpa using hi)
    have ht := bound _ h
    simp only [dist,add_sub_cancel_right] at ht
    exact ⟨in_box.mpr ht,by simpa [access] using g⟩
theorem live_eq {S : Finset Plane} (x : ↥S → Bool) (i : ↥S) : live S x i.val ↔ x i = true :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨i.property,h⟩⟩
theorem zero_cost (d : Bool) (x : Offset (R+1) → Bool)
    (h : ¬ray (offsets (R+1)) 0 (R+1) x)
    (g : ¬ray (offsets (R+1)) (dir d) (R+1) x) :
    planeCost (@center R) d x = 0 := by
  unfold planeCost
  split
  · rename_i hop
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp hop
    let s := piece (R:=R) (fun i => x (inside i))
    have h₀ := (live_eq x (inside (origin R))).mpr h₁
    have hz : live (offsets (R+1)) x (dir d) := by
      have t : live (offsets (R+1)) x (dir d + 0) := (live_eq x (along d (origin R))).mpr h₂
      simpa using t
    have conn : access (offsets (R+1)) 0 (dir d) x :=
      .step h₀ (by cases d <;> norm_num [Near,dir]) (.stay hz)
    have hs (z : Plane) : z ∈ s ↔ access (offsets (R+1)) 0 z x := by
      simpa [s] using piece_iff x (R:=R) (fun i => x (inside i))
        (fun i => by rw [add_zero]; exact live_eq x (inside i)) h z
    have e : piece (R:=R) (fun i => x (along d i)) = s.map (move (dir d)).toEmbedding := by
      ext z
      rw [piece_iff x _ (a:=dir d) (fun i => by rw [add_comm i.val (dir d)]; exact live_eq x (along d i)) g,
        mem_map_equiv]
      change _ ↔ z+dir d ∈ s
      rw [hs]
      exact ⟨fun t => Conn.join conn t,fun t => Conn.join (Conn.rev conn) t⟩
    have hp : 0 < (s.card:ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨0,(hs 0).mpr (.stay h₀)⟩ : 0 < s.card)
    rw [show (if d then (1:ℝ) else 0) = ((dir d).1:ℝ) by cases d <;> simp [dir],center,e]
    change (_ + (bary _ - bary s))^2 = (0:ℝ)
    simp only [bary,card_map,sum_map]
    have ev (z : Plane) : (((move (dir d)).toEmbedding z).1:ℝ) = (z.1:ℝ) - (dir d).1 := by
      exact Int.cast_sub _ _
    simp only [ev,sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp
    ring
  · rfl
end Axis
#print axioms Axis.zero_cost

