import TorusLaw
namespace AntCycle
noncomputable section
variable {R L : ℕ}

def ends (R : ℕ) (d : Bool) (i : Bool) : Offset (R+1) :=
  if i then along d (origin R) else inside (origin R)

theorem distinct (R : ℕ) (d : Bool) : Function.Injective (ends R d) := by
  intro i j h
  have he := congrArg Subtype.val h
  cases d <;> cases i <;> cases j <;> simp [ends,inside,along,origin,dir] at he ⊢

def both (x : Bool → Bool) : ℝ := if x false && x true then 1 else 0

theorem open_mass (p : ℝ) (R : ℕ) (d : Bool) :
    avg p (fun x => both (fun i => x (ends R d i))) = p^2 := by
  rw [marginal p both _ (distinct R d)]
  have h : ∀ x, both x = if x = (fun _ => true) then 1 else 0 := by
    intro x
    by_cases he : x = (fun _ => true)
    · simp [he,both]
    have hn : ¬(x false = true ∧ x true = true) := by
      intro hx
      apply he
      funext i
      cases i
      · exact hx.1
      · exact hx.2
    simp [both,hn,he]
  simp [avg,h,mul_ite,mass,bit,sq]

def conditional (p : ℝ) (F : (Offset R → Bool) → ℝ) (d : Bool) :=
  avg p (planeCost F d) / avg p (fun x => both (fun i => x (ends R d i)))
def rho (p : ℝ) (F : (Offset R → Bool) → ℝ) := ∑ d, conditional p F d

theorem expected [NeZero L] (hl : 2*R+2 < L) (p : ℝ) (hp : 0 < p)
    (F : (Offset R → Bool) → ℝ) :
    avg p (fun w : V L → Bool => total w (localPot F w)) = (L:ℝ)^2 * p^2 * rho p F := by
  have h (v : V L) (d : Bool) :
      (∑ w, mass p w * cost w (localPot F w) (v,d)) = p^2 * conditional p F d := by
    unfold conditional
    rw [open_mass,mul_div_cancel₀ _ (pow_pos hp _).ne']
    exact mean_edge hl p F v d
  unfold avg total
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [h, ← Finset.mul_sum,Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
  unfold rho
  ring

open Classical in
def prob [NeZero L] (p : ℝ) (A : (V L → Bool) → Prop) : ℝ :=
  avg p (fun w => if A w then 1 else 0)

theorem event_bound [NeZero L] (hl : 2*R+2 < L) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (F : (Offset R → Bool) → ℝ) (A : (V L → Bool) → Prop) (h : ∀ w, A w → Connect w) :
    prob p A ≤ (L:ℝ)^2 * p^2 * rho p F := by
  classical
  rw [← expected hl p hp F]
  unfold prob avg
  apply Finset.sum_le_sum
  intro w _
  have hm : 0 ≤ mass p w := by
    apply Finset.prod_nonneg
    intro i _
    unfold bit
    split
    · exact hp.le
    · exact sub_nonneg.mpr hp1
  apply mul_le_mul_of_nonneg_left _ hm
  dsimp only
  split
  · exact local_bound F (h w (by assumption))
  · exact Finset.sum_nonneg (fun e _ => nonneg w _ e)

theorem P1 [NeZero L] (hl : 2*R+2 < L) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (F : (Offset R → Bool) → ℝ) :
    prob p (Connect (L:=L)) ≤ (L:ℝ)^2 * p^2 * rho p F :=
  event_bound hl hp hp1 F _ (fun _ h => h)
end
end AntCycle
#print axioms AntCycle.P1
#print axioms AntCycle.open_mass
#check AntCycle.event_bound
