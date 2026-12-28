import SquareWalk
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace SqPath
variable {R : ℕ} (q : Param) (f : Config R → ℝ) (a b : Plane)
theorem winds (ha : a.1 = 0) (hb : b.1 = (R:ℤ)+1)
    (t : Plane) (he : b+dir true = a+t) (x : Config (R+1)) (h : through a b (R+1) x) :
    1 ≤ 16 * ∑ u ∈ offsets (R+1), ∑ d : Bool, edge q f (offsets (R+1)) t x u d := by
  let S := offsets (R+1)
  have ht : t.1 = (R:ℤ)+2 := by
    have g := congrArg Prod.fst he
    simp only [dir,ite_true,Prod.fst_add] at g; omega
  have liveW (z : Plane) (hz : live S x z ∧ 0 ≤ z.1) :
      z ∈ S ∧ world S t x z = some true := by
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hz
    have k := offset_le (R:=R+1) ⟨z,h₁⟩
    have h₄ : z.1 < t.1 := by dsimp only at k; omega
    exact ⟨h₁,by simp [Fuse.world,wrap_id t z h₃ h₄,h₁,h₂]⟩
  have c := Conn.simple h
  have path := length (coord q f S t x) (loadV q f S t x) _ c (fun _ => sqrt_nonneg _) (fun u v hu hv => adj q f S t x u v (liveW u hu).2 (liveW v hv).2) S (fun z hz => (liveW z hz).1)
  have h₁ := liveW _ (Conn.start h)
  have h₂ := liveW _ (Conn.start (Conn.rev h))
  have e := edge_le q f S t x b true h₂.2
    (by rw [he,world_per S t x (by omega)]; exact h₁.2)
  rw [he] at e
  rw [abs_sub_comm] at path
  have g := abs_sub_le (coord q f S t x (a+t)) (coord q f S t x b) (coord q f S t x a)
  have shift : coord q f S t x (a+t) - coord q f S t x a = (R:ℝ)+2 := by
    rw [coord,coord,phi_period q f _ _ _ (world_per S t x (by omega)),Prod.fst_add,ht]
    push_cast; ring
  rw [shift,abs_of_nonneg (by positivity)] at g

  have l : (R:ℝ)+2 ≤ 2 * ∑ z ∈ S, loadV q f S t x z := by
    have nn : 0 ≤ loadV q f S t x a := sqrt_nonneg _
    linarith only [nn,g,path,e]
  have k := cs S (loadV q f S t x)
  have sq (u : Plane) : (loadV q f S t x u)^2 = ∑ d : Bool, edge q f S t x u d :=
    sq_sqrt (sum_nonneg (fun d _ => edge_nn q f S t x u d))
  simp_rw [sq] at k
  have hc : S.card = (2*(R+1)+1)*(2*(R+1)+1) := by
    simp only [S,offsets,card_product,Int.card_Icc]
    congr 1 <;> omega
  have hN : (S.card:ℝ) ≤ 4*((R:ℝ)+2)^2 := by
    rw [hc]; push_cast; nlinarith [show 0 ≤ (R:ℝ) by positivity]
  have f1 := pow_le_pow_left₀ (by positivity) l 2
  rw [mul_pow] at f1
  have f2 := k.trans (mul_le_mul_of_nonneg_right hN (sum_nonneg fun u _ =>
    sum_nonneg fun d _ => edge_nn q f S t x u d))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((R:ℝ)+2)^2)
  change _ ≤ _ * (16 * ∑ u ∈ S, ∑ d : Bool, edge q f S t x u d)
  linarith only [f1,f2]
end SqPath
#print axioms SqPath.winds


