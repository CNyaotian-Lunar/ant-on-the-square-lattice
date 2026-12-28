import HarrisRect
namespace AntCycle
variable {L k m R : ℕ}

def tile (k m : ℕ) (j : Fin k × Bool) (w : V L → Bool) := crossing (j.1.val * m) m j.2 w

theorem chain {w : V L → Bool} (hk : 0 < k) (hl : k*m=L)
    (hc : ∀ j, tile k m j w) : Connect w := by
  have first (d : Bool) : crossing 0 m d w := by
    simpa [tile] using hc (⟨0,hk⟩,d)
  have vert (i : ℕ) (hi : i ≤ k) : crossing (i*m) m false w := by
    rcases hi.eq_or_lt with rfl | h
    · obtain ⟨n,r,hr⟩ := first false
      rw [hl]
      exact ⟨n,periodic L r,by simpa using hr.move⟩
    · exact hc (⟨i,h⟩,false)
  obtain ⟨n,r,hr⟩ := first true
  have reach (i : ℕ) (hi : i ≤ k) : ∀ j s, rect (i*m) m true w j s → Path w (r 0) (s 0) := by
    induction i with
    | zero =>
      intro j s hs
      obtain ⟨v,t,ht⟩ := first false
      rw [zero_mul] at hs
      exact (intersect hr ht le_rfl (Nat.zero_le _)).trans
        (intersect hs ht le_rfl (Nat.zero_le _)).symm
    | succ i ih =>
      intro j s hs
      obtain ⟨a,u,hu⟩ := hc (⟨i,hi⟩,true)
      change rect (i*m) m true w a u at hu
      obtain ⟨v,t,ht⟩ := vert (i+1) hi
      have he := intersect hu ht (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul])
      exact (ih (by omega) a u hu).trans (he.trans (intersect hs ht le_rfl (by omega)).symm)
  refine ⟨r 0,reach k le_rfl n (periodic L r) ?_⟩
  rw [hl]
  simpa using hr.move

variable [NeZero L] {p b : ℝ}
theorem block_product (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ j, b ≤ prob p (tile (L:=L) k m j)) :
    b ^ (2*k) ≤ prob p (fun w : V L → Bool => ∀ j, tile k m j w) := by
  simpa [Fintype.card_prod,mul_comm] using
    many_events hp hu hb (tile (L:=L) k m) (fun _ => crossing_up _ _ _) hm

theorem periodic_lower (hk : 0 < k) (hl : k*m=L)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ j, b ≤ prob p (tile (L:=L) k m j)) :
    b ^ (2*k) ≤ prob p (Connect (L:=L)) :=
  (block_product hp hu hb hm).trans (prob_mono hp hu (fun _ => chain hk hl))

theorem periodic_energy (hk : 0 < k) (hl : k*m=L) (hr : 2*R+2 < L)
    (hp : 0 < p) (hu : p ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ j, b ≤ prob p (tile (L:=L) k m j)) (F : (Offset R → Bool) → ℝ) :
    b ^ (2*k) ≤ (L:ℝ)^2 * p^2 * rho p F :=
  (periodic_lower hk hl hp.le hu hb hm).trans (P1 hr hp hu F)
end AntCycle
#print axioms AntCycle.periodic_energy
#check AntCycle.periodic_lower
