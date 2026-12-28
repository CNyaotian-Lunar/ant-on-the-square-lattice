import ThreeLaw
open AntCycle AntTrial AntAbe MeasureTheory Axis Finset
noncomputable section
namespace Three
def past (x : ℤ) : Set Plane := {z | z.1 ≤ x}
def run : ℕ → ℤ → ℤ → Ev
  | 0, _, _ => Set.univ
  | k+1,x,y => (ask {(x+1,y)} (ask {(x+2,y)} (ask {(x+3,y)} (run k (x+3) (y)) (ask {(x+2,y+1),(x+3,y+1)} (run k (x+3) (y+1)) (ask {(x+2,y-1),(x+3,y-1)} (run k (x+3) (y-1)) ∅))) (ask {(x+1,y+1),(x+2,y+1),(x+3,y+1)} (run k (x+3) (y+1)) (ask {(x+1,y-1),(x+2,y-1),(x+3,y-1)} (run k (x+3) (y-1)) ∅))) ∅)
def chance (p r : ℝ) := (p^1 * (p^1 * (p^1 * r + (1-p^1) * (p^2 * r + (1-p^2) * (p^2 * r + (1-p^2) * 0))) + (1-p^1) * (p^3 * r + (1-p^3) * (p^3 * r + (1-p^3) * 0))) + (1-p^1) * 0)
def v (p : ℝ) := p^3 + 4*p^4 - 4*p^5 - p^6 + p^8
set_option maxHeartbeats 2000000 in
theorem fresh (q : Param) (k : ℕ) (x y : ℤ) :
    Fresh q (past x) (run k x y) (v q.p ^ k) := by
  induction k generalizing x y with
  | zero => rw [run,pow_zero]; exact done
  | succ k ih =>
    have he : v q.p ^ (k+1) = chance q.p (v q.p^k) := by
      rw [pow_succ]; unfold chance v; ring
    rw [he,run,chance]
    apply test
    · intro z hz; simp at hz; subst z; simp [past]
    · simp
    apply test
    · intro z hz; simp at hz; subst z; simp [past]
    · simp
    apply test
    · intro z hz; simp at hz; subst z; simp [past]
    · simp
    apply (ih _ _).mono
    rintro ⟨u,v⟩ hz; simp [past] at hz ⊢; omega
    apply test
    · intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [past]
    · simp [card_insert_of_notMem,show (x:ℤ)+2 ≠ x+3 by omega]
    apply (ih _ _).mono
    rintro ⟨u,v⟩ hz; simp [past] at hz ⊢; omega
    apply test
    · intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [past] <;> omega
    · simp [card_insert_of_notMem,show (x:ℤ)+2 ≠ x+3 by omega]
    apply (ih _ _).mono
    rintro ⟨u,v⟩ hz; simp [past] at hz ⊢; omega
    exact dead
    apply test
    · intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> simp [past]
    · simp [card_insert_of_notMem,show (x:ℤ)+1 ≠ x+2 by omega,show (x:ℤ)+2 ≠ x+3 by omega,show (x:ℤ)+1 ≠ x+3 by omega]
    apply (ih _ _).mono
    rintro ⟨u,v⟩ hz; simp [past] at hz ⊢; omega
    apply test
    · intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> simp [past] <;> omega
    · simp [card_insert_of_notMem,show (x:ℤ)+1 ≠ x+2 by omega,show (x:ℤ)+2 ≠ x+3 by omega,show (x:ℤ)+1 ≠ x+3 by omega]
    apply (ih _ _).mono
    rintro ⟨u,v⟩ hz; simp [past] at hz ⊢; omega
    exact dead
    exact dead
end Three
