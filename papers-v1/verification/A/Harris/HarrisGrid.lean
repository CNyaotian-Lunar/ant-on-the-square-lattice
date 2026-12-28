import HarrisEvents
namespace AntCycle
def Near (a b : Plane) : Prop :=
  (a.1 = b.1 ∧ a.2 ≤ b.2+1 ∧ b.2 ≤ a.2+1) ∨
  (a.2 = b.2 ∧ a.1 ≤ b.1+1 ∧ b.1 ≤ a.1+1)
def above (a : Plane) : ℤ := if 0 ≤ a.2 then 1 else 0
def ray (a b : Plane) : ℤ := if 0 < a.1 then above b - above a else 0
def mark (a : Plane) : ℤ := if 0 < a.1 then above a else 0

private theorem right_ray {a b : Plane} (ha : a ≠ 0) (hb : b ≠ 0) (h : Near a b)
    (hx : 0 ≤ a.1) : ray a b = above b - above a := by
  have ha' : a.1 = 0 → a.2 ≠ 0 := fun he hz => ha (Prod.ext he hz)
  have hb' : b.1 = 0 → b.2 ≠ 0 := fun he hz => hb (Prod.ext he hz)
  unfold Near at h
  unfold ray above
  split_ifs <;> omega

private theorem bottom_ray {a b : Plane} (ha : a ≠ 0) (hb : b ≠ 0) (h : Near a b)
    (hy : b.2 ≤ 0) : ray a b = mark b - mark a := by
  have ha' : a.1 = 0 → a.2 ≠ 0 := fun he hz => ha (Prod.ext he hz)
  have hb' : b.1 = 0 → b.2 ≠ 0 := fun he hz => hb (Prod.ext he hz)
  unfold Near at h
  unfold ray mark above
  split_ifs <;> omega

private theorem cell {a b c d : Plane} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : Near a b) (ac : Near a c) (bd : Near b d) (cd : Near c d) (hd : d ≠ 0) :
    ray a b + ray b d = ray a c + ray c d := by
  have split : (0 ≤ a.1 ∧ 0 ≤ b.1 ∧ 0 ≤ c.1) ∨
      (a.1 ≤ 0 ∧ b.1 ≤ 0 ∧ c.1 ≤ 0) ∨
      (a.2 = b.2 ∧ a.2 = c.2 ∧ a.2 = d.2) := by
    unfold Near at *
    omega
  rcases split with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
  · rw [right_ray ha hb ab i,right_ray hb hd bd j,right_ray ha hc ac i,right_ray hc hd cd k]
    omega
  · simp [ray,not_lt.mpr i,not_lt.mpr j,not_lt.mpr k]
  · simp [ray,above,← i,← j,← k]

theorem grid_sum (P : ℕ → ℕ → Plane) (n m : ℕ)
    (hn : ∀ i < n, ∀ j ≤ m, Near (P i j) (P (i+1) j))
    (hm : ∀ i ≤ n, ∀ j < m, Near (P i j) (P i (j+1)))
    (hz : ∀ i ≤ n, ∀ j ≤ m, P i j ≠ 0) :
    (∑ i ∈ Finset.range n, ray (P i 0) (P (i+1) 0)) +
      (∑ j ∈ Finset.range m, ray (P n j) (P n (j+1))) =
    (∑ j ∈ Finset.range m, ray (P 0 j) (P 0 (j+1))) +
      (∑ i ∈ Finset.range n, ray (P i m) (P (i+1) m)) := by
  let H := fun i j => ray (P i j) (P (i+1) j)
  let Vt := fun i j => ray (P i j) (P i (j+1))
  have eq (j) (hj : j < m) :
      (∑ i ∈ Finset.range n, (H i j - H i (j+1))) =
      ∑ i ∈ Finset.range n, (Vt i j - Vt (i+1) j) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have e := cell (hz i h.le j hj.le) (hz (i+1) h j hj.le) (hz i h.le (j+1) hj)
      (hn i h j hj.le) (hm i h.le j hj) (hm (i+1) h j hj) (hn i h (j+1) hj)
      (hz (i+1) h (j+1) hj)
    dsimp [H,Vt]
    omega
  have es := Finset.sum_congr (s₁ := Finset.range m) rfl (fun j hj => eq j (Finset.mem_range.mp hj))
  rw [Finset.sum_comm] at es
  have left (i : ℕ) := Finset.sum_range_sub' (H i) m
  have right (j : ℕ) := Finset.sum_range_sub' (fun i => Vt i j) n
  simp only [left,right] at es
  simp only [Finset.sum_sub_distrib,H,Vt] at es
  omega

theorem zero_grid (P : ℕ → ℕ → Plane) (n m : ℕ)
    (hn : ∀ i < n, ∀ j ≤ m, Near (P i j) (P (i+1) j))
    (hm : ∀ i ≤ n, ∀ j < m, Near (P i j) (P i (j+1)))
    (left : ∀ j ≤ m, (P 0 j).1 ≤ 0) (right : ∀ j ≤ m, 0 ≤ (P n j).1)
    (high : ∀ i ≤ n, 0 ≤ (P i 0).2) (low : ∀ i ≤ n, (P i m).2 ≤ 0) :
    ∃ i ≤ n, ∃ j ≤ m, P i j = 0 := by
  by_contra hz
  push_neg at hz
  have h := grid_sum P n m hn hm hz
  have h1 : (∑ i ∈ Finset.range n, ray (P i 0) (P (i+1) 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have e := Finset.mem_range.mp hi
    simp [ray,above,high i e.le,high (i+1) e]
  have h2 : (∑ j ∈ Finset.range m, ray (P 0 j) (P 0 (j+1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact if_neg (not_lt.mpr (left j (Finset.mem_range.mp hj).le))
  have h3 : (∑ j ∈ Finset.range m, ray (P n j) (P n (j+1))) =
      above (P n m) - above (P n 0) := by
    refine Eq.trans ?_ (Finset.sum_range_sub (fun j => above (P n j)) m)
    apply Finset.sum_congr rfl
    intro j hj
    have e := Finset.mem_range.mp hj
    exact right_ray (hz n le_rfl j e.le) (hz n le_rfl (j+1) e) (hm n le_rfl j e) (right j e.le)
  have h4 : (∑ i ∈ Finset.range n, ray (P i m) (P (i+1) m)) =
      mark (P n m) - mark (P 0 m) := by
    refine Eq.trans ?_ (Finset.sum_range_sub (fun i => mark (P i m)) n)
    apply Finset.sum_congr rfl
    intro i hi
    have e := Finset.mem_range.mp hi
    exact bottom_ray (hz i e.le m le_rfl) (hz (i+1) e m le_rfl) (hn i e m le_rfl) (low (i+1) e)
  have he : mark (P n m) = above (P n m) := by
    have hne : (P n m).1 = 0 → (P n m).2 ≠ 0 :=
      fun e f => hz n le_rfl m le_rfl (Prod.ext e f)
    have a := right m le_rfl
    have b := low n le_rfl
    unfold mark above
    split_ifs <;> omega
  rw [h1,h2,h3,h4,he,show mark (P 0 m) = 0 from if_neg (not_lt.mpr (left m le_rfl)),
    show above (P n 0) = 1 from if_pos (high n le_rfl)] at h
  omega

theorem meet (x y : ℕ → Plane) (n m : ℕ)
    (hx : ∀ i < n, Near (x i) (x (i+1))) (hy : ∀ j < m, Near (y j) (y (j+1)))
    (lr : ∀ j ≤ m, (x 0).1 ≤ (y j).1 ∧ (y j).1 ≤ (x n).1)
    (bt : ∀ i ≤ n, (y 0).2 ≤ (x i).2 ∧ (x i).2 ≤ (y m).2) :
    ∃ i ≤ n, ∃ j ≤ m, x i = y j := by
  have h := zero_grid (fun i j => x i - y j) n m
  simp only [sub_eq_zero, Prod.fst_sub, Prod.snd_sub, sub_nonpos, sub_nonneg] at h
  apply h _ _ (fun j hj => (lr j hj).1) (fun j hj => (lr j hj).2)
    (fun i hi => (bt i hi).1) (fun i hi => (bt i hi).2)
  · intro i hi j _
    have e := hx i hi
    simp only [Near,Prod.fst_sub,Prod.snd_sub] at *
    omega
  · intro i _ j hj
    have e := hy j hj
    simp only [Near,Prod.fst_sub,Prod.snd_sub] at *
    omega
end AntCycle
#print axioms AntCycle.meet
