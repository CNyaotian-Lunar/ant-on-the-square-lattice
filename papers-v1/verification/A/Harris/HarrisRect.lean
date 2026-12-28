import HarrisGrid
namespace AntCycle
variable {L : ℕ} {w : V L → Bool} {x y z : Plane}

theorem Path.trans (h : Path w x y) (k : Path w y z) : Path w x z := by
  induction h with
  | stay _ _ => exact k
  | plus a _ d ha hb _ ih => exact .plus a z d ha hb (ih k)
  | minus a _ d ha hb _ ih => exact .minus a z d ha hb (ih k)

theorem Path.symm (h : Path w x y) : Path w y x := by
  induction h with
  | stay a ha => exact .stay a ha
  | plus a _ d ha hb _ ih => exact ih.trans (.minus a a d ha hb (.stay a ha))
  | minus a _ d ha hb _ ih => exact ih.trans (.plus a _ d ha hb (.stay _ hb))

theorem adjacent (h : Near x y) (hx : w (proj L x) = true) (hy : w (proj L y) = true) :
    Path w x y := by
  have e : x = y ∨ y = x+dir true ∨ y = x+dir false ∨ x = y+dir true ∨ x = y+dir false := by
    simp only [Near] at h
    simp [Prod.ext_iff,dir]
    omega
  rcases e with rfl | rfl | rfl | rfl | rfl
  · exact .stay _ hx
  · exact .plus _ _ true hx hy (.stay _ hy)
  · exact .plus _ _ false hx hy (.stay _ hy)
  · exact .minus _ _ true hy hx (.stay _ hy)
  · exact .minus _ _ false hy hx (.stay _ hy)

structure Trace (w : V L → Bool) (n : ℕ) (x : ℕ → Plane) : Prop where
  near : ∀ i < n, Near (x i) (x (i+1))
  good : ∀ i ≤ n, w (proj L (x i)) = true

variable {n : ℕ} {r : ℕ → Plane}
theorem Trace.toPoint (h : Trace w n r) (i : ℕ) (hi : i ≤ n) : Path w (r 0) (r i) := by
  induction i with
  | zero => exact .stay _ (h.good _ hi)
  | succ i ih =>
    exact (ih (by omega)).trans (adjacent (h.near i hi) (h.good i (by omega)) (h.good _ hi))

def periodic (L : ℕ) (r : ℕ → Plane) := fun i => r i + ((L:ℤ),0)

theorem Trace.periodic (h : Trace w n r) : Trace w n (AntCycle.periodic L r) := by
  constructor
  · intro i hi
    have e := h.near i hi
    simp only [AntCycle.periodic,Near,Prod.fst_add,Prod.snd_add] at *
    omega
  · intro i hi
    rw [AntCycle.periodic,period]
    exact h.good i hi

theorem Trace.mono {v : V L → Bool} (h : Trace w n r) (hle : w ≤ v) : Trace v n r := by
  refine ⟨h.near,?_⟩
  intro i hi
  have he := hle (proj L (r i))
  rw [h.good i hi] at he
  exact top_unique he

def rect (a m : ℕ) (d : Bool) (w : V L → Bool) (n : ℕ) (r : ℕ → Plane) : Prop :=
  Trace w n r ∧
  (∀ i ≤ n, (a:ℤ) ≤ (r i).1 ∧ (r i).1 ≤ a + (if d then 2 else 1)*(m:ℤ) ∧
    0 ≤ (r i).2 ∧ (r i).2 ≤ (m:ℤ)) ∧
  (if d then (r 0).1 = a ∧ (r n).1 = a+2*(m:ℤ)
    else (r 0).2 = 0 ∧ (r n).2 = m)

def crossing (a m : ℕ) (d : Bool) (w : V L → Bool) : Prop := ∃ n r, rect a m d w n r

theorem crossing_up (a m : ℕ) (d : Bool) : Increasing (crossing (L:=L) a m d) := by
  rintro w v h ⟨n,r,ht,hr⟩
  exact ⟨n,r,ht.mono h,hr⟩

theorem rect.move {a m : ℕ} {d : Bool} (h : rect a m d w n r) :
    rect (a+L) m d w n (periodic L r) := by
  refine ⟨h.1.periodic,?_,?_⟩
  · intro i hi
    have he := h.2.1 i hi
    simp only [periodic,Prod.fst_add,Prod.snd_add,Nat.cast_add]
    omega
  · have he := h.2.2
    cases d <;> simp [periodic] at he ⊢ <;> omega

theorem intersect {a b m n' : ℕ} {s : ℕ → Plane} (hh : rect a m true w n r)
    (hv : rect b m false w n' s) (hl : a ≤ b) (hu : b ≤ a + m) :
    Path w (r 0) (s 0) := by
  have e := hh.2.2
  have f := hv.2.2
  simp only [if_true, Bool.false_eq_true,if_false] at e f
  have lr : ∀ j ≤ n', (r 0).1 ≤ (s j).1 ∧ (s j).1 ≤ (r n).1 := by
    intro j hj
    have g := hv.2.1 j hj
    simp at g
    omega
  have bt : ∀ i ≤ n, (s 0).2 ≤ (r i).2 ∧ (r i).2 ≤ (s n').2 := by
    intro i hi
    have g := hh.2.1 i hi
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := meet r s n n' hh.1.near hv.1.near lr bt
  have h := hh.1.toPoint i hi
  rw [hij] at h
  exact h.trans (hv.1.toPoint j hj).symm
end AntCycle
#print axioms AntCycle.intersect
