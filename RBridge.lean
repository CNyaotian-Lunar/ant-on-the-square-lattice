import AntWindows
import Mathlib.Data.Real.Archimedean

namespace Ant.BV
noncomputable section

def realMap : Embedding ℝ where
  toR q := (q : ℝ)
  zero := Rat.cast_zero
  one := Rat.cast_one
  add := Rat.cast_add
  mul := Rat.cast_mul
  strict := fun _ _ h => Rat.cast_lt.mpr h

theorem realComplete : complete ℝ := by
  intro f hi hb
  obtain ⟨b,hb⟩ := hb
  have upper : BddAbove (Set.range f) := by
    refine ⟨b,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hb i
  let c := sSup (Set.range f)
  refine ⟨c,?_⟩
  intro ε he
  have low : ∃ i, c - ε < f i := by
    by_contra h
    have h' : c ≤ c - ε := by
      apply csSup_le (Set.range_nonempty f)
      rintro _ ⟨i,rfl⟩
      exact le_of_not_gt (fun e => h ⟨i,e⟩)
    exact (not_le_of_gt (sub_lt_self c he)) h'
  obtain ⟨i,hi'⟩ := low
  refine ⟨i,?_⟩
  intro j hj
  exact ⟨lt_of_lt_of_le hi' (upwards hi i j hj),
    lt_of_le_of_lt (le_csSup upper (Set.mem_range_self j)) (lt_add_of_pos_right c he)⟩

theorem realDense (ε : ℝ) (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ+δ+δ+δ < ε := by
  obtain ⟨y,hy,hy'⟩ := exists_between h
  let δ := y / 2 / 2
  have p : 0 < δ := half_pos (half_pos hy)
  have e : δ+δ = y/2 := add_halves _
  refine ⟨δ,p,?_⟩
  rw [add_assoc (δ+δ),e,add_halves]
  exact hy'

theorem realWindows (c : ℝ) (a b : ℕ → ℝ) (ha : windows a) (hb : windows b)
    (spec : ∀ n s, represents (n+1) s →
      (area s 0 : ℝ) = c + err a n - err b n) :
    tends (fun n => (signedPartial n : ℝ)) c ∧
      ∃ L, tends (massThrough (fun q : ℚ => (q : ℝ))) L :=
  fromWindows realMap realComplete realDense c a b ha hb spec

#print axioms realWindows
end
end Ant.BV
