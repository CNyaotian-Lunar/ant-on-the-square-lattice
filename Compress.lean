import Std
namespace Ant.Compression
variable {V R : Type}
def powApply (A : V → V) (v : V) : Nat → V
  | 0 => v
  | n+1 => A (powApply A v n)

theorem move (B : V → V → R) (A : V → V)
    (sym : ∀ x y, B (A x) y = B x (A y)) (v : V) (i j : Nat) :
    B (powApply A v i) (powApply A v j) = B v (powApply A v (j+i)) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [powApply, sym]
    change B (powApply A v i) (powApply A v (j+1)) = _
    rw [ih, show j+1+i=j+(i+1) by omega]

theorem compress (B : V → V → R) (A E : V → V)
    (sym : ∀ x y, B (A x) y = B x (A y))
    (proj : ∀ x y, B (E x) y = B x (E y))
    (v : V) (k : Nat) (fixing : ∀ i ≤ k, E (powApply A v i) = powApply A v i)
    (n : Nat) (limit : n ≤ 2*k+1) :
    B v (powApply (E ∘ A ∘ E) v n) = B v (powApply A v n) := by
  let C := E ∘ A ∘ E
  have csym (x y : V) : B (C x) y = B x (C y) := by
    simp only [C,Function.comp_apply]
    rw [proj,sym,proj]
  have same (i : Nat) (h : i ≤ k) : powApply C v i = powApply A v i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [powApply,ih (by omega)]
      change E (A (E (powApply A v i))) = _
      rw [fixing _ (by omega)]
      exact fixing (i+1) h
  change B v (powApply C v n) = _
  by_cases h : n ≤ k
  · rw [same n h]
  · rw [show n = n-k+k by omega, ← move B C csym, ← move B A sym,same k (by omega)]
    by_cases low : n-k ≤ k
    · rw [same _ low]
    · rw [show n-k=k+1 by omega,powApply,show powApply A v (k+1) = A (powApply A v k) from rfl,same k (by omega)]
      simp only [C,Function.comp_apply]
      rw [← proj,fixing k (by omega)]

#print axioms compress
end Ant.Compression
