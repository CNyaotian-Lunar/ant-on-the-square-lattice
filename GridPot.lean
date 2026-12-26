import BottomStop
namespace Ant.Site.Grid
noncomputable section
structure Box where
  l : ℤ
  r : ℤ
  d : ℤ
  t : ℤ
def inside (B : Box) (i : Point) := B.l ≤ i.1 ∧ i.1 ≤ B.r ∧ B.d ≤ i.2 ∧ i.2 ≤ B.t
def Curl (B : Box) (g : Point → Point → ℤ) :=
  ∀ x y : ℤ, B.l ≤ x → x < B.r → B.d ≤ y → y < B.t →
    g (x,y) (x+1,y) + g (x+1,y) (x+1,y+1) =
    g (x,y) (x,y+1) + g (x,y+1) (x+1,y+1)
def prim (a : ℤ) (f : ℤ → ℤ) (x : ℤ) :=
  ∑ j ∈ Finset.range (x-a).toNat, f (a+j)
theorem step {a x : ℤ} (f : ℤ → ℤ) (h : a ≤ x) : prim a f (x+1) = prim a f x + f x := by
  unfold prim
  rw [show (x+1-a).toNat = (x-a).toNat+1 by omega,Finset.sum_range_succ,
      show a+((x-a).toNat:ℤ) = x by omega]
def pot (B : Box) (g : Point → Point → ℤ) (i : Point) :=
  prim B.l (fun x => g (x,B.d) (x+1,B.d)) i.1 +
  prim B.d (fun y => g (i.1,y) (i.1,y+1)) i.2
variable {B : Box} {g : Point → Point → ℤ}
theorem up (B : Box) (g : Point → Point → ℤ) (x y : ℤ) (h : B.d ≤ y) :
    pot B g (x,y+1) - pot B g (x,y) = g (x,y) (x,y+1) := by
  simp only [pot,step _ h]; ring
theorem across (h : Curl B g) (x y : ℤ) (l : B.l ≤ x) (r : x < B.r)
    (d : B.d ≤ y) (t : y ≤ B.t) :
    pot B g (x+1,y) - pot B g (x,y) = g (x,y) (x+1,y) := by
  induction y, d using Int.le_induction with
  | base =>
    simp only [pot,step _ l]
    simp [prim]
  | succ y d ih =>
    have a := up B g x y d
    have b := up B g (x+1) y d
    linarith only [a,b,ih (by omega),h x y l r d (by omega)]
theorem grad (h : Curl B g) (rev : ∀ x y, g x y = -g y x)
    {i j : Point} (a : inside B i) (b : inside B j) (e : adj i j) :
    pot B g j - pot B g i = g i j := by
  obtain ⟨x,y⟩ := i
  obtain ⟨u,v⟩ := j
  simp only [inside,adj] at a b e
  have s : (u = x+1 ∧ v = y) ∨ (u = x ∧ v = y+1) ∨ (x = u+1 ∧ v = y) ∨ (u = x ∧ y = v+1) := by omega
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact across h _ _ (by omega) (by omega) (by omega) (by omega)
  · exact up B g _ _ (by omega)
  · rw [rev,← across h u v (by omega) (by omega) (by omega) (by omega)]; ring
  · rw [rev,← up B g u v (by omega)]; ring
#print axioms grad
end
end Ant.Site.Grid
