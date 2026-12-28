import Curl
open AntW AntFlow AntPair
noncomputable section
namespace AntConstruct
variable {N R D : ℕ}

def J (N : ℕ) : ArrayJ := fun d s => if s.card ≤ N then A s d 0 else 0

lemma restore (s : Shape) (hs : s.card ≤ N) (d : Bool) (x : Site) :
    K (J N) s d x = A s d x := by
  rw [K,J,if_pos ((viewSize s x d).trans hs),trim,
    dropEnd _ (Or.inr (zero_add _).symm),dropEnd _ (Or.inl rfl)]
  simpa using shiftA s d x x

lemma empty (N : ℕ) (d : Bool) : J N d ∅ = if d then 1 else 0 := by
  cases d <;> simp [J,A,alt,curl,heightEmpty,L,U,step]

theorem feasible (h : N ≤ R) : Feasible N R (J N) := by
  constructor
  · exact empty N true
  · intro d t _ _ ht hn p hp
    rw [J,if_pos ht] at hn
    constructor
    · by_contra hh
      exact hn (vanish (ht.trans h) hp (q:=0) (Or.inl rfl) (by simpa using hh))
    · by_contra hh
      exact hn (vanish (ht.trans h) hp (Or.inr (zero_add _).symm) hh)
  · intro s hs x
    simp only [restore s hs]
    exact divA s x

theorem exists_iff : (flows N R).Nonempty ↔ N ≤ R := by
  constructor
  · rintro ⟨_,j,h,_,_⟩
    exact necessary h
  exact fun h => ⟨_,J N,feasible h,empty N false,rfl⟩

theorem paired (ha : (potentials N D).Nonempty) (hr : N ≤ R) :
    1 ≤ sInf (potentials N D) * sInf (flows N R) :=
  optima ha (exists_iff.mpr hr)

theorem bound (hn : 0 < N) (hr : N ≤ R) :
    (2:ℝ)^N / AntExact.D R N ≤ sInf (flows N R) :=
  optimumLower hn (exists_iff.mpr hr)
#print axioms exists_iff
#print axioms paired
#print axioms bound
end AntConstruct
