import SquareAvg
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace SqPath
variable {r : ℕ} (q : Param) (F : Config r → ℝ) (w : Fuse.Field) (u : Plane) (k n : ℕ)
def band := avg q.p (fun x => F (patch w u k n x))
theorem tower (j : ℕ) (hj : j ≤ n) :
    band q (pre q F ((j:ℤ)-k)) w u k n = band q F w u k j := by
  have h (x y : Config r) :
      cut ((j:ℤ)-k) (patch w u k n x) y = patch w u k j (cut ((j:ℤ)-k) x y) := by
    funext z
    unfold Fuse.patch cut Fuse.visible
    by_cases e : z.val.1 ≤ (j:ℤ)-k
    · have v : (0 ≤ z.val.1+k ∧ z.val.1+k ≤ n) ↔ (0 ≤ z.val.1+k ∧ z.val.1+k ≤ j) := by omega
      simp only [e,if_true,v]
    · have v : ¬ (0 ≤ z.val.1+k ∧ z.val.1+k ≤ j) := by omega
      simp only [e,v,if_false]
  unfold band
  rw [← cut_avg q (fun x => F (patch w u k j x)) ((j:ℤ)-k)]
  simp only [pre,h]
  rfl
variable (S : Finset Plane) (t : Plane)
theorem contraction (ht : (n:ℤ) < t.1) :
    avg q.p (fun x => (band q F (Fuse.world S t x) u k n)^2) ≤ avg q.p (fun x => (F x)^2) := by
  apply le_trans (b:=avg q.p (fun x => band q (fun y => (F y)^2) (Fuse.world S t x) u k n))
  · exact avg_mono q.hp.le q.hu.le (fun _ => jensen q _)
  unfold band
  simp only [patch_eq]
  exact le_of_eq ((doubleAvg q (fun z : ↥S ⊕ Offset r → Bool =>
    (F (fun i => z (index S t u k n i)))^2)).trans
    (marginal q.p (fun x => (F x)^2) _ (index_inj S t u k n ht)))
def changeB (x : ↥S → Bool) :=
  band q F (Fuse.world S t x) u k (n+1) - band q F (Fuse.world S t x) u k n
theorem difference (ht : (n:ℤ)+1 < t.1) :
    avg q.p (fun x => (changeB q F u k n S t x)^2) ≤
      normP q F ((n:ℤ)+1-k) - normP q F ((n:ℤ)-k) := by
  rw [← gap q F _ _ (by omega)]
  have e (x : ↥S → Bool) : changeB q F u k n S t x =
      band q (fun y => pre q F ((n:ℤ)+1-k) y - pre q F ((n:ℤ)-k) y)
        (Fuse.world S t x) u k (n+1) := by
    have h := tower q F (Fuse.world S t x) u k (n+1) (n+1) le_rfl
    push_cast at h
    unfold changeB
    rw [← h,← tower q F (Fuse.world S t x) u k (n+1) n (by omega)]
    simp only [band,avg,mul_sub,sum_sub_distrib]
  simp_rw [e]
  exact contraction q _ u k _ S t (by omega)
end SqPath
#print axioms SqPath.difference


