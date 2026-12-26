import LogDer
namespace Ant.Kaluza
open Finset
noncomputable section
theorem jac (a b : Seq) (r : ℕ → ℚ)
    (d : ∀ i, (r i : ℝ) = a i - a (i+1)) (n : ℕ) :
    times (euler (Xr r)) b (n+1) =
    times (euler a) b n + times a b n - times (euler a) b (n+1) := by
  have shift (f : Seq) (hf : f 0 = 0) :
      times f b (n+1) = ∑ i ∈ range (n+1), f (i+1) * b (n-i) := by
    rw [times,sum_range_succ']
    simp [hf]
  rw [shift (euler (Xr r)) (by simp [euler]),shift (euler a) (by simp [euler])]
  simp only [times,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [euler,Xr,d,Nat.cast_succ]
  ring

theorem complement {r s : ℕ → ℚ} {a b : Seq} (a0 : a 0 = 1)
    (d : ∀ i, (r i : ℝ) = a i - a (i+1))
    (e : ∀ i, (s i : ℝ) = b i - b (i+1))
    (hb : geom r 1 = b) (ha : geom s 1 = a) (n : ℕ) :
    logD r (n+1) + logD s (n+1) = 1 := by
  have c (i : ℕ) : times a b i = 1 := by
    rw [comm,← hb]
    simpa only [times,blend,sub_self,one_mul,zero_add] using bridge a0 d 1 i
  have E (i : ℕ) : times (euler a) b i + times (euler b) a i = (i:ℝ) := by
    have t := congrFun (deriv a b) i
    rw [Pi.add_apply,comm a (euler b)] at t
    rw [← t,euler,c,mul_one]
  rw [logIdentity,logIdentity,hb,ha,jac a b _ d,jac b a _ e,comm b a,c]
  have k := E (n+1)
  rw [Nat.cast_succ] at k
  linarith [E n]
#print axioms complement
end
end Ant.Kaluza
