import ShellGain
namespace Ant.Site
open Ant.BV
noncomputable section
theorem bitRise {P : Env → Prop} (h : ∀ i ω, P (put ω i false) → P (put ω i true)) :
    rising (bit P) := by
  intro i ω
  by_cases a : P (put ω i false)
  · simp [pin,bit,a,h i ω a]
  · simp only [pin,bit,if_neg a]; split <;> decide
theorem spanMono {ω η : Env} {b : Bool} {x : Point} {n : ℕ}
    (h : ∀ i, ω i = b → η i = b) : spans b x n ω → spans b x n η := by
  rintro ⟨y,t,r⟩
  exact ⟨y,t.mono h,r⟩
def critMark : unitInterval := ⟨pc,pcSpec.1,pcSpec.2.1⟩
def shellPower (b : Bool) := 0 < massB critMark b ∧
  ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → shellCost critMark b N (B*(N:ℝ)^η)
theorem shellOpen (a : shellPower true) : OpenGain := by
  obtain ⟨u,B,η,r,t,f⟩ := a
  refine ⟨B,η,r,t,?_⟩
  intro n p _ d
  rw [← Nat.cast_succ]
  refine shellGain (brightLocal origin n) (p := p) (q := critMark) (b := true) (x := origin) (n := n+1)
    (Nat.succ_pos n) (by omega) ?_ ?_ d.le u (by positivity) (f _ (Nat.succ_pos n))
  · intro ω ν h
    rwa [litSpan,litSpan] at h
  · apply bitRise
    intro i ω
    rw [← litSpan,← litSpan]
    apply spanMono
    intro j
    by_cases e : j = i <;> simp [put,e]
theorem shellDark (a : shellPower false) : DarkGain := by
  obtain ⟨u,B,η,r,t,f⟩ := a
  refine ⟨B,η,r,t,?_⟩
  intro x n hn p d _
  have h : localEvent (shade x n) (block x (n-1)) := reachLocal x n
  have m : rising (bit (fun ω => ¬shade x n ω)) := by
    apply bitRise
    intro i ω z y
    apply z
    rw [← unlitSpan _ _ _ hn] at y ⊢
    refine spanMono ?_ y
    intro j
    by_cases e : j = i <;> simp [put,e]
  have l (ω ν : Env) (e : spans false x (n-1) ω ↔ spans false x (n-1) ν) :
      (¬shade x n ω) ↔ (¬shade x n ν) := by
    rw [unlitSpan _ _ _ hn,unlitSpan _ _ _ hn] at e
    exact not_congr e
  have w : massB p false ≤ massB critMark false := sub_le_sub_left d.le 1
  have g := shellGain (negLocal h) (show 0 < n by omega) (by omega : n ≤ n-1+1)
    l m w u (K := B*(n:ℝ)^η) (by positivity) (f _ (by omega))
  unfold VarianceGain at *
  rw [(negGain p h).1,(negGain p h).2,sub_sub_cancel,mul_comm (1-prob p (shade x n))] at g
  exact g
theorem byShells (a : shellPower true) (b : shellPower false) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byGains (shellOpen a) (shellDark b)
#print axioms byShells
end
end Ant.Site
