import AntWindows
import RSum
namespace Ant
open Direction
noncomputable section
def pairQ (p : ℚ) (f g : Field) := expect p (fun ω => f ω * g ω)
theorem pairSym (p : ℚ) (f g : Field) : pairQ p f g = pairQ p g f := by
  simp only [pairQ,mul_comm]
theorem undo (d : Direction) (ω : Env) (h : (ω origin && ω (step d)) = true) :
    move (move ω d) (opp d) = ω := by
  have a : tr ω d origin = ω (step d) := by simp [tr,origin]
  have b : tr ω d (step (opp d)) = ω origin := by
    cases d <;> simp [tr,step,opp,origin]
  have t : move ω d = tr ω d := by rw [move,if_pos h]
  rw [t,move,a,b,Bool.and_comm,if_pos h]
  funext y
  cases d <;> simp [tr,opp,step]

theorem pairHop (p : ℚ) (d : Direction) {f g : Field} (hf : cyl f) (hg : cyl g) :
    pairQ p f (fun ω => g (move ω d)) =
      pairQ p g (fun ω => f (move ω (opp d))) +
      expect p (fun ω => gate (opp d) ω * (g ω*f ω)) -
      expect p (fun ω => gate d ω * (g ω*f ω)) := by
  have eq (e : Direction) (a b : Field) (ha : cyl a) (hb : cyl b) :
      pairQ p a (fun ω => b (move ω e)) =
      pairQ p a b + expect p (fun ω => gate e ω * (a ω * b (move ω e))) -
      expect p (fun ω => gate e ω * (a ω*b ω)) := by
    rw [pairQ,pairQ,← esum p (mulC ha hb) (mulC (gateC e) (mulC ha (moveC e hb))),
      ← ediff p (sumC (mulC ha hb) (mulC (gateC e) (mulC ha (moveC e hb))))
        (mulC (gateC e) (mulC ha hb))]
    congr 1
    funext ω
    simp only [move,gate]; split <;> ring
  have bal := balance p d (mulC hg (moveC (opp d) hf))
  have u : (fun ω => gate d ω * (g (move ω d) * f (move (move ω d) (opp d)))) =
      fun ω => gate d ω * (f ω * g (move ω d)) := by
    funext ω
    unfold gate
    split
    · rename_i e
      rw [undo d ω e,mul_comm (g _)]
    · simp
  rw [u] at bal
  rw [eq d f g hf hg,eq _ g f hg hf,pairSym p f g,bal]
  simp only [mul_comm (f _) (g _)]
  ring
theorem pairWalk (p : ℚ) {f g : Field} (hf : cyl f) (hg : cyl g) :
    pairQ p f (walk8 g) = pairQ p (walk8 f) g := by
  have eq (a b : Field) (ha : cyl a) (hb : cyl b) :
      pairQ p a (walk8 b) = 4 * pairQ p a b +
        pairQ p a (fun ω => b (move ω east)) + pairQ p a (fun ω => b (move ω west)) +
        pairQ p a (fun ω => b (move ω north)) + pairQ p a (fun ω => b (move ω south)) := by
    have e := scaleC 4 (mulC ha hb)
    have t (d : Direction) := mulC ha (moveC d hb)
    have u := sumC e (t east)
    have v := sumC u (t west)
    simp only [pairQ,walk8,mul_add,mul_left_comm (a _) (4:ℤ)]
    rw [esum p (sumC v (t north)) (t south),esum p v (t north),esum p u (t west),
      esum p e (t east),escale p 4 (mulC ha hb)]
    norm_num
  rw [pairSym p (walk8 f),eq f g hf hg,eq g f hg hf,pairSym p f g,
    pairHop p east hf hg,pairHop p west hf hg,pairHop p north hf hg,pairHop p south hf hg]
  simp only [opp]
  ring
#print axioms pairWalk
end
end Ant
