import ThinBase
namespace Ant.Site
open MeasureTheory
noncomputable section
def splice (q : Finset Point) (ω η : Env) : Env := fun x => if x ∈ q then ω x else η x
def mixed (p : unitInterval) (q : Finset Point) (f : Field) (u v : Marks) : ℝ :=
  f (splice q (config p u) (config p v))
def mixMean (p : unitInterval) (q : Finset Point) (f : Field) (u : Marks) :=
  ∫ v, mixed p q f u v ∂law
def SpliceLaw (p : unitInterval) (q : Finset Point) (f : Field) : Prop :=
  Integrable (evalAt p f) law ∧ (∀ u, Integrable (mixed p q f u) law) ∧
  Integrable (mixMean p q f) law ∧
  (∫ u, mixMean p q f u ∂law) = ∫ u, evalAt p f u ∂law

theorem spliceMono (p : unitInterval) (q : Finset Point) (s : List Point) (b : ℤ) :
    SpliceLaw p q (mono s b) := by
  let S := s.toFinset
  have e (r : unitInterval) (u : Marks) : lit (config r u) s = true ↔ u ∈ allOn r S := by
    simp [lit,config,List.all_eq_true,allOn,Set.mem_pi,S]
  let L := S.filter (fun i => i ∈ q)
  let R := S.filter (fun i => i ∉ q)
  have g (u v : Marks) : lit (splice q (config p u) (config p v)) s = true ↔
      u ∈ allOn p L ∧ v ∈ allOn p R := by
    simp only [lit,List.all_eq_true,splice,allOn,Set.mem_pi,Finset.mem_coe,
      L,R,Finset.mem_filter,S,List.mem_toFinset,Set.mem_Iic]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi.2,config] using h i hi.1,
        fun i hi => by simpa [hi.2,config] using h i hi.1⟩
    · rintro ⟨a,b⟩ i hi
      by_cases z : i ∈ q
      · simpa [z,config] using a i ⟨hi,z⟩
      · simpa [z,config] using b i ⟨hi,z⟩
  have a : evalAt p (mono s b) = (allOn p S).indicator (fun _ => (b:ℝ)) := by
    funext u
    by_cases h : u ∈ allOn p S <;> simp [evalAt,mono,e,h,Set.indicator]
  have d (u : Marks) : mixed p q (mono s b) u =
      (allOn p R).indicator (fun _ => (allOn p L).indicator (fun _ => (b:ℝ)) u) := by
    funext v
    by_cases h : u ∈ allOn p L <;> by_cases j : v ∈ allOn p R <;>
      simp [mixed,mono,g,h,j,Set.indicator]
  have k : mixMean p q (mono s b) =
      (allOn p L).indicator (fun _ => (p:ℝ)^R.card * b) := by
    funext u
    rw [mixMean,d,integral_indicator (measurableOn _ _),setIntegral_const,probOn,smul_eq_mul]
    by_cases h : u ∈ allOn p L <;> simp [Set.indicator,h]
  rw [SpliceLaw,a,k]
  refine ⟨(integrable_const _).indicator (measurableOn _ _),?_,
    (integrable_const _).indicator (measurableOn _ _),?_⟩
  · intro u; rw [d]; exact (integrable_const _).indicator (measurableOn _ _)
  · rw [integral_indicator (measurableOn _ _),setIntegral_const,probOn,
      integral_indicator (measurableOn _ _),setIntegral_const,probOn,smul_eq_mul,smul_eq_mul]
    have parts : L.card + R.card = S.card := by
      have z : Disjoint L R := Finset.disjoint_left.mpr (fun i hi hj =>
        (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2)
      have u : L ∪ R = S := by ext i; simp [L,R]; tauto
      rw [← Finset.card_union_of_disjoint z,u]
    rw [← parts,pow_add,mul_assoc]

theorem spliceLawAll (p : unitInterval) (q : Finset Point) (f : Field) (hf : cyl f) : SpliceLaw p q f := by
  apply cylinderInduction _ (fun s b _ => spliceMono p q s b) _ _ f hf
  · rintro f g ⟨a,b,c,d⟩ ⟨e,t,v,w⟩
    have r : evalAt p (fun ω => f ω + g ω) = fun u =>
        evalAt p f u + evalAt p g u := by funext u; simp [evalAt]
    have z (u : Marks) : mixed p q (fun ω => f ω + g ω) u =
        fun y => mixed p q f u y + mixed p q g u y := by funext y; simp [mixed]
    have j : mixMean p q (fun ω => f ω + g ω) =
        fun u => mixMean p q f u + mixMean p q g u := by
      funext u
      rw [mixMean,z,integral_add (b u) (t u)]
      rfl
    rw [SpliceLaw,r,j]
    refine ⟨a.add e,fun u => ?_,c.add v,?_⟩
    · rw [z]; exact (b u).add (t u)
    · rw [integral_add c v,integral_add a e,d,w]
  · rintro f g ⟨a,b,c,d⟩ ⟨e,t,v,w⟩
    have r : evalAt p (fun ω => f ω - g ω) = fun u =>
        evalAt p f u - evalAt p g u := by funext u; simp [evalAt]
    have z (u : Marks) : mixed p q (fun ω => f ω - g ω) u =
        fun y => mixed p q f u y - mixed p q g u y := by funext y; simp [mixed]
    have j : mixMean p q (fun ω => f ω - g ω) =
        fun u => mixMean p q f u - mixMean p q g u := by
      funext u
      rw [mixMean,z,integral_sub (b u) (t u)]
      rfl
    rw [SpliceLaw,r,j]
    refine ⟨a.sub e,fun u => ?_,c.sub v,?_⟩
    · rw [z]; exact (b u).sub (t u)
    · rw [integral_sub c v,integral_sub a e,d,w]

#print axioms spliceLawAll
end
end Ant.Site
