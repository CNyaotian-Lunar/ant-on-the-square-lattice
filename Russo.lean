import CovBase
namespace Ant.Site
open MeasureTheory
noncomputable section
theorem evalInt (p : unitInterval) {f : Field} (hf : cyl f) : Integrable (evalAt p f) law :=
  (spliceLawAll p ∅ f hf).1
theorem litC (x : Point) {f : Field} (hf : cyl f) : cyl (litAt x f) := by
  obtain ⟨s,h⟩ := hf
  refine ⟨x::s,?_⟩
  intro ω η e
  rw [litAt,litAt,e x (by simp),h ω η (fun i hi => e i (by simp [hi]))]
theorem meanadd (p : unitInterval) {f g : Field} (hf : cyl f) (hg : cyl g) :
    meanAt p (fun ω => f ω + g ω) = meanAt p f + meanAt p g := by
  have e : evalAt p (fun ω => f ω + g ω) = fun u => evalAt p f u + evalAt p g u := by
    funext u; simp [evalAt]
  rw [meanAt,e,integral_add (evalInt p hf) (evalInt p hg)]
  rfl

theorem covadd (p : unitInterval) {f g : Field} (hf : cyl f) (hg : cyl g) (x : Point) :
    covAt p (fun ω => f ω + g ω) x = covAt p f x + covAt p g x := by
  have e : litAt x (fun ω => f ω + g ω) = fun ω => litAt x f ω + litAt x g ω := by
    funext ω; unfold litAt; split <;> simp
  rw [covAt,e,meanadd p (litC x hf) (litC x hg),meanadd p hf hg,covAt,covAt]
  ring
theorem meansub (p : unitInterval) {f g : Field} (hf : cyl f) (hg : cyl g) :
    meanAt p (fun ω => f ω - g ω) = meanAt p f - meanAt p g := by
  have e : evalAt p (fun ω => f ω - g ω) = fun u => evalAt p f u - evalAt p g u := by
    funext u; simp [evalAt]
  rw [meanAt,e,integral_sub (evalInt p hf) (evalInt p hg)]
  rfl

theorem covsub (p : unitInterval) {f g : Field} (hf : cyl f) (hg : cyl g) (x : Point) :
    covAt p (fun ω => f ω - g ω) x = covAt p f x - covAt p g x := by
  have e : litAt x (fun ω => f ω - g ω) = fun ω => litAt x f ω - litAt x g ω := by
    funext ω; unfold litAt; split <;> simp
  rw [covAt,e,meansub p (litC x hf) (litC x hg),meansub p hf hg,covAt,covAt]
  ring

theorem russo (T : Finset Point) (f : Field) (dep : depends T.toList f) : DerivLaw T f := by
  suffices t : cyl f ∧ DerivLaw T f from t.2
  apply supportInd T (fun g => cyl g ∧ DerivLaw T g) _ _ _ f dep
  · exact fun s v _ z => ⟨⟨s,monoDepends s v⟩,monoDeriv T s v z⟩
  · rintro f g ⟨a,F,hf,df⟩ ⟨b,G,hg,dg⟩
    refine ⟨sumC a b,fun x => F x + G x,fun p => ?_,?_⟩
    · dsimp only; rw [hf,hg,meanadd p a b]
    intro p
    obtain ⟨r,u,v⟩ := df p
    obtain ⟨s,t,w⟩ := dg p
    refine ⟨_,u.add t,?_⟩
    simp only [covadd p a b,Finset.sum_add_distrib,← v,← w]
    ring
  · rintro f g ⟨a,F,hf,df⟩ ⟨b,G,hg,dg⟩
    refine ⟨diffC a b,fun x => F x - G x,fun p => ?_,?_⟩
    · dsimp only; rw [hf,hg,meansub p a b]
    intro p
    obtain ⟨r,u,v⟩ := df p
    obtain ⟨s,t,w⟩ := dg p
    refine ⟨_,u.sub t,?_⟩
    simp only [covsub p a b,Finset.sum_sub_distrib,← v,← w]
    ring
#print axioms russo
end
end Ant.Site
