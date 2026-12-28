import ThreeRun
open AntCycle AntTrial AntAbe MeasureTheory Axis Finset
noncomputable section
namespace Three
theorem route (k : ℕ) (x y : ℤ) (w : World) (h : w (x,y) = true) (g : w ∈ run k x y) :
    ∃ j : ℤ, y-k ≤ j ∧ j ≤ y+k ∧ Conn (fun z => w z = true) (x,y) (x+3*k,j) := by
  induction k generalizing x y with
  | zero => exact ⟨y,by simp,by simp,by simpa using (Conn.stay (P:=fun z => w z = true) (x:=(x,y)) h)⟩
  | succ k ih =>
    rw [run] at g
    simp only [ask,Set.mem_union,Set.mem_inter_iff,Set.mem_diff,yes,Set.mem_setOf_eq,
      Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,Set.notMem_empty,false_and,
      or_false] at g
    obtain ⟨a,⟨b,⟨c,hc⟩|⟨(⟨⟨d,e⟩,hd⟩|⟨⟨⟨d,e⟩,hd⟩,_⟩),_⟩⟩|⟨(⟨⟨d,e,f⟩,hd⟩|⟨⟨⟨d,e,f⟩,hd⟩,_⟩),_⟩⟩ := g
    · obtain ⟨j,hj,hj',hc'⟩ := ih _ _ c hc
      rw [show x+3+(3:ℤ)*k=x+3*↑(k+1:ℕ) by omega] at hc'
      exact ⟨j,by omega,by omega,.step h (by unfold Near; dsimp; omega)
        (.step a (by unfold Near; dsimp; omega) (.step b (by unfold Near; dsimp; omega) hc'))⟩
    · obtain ⟨j,hj,hj',hc'⟩ := ih _ _ e hd
      rw [show x+3+(3:ℤ)*k=x+3*↑(k+1:ℕ) by omega] at hc'
      exact ⟨j,by omega,by omega,.step h (by unfold Near; dsimp; omega)
          (.step a (by unfold Near; dsimp; omega) (.step b (by unfold Near; dsimp; omega)
            (.step d (by unfold Near; dsimp; omega) hc')))⟩
    · obtain ⟨j,hj,hj',hc'⟩ := ih _ _ e hd
      rw [show x+3+(3:ℤ)*k=x+3*↑(k+1:ℕ) by omega] at hc'
      exact ⟨j,by omega,by omega,.step h (by unfold Near; dsimp; omega)
          (.step a (by unfold Near; dsimp; omega) (.step b (by unfold Near; dsimp; omega)
            (.step d (by unfold Near; dsimp; omega) hc')))⟩
    · obtain ⟨j,hj,hj',hc'⟩ := ih _ _ f hd
      rw [show x+3+(3:ℤ)*k=x+3*↑(k+1:ℕ) by omega] at hc'
      exact ⟨j,by omega,by omega,.step h (by unfold Near; dsimp; omega)
          (.step a (by unfold Near; dsimp; omega) (.step d (by unfold Near; dsimp; omega)
            (.step e (by unfold Near; dsimp; omega) hc')))⟩
    · obtain ⟨j,hj,hj',hc'⟩ := ih _ _ f hd
      rw [show x+3+(3:ℤ)*k=x+3*↑(k+1:ℕ) by omega] at hc'
      exact ⟨j,by omega,by omega,.step h (by unfold Near; dsimp; omega)
          (.step a (by unfold Near; dsimp; omega) (.step d (by unfold Near; dsimp; omega)
            (.step e (by unfold Near; dsimp; omega) hc')))⟩
end Three
