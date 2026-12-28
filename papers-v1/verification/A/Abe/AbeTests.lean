import AbeMeas
open AntCycle
namespace AntAbe
def left : Square 2 := ⟨(0,0),by simp [panel]⟩
def mid : Square 2 := ⟨(1,0),by norm_num [panel]⟩
def right : Square 2 := ⟨(2,0),by norm_num [panel]⟩

theorem no_wrap : ¬ adjacent left right := by
  norm_num [adjacent,dir,left,right,Prod.ext_iff]

theorem positive : disjointCrossings (1/2) 2 (fun _ => true) := by
  refine ⟨[[left,mid,right]],by norm_num,?_,?_⟩
  · simp only [List.mem_singleton,forall_eq]
    refine ⟨left,[mid,right],rfl,rfl,by norm_num [right],?_,by simp⟩
    rw [List.isChain_cons_cons,List.isChain_cons_cons]
    exact ⟨⟨true,Or.inl (by norm_num [left,mid,dir])⟩,
      ⟨true,Or.inl (by norm_num [mid,right,dir])⟩,by simp⟩
  · norm_num [left,mid,right]
theorem no_repeat : ¬ [[left,mid,right],[left,mid,right]].flatten.Nodup := by simp
end AntAbe
#print axioms AntAbe.positive
#print axioms AntAbe.no_wrap
#print axioms AntAbe.no_repeat
