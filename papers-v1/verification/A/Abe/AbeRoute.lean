import AbeEdge
open AntCycle
namespace AntAbe
variable {n : ℕ} {w : V (n+1) → Bool}
theorem route (x : Square n) (t : List (Square n))
    (hc : (x::t).IsChain adjacent) (ho : ∀ y ∈ x::t, w (emb y) = true)
    (hd : (x::t).Nodup) :
    ∃ l : List (Arc (n+1)), Walk w (emb x) l (emb ((x::t).getLast (by simp))) ∧
      (∀ a ∈ l, flat a) ∧ (l.map Prod.fst).Nodup ∧
      ∀ e ∈ l.map Prod.fst, covered (x::t) e := by
  induction t generalizing x with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons y t ih =>
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨l,hl,hf,hn,hs⟩ := ih y hc.2 (fun z hz => ho z (List.mem_cons_of_mem _ hz)) hd
    obtain ⟨a,ha,hb,hop,hflat⟩ := edge hc.1 (ho x (by simp)) (ho y (by simp))
    refine ⟨a::l,⟨ha,hop,?_⟩,?_,?_,?_⟩
    · rw [hb,List.getLast_cons_cons]
      exact hl
    · simpa only [List.forall_mem_cons] using And.intro hflat hf
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨fun he => hx ?_,hn⟩
      have h : emb x ∈ (y::t).map emb := by
        rw [← ha,src]
        split
        · exact (hs _ he).1
        · exact (hs _ he).2
      obtain ⟨z,hz,heq⟩ := List.mem_map.mp h
      exact emb_inj n heq ▸ hz
    · intro e he
      rw [List.map_cons,List.mem_cons] at he
      rcases he with rfl|h
      · unfold covered
        unfold src at ha
        unfold dst at hb
        cases ha' : a.2 <;> simp [ha'] at ha hb <;> simp [ha,hb]
      · exact ⟨List.mem_cons_of_mem _ (hs _ h).1,List.mem_cons_of_mem _ (hs _ h).2⟩

theorem one {l : List (Square n)} (hc : crossing (w ∘ emb) l) (hd : l.Nodup) :
    ∃ t, leftRight w t ∧ (t.map Prod.fst).Nodup ∧
      ∀ e ∈ t.map Prod.fst, e.1 ∈ l.map emb := by
  obtain ⟨x,xs,rfl,hx,hy,hs,ho⟩ := hc
  obtain ⟨t,ht,hf,hn,he⟩ := route x xs hs ho hd
  refine ⟨t,⟨_,_,?_,?_,ht,hf⟩,hn,fun e h => (he e h).1⟩
  · exact_mod_cast (coord x).1.trans hx
  · exact_mod_cast (coord _).1.trans hy

theorem many (ps : List (List (Square n))) (hc : ∀ l ∈ ps, crossing (w ∘ emb) l)
    (hd : ps.flatten.Nodup) :
    ∃ ts : List (List (Arc (n+1))), ts.length = ps.length ∧ (∀ t ∈ ts, leftRight w t) ∧
      (ts.flatten.map Prod.fst).Nodup ∧
      ∀ e ∈ ts.flatten.map Prod.fst, e.1 ∈ ps.flatten.map emb := by
  induction ps with
  | nil => exact ⟨[],by simp⟩
  | cons l ls ih =>
    rw [List.flatten_cons,List.nodup_append] at hd
    obtain ⟨t,ht,hn,he⟩ := one (hc l (by simp)) hd.1
    obtain ⟨ts,hlen,hts,hnd,hes⟩ := ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) hd.2.1
    refine ⟨t::ts,by simp [hlen],by simpa only [List.forall_mem_cons] using And.intro ht hts,?_,?_⟩
    · rw [List.flatten_cons,List.map_append,List.nodup_append]
      refine ⟨hn,hnd,?_⟩
      rintro a ha b hb rfl
      obtain ⟨x,hx,hx'⟩ := List.mem_map.mp (he _ ha)
      obtain ⟨y,hy,hy'⟩ := List.mem_map.mp (hes _ hb)
      exact hd.2.2 _ hx _ hy (emb_inj n (hx'.trans hy'.symm))
    · simp only [List.flatten_cons,List.map_append,List.mem_append]
      exact fun e h => h.imp (he e) (hes e)

theorem to_channels {η : ℝ} (h : disjointCrossings η n (w ∘ emb)) :
    channels η n w := by
  obtain ⟨ps,hp,hc,hd⟩ := h
  obtain ⟨ts,hl,ht,hn,_⟩ := many ps hc hd
  exact ⟨ts,by rwa [hl],ht,hn⟩
end AntAbe
#print axioms AntAbe.to_channels
