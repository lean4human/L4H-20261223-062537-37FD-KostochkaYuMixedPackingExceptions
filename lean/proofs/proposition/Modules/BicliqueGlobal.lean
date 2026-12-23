import BicliqueTransfer

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

def HasBiclique (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop :=
  ∃ A B : Finset V, A.card = G.maxDegree ∧ B.card = G.maxDegree ∧
    x ∈ A ∧ BicliqueBlock G A B

omit [Nonempty V] in
theorem has_biclique_neighbor {x y : V} (hx : HasBiclique G x) (hxy : G.Adj x y) :
    HasBiclique G y := by
  obtain ⟨A,B,ac,bc,xa,hb⟩ := hx
  have hy : y ∈ B :=
    (mem_union.mp (hb.2.1 x (mem_union_left _ xa) y hxy)).resolve_left
      (fun ya => hb.2.2.2.1 x xa y ya hxy)
  exact ⟨B,A,bc,ac,hy,biclique_symm G hb⟩

theorem at_conflict_biclique {f : V ≃ V} {u v : V}
    (hf : UniqueConflict G H f u v) (hn : ¬Packs G H)
    (h : 2 * G.maxDegree * H.maxDegree ≤ Fintype.card V)
    (hd : ∀ u v, G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H)
    (hG : 2 ≤ G.maxDegree) (hH : 2 ≤ H.maxDegree)
    {A B : Finset V} (hb : BicliqueBlock H A B) (hu : f u ∈ A) (hv : f v ∈ B)
    (ac : A.card = H.maxDegree) :
    ∃ C D : Finset V, C.card = G.maxDegree ∧ D.card = G.maxDegree ∧
      u ∈ C ∧ v ∈ D ∧ BicliqueBlock G C D := by
  rcases edge_component_form G H hn h hd hf.1 with
    ⟨C,cc,uC,vC,hC⟩ | hb'
  · exact (conflict_clique_biclique_false G H hf hn h hG hH hb hC hu hv ac uC vC cc).elim
  · exact hb'

theorem all_vertices_biclique {f : V ≃ V} {u v : V}
    (hf : UniqueConflict G H f u v) (hn : ¬Packs G H)
    (h : 2 * G.maxDegree * H.maxDegree ≤ Fintype.card V)
    (hdG : ∀ u v, G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H)
    (hdH : ∀ u v, H.Adj u v → Packs G (H.deleteEdges {s(u,v)}))
    (hG : 2 ≤ G.maxDegree) (hH : 2 ≤ H.maxDegree)
    {A B : Finset V} (hb : BicliqueBlock H A B) (hu : f u ∈ A) (hv : f v ∈ B)
    (ac : A.card = H.maxDegree) (bc : B.card = H.maxDegree) :
    ∀ w, HasBiclique G w := by
  have h' : 2 * H.maxDegree * G.maxDegree ≤ Fintype.card V := by
    calc _ = 2 * G.maxDegree * H.maxDegree := by ring
         _ ≤ _ := h
  have hn' : ¬Packs H G := fun p => hn (pack_symm p)
  have hdH' : ∀ a b, H.Adj a b → Packs (H.deleteEdges {s(a,b)}) G :=
    fun a b hab => pack_symm (hdH a b hab)
  obtain ⟨C,D,cc,dc,uC,vD,hCD⟩ :=
    at_conflict_biclique G H hf hn h hdG hG hH hb hu hv ac
  have base (x : V) (hx : f x ∈ A ∪ B) : HasBiclique G x :=
    biclique_opposite_blocks G H hf hn h hdG hG hH hb hu hv ac bc x hx
  have hfi := inv_conflict G H hf
  have fiu : f.symm (f u) ∈ C := by simpa using uC
  have fiv : f.symm (f v) ∈ D := by simpa using vD
  intro w
  by_cases wb : f w ∈ A ∪ B
  · exact base w wb
  by_cases wu : w = u
  · exact (wb (wu ▸ mem_union_left _ hu)).elim
  by_cases wv : w = v
  · exact (wb (wv ▸ mem_union_right _ hv)).elim
  rcases reach_regular G H hf hn h wu wv with ⟨t,hut,htw⟩ | ⟨t,hut,htw⟩
  · have tD : t ∈ D :=
      (mem_union.mp (hCD.2.1 u (mem_union_left _ uC) t hut)).resolve_left
        (fun tc => hCD.2.2.2.1 _ uC _ tc hut)
    have tv : t ≠ v := by
      intro e
      subst t
      have wA : f w ∈ A := by
        rw [← is_bipartite_block_neighbor H (biclique_symm H hb) hv, H.mem_neighborFinset]
        exact htw
      exact wb (mem_union_left _ wA)
    have ftv : f t ≠ f v := fun e => tv (f.injective e)
    have fit : f.symm (f t) ∈ D := by simpa using tD
    obtain ⟨z,hq,hzU,htD,_⟩ := relocate_across_biclique H G
      (rev_conflict H G hfi) hn' h' (biclique_symm G hCD) fiv fiu fit ftv
    let q := (Equiv.swap (f u) (f t)).trans f.symm
    obtain ⟨E,F,ec,fc,tE,zF,hEF⟩ :=
      at_conflict_biclique H G hq hn' h' hdH' hH hG hCD htD hzU cc
    have fwF : f w ∈ F :=
      (mem_union.mp (hEF.2.1 _ (mem_union_left _ tE) _ htw)).resolve_left
        (fun we => hEF.2.2.2.1 _ tE _ we htw)
    have qinv := inv_conflict H G hq
    have qE : q.symm (q (f t)) ∈ E := by simpa using tE
    have qF : q.symm (q z) ∈ F := by simpa using zF
    have qW : q (f w) = w := by
      change f.symm (Equiv.swap (f u) (f t) (f w)) = w
      rw [Equiv.swap_apply_of_ne_of_ne (fun e=>wu (f.injective e)) htw.ne.symm]
      exact f.symm_apply_apply w
    have qFW : q.symm (q (f w)) ∈ E ∪ F := by
      rw [q.symm_apply_apply]
      exact mem_union_right E fwF
    have hW : HasBiclique G (q (f w)) :=
      biclique_opposite_blocks G H qinv hn h hdG hG hH hEF qE qF ec fc
        (q (f w)) qFW
    rwa [qW] at hW
  · have ftB : f t ∈ B := by
      rw [← is_bipartite_block_neighbor H hb hu, H.mem_neighborFinset]
      exact hut
    exact has_biclique_neighbor G (base t (mem_union_right _ ftB)) htw

end OrePack
