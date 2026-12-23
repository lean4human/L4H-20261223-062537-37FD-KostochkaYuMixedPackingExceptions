import Bridge

open Finset

namespace OrePack

variable {V : Type} [Fintype V]

def Packs (G H : SimpleGraph V) : Prop :=
  ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬ H.Adj (f u) (f v)

omit [Fintype V] in
theorem pack_symm {G H : SimpleGraph V} (h : Packs G H) : Packs H G := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.symm,fun u v hu hv => ?_⟩
  exact hf _ _ hv (by simpa using hu)

omit [Fintype V] in
theorem pack_subgraphs {G G' H H' : SimpleGraph V} (hG : G' ≤ G) (hH : H' ≤ H)
    (h : Packs G H) : Packs G' H' := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun u v hu hv => hf _ _ (hG hu) (hH hv)⟩

noncomputable def edgeCount (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

theorem edgeCount_strict {G G' : SimpleGraph V} (h : G' < G) :
    edgeCount G' < edgeCount G := by
  classical
  unfold edgeCount
  exact card_lt_card (SimpleGraph.edgeFinset_strict_mono h)

theorem ore_mono {G G' : SimpleGraph V} (h : G' ≤ G) :
    gardenThetaKY G' ≤ gardenThetaKY G := by
  classical
  have hm : G'.lineGraph.maxDegree ≤ G.lineGraph.maxDegree := by
    by_cases e : Nonempty G'.edgeSet
    · let := e
      obtain ⟨e',he'⟩ := G'.lineGraph.exists_maximal_degree_vertex
      let f : G'.edgeSet ↪ G.edgeSet :=
        ⟨fun x => ⟨x.val,SimpleGraph.edgeSet_mono h x.property⟩,
          fun a b he => Subtype.ext (congrArg (fun x : G.edgeSet => x.val) he)⟩
      have hsub : (G'.lineGraph.neighborFinset e').map f ⊆ G.lineGraph.neighborFinset (f e') := by
        intro z hz
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
        rw [SimpleGraph.mem_neighborFinset,SimpleGraph.lineGraph_adj_iff_exists] at hw ⊢
        exact ⟨fun hf => hw.1 (f.injective hf),hw.2⟩
      have c := card_le_card hsub
      rw [card_map,SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at c
      rw [he']
      exact c.trans (G.lineGraph.degree_le_maxDegree _)
    · let : IsEmpty G'.edgeSet := not_nonempty_iff.mp e
      simp
  exact Nat.add_le_add_right hm 2

omit [Fintype V] in
theorem delete_strict {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.deleteEdges {s(u,v)} < G := by
  apply lt_of_le_of_ne (G.deleteEdges_le _)
  intro eq
  have hc : (G.deleteEdges {s(u,v)}).Adj u v := eq.symm ▸ h
  simp at hc

/-- A counterexample yields an edge-critical counterexample on the same vertex set,
    with the same strict numerical hypothesis. -/
theorem critical_pair {G H : SimpleGraph V} (hn : ¬ Packs G H) :
    ∃ G' H' : SimpleGraph V, G' ≤ G ∧ H' ≤ H ∧ ¬ Packs G' H' ∧
      (∀ u v, G'.Adj u v → Packs (G'.deleteEdges {s(u,v)}) H') ∧
      ∀ u v, H'.Adj u v → Packs G' (H'.deleteEdges {s(u,v)}) := by
  classical
  let S (m : ℕ) := ∃ G' H' : SimpleGraph V, G' ≤ G ∧ H' ≤ H ∧
    ¬ Packs G' H' ∧ edgeCount G' + edgeCount H' = m
  have hS : ∃ m, S m := ⟨_,G,H,le_rfl,le_rfl,hn,rfl⟩
  obtain ⟨G',H',hG,hH,hN,hm⟩ := Nat.find_spec hS
  refine ⟨G',H',hG,hH,hN,?_,?_⟩
  · intro u v huv
    by_contra hnd
    let D := G'.deleteEdges {s(u,v)}
    have hlt : edgeCount D + edgeCount H' < Nat.find hS := by
      rw [← hm]
      exact Nat.add_lt_add_right (edgeCount_strict (delete_strict huv)) _
    have hd : S (edgeCount D+edgeCount H') :=
      ⟨D,H',(G'.deleteEdges_le _).trans hG,hH,hnd,rfl⟩
    exact (not_lt_of_ge (Nat.find_min' hS hd)) hlt
  · intro u v huv
    by_contra hnd
    let D := H'.deleteEdges {s(u,v)}
    have hlt : edgeCount G' + edgeCount D < Nat.find hS := by
      rw [← hm]
      exact Nat.add_lt_add_left (edgeCount_strict (delete_strict huv)) _
    have hd : S (edgeCount G'+edgeCount D) :=
      ⟨G',D,hG,(H'.deleteEdges_le _).trans hH,hnd,rfl⟩
    exact (not_lt_of_ge (Nat.find_min' hS hd)) hlt

end OrePack
