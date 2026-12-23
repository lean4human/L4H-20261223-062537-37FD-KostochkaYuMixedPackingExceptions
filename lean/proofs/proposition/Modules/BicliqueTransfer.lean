import CliqueBiclique

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem relocate_across_biclique {f : V ≃ V} {u v x : V}
    (hf : UniqueConflict G H f u v) (hn : ¬Packs G H)
    (h : 2 * G.maxDegree * H.maxDegree ≤ Fintype.card V)
    {A B : Finset V} (hb : BicliqueBlock H A B) (hu : f u ∈ A) (hv : f v ∈ B)
    (hx : f x ∈ A) (xu : x ≠ u) :
    ∃ z, let g := (Equiv.swap v x).trans f
      UniqueConflict G H g x z ∧ g z ∈ A ∧ g x ∈ B ∧
        ∀ t, g t ∈ A ∪ B ↔ f t ∈ A ∪ B := by
  have xv : x ≠ v := fun e => disjoint_left.mp hb.1 (e ▸ hx) hv
  have hr := rev_conflict G H hf
  have ⟨z, hvz, hzx⟩ := (reach_regular G H hr hn h xv xu).resolve_left (by
    rintro ⟨t, hvt, htx⟩
    have htb : f t ∈ B := by
      rw [← is_bipartite_block_neighbor H hb hx, H.mem_neighborFinset]
      exact htx.symm
    exact (adj_after_swap G H hn h hr).1 t hvt (hb.2.2.1 _ hu _ htb).symm)
  have hz : f z ∈ A := by
    rw [← is_bipartite_block_neighbor H (biclique_symm H hb) hv, H.mem_neighborFinset]
    exact hvz
  let g := (Equiv.swap v x).trans f
  have gv : g v = f x := congrArg f (Equiv.swap_apply_left _ _)
  have gx : g x = f v := congrArg f (Equiv.swap_apply_right _ _)
  have zv : z ≠ v := fun eq => H.irrefl (congrArg f eq ▸ hvz.symm)
  have gz : g z = f z := congrArg f (Equiv.swap_apply_of_ne_of_ne zv hzx.ne)
  refine ⟨z, switch_at_vertex_B G H hr hn h xv xu hvz hzx, ?_, ?_, ?_⟩
  · rwa [gz]
  · rwa [gx]
  · intro t
    by_cases tv : t = v
    · subst t
      rw [gv]
      exact iff_of_true (mem_union_left _ hx) (mem_union_right _ hv)
    · by_cases tx : t = x
      · subst t
        rw [gx]
        exact iff_of_true (mem_union_right _ hv) (mem_union_left _ hx)
      · change f (Equiv.swap v x t) ∈ A ∪ B ↔ _
        rw [Equiv.swap_apply_of_ne_of_ne tv tx]

theorem biclique_opposite_blocks {f : V ≃ V} {u v : V}
    (hf : UniqueConflict G H f u v) (hn : ¬Packs G H)
    (h : 2 * G.maxDegree * H.maxDegree ≤ Fintype.card V)
    (hd : ∀ u v, G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H)
    (hG : 2 ≤ G.maxDegree) (hH : 2 ≤ H.maxDegree)
    {A B : Finset V} (hb : BicliqueBlock H A B) (hu : f u ∈ A) (hv : f v ∈ B)
    (ac : A.card = H.maxDegree) (bc : B.card = H.maxDegree) :
    ∀ x, f x ∈ A ∪ B →
      ∃ C D : Finset V, C.card = G.maxDegree ∧ D.card = G.maxDegree ∧
        x ∈ C ∧ BicliqueBlock G C D := by
  have atConflict {g : V ≃ V} {x z : V} {X Y : Finset V}
      (hg : UniqueConflict G H g x z) (hb' : BicliqueBlock H X Y)
      (hx : g x ∈ X) (hz : g z ∈ Y) (xc : X.card = H.maxDegree) :
      ∃ C D : Finset V, C.card = G.maxDegree ∧ D.card = G.maxDegree ∧
        x ∈ C ∧ BicliqueBlock G C D := by
    rcases edge_component_form G H hn h hd hg.1 with
      ⟨C,cc,xC,zC,hC⟩ | ⟨C,D,cc,dc,xC,_,hCD⟩
    · exact (conflict_clique_biclique_false G H hg hn h hG hH hb' hC hx hz xc xC zC cc).elim
    · exact ⟨C,D,cc,dc,xC,hCD⟩
  intro x hx
  rcases mem_union.mp hx with ha | hb'
  · by_cases xu : x = u
    · subst x
      exact atConflict hf hb hu hv ac
    · obtain ⟨z, hg, hz, hx, _⟩ := relocate_across_biclique G H hf hn h hb hu hv ha xu
      exact atConflict hg (biclique_symm H hb) hx hz bc
  · by_cases xv : x = v
    · subst x
      exact atConflict (rev_conflict G H hf) (biclique_symm H hb) hv hu bc
    · obtain ⟨z, hg, hz, hx, _⟩ := relocate_across_biclique G H
          (rev_conflict G H hf) hn h (biclique_symm H hb) hv hu hb' xv
      exact atConflict hg hb hx hz ac

end OrePack
