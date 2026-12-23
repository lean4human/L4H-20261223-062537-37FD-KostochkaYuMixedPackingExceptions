import BlockCross

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem conflict_clique_biclique_false {f : V ≃ V} {u v : V}
    (hf : UniqueConflict G H f u v) (hn : ¬Packs G H)
    (h : 2 * G.maxDegree * H.maxDegree ≤ Fintype.card V)
    (hG : 2 ≤ G.maxDegree) (hH : 2 ≤ H.maxDegree)
    {A B C : Finset V} (hb : BicliqueBlock H A B) (hc : CliqueBlock G C)
    (hu : f u ∈ A) (hv : f v ∈ B) (ac : A.card = H.maxDegree)
    (uC : u ∈ C) (vC : v ∈ C) (cc : C.card = G.maxDegree + 1) : False := by
  obtain ⟨a, ha, hau⟩ : ∃ a ∈ A, a ≠ f u := by
    have hh : 1 < A.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hh
    by_cases e : a = f u
    · exact ⟨b, hb, fun eb => hab (e.trans eb.symm)⟩
    · exact ⟨a, ha, e⟩
  let x := f.symm a
  have fx : f x = a := f.apply_symm_apply a
  have hxa : f x ∈ A := fx ▸ ha
  have xu : x ≠ u := fun e => hau (fx.symm.trans (congrArg f e))
  have xv : x ≠ v := fun e => disjoint_left.mp hb.1 (e ▸ hxa) hv
  have outside (t : V) (ht : t ∈ C) (tu : t ≠ u) (tv : t ≠ v) : f t ∉ A ∪ B :=
    clique_intersection_at_conflict G H hf hn h hG hH hb hc hu hv ac uC vC cc t ht tu tv
  obtain ⟨z, hvz, hzx⟩ := reach_regular G H (rev_conflict G H hf) hn h xv xu |>.resolve_left (by
    rintro ⟨t, hvt, htx⟩
    have htC := hc.1 v vC t hvt
    have htb : f t ∈ B := by
      rw [← is_bipartite_block_neighbor H hb hxa, H.mem_neighborFinset]
      exact htx.symm
    have tu : t ≠ u := fun e => disjoint_left.mp hb.1 hu (e ▸ htb)
    exact outside t htC tu hvt.ne.symm (mem_union_right _ htb))
  have hzA : f z ∈ A := by
    rw [← is_bipartite_block_neighbor H (biclique_symm H hb) hv, H.mem_neighborFinset]
    exact hvz
  let g := (Equiv.swap v x).trans f
  have hg := switch_at_vertex_B G H (rev_conflict G H hf) hn h xv xu hvz hzx
  have gv : g v = f x := congrArg f (Equiv.swap_apply_left _ _)
  have gx : g x = f v := congrArg f (Equiv.swap_apply_right _ _)
  have gu : g u = f u := congrArg f (Equiv.swap_apply_of_ne_of_ne hf.1.ne xu.symm)
  obtain ⟨w, hw, wu, wv⟩ : ∃ w ∈ C, w ≠ u ∧ w ≠ v := by
    by_contra! hh
    have sub : C ⊆ {u, v} := by
      intro k hk
      have hi := hh k hk
      by_cases e : k = u
      · simp [e]
      · simp [hi e]
    have bd := Finset.card_le_card sub
    simp [hf.1.ne] at bd
    omega
  have wx : w ≠ x := fun e => outside w hw wu wv (mem_union_left _ (e ▸ hxa))
  have wz : w ≠ z := fun e => outside w hw wu wv (mem_union_left _ (e ▸ hzA))
  have gxgU : H.Adj (g x) (g u) := by rw [gx, gu]; exact hf.2.1.symm
  have gxgV : H.Adj (g x) (g v) := by rw [gx, gv]; exact (hb.2.2.1 _ hxa _ hv).symm
  have uniqueness := (linkB_at G H hg hn h wx wz gxgU (hc.2 u uC w hw wu.symm)).1
  exact hf.1.ne.symm (uniqueness v gxgV (hc.2 v vC w hw wv.symm))

end OrePack
