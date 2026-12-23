import Swap

open Finset

namespace OrePack

variable {V : Type} [Fintype V] [Nonempty V]

noncomputable def maxD (G : SimpleGraph V) : ℕ := by
  classical
  exact G.maxDegree

omit [Nonempty V] in
theorem maxD_mono {G G' : SimpleGraph V} (h : G' ≤ G) :
    maxD G' ≤ maxD G := by
  classical
  unfold maxD
  exact G'.maxDegree_le_of_forall_degree_le _ (fun v =>
    (G'.degree_le_of_le h).trans (G.degree_le_maxDegree v))

theorem ore_ge_maxD_add_min_pos (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (hmin : ∀ v, 0 < G.degree v → G.degree u ≤ G.degree v)
    (hu : 0 < G.degree u) : maxD G + G.degree u ≤ gardenThetaKY G := by
  classical
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  have hxp : 0 < G.degree x := by
    rw [← hx]
    exact hu.trans_le (G.degree_le_maxDegree u)
  obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj x).mp hxp
  have hb := edge_ore_bound G hy
  have hy' := hmin y hy.degree_pos_right
  have heq : G.maxDegree = maxD G := by
    unfold maxD
    exact congrArg (fun d => @SimpleGraph.maxDegree V G _ d) (Subsingleton.elim _ _)
  rw [← heq,hx]
  omega

theorem critical_asymmetric (G H : SimpleGraph V) (hn : ¬ Packs G H)
    (hdel : ∀ u v, G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H) :
    Fintype.card V ≤ gardenThetaKY G * maxD H := by
  classical
  have hEdge : ∃ u v, G.Adj u v := by
    by_contra hh
    apply hn
    refine ⟨Equiv.refl V,fun u v h => ?_⟩
    exact (hh ⟨u,v,h⟩).elim
  obtain ⟨a,b,hab⟩ := hEdge
  let P (k : ℕ) := ∃ u : V, 0<G.degree u ∧ G.degree u=k
  have hP : ∃ k, P k := ⟨G.degree a,a,hab.degree_pos_left,rfl⟩
  obtain ⟨u,hu,hmin⟩ := Nat.find_spec hP
  have hsmall (v : V) (hv : 0<G.degree v) : G.degree u≤G.degree v := by
    rw [hmin]
    exact Nat.find_min' hP ⟨v,hv,rfl⟩
  obtain ⟨v,huv⟩ := (G.degree_pos_iff_exists_adj u).mp hu
  obtain ⟨f,hf⟩ := deletion_conflict G H huv (hdel u v huv) hn
  have nle := conflict_bound G H hf hn
  have cA := linksA_card G H f u
  have cB := linksB_card G H f u
  have hprod : Fintype.card V ≤ (G.degree u+G.maxDegree)*H.maxDegree := by
    calc
      _ ≤ (linksA G H f u).card + (linksB G H f u).card := nle
      _ ≤ G.degree u * H.maxDegree + H.degree (f u) * G.maxDegree := Nat.add_le_add cA cB
      _ ≤ G.degree u * H.maxDegree + H.maxDegree * G.maxDegree :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (H.degree_le_maxDegree (f u))) _
      _ = _ := by ring
  have hg := ore_ge_maxD_add_min_pos G u hsmall hu
  unfold maxD at hg ⊢
  exact hprod.trans (Nat.mul_le_mul_right _ (by omega))

theorem asymmetric_strict (G H : SimpleGraph V)
    (h : gardenThetaKY G*maxD H < Fintype.card V) : Packs G H := by
  classical
  by_contra hn
  obtain ⟨G',H',hg,hh,hn',hdel,_⟩ := critical_pair hn
  have he := critical_asymmetric G' H' hn' hdel
  exact (not_lt_of_ge he) ((Nat.mul_le_mul (ore_mono hg) (maxD_mono hh)).trans_lt h)

theorem mixed_critical (G H : SimpleGraph V)
    (h : gardenThetaKY G*maxD H ≤ Fintype.card V) (hn : ¬ Packs G H) :
    ∃ G' H' : SimpleGraph V, G'≤G ∧ H'≤H ∧ ¬ Packs G' H' ∧
      gardenThetaKY G'*maxD H'=Fintype.card V ∧
      gardenThetaKY G'*maxD H'=gardenThetaKY G*maxD H ∧
      (∀ u v, G'.Adj u v → Packs (G'.deleteEdges {s(u,v)}) H') ∧
      ∀ u v, H'.Adj u v → Packs G' (H'.deleteEdges {s(u,v)}) := by
  classical
  obtain ⟨G',H',hg,hh,hn',hdg,hdh⟩ := critical_pair hn
  have hlow := critical_asymmetric G' H' hn' hdg
  have hle := Nat.mul_le_mul (ore_mono hg) (maxD_mono hh)
  exact ⟨G',H',hg,hh,hn',by omega,by omega,hdg,hdh⟩

end OrePack
