import Irregular

namespace OrePack

open Finset

def Conclusion {V : Type} [Fintype V] (G H : SimpleGraph V) : Prop :=
  Packs G H ∨
  (gardenMatchingKY G ∧
      ((∃ A : Finset V, 2*A.card=Fintype.card V ∧ A.card%2=1 ∧ gardenCutKY H A) ∨
        gardenLargeCliqueKY H)) ∨
  (gardenMatchingKY H ∧
      ((∃ A : Finset V, A.card<Fintype.card V ∧ A.card%2=1 ∧ gardenCutKY G A) ∨
        gardenLargeCliqueKY G))

theorem no_pack_nonempty_edges {V : Type} {G H : SimpleGraph V} (hn : ¬Packs G H) :
    (∃ u v,G.Adj u v) ∧ ∃ u v,H.Adj u v := by
  constructor <;> by_contra h
  · exact hn ⟨Equiv.refl V,fun u v hg => (h ⟨u,v,hg⟩).elim⟩
  · exact hn ⟨Equiv.refl V,fun u v _ hh => h ⟨u,v,hh⟩⟩

theorem mixed_restrict {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : gardenThetaKY G*H.maxDegree ≤ Fintype.card V)
    (hn : ¬ Packs G H) (hG : 2≤G.maxDegree) (hH : 2≤H.maxDegree) :
    ∃ G' H' : SimpleGraph V, ∃ (_ : DecidableRel G'.Adj) (_ : DecidableRel H'.Adj),
      G'≤G ∧ H'≤H ∧ ¬Packs G' H' ∧
      (∀ u v,G'.Adj u v → Packs (G'.deleteEdges {s(u,v)}) H') ∧
      (∀ u v,H'.Adj u v → Packs G' (H'.deleteEdges {s(u,v)})) ∧
      2≤G'.maxDegree ∧ H'.maxDegree=H.maxDegree ∧
      (∀ x, G'.degree x=0 ∨ G'.degree x=G'.maxDegree) ∧
      2*G'.maxDegree*H'.maxDegree=Fintype.card V := by
  classical
  have h' := h
  rw [← maxD_eq H] at h'
  obtain ⟨G',H',hg,hh,hn',heq,hprod,hdG,hdH⟩ := mixed_critical G H h' hn
  simp only [maxD_eq] at heq hprod
  have eH : H'.maxDegree=H.maxDegree := by
    by_contra he
    have hle := maxD_mono hh
    rw [maxD_eq H',maxD_eq H] at hle
    have hgt := lt_of_le_of_ne hle he
    have hpos : 0<gardenThetaKY G := (by norm_num : 0<2).trans_le (ore_two G)
    have hh' := Nat.mul_lt_mul_of_pos_left hgt hpos
    have htheta := Nat.mul_le_mul_right H'.maxDegree (ore_mono hg)
    omega
  have thetaEq : gardenThetaKY G'=gardenThetaKY G := by
    rw [eH] at hprod
    exact Nat.eq_of_mul_eq_mul_right (by omega) hprod
  have hGPos : ∃ a, 0<G'.degree a := by
    obtain ⟨a,b,h⟩ := (no_pack_nonempty_edges hn').1
    exact ⟨a,h.degree_pos_left⟩
  obtain ⟨a,ha⟩ := hGPos
  have posG : 0<G'.maxDegree := ha.trans_le (G'.degree_le_maxDegree _)
  have hGp : 2≤G'.maxDegree := by
    by_contra hbad
    have all : ∀ a, G'.degree a≤1 := fun a => (G'.degree_le_maxDegree a).trans (by omega)
    obtain ⟨b,hb⟩ := (G'.degree_pos_iff_exists_adj a).mp ha
    have hL : G'.lineGraph.maxDegree=0 := by
      apply Nat.le_zero.mp
      apply G'.lineGraph.maxDegree_le_of_forall_degree_le
      intro e
      rw [← G'.lineGraph.card_neighborFinset_eq_degree]
      rw [Nat.le_zero,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hlink := (SimpleGraph.lineGraph_adj_iff_exists).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
      obtain ⟨w,hwe,hwz⟩ := hlink.2
      have hmem : e∈incident G' w := mem_filter.mpr ⟨mem_univ _,hwe⟩
      have hmem' : z∈incident G' w := mem_filter.mpr ⟨mem_univ _,hwz⟩
      have hset : {e,z} ⊆ incident G' w := by simp [insert_subset_iff,hmem,hmem']
      have c := card_le_card hset
      rw [incident_card G' w] at c
      simp [hlink.1] at c
      have := all w
      omega
    have hG' : gardenThetaKY G'=2 := by
      unfold gardenThetaKY
      rw [← maxD_eq G'.lineGraph] at hL
      change maxD G'.lineGraph+2=2
      omega
    obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
    have q : 0<G.degree x := by omega
    obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj x).mp q
    have qq := edge_ore_bound G hy
    have py := hy.degree_pos_right
    omega
  have no_irr : ¬∃ a,0<G'.degree a ∧ G'.degree a<G'.maxDegree := by
    intro hI
    exact irregular_contra G' H' hn' heq.le hdG hdH hGp (by omega) hI
  have reg (u : V) : G'.degree u=0 ∨ G'.degree u=G'.maxDegree := by
    by_cases h : G'.degree u=0
    · exact Or.inl h
    · refine Or.inr (le_antisymm (G'.degree_le_maxDegree _) ?_)
      exact le_of_not_gt (fun h' => no_irr ⟨u,by omega,h'⟩)
  have hTheta : gardenThetaKY G'=2*G'.maxDegree := by
    obtain ⟨b,hb⟩ := (G'.degree_pos_iff_exists_adj a).mp ha
    have hma : ∀ u, 0<G'.degree u → G'.degree a≤G'.degree u := by
      intro u hu
      have ha' := (reg a).resolve_left (Nat.ne_of_gt ha)
      have hu' := (reg u).resolve_left (Nat.ne_of_gt hu)
      omega
    obtain ⟨f,hf⟩ := deletion_conflict G' H' hb (hdG a b hb) hn'
    have sat := sat_at G' H' hf hn' hma heq.le
    have qa := (reg a).resolve_left (Nat.ne_of_gt ha)
    calc
      gardenThetaKY G'=G'.degree a+G'.maxDegree := sat.theta
      _ = 2*G'.maxDegree := by rw [qa]; omega
  exact ⟨G',H',_,_,hg,hh,hn',hdG,hdH,hGp,eH,reg,by rw [← hTheta]; exact heq⟩

end OrePack
