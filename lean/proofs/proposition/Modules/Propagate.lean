import ComponentForm

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

def IsAllBiclique (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v,G.Adj u v → ∃ A B : Finset V,A.card=G.maxDegree ∧ B.card=G.maxDegree ∧
    u∈A ∧ v∈B ∧ BicliqueBlock G A B

def IsAllClique (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v,G.Adj u v → ∃ C : Finset V,C.card=G.maxDegree+1 ∧ u∈C ∧ v∈C ∧ CliqueBlock G C

omit [Nonempty V] in
theorem is_bipartite_block_neighbor {A B : Finset V} (h : BicliqueBlock G A B)
    {u : V} (hu : u∈A) : G.neighborFinset u=B := by
  ext v
  rw [G.mem_neighborFinset]
  constructor
  · intro ha
    have c := h.2.1 u (mem_union_left _ hu) v ha
    rcases mem_union.mp c with hc|hc
    · exact (h.2.2.2.1 u hu v hc ha).elim
    · exact hc
  · exact h.2.2.1 u hu v

omit [Fintype V] [Nonempty V] [DecidableRel G.Adj] in
theorem biclique_symm {A B : Finset V} (h : BicliqueBlock G A B) :
    BicliqueBlock G B A := by
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  exact ⟨h1.symm,by simpa [union_comm] using h2,fun x hx y hy => (h3 y hy x hx).symm,h5,h4⟩

theorem clique_biclique_conflict_impossible {A B C : Finset V}
    (hb : BicliqueBlock G A B) (hc : CliqueBlock G C)
    (hA : 2≤A.card) (hB : B.Nonempty) (hx : (A∪B)∩C ≠ ∅) : False := by
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hx
  obtain ⟨hxu,hxc⟩ := mem_inter.mp hx
  have all (y : V) (hy : y∈A∪B) : y∈C := by
    rcases mem_union.mp hxu with hxa|hxb
    · rcases mem_union.mp hy with hya|hyb
      · obtain ⟨z,hz⟩ := hB
        exact hc.1 z (hc.1 x hxc z (hb.2.2.1 _ hxa _ hz)) y (hb.2.2.1 _ hya _ hz).symm
      · exact hc.1 x hxc y (hb.2.2.1 _ hxa _ hyb)
    · rcases mem_union.mp hy with hya|hyb
      · exact hc.1 x hxc y (hb.2.2.1 _ hya _ hxb).symm
      · obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<A.card)
        exact hc.1 z (hc.1 x hxc z (hb.2.2.1 _ hz _ hxb).symm) y (hb.2.2.1 _ hz _ hyb)
  obtain ⟨a,ha,b,hb',hn⟩ := Finset.one_lt_card.mp (by omega : 1<A.card)
  exact hb.2.2.2.1 a ha b hb' (hc.2 a (all a (mem_union_left _ ha)) b (all b (mem_union_left _ hb')) hn)

end OrePack
