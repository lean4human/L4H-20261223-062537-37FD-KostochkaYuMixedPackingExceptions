import Propagate

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem clique_intersection_at_conflict {f : V ≃ V} {u v : V}
    (hf : UniqueConflict G H f u v) (hn : ¬Packs G H)
    (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hG : 2≤G.maxDegree) (hH : 2≤H.maxDegree)
    {A B C : Finset V} (hb : BicliqueBlock H A B) (hc : CliqueBlock G C)
    (hu : f u∈A) (hv : f v∈B) (ac : A.card=H.maxDegree)
    (uC : u∈C) (vC : v∈C) (cc : C.card=G.maxDegree+1) :
    ∀ z∈C,z≠u → z≠v → f z∉A∪B := by
  have a_neighbors : ∀ x∈A,x≠f u → G.Adj u (f.symm x) → False := by
    intro x hx _ hux
    have hh := hb.2.2.1 x hx (f v) hv
    exact (adj_after_swap G H hn h hf).1 (f.symm x) hux (by simpa)
  have b_neighbors : ∀ x∈B,x≠f v → G.Adj v (f.symm x) → False := by
    intro x hx _ hvx
    have hh := hb.2.2.1 (f u) hu x hx
    exact (adj_after_swap G H hn h (rev_conflict G H hf)).1 (f.symm x) hvx (by simpa using hh.symm)
  have trace (z : V) (hz : z∈C) (zu : z≠u) (zv : z≠v) : f z∉A∪B := by
    intro hmem
    rcases mem_union.mp hmem with hA|hB
    · exact a_neighbors (f z) hA (fun e => zu (f.injective e)) (by simpa using hc.2 u uC z hz zu.symm)
    · exact b_neighbors (f z) hB (fun e => zv (f.injective e)) (by simpa using hc.2 v vC z hz zv.symm)
  exact trace

end OrePack
