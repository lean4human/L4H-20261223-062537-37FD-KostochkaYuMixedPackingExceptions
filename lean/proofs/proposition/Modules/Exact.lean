import RegularSat
import LowDegreeCase

namespace OrePack

def RegularCriticalPacking : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj],
    2≤G.maxDegree → 2≤H.maxDegree →
    2*G.maxDegree*H.maxDegree=Fintype.card V →
    (∀ x, G.degree x=0 ∨ G.degree x=G.maxDegree) →
    (∀ x, H.degree x=0 ∨ H.degree x=H.maxDegree) →
    (∀ u v,G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H) →
    (∀ u v,H.Adj u v → Packs G (H.deleteEdges {s(u,v)})) →
    Packs G H

end OrePack
