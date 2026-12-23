import SwitchRegular

namespace OrePack

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem induced_path_link {f : V ≃ V} {u v x : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hux : G.Adj u x) (xv : x≠v) (nvx : ¬G.Adj v x) :
    ∃ z,G.Adj u z ∧ H.Adj (f z) (f x) := by
  rcases reach_regular G H hf hn h hux.ne.symm xv with ha|⟨z,huz,hzx⟩
  · exact ha
  · by_cases zv : z=v
    · subst z; exact (nvx hzx).elim
    · have hfv : UniqueConflict G H f v u := rev_conflict G H hf
      have hxvH : H.Adj (f v) (f u) := hf.2.1.symm
      have hg := switch_at_vertex_B G H hfv hn h xv hux.ne.symm hxvH hux
      let g := (Equiv.swap v x).trans f
      have hx : g x=f v := congrArg f (Equiv.swap_apply_right _ _)
      have zV : z≠v := zv
      have zX : z≠x := hzx.ne
      have hz : g z=f z := congrArg f (Equiv.swap_apply_of_ne_of_ne zV zX)
      have hu : g u=f u := congrArg f
        (Equiv.swap_apply_of_ne_of_ne hf.1.ne hux.ne)
      have no := (adj_after_swap G H hn h (rev_conflict G H hg)).2 z
      rw [hu,hz] at no
      exact (no huz hzx).elim

theorem induced_path_disjoint {f : V ≃ V} {u v x z : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hux : G.Adj u x) (xz : H.Adj (f x) (f z))
    (huz : G.Adj u z) (xv : x≠v) (zv : z≠v) :
    ¬G.Adj v z ∧ ¬H.Adj (f v) (f z) := by
  have hA := linkA_at G H hf hn h huz.ne.symm zv hux xz
  constructor
  · intro hG
    exact hA.2 v hf.2.1 hG
  · intro hH
    exact xv ((hA.1 v hf.1 hH).symm)

end OrePack
