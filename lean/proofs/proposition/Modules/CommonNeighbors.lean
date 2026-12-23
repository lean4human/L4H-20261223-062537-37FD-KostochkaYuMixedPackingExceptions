import RegularLocal

namespace OrePack

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem swap_conflict_ends {f : V ≃ V} {u v : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V) :
    UniqueConflict G H ((Equiv.swap u v).trans f) u v := by
  have h1 := (adj_after_swap G H hn h hf).1
  have h2 := (adj_after_swap G H hn h (rev_conflict G H hf)).1
  let g := (Equiv.swap u v).trans f
  have gu : g u=f v := congrArg f (Equiv.swap_apply_left _ _)
  have gv : g v=f u := congrArg f (Equiv.swap_apply_right _ _)
  have gf (t : V) (tu : t≠u) (tv : t≠v) : g t=f t :=
    congrArg f (Equiv.swap_apply_of_ne_of_ne tu tv)
  refine ⟨hf.1,?_,?_⟩
  · rw [gu,gv]; exact hf.2.1.symm
  · intro a b ha hb
    by_cases au : a=u
    · subst a
      by_cases bv : b=v
      · exact Or.inl ⟨rfl,bv⟩
      · rw [gu,gf b ha.ne.symm bv] at hb
        exact (h1 b ha hb.symm).elim
    · by_cases av : a=v
      · subst a
        by_cases bu : b=u
        · exact Or.inr ⟨rfl,bu⟩
        · rw [gv,gf b bu ha.ne.symm] at hb
          exact (h2 b ha hb.symm).elim
      · by_cases bu : b=u
        · subst b
          rw [gf a au av,gu] at hb
          exact (h1 a ha.symm hb).elim
        · by_cases bv : b=v
          · subst b
            rw [gf a au av,gv] at hb
            exact (h2 a ha.symm hb).elim
          · rw [gf a au av,gf b bu bv] at hb
            exact hf.2.2 a b ha hb

theorem unique_any_common {f : V ≃ V} {u v x z w : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hux : G.Adj u x) (huz : G.Adj u z) (hxz : H.Adj (f x) (f z))
    (xv : x≠v) (zv : z≠v)
    (uw : G.Adj u w ∨ H.Adj (f u) (f w))
    (wz : G.Adj w z ∨ H.Adj (f w) (f z)) : w=x := by
  have a := linkA_at G H hf hn h huz.ne.symm zv hux hxz
  rcases uw with uw|uw <;> rcases wz with wz|wz
  · by_cases wv : w=v
    · subst w; exact False.elim (a.2 v hf.2.1 wz)
    · have wu : w≠u := uw.ne.symm
      have wz' : w≠z := wz.ne
      have wx : w≠x := by
        intro e
        subst w
        rcases hf.2.2 x z wz hxz with ⟨hx,_⟩|⟨_,hx⟩
        · exact hux.ne.symm hx
        · exact huz.ne.symm hx
      have hf' := rev_conflict G H hf
      have hg := switch_at_vertex_B G H hf' hn h wv wu hf.2.1.symm uw
      let g := (Equiv.swap v w).trans f
      have gu : g u=f u := congrArg f (Equiv.swap_apply_of_ne_of_ne hf.1.ne wu.symm)
      have gx : g x=f x := congrArg f (Equiv.swap_apply_of_ne_of_ne xv wx.symm)
      have gz : g z=f z := congrArg f (Equiv.swap_apply_of_ne_of_ne zv wz'.symm)
      have gw : g w=f v := congrArg f (Equiv.swap_apply_right _ _)
      have lA : H.Adj (g x) (g z) := by rw [gx,gz]; exact hxz
      have lB : H.Adj (g u) (g w) := by rw [gu,gw]; exact hf.2.1
      exact False.elim ((linkA_at G H (rev_conflict G H hg) hn h huz.ne.symm wz'.symm hux lA).2 w lB wz)
  · exact a.1 w uw wz
  · exact False.elim (a.2 w uw wz)
  · have wv : w≠v := by
      intro e
      subst w
      exact (induced_path_disjoint G H hf hn h hux hxz huz xv zv).2 wz
    have wu : w≠u := fun e=>H.irrefl (e ▸ uw)
    let g := (Equiv.swap u v).trans f
    have hg := swap_conflict_ends G H hf hn h
    have gv : g v=f u := congrArg f (Equiv.swap_apply_right _ _)
    have gz : g z=f z := congrArg f (Equiv.swap_apply_of_ne_of_ne huz.ne.symm zv)
    have gw : g w=f w := congrArg f (Equiv.swap_apply_of_ne_of_ne wu wv)
    have hvw : H.Adj (g v) (g w) := by rw [gv,gw]; exact uw
    have hzw : H.Adj (g z) (g w) := by rw [gz,gw]; exact wz.symm
    have e := (linkA_at G H hg hn h wu wv hf.1 hvw).1 z huz hzw
    exact False.elim (zv e)

theorem path_common_ends_empty {f : V ≃ V} {u v x z : V}
    (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hux : G.Adj u x) (nvx : ¬G.Adj v x)
    (huz : G.Adj u z) (hxz : H.Adj (f x) (f z))
    (xv : x≠v) (zv : z≠v) :
    ∀ w,G.Adj u w → ¬G.Adj v w := by
  have hxzG : ¬G.Adj x z := by
    intro he
    rcases hf.2.2 x z he hxz with ⟨hx,_⟩|⟨_,hz⟩
    · exact hux.ne.symm hx
    · exact huz.ne.symm hz
  have hg := switch_at_vertex_B G H (rev_conflict G H hf) hn h zv huz.ne.symm hf.2.1.symm huz
  let g := (Equiv.swap v z).trans f
  have hx : x≠z := fun e=>H.irrefl (congrArg f e ▸ hxz)
  have gv : g v=f z := congrArg f (Equiv.swap_apply_left _ _)
  have gx : g x=f x := congrArg f (Equiv.swap_apply_of_ne_of_ne xv hx)
  have hxv : H.Adj (g x) (g v) := by rw [gx,gv]; exact hxz
  intro w hu hw
  have eq := unique_any_common G H (rev_conflict G H hg) hn h hux hf.1 hxv hx zv.symm
    (Or.inl hu) (Or.inl hw.symm)
  exact nvx (eq ▸ hw)

end OrePack


namespace OrePack

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem induced_path_neighbor_subset {f : V ≃ V} {u v x : V}
    (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hux : G.Adj u x) (nvx : ¬G.Adj v x) (xv : x≠v) :
    ∀ t,G.Adj x t → G.Adj v t := by
  intro t hxt
  by_contra hvt
  have tu : t≠u := fun e=>hvt (e.symm ▸ hf.1.symm)
  have tv : t≠v := fun e=>nvx (e ▸ hxt.symm)
  have tx : t≠x := hxt.ne.symm
  have xu : x≠u := hux.ne.symm
  have hrev := rev_conflict G H hf
  have nhvt : ¬H.Adj (f v) (f t) := by
    intro h
    exact tu ((linkB_at G H hrev hn ‹_› xv xu hf.2.1.symm hux).1 t h hxt.symm)
  let g := (Equiv.swap v x).trans f
  have hg : UniqueConflict G H g u x :=
    rev_conflict G H (switch_at_vertex_B G H hrev hn h xv xu hf.2.1.symm hux)
  have gu : g u=f u := congrArg f (Equiv.swap_apply_of_ne_of_ne hf.1.ne hux.ne)
  have gt : g t=f t := congrArg f (Equiv.swap_apply_of_ne_of_ne tv tx)
  have gx : g x=f v := congrArg f (Equiv.swap_apply_right _ _)
  have hB : H.Adj (g u) (g x) := by rw [gu,gx]; exact hf.2.1
  have hb := linkB_at G H hg hn h tu tx hB hxt
  rcases reach_regular G H hf hn h tu tv with ⟨w,huw,hwt⟩|⟨w,huw,hwt⟩
  · have wv : w≠v := by intro e; subst w; exact nhvt hwt
    have wx : w≠x := by
      intro e
      subst w
      rcases hf.2.2 x t hxt hwt with ⟨e,_⟩|⟨_,e⟩
      · exact xu e
      · exact tu e
    have gw : g w=f w := congrArg f (Equiv.swap_apply_of_ne_of_ne wv wx)
    exact hb.2 w huw (by rw [gw,gt]; exact hwt)
  · have wv : w≠v := by intro e; subst w; exact hvt hwt
    have wx : w≠x := by
      intro e
      subst w
      rcases hf.2.2 u x hux huw with ⟨_,e⟩|⟨e,_⟩
      · exact xv e
      · exact hf.1.ne e
    have gw : g w=f w := congrArg f (Equiv.swap_apply_of_ne_of_ne wv wx)
    exact wx (hb.1 w (by rw [gu,gw]; exact huw) hwt)

end OrePack
