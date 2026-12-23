import UniqueLinks

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem neighbor_union_indep {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (hirr : G.degree u<G.maxDegree)
    (hn : ¬Packs G H)
    (hdel : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hnP : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x) :
    ∀ a b, (G.Adj u a ∨ H.Adj (f u) (f a)) →
      (G.Adj u b ∨ H.Adj (f u) (f b)) → ¬G.Adj a b := by
  intro a b ha hb
  exact max_vertices_independent G H hs hirr
    (first_neighbors_max G H hs hn hdel hnP hmin ha)
    (first_neighbors_max G H hs hn hdel hnP hmin hb)

theorem uniqueG_to_H {f : V ≃ V} {u v x : V} (hs : SaturatedAt G H f u v)
    (hux : G.Adj u x) (hxv : x≠v)
    (ind : ∀ a b, (G.Adj u a ∨ H.Adj (f u) (f a)) →
      (G.Adj u b ∨ H.Adj (f u) (f b)) → ¬G.Adj a b) :
    ∃ y, y≠v ∧ G.Adj u y ∧ H.Adj (f x) (f y) ∧
      ∀ z, G.Adj u z → H.Adj (f x) (f z) → z=y := by
  have hreach := reaches G H hs hux.ne.symm hxv
  rcases hreach with ⟨y,hy,hyx⟩ | ⟨y,hy,hyx⟩
  · have hyv : y≠v := by
      intro he
      subst y
      have fbad := forbidsA G H hs hux
      exact fbad hyx.symm
    refine ⟨y,hyv,hy,hyx.symm,?_⟩
    intro z hz hzx
    exact (uniqueA G H hs hux.ne.symm hxv hy hyx).1 z hz hzx.symm
  · exact False.elim (ind y x (Or.inr hy) (Or.inl hux) hyx)

theorem no_dual {f : V ≃ V} {u v x y z : V} (hs : SaturatedAt G H f u v)
    (hux : G.Adj u x) (huy : H.Adj (f u) (f y)) (hxy : H.Adj (f x) (f z))
    (hyz : G.Adj y z) (hzu : z≠u) :
    False := by
  by_cases hzv : z=v
  · subst z
    exact forbidsA G H hs hux hxy
  · exact (uniqueA G H hs hzu hzv hux hxy).2 y huy hyz

/-- A cyclic move along the two distinct neighbor types changes the conflict
from u-v to u-x as in Figure 1 of Kostochka and Yu. -/
theorem figure_switch {f : V ≃ V} {u v x y : V} (hs : SaturatedAt G H f u v)
    (hux : G.Adj u x) (huy : H.Adj (f u) (f y)) (hxy : H.Adj (f x) (f y))
    (xv : x≠v) (yv : y≠v)
    (ind : ∀ a b, (G.Adj u a ∨ H.Adj (f u) (f a)) →
      (G.Adj u b ∨ H.Adj (f u) (f b)) → ¬G.Adj a b) :
    ∃ g : V ≃ V, UniqueConflict G H g u x ∧ g v=f v ∧ g x=f u ∧ g y=f x := by
  have xu : x≠u := hux.ne.symm
  have yu : y≠u := fun e => H.irrefl (e ▸ huy)
  have xy : x≠y := fun e => H.irrefl (e ▸ hxy)
  have vu : v≠u := hs.conflict.1.ne.symm
  have noUY : ¬ G.Adj u y := by
    intro hh
    rcases hs.conflict.2.2 u y hh huy with ⟨_,h⟩|⟨h,_⟩
    · exact yv h
    · exact hs.conflict.1.ne h
  have noXY : ¬ G.Adj x y := ind x y (Or.inl hux) (Or.inr huy)
  let c := (Equiv.swap u x).trans (Equiv.swap x y)
  have cu : c u=y := by
    change Equiv.swap x y (Equiv.swap u x u)=y
    rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
  have cx : c x=u := by
    change Equiv.swap x y (Equiv.swap u x x)=u
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne xu.symm yu.symm]
  have cy : c y=x := by
    change Equiv.swap x y (Equiv.swap u x y)=x
    rw [Equiv.swap_apply_of_ne_of_ne yu xy.symm,Equiv.swap_apply_right]
  have cf (z : V) (zu : z≠u) (zx : z≠x) (zy : z≠y) : c z=z := by
    change Equiv.swap x y (Equiv.swap u x z)=z
    rw [Equiv.swap_apply_of_ne_of_ne zu zx,Equiv.swap_apply_of_ne_of_ne zx zy]
  have cv : c v=v := cf _ vu xv.symm yv.symm
  let g := c.trans f
  have gu : g u=f y := congrArg f cu
  have gx : g x=f u := congrArg f cx
  have gy : g y=f x := congrArg f cy
  have gv : g v=f v := congrArg f cv
  have gf (z : V) (zu : z≠u) (zx : z≠x) (zy : z≠y) : g z=f z := congrArg f (cf z zu zx zy)
  have us (z : V) (zu : z≠u) (zx : z≠x) (zy : z≠y)
      (hg : G.Adj u z) (hh : H.Adj (g u) (g z)) : False := by
    rw [gu,gf z zu zx zy] at hh
    exact zx ((uniqueA G H hs yu yv hux hxy).1 z hg hh.symm)
  have xs (z : V) (zu : z≠u) (zx : z≠x) (zy : z≠y)
      (hg : G.Adj x z) (hh : H.Adj (g x) (g z)) : False := by
    rw [gx,gf z zu zx zy] at hh
    exact (ind x z (Or.inl hux) (Or.inr hh)) hg
  have ys (z : V) (zu : z≠u) (zx : z≠x) (zy : z≠y)
      (hg : G.Adj y z) (hh : H.Adj (g y) (g z)) : False := by
    rw [gy,gf z zu zx zy] at hh
    exact no_dual G H hs hux huy hh hg zu
  refine ⟨g,⟨hux,by simpa [gu,gx] using huy.symm,?_⟩,gv,gx,gy⟩
  intro a b ha hb
  by_cases au : a=u
  · subst a
    by_cases bx : b=x
    · exact Or.inl ⟨rfl,bx⟩
    · by_cases by' : b=y
      · subst b; exact (noUY ha).elim
      · exact (us b ha.ne.symm bx by' ha hb).elim
  · by_cases ax : a=x
    · subst a
      by_cases bu : b=u
      · exact Or.inr ⟨rfl,bu⟩
      · by_cases by' : b=y
        · subst b; exact (noXY ha).elim
        · exact (xs b bu ha.ne.symm by' ha hb).elim
    · by_cases ay : a=y
      · subst a
        by_cases bu : b=u
        · subst b; exact (noUY ha.symm).elim
        · by_cases bx : b=x
          · subst b; exact (noXY ha.symm).elim
          · exact (ys b bu bx ha.ne.symm ha hb).elim
      · by_cases bu : b=u
        · subst b; exact (us a au ax ay ha.symm hb.symm).elim
        · by_cases bx : b=x
          · subst b; exact (xs a au ax ay ha.symm hb.symm).elim
          · by_cases by' : b=y
            · subst b; exact (ys a au ax ay ha.symm hb.symm).elim
            · rw [gf a au ax ay,gf b bu bx by'] at hb
              rcases hs.conflict.2.2 a b ha hb with ⟨h,_⟩|⟨_,h⟩
              · exact (au h).elim
              · exact (bu h).elim

theorem shared_H_neighbors {f : V ≃ V} {u v : V}
    (hs : SaturatedAt G H f u v)
    (hirr : G.degree u<G.maxDegree)
    (hn : ¬Packs G H)
    (hdel : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hnP : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x) :
    ∀ y, H.Adj (f u) (f y) → y≠v → H.Adj (f v) (f y) := by
  have ind := neighbor_union_indep G H hs hirr hn hdel hnP hmin
  intro y hy yv
  have yu : y≠u := fun e => H.irrefl (e ▸ hy)
  rcases reaches G H hs yu yv with ⟨x,hux,hxy⟩|⟨x,hx,hxy⟩
  · by_cases xv : x=v
    · simpa [xv] using hxy
    · obtain ⟨g,hg,gv,gx,gy⟩ := figure_switch G H hs hux hy hxy xv yv ind
      have sat' := sat_at G H hg hn hmin hnP
      have hv := sat'.gToH v hs.conflict.1
      have no := forbidsA G H sat' hs.conflict.1
      rw [gv,gx] at no
      exact (no hs.conflict.2.1.symm).elim
  · exact (ind x y (Or.inr hx) (Or.inr hy) hxy).elim

end OrePack
