import Structure

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [Nonempty V] in
theorem H_neighbors_equal_off {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (shared : ∀ y, H.Adj (f u) (f y) → y≠v → H.Adj (f v) (f y)) :
    (nbH H f u).erase v = (nbH H f v).erase u := by
  have sub : (nbH H f u).erase v ⊆ (nbH H f v).erase u := by
    intro y hy
    have hy1 := (mem_erase.mp hy).1
    have hy2 := (nbH_mem H f u y).mp (mem_erase.mp hy).2
    exact mem_erase.mpr ⟨fun h => H.irrefl (h ▸ hy2),
      (nbH_mem H f v y).mpr (shared y hy2 hy1)⟩
  have c1 : ((nbH H f u).erase v).card = H.maxDegree-1 := by
    rw [card_erase_of_mem ((nbH_mem H f u v).mpr hs.conflict.2.1),nbH_card,hs.hAt]
  have c2 : ((nbH H f v).erase u).card = H.maxDegree-1 := by
    rw [card_erase_of_mem ((nbH_mem H f v u).mpr hs.conflict.2.1.symm),nbH_card,
      hs.gToH v hs.conflict.1]
  exact eq_of_subset_of_card_le sub (c2.trans c1.symm).le

theorem swap_H_neighbor {f : V ≃ V} {u v y : V} (hs : SaturatedAt G H f u v)
    (hy : H.Adj (f u) (f y)) (yv : y≠v) (hv : H.Adj (f v) (f y)) :
    UniqueConflict G H ((Equiv.swap u y).trans f) u v := by
  have yu : y≠u := fun eq => H.irrefl (eq ▸ hy)
  have vu : v≠u := hs.conflict.1.ne.symm
  have noUY : ¬ G.Adj u y := by
    intro hh
    rcases hs.conflict.2.2 u y hh hy with ⟨_,h⟩|⟨h,_⟩
    · exact yv h
    · exact hs.conflict.1.ne h
  let g := (Equiv.swap u y).trans f
  have gu : g u=f y := congrArg f (Equiv.swap_apply_left _ _)
  have gy : g y=f u := congrArg f (Equiv.swap_apply_right _ _)
  have gf (z : V) (zu : z≠u) (zy : z≠y) : g z=f z :=
    congrArg f (Equiv.swap_apply_of_ne_of_ne zu zy)
  have gv : g v=f v := gf _ vu yv.symm
  have ha := uniqueA G H hs yu yv hs.conflict.1 hv
  have us (z : V) (zu : z≠u) (zy : z≠y) (hG : G.Adj u z) (hH : H.Adj (g u) (g z)) :
      z=v := by
    rw [gu,gf z zu zy] at hH
    exact ha.1 z hG hH.symm
  have ys (z : V) (zu : z≠u) (zy : z≠y) (hG : G.Adj y z) (hH : H.Adj (g y) (g z)) :
      False := by
    rw [gy,gf z zu zy] at hH
    exact ha.2 z hH hG.symm
  have hv' : H.Adj (g u) (g v) := by rw [gu,gv]; exact hv.symm
  refine ⟨hs.conflict.1,hv',?_⟩
  intro a b hG hH
  change H.Adj (g a) (g b) at hH
  by_cases au : a=u
  · subst a
    by_cases by' : b=y
    · subst b
      exact (noUY hG).elim
    · exact Or.inl ⟨rfl,us b hG.ne.symm by' hG hH⟩
  · by_cases ay : a=y
    · subst a
      by_cases bu : b=u
      · subst b
        exact (noUY hG.symm).elim
      · exact (ys b bu hG.ne.symm hG hH).elim
    · by_cases bu : b=u
      · subst b
        exact Or.inr ⟨us a au ay hG.symm hH.symm,rfl⟩
      · by_cases by' : b=y
        · subst b
          exact (ys a au ay hG.symm hH.symm).elim
        · rw [gf a au ay,gf b bu by'] at hH
          rcases hs.conflict.2.2 a b hG hH with ⟨h,_⟩|⟨_,h⟩
          · exact (au h).elim
          · exact (bu h).elim

theorem H_neighbor_clique {f : V ≃ V} {u v : V}
    (hs : SaturatedAt G H f u v)
    (hirr : G.degree u<G.maxDegree)
    (hn : ¬Packs G H)
    (hdel : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hnP : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x) :
    ∀ y z, H.Adj (f u) (f y) → H.Adj (f u) (f z) → y≠z →
      H.Adj (f y) (f z) := by
  have shared := shared_H_neighbors G H hs hirr hn hdel hnP hmin
  intro y z hy hz hne
  by_cases yv : y=v
  · subst y
    exact shared z hz hne.symm
  · by_cases zv : z=v
    · subst z
      exact (shared y hy yv).symm
    · have yu : y≠u := fun e => H.irrefl (e ▸ hy)
      have zu : z≠u := fun e => H.irrefl (e ▸ hz)
      have yv' : y≠v := yv
      have hyv := shared y hy yv'
      let g := (Equiv.swap u y).trans f
      have hg : UniqueConflict G H g u v := swap_H_neighbor G H hs hy yv hyv
      have gs := sat_at G H hg hn hmin hnP
      have ns := shared_H_neighbors G H gs hirr hn hdel hnP hmin
      have he := H_neighbors_equal_off G H gs ns
      have gu : g u=f y := congrArg f (Equiv.swap_apply_left _ _)
      have gz : g z=f z := congrArg f (Equiv.swap_apply_of_ne_of_ne zu hne.symm)
      have gv : g v=f v :=
        congrArg f (Equiv.swap_apply_of_ne_of_ne (hs.conflict.1.ne.symm) yv'.symm)
      have hnz : z ∈ (nbH H g v).erase u := by
        refine mem_erase.mpr ⟨zu,?_⟩
        apply (nbH_mem H g v z).mpr
        rw [gv,gz]
        exact shared z hz zv
      rw [← he] at hnz
      have hx := (nbH_mem H g u z).mp (mem_erase.mp hnz).2
      rw [gu,gz] at hx
      exact hx

theorem swap_G_neighbor {f : V ≃ V} {u v x y : V} (hs : SaturatedAt G H f u v)
    (hx : G.Adj u x) (hy : G.Adj u y) (xy : H.Adj (f x) (f y)) (xv : x≠v)
    (ind : ∀ a b, (G.Adj u a ∨ H.Adj (f u) (f a)) →
      (G.Adj u b ∨ H.Adj (f u) (f b)) → ¬G.Adj a b) :
    UniqueConflict G H ((Equiv.swap u x).trans f) u y := by
  let g := (Equiv.swap u x).trans f
  have xu : x≠u := hx.ne.symm
  have yu : y≠u := hy.ne.symm
  have yx : y≠x := fun h => H.irrefl (h ▸ xy)
  have noUX : ¬H.Adj (f u) (f x) := by
    intro hh
    rcases hs.conflict.2.2 u x hx hh with ⟨_,h⟩|⟨h,_⟩
    · exact xv h
    · exact hs.conflict.1.ne h
  have gu : g u=f x := congrArg f (Equiv.swap_apply_left _ _)
  have gx : g x=f u := congrArg f (Equiv.swap_apply_right _ _)
  have gf (z : V) (zu : z≠u) (zx : z≠x) : g z=f z :=
    congrArg f (Equiv.swap_apply_of_ne_of_ne zu zx)
  have gy : g y=f y := gf _ yu yx
  have ha := uniqueA G H hs xu xv hy xy.symm
  have us (z : V) (zu : z≠u) (zx : z≠x) (hG : G.Adj u z) (hH : H.Adj (g u) (g z)) :
      z=y := by
    rw [gu,gf z zu zx] at hH
    exact ha.1 z hG hH.symm
  have xs (z : V) (zu : z≠u) (zx : z≠x) (hG : G.Adj x z) (hH : H.Adj (g x) (g z)) :
      False := by
    rw [gx,gf z zu zx] at hH
    exact (ind x z (Or.inl hx) (Or.inr hH)) hG
  have hxy' : H.Adj (g u) (g y) := by rw [gu,gy]; exact xy
  refine ⟨hy,hxy',?_⟩
  intro a b hG hH
  change H.Adj (g a) (g b) at hH
  by_cases au : a=u
  · subst a
    by_cases bx : b=x
    · subst b
      rw [gu,gx] at hH
      exact (noUX hH.symm).elim
    · exact Or.inl ⟨rfl,us b hG.ne.symm bx hG hH⟩
  · by_cases ax : a=x
    · subst a
      by_cases bu : b=u
      · subst b
        rw [gx,gu] at hH
        exact (noUX hH).elim
      · exact (xs b bu hG.ne.symm hG hH).elim
    · by_cases bu : b=u
      · subst b
        exact Or.inr ⟨us a au ax hG.symm hH.symm,rfl⟩
      · by_cases bx : b=x
        · subst b
          exact (xs a au ax hG.symm hH.symm).elim
        · rw [gf a au ax,gf b bu bx] at hH
          rcases hs.conflict.2.2 a b hG hH with ⟨h,_⟩|⟨_,h⟩
          · exact (au h).elim
          · exact (bu h).elim

theorem if_min_gt_one_then_H_matching {f : V ≃ V} {u v : V}
    (hs : SaturatedAt G H f u v)
    (hirr : G.degree u<G.maxDegree) (hm : 1<G.degree u)
    (hn : ¬Packs G H)
    (hdel : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hnP : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x) :
    H.maxDegree≤1 := by
  have hc : (G.neighborFinset u).card>1 := by simpa [G.card_neighborFinset_eq_degree] using hm
  have hv := (G.mem_neighborFinset u v).mpr hs.conflict.1
  have he : 0<((G.neighborFinset u).erase v).card := by
    rw [card_erase_of_mem hv]
    omega
  obtain ⟨x,hx⟩ := card_pos.mp he
  obtain ⟨xv,hux'⟩ := mem_erase.mp hx
  have hux := (G.mem_neighborFinset u x).mp hux'
  have ind := neighbor_union_indep G H hs hirr hn hdel hnP hmin
  obtain ⟨y,yv,huy,hxy,_⟩ := uniqueG_to_H G H hs hux xv ind
  let g := (Equiv.swap u x).trans f
  have hg : UniqueConflict G H g u y := swap_G_neighbor G H hs hux huy hxy xv ind
  have sat' := sat_at G H hg hn hmin hnP
  have cl := H_neighbor_clique G H sat' hirr hn hdel hnP hmin
  by_contra hbad
  have hcard : (nbH H g u).card>1 := by
    rw [nbH_card,sat'.hAt]
    omega
  have hmy := (nbH_mem H g u y).mpr hg.2.1
  have hp : 0<((nbH H g u).erase y).card := by
    rw [card_erase_of_mem hmy]; omega
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨zy,hz'⟩ := mem_erase.mp hz
  have hzH := (nbH_mem H g u z).mp hz'
  have hyH := cl y z hg.2.1 hzH zy.symm
  have gu : g u=f x := congrArg f (Equiv.swap_apply_left _ _)
  have gx : g x=f u := congrArg f (Equiv.swap_apply_right _ _)
  have gf (z : V) (zu : z≠u) (zx : z≠x) : g z=f z :=
    congrArg f (Equiv.swap_apply_of_ne_of_ne zu zx)
  have zu : z≠u := fun e => H.irrefl (e ▸ hzH)
  have zx : z≠x := by
    intro e
    subst z
    rw [gu,gx] at hzH
    rcases hs.conflict.2.2 u x hux hzH.symm with ⟨_,h⟩ | ⟨h,_⟩
    · exact xv h
    · exact hs.conflict.1.ne h
  have yx : y≠x := fun e => H.irrefl (e ▸ hxy)
  have yu : y≠u := huy.ne.symm
  rw [gu,gf z zu zx] at hzH
  rw [gf y yu yx,gf z zu zx] at hyH
  have zv : z≠v := fun e => forbidsA G H hs hux (e ▸ hzH)
  exact yx ((uniqueA G H hs zu zv hux hzH).1 y huy hyH)

end OrePack
