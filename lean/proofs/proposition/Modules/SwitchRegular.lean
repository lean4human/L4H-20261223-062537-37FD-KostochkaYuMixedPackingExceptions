import RegularSat

namespace OrePack

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

-- Swapping u and x leaves the unique new conflict at the edge from u to z.
omit [Fintype V] [Nonempty V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem switch_single {f : V ≃ V} {u v x z : V} (hf : UniqueConflict G H f u v)
    (hxv : x≠v)
    (HA : ∀ t,G.Adj u t → H.Adj (f t) (f x) → t=z)
    (HB : ∀ t,H.Adj (f u) (f t) → ¬G.Adj t x)
    (hG : G.Adj u z) (hH : H.Adj (f z) (f x)) :
    UniqueConflict G H ((Equiv.swap u x).trans f) u z := by
  let g := (Equiv.swap u x).trans f
  have xu : x≠u := by
    intro ex
    subst x
    exact HB v hf.2.1 hf.1.symm
  have zx : z≠x := fun e => H.irrefl (e ▸ hH)
  have zu : z≠u := hG.ne.symm
  have gu : g u=f x := congrArg f (Equiv.swap_apply_left _ _)
  have gx : g x=f u := congrArg f (Equiv.swap_apply_right _ _)
  have gf (w : V) (wu : w≠u) (wx : w≠x) : g w=f w :=
    congrArg f (Equiv.swap_apply_of_ne_of_ne wu wx)
  have untouched_ux : ¬(G.Adj u x ∧ H.Adj (f u) (f x)) := by
    rintro ⟨h1,h2⟩
    rcases hf.2.2 u x h1 h2 with ⟨_,h⟩|⟨h,_⟩
    · exact hxv h
    · exact hf.1.ne h
  have hu (w : V) (wu : w≠u) (wx : w≠x) (hg : G.Adj u w) (hh : H.Adj (g u) (g w)) :
      w=z := by
    rw [gu,gf w wu wx] at hh
    exact HA w hg hh.symm
  have hx (w : V) (wu : w≠u) (wx : w≠x) (hg : G.Adj x w) (hh : H.Adj (g x) (g w)) :
      False := by
    rw [gx,gf w wu wx] at hh
    exact HB w hh hg.symm
  have linked : H.Adj (g u) (g z) := by
    rw [gu,gf z zu zx]
    exact hH.symm
  refine ⟨hG,linked,?_⟩
  intro a b ha hb
  change H.Adj (g a) (g b) at hb
  by_cases au : a=u
  · subst a
    by_cases bx : b=x
    · subst b
      rw [gu,gx] at hb
      exact (untouched_ux ⟨ha,hb.symm⟩).elim
    · exact Or.inl ⟨rfl,hu b ha.ne.symm bx ha hb⟩
  · by_cases ax : a=x
    · subst a
      by_cases bu : b=u
      · subst b
        rw [gx,gu] at hb
        exact (untouched_ux ⟨ha.symm,hb⟩).elim
      · exact (hx b bu ha.ne.symm ha hb).elim
    · by_cases bu : b=u
      · subst b
        exact Or.inr ⟨hu a au ax ha.symm hb.symm,rfl⟩
      · by_cases bx : b=x
        · subst b
          exact (hx a au ax ha.symm hb.symm).elim
        · rw [gf a au ax,gf b bu bx] at hb
          rcases hf.2.2 a b ha hb with ⟨h,_⟩|⟨_,h⟩
          · exact (au h).elim
          · exact (bu h).elim

omit [Fintype V] [DecidableEq V] [Nonempty V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem rev_conflict {f : V ≃ V} {u v : V} (hf : UniqueConflict G H f u v) :
    UniqueConflict G H f v u :=
  ⟨hf.1.symm,hf.2.1.symm,fun a b ha hb => (hf.2.2 a b ha hb).symm⟩

omit [Fintype V] [DecidableEq V] [Nonempty V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem inv_conflict {f : V ≃ V} {u v : V} (hf : UniqueConflict G H f u v) :
    UniqueConflict H G f.symm (f u) (f v) := by
  refine ⟨hf.2.1,by simpa using hf.1,?_⟩
  intro a b ha hb
  have hh : H.Adj (f (f.symm a)) (f (f.symm b)) := by simpa using ha
  rcases hf.2.2 (f.symm a) (f.symm b) hb hh with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl ⟨by simpa using congrArg f ha,by simpa using congrArg f hb⟩
  · exact Or.inr ⟨by simpa using congrArg f ha,by simpa using congrArg f hb⟩

theorem adj_after_swap {f : V ≃ V} {a b : V}
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hf : UniqueConflict G H f a b) :
    (∀ w, G.Adj a w → ¬H.Adj (f w) (f b)) ∧
    (∀ w, H.Adj (f a) (f w) → ¬G.Adj w b) := by
  obtain ⟨links,_,_⟩ := sat_reg G H hf hn h
  have eq : countLinks G H f a b=0 := by simpa [ideal,hf.1.ne.symm] using links b
  unfold countLinks at eq
  constructor
  · intro w hG hH
    have hm := (waysA_mem G H f a b w).mpr ⟨hG,hH⟩
    have hp := Finset.card_pos.mpr ⟨w,hm⟩
    omega
  · intro w hH hG
    have hm := (waysB_mem G H f a b w).mpr ⟨hH,hG⟩
    have hp := Finset.card_pos.mpr ⟨w,hm⟩
    omega

theorem linkA_at {f : V ≃ V} {u v x z : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hxu : x≠u) (hxv : x≠v) (hG : G.Adj u z) (hH : H.Adj (f z) (f x)) :
    (∀ t,G.Adj u t → H.Adj (f t) (f x) → t=z) ∧
    (∀ t,H.Adj (f u) (f t) → ¬G.Adj t x) := by
  obtain ⟨links,_,_⟩ := sat_reg G H hf hn h
  have hL := links x
  simp [ideal,hxu,hxv,countLinks] at hL
  have hz := (waysA_mem G H f u x z).mpr ⟨hG,hH⟩
  have hp := Finset.card_pos.mpr ⟨z,hz⟩
  constructor
  · intro t hu hh
    have ht := (waysA_mem G H f u x t).mpr ⟨hu,hh⟩
    by_contra hn
    have sub : {t,z} ⊆ waysA G H f u x := by simp [Finset.insert_subset_iff,ht,hz]
    have c := Finset.card_le_card sub
    simp [hn] at c
    omega
  · intro t hu hh
    have ht := (waysB_mem G H f u x t).mpr ⟨hu,hh⟩
    have c := Finset.card_pos.mpr ⟨t,ht⟩
    omega

theorem switch_at_vertex {f : V ≃ V} {u v x z : V} (hf : UniqueConflict G H f u v)
    (hn : ¬ Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hxu : x≠u) (hxv : x≠v) (hG : G.Adj u z) (hH : H.Adj (f z) (f x)) :
    UniqueConflict G H ((Equiv.swap u x).trans f) u z := by
  obtain ⟨ha,hb⟩ := linkA_at G H hf hn h hxu hxv hG hH
  exact switch_single G H hf hxv ha hb hG hH

end OrePack

namespace OrePack

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem linkB_at {f : V ≃ V} {u v x z : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hxu : x≠u) (hxv : x≠v) (hH : H.Adj (f u) (f z)) (hG : G.Adj z x) :
    (∀ t,H.Adj (f u) (f t) → G.Adj t x → t=z) ∧
    (∀ t,G.Adj u t → ¬H.Adj (f t) (f x)) := by
  obtain ⟨links,_,_⟩ := sat_reg G H hf hn h
  have hL := links x
  simp [ideal,hxu,hxv,countLinks] at hL
  have hz := (waysB_mem G H f u x z).mpr ⟨hH,hG⟩
  have hp := Finset.card_pos.mpr ⟨z,hz⟩
  constructor
  · intro t hu hh
    have ht := (waysB_mem G H f u x t).mpr ⟨hu,hh⟩
    by_contra hn
    have sub : {t,z} ⊆ waysB G H f u x := by simp [Finset.insert_subset_iff,ht,hz]
    have c := Finset.card_le_card sub
    simp [hn] at c
    omega
  · intro t hu hh
    have ht := (waysA_mem G H f u x t).mpr ⟨hu,hh⟩
    have c := Finset.card_pos.mpr ⟨t,ht⟩
    omega

theorem switch_at_vertex_B {f : V ≃ V} {u v x z : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hxu : x≠u) (hxv : x≠v) (hH : H.Adj (f u) (f z)) (hG : G.Adj z x) :
    UniqueConflict G H ((Equiv.swap u x).trans f) x z := by
  have h' : 2*H.maxDegree*G.maxDegree≤Fintype.card V := by
    calc
      _ = 2*G.maxDegree*H.maxDegree := by ring
      _ ≤ _ := h
  have hn' : ¬ Packs H G := fun h => hn (pack_symm h)
  have hfi := inv_conflict G H hf
  have oldG : G.Adj (f.symm (f z)) (f.symm (f x)) := by simpa using hG
  have hi := switch_at_vertex H G hfi hn' h'
    (fun e=>hxu (f.injective e)) (fun e=>hxv (f.injective e)) hH oldG
  let p := (Equiv.swap (f u) (f x)).trans f.symm
  have hpU : p (f u)=x := by simp [p]
  have hpZ : p (f z)=z := by
    have zu : z≠u := fun e=>H.irrefl (e ▸ hH)
    have zx : z≠x := hG.ne
    change f.symm (Equiv.swap (f u) (f x) (f z))=z
    rw [Equiv.swap_apply_of_ne_of_ne (fun e=>zu (f.injective e)) (fun e=>zx (f.injective e))]
    simp
  have pe : p.symm=(Equiv.swap u x).trans f := by
    ext w
    change Equiv.swap (f u) (f x) (f w)=f (Equiv.swap u x w)
    by_cases wu : w=u
    · subst w; simp
    · by_cases wx : w=x
      · subst w; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e=>wu (f.injective e)) (fun e=>wx (f.injective e)),
          Equiv.swap_apply_of_ne_of_ne wu wx]
  have res := inv_conflict H G hi
  change UniqueConflict G H p.symm (p (f u)) (p (f z)) at res
  rw [hpU,hpZ,pe] at res
  exact res

theorem reach_regular {f : V ≃ V} {u v x : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hxu : x≠u) (hxv : x≠v) :
    (∃ t,G.Adj u t ∧ H.Adj (f t) (f x)) ∨ (∃ t,H.Adj (f u) (f t) ∧ G.Adj t x) := by
  obtain ⟨l,_,_⟩ := sat_reg G H hf hn h
  have eq := l x
  simp [ideal,hxu,hxv,countLinks] at eq
  by_cases h : 0<(waysA G H f u x).card
  · obtain ⟨t,ht⟩ := Finset.card_pos.mp h
    exact Or.inl ⟨t,(waysA_mem G H f u x t).mp ht⟩
  · have p : 0<(waysB G H f u x).card := by omega
    obtain ⟨t,ht⟩ := Finset.card_pos.mp p
    exact Or.inr ⟨t,(waysB_mem G H f u x t).mp ht⟩

end OrePack
