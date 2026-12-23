import StarPacking

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem H_blocks_from_minimum_one {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (h1 : G.degree u=1) (hirr : G.degree u<G.maxDegree)
    (hn : ¬Packs G H)
    (hp : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hd : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hh : ∀ a b,H.Adj a b → Packs G (H.deleteEdges {s(a,b)}))
    (hm : ∀ x, 0<G.degree x → G.degree u≤G.degree x) :
    ∀ x y,H.Adj x y → ∃ C : Finset V, C.card=H.maxDegree+1 ∧ x∈C ∧ y∈C ∧
      ClosedBlock H C ∧ (∀ a∈C, ∀ b∈C, a≠b → H.Adj a b) := by
  have star := minimum_one_forces_stars G H hs h1 hn hp hd hm hirr
  intro x y hxy
  obtain ⟨g,hg⟩ := hh x y hxy
  have hc (a b : V) (ha : G.Adj a b) (hb : H.Adj (g a) (g b)) :
      (g a=x ∧ g b=y) ∨ (g a=y ∧ g b=x) := by
    have e : s(g a,g b)=s(x,y) := by
      by_contra h
      exact hg a b ha (H.deleteEdges_adj.mpr ⟨hb,by simpa using h⟩)
    rcases (Sym2.mk_eq_mk_iff (p := (g a,g b)) (q := (x,y))).mp e with e|e
    · exact Or.inl ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
    · exact Or.inr ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have e : G.Adj (g.symm x) (g.symm y) := by
    by_contra h
    apply hn
    refine ⟨g,fun a b ha hb => ?_⟩
    rcases hc a b ha hb with ⟨eg,eh⟩|⟨eg,eh⟩
    · apply h
      rw [← eg,← eh,g.symm_apply_apply,g.symm_apply_apply]
      exact ha
    · apply h
      rw [← eg,← eh,g.symm_apply_apply,g.symm_apply_apply]
      exact ha.symm
  let a := g.symm x
  let b := g.symm y
  have hxy' : H.Adj (g a) (g b) := by simpa [a,b] using hxy
  have unique : UniqueConflict G H g a b := by
    refine ⟨e,hxy',?_⟩
    intro a' b' ha hb
    rcases hc a' b' ha hb with ⟨eg,eh⟩|⟨eg,eh⟩
    · exact Or.inl ⟨g.injective (eg.trans (g.apply_symm_apply x).symm),
        g.injective (eh.trans (g.apply_symm_apply y).symm)⟩
    · exact Or.inr ⟨g.injective (eg.trans (g.apply_symm_apply y).symm),
        g.injective (eh.trans (g.apply_symm_apply x).symm)⟩
  have hstar := star a b e
  rcases hstar with ⟨ha,hb⟩|⟨hb,ha⟩
  · have hm' (t : V) (ht : 0<G.degree t) : G.degree a≤G.degree t := by omega
    have hi : G.degree a<G.maxDegree := by omega
    have ss := sat_at G H unique hn hm' hp
    obtain ⟨C,hc,hCa,hCb,hclose,hclique⟩ := H_closed_clique G H ss hi hn hd hp hm'
    refine ⟨C,hc,?_,?_,hclose,hclique⟩
    · simpa [a] using hCa
    · simpa [b] using hCb
  · have hm' (t : V) (ht : 0<G.degree t) : G.degree b≤G.degree t := by omega
    have hi : G.degree b<G.maxDegree := by omega
    have rev : UniqueConflict G H g b a := by
      refine ⟨e.symm,hxy'.symm,?_⟩
      intro x y hx hy
      exact (unique.2.2 x y hx hy).symm
    have ss := sat_at G H rev hn hm' hp
    obtain ⟨C,hc,hCb,hCa,hclose,hclique⟩ := H_closed_clique G H ss hi hn hd hp hm'
    refine ⟨C,hc,?_,?_,hclose,hclique⟩
    · simpa [a] using hCa
    · simpa [b] using hCb

theorem minimum_one_contra {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (h1 : G.degree u=1) (hirr : G.degree u<G.maxDegree)
    (hn : ¬Packs G H)
    (hp : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hd : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hh : ∀ a b,H.Adj a b → Packs G (H.deleteEdges {s(a,b)}))
    (hm : ∀ x, 0<G.degree x → G.degree u≤G.degree x) (hH : 2≤H.maxDegree) :
    False := by
  let C := nbH H f u
  let e := H.maxDegree
  have hc : C.card=e := by simp [C,e,nbH_card,hs.hAt]
  have hncard := count_saturation_size G H hs
  rw [h1,Nat.add_comm 1] at hncard
  have center (x : V) (hx : x∈C) := hs.hToG x ((nbH_mem H f u x).mp hx)
  have leaf := centers_from_saturation G H hs h1 hirr hn hp hd hm
  have star := minimum_one_forces_stars G H hs h1 hn hp hd hm hirr
  obtain ⟨A,B,hA,hB,hAB,ia,ib,ir⟩ := independent_partition_of_stars G C e hc hH (by omega)
    hncard center leaf star
  have hsizes : 2*(e+1)≤Fintype.card V := by
    have hD : 3≤G.maxDegree+1 := by omega
    have hmul := Nat.mul_le_mul_right e hD
    change Fintype.card V=(G.maxDegree+1)*e at hncard
    omega
  have blocks := H_blocks_from_minimum_one G H hs h1 hirr hn hp hd hh hm
  obtain ⟨X,Y,hX,hY,hXY,hcX,hcY⟩ := two_closed_blocks H hsizes blocks
  exact hn (with_two_blocks G H hAB hXY (hA.trans hX.symm) (hB.trans hY.symm) ia ib ir hcX hcY)

theorem irregular_contra (hn : ¬Packs G H)
    (hp : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hd : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hh : ∀ a b,H.Adj a b → Packs G (H.deleteEdges {s(a,b)}))
    (hG : 2≤G.maxDegree) (hH : 2≤H.maxDegree)
    (hirr : ∃ a, 0<G.degree a ∧ G.degree a<G.maxDegree) : False := by
  obtain ⟨a,ha,ha'⟩ := hirr
  let Q (k : ℕ) := ∃ u : V, 0<G.degree u ∧ G.degree u=k
  have hQ : ∃ k,Q k := ⟨_,a,ha,rfl⟩
  obtain ⟨u,hu,hmin⟩ := Nat.find_spec hQ
  have hm (x : V) (hx : 0<G.degree x) : G.degree u≤G.degree x := by
    rw [hmin]
    exact Nat.find_min' hQ ⟨x,hx,rfl⟩
  have hi : G.degree u<G.maxDegree := (hm a ha).trans_lt ha'
  obtain ⟨v,f,hs⟩ := unique_at_min G H hn hp hd hu hm
  by_cases h1 : G.degree u=1
  · exact minimum_one_contra G H hs h1 hi hn hp hd hh hm hH
  · have hmatch := if_min_gt_one_then_H_matching G H hs hi (by omega) hn hd hp hm
    omega

end OrePack
