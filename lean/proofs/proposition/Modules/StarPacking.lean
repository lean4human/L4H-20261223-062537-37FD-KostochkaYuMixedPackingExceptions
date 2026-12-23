import StarPartition

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

def ClosedBlock (C : Finset V) : Prop := ∀ x∈C, ∀ y, H.Adj x y → y∈C

theorem H_closed_clique {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (hirr : G.degree u<G.maxDegree)
    (hn : ¬Packs G H)
    (hdel : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hnP : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x) :
    ∃ C : Finset V, C.card=H.maxDegree+1 ∧ f u∈C ∧ f v∈C ∧ ClosedBlock H C ∧
      ∀ x∈C, ∀ y∈C, x≠y → H.Adj x y := by
  let C := insert (f u) (H.neighborFinset (f u))
  have hu : f u∈C := mem_insert_self _ _
  have hv : f v∈C := mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr hs.conflict.2.1)
  have csize : C.card=H.maxDegree+1 := by
    change (insert (f u) (H.neighborFinset (f u))).card = _
    rw [card_insert_of_notMem (by simp),H.card_neighborFinset_eq_degree,hs.hAt]
  have clique : ∀ x∈C, ∀ y∈C, x≠y → H.Adj x y := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with ex|hx <;> rcases mem_insert.mp hy with ey|hy
    · exact (ne (ex.trans ey.symm)).elim
    · rw [ex]; exact (H.mem_neighborFinset _ _).mp hy
    · rw [ey]; exact ((H.mem_neighborFinset _ _).mp hx).symm
    · have a : H.Adj (f u) (f (f.symm x)) := by simpa using (H.mem_neighborFinset _ _).mp hx
      have b : H.Adj (f u) (f (f.symm y)) := by simpa using (H.mem_neighborFinset _ _).mp hy
      simpa using H_neighbor_clique G H hs hirr hn hdel hnP hmin (f.symm x) (f.symm y) a b
        (fun e => ne (f.symm.injective e))
  refine ⟨C,csize,hu,hv,?_,clique⟩
  intro x hx y hy
  have hsub : C.erase x ⊆ H.neighborFinset x := by
    intro z hz
    exact (H.mem_neighborFinset _ _).mpr (clique x hx z (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)
  have hcard : (H.neighborFinset x).card ≤ (C.erase x).card := by
    rw [H.card_neighborFinset_eq_degree,card_erase_of_mem hx,csize,Nat.add_sub_cancel]
    exact H.degree_le_maxDegree _
  have eq := eq_of_subset_of_card_le hsub hcard
  have hmem := (H.mem_neighborFinset _ _).mpr hy
  rw [← eq] at hmem
  exact (mem_erase.mp hmem).2

theorem with_two_blocks {A B C D : Finset V} (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hA : A.card=C.card) (hB : B.card=D.card)
    (ia : Independent G A) (ib : Independent G B) (ir : Independent G (univ \ (A∪B)))
    (hc : ClosedBlock H C) (hd : ClosedBlock H D) :
    Packs G H := by
  let ea := A.equivOfCardEq hA
  let eb := B.equivOfCardEq hB
  let e : (A∪B : Finset V) ≃ (C∪D : Finset V) :=
    ((Equiv.Finset.union A B hAB).symm.trans (Equiv.sumCongr ea eb)).trans (Equiv.Finset.union C D hCD)
  let f := e.extendSubtype
  have mapA (x : V) (hx : x∈A) : f x∈C := by
    have hx' : x∈A∪B := mem_union_left _ hx
    have eq := e.extendSubtype_apply_of_mem x hx'
    change f x = (e ⟨x,hx'⟩ : V) at eq
    rw [eq]
    have ex : (Equiv.Finset.union A B hAB).symm ⟨x,hx'⟩ = Sum.inl ⟨x,hx⟩ := by
      apply (Equiv.Finset.union A B hAB).injective
      simp
    show (↑(e ⟨x,hx'⟩) : V) ∈ C
    simp [e,Equiv.trans_apply,ex]
  have mapB (x : V) (hx : x∈B) : f x∈D := by
    have hx' : x∈A∪B := mem_union_right _ hx
    have eq := e.extendSubtype_apply_of_mem x hx'
    change f x = (e ⟨x,hx'⟩ : V) at eq
    rw [eq]
    have ex : (Equiv.Finset.union A B hAB).symm ⟨x,hx'⟩ = Sum.inr ⟨x,hx⟩ := by
      apply (Equiv.Finset.union A B hAB).injective
      simp
    show (↑(e ⟨x,hx'⟩) : V) ∈ D
    simp [e,Equiv.trans_apply,ex]
  have mapR (x : V) (hx : x∈univ \ (A∪B)) : f x∉C∪D :=
    e.extendSubtype_not_mem x (mem_sdiff.mp hx).2
  have partition (x : V) : x∈A ∨ x∈B ∨ x∈univ \ (A∪B) := by
    by_cases ha : x∈A
    · exact Or.inl ha
    · by_cases hb : x∈B
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim ha hb⟩))
  refine ⟨f,fun x y hg hh => ?_⟩
  rcases partition x with hx|hx|hx <;> rcases partition y with hy|hy|hy
  · exact ia x hx y hy hg
  · exact (disjoint_left.mp hCD) (hc _ (mapA x hx) _ hh) (mapB y hy)
  · exact mapR y hy (mem_union_left _ (hc _ (mapA x hx) _ hh))
  · exact (disjoint_left.mp hCD) (mapA y hy) (hd _ (mapB x hx) _ hh)
  · exact ib x hx y hy hg
  · exact mapR y hy (mem_union_right _ (hd _ (mapB x hx) _ hh))
  · exact mapR x hx (mem_union_left _ (hc _ (mapA y hy) _ hh.symm))
  · exact mapR x hx (mem_union_right _ (hd _ (mapB y hy) _ hh.symm))
  · exact ir x hx y hy hg

theorem two_closed_blocks {e : ℕ} (hcard : 2*e≤Fintype.card V)
    (hClique : ∀ x y,H.Adj x y → ∃ C : Finset V, C.card=e ∧ x∈C ∧ y∈C ∧
      ClosedBlock H C ∧ (∀ a∈C, ∀ b∈C, a≠b → H.Adj a b)) :
    ∃ C D : Finset V, C.card=e ∧ D.card=e ∧ Disjoint C D ∧ ClosedBlock H C ∧ ClosedBlock H D := by
  have first : ∃ C : Finset V, C.card=e ∧ ClosedBlock H C := by
    by_cases he : ∃ x y,H.Adj x y
    · obtain ⟨x,y,hy⟩ := he
      obtain ⟨C,hc,_,_,hC,_⟩ := hClique x y hy
      exact ⟨C,hc,hC⟩
    · obtain ⟨C,_,hc⟩ := exists_subset_card_eq
          (show e≤(univ : Finset V).card by rw [card_univ]; omega)
      exact ⟨C,hc,fun x _ y h => (he ⟨x,y,h⟩).elim⟩
  obtain ⟨C,hC,hclosed⟩ := first
  let R := univ \ C
  have hr : e≤R.card := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ C),card_univ,hC]
    omega
  by_cases hEdge : ∃ x∈R, ∃ y,H.Adj x y
  · obtain ⟨x,hx,y,hy⟩ := hEdge
    obtain ⟨D,hD,hxD,_,hd,hcl⟩ := hClique x y hy
    have hxC := (mem_sdiff.mp hx).2
    have hdisjoint : Disjoint C D := by
      apply disjoint_left.mpr
      intro z hzc hzd
      exact hxC (hclosed z hzc x (hcl z hzd x hxD (fun eq => hxC (eq ▸ hzc))))
    exact ⟨C,D,hC,hD,hdisjoint,hclosed,hd⟩
  · obtain ⟨D,hDR,hD⟩ := exists_subset_card_eq hr
    refine ⟨C,D,hC,hD,disjoint_left.mpr (fun x hx hD => (mem_sdiff.mp (hDR hD)).2 hx),
      hclosed,fun x hx y he => ?_⟩
    exact (hEdge ⟨x,hDR hx,y,he⟩).elim

end OrePack
