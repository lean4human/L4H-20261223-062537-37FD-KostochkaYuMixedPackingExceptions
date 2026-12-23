import StarEnd

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem centers_from_saturation {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (h1 : G.degree u=1) (hirr : G.degree u<G.maxDegree)
    (hn : ¬Packs G H)
    (hp : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hd : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hm : ∀ x, 0<G.degree x → G.degree u≤G.degree x) :
    ∀ x, x∉nbH H f u → G.degree x=1 := by
  have shared := shared_H_neighbors G H hs hirr hn hd hp hm
  have equal := H_neighbors_equal_off G H hs shared
  intro x hx
  by_cases xu : x=u
  · exact xu ▸ h1
  · have xv : x≠v := by intro eq; subst x; exact hx ((nbH_mem H f u v).mpr hs.conflict.2.1)
    rcases reaches G H hs xu xv with ⟨w,hw,hwx⟩|⟨w,hw,hwx⟩
    · have eq : (G.neighborFinset u).card=1 := by rw [G.card_neighborFinset_eq_degree,h1]
      obtain ⟨z,hz⟩ := card_eq_one.mp eq
      have hw' := (G.mem_neighborFinset u w).mpr hw
      have hv' := (G.mem_neighborFinset u v).mpr hs.conflict.1
      rw [hz,mem_singleton] at hw' hv'
      have wv : w=v := hw'.trans hv'.symm
      rw [wv] at hwx
      have hmem : x ∈ (nbH H f v).erase u := mem_erase.mpr ⟨xu,(nbH_mem H f v x).mpr hwx⟩
      rw [← equal] at hmem
      exact (hx (mem_erase.mp hmem).2).elim
    · exact (max_neighbors_min G H hs hm (hs.hToG w hw) hwx).trans h1

def Independent (A : Finset V) : Prop := ∀ x∈A, ∀ y∈A, ¬G.Adj x y

theorem independent_partition_of_stars (C : Finset V) (e : ℕ)
    (hc : C.card=e) (he : 2≤e) (hd : 2≤G.maxDegree)
    (hn : Fintype.card V=(G.maxDegree+1)*e)
    (center : ∀ x∈C, G.degree x=G.maxDegree)
    (leaf : ∀ x, x∉C → G.degree x=1)
    (star : ∀ x y,G.Adj x y →
      (G.degree x=1 ∧ G.degree y=G.maxDegree) ∨
      (G.degree y=1 ∧ G.degree x=G.maxDegree)) :
    ∃ A B : Finset V, A.card=e+1 ∧ B.card=e+1 ∧ Disjoint A B ∧
      Independent G A ∧ Independent G B ∧ Independent G (univ \ (A∪B)) := by
  have hcpos : 0<C.card := by omega
  obtain ⟨c,hc'⟩ := card_pos.mp hcpos
  have nc : Disjoint (G.neighborFinset c) C := by
    apply disjoint_left.mpr
    intro x hx hxC
    have h := (G.mem_neighborFinset c x).mp hx
    rcases star c x h with ⟨h,_⟩|⟨h,_⟩
    · have := center c hc'; omega
    · have := center x hxC; omega
  have cd : (G.neighborFinset c).card=G.maxDegree := by rw [G.card_neighborFinset_eq_degree,center c hc']
  obtain ⟨W,hW,wcard⟩ := exists_subset_card_eq (show 2≤(G.neighborFinset c).card by omega)
  let A := (C.erase c)∪W
  let R := univ \ (C∪G.neighborFinset c)
  have rcard : R.card=Fintype.card V-(e+G.maxDegree) := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint nc.symm,hc,cd,card_univ]
  have rlarge : e≤R.card := by
    rw [rcard,hn]
    have p : e≤G.maxDegree*(e-1) := by
      have a : 2*(e-1)≤G.maxDegree*(e-1) := Nat.mul_le_mul_right _ hd
      omega
    have eq : G.maxDegree*(e-1)+G.maxDegree=G.maxDegree*e := by
      rw [← Nat.mul_succ,show (e-1).succ=e by omega]
    have q : (G.maxDegree+1)*e=G.maxDegree*e+e := by ring
    rw [q]
    omega
  obtain ⟨T,hT,tcard⟩ := exists_subset_card_eq rlarge
  let B := insert c T
  have cW : ∀ x∈W, x∉C := fun x hx h => (disjoint_left.mp nc) (hW hx) h
  have cT : ∀ x∈T, x∉C := fun x hx h => (mem_sdiff.mp (hT hx)).2 (mem_union_left _ h)
  have nT : ∀ x∈T, ¬G.Adj c x := fun x hx h => (mem_sdiff.mp (hT hx)).2
    (mem_union_right _ ((G.mem_neighborFinset c x).mpr h))
  have ABc : A.card=e+1 := by
    have d : Disjoint (C.erase c) W := disjoint_left.mpr (fun x hxC hxW => cW x hxW (mem_erase.mp hxC).2)
    change ((C.erase c)∪W).card=e+1
    rw [card_union_of_disjoint d,card_erase_of_mem hc',hc,wcard]
    omega
  have Bcard : B.card=e+1 := by
    change (insert c T).card=e+1
    rw [card_insert_of_notMem (fun h=> cT c h hc'),tcard]
  have cl_ind : ∀ x y, x∉C → y∉C → ¬G.Adj x y := by
    intro x y hx hy hg
    have a := leaf x hx
    have b := leaf y hy
    rcases star x y hg with h|h <;> omega
  have center_ind : ∀ x∈C, ∀ y∈C, ¬G.Adj x y := by
    intro x hx y hy h
    have a := center x hx
    have b := center y hy
    rcases star x y h with h|h <;> omega
  have w_only (x : V) (hx : x∈W) (z : V) (hz : G.Adj x z) : z=c := by
    have hm := (G.mem_neighborFinset x c).mpr ((G.mem_neighborFinset c x).mp (hW hx)).symm
    have h1 : (G.neighborFinset x).card=1 := by rw [G.card_neighborFinset_eq_degree,leaf x (cW x hx)]
    have eq : G.neighborFinset x = {c} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by simpa using h1.le)).symm
    have hz' := (G.mem_neighborFinset x z).mpr hz
    rwa [eq,mem_singleton] at hz'
  refine ⟨A,B,ABc,Bcard,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hx|hx
    · rcases mem_insert.mp hy with rfl|hy
      · exact (mem_erase.mp hx).1 rfl
      · exact cT x hy (mem_erase.mp hx).2
    · rcases mem_insert.mp hy with heq|hy
      · exact cW x hx (heq.symm ▸ hc')
      · exact nT x hy ((G.mem_neighborFinset c x).mp (hW hx))
  · intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact center_ind x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
    · exact fun h => (mem_erase.mp hx).1 (w_only y hy x h.symm)
    · exact fun h => (mem_erase.mp hy).1 (w_only x hx y h)
    · exact cl_ind x y (cW x hx) (cW y hy)
  · intro x hx y hy
    rcases mem_insert.mp hx with hxc|hx <;> rcases mem_insert.mp hy with hyc|hy
    · rw [hxc,hyc]; exact G.irrefl
    · rw [hxc]; exact nT y hy
    · rw [hyc]; exact fun h => nT x hx h.symm
    · exact cl_ind x y (cT x hx) (cT y hy)
  · have no_center (x : V) (hx : x∈univ \ (A∪B)) : x∉C := by
      intro h
      by_cases eq : x=c
      · subst x
        exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_insert_self _ _))
      · exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨eq,h⟩)))
    intro x hx y hy
    exact cl_ind x y (no_center x hx) (no_center y hy)

end OrePack
