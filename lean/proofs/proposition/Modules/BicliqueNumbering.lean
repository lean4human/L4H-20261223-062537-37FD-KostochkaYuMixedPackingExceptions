import BlockNumbering

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed distance-two neighborhood identifies each complete bipartite block. -/
theorem biclique_numbering (hp : 0 < G.maxDegree) (h : ∀ x, HasBiclique G x) :
    ∃ k : ℕ, ∃ e : V ≃ Fin k × (Fin G.maxDegree ⊕ Fin G.maxDegree),
      ∀ x y, G.Adj x y → (e x).1 = (e y).1 ∧
        (((∃ a, (e x).2 = Sum.inl a) ∧ (∃ b, (e y).2 = Sum.inr b)) ∨
         ((∃ a, (e x).2 = Sum.inr a) ∧ (∃ b, (e y).2 = Sum.inl b))) := by
  classical
  let n := G.maxDegree
  let block := fun x => insert x (G.neighborFinset x ∪
    univ.filter (fun y => ∃ z, G.Adj x z ∧ G.Adj z y))
  have ref (x : V) : x ∈ block x := mem_insert_self _ _
  have block_eq {x : V} {A B : Finset V} (xa : x ∈ A) (hb : BicliqueBlock G A B)
      (bn : B.Nonempty) : block x = A ∪ B := by
    ext y
    constructor
    · intro hy
      rcases mem_insert.mp hy with eq | hy
      · exact mem_union_left _ (eq.symm ▸ xa)
      rcases mem_union.mp hy with hy | hy
      · exact hb.2.1 _ (mem_union_left _ xa) _ ((G.mem_neighborFinset _ _).mp hy)
      · obtain ⟨z,hxz,hzy⟩ := (mem_filter.mp hy).2
        exact hb.2.1 _ (hb.2.1 _ (mem_union_left _ xa) _ hxz) _ hzy
    · intro hy
      apply mem_insert_of_mem
      rcases mem_union.mp hy with ha | hb'
      · obtain ⟨z,hz⟩ := bn
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z,
          hb.2.2.1 _ xa _ hz,(hb.2.2.1 _ ha _ hz).symm⟩)
      · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr (hb.2.2.1 _ xa _ hb'))
  have cons (x y : V) (hy : y ∈ block x) : block y = block x := by
    obtain ⟨A,B,ac,bc,xa,hb⟩ := h x
    have an : A.Nonempty := ⟨x,xa⟩
    have bn : B.Nonempty := card_pos.mp (bc.symm ▸ ac ▸ card_pos.mpr an)
    have eq := block_eq xa hb bn
    rw [eq] at hy ⊢
    rcases mem_union.mp hy with ya | yb
    · exact block_eq ya hb bn
    · simpa only [union_comm] using block_eq yb (biclique_symm G hb) an
  have size (x : V) : (block x).card = n + n := by
    obtain ⟨A,B,ac,bc,xa,hb⟩ := h x
    have bn : B.Nonempty := card_pos.mp (bc.symm ▸ ac ▸ card_pos.mpr ⟨x,xa⟩)
    rw [block_eq xa hb bn, card_union_of_disjoint hb.1, ac, bc]
  obtain ⟨k, eu, heu⟩ := number_blocks block (n+n) ref cons (univ : Finset V)
    (fun _ _ => subset_univ _) (fun x _ => size x)
  let u : V ≃ (univ : Finset V) :=
    { toFun := fun x => ⟨x, mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := u.trans eu
  have eLabel (x y : V) : (e x).1 = (e y).1 ↔ y ∈ block x := heu (u x) (u y)
  let rep (i : Fin k) : V := e.symm (i, ⟨0, by change 0 < n at hp; omega⟩)
  have repLabel (i : Fin k) : (e (rep i)).1 = i := by simp [rep]
  choose A B ac bc am ab using h
  have repBlock (i : Fin k) : block (rep i) = A (rep i) ∪ B (rep i) := by
    have bn : (B (rep i)).Nonempty := card_pos.mp (by rw [bc (rep i)]; exact hp)
    exact block_eq (am _) (ab _) bn
  let part (i : Fin k) : Fin n ⊕ Fin n ≃ {x : V // (e x).1 = i} :=
    ((Equiv.sumCongr ((A (rep i)).equivFinOfCardEq (ac _)).symm
        ((B (rep i)).equivFinOfCardEq (bc _)).symm).trans
      (Equiv.Finset.union _ _ (ab _).1)).trans
      { toFun := fun x => ⟨x, by
          have put (v : V) : v ∈ A (rep i) ∪ B (rep i) → v ∈ block (rep i) := by
            rw [repBlock i]
            exact id
          exact ((eLabel (rep i) x).mpr (put x x.property)).symm.trans (repLabel i)⟩
        invFun := fun x => ⟨x, by
          rw [← repBlock i]
          exact (eLabel (rep i) x).mp ((repLabel i).trans x.property.symm)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let labels : V ≃ Σ i : Fin k, {x : V // (e x).1 = i} :=
    { toFun := fun x => ⟨(e x).1, x, rfl⟩
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨i,x,hi⟩; cases hi; rfl }
  let iso : V ≃ Fin k × (Fin n ⊕ Fin n) := labels.trans
    ((Equiv.sigmaCongrRight fun i => (part i).symm).trans (Equiv.sigmaEquivProd _ _))
  refine ⟨k,iso,?_⟩
  have sides (x : V) (i : Fin k) (xi : (e x).1 = i) :
      ((∃ a, (iso x).2 = Sum.inl a) ∧ x ∈ A (rep i)) ∨
      ((∃ b, (iso x).2 = Sum.inr b) ∧ x ∈ B (rep i)) := by
    subst i
    let j := (e x).1
    let xsub : {y : V // (e y).1 = j} := ⟨x,rfl⟩
    have z : (iso x).2 = (part j).symm xsub := rfl
    have zx := (part j).apply_symm_apply xsub
    cases c : (part j).symm xsub with
    | inl a =>
      rw [c] at zx
      have xa : x ∈ A (rep j) := by
        have eq : (↑(((A (rep j)).equivFinOfCardEq (ac _)).symm a) : V) = x :=
          congrArg Subtype.val zx
        rw [← eq]
        exact (((A (rep j)).equivFinOfCardEq (ac _)).symm a).property
      exact Or.inl ⟨⟨a,z.trans c⟩,xa⟩
    | inr b =>
      rw [c] at zx
      have xb : x ∈ B (rep j) := by
        have eq : (↑(((B (rep j)).equivFinOfCardEq (bc _)).symm b) : V) = x :=
          congrArg Subtype.val zx
        rw [← eq]
        exact (((B (rep j)).equivFinOfCardEq (bc _)).symm b).property
      exact Or.inr ⟨⟨b,z.trans c⟩,xb⟩
  intro x y hxy
  have eq : (e x).1 = (e y).1 := (eLabel x y).mpr
    (mem_insert_of_mem (mem_union_left _ ((G.mem_neighborFinset _ _).mpr hxy)))
  refine ⟨eq,?_⟩
  rcases sides x _ rfl with ⟨h1,hx⟩ | ⟨h1,hx⟩ <;>
    rcases sides y _ eq.symm with ⟨h2,hy⟩ | ⟨h2,hy⟩
  · exact ((ab (rep (e x).1)).2.2.2.1 _ hx _ hy hxy).elim
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr ⟨h1,h2⟩
  · exact ((ab (rep (e x).1)).2.2.2.2 _ hx _ hy hxy).elim

end OrePack
