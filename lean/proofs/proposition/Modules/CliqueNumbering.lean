import BlockNumbering

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem clique_numbering (h : IsAllClique G) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ x y, G.Adj x y →
      (e x).val < (Fintype.card V / (G.maxDegree + 1)) * (G.maxDegree + 1) ∧
      (e x).val / (G.maxDegree + 1) = (e y).val / (G.maxDegree + 1) := by
  classical
  let m := G.maxDegree + 1
  let block := fun x => insert x (G.neighborFinset x)
  let S := univ.filter (fun x => 0 < G.degree x)
  have ref (x : V) : x ∈ block x := mem_insert_self _ _
  have block_eq {x : V} {C : Finset V} (hx : x ∈ C) (hc : CliqueBlock G C) :
      block x = C := by
    ext y
    simp only [block, mem_insert, G.mem_neighborFinset]
    exact ⟨fun hy => hy.elim (fun eq => eq.symm ▸ hx) (hc.1 x hx y),
      fun hy => if he : y = x then Or.inl he else Or.inr (hc.2 x hx y hy (fun eq => he eq.symm))⟩
  have known (x : V) (hx : x ∈ S) : (block x).card = m ∧ CliqueBlock G (block x) := by
    obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj x).mp (mem_filter.mp hx).2
    obtain ⟨C,cc,xC,_,hC⟩ := h x y hy
    rw [block_eq xC hC]
    exact ⟨cc,hC⟩
  have stay (x : V) (hx : x ∈ S) : block x ⊆ S := by
    intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hy with he | hy
    · exact he.symm ▸ (mem_filter.mp hx).2
    · exact ((G.mem_neighborFinset x y).mp hy).degree_pos_right
  have cons (x y : V) (hy : y ∈ block x) : block y = block x := by
    rcases mem_insert.mp hy with he | hxy
    · simp [he]
    · have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,((G.mem_neighborFinset x y).mp hxy).degree_pos_left⟩
      exact block_eq hy (known x hx).2
  obtain ⟨k, eS, heS⟩ := number_blocks block m ref cons S stay (fun x hx => (known x hx).1)
  let eR := Fintype.equivFin {x : V // x ∉ S}
  let e' : V ≃ Fin (k * m + Fintype.card {x : V // x ∉ S}) :=
    (Equiv.sumCompl fun x => x ∈ S).symm.trans
      ((Equiv.sumCongr (eS.trans finProdFinEquiv) eR).trans finSumFinEquiv)
  have hc := Fintype.card_congr e'
  rw [Fintype.card_fin] at hc
  let e : V ≃ Fin (Fintype.card V) := e'.trans (finCongr hc.symm)
  have val (x : V) (hx : x ∈ S) :
      (e x).val = (eS ⟨x,hx⟩).1.val * m + (eS ⟨x,hx⟩).2.val := by
    simp only [e,e',Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hx,
      finCongr_apply, Fin.val_cast]
    simp only [Equiv.sumCongr, Equiv.coe_fn_mk, Sum.map_inl, Equiv.trans_apply,
      finSumFinEquiv_apply_left, Fin.val_castAdd]
    change _ + _ * _ = _
    ac_rfl
  have label (x : V) (hx : x ∈ S) :
      (e x).val / m = (eS ⟨x,hx⟩).1.val := by
    rw [val x hx, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (eS ⟨x,hx⟩).2.isLt,
      add_zero]
  refine ⟨e,?_⟩
  intro x y hxy
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,hxy.degree_pos_left⟩
  have hy : y ∈ S := mem_filter.mpr ⟨mem_univ _,hxy.degree_pos_right⟩
  have mp : 0 < m := Nat.succ_pos _
  have kbound : k ≤ Fintype.card V / m := (Nat.le_div_iff_mul_le mp).mpr (by omega)
  refine ⟨?_, ?_⟩
  · change (e x).val < Fintype.card V / m * m
    apply (Nat.div_lt_iff_lt_mul mp).mp
    rw [label x hx]
    exact (eS ⟨x,hx⟩).1.isLt.trans_le kbound
  rw [label x hx,label y hy]
  exact congrArg Fin.val ((heS ⟨x,hx⟩ ⟨y,hy⟩).mpr
    (mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hxy)))

end OrePack
