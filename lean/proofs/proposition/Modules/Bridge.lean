import Mathlib
import Target

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def incident (u : V) : Finset G.edgeSet := univ.filter (fun e => u ∈ (e : Sym2 V))

theorem incident_card (u : V) : (incident G u).card = G.degree u := by
  classical
  have e : (incident G u : Set G.edgeSet) ≃ G.incidenceSet u :=
    { toFun := fun x => ⟨x.val.val,⟨x.val.property,(mem_filter.mp x.property).2⟩⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,mem_filter.mpr ⟨mem_univ _,x.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← G.card_incidenceSet_eq_degree u, ← Fintype.card_congr e]
  exact (Fintype.card_coe _).symm

theorem edge_ore_bound {u v : V} (h : G.Adj u v) :
    G.degree u + G.degree v ≤ gardenThetaKY G := by
  classical
  let e : G.edgeSet := ⟨s(u,v), G.mem_edgeSet.mpr h⟩
  let U := incident G u
  let W := incident G v
  have eu : e ∈ U := mem_filter.mpr ⟨mem_univ _,Sym2.mem_mk_left _ _⟩
  have ew : e ∈ W := mem_filter.mpr ⟨mem_univ _,Sym2.mem_mk_right _ _⟩
  have inter : U ∩ W = {e} := by
    ext a
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨ha,hb⟩
      have hu : u ∈ (a : Sym2 V) := (mem_filter.mp ha).2
      have hv : v ∈ (a : Sym2 V) := (mem_filter.mp hb).2
      apply Subtype.ext
      exact Sym2.eq_of_ne_mem h.ne hu hv (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    · rintro rfl
      exact ⟨eu,ew⟩
  have union : (U ∪ W).erase e = G.lineGraph.neighborFinset e := by
    ext a
    rw [mem_erase,mem_union,SimpleGraph.mem_neighborFinset]
    change a ≠ e ∧ (a ∈ U ∨ a ∈ W) ↔ e ≠ a ∧ ∃ w, w ∈ (e : Sym2 V) ∧ w ∈ (a : Sym2 V)
    constructor
    · rintro ⟨hne,hx⟩
      refine ⟨hne.symm,?_⟩
      rcases hx with hu|hv
      · exact ⟨u,Sym2.mem_mk_left _ _,(mem_filter.mp hu).2⟩
      · exact ⟨v,Sym2.mem_mk_right _ _,(mem_filter.mp hv).2⟩
    · rintro ⟨hne,w,hw,ha⟩
      refine ⟨hne.symm,?_⟩
      change w ∈ s(u,v) at hw
      rcases Sym2.mem_iff.mp hw with rfl|rfl
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,ha⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,ha⟩)
  have he : e ∈ U ∪ W := mem_union_left W eu
  have c := card_union_add_card_inter U W
  rw [inter,card_singleton] at c
  have c' := congrArg Finset.card union
  rw [card_erase_of_mem he,SimpleGraph.card_neighborFinset_eq_degree] at c'
  have hd : G.degree u+G.degree v = G.lineGraph.degree e+2 := by
    have hp := card_pos.mpr ⟨e,he⟩
    change _ = U.card+W.card at c
    rw [show U.card=G.degree u from incident_card G u,
        show W.card=G.degree v from incident_card G v] at c
    omega
  rw [hd]
  have hb := G.lineGraph.degree_le_maxDegree e
  have irrel (F1 F2 : Fintype G.edgeSet) (D1 D2 : DecidableRel G.lineGraph.Adj) :
      @SimpleGraph.maxDegree G.edgeSet G.lineGraph F1 D1 =
      @SimpleGraph.maxDegree G.edgeSet G.lineGraph F2 D2 := by
    rw [Subsingleton.elim F1 F2,Subsingleton.elim D1 D2]
  have heq : G.lineGraph.maxDegree+2 = gardenThetaKY G := by
    unfold gardenThetaKY
    exact congrArg (·+2) (irrel _ _ _ _)
  exact (Nat.add_le_add_right hb 2).trans_eq heq

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem ore_two : 2 ≤ gardenThetaKY G := by
  unfold gardenThetaKY
  omega

end OrePack
