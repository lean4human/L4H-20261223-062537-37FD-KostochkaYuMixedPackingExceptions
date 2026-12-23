-- Source: chronoai-shining, CC BY 4.0. https://github.com/lean4human/L4H-20261223-062537-37FD-KostochkaYuMixedPackingExceptions/issues/2
-- Companion sources: https://github.com/lean4human/L4H-20261223-062537-37FC-GardenStrictBollobasEldridgeCatlin/issues/2
-- https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/2
-- Changes: attribution and module packaging.

import Target
import Mathlib.Tactic

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def incidentEdgeVertices (G : SimpleGraph V) (u : V) : Finset G.edgeSet := by
  classical
  exact univ.filter (fun e => u ∈ e.val)

theorem incidentEdgeVertices_card (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (incidentEdgeVertices G u).card = G.degree u := by
  classical
  have he : (incidentEdgeVertices G u).image Subtype.val = G.incidenceFinset u := by
    ext e
    simp only [incidentEdgeVertices,mem_image,mem_filter,mem_univ,true_and,SimpleGraph.mem_incidenceFinset]
    constructor
    · rintro ⟨v,hu,rfl⟩
      exact ⟨v.property,hu⟩
    · rintro ⟨h,hu⟩
      exact ⟨⟨e,h⟩,hu,rfl⟩
  rw [←G.card_incidenceFinset_eq_degree,←he,card_image_of_injective _ Subtype.val_injective]

theorem incident_inter_eq_singleton (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    incidentEdgeVertices G u ∩ incidentEdgeVertices G v =
      {⟨s(u,v),G.mem_edgeSet.mpr h⟩} := by
  classical
  ext e
  simp only [incidentEdgeVertices,mem_inter,mem_filter,mem_univ,true_and,mem_singleton,Subtype.ext_iff]
  constructor
  · intro he
    have hne := h.ne
    have hmem : ∀ s : Sym2 V, u∈s → v∈s → s=s(u,v) := by
      intro s
      induction s using Sym2.inductionOn with
      | _ a b =>
        simp only [Sym2.mem_iff,Sym2.eq_iff]
        rintro (h1|h1) (h2|h2)
        · exact (hne (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1.symm,h2.symm⟩
        · exact Or.inr ⟨h2.symm,h1.symm⟩
        · exact (hne (h1.trans h2.symm)).elim
    exact hmem e.val he.1 he.2
  · intro he
    simp [he]

noncomputable local instance (G : SimpleGraph V) : DecidableRel G.lineGraph.Adj := Classical.decRel _

theorem line_degree_formula (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    let e : G.edgeSet := ⟨s(u,v),G.mem_edgeSet.mpr h⟩
    G.degree u + G.degree v = G.lineGraph.degree e + 2 := by
  classical
  dsimp only
  let e : G.edgeSet := ⟨s(u,v),G.mem_edgeSet.mpr h⟩
  let A := incidentEdgeVertices G u
  let B := incidentEdgeVertices G v
  have hi : A ∩ B = {e} := incident_inter_eq_singleton G h
  have h1 := card_union_add_card_inter A B
  rw [hi,card_singleton] at h1
  have hA : A.card = G.degree u := incidentEdgeVertices_card G u
  have hB : B.card = G.degree v := incidentEdgeVertices_card G v
  have hmem : e ∈ A∪B := by
    apply mem_union_left
    simp [A,e,incidentEdgeVertices]
  have he : (A∪B).erase e = G.lineGraph.neighborFinset e := by
    ext s
    simp only [A,B,mem_erase,mem_union,incidentEdgeVertices,mem_filter,mem_univ,true_and,
      SimpleGraph.mem_neighborFinset,SimpleGraph.lineGraph_adj_iff_exists]
    constructor
    · intro hs
      refine ⟨hs.1.symm,?_⟩
      rcases hs.2 with hu|hv
      · exact ⟨u,Sym2.mem_mk_left _ _,hu⟩
      · exact ⟨v,Sym2.mem_mk_right _ _,hv⟩
    · rintro ⟨hne,w,hw,hs⟩
      refine ⟨hne.symm,?_⟩
      change w∈s(u,v) at hw
      rcases Sym2.mem_iff.mp hw with rfl|rfl
      · exact Or.inl hs
      · exact Or.inr hs
  have hdeg := congrArg Finset.card he
  rw [card_erase_of_mem hmem,SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  change G.degree u+G.degree v=G.lineGraph.degree e+2
  have hpos : 0 < (A∪B).card := card_pos.mpr ⟨e,hmem⟩
  omega

theorem maxDegree_instance_irrel {W : Type} (X : SimpleGraph W) (F1 F2 : Fintype W) (D1 D2 : DecidableRel X.Adj) :
    @SimpleGraph.maxDegree W X F1 D1 = @SimpleGraph.maxDegree W X F2 D2 := by
  rw [Subsingleton.elim F1 F2, Subsingleton.elim D1 D2]

theorem ore_edge_bound (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    G.degree u+G.degree v ≤ gardenThetaKY G := by
  classical
  let e : G.edgeSet := ⟨s(u,v),G.mem_edgeSet.mpr h⟩
  have he : G.degree u+G.degree v = G.lineGraph.degree e+2 := line_degree_formula G h
  have hb := G.lineGraph.degree_le_maxDegree e
  have hm : G.lineGraph.degree e+2 ≤ G.lineGraph.maxDegree+2 := Nat.add_le_add_right hb 2
  have hEq : G.lineGraph.maxDegree+2 = gardenThetaKY G := by
    unfold gardenThetaKY
    exact congrArg (·+2) (maxDegree_instance_irrel G.lineGraph _ _ _ _)
  rw [←hEq]
  exact he.le.trans hm
