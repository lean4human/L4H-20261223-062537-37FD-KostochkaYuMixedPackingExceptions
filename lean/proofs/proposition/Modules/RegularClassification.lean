import BicliqueGlobal
import Exact

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem all_bicliques_or_all_cliques (hn : ¬Packs G H)
    (h : 2 * G.maxDegree * H.maxDegree ≤ Fintype.card V)
    (hdG : ∀ u v, G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H)
    (hdH : ∀ u v, H.Adj u v → Packs G (H.deleteEdges {s(u,v)}))
    (hG : 2 ≤ G.maxDegree) (hH : 2 ≤ H.maxDegree) :
    ((∀ x, HasBiclique G x) ∧ (∀ x, HasBiclique H x)) ∨
      (IsAllClique G ∧ IsAllClique H) := by
  have h' : 2 * H.maxDegree * G.maxDegree ≤ Fintype.card V := by
    calc _ = 2 * G.maxDegree * H.maxDegree := by ring
         _ ≤ _ := h
  have hn' : ¬Packs H G := fun p => hn (pack_symm p)
  have hdH' : ∀ a b, H.Adj a b → Packs (H.deleteEdges {s(a,b)}) G :=
    fun a b hab => pack_symm (hdH a b hab)
  have hdG' : ∀ a b, G.Adj a b → Packs H (G.deleteEdges {s(a,b)}) :=
    fun a b hab => pack_symm (hdG a b hab)
  have fromH {f : V ≃ V} {u v : V}
      (hf : UniqueConflict G H f u v)
      {A B : Finset V} (hb : BicliqueBlock H A B)
      (ha : f u ∈ A) (hbv : f v ∈ B) (ac : A.card = H.maxDegree) (bc : B.card = H.maxDegree) :
      (∀ x, HasBiclique G x) ∧ (∀ x, HasBiclique H x) := by
    have gAll := all_vertices_biclique G H hf hn h hdG hdH hG hH hb ha hbv ac bc
    obtain ⟨C,D,cc,dc,uC,vD,hCD⟩ := at_conflict_biclique G H hf hn h hdG hG hH hb ha hbv ac
    refine ⟨gAll, all_vertices_biclique H G (inv_conflict G H hf) hn' h' hdH' hdG' hH hG
      hCD ?_ ?_ cc dc⟩
    · simpa using uC
    · simpa using vD
  by_cases gg : IsAllClique G
  · by_cases hh : IsAllClique H
    · exact Or.inr ⟨gg,hh⟩
    · left
      obtain ⟨a,b,hab,hno⟩ :
          ∃ a b, H.Adj a b ∧ ¬∃ C : Finset V,
            C.card = H.maxDegree + 1 ∧ a ∈ C ∧ b ∈ C ∧ CliqueBlock H C := by
        simpa only [IsAllClique, not_forall, not_imp, exists_prop] using hh
      obtain ⟨f,hf⟩ := on_H_conflict hab (hdH a b hab) hn
      rcases (edge_component_form H G hn' h' hdH' hab).resolve_left hno with
        ⟨A,B,ac,bc,ha,hbv,hAB⟩
      exact fromH hf hAB (by simpa) (by simpa) ac bc
  · left
    obtain ⟨u,v,huv,hno⟩ :
        ∃ u v, G.Adj u v ∧ ¬∃ C : Finset V,
          C.card = G.maxDegree + 1 ∧ u ∈ C ∧ v ∈ C ∧ CliqueBlock G C := by
      simpa only [IsAllClique, not_forall, not_imp, exists_prop] using gg
    obtain ⟨f,hf⟩ := deletion_conflict G H huv (hdG u v huv) hn
    obtain ⟨C,D,cc,dc,uC,vD,hCD⟩ :=
      (edge_component_form G H hn h hdG huv).resolve_left hno
    have hfi := inv_conflict G H hf
    obtain ⟨A,B,ac,bc,ha,hbv,hAB⟩ :=
      at_conflict_biclique H G hfi hn' h' hdH' hH hG hCD (by simpa) (by simpa) cc
    exact fromH hf hAB ha hbv ac bc

end OrePack
