import CommonNeighbors

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

def CliqueBlock (C : Finset V) : Prop :=
  ClosedBlock G C ∧ ∀ a∈C, ∀ b∈C, a≠b → G.Adj a b

def BicliqueBlock (A B : Finset V) : Prop :=
  Disjoint A B ∧ ClosedBlock G (A∪B) ∧
  (∀ a∈A, ∀ b∈B,G.Adj a b) ∧ Independent G A ∧ Independent G B

theorem path_neighbor_eq {f : V ≃ V} {u v x : V}
    (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hux : G.Adj u x) (nvx : ¬G.Adj v x) (xv : x≠v) :
    G.neighborFinset x=G.neighborFinset v := by
  have er1 := (sat_reg G H hf hn h).2.1
  have er2 := (sat_reg G H (rev_conflict G H hf) hn h).2.1
  have hg := switch_at_vertex_B G H (rev_conflict G H hf) hn h xv hux.ne.symm hf.2.1.symm hux
  have er3 := (sat_reg G H hg hn h).2.1
  apply eq_of_subset_of_card_le
  · intro t ht
    apply (G.mem_neighborFinset v t).mpr
    exact induced_path_neighbor_subset G H hf hn h hux nvx xv t ((G.mem_neighborFinset x t).mp ht)
  · rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,er2,er3]

theorem biclique_from_nonclique
    (hn : ¬Packs G H)
    (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hd : ∀ u v,G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H)
    {u v x : V} (huv : G.Adj u v) (hux : G.Adj u x) (nvx : ¬G.Adj v x) (xv : x≠v) :
    ∃ A B : Finset V, A.card=G.maxDegree ∧ B.card=G.maxDegree ∧
      u∈A ∧ v∈B ∧ BicliqueBlock G A B := by
  obtain ⟨f,hf⟩ := deletion_conflict G H huv (hd u v huv) hn
  obtain ⟨z,huz,hzx⟩ := induced_path_link G H hf hn h hux xv nvx
  have zv : z≠v := by
    intro e
    subst z
    exact (adj_after_swap G H hn h hf).1 x hux hzx.symm
  have huempty := path_common_ends_empty G H hf hn h hux nvx huz hzx.symm xv zv
  let A := G.neighborFinset v
  let B := G.neighborFinset u
  have uA : u∈A := (G.mem_neighborFinset v u).mpr huv.symm
  have vB : v∈B := (G.mem_neighborFinset u v).mpr huv
  have hdisj : Disjoint A B := by
    apply disjoint_left.mpr
    intro a ha hb
    exact huempty a ((G.mem_neighborFinset u a).mp hb) ((G.mem_neighborFinset v a).mp ha)
  have hB (b : V) (hb : b∈B) : G.neighborFinset b=A := by
    have hub := (G.mem_neighborFinset u b).mp hb
    by_cases bv : b=v
    · subst b; rfl
    · exact path_neighbor_eq G H hf hn h hub (huempty b hub) bv
  have ac : A.card=G.maxDegree := by
    unfold A
    rw [G.card_neighborFinset_eq_degree]
    exact (sat_reg G H (rev_conflict G H hf) hn h).2.1
  have bc : B.card=G.maxDegree := by
    unfold B
    rw [G.card_neighborFinset_eq_degree]
    exact (sat_reg G H hf hn h).2.1
  have cross (a : V) (ha : a∈A) (b : V) (hb : b∈B) : G.Adj a b := by
    apply SimpleGraph.Adj.symm
    apply (G.mem_neighborFinset b a).mp
    rwa [hB b hb]
  have hA (a : V) (ha : a∈A) : G.neighborFinset a=B := by
    symm
    apply eq_of_subset_of_card_le
    · intro b hb
      exact (G.mem_neighborFinset a b).mpr (cross a ha b hb)
    · rw [G.card_neighborFinset_eq_degree,bc]
      exact G.degree_le_maxDegree _
  have closed : ClosedBlock G (A∪B) := by
    intro a ha b hb
    rcases mem_union.mp ha with ha|ha
    · apply mem_union_right
      have eq := (G.mem_neighborFinset a b).mpr hb
      rwa [hA a ha] at eq
    · apply mem_union_left
      have eq := (G.mem_neighborFinset a b).mpr hb
      rwa [hB a ha] at eq
  have indepA : Independent G A := by
    intro a ha b hb hab
    have h := (G.mem_neighborFinset a b).mpr hab
    rw [hA a ha] at h
    exact (disjoint_left.mp hdisj) hb h
  have indepB : Independent G B := by
    intro a ha b hb hab
    have h := (G.mem_neighborFinset a b).mpr hab
    rw [hB a ha] at h
    exact (disjoint_left.mp hdisj) h hb
  exact ⟨A,B,ac,bc,uA,vB,hdisj,closed,cross,indepA,indepB⟩

theorem edge_component_form (hn : ¬Packs G H)
    (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V)
    (hd : ∀ u v,G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H)
    {u v : V} (huv : G.Adj u v) :
    (∃ C : Finset V,C.card=G.maxDegree+1 ∧ u∈C ∧ v∈C ∧ CliqueBlock G C) ∨
    (∃ A B : Finset V,A.card=G.maxDegree ∧ B.card=G.maxDegree ∧ u∈A ∧ v∈B ∧ BicliqueBlock G A B) := by
  let C := insert u (G.neighborFinset u)
  have uC : u∈C := mem_insert_self _ _
  have vC : v∈C := mem_insert_of_mem ((G.mem_neighborFinset u v).mpr huv)
  obtain ⟨f,hf⟩ := deletion_conflict G H huv (hd u v huv) hn
  have ud := (sat_reg G H hf hn h).2.1
  have cc : C.card=G.maxDegree+1 := by
    change (insert u (G.neighborFinset u)).card=_
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,ud]
  by_cases cl : ∀ a∈C, ∀ b∈C,a≠b → G.Adj a b
  · left
    refine ⟨C,cc,uC,vC,?_,cl⟩
    intro a ha b hb
    have hsub : C.erase a⊆G.neighborFinset a := by
      intro z hz
      exact (G.mem_neighborFinset a z).mpr (cl a ha z (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)
    have hcd : (G.neighborFinset a).card≤(C.erase a).card := by
      rw [G.card_neighborFinset_eq_degree,card_erase_of_mem ha,cc,Nat.add_sub_cancel]
      exact G.degree_le_maxDegree _
    have eq := eq_of_subset_of_card_le hsub hcd
    have hm := (G.mem_neighborFinset a b).mpr hb
    rw [← eq] at hm
    exact (mem_erase.mp hm).2
  · push Not at cl
    obtain ⟨a,ha,b,hb,ab,hab⟩ := cl
    have au : a≠u := by
      intro eq
      subst a
      rcases mem_insert.mp hb with eb|hb
      · exact ab eb.symm
      · exact hab ((G.mem_neighborFinset u b).mp hb)
    have bu : b≠u := by
      intro eq
      subst b
      rcases mem_insert.mp ha with ea|ha
      · exact ab ea
      · exact hab ((G.mem_neighborFinset u a).mp ha).symm
    have hua := (G.mem_neighborFinset u a).mp ((mem_insert.mp ha).resolve_left au)
    have hub := (G.mem_neighborFinset u b).mp ((mem_insert.mp hb).resolve_left bu)
    obtain ⟨A,B,ac,bc,uA,aB,hdisj,hclosed,hcross,hia,hib⟩ :=
      biclique_from_nonclique G H hn h hd hua hub hab ab.symm
    have vB : v∈B := by
      have hv := hclosed u (mem_union_left _ uA) v huv
      exact (mem_union.mp hv).resolve_left (fun vv => hia u uA v vv huv)
    exact Or.inr ⟨A,B,ac,bc,uA,vB,hdisj,hclosed,hcross,hia,hib⟩

end OrePack
