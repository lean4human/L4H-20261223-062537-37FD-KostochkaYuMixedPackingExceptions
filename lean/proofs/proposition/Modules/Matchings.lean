-- Source: chronoai-shining, CC BY 4.0. https://github.com/lean4human/L4H-20261223-062537-37FD-KostochkaYuMixedPackingExceptions/issues/2
-- Companion sources: https://github.com/lean4human/L4H-20261223-062537-37FC-GardenStrictBollobasEldridgeCatlin/issues/2
-- https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/2
-- Changes: attribution and module packaging.

import PartitionObstruction

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

noncomputable def uniqueNeighborPerm (G : SimpleGraph V) (h : gardenMatchingKY G) : Equiv.Perm V := by
  classical
  let f (u : V) : V := Classical.choose (h u)
  have hf (u : V) := (Classical.choose_spec (h u)).1
  have hf' (u v : V) (hAdj : G.Adj u v) : v=f u := (Classical.choose_spec (h u)).2 v hAdj
  have hff (u : V) : f (f u)=u := (hf' (f u) u (hf u).symm).symm
  exact ⟨f,f,hff,hff⟩

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem uniqueNeighborPerm_adj (G : SimpleGraph V) (h : gardenMatchingKY G) (u : V) :
    G.Adj u (uniqueNeighborPerm G h u) := Classical.choose_spec (h u) |>.1

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem uniqueNeighborPerm_eq (G : SimpleGraph V) (h : gardenMatchingKY G) (u v : V) (ha : G.Adj u v) :
    uniqueNeighborPerm G h u=v := ((Classical.choose_spec (h u)).2 v ha).symm

theorem matching_perm_cycleType (G : SimpleGraph V) (h : gardenMatchingKY G) :
    (uniqueNeighborPerm G h).cycleType = Multiset.replicate (Fintype.card V / 2) 2 := by
  classical
  let f := uniqueNeighborPerm G h
  have hn (u : V) : f u≠u := (uniqueNeighborPerm_adj G h u).ne.symm
  have hs : f.support = univ := by
    ext x
    simp [Equiv.Perm.mem_support,hn]
  have f2 : f^2=1 := by
    ext x
    simp only [pow_two,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
    exact uniqueNeighborPerm_eq G h (f x) x (uniqueNeighborPerm_adj G h x).symm
  have hne : f≠1 := by
    obtain ⟨x⟩ := ‹Nonempty V›
    intro he
    exact hn x (by rw [he];rfl)
  have ho : orderOf f=2 := (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one f2) |>.resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))
  obtain ⟨k,hk⟩ := Equiv.Perm.cycleType_prime_order (show (orderOf f).Prime from ho.symm ▸ Nat.prime_two)
  rw [ho] at hk
  have hc := f.sum_cycleType
  rw [hs,card_univ,hk,Multiset.sum_replicate,nsmul_eq_mul] at hc
  change f.cycleType = _
  have hk' : k+1 = Fintype.card V / 2 := by
    have hc' : (k+1)*2=Fintype.card V := by simpa only [Nat.cast_id] using hc
    omega
  rw [hk,hk']

theorem matching_packs_of_compl_matching (G H : SimpleGraph V) (hG : gardenMatchingKY G)
    (hH : ∃ M : Hᶜ.Subgraph, M.IsPerfectMatching) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v) := by
  obtain ⟨M,hm⟩ := hH
  have hM : gardenMatchingKY M.spanningCoe := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm
  let a := uniqueNeighborPerm G hG
  let b := uniqueNeighborPerm M.spanningCoe hM
  have hct : a.cycleType=b.cycleType := (matching_perm_cycleType G hG).trans (matching_perm_cycleType M.spanningCoe hM).symm
  obtain ⟨f,hf⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq hct)
  refine ⟨f,?_⟩
  intro u v hu
  have he : f (a u)=b (f u) := by
    have h := congrArg (fun t : Equiv.Perm V => t (f u)) hf
    simpa [Equiv.Perm.mul_apply] using h
  have hav := uniqueNeighborPerm_eq G hG u v hu
  have ha := uniqueNeighborPerm_adj M.spanningCoe hM (f u)
  change M.Adj (f u) (b (f u)) at ha
  rw [←he,show a u=v from hav] at ha
  exact ((H.compl_adj _ _).mp (M.adj_sub ha)).2

theorem matching_complement_case (G H : SimpleGraph V) [DecidableRel G.Adj] (hH : gardenMatchingKY H)
    (hG : ∀ u v, G.Adj u v → G.degree u+G.degree v≤Fintype.card V) :
    (∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v)) ∨
    ((∃ A : Finset V, A.card<Fintype.card V ∧ A.card%2=1 ∧ gardenCutKY G A) ∨ gardenLargeCliqueKY G) := by
  classical
  have hEven : Even (Fintype.card V) := by
    apply (Subgraph.IsPerfectMatching.even_card (M := (⊤ : H.Subgraph)))
    apply Subgraph.isPerfectMatching_iff.mpr
    simpa only [Subgraph.top_adj, gardenMatchingKY] using hH
  by_cases h : ∃ M : Gᶜ.Subgraph, M.IsPerfectMatching
  · left
    obtain ⟨f,hf⟩ := matching_packs_of_compl_matching H G hH h
    refine ⟨f.symm,?_⟩
    intro u v huv hcontra
    exact hf (f.symm u) (f.symm v) hcontra (by simpa using huv)
  · exact Or.inr (odd_components_exception G hEven hG h)
