-- Source: chronoai-shining, CC BY 4.0. https://github.com/lean4human/L4H-20261223-062537-37FD-KostochkaYuMixedPackingExceptions/issues/2
-- Companion sources: https://github.com/lean4human/L4H-20261223-062537-37FC-GardenStrictBollobasEldridgeCatlin/issues/2
-- https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/2
-- Changes: attribution and module packaging.

import Matchings

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
theorem balanced_cut_of_degree_bound (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : Finset V) (hproper : A.card<Fintype.card V)
    (hodd : A.card%2=1) (hcut : gardenCutKY H A)
    (hmax : 2*H.maxDegree≤Fintype.card V) :
    2*A.card=Fintype.card V := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<Aᶜ.card by rw [card_compl]; omega)
  have hb' : b∉A := mem_compl.mp hb
  have hda : H.neighborFinset a=Aᶜ := by
    ext v
    rw [mem_neighborFinset,mem_compl,hcut]
    simp [ha]
  have hdb : H.neighborFinset b=A := by
    ext v
    rw [mem_neighborFinset,hcut]
    simp [hb']
  have he1 := congrArg Finset.card hda
  have he2 := congrArg Finset.card hdb
  rw [card_neighborFinset_eq_degree,card_compl] at he1
  rw [card_neighborFinset_eq_degree] at he2
  have h1 := H.degree_le_maxDegree a
  have h2 := H.degree_le_maxDegree b
  omega

theorem first_matching_case (G H : SimpleGraph V) [DecidableRel H.Adj]
    (hg : gardenMatchingKY G) (hmax : 2*H.maxDegree≤Fintype.card V) :
    (∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v)) ∨
      ((∃ A : Finset V, 2*A.card=Fintype.card V ∧ A.card%2=1 ∧ gardenCutKY H A) ∨ gardenLargeCliqueKY H) := by
  have hH : ∀ u v, H.Adj u v → H.degree u+H.degree v≤Fintype.card V := by
    intro u v _
    have h1 := H.degree_le_maxDegree u
    have h2 := H.degree_le_maxDegree v
    omega
  rcases matching_complement_case H G hg hH with ⟨f,hf⟩|⟨A,hA,hodd,hcut⟩|hclique
  · left
    refine ⟨f.symm,?_⟩
    intro u v huv hcontra
    exact hf (f.symm u) (f.symm v) hcontra (by simpa using huv)
  · right; left
    exact ⟨A,balanced_cut_of_degree_bound H A hA hodd hcut hmax,hodd,hcut⟩
  · exact Or.inr (Or.inr hclique)

omit [DecidableEq V] [Nonempty V] in
theorem small_degree_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : G.maxDegree≤1) (hz : ¬∃ z, G.degree z=0) :
    gardenMatchingKY G := by
  intro u
  apply degree_eq_one_iff_existsUnique_adj.mp
  have h1 := G.degree_le_maxDegree u
  have h2 : G.degree u≠0 := fun h => hz ⟨u,h⟩
  omega

theorem mixed_packing_low_degree
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hsmall : G.maxDegree≤1 ∨ H.maxDegree≤1)
    (h : gardenThetaKY G * H.maxDegree ≤ Fintype.card V) :
    (∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v)) ∨
      (gardenMatchingKY G ∧
        ((∃ A : Finset V, 2 * A.card = Fintype.card V ∧ A.card % 2 = 1 ∧
            gardenCutKY H A) ∨ gardenLargeCliqueKY H)) ∨
      (gardenMatchingKY H ∧
        ((∃ A : Finset V, A.card < Fintype.card V ∧ A.card % 2 = 1 ∧
            gardenCutKY G A) ∨ gardenLargeCliqueKY G)) := by
  rcases hsmall with hg|hh
  · by_cases hz : ∃ z, G.degree z=0
    · exact Or.inl (mixed_ore_when_small_first G H hg hz h)
    · have hm := small_degree_matching G hg hz
      have hmax := (Nat.mul_le_mul_right H.maxDegree (ore_degree_ge_two G)).trans h
      rcases first_matching_case G H hm hmax with hp|he
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨hm,he⟩)
  · by_cases hz : ∃ z, H.degree z=0
    · exact Or.inl (mixed_ore_when_small_second G H hh hz h)
    · have hm := small_degree_matching H hh hz
      obtain ⟨u⟩ := ‹Nonempty V›
      have hd : H.degree u=1 := degree_eq_one_iff_existsUnique_adj.mpr (hm u)
      have hmax : H.maxDegree=1 := by have hd' := H.degree_le_maxDegree u; omega
      rw [hmax,mul_one] at h
      rcases matching_complement_case G H hm (fun _ _ ha => (ore_edge_bound G ha).trans h) with hp|he
      · exact Or.inl hp
      · exact Or.inr (Or.inr ⟨hm,he⟩)
