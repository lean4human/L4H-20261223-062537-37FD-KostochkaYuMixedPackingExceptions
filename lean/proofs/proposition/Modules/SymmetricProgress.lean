-- Source: chronoai-shining, CC BY 4.0. https://github.com/lean4human/L4H-20261223-062537-37FD-KostochkaYuMixedPackingExceptions/issues/2
-- Companion sources: https://github.com/lean4human/L4H-20261223-062537-37FC-GardenStrictBollobasEldridgeCatlin/issues/2
-- https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/2
-- Changes: attribution and module packaging.

import PackingProgress
import OreBridge

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] in
theorem degree_one_neighbor_finset {u v : V} (h : G.Adj u v) (hmax : G.maxDegree≤1) :
    G.neighborFinset u = {v} := by
  classical
  have hv : v∈G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
  have hd : (G.neighborFinset u).card ≤ 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree u).trans hmax
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simpa using hd)).symm

theorem degree_one_forbiddenA (f : V ≃ V) {u v : V} (h : G.Adj u v) (hmax : G.maxDegree≤1) :
    (forbiddenA G H f u).card = H.degree (f v) := by
  unfold forbiddenA
  rw [degree_one_neighbor_finset G h hmax, singleton_biUnion, card_map,SimpleGraph.card_neighborFinset_eq_degree]

theorem degree_one_ore_packing (hg : G.maxDegree≤1) (hh : gardenThetaKY H < Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v) := by
  classical
  let S (k : ℕ) : Prop := ∃ f : V ≃ V, (conflicts G H f).card = k
  have hS : ∃ k, S k := ⟨_,Equiv.refl V,rfl⟩
  obtain ⟨f,hf⟩ := Nat.find_spec hS
  refine ⟨f,?_⟩
  intro u v huv hfl
  have hA := degree_one_forbiddenA G H f huv hg
  have hB := forbiddenB_card G H f u
  have hB' : (forbiddenB G H f u).card ≤ H.degree (f u) :=
    hB.trans (by simpa using Nat.mul_le_mul_left (H.degree (f u)) hg)
  have hs := ore_edge_bound H hfl
  have h : (forbiddenA G H f u).card+(forbiddenB G H f u).card < Fintype.card V := by omega
  obtain ⟨f',hf'⟩ := swap_improves_of_bound G H huv hfl h
  exact (not_lt_of_ge (Nat.find_min' hS ⟨f',rfl⟩)) (hf ▸ hf')

omit [DecidableEq V] in
theorem ore_degree_ge_two (G : SimpleGraph V) : 2≤gardenThetaKY G := by
  unfold gardenThetaKY
  omega

theorem symmetric_ore_small_degree (hd : G.maxDegree≤1 ∨ H.maxDegree≤1)
    (h : gardenThetaKY G*gardenThetaKY H < 2*Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v) := by
  rcases hd with hg|hh
  · apply degree_one_ore_packing G H hg
    have he := Nat.mul_le_mul_right (gardenThetaKY H) (ore_degree_ge_two G)
    omega
  · have he := Nat.mul_le_mul_left (gardenThetaKY G) (ore_degree_ge_two H)
    have hG : gardenThetaKY G<Fintype.card V := by omega
    obtain ⟨f,hf⟩ := degree_one_ore_packing H G hh hG
    refine ⟨f.symm,?_⟩
    intro u v huv hcontra
    have h' := hf (f.symm u) (f.symm v) hcontra
    exact h' (by simpa using huv)

theorem mixed_ore_packing (h : gardenThetaKY G*H.maxDegree+gardenThetaKY H*G.maxDegree < 2*Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v) := by
  exact mixed_endpoint_packing G H _ _ (fun _ _ => ore_edge_bound G) (fun _ _ => ore_edge_bound H) h
