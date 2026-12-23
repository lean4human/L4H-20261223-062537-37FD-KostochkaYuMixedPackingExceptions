-- Source: chronoai-shining, CC BY 4.0. https://github.com/lean4human/L4H-20261223-062537-37FD-KostochkaYuMixedPackingExceptions/issues/2
-- Companion sources: https://github.com/lean4human/L4H-20261223-062537-37FC-GardenStrictBollobasEldridgeCatlin/issues/2
-- https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/2
-- Changes: attribution and module packaging.

import SymmetricProgress

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] in
theorem isolated_no_adj {z : V} (hz : G.degree z=0) : ∀ v, ¬G.Adj z v := by
  intro v hv
  have hm := (SimpleGraph.mem_neighborFinset G z v).mpr hv
  have hp := card_pos.mpr ⟨v,hm⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree,hz] at hp
  omega

theorem forbiddenB_strict_at_isolate (f : V ≃ V) {u z : V} (hz : G.degree z=0)
    (hG : G.maxDegree≤1) (hh : H.Adj (f u) (f z)) :
    (forbiddenB G H f u).card < H.degree (f u) := by
  classical
  let S := (H.neighborFinset (f u)).map f.symm.toEmbedding
  have hzS : z∈S := by
    apply mem_map.mpr
    exact ⟨f z,(SimpleGraph.mem_neighborFinset _ _ _).mpr hh,by simp⟩
  have he : S.biUnion (fun t => G.neighborFinset t) = (S.erase z).biUnion (fun t => G.neighborFinset t) := by
    ext v
    simp only [mem_biUnion,mem_erase,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨t,ht,ha⟩
      have hne : t≠z := fun h => isolated_no_adj G hz v (h ▸ ha)
      exact ⟨t,⟨hne,ht⟩,ha⟩
    · rintro ⟨t,⟨_,ht⟩,ha⟩
      exact ⟨t,ht,ha⟩
  unfold forbiddenB
  change (S.biUnion fun t => G.neighborFinset t).card < _
  rw [he]
  have hle : ((S.erase z).biUnion fun t => G.neighborFinset t).card ≤ (S.erase z).card := by
    calc
      _ ≤ ∑ t ∈ S.erase z, (G.neighborFinset t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ S.erase z, 1 := sum_le_sum (fun t _ => by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree t).trans hG)
      _ = _ := by simp
  have hS : S.card = H.degree (f u) := by simp [S,card_map,SimpleGraph.card_neighborFinset_eq_degree]
  rw [card_erase_of_mem hzS,hS] at hle
  have hp : 0 < S.card := card_pos.mpr ⟨z,hzS⟩
  omega

theorem degree_one_ore_weak_with_isolate (hg : G.maxDegree≤1) (hz : ∃ z, G.degree z=0)
    (hH : ∀ u v, H.Adj u v → H.degree u+H.degree v ≤ Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v) := by
  classical
  let S (k : ℕ) : Prop := ∃ f : V ≃ V, (conflicts G H f).card = k
  have hS : ∃ k, S k := ⟨_,Equiv.refl V,rfl⟩
  obtain ⟨f,hf⟩ := Nat.find_spec hS
  obtain ⟨z,hz⟩ := hz
  refine ⟨f,?_⟩
  intro u v huv hc
  have hzu : z≠u := fun h => isolated_no_adj G hz v (h.symm ▸ huv)
  have hzv : z≠v := fun h => isolated_no_adj G hz u (h.symm ▸ huv.symm)
  have improved : ∃ g : V ≃ V, (conflicts G H g).card < (conflicts G H f).card := by
    by_cases hfl : H.Adj (f v) (f z)
    · have hA := degree_one_forbiddenA G H f huv.symm hg
      have hB := forbiddenB_strict_at_isolate G H f hz hg hfl
      have hs := hH (f u) (f v) hc
      exact swap_improves_of_bound G H huv.symm hc.symm (by omega)
    · have hA : z∉forbiddenA G H f u := by
        rw [mem_forbiddenA]
        rintro ⟨t,ht,ha⟩
        have he := degree_one_neighbor_finset G huv hg
        have hm : t∈G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr ht
        rw [he,mem_singleton] at hm
        exact hfl (hm ▸ ha)
      have hB : z∉forbiddenB G H f u := by
        rw [mem_forbiddenB]
        rintro ⟨t,_,ht⟩
        exact isolated_no_adj G hz t ht.symm
      exact swap_improves_at G H huv hc hzu hzv hA hB
  obtain ⟨g,hg'⟩ := improved
  exact (not_lt_of_ge (Nat.find_min' hS ⟨g,rfl⟩)) (hf ▸ hg')

theorem mixed_ore_when_small_first (hh : G.maxDegree≤1) (hz : ∃ z, G.degree z=0)
    (h : gardenThetaKY G * H.maxDegree ≤ Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v) := by
  apply degree_one_ore_weak_with_isolate G H hh hz
  have he := Nat.mul_le_mul_right H.maxDegree (ore_degree_ge_two G)
  intro u v _
  have h1 := H.degree_le_maxDegree u
  have h2 := H.degree_le_maxDegree v
  omega

theorem mixed_ore_when_small_second (hh : H.maxDegree≤1) (hz : ∃ z, H.degree z=0)
    (h : gardenThetaKY G * H.maxDegree ≤ Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬H.Adj (f u) (f v) := by
  by_cases he : H.maxDegree=0
  · have hbot := (SimpleGraph.maxDegree_eq_zero_iff (G := H)).mp he
    exact ⟨Equiv.refl V,fun u v _ => by simp [hbot]⟩
  have he1 : H.maxDegree=1 := by omega
  rw [he1,mul_one] at h
  obtain ⟨f,hf⟩ := degree_one_ore_weak_with_isolate H G hh hz (fun _ _ hG => (ore_edge_bound G hG).trans h)
  refine ⟨f.symm,?_⟩
  intro u v huv hcontra
  exact hf (f.symm u) (f.symm v) hcontra (by simpa using huv)
