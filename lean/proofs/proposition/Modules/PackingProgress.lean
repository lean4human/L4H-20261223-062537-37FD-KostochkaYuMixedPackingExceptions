-- Source: chronoai-shining, CC BY 4.0. https://github.com/lean4human/L4H-20261223-062537-37FD-KostochkaYuMixedPackingExceptions/issues/2
-- Companion sources: https://github.com/lean4human/L4H-20261223-062537-37FC-GardenStrictBollobasEldridgeCatlin/issues/2
-- https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/2
-- Changes: attribution and module packaging.

import Target
import Mathlib.Tactic

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

def conflicts (f : V ≃ V) : Finset (V×V) := univ.filter (fun p => G.Adj p.1 p.2 ∧ H.Adj (f p.1) (f p.2))

def forbiddenA (f : V ≃ V) (u : V) : Finset V :=
  (G.neighborFinset u).biUnion (fun t => (H.neighborFinset (f t)).map f.symm.toEmbedding)

def forbiddenB (f : V ≃ V) (u : V) : Finset V :=
  ((H.neighborFinset (f u)).map f.symm.toEmbedding).biUnion (fun t => G.neighborFinset t)

theorem mem_forbiddenA {f : V ≃ V} {u w : V} :
    w ∈ forbiddenA G H f u ↔ ∃ t, G.Adj u t ∧ H.Adj (f t) (f w) := by
  unfold forbiddenA
  simp only [mem_biUnion,SimpleGraph.mem_neighborFinset,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨t,ht,z,hz,rfl⟩
    exact ⟨t,ht,by simpa using hz⟩
  · rintro ⟨t,ht,hz⟩
    exact ⟨t,ht,f w,hz,by simp⟩

theorem mem_forbiddenB {f : V ≃ V} {u w : V} :
    w ∈ forbiddenB G H f u ↔ ∃ t, H.Adj (f u) (f t) ∧ G.Adj t w := by
  unfold forbiddenB
  simp only [mem_biUnion,SimpleGraph.mem_neighborFinset,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨t,⟨z,hz,rfl⟩,hg⟩
    exact ⟨f.symm z,by simpa using hz,hg⟩
  · rintro ⟨t,ht,hg⟩
    exact ⟨t,⟨f t,ht,by simp⟩,hg⟩

theorem forbiddenA_card (f : V ≃ V) (u : V) : (forbiddenA G H f u).card ≤ G.degree u * H.maxDegree := by
  unfold forbiddenA
  calc
    _ ≤ ∑ t ∈ G.neighborFinset u, ((H.neighborFinset (f t)).map f.symm.toEmbedding).card := card_biUnion_le
    _ ≤ ∑ _t ∈ G.neighborFinset u, H.maxDegree := sum_le_sum (fun t _ => by
      rw [card_map,SimpleGraph.card_neighborFinset_eq_degree]
      exact H.degree_le_maxDegree _)
    _ = _ := by simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem forbiddenB_card (f : V ≃ V) (u : V) : (forbiddenB G H f u).card ≤ H.degree (f u) * G.maxDegree := by
  unfold forbiddenB
  calc
    _ ≤ ∑ t ∈ (H.neighborFinset (f u)).map f.symm.toEmbedding, (G.neighborFinset t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ (H.neighborFinset (f u)).map f.symm.toEmbedding, G.maxDegree := sum_le_sum (fun t _ => by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact G.degree_le_maxDegree _)
    _ = _ := by simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem swap_improves_at {f : V ≃ V} {u v w : V} (hg : G.Adj u v) (hh : H.Adj (f u) (f v))
    ( _hwu : w≠u) (hwv : w≠v) (hwA : w∉forbiddenA G H f u) (hwB : w∉forbiddenB G H f u) :
    ∃ g : V ≃ V, (conflicts G H g).card < (conflicts G H f).card := by
  classical
  let g := (Equiv.swap u w).trans f
  have g_u : g u = f w := by simp [g]
  have g_w : g w = f u := by simp [g]
  have g_other {x : V} (hu : x≠u) (hw : x≠w) : g x = f x := by simp [g,Equiv.swap_apply_of_ne_of_ne hu hw]
  have no_u {t : V} (htw : t≠w) (htu : t≠u) (hgt : G.Adj u t) : ¬ H.Adj (g u) (g t) := by
    rw [g_u,g_other htu htw]
    intro he
    exact hwA ((mem_forbiddenA G H).mpr ⟨t,hgt,he.symm⟩)
  have no_w {t : V} (htu : t≠u) (htw : t≠w) (hgt : G.Adj w t) : ¬ H.Adj (g w) (g t) := by
    rw [g_w,g_other htu htw]
    intro he
    exact hwB ((mem_forbiddenB G H).mpr ⟨t,he,hgt.symm⟩)
  have hsub : conflicts G H g ⊆ conflicts G H f := by
    intro e he
    obtain ⟨a,b⟩ := e
    have he' : G.Adj a b ∧ H.Adj (g a) (g b) := (mem_filter.mp he).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,he'.1,?_⟩
    by_cases ha : a=u
    · subst a
      by_cases hb : b=w
      · subst b
        simpa only [g_u,g_w] using he'.2.symm
      · exact False.elim (no_u hb (G.ne_of_adj he'.1).symm he'.1 he'.2)
    by_cases haw : a=w
    · subst a
      by_cases hb : b=u
      · subst b
        simpa only [g_u,g_w] using he'.2.symm
      · exact False.elim (no_w hb (G.ne_of_adj he'.1).symm he'.1 he'.2)
    by_cases hb : b=u
    · subst b
      exact False.elim (no_u haw ha he'.1.symm he'.2.symm)
    by_cases hbw : b=w
    · subst b
      exact False.elim (no_w ha haw he'.1.symm he'.2.symm)
    rw [←g_other ha haw,←g_other hb hbw]
    exact he'.2
  have hmem : (u,v) ∈ conflicts G H f := mem_filter.mpr ⟨mem_univ _,hg,hh⟩
  have hnot : (u,v) ∉ conflicts G H g := by
    intro he
    exact no_u hwv.symm (G.ne_of_adj hg).symm hg (mem_filter.mp he).2.2
  have hneq : conflicts G H g ≠ conflicts G H f := fun he => hnot (he ▸ hmem)
  exact ⟨g,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩)⟩

theorem swap_improves_of_bound {f : V ≃ V} {u v : V} (hg : G.Adj u v) (hh : H.Adj (f u) (f v))
    (h : (forbiddenA G H f u).card + (forbiddenB G H f u).card < Fintype.card V) :
    ∃ g : V ≃ V, (conflicts G H g).card < (conflicts G H f).card := by
  classical
  let A := forbiddenA G H f u
  let B := forbiddenB G H f u
  have ha : u ∈ A := (mem_forbiddenA G H).mpr ⟨v,hg,hh.symm⟩
  have hb : u ∈ B := (mem_forbiddenB G H).mpr ⟨v,hh,hg.symm⟩
  have hpos : 0 < (A∩B).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨ha,hb⟩⟩
  have hc := card_union_add_card_inter A B
  change A.card+B.card < Fintype.card V at h
  have hbad : (insert v (A∪B)).card < (univ : Finset V).card := by
    rw [card_univ]
    have hi := card_insert_le (s := A∪B) v
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hbad
  have hwv : w≠v := fun he => hw (he ▸ mem_insert_self _ _)
  have hwA : w∉A := fun he => hw (mem_insert_of_mem (mem_union_left _ he))
  have hwB : w∉B := fun he => hw (mem_insert_of_mem (mem_union_right _ he))
  have hwu : w≠u := fun he => hwA (he ▸ ha)
  exact swap_improves_at G H hg hh hwu hwv hwA hwB

theorem swap_improves_local {f : V ≃ V} {u v : V} (hg : G.Adj u v) (hh : H.Adj (f u) (f v))
    (h : G.degree u * H.maxDegree + H.degree (f u) * G.maxDegree < Fintype.card V) :
    ∃ g : V ≃ V, (conflicts G H g).card < (conflicts G H f).card := by
  apply swap_improves_of_bound G H hg hh
  have hA := forbiddenA_card G H f u
  have hB := forbiddenB_card G H f u
  omega

theorem sauer_spencer_packing (h : 2*G.maxDegree*H.maxDegree < Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬ H.Adj (f u) (f v) := by
  classical
  let S (k : ℕ) : Prop := ∃ f : V ≃ V, (conflicts G H f).card = k
  have hS : ∃ k, S k := ⟨_,Equiv.refl V,rfl⟩
  obtain ⟨f,hf⟩ := Nat.find_spec hS
  refine ⟨f,?_⟩
  intro u v hg hh
  have h1 := Nat.mul_le_mul_right H.maxDegree (G.degree_le_maxDegree u)
  have h2 := Nat.mul_le_mul_right G.maxDegree (H.degree_le_maxDegree (f u))
  have he : H.maxDegree*G.maxDegree = G.maxDegree*H.maxDegree := Nat.mul_comm _ _
  have hg' : G.degree u*H.maxDegree + H.degree (f u)*G.maxDegree < Fintype.card V := by nlinarith
  obtain ⟨g,hg⟩ := swap_improves_local G H hg hh hg'
  exact (not_lt_of_ge (Nat.find_min' hS ⟨g,rfl⟩)) (hf ▸ hg)

theorem strict_garden_small_degree [Nonempty V]
    (hd : G.maxDegree≤1 ∨ H.maxDegree≤1)
    (h : (G.maxDegree+1)*(H.maxDegree+1) < Fintype.card V+1) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬ H.Adj (f u) (f v) := by
  apply sauer_spencer_packing G H
  rcases hd with hG|hH
  · interval_cases G.maxDegree
    · have hp : 0 < Fintype.card V := Fintype.card_pos
      omega
    · omega
  · interval_cases H.maxDegree
    · have hp : 0 < Fintype.card V := Fintype.card_pos
      omega
    · omega

theorem mixed_endpoint_packing (g h : ℕ)
    (hg : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ g)
    (hh : ∀ u v, H.Adj u v → H.degree u + H.degree v ≤ h)
    (hcard : g*H.maxDegree+h*G.maxDegree < 2*Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬ H.Adj (f u) (f v) := by
  classical
  let S (k : ℕ) : Prop := ∃ f : V ≃ V, (conflicts G H f).card = k
  have hS : ∃ k, S k := ⟨_,Equiv.refl V,rfl⟩
  obtain ⟨f,hf⟩ := Nat.find_spec hS
  refine ⟨f,?_⟩
  intro u v huv hp
  have hG := Nat.mul_le_mul_right H.maxDegree (hg u v huv)
  have hH := Nat.mul_le_mul_right G.maxDegree (hh (f u) (f v) hp)
  have hlow : G.degree u*H.maxDegree+H.degree (f u)*G.maxDegree < Fintype.card V ∨
      G.degree v*H.maxDegree+H.degree (f v)*G.maxDegree < Fintype.card V := by
    rw [add_mul] at hG hH
    omega
  obtain ⟨f',hf'⟩ := hlow.elim (swap_improves_local G H huv hp) (swap_improves_local G H huv.symm hp.symm)
  exact (not_lt_of_ge (Nat.find_min' hS ⟨f',rfl⟩)) (hf ▸ hf')
