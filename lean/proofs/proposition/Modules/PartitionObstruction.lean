-- Source: chronoai-shining, CC BY 4.0. https://github.com/lean4human/L4H-20261223-062537-37FD-KostochkaYuMixedPackingExceptions/issues/2
-- Companion sources: https://github.com/lean4human/L4H-20261223-062537-37FC-GardenStrictBollobasEldridgeCatlin/issues/2
-- https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/2
-- Changes: attribution and module packaging.

import MixedProgress
import Mathlib.Combinatorics.SimpleGraph.Tutte

open Finset

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem partition_ore_obstruction (S : Finset V) (T : Finset I) (P : I → Finset V)
    (hcount : S.card+2 ≤ T.card)
    (hodd : ∀ i ∈ T, Odd (P i).card)
    (hS : ∀ i ∈ T, Disjoint S (P i))
    (hdis : (T : Set I).PairwiseDisjoint P)
    (hcross : ∀ i ∈ T, ∀ u∈P i, ∀ v, v∉S → v∉P i → G.Adj u v)
    (hore : ∀ u v, G.Adj u v → G.degree u+G.degree v≤Fintype.card V) :
    (∃ A : Finset V, A.card<Fintype.card V ∧ A.card%2=1 ∧ gardenCutKY G A) ∨ gardenLargeCliqueKY G := by
  classical
  let n := Fintype.card V
  have hpos (i : I) (hi : i∈T) : 0<(P i).card := (hodd i hi).pos
  have htotal : S.card + ∑ i∈T, (P i).card ≤ n := by
    have hd : Disjoint S (T.biUnion P) := by
      apply Finset.disjoint_left.mpr
      intro x hx hm
      obtain ⟨i,hi,hix⟩ := mem_biUnion.mp hm
      exact disjoint_left.mp (hS i hi) hx hix
    have hc := card_le_univ (S ∪ T.biUnion P)
    rwa [card_union_of_disjoint hd,card_biUnion hdis] at hc
  have hdeg (i : I) (hi : i∈T) (u : V) (hu : u∈P i) : n ≤ S.card+(P i).card+G.degree u := by
    have hsub : (univ \ (S ∪ P i)) ⊆ G.neighborFinset u := by
      intro v hv
      obtain ⟨_,hn⟩ := mem_sdiff.mp hv
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hcross i hi u hu v
        (fun hm => hn (mem_union_left _ hm)) (fun hm => hn (mem_union_right _ hm)))
    have hh := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint (hS i hi),SimpleGraph.card_neighborFinset_eq_degree] at hh
    omega
  have hpair (a b : I) (ha : a∈T) (hb : b∈T) (hne : a≠b) : n ≤ 2*S.card+(P a).card+(P b).card := by
    obtain ⟨u,hu⟩ := card_pos.mp (hpos a ha)
    obtain ⟨v,hv⟩ := card_pos.mp (hpos b hb)
    have huv : G.Adj u v := hcross a ha u hu v ((disjoint_right.mp (hS b hb)) hv)
      (disjoint_right.mp (hdis ha hb hne) hv)
    have h1 := hdeg a ha u hu
    have h2 := hdeg b hb v hv
    have he := hore u v huv
    change G.degree u+G.degree v ≤ n at he
    omega
  by_cases hs : S.card=0
  · have hT : 2≤T.card := by omega
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<T.card)
    have hrem : 0<(T.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨b,hb'⟩ := card_pos.mp hrem
    obtain ⟨hba,hb⟩ := mem_erase.mp hb'
    have hpair' := hpair a b ha hb hba.symm
    have hdisab := hdis ha hb hba.symm
    have hcard : (P a∪P b).card = (P a).card+(P b).card := card_union_of_disjoint hdisab
    have hall : P a∪P b = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [hcard,card_univ]; omega)
    have hsum : (P a).card+(P b).card=n := by simpa [hall,card_univ] using hcard.symm
    have hSempty := card_eq_zero.mp hs
    have hother {u : V} (hu : u∉P a) : u∈P b := by
      have hh : u∈P a∪P b := hall ▸ mem_univ u
      exact (mem_union.mp hh).resolve_left hu
    have hA {u : V} (hu : u∈P a) : G.degree u = (P b).card := by
      obtain ⟨v,hv⟩ := card_pos.mp (hpos b hb)
      have hvno := disjoint_right.mp hdisab hv
      have huu := hcross a ha u hu v (by simp [hSempty]) hvno
      have h1 := hdeg a ha u hu
      have h2 := hdeg b hb v hv
      have h3 := hore _ _ huu
      change G.degree u+G.degree v ≤ n at h3
      omega
    have hB {v : V} (hv : v∈P b) : G.degree v = (P a).card := by
      obtain ⟨u,hu⟩ := card_pos.mp (hpos a ha)
      have huu := hcross a ha u hu v (by simp [hSempty]) (disjoint_right.mp hdisab hv)
      have h1 := hdeg a ha u hu
      have h2 := hdeg b hb v hv
      have h3 := hore _ _ huu
      change G.degree u+G.degree v ≤ n at h3
      omega
    have heA {u : V} (hu : u∈P a) : G.neighborFinset u = P b := by
      symm
      apply eq_of_subset_of_card_le
      · intro v hv
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hcross a ha u hu v (by simp [hSempty]) (disjoint_right.mp hdisab hv))
      · rw [SimpleGraph.card_neighborFinset_eq_degree,hA hu]
    have heB {u : V} (hu : u∈P b) : G.neighborFinset u = P a := by
      symm
      apply eq_of_subset_of_card_le
      · intro v hv
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hcross b hb u hu v (by simp [hSempty]) (disjoint_left.mp hdisab hv))
      · rw [SimpleGraph.card_neighborFinset_eq_degree,hB hu]
    left
    have hoddA : (P a).card%2=1 := Nat.odd_iff.mp (hodd a ha)
    have hposB := hpos b hb
    refine ⟨P a,by omega,hoddA,?_⟩
    intro u v
    by_cases hu : u∈P a
    · rw [←SimpleGraph.mem_neighborFinset G u v,heA hu]
      constructor
      · intro hv
        exact Or.inl ⟨hu,disjoint_right.mp hdisab hv⟩
      · rintro (⟨_,hv⟩|⟨_,hnu⟩)
        · exact hother hv
        · exact (hnu hu).elim
    · have hub := hother hu
      rw [←SimpleGraph.mem_neighborFinset G u v,heB hub]
      tauto
  · have hone (c : I) (hc : c∈T) : (P c).card = 1 := by
      let U := T.erase c
      have hU : 2≤U.card := by rw [card_erase_of_mem hc]; omega
      obtain ⟨a,haU⟩ := card_pos.mp (by omega : 0<U.card)
      have hrem : 0<(U.erase a).card := by rw [card_erase_of_mem haU]; omega
      obtain ⟨b,hbU'⟩ := card_pos.mp hrem
      obtain ⟨hba,hbU⟩ := mem_erase.mp hbU'
      have ha : a∈T := (mem_erase.mp haU).2
      have hb : b∈T := (mem_erase.mp hbU).2
      have hac := (mem_erase.mp haU).1
      have hbc := (mem_erase.mp hbU).1
      let R := (T.erase a).erase b
      have hRc : c∈R := mem_erase.mpr ⟨hbc.symm,mem_erase.mpr ⟨hac.symm,hc⟩⟩
      have hRcard : R.card=T.card-2 := by
        simp [R,card_erase_of_mem ha,card_erase_of_mem (mem_erase.mpr ⟨hba,hb⟩)]
        omega
      have hsum : (∑ i∈R, (P i).card)+(P a).card+(P b).card = ∑ i∈T, (P i).card := by
        have he := sum_erase_add T (fun i => (P i).card) ha
        have he' := sum_erase_add (T.erase a) (fun i => (P i).card) (mem_erase.mpr ⟨hba,hb⟩)
        change (∑ i∈R, (P i).card)+(P b).card = ∑ i∈T.erase a, (P i).card at he'
        omega
      have hpair' := hpair a b ha hb hba.symm
      have hrest : ∑ i∈R, (P i).card ≤ S.card := by omega
      have hr := sum_erase_add R (fun i => (P i).card) hRc
      have hmin : (R.erase c).card ≤ ∑ i∈R.erase c, (P i).card := by
        calc
          _ = ∑ _i∈R.erase c, (1:ℕ) := by simp
          _ ≤ _ := sum_le_sum (fun i hi => by
            have hiT := (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).2
            exact hpos i hiT)
      rw [card_erase_of_mem hRc] at hmin
      have hp := hpos c hc
      omega
    have hTpos : 0<T.card := by omega
    obtain ⟨a,ha⟩ := card_pos.mp hTpos
    obtain ⟨b,hb'⟩ := card_pos.mp (show 0<(T.erase a).card from by rw [card_erase_of_mem ha]; omega)
    obtain ⟨hne,hb⟩ := mem_erase.mp hb'
    have hp := hpair a b ha hb hne.symm
    rw [hone a ha,hone b hb] at hp
    have hchoose : ∀ i : T, ∃ v, v∈P i.val := fun i => card_pos.mp (hpos i.val i.property)
    choose f hf using hchoose
    have hfinj : Function.Injective f := by
      intro i j he
      by_contra! hn
      have hne' : i.val≠j.val := fun e => hn (Subtype.ext e)
      exact disjoint_left.mp (hdis i.property j.property hne') (hf i) (he ▸ hf j)
    let C : Finset V := univ.image f
    have hC : C.card=T.card := by simp [C,card_image_of_injective _ hfinj]
    obtain ⟨A,hAsub,hAcard⟩ := exists_subset_card_eq (show n/2+1≤C.card by omega)
    right
    refine ⟨A,?_,hAcard⟩
    intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hAsub hu)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hAsub hv)
    have hij : i.val≠j.val := fun e => hne (congrArg f (Subtype.ext e))
    exact hcross i.val i.property (f i) (hf i) (f j)
      (disjoint_right.mp (hS j.val j.property) (hf j))
      (disjoint_right.mp (hdis i.property j.property hij) (hf j))

open SimpleGraph

omit [DecidableEq V] in
theorem odd_components_exception (heven : Even (Fintype.card V))
    (hore : ∀ u v, G.Adj u v → G.degree u+G.degree v≤Fintype.card V)
    (hn : ¬∃ M : Gᶜ.Subgraph, M.IsPerfectMatching) :
    (∃ A : Finset V, A.card<Fintype.card V ∧ A.card%2=1 ∧ gardenCutKY G A) ∨ gardenLargeCliqueKY G := by
  classical
  have hnot := not_iff_not.mpr (SimpleGraph.tutte (G := Gᶜ)) |>.mp hn
  push Not at hnot
  obtain ⟨S,hs⟩ := hnot
  let W := (Sᶜ : Set V)
  let D := ((⊤ : Gᶜ.Subgraph).deleteVerts S)
  have hDeq : D.verts = W := by ext v; simp [D,W]
  let T := D.coe.oddComponents.toFinset
  let P (c : D.coe.ConnectedComponent) : Finset V := c.supp.toFinset.image Subtype.val
  have hP (c : D.coe.ConnectedComponent) : (P c).card = c.supp.ncard := by
    rw [show P c = c.supp.toFinset.image Subtype.val from rfl,card_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_eq_toFinset_card' c.supp).symm
  have hScard : S.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card' S).symm
  have hTcard : T.card = D.coe.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hcount : S.toFinset.card+2 ≤ T.card := by
    have hlt : S.ncard < D.coe.oddComponents.ncard := hs
    have hp := SimpleGraph.odd_ncard_oddComponents D.coe
    have hW : Nat.card D.verts = Fintype.card V-S.ncard := by
      rw [hDeq,Nat.card_coe_set_eq,Set.ncard_compl,Nat.card_eq_fintype_card]
    rw [hW] at hp
    rw [hScard,hTcard]
    have hle : S.ncard≤Fintype.card V := by rw [←hScard]; exact card_le_univ _
    by_contra! hcontra
    have he : D.coe.oddComponents.ncard = S.ncard+1 := by omega
    rw [he,Nat.odd_iff,Nat.odd_iff] at hp
    obtain ⟨k,hk⟩ := heven
    omega
  refine partition_ore_obstruction G S.toFinset T P hcount ?_ ?_ ?_ ?_ hore
  · intro i hi
    rw [hP]
    have hi' : i∈D.coe.oddComponents := Set.mem_toFinset.mp hi
    exact hi'
  · intro i hi
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    obtain ⟨y,_,rfl⟩ := mem_image.mp hxP
    have hy : y.val∈W := Eq.mp (congrArg (fun Z : Set V => y.val∈Z) hDeq) y.property
    exact hy (Set.mem_toFinset.mp hx)
  · intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hy
    have huv : v=u := Subtype.ext he
    subst v
    exact Set.disjoint_left.mp (pairwise_disjoint_supp_connectedComponent _ hne) (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv)
  · intro i hi u hu v hvs hvP
    obtain ⟨u',hu',rfl⟩ := mem_image.mp hu
    have hvD : v∈D.verts := by rw [hDeq]; exact fun h => hvs (Set.mem_toFinset.mpr h)
    let v' : D.verts := ⟨v,hvD⟩
    have hne : u'.val ≠ v := by
      intro he
      exact hvP (mem_image.mpr ⟨u',hu',he⟩)
    by_contra! hnot'
    have ha : Gᶜ.Adj u'.val v := ⟨hne,hnot'⟩
    have hU : u'.val∈W := Eq.mp (congrArg (fun Z : Set V => u'.val∈Z) hDeq) u'.property
    have hh : D.coe.Adj u' v' := by
      change D.Adj _ _
      exact SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp,hU,by simp,fun h => hvs (Set.mem_toFinset.mpr h),ha⟩
    have hc := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hh
    have hi' : D.coe.connectedComponentMk u'=i := (i.mem_supp_iff u').mp (Set.mem_toFinset.mp hu')
    have hv' : v'∈i.supp := (i.mem_supp_iff v').mpr (hc.symm.trans hi')
    exact hvP (mem_image.mpr ⟨v',Set.mem_toFinset.mpr hv',rfl⟩)
