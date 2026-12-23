import Critical

open Finset

namespace OrePack

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

def UniqueConflict (f : V ≃ V) (u v : V) : Prop :=
  G.Adj u v ∧ H.Adj (f u) (f v) ∧
  ∀ a b, G.Adj a b → H.Adj (f a) (f b) → (a=u ∧ b=v) ∨ (a=v ∧ b=u)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem deletion_conflict {u v : V} (h : G.Adj u v)
    (hP : Packs (G.deleteEdges {s(u,v)}) H) (hN : ¬ Packs G H) :
    ∃ f, UniqueConflict G H f u v := by
  classical
  obtain ⟨f,hf⟩ := hP
  have unique (a b : V) (ha : G.Adj a b) (hb : H.Adj (f a) (f b)) :
      (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
    have he : s(a,b) = s(u,v) := by
      by_contra hne
      have hd : (G.deleteEdges {s(u,v)}).Adj a b := by
        exact G.deleteEdges_adj.mpr ⟨ha,by simpa using hne⟩
      exact hf a b hd hb
    have pairs := (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (u,v))).mp he
    rcases pairs with he | he
    · exact Or.inl ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    · exact Or.inr ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  have edge : H.Adj (f u) (f v) := by
    by_contra hn
    apply hN
    refine ⟨f,fun a b ha hb => ?_⟩
    rcases unique a b ha hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn hb
    · exact hn hb.symm
  exact ⟨f,h,edge,unique⟩

/-- Vertices prohibited by a path which first uses an edge of G. -/
def linksA (f : V ≃ V) (u : V) : Finset V :=
  (G.neighborFinset u).biUnion fun t => (H.neighborFinset (f t)).map f.symm.toEmbedding

/-- Vertices prohibited by a path which first uses an edge of H. -/
def linksB (f : V ≃ V) (u : V) : Finset V :=
  ((H.neighborFinset (f u)).map f.symm.toEmbedding).biUnion fun t => G.neighborFinset t

theorem linksA_mem {f : V ≃ V} {u w : V} :
    w ∈ linksA G H f u ↔ ∃ t, G.Adj u t ∧ H.Adj (f t) (f w) := by
  unfold linksA
  simp only [mem_biUnion,SimpleGraph.mem_neighborFinset,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨t,ht,z,hz,rfl⟩
    exact ⟨t,ht,by simpa using hz⟩
  · rintro ⟨t,ht,hz⟩
    exact ⟨t,ht,f w,hz,by simp⟩

theorem linksB_mem {f : V ≃ V} {u w : V} :
    w ∈ linksB G H f u ↔ ∃ t, H.Adj (f u) (f t) ∧ G.Adj t w := by
  unfold linksB
  simp only [mem_biUnion,SimpleGraph.mem_neighborFinset,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨t,⟨z,hz,rfl⟩,ht⟩
    exact ⟨f.symm z,by simpa using hz,ht⟩
  · rintro ⟨t,ht,hz⟩
    exact ⟨t,⟨f t,ht,by simp⟩,hz⟩

theorem linksA_card (f : V ≃ V) (u : V) :
    (linksA G H f u).card ≤ G.degree u*H.maxDegree := by
  unfold linksA
  calc
    _ ≤ ∑ t ∈ G.neighborFinset u, ((H.neighborFinset (f t)).map f.symm.toEmbedding).card := card_biUnion_le
    _ ≤ ∑ _t ∈ G.neighborFinset u, H.maxDegree := by
      apply sum_le_sum
      intro t _
      rw [card_map,SimpleGraph.card_neighborFinset_eq_degree]
      exact H.degree_le_maxDegree _
    _ = _ := by simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem linksB_card (f : V ≃ V) (u : V) :
    (linksB G H f u).card ≤ H.degree (f u)*G.maxDegree := by
  unfold linksB
  calc
    _ ≤ ∑ t ∈ (H.neighborFinset (f u)).map f.symm.toEmbedding,(G.neighborFinset t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ (H.neighborFinset (f u)).map f.symm.toEmbedding,G.maxDegree := by
      apply sum_le_sum
      intro t _
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact G.degree_le_maxDegree _
    _ = _ := by simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem unused_vertex {f : V ≃ V} {u v : V} (h : UniqueConflict G H f u v)
    (bound : (linksA G H f u).card+(linksB G H f u).card < Fintype.card V) :
    ∃ w, w≠u ∧ w≠v ∧ w ∉ linksA G H f u ∧ w ∉ linksB G H f u := by
  let A := linksA G H f u
  let B := linksB G H f u
  have huA : u ∈ A := (linksA_mem G H).mpr ⟨v,h.1,h.2.1.symm⟩
  have huB : u ∈ B := (linksB_mem G H).mpr ⟨v,h.2.1,h.1.symm⟩
  have hpos : 0 < (A ∩ B).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨huA,huB⟩⟩
  have hsum := card_union_add_card_inter A B
  change A.card+B.card < Fintype.card V at bound
  have ht : (insert v (A ∪ B)).card < (univ : Finset V).card := by
    rw [card_univ]
    have hc := card_insert_le v (A ∪ B)
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card ht
  have hwv : w≠v := fun h => hw (h ▸ mem_insert_self v (A ∪ B))
  have hwA : w ∉ A := fun h => hw (mem_insert_of_mem (mem_union_left B h))
  have hwB : w ∉ B := fun h => hw (mem_insert_of_mem (mem_union_right A h))
  exact ⟨w,fun h => hwA (h.symm ▸ huA),hwv,hwA,hwB⟩

theorem swap_packing {f : V ≃ V} {u v : V} (h : UniqueConflict G H f u v)
    {w : V} (hwv : w≠v)
    (ha : w ∉ linksA G H f u) (hb : w ∉ linksB G H f u) :
    Packs G H := by
  let s := Equiv.swap u w
  have sa : s u = w := Equiv.swap_apply_left _ _
  have sb : s w = u := Equiv.swap_apply_right _ _
  have sc (x : V) (hx : x≠u) (hw : x≠w) : s x=x := Equiv.swap_apply_of_ne_of_ne hx hw
  have old_uw : G.Adj u w → ¬ H.Adj (f u) (f w) := by
    intro hg hh
    rcases h.2.2 u w hg hh with ⟨_,q⟩ | ⟨q,_⟩
    · exact hwv q
    · exact h.1.ne q
  have u_other (b : V) (bu : b≠u) (bw : b≠w) (hg : G.Adj u b) :
      ¬ H.Adj (f (s u)) (f (s b)) := by
    rw [sa,sc b bu bw]
    intro hc
    exact ha ((linksA_mem G H).mpr ⟨b,hg,hc.symm⟩)
  have w_other (b : V) (bu : b≠u) (bw : b≠w) (hg : G.Adj w b) :
      ¬ H.Adj (f (s w)) (f (s b)) := by
    rw [sb,sc b bu bw]
    intro hc
    exact hb ((linksB_mem G H).mpr ⟨b,hc,hg.symm⟩)
  refine ⟨s.trans f,fun a b hg => ?_⟩
  change ¬ H.Adj (f (s a)) (f (s b))
  by_cases au : a=u
  · subst a
    by_cases bw : b=w
    · subst b
      rw [sa,sb]
      exact fun hh => old_uw hg hh.symm
    · exact u_other b hg.ne.symm bw hg
  · by_cases aw : a=w
    · subst a
      by_cases bu : b=u
      · subst b
        rw [sa,sb]
        exact old_uw hg.symm
      · exact w_other b bu hg.ne.symm hg
    · by_cases bu : b=u
      · subst b
        exact fun hH => u_other a au aw hg.symm hH.symm
      · by_cases bw : b=w
        · subst b
          exact fun hH => w_other a au aw hg.symm hH.symm
        · rw [sc a au aw,sc b bu bw]
          intro hh
          rcases h.2.2 a b hg hh with ⟨hu,_⟩ | ⟨_,hv⟩
          · exact au hu
          · exact bu hv

theorem conflict_bound {f : V ≃ V} {u v : V} (h : UniqueConflict G H f u v)
    (hp : ¬ Packs G H) :
    Fintype.card V ≤ (linksA G H f u).card+(linksB G H f u).card := by
  by_contra hc
  obtain ⟨w,_,wv,ha,hb⟩ := unused_vertex G H h (lt_of_not_ge hc)
  exact hp (swap_packing G H h wv ha hb)

end OrePack
