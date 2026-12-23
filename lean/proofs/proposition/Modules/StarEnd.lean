import CliqueCase

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem unique_at_min {u : V} (hn : ¬Packs G H)
    (hp : gardenThetaKY G*H.maxDegree ≤ Fintype.card V)
    (hd : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hu : 0<G.degree u) (hm : ∀ x, 0<G.degree x → G.degree u≤G.degree x) :
    ∃ v f, SaturatedAt G H f u v := by
  obtain ⟨v,hv⟩ := (G.degree_pos_iff_exists_adj u).mp hu
  obtain ⟨f,hf⟩ := deletion_conflict G H hv (hd u v hv) hn
  exact ⟨v,f,sat_at G H hf hn hm hp⟩

theorem count_saturation_size {f : V ≃ V} {u v : V}
    (hs : SaturatedAt G H f u v) :
    Fintype.card V=(G.degree u+G.maxDegree)*H.maxDegree := by
  have eq : (∑ w : V,countLinks G H f u w)=Fintype.card V := by
    simp_rw [hs.links]
    exact ideal_sum hs.conflict.1.ne
  have eA : (∑ t∈G.neighborFinset u,H.degree (f t))=G.degree u*H.maxDegree := by
    trans ∑ _t∈G.neighborFinset u,H.maxDegree
    · exact sum_congr rfl (fun t ht => hs.gToH t ((G.mem_neighborFinset u t).mp ht))
    · simp [G.card_neighborFinset_eq_degree]
  have eB : (∑ t∈nbH H f u,G.degree t)=H.maxDegree*G.maxDegree := by
    trans ∑ _t∈nbH H f u,G.maxDegree
    · exact sum_congr rfl (fun t ht => hs.hToG t ((nbH_mem H f u t).mp ht))
    · simp [nbH_card,hs.hAt]
  unfold countLinks at eq
  rw [sum_add_distrib,waysA_sum,waysB_sum,eA,eB] at eq
  rw [← eq]
  ring

theorem minimum_one_forces_stars {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (h1 : G.degree u=1)
    (hn : ¬Packs G H)
    (hp : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hd : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hm : ∀ x, 0<G.degree x → G.degree u≤G.degree x)
    (hirr : G.degree u<G.maxDegree) :
    ∀ x y, G.Adj x y → (G.degree x=1 ∧ G.degree y=G.maxDegree) ∨
      (G.degree y=1 ∧ G.degree x=G.maxDegree) := by
  have shared := shared_H_neighbors G H hs hirr hn hd hp hm
  have equal := H_neighbors_equal_off G H hs shared
  have covers (x : V) (hx : 0<G.degree x) : G.degree x=1 ∨ G.degree x=G.maxDegree := by
    by_cases xu : x=u
    · exact Or.inl (xu ▸ h1)
    · by_cases xv : x=v
      · exact Or.inr (xv ▸ hs.hToG v hs.conflict.2.1)
      · rcases reaches G H hs xu xv with ⟨w,hw,hwx⟩|⟨w,hw,hwx⟩
        · have eq : (G.neighborFinset u).card=1 := by rw [G.card_neighborFinset_eq_degree,h1]
          obtain ⟨z,hz⟩ := card_eq_one.mp eq
          have hw' := (G.mem_neighborFinset u w).mpr hw
          have hv' := (G.mem_neighborFinset u v).mpr hs.conflict.1
          rw [hz,mem_singleton] at hw' hv'
          have wv : w=v := hw'.trans hv'.symm
          rw [wv] at hwx
          have hmem : x ∈ (nbH H f v).erase u := mem_erase.mpr ⟨xu,(nbH_mem H f v x).mpr hwx⟩
          rw [← equal] at hmem
          have hH := (nbH_mem H f u x).mp (mem_erase.mp hmem).2
          exact Or.inr (hs.hToG x hH)
        · have eq := max_neighbors_min G H hs hm (hs.hToG w hw) hwx
          exact Or.inl (eq.trans h1)
  intro a b hab
  rcases covers a hab.degree_pos_left with hA|hA
  · exact Or.inl ⟨hA,min_neighbors_max G H hn hd hp hm a b (hA.trans h1.symm) hab⟩
  · exact Or.inr ⟨(max_neighbors_min G H hs hm hA hab).trans h1,hA⟩

end OrePack
