import Saturation

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

structure SaturatedAt (f : V ≃ V) (u v : V) : Prop where
  conflict : UniqueConflict G H f u v
  links : ∀ w, countLinks G H f u w=ideal u v w
  theta : gardenThetaKY G=G.degree u+G.maxDegree
  hAt : H.degree (f u)=H.maxDegree
  gToH : ∀ t, G.Adj u t → H.degree (f t)=H.maxDegree
  hToG : ∀ t, H.Adj (f u) (f t) → G.degree t=G.maxDegree

theorem sat_at {f : V ≃ V} {u v : V} (hf : UniqueConflict G H f u v) (hn : ¬ Packs G H)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x)
    (h : gardenThetaKY G*H.maxDegree ≤ Fintype.card V) : SaturatedAt G H f u v := by
  obtain ⟨a,b,c,d,e⟩ := saturated G H hf hn hmin h
  exact ⟨hf,a,b,c,d,e⟩

theorem forbidsA {f : V ≃ V} {u v t : V} (hs : SaturatedAt G H f u v)
    (hg : G.Adj u t) : ¬ H.Adj (f t) (f v) := by
  intro hh
  have hmem := (waysA_mem G H f u v t).mpr ⟨hg,hh⟩
  have hp := card_pos.mpr ⟨t,hmem⟩
  have h := hs.links v
  have hz : countLinks G H f u v=0 := by simpa [ideal,hs.conflict.1.ne.symm] using h
  unfold countLinks at hz
  omega

theorem forbidsB {f : V ≃ V} {u v t : V} (hs : SaturatedAt G H f u v)
    (hh : H.Adj (f u) (f t)) : ¬ G.Adj t v := by
  intro hg
  have hmem := (waysB_mem G H f u v t).mpr ⟨hh,hg⟩
  have hp := card_pos.mpr ⟨t,hmem⟩
  have h := hs.links v
  have hz : countLinks G H f u v=0 := by simpa [ideal,hs.conflict.1.ne.symm] using h
  unfold countLinks at hz
  omega

omit [Nonempty V] in
theorem uniqueA {f : V ≃ V} {u v w x : V} (hs : SaturatedAt G H f u v)
    (hwu : w≠u) (hwv : w≠v) (hux : G.Adj u x) (hex : H.Adj (f x) (f w)) :
    (∀ t, G.Adj u t → H.Adj (f t) (f w) → t=x) ∧
      ∀ t, H.Adj (f u) (f t) → ¬ G.Adj t w := by
  have h := hs.links w
  simp [ideal,hwu,hwv,countLinks] at h
  have hx := (waysA_mem G H f u w x).mpr ⟨hux,hex⟩
  have hp := card_pos.mpr ⟨x,hx⟩
  constructor
  · intro t hg hh
    have ht := (waysA_mem G H f u w t).mpr ⟨hg,hh⟩
    by_contra hn
    have sub : {t,x} ⊆ waysA G H f u w := by simp [insert_subset_iff,ht,hx]
    have c := card_le_card sub
    simp [hn] at c
    omega
  · intro t hh hg
    have ht := (waysB_mem G H f u w t).mpr ⟨hh,hg⟩
    have hb := card_pos.mpr ⟨t,ht⟩
    omega

omit [Nonempty V] in
theorem reaches {f : V ≃ V} {u v w : V} (hs : SaturatedAt G H f u v)
    (hwu : w≠u) (hwv : w≠v) :
    (∃ t, G.Adj u t ∧ H.Adj (f t) (f w)) ∨ (∃ t, H.Adj (f u) (f t) ∧ G.Adj t w) := by
  have h := hs.links w
  simp [countLinks,ideal,hwu,hwv] at h
  by_cases p : 0 < (waysA G H f u w).card
  · obtain ⟨t,ht⟩ := card_pos.mp p
    exact Or.inl ⟨t,(waysA_mem G H f u w t).mp ht⟩
  · have q : 0 < (waysB G H f u w).card := by omega
    obtain ⟨t,ht⟩ := card_pos.mp q
    exact Or.inr ⟨t,(waysB_mem G H f u w t).mp ht⟩

omit [Nonempty V] in
theorem max_neighbors_min {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x)
    {a b : V} (hd : G.degree a=G.maxDegree) (he : G.Adj a b) :
    G.degree b=G.degree u := by
  have h := edge_ore_bound G he
  rw [hd,hs.theta] at h
  exact le_antisymm (by omega) (hmin b he.degree_pos_right)

omit [Nonempty V] in
theorem max_vertices_independent {f : V ≃ V} {u v : V} (hs : SaturatedAt G H f u v)
    (hirr : G.degree u<G.maxDegree) {a b : V}
    (ha : G.degree a=G.maxDegree) (hb : G.degree b=G.maxDegree) :
    ¬ G.Adj a b := by
  intro he
  have h := edge_ore_bound G he
  rw [ha,hb,hs.theta] at h
  omega

theorem min_neighbors_max {u : V} (hn : ¬ Packs G H)
    (hdel : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hnP : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x)
    (a b : V) (ha : G.degree a=G.degree u) (he : G.Adj a b) :
    G.degree b=G.maxDegree := by
  obtain ⟨f,hf⟩ := deletion_conflict G H he (hdel a b he) hn
  have him (x : V) (hx : 0<G.degree x) : G.degree a≤G.degree x := ha ▸ hmin x hx
  exact (sat_at G H hf hn him hnP).hToG b hf.2.1

theorem first_neighbors_max {f : V ≃ V} {u v w : V} (hs : SaturatedAt G H f u v)
    (hn : ¬ Packs G H)
    (hdel : ∀ a b, G.Adj a b → Packs (G.deleteEdges {s(a,b)}) H)
    (hnP : gardenThetaKY G*H.maxDegree≤Fintype.card V)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x)
    (hw : G.Adj u w ∨ H.Adj (f u) (f w)) : G.degree w=G.maxDegree := by
  rcases hw with hw|hw
  · exact min_neighbors_max G H hn hdel hnP hmin u w rfl hw
  · exact hs.hToG w hw

end OrePack
