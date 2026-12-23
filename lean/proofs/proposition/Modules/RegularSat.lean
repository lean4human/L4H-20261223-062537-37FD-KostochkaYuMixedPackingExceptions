import MixedRemainder

namespace OrePack

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem sat_reg {f : V ≃ V} {u v : V} (hf : UniqueConflict G H f u v) (hn : ¬Packs G H)
    (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V) :
    (∀ w, countLinks G H f u w=ideal u v w) ∧ G.degree u=G.maxDegree ∧ H.degree (f u)=H.maxDegree := by
  let a := G.degree u
  let b := H.degree (f u)
  let d := G.maxDegree
  let e := H.maxDegree
  have dp : 0<d := hf.1.degree_pos_left.trans_le (G.degree_le_maxDegree _)
  have ep : 0<e := hf.2.1.degree_pos_left.trans_le (H.degree_le_maxDegree _)
  have c := conflict_bound G H hf hn
  have ca := linksA_card G H f u
  have cb := linksB_card G H f u
  have h1 : a≤d := G.degree_le_maxDegree _
  have h2 : b≤e := H.degree_le_maxDegree _
  have q := Nat.mul_le_mul_right e h1
  have r := Nat.mul_le_mul_right d h2
  have upper : a*e+b*d ≤ 2*d*e := by
    calc
      _ ≤ d*e+e*d := Nat.add_le_add q r
      _ = _ := by ring
  have eq : a*e=d*e := by
    change Fintype.card V ≤ _ at c
    change _ ≤ a*e at ca
    change _ ≤ b*d at cb
    have heq : 2*d*e=d*e+e*d := by ring
    change 2*d*e≤Fintype.card V at h
    rw [heq] at h
    omega
  have eqD : a=d := Nat.eq_of_mul_eq_mul_right ep eq
  have total : ∑ w : V,countLinks G H f u w =
      (∑ t∈G.neighborFinset u,H.degree (f t)) + ∑ t∈nbH H f u,G.degree t := by
    unfold countLinks
    rw [sum_add_distrib,waysA_sum,waysB_sum]
  have lower (w : V) : ideal u v w≤countLinks G H f u w := by
    by_cases wU : w=u
    · subst w
      simp [ideal,count_self G H hf]
    · by_cases wV : w=v
      · subst w
        simp [ideal,hf.1.ne.symm]
      · simpa [ideal,wU,wV] using count_positive G H hf hn wV
  have lowTotal : Fintype.card V≤∑ w : V,countLinks G H f u w := by
    rw [← ideal_sum hf.1.ne]
    exact sum_le_sum (fun w _=>lower w)
  have Aupper : (∑ t∈G.neighborFinset u,H.degree (f t))≤d*e := by
    calc
      _ ≤ ∑ _t∈G.neighborFinset u,e := sum_le_sum fun _ _ => H.degree_le_maxDegree _
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]
        rw [show G.degree u=d from eqD]
        rfl
  have Bupper : (∑ t∈nbH H f u,G.degree t)≤b*d := by
    calc
      _ ≤ ∑ _t∈nbH H f u,d := sum_le_sum fun _ _=>G.degree_le_maxDegree _
      _ = _ := by simp [nbH_card,b]
  have eqSum : ∑ w : V,countLinks G H f u w=Fintype.card V := by
    have E : 2*d*e=d*e+e*d := by ring
    change 2*d*e≤Fintype.card V at h
    rw [E] at h
    rw [total] at lowTotal ⊢
    omega
  have eqB : b=e := by
    have E : b*d=e*d := by
      have e' : 2*d*e=d*e+e*d := by ring
      change 2*d*e≤Fintype.card V at h
      rw [e'] at h
      rw [total] at eqSum
      omega
    exact Nat.eq_of_mul_eq_mul_right dp E
  have links : ∀ w,countLinks G H f u w=ideal u v w := by
    intro w
    have eq : (∑ w : V,ideal u v w)=∑ w : V,countLinks G H f u w := by rw [ideal_sum hf.1.ne,eqSum]
    exact ((sum_eq_sum_iff_of_le (fun w _=>lower w)).mp eq w (mem_univ _)).symm
  exact ⟨links,eqD,eqB⟩

end OrePack


namespace OrePack

theorem on_H_conflict {V : Type} [Fintype V] {G H : SimpleGraph V} {x y : V}
    (hxy : H.Adj x y) (hp : Packs G (H.deleteEdges {s(x,y)})) (hn : ¬Packs G H) :
    ∃ f : V ≃ V, UniqueConflict G H f (f.symm x) (f.symm y) := by
  have p : Packs (H.deleteEdges {s(x,y)}) G := pack_symm hp
  have n : ¬Packs H G := fun h => hn (pack_symm h)
  obtain ⟨e,h⟩ := deletion_conflict H G hxy p n
  refine ⟨e.symm,h.2.1,?_,?_⟩
  · simpa using h.1
  · intro a b ha hb
    have hh := h.2.2 (e.symm a) (e.symm b) hb (by simpa using ha)
    rcases hh with ⟨hx,hy⟩|⟨hy,hx⟩
    · exact Or.inl ⟨by simpa using (congrArg e hx),by simpa using (congrArg e hy)⟩
    · exact Or.inr ⟨by simpa using (congrArg e hy),by simpa using (congrArg e hx)⟩

theorem both_regular_critical {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : 2*G.maxDegree*H.maxDegree≤Fintype.card V) (hn : ¬Packs G H)
    (hg : ∀ u v,G.Adj u v → Packs (G.deleteEdges {s(u,v)}) H)
    (hh : ∀ u v,H.Adj u v → Packs G (H.deleteEdges {s(u,v)})) :
    (∀ x, G.degree x=0 ∨ G.degree x=G.maxDegree) ∧
      ∀ x, H.degree x=0 ∨ H.degree x=H.maxDegree := by
  constructor
  · intro x
    by_cases hx : 0<G.degree x
    · obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj x).mp hx
      obtain ⟨f,hf⟩ := deletion_conflict G H hy (hg x y hy) hn
      exact Or.inr (sat_reg G H hf hn h).2.1
    · exact Or.inl (by omega)
  · intro x
    by_cases hx : 0<H.degree x
    · obtain ⟨y,hy⟩ := (H.degree_pos_iff_exists_adj x).mp hx
      obtain ⟨f,hf⟩ := on_H_conflict hy (hh x y hy) hn
      have d := (sat_reg G H hf hn h).2.2
      rw [f.apply_symm_apply] at d
      exact Or.inr d
    · exact Or.inl (by omega)

end OrePack
