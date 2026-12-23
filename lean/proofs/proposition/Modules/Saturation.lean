import Asymmetric

open Finset

namespace OrePack

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

def nbH (f : V ≃ V) (u : V) : Finset V :=
  (H.neighborFinset (f u)).map f.symm.toEmbedding

omit [DecidableEq V] [Nonempty V] in
theorem nbH_mem (f : V ≃ V) (u w : V) : w∈nbH H f u ↔ H.Adj (f u) (f w) := by
  unfold nbH
  simp only [mem_map,SimpleGraph.mem_neighborFinset,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa
  · intro h
    exact ⟨f w,h,by simp⟩

omit [DecidableEq V] [Nonempty V] in
theorem nbH_card (f : V ≃ V) (u : V) : (nbH H f u).card=H.degree (f u) := by
  simp [nbH,H.card_neighborFinset_eq_degree]

def waysA (f : V ≃ V) (u w : V) : Finset V :=
  (G.neighborFinset u).filter (fun t => H.Adj (f t) (f w))

def waysB (f : V ≃ V) (u w : V) : Finset V :=
  (nbH H f u).filter (fun t => G.Adj t w)

def countLinks (f : V ≃ V) (u w : V) : ℕ :=
  (waysA G H f u w).card+(waysB G H f u w).card

omit [DecidableEq V] [Nonempty V] in
theorem waysA_mem (f : V ≃ V) (u w t : V) :
    t∈waysA G H f u w ↔ G.Adj u t ∧ H.Adj (f t) (f w) := by
  simp [waysA]

omit [DecidableEq V] [Nonempty V] in
theorem waysB_mem (f : V ≃ V) (u w t : V) :
    t∈waysB G H f u w ↔ H.Adj (f u) (f t) ∧ G.Adj t w := by
  simp [waysB,nbH_mem]

omit [DecidableEq V] [Nonempty V] in
theorem waysA_sum (f : V ≃ V) (u : V) :
    ∑ w : V,(waysA G H f u w).card = ∑ t∈G.neighborFinset u,H.degree (f t) := by
  calc
    _ = ∑ w : V,∑ t∈G.neighborFinset u,if H.Adj (f t) (f w) then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro w _
      rw [← sum_filter]
      simp [waysA]
    _ = ∑ t∈G.neighborFinset u,∑ w : V,if H.Adj (f t) (f w) then (1:ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      have eq : univ.filter (fun w => H.Adj (f t) (f w)) = nbH H f t := by
        ext w
        simp [nbH_mem]
      simp [eq,nbH_card]

omit [DecidableEq V] [Nonempty V] in
theorem waysB_sum (f : V ≃ V) (u : V) :
    ∑ w : V,(waysB G H f u w).card = ∑ t∈nbH H f u,G.degree t := by
  calc
    _ = ∑ w : V,∑ t∈nbH H f u,if G.Adj t w then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro w _
      rw [← sum_filter]
      simp [waysB]
    _ = ∑ t∈nbH H f u,∑ w : V,if G.Adj t w then (1:ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      have eq : univ.filter (G.Adj t) = G.neighborFinset t := by ext; simp
      simp [eq,G.card_neighborFinset_eq_degree]

omit [DecidableEq V] [Nonempty V] in
theorem count_self {f : V ≃ V} {u v : V} (h : UniqueConflict G H f u v) :
    countLinks G H f u u=2 := by
  have oneA : waysA G H f u u = {v} := by
    ext t
    rw [waysA_mem,mem_singleton]
    constructor
    · rintro ⟨a,b⟩
      rcases h.2.2 u t a b.symm with ⟨_,eq⟩ | ⟨contr,_⟩
      · exact eq
      · exact (h.1.ne contr).elim
    · rintro rfl
      exact ⟨h.1,h.2.1.symm⟩
  have oneB : waysB G H f u u = {v} := by
    ext t
    rw [waysB_mem,mem_singleton]
    constructor
    · rintro ⟨a,b⟩
      rcases h.2.2 u t b.symm a with ⟨_,eq⟩ | ⟨contr,_⟩
      · exact eq
      · exact (h.1.ne contr).elim
    · rintro rfl
      exact ⟨h.2.1,h.1.symm⟩
  simp [countLinks,oneA,oneB]

omit [Nonempty V] in
theorem count_positive {f : V ≃ V} {u v w : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H) (hw : w≠v) : 1≤countLinks G H f u w := by
  by_contra h
  have ha : w ∉ linksA G H f u := by
    intro hh
    obtain ⟨t,ht,hk⟩ := (linksA_mem G H).mp hh
    have hc : 0 < (waysA G H f u w).card :=
      card_pos.mpr ⟨t,(waysA_mem G H f u w t).mpr ⟨ht,hk⟩⟩
    unfold countLinks at h
    omega
  have hb : w ∉ linksB G H f u := by
    intro hh
    obtain ⟨t,ht,hk⟩ := (linksB_mem G H).mp hh
    have hc : 0 < (waysB G H f u w).card :=
      card_pos.mpr ⟨t,(waysB_mem G H f u w t).mpr ⟨ht,hk⟩⟩
    unfold countLinks at h
    omega
  exact hn (swap_packing G H hf hw ha hb)

def ideal (u v w : V) : ℕ := if w=u then 2 else if w=v then 0 else 1

theorem ideal_sum {u v : V} (hne : u≠v) : ∑ w : V,ideal u v w=Fintype.card V := by
  have he : ∀ w : V, ideal u v w = (if w=u then 1 else 0)+(if w=v then 0 else 1) := by
    intro w
    by_cases hu : w=u <;> by_cases hv : w=v <;> simp_all [ideal]
  simp_rw [he]
  rw [sum_add_distrib]
  simp only [show ∀ w : V, (if w = v then (0:ℕ) else 1) = (if w ≠ v then 1 else 0) by
    intro w; by_cases h : w=v <;> simp [h]]
  rw [← sum_filter,← sum_filter]
  have hu : (univ : Finset V).filter (fun w => w=u) = {u} := by ext; simp
  have hv : (univ : Finset V).filter (fun w => w≠v) = univ.erase v := by ext; simp
  have hp : 0 < Fintype.card V := Fintype.card_pos
  simp [hu,hv,card_erase_of_mem]
  omega

omit [DecidableEq V] [Nonempty V] in
theorem maxD_eq : maxD G=G.maxDegree := by
  unfold maxD
  exact congrArg (fun d => @SimpleGraph.maxDegree V G _ d) (Subsingleton.elim _ _)

/-- The equality case of the original counting chain is saturated at every
minimum-positive-degree endpoint of a unique conflict. -/
theorem saturated {f : V ≃ V} {u v : V} (hf : UniqueConflict G H f u v)
    (hn : ¬Packs G H)
    (hmin : ∀ x, 0<G.degree x → G.degree u≤G.degree x)
    (h : gardenThetaKY G*H.maxDegree ≤ Fintype.card V) :
    (∀ w, countLinks G H f u w=ideal u v w) ∧
      gardenThetaKY G=G.degree u+G.maxDegree ∧
      H.degree (f u)=H.maxDegree ∧
      (∀ t, G.Adj u t → H.degree (f t)=H.maxDegree) ∧
      ∀ t, H.Adj (f u) (f t) → G.degree t=G.maxDegree := by
  classical
  let a := G.degree u
  let d := G.maxDegree
  let e := H.maxDegree
  have ha : 0<a := hf.1.degree_pos_left
  have hd : 0<d := ha.trans_le (G.degree_le_maxDegree _)
  have he : 0<e := hf.2.1.degree_pos_left.trans_le (H.degree_le_maxDegree _)
  have htheta := ore_ge_maxD_add_min_pos G u hmin ha
  rw [maxD_eq G] at htheta
  have hl (w : V) : ideal u v w ≤ countLinks G H f u w := by
    by_cases hw : w=u
    · subst w
      simp [ideal,count_self G H hf]
    · by_cases hv : w=v
      · subst w
        simp [ideal,hf.1.ne.symm]
      · simpa [ideal,hw,hv] using count_positive G H hf hn hv
  have htotal : ∑ w : V, countLinks G H f u w =
      (∑ t∈G.neighborFinset u,H.degree (f t)) + ∑ t∈nbH H f u,G.degree t := by
    unfold countLinks
    rw [sum_add_distrib,waysA_sum,waysB_sum]
  have hA : (∑ t∈G.neighborFinset u,H.degree (f t)) ≤ a*e := by
    calc
      _ ≤ ∑ _t∈G.neighborFinset u,e := sum_le_sum fun _ _ => H.degree_le_maxDegree _
      _ = _ := by simp [a,G.card_neighborFinset_eq_degree]
  have hB : (∑ t∈nbH H f u,G.degree t) ≤ H.degree (f u)*d := by
    calc
      _ ≤ ∑ _t∈nbH H f u,d := sum_le_sum fun _ _ => G.degree_le_maxDegree _
      _ = _ := by simp [nbH_card]
  have heq : (a+d)*e = a*e+e*d := by ring
  have hb : H.degree (f u)*d ≤ e*d := Nat.mul_le_mul_right _ (H.degree_le_maxDegree _)
  have hn0 : Fintype.card V ≤ ∑ w : V,countLinks G H f u w := by
    rw [← ideal_sum hf.1.ne]
    exact sum_le_sum (fun w _ => hl w)
  have hn1 := Nat.mul_le_mul_right e htheta
  change (d+a)*e ≤ gardenThetaKY G*e at hn1
  rw [Nat.add_comm d a,heq] at hn1
  change gardenThetaKY G*e ≤ Fintype.card V at h
  have eqTotal : ∑ w : V,countLinks G H f u w=Fintype.card V := by
    rw [htotal] at hn0 ⊢
    omega
  have eqDegH : H.degree (f u)=e := by
    have eqD : H.degree (f u)*d=e*d := by rw [htotal] at eqTotal; omega
    exact Nat.eq_of_mul_eq_mul_right hd eqD
  have eqTheta : gardenThetaKY G=a+d := by
    have hp : gardenThetaKY G*e=(a+d)*e := by rw [heq]; rw [htotal] at eqTotal; omega
    exact Nat.eq_of_mul_eq_mul_right he hp
  have eqA : (∑ t∈G.neighborFinset u,H.degree (f t))=a*e := by
    rw [htotal] at eqTotal
    omega
  have eqB : (∑ t∈nbH H f u,G.degree t)=e*d := by
    rw [htotal] at eqTotal
    omega
  have sA : ∑ _t∈G.neighborFinset u,e=a*e := by simp [a,G.card_neighborFinset_eq_degree]
  have sB : ∑ _t∈nbH H f u,d=e*d := by simp [nbH_card,eqDegH]
  refine ⟨?_,eqTheta,eqDegH,?_,?_⟩
  · intro w
    have eq : (∑ w : V,ideal u v w) = ∑ w : V,countLinks G H f u w := by
      rw [ideal_sum hf.1.ne,eqTotal]
    exact ((sum_eq_sum_iff_of_le (fun w _ => hl w)).mp eq w (mem_univ _)).symm
  · intro t ht
    have eq : (∑ t∈G.neighborFinset u,H.degree (f t)) = ∑ _t∈G.neighborFinset u,e := eqA.trans sA.symm
    exact (sum_eq_sum_iff_of_le (fun t _ => H.degree_le_maxDegree (f t))).mp eq t
      ((G.mem_neighborFinset u t).mpr ht)
  · intro t ht
    have eq : (∑ t∈nbH H f u,G.degree t) = ∑ _t∈nbH H f u,d := eqB.trans sB.symm
    exact (sum_eq_sum_iff_of_le (fun t _ => G.degree_le_maxDegree t)).mp eq t
      ((nbH_mem H f u t).mpr ht)

end OrePack
