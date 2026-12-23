import BicliqueNumbering

namespace OrePack

private def SplitEdge {k m : ℕ} (x y : Fin k × (Fin m ⊕ Fin m)) : Prop :=
  x.1 = y.1 ∧
    (((∃ a, x.2 = Sum.inl a) ∧ (∃ b, y.2 = Sum.inr b)) ∨
     ((∃ a, x.2 = Sum.inr a) ∧ (∃ b, y.2 = Sum.inl b)))

private theorem split_edge_symm {k m : ℕ} {x y : Fin k × (Fin m ⊕ Fin m)}
    (h : SplitEdge x y) : SplitEdge y x :=
  ⟨h.1.symm, h.2.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩

theorem split_grid (d e : ℕ) (h : d = 2 ∨ 3 ≤ e ∧ e ≤ d) :
    ∃ p : Fin e × (Fin d ⊕ Fin d) ≃ Fin d × (Fin e ⊕ Fin e),
      ∀ x y, SplitEdge x y → ¬SplitEdge (p x) (p y) := by
  let s : Fin e × (Fin d ⊕ Fin d) ≃ Fin (e*d+e*d) :=
    (Equiv.prodSumDistrib _ _ _).trans
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
  let t : Fin d × (Fin e ⊕ Fin e) ≃ Fin (d*(e+e)) :=
    (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv
  let p := s.trans ((finCongr (by ring : e*d+e*d = d*(e+e))).trans t.symm)
  have prep (x : Fin e × (Fin d ⊕ Fin d)) : (t (p x)).val = (s x).val := by
    change (t (t.symm _)).val = _
    rw [t.apply_symm_apply]
    rfl
  have base (x y : Fin e × (Fin d ⊕ Fin d)) (hxy : x.1 = y.1)
      (a b : Fin d) (ha : x.2 = Sum.inl a) (hb : y.2 = Sum.inr b) :
      ¬SplitEdge (p x) (p y) := by
    have hx : (s x).val = (x.1.val * d) + a.val := by
      rcases x with ⟨i,v⟩
      change v = _ at ha
      subst v
      change (finSumFinEquiv (Sum.inl (finProdFinEquiv (i,a)))).val = _
      rw [finSumFinEquiv_apply_left, Fin.val_castAdd]
      change _ + _ * _ = _
      ac_rfl
    have hy : (s y).val = e*d + (y.1.val * d) + b.val := by
      rcases y with ⟨i,v⟩
      change v = _ at hb
      subst v
      change (finSumFinEquiv (Sum.inr (finProdFinEquiv (i,b)))).val = _
      rw [finSumFinEquiv_apply_right, Fin.val_natAdd]
      change _ + (_ + _ * _) = _
      ac_rfl
    have ai := a.isLt
    have bi := b.isLt
    intro hedge
    have close : (t (p y)).val < (t (p x)).val + (e + e) := by
      change (finSumFinEquiv (p y).2).val + (e + e) * (p y).1.val <
        (finSumFinEquiv (p x).2).val + (e + e) * (p x).1.val + (e + e)
      rw [← hedge.1]
      have yy := (finSumFinEquiv (p y).2).isLt
      omega
    rw [prep,prep,hx,hy,hxy] at close
    rcases h with hd | ⟨he,hle⟩
    · have two : e*d = e+e := by rw [hd, mul_two]
      have leftSide : (p x).1.val = 0 := by
        have ix := x.1.isLt
        have less : (s x).val < e*d := by
          rw [hx]
          have hh := Nat.mul_le_mul_right d (Nat.succ_le_of_lt ix)
          rw [Nat.succ_mul] at hh
          omega
        have less' : (t (p x)).val < e + e := (prep x).trans_lt (less.trans_le two.le)
        change (finSumFinEquiv (p x).2).val + (e + e) * (p x).1.val < e + e at less'
        by_contra! hn
        have h1 := Nat.mul_le_mul_left (e+e) (show 1 ≤ (p x).1.val by omega)
        rw [mul_one] at h1
        omega
      have rightSide : (p y).1.val ≠ 0 := by
        intro zero
        have big : e*d ≤ (s y).val := by rw [hy]; omega
        have big' : e+e ≤ (t (p y)).val := two.ge.trans (big.trans (prep y).ge)
        change e+e ≤ (finSumFinEquiv (p y).2).val + (e+e) * (p y).1.val at big'
        rw [zero, mul_zero, add_zero] at big'
        exact (finSumFinEquiv (p y).2).isLt.not_ge big'
      exact rightSide ((congrArg Fin.val hedge.1).symm.trans leftSide)
    · have lower := Nat.mul_le_mul_right d (show 3 ≤ e from he)
      simp only [show 3*d = d+d+d by ring] at lower
      omega
  refine ⟨p,?_⟩
  intro x y hxy
  rcases hxy.2 with ⟨⟨a,ha⟩,⟨b,hb⟩⟩ | ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · exact base x y hxy.1 a b ha hb
  · exact fun h => base y x hxy.1.symm b a hb ha (split_edge_symm h)

theorem biclique_packing {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : ∀ x, HasBiclique G x) (hh : ∀ x, HasBiclique H x)
    (hG : 2 ≤ G.maxDegree) (hH : 2 ≤ H.maxDegree)
    (hn : 2 * G.maxDegree * H.maxDegree = Fintype.card V) : Packs G H := by
  obtain ⟨k,eg,heg⟩ := biclique_numbering G (by omega) hg
  obtain ⟨l,eh,heh⟩ := biclique_numbering H (by omega) hh
  have cardG := Fintype.card_congr eg
  have cardH := Fintype.card_congr eh
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at cardG cardH
  have kEq : k = H.maxDegree := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < G.maxDegree + G.maxDegree by omega)
    calc k * (G.maxDegree + G.maxDegree) = Fintype.card V := cardG.symm
      _ = H.maxDegree * (G.maxDegree + G.maxDegree) := hn.symm.trans (by ring)
  have lEq : l = G.maxDegree := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < H.maxDegree + H.maxDegree by omega)
    calc l * (H.maxDegree + H.maxDegree) = Fintype.card V := cardH.symm
      _ = G.maxDegree * (H.maxDegree + H.maxDegree) := hn.symm.trans (by ring)
  subst k
  subst l
  have move {d e : ℕ} {A B : SimpleGraph V}
      (a : V ≃ Fin e × (Fin d ⊕ Fin d)) (b : V ≃ Fin d × (Fin e ⊕ Fin e))
      (ha : ∀ x y, A.Adj x y → SplitEdge (a x) (a y))
      (hb : ∀ x y, B.Adj x y → SplitEdge (b x) (b y))
      (he : d = 2 ∨ 3 ≤ e ∧ e ≤ d) : Packs A B := by
    obtain ⟨p,hp⟩ := split_grid d e he
    let f := a.trans (p.trans b.symm)
    refine ⟨f, fun x y hxy he => ?_⟩
    have bx : b (f x) = p (a x) := b.apply_symm_apply _
    have by' : b (f y) = p (a y) := b.apply_symm_apply _
    have forbidden := hb _ _ he
    rw [bx,by'] at forbidden
    exact hp _ _ (ha _ _ hxy) forbidden
  by_cases d2 : G.maxDegree = 2
  · exact move eg eh heg heh (Or.inl d2)
  by_cases e2 : H.maxDegree = 2
  · exact pack_symm (move eh eg heh heg (Or.inl e2))
  by_cases hle : H.maxDegree ≤ G.maxDegree
  · exact move eg eh heg heh (Or.inr ⟨by omega,hle⟩)
  · exact pack_symm (move eh eg heh heg (Or.inr ⟨by omega,by omega⟩))

end OrePack
