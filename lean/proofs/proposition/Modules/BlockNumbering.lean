import RegularClassification

namespace OrePack

open Finset

variable {V : Type} [DecidableEq V]

/-- Number equal-size classes of a partition of a finite subset. -/
theorem number_blocks (block : V → Finset V) (m : ℕ)
    (refl : ∀ x, x ∈ block x)
    (consistent : ∀ x y, y ∈ block x → block y = block x)
    (S : Finset V) (closed : ∀ x ∈ S, block x ⊆ S)
    (size : ∀ x ∈ S, (block x).card = m) :
    ∃ k : ℕ, ∃ e : S ≃ Fin k × Fin m,
      ∀ x y : S, (e x).1 = (e y).1 ↔ (y : V) ∈ block x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S IH =>
    by_cases empty : S = ∅
    · subst S
      let e : (∅ : Finset V) ≃ Fin 0 × Fin m := Equiv.equivOfIsEmpty _ _
      exact ⟨0, e, fun x => isEmptyElim x⟩
    · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr empty
      let B := block a
      let R := S \ B
      have hB : B ⊆ S := closed a ha
      have haB : a ∈ B := refl a
      have rlt : R ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
        intro e
        exact (mem_sdiff.mp (e.symm ▸ ha)).2 haB
      have bcard : B.card = m := size a ha
      have hR (x : V) (hx : x ∈ R) : block x ⊆ R := by
        intro y hy
        refine mem_sdiff.mpr ⟨closed x (mem_sdiff.mp hx).1 hy, ?_⟩
        intro yB
        have eq : block x = B := (consistent x y hy).symm.trans (consistent a y yB)
        exact (mem_sdiff.mp hx).2 (eq ▸ refl x)
      obtain ⟨k, er, her⟩ := IH R rlt hR (fun x hx => size x (mem_sdiff.mp hx).1)
      have hBR : Disjoint B R := disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hy).2 hx)
      have hBS : B ∪ R = S := union_sdiff_of_subset hB
      let castBlock : S ≃ (B ∪ R : Finset V) :=
        { toFun := fun x => ⟨x, hBS.symm ▸ x.property⟩
          invFun := fun x => ⟨x, hBS ▸ x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let split : S ≃ B ⊕ R := castBlock.trans (Equiv.Finset.union B R hBR).symm
      let eb : B ≃ Fin m := B.equivFinOfCardEq bcard
      let split' : B ⊕ R ≃ (Fin 1 × Fin m) ⊕ (Fin k × Fin m) :=
        Equiv.sumCongr (eb.trans ((Equiv.uniqueProd (Fin m) (Fin 1)).symm)) er
      let merge : (Fin 1 × Fin m) ⊕ (Fin k × Fin m) ≃ Fin (1 + k) × Fin m :=
        (Equiv.sumProdDistrib (Fin 1) (Fin k) (Fin m)).symm.trans
          (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))
      have splitB (x : S) (hx : (x : V) ∈ B) : split x = Sum.inl ⟨x,hx⟩ := by
        apply (Equiv.Finset.union B R hBR).injective
        simp [split, castBlock]
      have splitR (x : S) (hx : (x : V) ∈ R) : split x = Sum.inr ⟨x,hx⟩ := by
        apply (Equiv.Finset.union B R hBR).injective
        simp [split, castBlock]
      let e := split.trans (split'.trans merge)
      have indexB (x : S) (hx : (x : V) ∈ B) :
          (e x).1 = finSumFinEquiv (Sum.inl (0 : Fin 1)) := by
        change (merge (split' (split x))).1 = _
        rw [splitB x hx]
        rfl
      have indexR (x : S) (hx : (x : V) ∈ R) :
          (e x).1 = finSumFinEquiv (Sum.inr (er ⟨x,hx⟩).1) := by
        change (merge (split' (split x))).1 = _
        rw [splitR x hx]
        rfl
      refine ⟨1 + k, e, fun x y => ?_⟩
      by_cases hx : (x : V) ∈ B <;> by_cases hy : (y : V) ∈ B
      · rw [indexB x hx, indexB y hy, consistent a x hx]
        exact iff_of_true rfl hy
      · rw [indexB x hx, indexR y (mem_sdiff.mpr ⟨y.property,hy⟩), consistent a x hx]
        exact iff_of_false (fun e => by cases finSumFinEquiv.injective e) hy
      · have xr : (x : V) ∈ R := mem_sdiff.mpr ⟨x.property,hx⟩
        rw [indexR x xr,indexB y hy]
        refine iff_of_false (fun e => by cases finSumFinEquiv.injective e) ?_
        intro hm
        have eq : block x = B := (consistent x y hm).symm.trans (consistent a y hy)
        exact hx (eq ▸ refl x)
      · have xr : (x : V) ∈ R := mem_sdiff.mpr ⟨x.property,hx⟩
        have yr : (y : V) ∈ R := mem_sdiff.mpr ⟨y.property,hy⟩
        rw [indexR x xr,indexR y yr]
        constructor
        · intro h
          exact (her ⟨x,xr⟩ ⟨y,yr⟩).mp (Sum.inr.inj (finSumFinEquiv.injective h))
        · intro h
          exact congrArg _ (congrArg Sum.inr ((her ⟨x,xr⟩ ⟨y,yr⟩).mpr h))

end OrePack
