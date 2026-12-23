import CliqueNumbering

namespace OrePack

theorem clique_grid_permutation (n m l : ℕ) (mp : 0 < m) (lp : 0 < l)
    (h : l ≤ n / m) :
    ∃ p : Fin n ≃ Fin n, ∀ x y : Fin n, x ≠ y →
      x.val / l = y.val / l →
      (p x).val < n / m * m → (p y).val < n / m * m →
      (p x).val / m ≠ (p y).val / m := by
  let k := n / m
  let t := n % m
  have eq : k * m + t = n := by
    dsimp [k,t]
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n m
  let d : Fin (k*m) ⊕ Fin t ≃ Fin n := finSumFinEquiv.trans (finCongr eq)
  let grid : Fin (k*m) ≃ Fin (k*m) :=
    ((finCongr (Nat.mul_comm k m)).trans finProdFinEquiv.symm).trans
      ((Equiv.prodComm (Fin m) (Fin k)).trans finProdFinEquiv)
  let p := d.symm.trans ((Equiv.sumCongr grid (Equiv.refl _)).trans d)
  have front (x : Fin (k*m)) : (d (Sum.inl x)).val = x.val := by
    simp [d,finSumFinEquiv_apply_left]
  have back (x : Fin t) : k * m ≤ (d (Sum.inr x)).val := by
    simp [d,finSumFinEquiv_apply_right]
  have dxFront (x : Fin n) (hx : (p x).val < k * m) :
      ∃ s : Fin (k * m), d.symm x = Sum.inl s := by
    cases e : d.symm x with
    | inl s => exact ⟨s,rfl⟩
    | inr s =>
      have ep : p x = d (Sum.inr s) := by
        change d ((Equiv.sumCongr grid (Equiv.refl _)) (d.symm x)) = _
        rw [e]
        rfl
      exact (Nat.not_lt_of_ge (back s) (ep ▸ hx)).elim
  have divided (s : Fin (k*m)) : (grid s).val / m = s.val % k := by
    change (s.val / k + m * (s.val % k)) / m = s.val % k
    have hs : s.val / k < m := by
      apply (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le lp h)).mpr
      simpa [Nat.mul_comm] using s.isLt
    rw [Nat.add_mul_div_left _ _ mp, Nat.div_eq_of_lt hs, zero_add]
  refine ⟨p,?_⟩
  intro x y hne hl hx hy hp
  obtain ⟨sx,ex⟩ := dxFront x hx
  obtain ⟨sy,ey⟩ := dxFront y hy
  have vx : x.val = sx.val := by
    have hd := congrArg d ex
    rw [d.apply_symm_apply] at hd
    rw [hd,front]
  have vy : y.val = sy.val := by
    have hd := congrArg d ey
    rw [d.apply_symm_apply] at hd
    rw [hd,front]
  have pd (w : Fin n) (s : Fin (k*m)) (e : d.symm w = Sum.inl s) :
      (p w).val = (grid s).val := by
    change (d ((Equiv.sumCongr grid (Equiv.refl _)) (d.symm w))).val = _
    rw [e]
    exact front _
  rw [pd x sx ex,pd y sy ey,divided,divided,← vx,← vy] at hp
  have diff : x.val < y.val + k ∧ y.val < x.val + k := by
    have ex := Nat.mod_add_div x.val l
    have ey := Nat.mod_add_div y.val l
    rw [← hl] at ey
    have ax := Nat.mod_lt x.val lp
    have ay := Nat.mod_lt y.val lp
    omega
  have kpos : 0 < k := lt_of_lt_of_le lp h
  have same : x.val / k = y.val / k := by
    rcases lt_trichotomy (x.val / k) (y.val / k) with lt | same | gt
    · have big := Nat.mul_le_mul_left k (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at big
      have ax := Nat.mod_add_div x.val k
      have ay := Nat.mod_add_div y.val k
      omega
    · exact same
    · have big := Nat.mul_le_mul_left k (Nat.succ_le_of_lt gt)
      rw [Nat.mul_succ] at big
      have ax := Nat.mod_add_div x.val k
      have ay := Nat.mod_add_div y.val k
      omega
  exact hne (Fin.ext (by
    calc x.val = x.val % k + k * (x.val / k) := (Nat.mod_add_div _ _).symm
         _ = y.val % k + k * (y.val / k) := by rw [hp,same]
         _ = y.val := Nat.mod_add_div _ _))

private def triangle_grid : Fin 8 ≃ Fin 8 where
  toFun := ![0,3,6,1,4,7,2,5]
  invFun := ![0,3,6,1,4,7,2,5]
  left_inv := by decide
  right_inv := by decide

private theorem triangle_grid_verified : ∀ x y : Fin 8, x ≠ y →
    x.val < 6 → y.val < 6 → x.val / 3 = y.val / 3 →
    (triangle_grid x).val / 3 ≠ (triangle_grid y).val / 3 := by decide

variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem clique_packing (hg : IsAllClique G) (hh : IsAllClique H)
    (hG : 2 ≤ G.maxDegree) (hH : 2 ≤ H.maxDegree)
    (hn : 2 * G.maxDegree * H.maxDegree = Fintype.card V) : Packs G H := by
  obtain ⟨eg,heg⟩ := clique_numbering G hg
  obtain ⟨eh,heh⟩ := clique_numbering H hh
  have grid (p : Fin (Fintype.card V) ≃ Fin (Fintype.card V))
      (sep : ∀ x y, x ≠ y → x.val < Fintype.card V / (H.maxDegree+1) * (H.maxDegree+1) →
        y.val < Fintype.card V / (H.maxDegree+1) * (H.maxDegree+1) →
        x.val / (H.maxDegree+1) = y.val / (H.maxDegree+1) →
        (p x).val < Fintype.card V / (G.maxDegree+1) * (G.maxDegree+1) →
        (p y).val < Fintype.card V / (G.maxDegree+1) * (G.maxDegree+1) →
        (p x).val / (G.maxDegree+1) ≠ (p y).val / (G.maxDegree+1)) : Packs G H := by
    apply pack_symm
    let f := eh.trans (p.trans eg.symm)
    refine ⟨f, fun x y hxy hGxy => ?_⟩
    have ex : eg (f x) = p (eh x) := eg.apply_symm_apply _
    have ey : eg (f y) = p (eh y) := eg.apply_symm_apply _
    have q := heg _ _ hGxy
    have r := (heg _ _ hGxy.symm).1
    rw [ex,ey] at q
    rw [ey] at r
    exact sep (eh x) (eh y) (fun e => hxy.ne (eh.injective e)) (heh _ _ hxy).1
      (heh _ _ hxy.symm).1 (heh _ _ hxy).2 q.1 r q.2
  by_cases he : G.maxDegree = 2 ∧ H.maxDegree = 2
  · have hn8 : Fintype.card V = 8 := by rw [he.1,he.2] at hn; exact hn.symm
    let p := (finCongr hn8).trans (triangle_grid.trans (finCongr hn8.symm))
    apply grid p
    intro x y hne hx hy heq _ _
    have hp := triangle_grid_verified (finCongr hn8 x) (finCongr hn8 y)
      (fun eq => hne ((finCongr hn8).injective eq))
    have bound : Fintype.card V / (H.maxDegree + 1) * (H.maxDegree + 1) = 6 := by
      rw [hn8, he.2]
    rw [bound] at hx hy
    simpa [p,he.1] using hp (by simpa using hx) (by simpa using hy)
      (by simpa [he.2] using heq)
  · have prod : (G.maxDegree+1)*(H.maxDegree+1) ≤ Fintype.card V := by
      by_cases g : 3 ≤ G.maxDegree
      · have q := Nat.mul_le_mul (show 2 ≤ G.maxDegree - 1 by omega)
            (show 1 ≤ H.maxDegree - 1 by omega)
        zify [show 1 ≤ G.maxDegree by omega,show 1 ≤ H.maxDegree by omega] at q
        have hn' : (2:ℤ) * G.maxDegree * H.maxDegree = Fintype.card V := by exact_mod_cast hn
        exact_mod_cast (show (G.maxDegree+1:ℤ)*(H.maxDegree+1) ≤ Fintype.card V by nlinarith)
      · have j : 3 ≤ H.maxDegree := by omega
        have q := Nat.mul_le_mul (show 1 ≤ G.maxDegree - 1 by omega)
          (show 2 ≤ H.maxDegree - 1 by omega)
        zify [show 1 ≤ G.maxDegree by omega,show 1 ≤ H.maxDegree by omega] at q
        have hn' : (2:ℤ) * G.maxDegree * H.maxDegree = Fintype.card V := by exact_mod_cast hn
        exact_mod_cast (show (G.maxDegree+1:ℤ)*(H.maxDegree+1) ≤ Fintype.card V by nlinarith)
    have kbound : H.maxDegree+1 ≤ Fintype.card V / (G.maxDegree+1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos G.maxDegree)).mpr
      (by simpa [Nat.mul_comm] using prod)
    obtain ⟨p,hp⟩ := clique_grid_permutation (Fintype.card V) (G.maxDegree+1)
      (H.maxDegree+1) (Nat.succ_pos _) (Nat.succ_pos _) kbound
    exact grid p fun x y hne _ _ heq hx hy => hp x y hne heq hx hy

end OrePack
