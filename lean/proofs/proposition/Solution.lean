import Target
import CliquePacking
import BicliquePacking

theorem OrePack.regular_critical_packing : OrePack.RegularCriticalPacking := by
  intro V _ _ G H _ _ hG hH hn _ _ hdG hdH
  classical
  by_contra nonpack
  rcases OrePack.all_bicliques_or_all_cliques G H nonpack hn.le hdG hdH hG hH with
    ⟨hbG,hbH⟩ | ⟨hcG,hcH⟩
  · exact nonpack (OrePack.biclique_packing G H hbG hbH hG hH hn)
  · exact nonpack (OrePack.clique_packing G H hcG hcH hG hH hn)

theorem OrePack.finish_exact (reg : OrePack.RegularCriticalPacking) : wishpool_target_prop := by
  intro V _ _ G H _ h
  classical
  by_cases low : G.maxDegree≤1 ∨ H.maxDegree≤1
  · exact mixed_packing_low_degree G H low h
  · left
    by_contra hn
    have g : 2≤G.maxDegree := by omega
    have hh : 2≤H.maxDegree := by omega
    obtain ⟨G',H',dG,dH,hg,hH,hn',hcG,hcH,hg',he,rg,pr⟩ :=
      OrePack.mixed_restrict G H h hn g hh
    have hH' : 2≤H'.maxDegree := by omega
    obtain ⟨_,rh⟩ := OrePack.both_regular_critical G' H' pr.le hn' hcG hcH
    exact hn' (reg V G' H' hg' hH' pr rg rh hcG hcH)

theorem wishpool_solution : wishpool_target_prop :=
  OrePack.finish_exact OrePack.regular_critical_packing
