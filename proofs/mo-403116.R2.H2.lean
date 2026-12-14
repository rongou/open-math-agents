import OMAReductions.R_mo_403116_R2

-- Step mo-403116.R2.H2: hypothesis H2 of reduction mo-403116.R2.
-- A cocycle whose class vanishes is a coboundary. The class map is a cokernel of the map from
-- cochains to cocycles (`HomologicalComplex.homologyIsCokernel`), so the two maps form an exact
-- sequence, and in modules exactness says exactly that the kernel of the class map is the image.

open CategoryTheory CategoryTheory.Limits groupCohomology

theorem OMA.solution : OMA.R_mo_403116_R2.H2 := by
  intro G _ _ A x hx
  let K := inhomogeneousCochains (Rep.trivial (ZMod 2) G (ZMod 2))
  let S : ShortComplex (ModuleCat (ZMod 2)) :=
    ShortComplex.mk (K.toCycles 1 2) (K.homologyπ 2) (K.toCycles_comp_homologyπ 1 2)
  have hS : S.Exact :=
    ShortComplex.exact_of_g_is_cokernel S (K.homologyIsCokernel 1 2 (by simp))
  exact (ShortComplex.moduleCat_exact_iff S).1 hS x hx
