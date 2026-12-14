import OMAStatements.S_mo_409925

open OMA.S_mo_409925
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_409925.main := by
  intro R k _ _ q π hπ P I
  have hXI : (X : PowerSeries R) ∈ I := by
    change (X : PowerSeries R) ∈ Ideal.span ({C π, X} : Set (PowerSeries R))
    exact Ideal.subset_span (by simp)
  constructor
  · intro n hn
    have hXn : (X : PowerSeries R) ^ n ∈ P :=
      hn (Ideal.pow_mem_pow hXI n)
    change (X : PowerSeries R) ^ n ∈ Ideal.span ({C π} : Set (PowerSeries R)) at hXn
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hXn
    have ha' := congrArg (PowerSeries.map q) ha
    have hzero : (X : PowerSeries k) ^ n = 0 := by
      simpa [hπ] using ha'
    have hc := congrArg (fun s : PowerSeries k => PowerSeries.coeff n s) hzero
    have hone : (1 : k) = 0 := by
      simpa using hc
    exact one_ne_zero hone
  · intro hred
    letI : IsReduced (PowerSeries R ⧸ (P ⊔ I ^ 2)) := hred
    have hx2 : (Ideal.Quotient.mk (P ⊔ I ^ 2) (X : PowerSeries R)) ^ 2 = 0 := by
      rw [← map_pow]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (show I ^ 2 ≤ P ⊔ I ^ 2 from le_sup_right) (Ideal.pow_mem_pow hXI 2)
    have hxne : Ideal.Quotient.mk (P ⊔ I ^ 2) (X : PowerSeries R) ≠ 0 := by
      intro hx
      have hXJ : (X : PowerSeries R) ∈ P ⊔ I ^ 2 :=
        Ideal.Quotient.eq_zero_iff_mem.mp hx
      let f : PowerSeries R →+* PowerSeries k := PowerSeries.map q
      let K : Ideal (PowerSeries k) := (Ideal.span ({X} : Set (PowerSeries k))) ^ 2
      have hP : Ideal.map f P ≤ K := by
        rw [Ideal.map_le_iff_le_comap]
        change Ideal.span ({C π} : Set (PowerSeries R)) ≤ Ideal.comap f K
        apply Ideal.span_le.mpr
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        change f (C π) ∈ K
        simp [f, hπ]
      have hI : Ideal.map f I ≤ Ideal.span ({X} : Set (PowerSeries k)) := by
        rw [Ideal.map_le_iff_le_comap]
        change Ideal.span ({C π, X} : Set (PowerSeries R)) ≤
          Ideal.comap f (Ideal.span ({X} : Set (PowerSeries k)))
        apply Ideal.span_le.mpr
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · change f (C π) ∈ Ideal.span ({X} : Set (PowerSeries k))
          simp [f, hπ]
        · change f X ∈ Ideal.span ({X} : Set (PowerSeries k))
          simp [f]
      have hI2 : Ideal.map f (I ^ 2) ≤ K := by
        rw [Ideal.map_pow]
        change (Ideal.map f I) ^ 2 ≤ (Ideal.span ({X} : Set (PowerSeries k))) ^ 2
        gcongr
      have hJ : Ideal.map f (P ⊔ I ^ 2) ≤ K := by
        rw [Ideal.map_sup]
        exact sup_le hP hI2
      have hmem : f X ∈ K := hJ (Ideal.mem_map_of_mem f hXJ)
      have hmem' : (X : PowerSeries k) ∈ K := by
        simpa [f] using hmem
      dsimp [K] at hmem'
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem'
      have hcoeff := (PowerSeries.X_pow_dvd_iff.mp hmem') 1 (by norm_num)
      simpa using hcoeff
    exact hxne (IsReduced.eq_zero _ ⟨2, hx2⟩)
