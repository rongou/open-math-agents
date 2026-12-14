import OMAStatements.S_mo_252470

open OMA.S_mo_252470

theorem OMA.solution : type_of% @OMA.S_mo_252470.main := by
  intro X T instAdd instModule J g F hJ hg hiso hpos halt htype a
  constructor
  · intro h x u hu
    have hne : g x u u ≠ 0 := ne_of_gt (hpos x u hu)
    rw [h x u (J x u), hiso x u u]
    field_simp [hne]
  · intro h x u v
    have key : ∀ w : T x, F x w (J x w) = a * g x w w := by
      intro w
      by_cases hw : w = 0
      · subst w
        simp
      · exact (div_eq_iff (ne_of_gt (hpos x w hw))).mp (h x w hw)
    have hFJ (w z : T x) :
        F x (J x w) z = -F x w (J x z) := by
      have hh := htype x w (J x z)
      rw [hJ] at hh
      simp only [map_neg] at hh
      linarith
    have hgJ (w z : T x) :
        g x w (J x z) = -g x (J x w) z := by
      have hh := hiso x w (J x z)
      rw [hJ] at hh
      simp only [map_neg] at hh
      linarith
    have hpol : ∀ w z : T x, F x w (J x z) = a * g x w z := by
      intro w z
      have hp := key (w + z)
      simp only [map_add, LinearMap.add_apply] at hp
      rw [key w, key z] at hp
      have hswap : F x z (J x w) = F x w (J x z) := by
        calc
          F x z (J x w) = -F x (J x w) z := halt x z (J x w)
          _ = F x w (J x z) := by rw [hFJ]; simp
      rw [hswap, hg x z w] at hp
      linear_combination hp / 2
    calc
      F x u v = -F x u (J x (J x v)) := by rw [hJ]; simp
      _ = -(a * g x u (J x v)) := by rw [hpol]
      _ = a * g x (J x u) v := by rw [hgJ]; ring
