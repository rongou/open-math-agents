import OMAStatements.S_mo_452736

open OMA.S_mo_452736

namespace OMA.P_mo_452736

lemma fin01 (m : ℕ) : (0 : Fin (m + 3)) ≠ 1 := by
  intro h; have := congr_arg Fin.val h; simp at this

lemma fin12 (m : ℕ) : (1 : Fin (m + 3)) ≠ 2 := by
  intro h
  have hval : ((1 : Fin (m + 3)) : ℕ) = ((2 : Fin (m + 3)) : ℕ) := congr_arg Fin.val h
  change 1 % (m + 3) = 2 % (m + 3) at hval
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  omega

lemma fin02 (m : ℕ) : (0 : Fin (m + 3)) ≠ 2 := by
  intro h
  have hval : ((0 : Fin (m + 3)) : ℕ) = ((2 : Fin (m + 3)) : ℕ) := congr_arg Fin.val h
  change 0 % (m + 3) = 2 % (m + 3) at hval
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  omega

lemma x_ne (m : ℕ) {i j : Fin (m + 3)} (hij : i ≠ j) : x m i ≠ x m j := by
  intro h
  have hR : (MvPolynomial.X i : R m) = MvPolynomial.X j :=
    IsFractionRing.injective (R m) (F m) h
  have h1 := congr_arg (MvPolynomial.eval (fun k => if k = i then (1 : ℤ) else 0)) hR
  simp [hij.symm] at h1

lemma sw_x (m : ℕ) (a b i : Fin (m + 3)) :
    sw m a b (x m i) = x m (Equiv.swap a b i) := by
  simp [sw, x, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

lemma sw_sw (m : ℕ) (a b : Fin (m + 3)) (f : F m) :
    sw m a b (sw m a b f) = f := by
  have h : ((MvPolynomial.renameEquiv ℤ (Equiv.swap a b)).toRingEquiv).trans
      ((MvPolynomial.renameEquiv ℤ (Equiv.swap a b)).toRingEquiv) = RingEquiv.refl (R m) := by
    apply RingEquiv.ext
    intro p
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_rename, RingEquiv.refl_apply]
    have hcomp : (⇑(Equiv.swap a b) ∘ ⇑(Equiv.swap a b)) = id := by
      funext i
      exact Equiv.swap_apply_self a b i
    rw [hcomp, MvPolynomial.rename_id]
    rfl
  have h2 := congr_arg (fun e : F m ≃+* F m => e f)
    ((IsFractionRing.ringEquivOfRingEquiv_comp (F m) (F m) (F m)
      (MvPolynomial.renameEquiv ℤ (Equiv.swap a b)).toRingEquiv
      (MvPolynomial.renameEquiv ℤ (Equiv.swap a b)).toRingEquiv).symm.trans
      (by rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]))
  simpa [sw] using h2

lemma swap_braid (m : ℕ) (i : Fin (m + 3)) :
    Equiv.swap (1 : Fin (m + 3)) 2 (Equiv.swap 0 1 (Equiv.swap 1 2 i)) =
    Equiv.swap (0 : Fin (m + 3)) 1 (Equiv.swap 1 2 (Equiv.swap 0 1 i)) := by
  have h01 := fin01 m
  have h12 := fin12 m
  have h02 := fin02 m
  by_cases hi0 : i = 0
  · subst hi0
    simp [Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  · by_cases hi1 : i = 1
    · subst hi1
      simp [Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    · by_cases hi2 : i = 2
      · subst hi2
        simp [Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne, hi0, hi1, hi2]

lemma sw_braid (m : ℕ) (f : F m) :
    sw m 1 2 (sw m 0 1 (sw m 1 2 f)) = sw m 0 1 (sw m 1 2 (sw m 0 1 f)) := by
  have hcomp : ∀ e1 e2 : R m ≃+* R m,
      (IsFractionRing.ringEquivOfRingEquiv (K := F m) (L := F m) e1).trans
        (IsFractionRing.ringEquivOfRingEquiv (K := F m) (L := F m) e2) =
      IsFractionRing.ringEquivOfRingEquiv (K := F m) (L := F m) (e1.trans e2) :=
    fun e1 e2 => (IsFractionRing.ringEquivOfRingEquiv_comp (F m) (F m) (F m) e1 e2).symm
  have h1 :
      (((MvPolynomial.renameEquiv ℤ (Equiv.swap (1 : Fin (m + 3)) 2)).toRingEquiv).trans
        (((MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin (m + 3)) 1)).toRingEquiv).trans
          ((MvPolynomial.renameEquiv ℤ (Equiv.swap (1 : Fin (m + 3)) 2)).toRingEquiv))) =
      (((MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin (m + 3)) 1)).toRingEquiv).trans
        (((MvPolynomial.renameEquiv ℤ (Equiv.swap (1 : Fin (m + 3)) 2)).toRingEquiv).trans
          ((MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin (m + 3)) 1)).toRingEquiv))) := by
    apply RingEquiv.ext
    intro p
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
    have hfn :
        (⇑(Equiv.swap (1 : Fin (m + 3)) 2) ∘ ⇑(Equiv.swap 0 1) ∘ ⇑(Equiv.swap 1 2)) =
        (⇑(Equiv.swap (0 : Fin (m + 3)) 1) ∘ ⇑(Equiv.swap 1 2) ∘ ⇑(Equiv.swap 0 1)) := by
      funext i
      exact swap_braid m i
    rw [hfn]
  have hL :
      (sw m 1 2).trans ((sw m 0 1).trans (sw m 1 2)) =
      IsFractionRing.ringEquivOfRingEquiv
        (((MvPolynomial.renameEquiv ℤ (Equiv.swap (1 : Fin (m + 3)) 2)).toRingEquiv).trans
          (((MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin (m + 3)) 1)).toRingEquiv).trans
            ((MvPolynomial.renameEquiv ℤ (Equiv.swap (1 : Fin (m + 3)) 2)).toRingEquiv))) := by
    simp only [sw, hcomp]
  have hR :
      (sw m 0 1).trans ((sw m 1 2).trans (sw m 0 1)) =
      IsFractionRing.ringEquivOfRingEquiv
        (((MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin (m + 3)) 1)).toRingEquiv).trans
          (((MvPolynomial.renameEquiv ℤ (Equiv.swap (1 : Fin (m + 3)) 2)).toRingEquiv).trans
            ((MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin (m + 3)) 1)).toRingEquiv))) := by
    simp only [sw, hcomp]
  have heq : (sw m 1 2).trans ((sw m 0 1).trans (sw m 1 2)) =
      (sw m 0 1).trans ((sw m 1 2).trans (sw m 0 1)) := by
    rw [hL, hR, h1]
  simpa using congr_arg (fun e : F m ≃+* F m => e f) heq

end OMA.P_mo_452736

theorem OMA.solution : type_of% @OMA.S_mo_452736.main := by
  intro m f
  have h01 : (0 : Fin (m + 3)) ≠ 1 := OMA.P_mo_452736.fin01 m
  have h12 : (1 : Fin (m + 3)) ≠ 2 := OMA.P_mo_452736.fin12 m
  have h02 : (0 : Fin (m + 3)) ≠ 2 := OMA.P_mo_452736.fin02 m
  have hx01 : x m 0 - x m 1 ≠ 0 := sub_ne_zero.mpr (OMA.P_mo_452736.x_ne m h01)
  have hx12 : x m 1 - x m 2 ≠ 0 := sub_ne_zero.mpr (OMA.P_mo_452736.x_ne m h12)
  have hx02 : x m 0 - x m 2 ≠ 0 := sub_ne_zero.mpr (OMA.P_mo_452736.x_ne m h02)
  have hx10 : x m 1 - x m 0 ≠ 0 := sub_ne_zero.mpr (OMA.P_mo_452736.x_ne m h01.symm)
  have hx21 : x m 2 - x m 1 ≠ 0 := sub_ne_zero.mpr (OMA.P_mo_452736.x_ne m h12.symm)
  have hx20 : x m 2 - x m 0 ≠ 0 := sub_ne_zero.mpr (OMA.P_mo_452736.x_ne m h02.symm)
  have hs1x0 : sw m 0 1 (x m 0) = x m 1 := by
    simpa using OMA.P_mo_452736.sw_x m 0 1 0
  have hs1x1 : sw m 0 1 (x m 1) = x m 0 := by
    simpa using OMA.P_mo_452736.sw_x m 0 1 1
  have hs1x2 : sw m 0 1 (x m 2) = x m 2 := by
    rw [OMA.P_mo_452736.sw_x, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hs2x0 : sw m 1 2 (x m 0) = x m 0 := by
    rw [OMA.P_mo_452736.sw_x, Equiv.swap_apply_of_ne_of_ne h01 h02]
  have hs2x1 : sw m 1 2 (x m 1) = x m 2 := by
    simpa using OMA.P_mo_452736.sw_x m 1 2 1
  have hs2x2 : sw m 1 2 (x m 2) = x m 1 := by
    simpa using OMA.P_mo_452736.sw_x m 1 2 2
  have hs1s1 : ∀ g : F m, sw m 0 1 (sw m 0 1 g) = g := fun g => OMA.P_mo_452736.sw_sw m 0 1 g
  have hs2s2 : ∀ g : F m, sw m 1 2 (sw m 1 2 g) = g := fun g => OMA.P_mo_452736.sw_sw m 1 2 g
  have hbraid : sw m 1 2 (sw m 0 1 (sw m 1 2 f)) = sw m 0 1 (sw m 1 2 (sw m 0 1 f)) :=
    OMA.P_mo_452736.sw_braid m f
  constructor
  · simp only [d1, d2, dd, s2, map_div₀, map_sub, hs1x0, hs1x1, hs1x2, hs2x0, hs2x1, hs2x2,
      hs2s2, hbraid]
    field_simp
    ring
  · simp only [d1, d2, dd, s1, s2, map_div₀, map_sub, hs1x0, hs1x1, hs1x2, hs2x0, hs2x1,
      hs1s1, hs2s2, hbraid]
    field_simp
    ring
