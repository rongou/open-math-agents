import OMAStatements.S_mo_390396

namespace OMA.P_mo_390396

open OMA.S_mo_390396

/-!
# Proof of mo-390396: Automorphism Groups of U(N) and U(N)/Z_k

We prove all four parts of `OMA.S_mo_390396.main` with zero extra imports.
-/

/-! ## Part 1: General Exact Sequences -/

private lemma conj_eq_one_iff {G : Type*} [Group G] (g : G) :
    MulAut.conj g = 1 ↔ g ∈ Subgroup.center G := by
  constructor
  · intro h
    rw [Subgroup.mem_center_iff]
    intro a
    have ha := congrArg (fun φ : MulAut G => φ a) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at ha
    exact (eq_mul_inv_iff_mul_eq.mp ha.symm)
  · intro hg
    ext a
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [hg.comm a, mul_inv_cancel_right]

private lemma ker_conj_eq_center (G : Type*) [Group G] :
    (MulAut.conj (G := G)).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, conj_eq_one_iff]

private noncomputable def quotientCenterEquivInn (G : Type*) [Group G] :
    G ⧸ Subgroup.center G ≃* InnGroup G :=
  (QuotientGroup.quotientMulEquivOfEq (ker_conj_eq_center G).symm).trans
    (QuotientGroup.quotientKerEquivRange (MulAut.conj (G := G)))

private lemma part1 :
    ∀ (G : Type*) [Group G],
      Function.Injective (Subgroup.center G).subtype ∧
      (∀ g : G, MulAut.conj g = 1 ↔ g ∈ Subgroup.center G) ∧
      Nonempty (G ⧸ Subgroup.center G ≃* InnGroup G) ∧
      Function.Surjective (QuotientGroup.mk' (InnGroup G)) ∧
      MonoidHom.ker (QuotientGroup.mk' (InnGroup G)) = InnGroup G ∧
      (MulAut.conj (G := G)).range = MonoidHom.ker (QuotientGroup.mk' (InnGroup G)) := by
  intro G _
  refine ⟨Subtype.coe_injective, conj_eq_one_iff, ⟨quotientCenterEquivInn G⟩,
    QuotientGroup.mk'_surjective (InnGroup G), QuotientGroup.ker_mk' (InnGroup G),
    (QuotientGroup.ker_mk' (InnGroup G)).symm⟩

/-! ## Part 2: Center and Inner Automorphisms of U(N) -/

private lemma scalar_mem_UGroup {N : ℕ} {z : ℂ} (hz : z * star z = 1) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ)) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.smul_mul, Matrix.one_mul, star_smul, star_one,
      smul_smul, hz, one_smul]

private lemma star_mul_eq_one_of_norm {z : ℂ} (hnorm : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

private lemma UGroup_entry_mul_star {N : ℕ} (hN : 1 ≤ N) (U : UGroup N)
    (hU : ∃ z : ℂ, (U : Matrix (Fin N) (Fin N) ℂ) = z • 1) :
    (U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ *
      star ((U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) = 1 := by
  rcases hU with ⟨z, hz⟩
  have h1 : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M ⟨0, hN⟩ ⟨0, hN⟩) h1
  rw [hz, Matrix.smul_mul, Matrix.one_mul, star_smul, star_one, smul_smul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  simpa [hz] using h0

private noncomputable def diagI {N : ℕ} (i : Fin N) : UGroup N :=
  ⟨Matrix.diagonal (fun k => if k = i then Complex.I else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (Matrix.diagonal (fun k : Fin N => if k = i then Complex.I else 1)) =
        Matrix.diagonal (fun k : Fin N => if k = i then -Complex.I else 1) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i <;> simp [Matrix.star_apply, hai]
      · simp [Matrix.star_apply, hab, Ne.symm hab]
    rw [hstar, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i
      · simp [hai, Matrix.one_apply_eq]
      · simp [hai, Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hab, hab]⟩

private noncomputable def pairV {N : ℕ} (hN : 1 ≤ N) (j : Fin N) (hj : j ≠ ⟨0, hN⟩) : UGroup N :=
  let z0 : Fin N := ⟨0, hN⟩
  let s : ℂ := (1 / Real.sqrt 2 : ℂ)
  let t : ℂ := Complex.I / (Real.sqrt 2 : ℂ)
  let M : Matrix (Fin N) (Fin N) ℂ := fun a b =>
    if a = z0 ∧ b = z0 then s
    else if a = z0 ∧ b = j then t
    else if a = j ∧ b = z0 then t
    else if a = j ∧ b = j then s
    else if a = b then 1
    else 0
  ⟨M, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    have hs_star : star s = s := by simp [s]
    have ht_star : star t = -t := by simp [t, neg_div]
    have hst1 : s * star s + t * star t = 1 := by
      rw [hs_star, ht_star]
      simp only [s, t]
      have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq, hsqrt2]
      field_simp
      rw [Complex.I_sq, h2]
      ring
    have hst0 : s * star t + t * star s = 0 := by
      rw [hs_star, ht_star]
      ring
    ext a b
    rw [Matrix.mul_apply]
    have hentry : ∀ c : Fin N, (star M) c b = star (M b c) := fun c => Matrix.star_apply M c b
    simp_rw [hentry]
    have hrow : ∀ r c : Fin N, r ≠ z0 → r ≠ j →
        M r c = (if r = c then (1 : ℂ) else 0) := by
      intro r c hr0 hrj
      simp [M, hr0, hrj]
    have hcol : ∀ r c : Fin N, c ≠ z0 → c ≠ j →
        M r c = (if r = c then (1 : ℂ) else 0) := by
      intro r c hc0 hcj
      by_cases hr0 : r = z0
      · simp [M, hr0, hc0, hcj]
      · by_cases hrj : r = j
        · simp [M, hrj, hc0, hcj]
        · simp [M, hr0, hrj]
    have hm00 : M z0 z0 = s := by dsimp [M]
    have hm0j : M z0 j = t := by
      dsimp [M]; rw [if_neg (fun h => hj h.2), if_pos ⟨rfl, rfl⟩]
    have hmj0 : M j z0 = t := by
      dsimp [M]; rw [if_neg (fun h => hj h.1), if_neg (fun h => hj h.1), if_pos ⟨rfl, rfl⟩]
    have hmjj : M j j = s := by
      dsimp [M]
      rw [if_neg (fun h => hj h.1), if_neg (fun h => hj h.1), if_neg (fun h => hj h.2),
          if_pos ⟨rfl, rfl⟩]
    by_cases ha0 : a = z0
    · rw [ha0, Finset.sum_eq_add_of_mem z0 j (Finset.mem_univ z0) (Finset.mem_univ j) hj.symm]
      · rw [hm00, hm0j]
        by_cases hb0 : b = z0
        · rw [hb0, hm00, hm0j, hst1, Matrix.one_apply_eq]
        · by_cases hbj : b = j
          · rw [hbj, hmj0, hmjj, hst0, Matrix.one_apply_ne hj.symm]
          · rw [hrow b z0 hb0 hbj, hrow b j hb0 hbj, if_neg hb0, if_neg hbj,
                star_zero, mul_zero, mul_zero, add_zero, Matrix.one_apply_ne (Ne.symm hb0)]
      · rintro c _ ⟨hc0, hcj⟩
        rw [hcol z0 c hc0 hcj, if_neg (Ne.symm hc0), zero_mul]
    · by_cases haj : a = j
      · rw [haj, Finset.sum_eq_add_of_mem z0 j (Finset.mem_univ z0) (Finset.mem_univ j) hj.symm]
        · rw [hmj0, hmjj]
          by_cases hb0 : b = z0
          · rw [hb0, hm00, hm0j, add_comm, hst0, Matrix.one_apply_ne hj]
          · by_cases hbj : b = j
            · rw [hbj, hmj0, hmjj, add_comm, hst1, Matrix.one_apply_eq]
            · rw [hrow b z0 hb0 hbj, hrow b j hb0 hbj, if_neg hb0, if_neg hbj,
                  star_zero, mul_zero, mul_zero, add_zero, Matrix.one_apply_ne (Ne.symm hbj)]
        · rintro c _ ⟨hc0, hcj⟩
          rw [hcol j c hc0 hcj, if_neg (Ne.symm hcj), zero_mul]
      · rw [Finset.sum_eq_single a]
        · rw [hrow a a ha0 haj, if_pos rfl, one_mul, hcol b a ha0 haj]
          by_cases hab : a = b
          · rw [hab, if_pos rfl, star_one, Matrix.one_apply_eq]
          · rw [if_neg (Ne.symm hab), star_zero, Matrix.one_apply_ne hab]
        · intro c _ hca
          rw [hrow a c ha0 haj, if_neg (Ne.symm hca), zero_mul]
        · intro ha
          exact False.elim (ha (Finset.mem_univ a))⟩

private lemma pairV_entry_00 {N : ℕ} (hN : 1 ≤ N) (j : Fin N) (hj : j ≠ ⟨0, hN⟩) :
    (pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = (1 / Real.sqrt 2 : ℂ) := by
  dsimp [pairV]

private lemma pairV_entry_0j {N : ℕ} (hN : 1 ≤ N) (j : Fin N) (hj : j ≠ ⟨0, hN⟩) :
    (pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ j = Complex.I / (Real.sqrt 2 : ℂ) := by
  dsimp [pairV]; rw [if_neg (fun h => hj h.2), if_pos ⟨rfl, rfl⟩]

private lemma pairV_entry_jj {N : ℕ} (hN : 1 ≤ N) (j : Fin N) (hj : j ≠ ⟨0, hN⟩) :
    (pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) j j = (1 / Real.sqrt 2 : ℂ) := by
  dsimp [pairV]
  rw [if_neg (fun h => hj h.1), if_neg (fun h => hj h.1), if_neg (fun h => hj h.2),
      if_pos ⟨rfl, rfl⟩]

private lemma central_from_comm_diagI_pairV {N : ℕ} (hN : 1 ≤ N) (U : UGroup N)
    (hdiag : ∀ i : Fin N, U * diagI i = diagI i * U)
    (hpair : ∀ (j : Fin N) (hj : j ≠ ⟨0, hN⟩), U * pairV hN j hj = pairV hN j hj * U) :
    ∃ z : ℂ, z * star z = 1 ∧ (U : Matrix (Fin N) (Fin N) ℂ) = z • 1 := by
  let z0 : Fin N := ⟨0, hN⟩
  have h0_off : ∀ a b : Fin N, a ≠ b → (U : Matrix (Fin N) (Fin N) ℂ) a b = 0 := by
    intro a b hab
    have hcom := congrArg (fun X : UGroup N => (X : Matrix (Fin N) (Fin N) ℂ) a b) (hdiag b)
    change ∑ k : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) a k *
        (diagI b : Matrix (Fin N) (Fin N) ℂ) k b =
      ∑ k : Fin N, (diagI b : Matrix (Fin N) (Fin N) ℂ) a k *
        (U : Matrix (Fin N) (Fin N) ℂ) k b at hcom
    simp only [diagI, Matrix.diagonal_apply] at hcom
    rw [Finset.sum_eq_single b _ (fun hb => False.elim (hb (Finset.mem_univ b)))] at hcom
    · rw [Finset.sum_eq_single a _ (fun ha => False.elim (ha (Finset.mem_univ a)))] at hcom
      · simp only [↓reduceIte, hab] at hcom
        have hI : Complex.I - 1 ≠ 0 := by
          intro h
          have him := congrArg Complex.im h
          simp at him
        have hsub : (U : Matrix (Fin N) (Fin N) ℂ) a b * (Complex.I - 1) = 0 := by
          linear_combination hcom
        exact (mul_eq_zero.mp hsub).resolve_right hI
      · intro k _ hka
        simp [Ne.symm hka]
    · intro k _ hkb
      simp [hkb]
  have hdiag_eq : ∀ j : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) j j =
      (U : Matrix (Fin N) (Fin N) ℂ) z0 z0 := by
    intro j
    by_cases hj : j = z0
    · rw [hj]
    · have hcom := congrArg (fun X : UGroup N => (X : Matrix (Fin N) (Fin N) ℂ) z0 j)
        (hpair j hj)
      change ∑ k : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) z0 k *
          (pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) k j =
        ∑ k : Fin N, (pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) z0 k *
          (U : Matrix (Fin N) (Fin N) ℂ) k j at hcom
      rw [Finset.sum_eq_single z0 _ (fun h => False.elim (h (Finset.mem_univ z0)))] at hcom
      · rw [Finset.sum_eq_single j _ (fun h => False.elim (h (Finset.mem_univ j)))] at hcom
        · have hv0j : (pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) z0 j =
              Complex.I / (Real.sqrt 2 : ℂ) := pairV_entry_0j hN j hj
          rw [hv0j] at hcom
          have hne : Complex.I / (Real.sqrt 2 : ℂ) ≠ 0 := by
            rw [div_ne_zero_iff]
            exact ⟨Complex.I_ne_zero, by norm_cast; exact Real.sqrt_ne_zero'.mpr (by norm_num)⟩
          rw [mul_comm ((U : Matrix (Fin N) (Fin N) ℂ) z0 z0) _] at hcom
          exact mul_left_cancel₀ hne hcom.symm
        · intro k _ hkj
          rw [h0_off k j hkj, mul_zero]
      · intro k _ hk0
        rw [h0_off z0 k (Ne.symm hk0), zero_mul]
  have hUeq : (U : Matrix (Fin N) (Fin N) ℂ) = (U : Matrix (Fin N) (Fin N) ℂ) z0 z0 • 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.one_apply_eq, hdiag_eq a]
    · simp [Matrix.one_apply_ne hab, h0_off a b hab]
  exact ⟨(U : Matrix (Fin N) (Fin N) ℂ) z0 z0, UGroup_entry_mul_star hN U ⟨_, hUeq⟩, hUeq⟩

private lemma mem_center_UGroup_iff {N : ℕ} (hN : 1 ≤ N) (U : UGroup N) :
    U ∈ Subgroup.center (UGroup N) ↔
      ∃ z : ℂ, z * star z = 1 ∧ (U : Matrix (Fin N) (Fin N) ℂ) = z • 1 := by
  constructor
  · intro hU
    rw [Subgroup.mem_center_iff] at hU
    exact central_from_comm_diagI_pairV hN U (fun i => (hU (diagI i)).symm)
      (fun j hj => (hU (pairV hN j hj)).symm)
  · rintro ⟨z, _, hz⟩
    rw [Subgroup.mem_center_iff]
    intro V
    apply Subtype.ext
    change (V : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) =
      (U : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)
    rw [hz, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private noncomputable def centerUGroupEquivU1 (N : ℕ) (hN : 1 ≤ N) :
    Subgroup.center (UGroup N) ≃* UGroup 1 where
  toFun U :=
    ⟨((U : UGroup N) : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ • 1, by
      have hmem := (mem_center_UGroup_iff hN U.1).mp U.2
      rcases hmem with ⟨z, hz, hUeq⟩
      have hz' : ((U : UGroup N) : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z := by
        simp [hUeq]
      rw [hz']
      exact scalar_mem_UGroup hz⟩
  invFun W :=
    ⟨⟨(W : Matrix (Fin 1) (Fin 1) ℂ) 0 0 • 1,
      scalar_mem_UGroup (UGroup_entry_mul_star le_rfl W ⟨(W : Matrix (Fin 1) (Fin 1) ℂ) 0 0, by
        ext a b
        have ha : a = 0 := Fin.eq_zero a
        have hb : b = 0 := Fin.eq_zero b
        subst ha hb
        simp⟩)⟩,
     (mem_center_UGroup_iff hN _).mpr
      ⟨(W : Matrix (Fin 1) (Fin 1) ℂ) 0 0,
       UGroup_entry_mul_star le_rfl W ⟨(W : Matrix (Fin 1) (Fin 1) ℂ) 0 0, by
         ext a b
         have ha : a = 0 := Fin.eq_zero a
         have hb : b = 0 := Fin.eq_zero b
         subst ha hb
         simp⟩, rfl⟩⟩
  left_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    rcases (mem_center_UGroup_iff hN U.1).mp U.2 with ⟨z, _, hUeq⟩
    change (((U.1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 •
      (1 : Matrix (Fin N) (Fin N) ℂ)) = (U.1 : Matrix (Fin N) (Fin N) ℂ)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have h0 : ((U : UGroup N) : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z := by
      simp [hUeq]
    rw [h0, ← hUeq]
  right_inv W := by
    apply Subtype.ext
    ext a b
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    subst ha hb
    simp [Matrix.smul_apply, Matrix.one_apply_eq]
  map_mul' U V := by
    apply Subtype.ext
    rcases (mem_center_UGroup_iff hN U.1).mp U.2 with ⟨z₁, _, hU⟩
    rcases (mem_center_UGroup_iff hN V.1).mp V.2 with ⟨z₂, _, hV⟩
    have hUV : ((U * V : Subgroup.center (UGroup N)) : Matrix (Fin N) (Fin N) ℂ) = (z₁ * z₂) • 1 := by
      change (U.1 : Matrix (Fin N) (Fin N) ℂ) * (V.1 : Matrix (Fin N) (Fin N) ℂ) = _
      rw [hU, hV, smul_mul_smul_comm, mul_one]
    have h1 : (U.1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z₁ := by simp [hU]
    have h2 : (V.1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z₂ := by simp [hV]
    have h12 : ((U * V : Subgroup.center (UGroup N)).1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ =
        z₁ * z₂ := by
      rw [hUV]; simp
    change (((U * V : Subgroup.center (UGroup N)) : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      ((U.1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
      ((V.1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    rw [h1, h2, h12, smul_mul_smul_comm, mul_one]

private lemma inn_U1_eq_bot : InnGroup (UGroup 1) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rcases hφ with ⟨U, rfl⟩
  rw [Subgroup.mem_bot, conj_eq_one_iff, mem_center_UGroup_iff le_rfl]
  refine ⟨(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0, ?_, ?_⟩
  · exact UGroup_entry_mul_star le_rfl U ⟨(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0, by
      ext a b
      have ha : a = 0 := Fin.eq_zero a
      have hb : b = 0 := Fin.eq_zero b
      subst ha hb
      simp⟩
  · ext a b
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    subst ha hb
    simp

/-! ## Part 3: Complex Conjugation is an Order-2 Outer Automorphism of U(N) -/

private lemma uConj_sq (N : ℕ) : uConj N ^ 2 = 1 := by
  rw [sq]
  ext U i j
  simp [uConj]

private lemma uConj_not_mem_inn (N : ℕ) (hN : 1 ≤ N) :
    uConj N ∉ InnGroup (UGroup N) := by
  rintro ⟨P, hP⟩
  let Z : UGroup N := ⟨Complex.I • 1, scalar_mem_UGroup (by simp)⟩
  have hZ_center : Z ∈ Subgroup.center (UGroup N) :=
    (mem_center_UGroup_iff hN Z).mpr ⟨Complex.I, by simp, rfl⟩
  have h1 : (MulAut.conj P) Z = Z := by
    rw [MulAut.conj_apply, ← hZ_center.comm P, mul_inv_cancel_right]
  have h2 : (uConj N) Z = Z := by
    rw [← hP]
    exact h1
  have h0 := congrArg (fun X : UGroup N => (X : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) h2
  change ((uConj N Z : UGroup N) : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ =
    (Z : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ at h0
  simp only [uConj, Z, MulEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.conj_I] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.neg_im, Complex.I_im] at him
  norm_num at him

private lemma uConj_ne_one (N : ℕ) (hN : 1 ≤ N) : uConj N ≠ 1 :=
  fun h => uConj_not_mem_inn N hN (h ▸ (InnGroup (UGroup N)).one_mem)

private lemma part3 :
    ∀ N : ℕ, 1 ≤ N →
      uConj N ≠ 1 ∧
      uConj N ^ 2 = 1 ∧
      uConj N ∉ InnGroup (UGroup N) ∧
      (QuotientGroup.mk (uConj N) : OutGroup (UGroup N)) ≠ 1 ∧
      (QuotientGroup.mk (uConj N) : OutGroup (UGroup N)) ^ 2 = 1 := by
  intro N hN
  have hne : uConj N ≠ 1 := uConj_ne_one N hN
  have hsq : uConj N ^ 2 = 1 := uConj_sq N
  have hnot : uConj N ∉ InnGroup (UGroup N) := uConj_not_mem_inn N hN
  have hq_ne : (QuotientGroup.mk (uConj N) : OutGroup (UGroup N)) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact hnot
  have hq_sq : (QuotientGroup.mk (uConj N) : OutGroup (UGroup N)) ^ 2 = 1 := by
    change (QuotientGroup.mk' (InnGroup (UGroup N))) (uConj N) ^ 2 = 1
    rw [← map_pow, hsq, map_one]
  exact ⟨hne, hsq, hnot, hq_ne, hq_sq⟩

/-! ## Part 4: Structure of Z_k and U(N)/Z_k -/

private lemma zkSubgroup_le_center (N k : ℕ) (hN : 1 ≤ N) :
    zkSubgroup N k ≤ Subgroup.center (UGroup N) := by
  intro U hU
  rcases hU with ⟨ζ, _, hUeq⟩
  rw [mem_center_UGroup_iff hN]
  have h0 := UGroup_entry_mul_star hN U ⟨ζ, hUeq⟩
  have hζ0 : (U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = ζ := by simp [hUeq]
  rw [hζ0] at h0
  exact ⟨ζ, h0, hUeq⟩

private lemma norm_eq_one_of_pow_eq_one {ζ : ℂ} {k : ℕ} (hk : 1 ≤ k) (hζ : ζ ^ k = 1) :
    ‖ζ‖ = 1 := by
  have hk0 : k ≠ 0 := by omega
  have hpow : ‖ζ‖ ^ k = 1 := by rw [← norm_pow, hζ, norm_one]
  have hnn : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖ζ‖ ^ k < 1 := pow_lt_one₀ hnn hlt hk0
    linarith
  · have : 1 < ‖ζ‖ ^ k := one_lt_pow₀ hgt hk0
    linarith

private lemma exists_int_two_pi_of_exp_mul_I_eq_one {θ : ℝ}
    (h : Complex.exp ((θ : ℂ) * Complex.I) = 1) :
    ∃ n : ℤ, θ = 2 * Real.pi * (n : ℝ) := by
  have hcos : Real.cos θ = 1 := by
    have hre := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re] at hre
    simpa using hre
  rcases (Real.cos_eq_one_iff θ).mp hcos with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  linarith [hn]

private lemma exp_arg_of_pow_eq_one {ζ : ℂ} {k : ℕ} (hk : 1 ≤ k) (hζ : ζ ^ k = 1) :
    ∃ m : Fin k, ζ = Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / (k : ℝ))) := by
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hk hζ
  have hrep : ζ = Complex.exp ((ζ.arg : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hexp1 : Complex.exp (((((k : ℝ) * ζ.arg : ℝ) : ℂ)) * Complex.I) = 1 := by
    have harg : ((((k : ℝ) * ζ.arg : ℝ) : ℂ)) * Complex.I =
        (k : ℂ) * ((ζ.arg : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_nat_mul, ← hrep, hζ]
  rcases exists_int_two_pi_of_exp_mul_I_eq_one hexp1 with ⟨n, hn⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have harg : ζ.arg = 2 * Real.pi * (n : ℝ) / (k : ℝ) := by
    field_simp [ne_of_gt hkpos]
    linarith
  let r : ℤ := n % (k : ℤ)
  let q : ℤ := n / (k : ℤ)
  have hdiv : n = (k : ℤ) * q + r := (Int.mul_ediv_add_emod n (k : ℤ)).symm
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg n (by exact_mod_cast (by omega : k ≠ 0))
  have hr_lt : r < (k : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hk)
  let m : Fin k := ⟨r.toNat, by omega⟩
  have hm_int : (m : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  refine ⟨m, ?_⟩
  rw [hrep, harg]
  have hn_real : (n : ℝ) = (k : ℝ) * (q : ℝ) + (m : ℝ) := by
    have h1 : (n : ℝ) = ((k : ℤ) * q + r : ℤ) := by exact_mod_cast hdiv
    push_cast at h1
    have h2 : (r : ℝ) = (m : ℝ) := by exact_mod_cast hm_int.symm
    linarith
  have hdiff : ((2 * Real.pi * (n : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I =
      Complex.I * (2 * Real.pi * (m : ℝ) / (k : ℝ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hn_real]
    push_cast
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hkC]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma card_zkSubgroup (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Nat.card (zkSubgroup N k) = k := by
  let f : Fin k → zkSubgroup N k := fun m =>
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / (k : ℝ)))
    have hζ_pow : ζ ^ k = 1 := by
      change (Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / (k : ℝ)))) ^ k = 1
      rw [← Complex.exp_nat_mul]
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have harg : (k : ℂ) * (Complex.I * (2 * Real.pi * (m : ℝ) / (k : ℝ))) =
          ((m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        change (k : ℂ) * (Complex.I * (2 * Real.pi * ((m : ℕ) : ℂ) / (k : ℂ))) =
          ((m : ℕ) : ℂ) * (2 * Real.pi * Complex.I)
        field_simp [hkC]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I m
    have hζ_norm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hk hζ_pow
    have hζ_star : ζ * star ζ = 1 := star_mul_eq_one_of_norm hζ_norm
    ⟨⟨ζ • 1, scalar_mem_UGroup hζ_star⟩, ⟨ζ, hζ_pow, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have h0 := congrArg (fun x : zkSubgroup N k =>
        ((x : UGroup N) : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) hab
      simp only [f, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
      have hdiv : Complex.exp (((2 * Real.pi * ((a : ℝ) - (b : ℝ)) / (k : ℝ) : ℝ) : ℂ) *
          Complex.I) = 1 := by
        have hsub : (((2 * Real.pi * ((a : ℝ) - (b : ℝ)) / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
            Complex.I * (2 * Real.pi * (a : ℝ) / (k : ℝ)) -
            Complex.I * (2 * Real.pi * (b : ℝ) / (k : ℝ)) := by
          push_cast
          ring
        rw [hsub, Complex.exp_sub, h0, div_self (Complex.exp_ne_zero _)]
      rcases exists_int_two_pi_of_exp_mul_I_eq_one hdiv with ⟨q, hq⟩
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
      have h1 : ((a : ℝ) - (b : ℝ)) / (k : ℝ) = (q : ℝ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi) * (((a : ℝ) - (b : ℝ)) / (k : ℝ))
            = 2 * Real.pi * ((a : ℝ) - (b : ℝ)) / (k : ℝ) := by ring
          _ = 2 * Real.pi * (q : ℝ) := hq
      have h2 : (a : ℝ) - (b : ℝ) = (q : ℝ) * (k : ℝ) := by
        field_simp [ne_of_gt hkpos] at h1
        linarith
      have h2z : (a : ℤ) - (b : ℤ) = q * (k : ℤ) := by exact_mod_cast h2
      have hq0 : q = 0 := by
        by_contra hqne
        rcases lt_or_gt_of_ne hqne with hql | hqg
        · have : q ≤ -1 := by omega
          have : q * (k : ℤ) ≤ -(k : ℤ) := by nlinarith
          omega
        · have : 1 ≤ q := by omega
          have : (k : ℤ) ≤ q * (k : ℤ) := by nlinarith
          omega
      rw [hq0, zero_mul] at h2z
      ext
      omega
    · rintro ⟨U, ⟨ζ, hζ, hUeq⟩⟩
      rcases exp_arg_of_pow_eq_one hk hζ with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / (k : ℝ))) •
          (1 : Matrix (Fin N) (Fin N) ℂ) = (U : Matrix (Fin N) (Fin N) ℂ)
      rw [← hm, ← hUeq]
  have heq := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [← heq, Nat.card_fin]

private lemma zkSubgroup_det_eq_one (N k : ℕ) (hdvd : k ∣ N) :
    ∀ U ∈ zkSubgroup N k, (U : Matrix (Fin N) (Fin N) ℂ).det = 1 := by
  rintro U ⟨ζ, hζ, hUeq⟩
  rw [hUeq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  rcases hdvd with ⟨q, rfl⟩
  rw [pow_mul, hζ, one_pow]

private lemma mem_center_UModZk_iff {N k : ℕ} (hN : 1 ≤ N) (_hk : 1 ≤ k) (U : UGroup N) :
    (QuotientGroup.mk U : UModZk N k) ∈ Subgroup.center (UModZk N k) ↔
      U ∈ Subgroup.center (UGroup N) := by
  constructor
  · intro hU
    rw [Subgroup.mem_center_iff] at hU
    have hcomm_tr : ∀ V : UGroup N, (V : Matrix (Fin N) (Fin N) ℂ).trace ≠ 0 →
        U * V = V * U := by
      intro V hVtr
      have hq : U * V * U⁻¹ * V⁻¹ ∈ zkSubgroup N k := by
        have hv := hU (QuotientGroup.mk V)
        change QuotientGroup.mk (V * U) = QuotientGroup.mk (U * V) at hv
        rw [← QuotientGroup.eq_one_iff]
        have hmul := congrArg (fun x : UModZk N k => x * QuotientGroup.mk (U⁻¹ * V⁻¹)) hv
        change QuotientGroup.mk ((V * U) * (U⁻¹ * V⁻¹)) =
          QuotientGroup.mk ((U * V) * (U⁻¹ * V⁻¹)) at hmul
        have h1 : (V * U) * (U⁻¹ * V⁻¹) = 1 := by group
        rw [h1] at hmul
        have h2 : (U * V) * (U⁻¹ * V⁻¹) = U * V * U⁻¹ * V⁻¹ := by group
        rw [h2] at hmul
        exact hmul.symm
      rcases hq with ⟨ζ, _, hζeq⟩
      have hmul : (U : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) *
          (U⁻¹ : UGroup N).1 = ζ • (V : Matrix (Fin N) (Fin N) ℂ) := by
        have h1 : ((U * V * U⁻¹ * V⁻¹ : UGroup N) : Matrix (Fin N) (Fin N) ℂ) *
            (V : Matrix (Fin N) (Fin N) ℂ) =
          (U : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) *
            (U⁻¹ : UGroup N).1 := by
          change ((U * V * U⁻¹ * V⁻¹ * V : UGroup N) : Matrix (Fin N) (Fin N) ℂ) = _
          have hg : U * V * U⁻¹ * V⁻¹ * V = U * V * U⁻¹ := by group
          rw [hg]
          rfl
        rw [← h1, hζeq, Matrix.smul_mul, Matrix.one_mul]
      have htr := congrArg Matrix.trace hmul
      have hinv : (U⁻¹ : UGroup N).1 * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
        change ((U⁻¹ * U : UGroup N) : Matrix (Fin N) (Fin N) ℂ) = 1
        rw [inv_mul_cancel]
        rfl
      have htrL : ((U : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) *
          (U⁻¹ : UGroup N).1).trace = (V : Matrix (Fin N) (Fin N) ℂ).trace := by
        rw [Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
      rw [htrL, Matrix.trace_smul, smul_eq_mul] at htr
      have hζ1 : ζ = 1 := by
        have hsub : (1 - ζ) * (V : Matrix (Fin N) (Fin N) ℂ).trace = 0 := by
          linear_combination htr
        have h1z : 1 - ζ = 0 := (mul_eq_zero.mp hsub).resolve_right hVtr
        exact (sub_eq_zero.mp h1z).symm
      rw [hζ1, one_smul] at hmul
      apply Subtype.ext
      change (U : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) =
        (V : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)
      have hmul2 := congrArg (fun M => M * (U : Matrix (Fin N) (Fin N) ℂ)) hmul
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv, Matrix.mul_one] at hmul2
      exact hmul2
    have hdiag : ∀ i : Fin N, U * diagI i = diagI i * U := by
      intro i
      apply hcomm_tr (diagI i)
      intro htr0
      have him : ((diagI i : Matrix (Fin N) (Fin N) ℂ).trace).im = 0 := by rw [htr0]; rfl
      have hsum : ((diagI i : Matrix (Fin N) (Fin N) ℂ).trace).im = 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, diagI, Matrix.diagonal_apply_eq,
          Complex.im_sum]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      linarith
    have hpair : ∀ (j : Fin N) (hj : j ≠ ⟨0, hN⟩), U * pairV hN j hj = pairV hN j hj * U := by
      intro j hj
      apply hcomm_tr (pairV hN j hj)
      intro htr0
      have hre : (pairV hN j hj : Matrix (Fin N) (Fin N) ℂ).trace.re = 0 := by rw [htr0]; rfl
      have hsum : (pairV hN j hj : Matrix (Fin N) (Fin N) ℂ).trace.re =
          ∑ k : Fin N, ((pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) k k).re := by
        simp [Matrix.trace, Complex.re_sum]
      rw [hre] at hsum
      have hnonneg : ∀ k : Fin N, 0 ≤ ((pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) k k).re := by
        intro k
        by_cases hk0 : k = ⟨0, hN⟩
        · rw [hk0, pairV_entry_00]; norm_num; positivity
        · by_cases hkj : k = j
          · rw [hkj, pairV_entry_jj]; norm_num; positivity
          · dsimp [pairV]
            rw [if_neg (fun h => hk0 h.1), if_neg (fun h => hk0 h.1),
                if_neg (fun h => hkj h.1), if_neg (fun h => hkj h.1), if_pos rfl]
            norm_num
      have h0pos : 0 < ((pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩).re := by
        rw [pairV_entry_00]; norm_num
      have hsum_pos : 0 < ∑ k : Fin N, ((pairV hN j hj : Matrix (Fin N) (Fin N) ℂ) k k).re :=
        Finset.sum_pos' (fun k _ => hnonneg k) ⟨⟨0, hN⟩, Finset.mem_univ _, h0pos⟩
      linarith
    rcases central_from_comm_diagI_pairV hN U hdiag hpair with ⟨z, hz, hUeq⟩
    exact (mem_center_UGroup_iff hN U).mpr ⟨z, hz, hUeq⟩
  · intro hU
    rw [Subgroup.mem_center_iff] at hU ⊢
    intro x
    refine QuotientGroup.induction_on x fun V => ?_
    change QuotientGroup.mk (V * U) = QuotientGroup.mk (U * V)
    rw [hU V]

private noncomputable def centerUModZkEquivU1 (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Subgroup.center (UModZk N k) ≃* UGroup 1 := by
  have hk0 : k ≠ 0 := by omega
  let toU1 : Subgroup.center (UModZk N k) → UGroup 1 := fun x =>
    let U : UGroup N := Quotient.out x.1
    let z : ℂ := (U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩
    have hUcenter : U ∈ Subgroup.center (UGroup N) := by
      have hx : (QuotientGroup.mk U : UModZk N k) = x.1 := QuotientGroup.out_eq' x.1
      rw [← mem_center_UModZk_iff hN hk U, hx]
      exact x.2
    have hz_mem : z * star z = 1 := by
      rcases (mem_center_UGroup_iff hN U).mp hUcenter with ⟨w, hw, hUw⟩
      have h0 : z = w := by simp [z, hUw]
      rwa [h0]
    have hzk : (z ^ k) * star (z ^ k) = 1 := by
      rw [star_pow, ← mul_pow, hz_mem, one_pow]
    ⟨(z ^ k) • 1, scalar_mem_UGroup hzk⟩
  let ofU1 : UGroup 1 → Subgroup.center (UModZk N k) := fun W =>
    let w : ℂ := (W : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    let z : ℂ := Complex.exp (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ))
    have hznorm : ‖z‖ = 1 := by
      change ‖Complex.exp (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ))‖ = 1
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    have hzstar : z * star z = 1 := star_mul_eq_one_of_norm hznorm
    let U : UGroup N := ⟨z • 1, scalar_mem_UGroup hzstar⟩
    ⟨QuotientGroup.mk U, (mem_center_UModZk_iff hN hk U).mpr
      ((mem_center_UGroup_iff hN U).mpr ⟨z, hzstar, rfl⟩)⟩
  refine
    { toFun := toU1
      invFun := ofU1
      left_inv := fun x => by
        rcases x with ⟨q, hq⟩
        refine QuotientGroup.induction_on q (fun U hU => ?_) hq
        apply Subtype.ext
        change QuotientGroup.mk _ = QuotientGroup.mk U
        rw [QuotientGroup.eq]
        have hUcenter : U ∈ Subgroup.center (UGroup N) :=
          (mem_center_UModZk_iff hN hk U).mp hU
        rcases (mem_center_UGroup_iff hN U).mp hUcenter with ⟨z0, hz0, hU0⟩
        let qU : UModZk N k := QuotientGroup.mk U
        let outU : UGroup N := Quotient.out qU
        have hOut : outU ∈ Subgroup.center (UGroup N) := by
          rw [← mem_center_UModZk_iff hN hk, QuotientGroup.out_eq']
          exact hU
        rcases (mem_center_UGroup_iff hN outU).mp hOut with ⟨z1, hz1, hU1⟩
        have hq_eq : (QuotientGroup.mk outU : UModZk N k) = qU := QuotientGroup.out_eq' qU
        rw [QuotientGroup.eq] at hq_eq
        rcases hq_eq with ⟨ζ, hζ, hζeq⟩
        have h0_entry : z1⁻¹ * z0 = ζ := by
          have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M ⟨0, hN⟩ ⟨0, hN⟩) hζeq
          have hinv : (outU⁻¹ : UGroup N).1 = z1⁻¹ • 1 := by
            have hne : z1 ≠ 0 := fun h => by rw [h, zero_mul] at hz1; norm_num at hz1
            have hstar : star z1 = z1⁻¹ := mul_left_cancel₀ hne (by rw [hz1, mul_inv_cancel₀ hne])
            change star (outU : Matrix (Fin N) (Fin N) ℂ) = z1⁻¹ • 1
            rw [hU1, star_smul, star_one, hstar]
          change ((outU⁻¹ : UGroup N).1 * (U : Matrix (Fin N) (Fin N) ℂ)) ⟨0, hN⟩ ⟨0, hN⟩ = _ at h0
          rw [hinv, hU0, smul_mul_smul_comm, mul_one] at h0
          simpa using h0
        have hz1k : z1 ^ k = z0 ^ k := by
          have hpow := congrArg (fun c : ℂ => c ^ k) h0_entry
          rw [mul_pow, inv_pow, hζ] at hpow
          have hz1_ne : z1 ≠ 0 := fun h => by rw [h, zero_mul] at hz1; norm_num at hz1
          have hz1k_ne : z1 ^ k ≠ 0 := pow_ne_zero k hz1_ne
          exact (inv_mul_eq_one₀ hz1k_ne).mp hpow
        let w : ℂ := ((toU1 ⟨qU, hU⟩ : UGroup 1) : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        have hw_eq : w = z1 ^ k := by
          simp only [w, toU1, qU, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          have h1 : (outU : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z1 := by simp [hU1]
          change (outU : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ ^ k = z1 ^ k
          rw [h1]
        let z2 : ℂ := Complex.exp (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ))
        have hnorm2 : ‖z2‖ = 1 := by
          change ‖Complex.exp (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ))‖ = 1
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I _
        have hz2star : z2 * star z2 = 1 := star_mul_eq_one_of_norm hnorm2
        let U2 : UGroup N := ⟨z2 • 1, scalar_mem_UGroup hz2star⟩
        have hz2k : z2 ^ k = z0 ^ k := by
          change Complex.exp (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ)) ^ k = z0 ^ k
          rw [← Complex.exp_nat_mul]
          have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
          have harg : (k : ℂ) * (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ)) =
              (w.arg : ℂ) * Complex.I := by
            push_cast
            field_simp [hkC]
          rw [harg]
          have hwnorm : ‖w‖ = 1 := by
            rw [hw_eq, norm_pow]
            have hnorm1 : ‖z1‖ = 1 := by
              have h1 := Complex.mul_conj z1
              rw [← Complex.star_def, hz1, Complex.normSq_eq_norm_sq] at h1
              have hsq : ‖z1‖ ^ 2 = 1 := by exact_mod_cast h1.symm
              nlinarith [norm_nonneg z1]
            rw [hnorm1, one_pow]
          have hrep := Complex.norm_mul_exp_arg_mul_I w
          rw [hwnorm, Complex.ofReal_one, one_mul] at hrep
          rw [hrep, hw_eq, hz1k]
        refine ⟨z2⁻¹ * z0, by rw [mul_pow, inv_pow, hz2k, inv_mul_cancel₀ (hz2k ▸ pow_ne_zero k (Complex.exp_ne_zero _))], ?_⟩
        have hinv2 : (U2⁻¹ : UGroup N).1 = z2⁻¹ • 1 := by
          have hne2 : z2 ≠ 0 := Complex.exp_ne_zero _
          have hstar2 : star z2 = z2⁻¹ := mul_left_cancel₀ hne2 (by rw [hz2star, mul_inv_cancel₀ hne2])
          change star (U2 : Matrix (Fin N) (Fin N) ℂ) = z2⁻¹ • 1
          simp only [U2, star_smul, star_one, hstar2]
        change (U2⁻¹ : UGroup N).1 * (U : Matrix (Fin N) (Fin N) ℂ) = _
        rw [hinv2, hU0, smul_mul_smul_comm, mul_one]
      right_inv := fun W => by
        apply Subtype.ext
        ext a b
        have ha : a = 0 := Fin.eq_zero a
        have hb : b = 0 := Fin.eq_zero b
        subst ha hb
        let w : ℂ := (W : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        let z : ℂ := Complex.exp (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ))
        have hznorm : ‖z‖ = 1 := by
          change ‖Complex.exp (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ))‖ = 1
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I _
        have hzstar : z * star z = 1 := star_mul_eq_one_of_norm hznorm
        let U : UGroup N := ⟨z • 1, scalar_mem_UGroup hzstar⟩
        let qU : UModZk N k := QuotientGroup.mk U
        let outU : UGroup N := Quotient.out qU
        have hq_eq : (QuotientGroup.mk outU : UModZk N k) = qU := QuotientGroup.out_eq' qU
        rw [QuotientGroup.eq] at hq_eq
        rcases hq_eq with ⟨ζ, hζ, hζeq⟩
        have hOut : outU ∈ Subgroup.center (UGroup N) := by
          rw [← mem_center_UModZk_iff hN hk, QuotientGroup.out_eq']
          exact (mem_center_UModZk_iff hN hk U).mpr ((mem_center_UGroup_iff hN U).mpr ⟨z, hzstar, rfl⟩)
        rcases (mem_center_UGroup_iff hN outU).mp hOut with ⟨z1, hz1, hU1⟩
        have hinv : (outU⁻¹ : UGroup N).1 = z1⁻¹ • 1 := by
          have hne1 : z1 ≠ 0 := fun h => by rw [h, zero_mul] at hz1; norm_num at hz1
          have hstar1 : star z1 = z1⁻¹ := mul_left_cancel₀ hne1 (by rw [hz1, mul_inv_cancel₀ hne1])
          change star (outU : Matrix (Fin N) (Fin N) ℂ) = z1⁻¹ • 1
          rw [hU1, star_smul, star_one, hstar1]
        have h0_entry : z1⁻¹ * z = ζ := by
          have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M ⟨0, hN⟩ ⟨0, hN⟩) hζeq
          change ((outU⁻¹ : UGroup N).1 * (U : Matrix (Fin N) (Fin N) ℂ)) ⟨0, hN⟩ ⟨0, hN⟩ = _ at h0
          rw [hinv] at h0
          change (z1⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) * (z • 1)) ⟨0, hN⟩ ⟨0, hN⟩ = _ at h0
          rw [smul_mul_smul_comm, mul_one] at h0
          simpa using h0
        have hz1k : z1 ^ k = z ^ k := by
          have hpow := congrArg (fun c : ℂ => c ^ k) h0_entry
          rw [mul_pow, inv_pow, hζ] at hpow
          have hz1_ne : z1 ≠ 0 := fun h => by rw [h, zero_mul] at hz1; norm_num at hz1
          have hz1k_ne : z1 ^ k ≠ 0 := pow_ne_zero k hz1_ne
          exact (inv_mul_eq_one₀ hz1k_ne).mp hpow
        have hzk : z ^ k = w := by
          change Complex.exp (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ)) ^ k = w
          rw [← Complex.exp_nat_mul]
          have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
          have harg : (k : ℂ) * (Complex.I * ((w.arg / (k : ℝ) : ℝ) : ℂ)) =
              (w.arg : ℂ) * Complex.I := by
            push_cast
            field_simp [hkC]
          rw [harg]
          have hwstar : w * star w = 1 :=
            UGroup_entry_mul_star le_rfl W ⟨w, by
              ext c d
              have hc : c = 0 := Fin.eq_zero c
              have hd : d = 0 := Fin.eq_zero d
              subst hc hd
              simp [w]⟩
          have hwnorm : ‖w‖ = 1 := by
            have h1 := Complex.mul_conj w
            rw [← Complex.star_def, hwstar, Complex.normSq_eq_norm_sq] at h1
            have hsq : ‖w‖ ^ 2 = 1 := by exact_mod_cast h1.symm
            nlinarith [norm_nonneg w]
          have hrep := Complex.norm_mul_exp_arg_mul_I w
          rw [hwnorm, Complex.ofReal_one, one_mul] at hrep
          exact hrep
        have hz1_entry : (outU : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z1 := by simp [hU1]
        change (((outU : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) ^ k •
            (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = w
        rw [hz1_entry, hz1k, hzk]
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        let U1 : UGroup N := Quotient.out x.1
        let U2 : UGroup N := Quotient.out y.1
        let U12 : UGroup N := Quotient.out (x.1 * y.1)
        have hU1c : U1 ∈ Subgroup.center (UGroup N) := by
          rw [← mem_center_UModZk_iff hN hk, QuotientGroup.out_eq']; exact x.2
        have hU2c : U2 ∈ Subgroup.center (UGroup N) := by
          rw [← mem_center_UModZk_iff hN hk, QuotientGroup.out_eq']; exact y.2
        have hU12c : U12 ∈ Subgroup.center (UGroup N) := by
          rw [← mem_center_UModZk_iff hN hk, QuotientGroup.out_eq']; exact (x * y).2
        rcases (mem_center_UGroup_iff hN U1).mp hU1c with ⟨z1, hz1, h1⟩
        rcases (mem_center_UGroup_iff hN U2).mp hU2c with ⟨z2, hz2, h2⟩
        rcases (mem_center_UGroup_iff hN U12).mp hU12c with ⟨z12, hz12, h12⟩
        have hq : (QuotientGroup.mk U12 : UModZk N k) = QuotientGroup.mk (U1 * U2) := by
          change (QuotientGroup.mk U12 : UModZk N k) =
            (QuotientGroup.mk U1 : UModZk N k) * (QuotientGroup.mk U2 : UModZk N k)
          rw [QuotientGroup.out_eq', QuotientGroup.out_eq', QuotientGroup.out_eq']
        rw [QuotientGroup.eq] at hq
        rcases hq with ⟨ζ, hζ, hζeq⟩
        have hinv12 : (U12⁻¹ : UGroup N).1 = z12⁻¹ • 1 := by
          have hne : z12 ≠ 0 := fun h => by rw [h, zero_mul] at hz12; norm_num at hz12
          have hstar : star z12 = z12⁻¹ := mul_left_cancel₀ hne (by rw [hz12, mul_inv_cancel₀ hne])
          change star (U12 : Matrix (Fin N) (Fin N) ℂ) = z12⁻¹ • 1
          rw [h12, star_smul, star_one, hstar]
        have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M ⟨0, hN⟩ ⟨0, hN⟩) hζeq
        change ((U12⁻¹ : UGroup N).1 *
            ((U1 : Matrix (Fin N) (Fin N) ℂ) * (U2 : Matrix (Fin N) (Fin N) ℂ))) ⟨0, hN⟩ ⟨0, hN⟩ =
          _ at h0
        rw [hinv12, h1, h2, smul_mul_smul_comm, mul_one, smul_mul_smul_comm, mul_one] at h0
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
        have hz12k : z12 ^ k = z1 ^ k * z2 ^ k := by
          have hpow := congrArg (fun c : ℂ => c ^ k) h0
          rw [mul_pow, inv_pow, hζ, mul_pow] at hpow
          have hz12_ne : z12 ≠ 0 := fun h => by rw [h, zero_mul] at hz12; norm_num at hz12
          have hne : z12 ^ k ≠ 0 := pow_ne_zero k hz12_ne
          exact (inv_mul_eq_one₀ hne).mp hpow
        change (((U12 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) ^ k •
            (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
          (((U1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) ^ k •
            (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          (((U2 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) ^ k •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))
        have e1 : (U1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z1 := by simp [h1]
        have e2 : (U2 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z2 := by simp [h2]
        have e12 : (U12 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩ = z12 := by simp [h12]
        rw [e1, e2, e12, hz12k, smul_mul_smul_comm, mul_one] }

private noncomputable def innUModZkEquivInnU (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    InnGroup (UModZk N k) ≃* InnGroup (UGroup N) := by
  have hmap : Subgroup.map (QuotientGroup.mk' (zkSubgroup N k)) (Subgroup.center (UGroup N)) =
      Subgroup.center (UModZk N k) := by
    ext x
    refine QuotientGroup.induction_on x fun U => ?_
    change QuotientGroup.mk U ∈ Subgroup.map (QuotientGroup.mk' (zkSubgroup N k))
        (Subgroup.center (UGroup N)) ↔
      (QuotientGroup.mk U : UModZk N k) ∈ Subgroup.center (UModZk N k)
    rw [mem_center_UModZk_iff hN hk U]
    constructor
    · rintro ⟨V, hVc, hVU⟩
      have hq : QuotientGroup.mk V = (QuotientGroup.mk U : UModZk N k) := hVU
      rw [QuotientGroup.eq] at hq
      have hVinvU : V⁻¹ * U ∈ Subgroup.center (UGroup N) := zkSubgroup_le_center N k hN hq
      have hmul : V * (V⁻¹ * U) = U := by group
      rw [← hmul]
      exact (Subgroup.center (UGroup N)).mul_mem hVc hVinvU
    · intro hUc
      exact ⟨U, hUc, rfl⟩
  have hle : zkSubgroup N k ≤ Subgroup.center (UGroup N) := zkSubgroup_le_center N k hN
  have hq3 : UModZk N k ⧸ Subgroup.center (UModZk N k) ≃* UGroup N ⧸ Subgroup.center (UGroup N) :=
    (QuotientGroup.quotientMulEquivOfEq hmap.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient (zkSubgroup N k) (Subgroup.center (UGroup N)) hle)
  exact (quotientCenterEquivInn (UModZk N k)).symm.trans
    (hq3.trans (quotientCenterEquivInn (UGroup N)))

private lemma uModZkConj_sq (N k : ℕ) : uModZkConj N k ^ 2 = 1 := by
  rw [sq]
  ext x
  refine QuotientGroup.induction_on x fun U => ?_
  change uModZkConj N k (uModZkConj N k (QuotientGroup.mk U)) = QuotientGroup.mk U
  simp only [uModZkConj, MulEquiv.coe_mk, Equiv.coe_fn_mk, QuotientGroup.lift_mk,
    MonoidHom.comp_apply, QuotientGroup.coe_mk', MulEquiv.coe_toMonoidHom]
  congr 1
  apply Subtype.ext
  ext i j
  simp [uConj]

private lemma uModZkConj_not_mem_inn (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    uModZkConj N k ∉ InnGroup (UModZk N k) := by
  rintro ⟨P, hP⟩
  let θ : ℝ := Real.pi / (2 * (k : ℝ))
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hznorm : ‖z‖ = 1 := by
    change ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hzstar : z * star z = 1 := star_mul_eq_one_of_norm hznorm
  let Z : UGroup N := ⟨z • 1, scalar_mem_UGroup hzstar⟩
  have hZ_center : (QuotientGroup.mk Z : UModZk N k) ∈ Subgroup.center (UModZk N k) :=
    (mem_center_UModZk_iff hN hk Z).mpr ((mem_center_UGroup_iff hN Z).mpr ⟨z, hzstar, rfl⟩)
  have h1 : (MulAut.conj P) (QuotientGroup.mk Z) = QuotientGroup.mk Z := by
    rw [MulAut.conj_apply, ← hZ_center.comm P, mul_inv_cancel_right]
  have h2 : uModZkConj N k (QuotientGroup.mk Z) = QuotientGroup.mk Z := by
    rw [← hP]
    exact h1
  change QuotientGroup.mk (uConj N Z) = QuotientGroup.mk Z at h2
  rw [QuotientGroup.eq] at h2
  rcases h2 with ⟨ζ, hζ, hζeq⟩
  have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M ⟨0, hN⟩ ⟨0, hN⟩) hζeq
  have h_uconj_inv : ((uConj N Z)⁻¹ : UGroup N).1 = z • 1 := by
    have hstar2 : star (star z) = z := star_star z
    have hZstar : (uConj N Z : Matrix (Fin N) (Fin N) ℂ) = star z • 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [uConj, Z]
      · simp [uConj, Z, hij]
    change star (uConj N Z : Matrix (Fin N) (Fin N) ℂ) = z • 1
    rw [hZstar, star_smul, star_one, hstar2]
  change ((uConj N Z)⁻¹.1 * (Z : Matrix (Fin N) (Fin N) ℂ)) ⟨0, hN⟩ ⟨0, hN⟩ = _ at h0
  rw [h_uconj_inv] at h0
  change (z • (1 : Matrix (Fin N) (Fin N) ℂ) * (z • 1)) ⟨0, hN⟩ ⟨0, hN⟩ = _ at h0
  rw [smul_mul_smul_comm, mul_one] at h0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  have hz2k : (z * z) ^ k = 1 := by rw [h0, hζ]
  have hcalc : (z * z) ^ k = -1 := by
    change (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) ^ k = -1
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have harg : (k : ℂ) * (Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by
      simp only [θ]
      push_cast
      field_simp [hkC]
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hcalc] at hz2k
  norm_num at hz2k

private lemma part4 :
    ∀ N k : ℕ, 1 ≤ N → 1 ≤ k →
      zkSubgroup N k ≤ Subgroup.center (UGroup N) ∧
      Nat.card (zkSubgroup N k) = k ∧
      (k ∣ N → ∀ U ∈ zkSubgroup N k, (U : Matrix (Fin N) (Fin N) ℂ).det = 1) ∧
      Nonempty (Subgroup.center (UModZk N k) ≃* UGroup 1) ∧
      Nonempty (InnGroup (UModZk N k) ≃* InnGroup (UGroup N)) ∧
      uModZkConj N k ≠ 1 ∧
      uModZkConj N k ^ 2 = 1 ∧
      uModZkConj N k ∉ InnGroup (UModZk N k) ∧
      (QuotientGroup.mk (uModZkConj N k) : OutGroup (UModZk N k)) ≠ 1 ∧
      (QuotientGroup.mk (uModZkConj N k) : OutGroup (UModZk N k)) ^ 2 = 1 := by
  intro N k hN hk
  have hnot : uModZkConj N k ∉ InnGroup (UModZk N k) := uModZkConj_not_mem_inn N k hN hk
  have hne : uModZkConj N k ≠ 1 := fun h => hnot (h ▸ (InnGroup (UModZk N k)).one_mem)
  have hsq : uModZkConj N k ^ 2 = 1 := uModZkConj_sq N k
  have hq_ne : (QuotientGroup.mk (uModZkConj N k) : OutGroup (UModZk N k)) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact hnot
  have hq_sq : (QuotientGroup.mk (uModZkConj N k) : OutGroup (UModZk N k)) ^ 2 = 1 := by
    change (QuotientGroup.mk' (InnGroup (UModZk N k))) (uModZkConj N k) ^ 2 = 1
    rw [← map_pow, hsq, map_one]
  exact ⟨zkSubgroup_le_center N k hN, card_zkSubgroup N k hN hk, zkSubgroup_det_eq_one N k,
    ⟨centerUModZkEquivU1 N k hN hk⟩, ⟨innUModZkEquivInnU N k hN hk⟩,
    hne, hsq, hnot, hq_ne, hq_sq⟩

private theorem proof_main : type_of% @OMA.S_mo_390396.main :=
  ⟨part1,
   fun N hN => ⟨⟨centerUGroupEquivU1 N hN⟩, ⟨(quotientCenterEquivInn (UGroup N)).symm⟩⟩,
   inn_U1_eq_bot,
   part3,
   part4⟩

end OMA.P_mo_390396

theorem OMA.solution : type_of% @OMA.S_mo_390396.main :=
  OMA.P_mo_390396.proof_main
