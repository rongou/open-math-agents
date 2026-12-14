import OMAStatements.S_mo_219629

/-
Crux: There is a group homomorphism from SL(2, ℤ) to SL(2, ZMod 29)
modulo its center sending S = !![0, -1; 1, 0] to the class of the same
matrix, and S * T = !![0, -1; 1, 1] to the class of !![0, -16; 20, 1].
-/

open scoped UpperHalfPlane MatrixGroups Manifold Pointwise Cardinal
open Matrix ModularGroup UpperHalfPlane
open OMA.S_mo_219629
open Function ModularForm SlashInvariantForm

namespace MO219629

private abbrev R : SL(2, ℤ) := S * T

private lemma s_sq : S ^ 2 = -(1 : SL(2, ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma r_cube : R ^ 3 = -(1 : SL(2, ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma r_sq_coe : ((R ^ 2).1 : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma s_re (z : ℍ) : (S • z).re = -z.re / Complex.normSq z := by
  rw [modular_S_smul]
  change ((-(z : ℂ))⁻¹).re = _
  simp [Complex.inv_re, neg_div]

private lemma r_re_neg (z : ℍ) (hz : 0 < z.re) : (R • z).re < 0 := by
  rw [mul_smul, s_re]
  apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr (T • z).ne_zero)
  rw [modular_T_smul]
  change -((↑((1 : ℝ) +ᵥ z) : ℂ).re) < 0
  simp [coe_vadd]
  linarith

private lemma r_sq_re_neg (z : ℍ) (hz : 0 < z.re) : ((R ^ 2) • z).re < 0 := by
  have h : (↑((R ^ 2) • z) : ℂ) = -1 - (z : ℂ)⁻¹ := by
    rw [coe_specialLinearGroup_apply, r_sq_coe]
    simp
    field_simp [z.ne_zero]
    <;> ring
  change (↑((R ^ 2) • z) : ℂ).re < 0
  rw [h]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.inv_re]
  have hd : 0 < z.re / Complex.normSq z := div_pos hz (Complex.normSq_pos.mpr z.ne_zero)
  change -1 - z.re / Complex.normSq z < 0
  linarith

private abbrev cyc (i : Bool) := Multiplicative (ZMod (if i then 3 else 2))

private def cycleHom {G : Type*} [Group G] (n : ℕ) (g : G) (h : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  ((ZMod.lift n) ⟨(zpowersHom G g).toAdditive, by
    change g ^ (n : ℤ) = 1
    simpa using h⟩).toMultiplicative

private lemma cycleHom_cast {G : Type*} [Group G] {n : ℕ} {g : G} (h : g ^ n = 1) (k : ℤ) :
    cycleHom n g h (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  unfold cycleHom
  change Multiplicative.ofAdd ((ZMod.lift n) _ (k : ZMod n)) = _
  rw [ZMod.lift_coe]
  rfl

private lemma cycleHom_one {G : Type*} [Group G] {n : ℕ} {g : G} (h : g ^ n = 1) :
    cycleHom n g h (Multiplicative.ofAdd (1 : ZMod n)) = g := by
  simpa using cycleHom_cast h 1

private def cyclFactors {G : Type*} [Group G] (s r : G) (hs : s ^ 2 = 1) (hr : r ^ 3 = 1) :
    (i : Bool) → cyc i →* G
  | false => cycleHom 2 s hs
  | true => cycleHom 3 r hr

private noncomputable def act : SL(2, ℤ) →* Equiv.Perm ℍ :=
  MulAction.toPermHom SL(2, ℤ) ℍ

private lemma act_neg_one : act (-(1 : SL(2, ℤ))) = 1 := by
  apply Equiv.ext
  intro z
  change (-(1 : SL(2, ℤ))) • z = z
  simp

private lemma act_s_sq : act S ^ 2 = 1 := by rw [← map_pow, s_sq, act_neg_one]
private lemma act_r_cube : act R ^ 3 = 1 := by rw [← map_pow, r_cube, act_neg_one]

private noncomputable def factors : (i : Bool) → cyc i →* Equiv.Perm ℍ :=
  cyclFactors (act S) (act R) act_s_sq act_r_cube

private abbrev Words := Monoid.CoprodI cyc

private noncomputable def wordAct : Words →* Equiv.Perm ℍ :=
  Monoid.CoprodI.lift factors

private def wordS : Words := Monoid.CoprodI.of (i := false) (Multiplicative.ofAdd 1)
private def wordR : Words := Monoid.CoprodI.of (i := true) (Multiplicative.ofAdd 1)

private lemma wordAct_s : wordAct wordS = act S := by
  simp [wordAct, wordS, factors, cyclFactors, cycleHom_one]

private lemma wordAct_r : wordAct wordR = act R := by
  simp [wordAct, wordR, factors, cyclFactors, cycleHom_one]

private def pingSet : Bool → Set ℍ
  | false => {z | 0 < z.re}
  | true => {z | z.re < 0}

-- The actions of S, R and R² on the two real-part half-planes give the
-- ping-pong action of the free product of the cyclic groups of orders 2 and 3.
private lemma wordAct_inj : Function.Injective wordAct := by
  apply Monoid.CoprodI.lift_injective_of_ping_pong factors (X := pingSet)
  · right
    refine ⟨true, ?_⟩
    rw [Cardinal.mk_fintype]
    rw [show Fintype.card (cyc true) = 3 by decide]
    exact le_rfl
  · intro i
    cases i
    · refine ⟨⟨⟨1, 1⟩, zero_lt_one⟩, ?_⟩
      change (0 : ℝ) < 1
      exact zero_lt_one
    · refine ⟨⟨⟨-1, 1⟩, zero_lt_one⟩, ?_⟩
      change (-1 : ℝ) < 0
      exact neg_lt_zero.mpr zero_lt_one
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun z hp hn => (not_lt_of_ge (le_of_lt (show 0 < z.re from hp))) hn
    · exact Set.disjoint_left.mpr fun z hn hp => (not_lt_of_ge (le_of_lt (show 0 < z.re from hp))) hn
    · exact (hij rfl).elim
  · intro i j hij a ha
    rintro _ ⟨z, hz, rfl⟩
    cases i <;> cases j
    · exact (hij rfl).elim
    · have e : a = Multiplicative.ofAdd (1 : ZMod 2) := by
        fin_cases a <;> first | rfl | exact (ha rfl).elim
      subst a
      change 0 < ((cycleHom 2 (act S) act_s_sq (Multiplicative.ofAdd 1)) z).re
      rw [cycleHom_one]
      change 0 < (S • z).re
      rw [s_re]
      exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr z.ne_zero)
    · have e : a = Multiplicative.ofAdd (1 : ZMod 3) ∨
          a = Multiplicative.ofAdd (2 : ZMod 3) := by
        fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (ha rfl).elim
      rcases e with e | e <;> subst a
      · change ((cycleHom 3 (act R) act_r_cube (Multiplicative.ofAdd 1)) z).re < 0
        rw [cycleHom_one]
        exact r_re_neg z hz
      · change ((cycleHom 3 (act R) act_r_cube (Multiplicative.ofAdd 2)) z).re < 0
        have h : cycleHom 3 (act R) act_r_cube (Multiplicative.ofAdd 2) = act (R ^ 2) := by
          rw [show Multiplicative.ofAdd (2 : ZMod 3) = (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 by decide,
            map_pow, cycleHom_one, map_pow]
        rw [h]
        exact r_sq_re_neg z hz
    · exact (hij rfl).elim

private lemma act_mem_wordAct (g : SL(2, ℤ)) : act g ∈ wordAct.range := by
  have hg : g ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  refine (Subgroup.closure_le (wordAct.range.comap act)).2 ?_ hg
  intro a ha
  change act a ∈ wordAct.range
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact ⟨wordS, wordAct_s⟩
  · refine ⟨wordS⁻¹ * wordR, ?_⟩
    simp [wordAct_s, wordAct_r, R]

private noncomputable def toWords : SL(2, ℤ) →* Words :=
  (MonoidHom.ofInjective wordAct_inj).symm.toMonoidHom.comp
    (act.codRestrict wordAct.range act_mem_wordAct)

private lemma toWords_s : toWords S = wordS := by
  change (MonoidHom.ofInjective wordAct_inj).symm _ = _
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext wordAct_s.symm

private lemma toWords_r : toWords R = wordR := by
  change (MonoidHom.ofInjective wordAct_inj).symm _ = _
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext wordAct_r.symm


private abbrev SL29 := SL(2, ZMod 29)
private abbrev PSL29 := SL29 ⧸ Subgroup.center SL29

private def proj : SL29 →* PSL29 := QuotientGroup.mk' _

private def s29 : SL29 := ⟨!![0, -1; 1, 0], by decide⟩
private def r29 : SL29 := ⟨!![0, -16; 20, 1], by decide⟩
private def t29 : SL29 := s29⁻¹ * r29

private lemma proj_neg_one : proj (-(1 : SL29)) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨-1, by decide, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma s29_sq : proj s29 ^ 2 = 1 := by
  rw [← map_pow, show s29 ^ 2 = -(1 : SL29) by
    ext i j
    fin_cases i <;> fin_cases j <;> decide, proj_neg_one]

private lemma r29_cube : proj r29 ^ 3 = 1 := by
  rw [← map_pow, show r29 ^ 3 = -(1 : SL29) by
    ext i j
    fin_cases i <;> fin_cases j <;> decide, proj_neg_one]

private lemma t29_pow : t29 ^ 7 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def wordTarget : Words →* PSL29 :=
  Monoid.CoprodI.lift (cyclFactors (proj s29) (proj r29) s29_sq r29_cube)

private noncomputable def phi : SL(2, ℤ) →* PSL29 :=
  wordTarget.comp toWords

private lemma phi_s : phi S = proj s29 := by
  simp [phi, toWords_s, wordTarget, wordS, cyclFactors, cycleHom_one]

private lemma phi_r : phi R = proj r29 := by
  simp [phi, toWords_r, wordTarget, wordR, cyclFactors, cycleHom_one]

private lemma phi_t : phi T = proj t29 := by
  rw [show T = S⁻¹ * R by simp [R], map_mul, map_inv, phi_s, phi_r]
  simp [t29]

private lemma phi_t_pow : phi T ^ 7 = 1 := by
  rw [phi_t, ← map_pow, t29_pow, map_one]


private def red (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

private lemma pow_mod_of_pow_eq_one {G : Type*} [Group G] {a : G} {m : ℕ}
    (h : a ^ m = 1) (n : ℕ) : a ^ (n % m) = a ^ n := by
  rw [← pow_mod_orderOf a (n % m), Nat.mod_mod_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr h),
    pow_mod_orderOf]

private lemma zpowers_residue {G : Type*} [Group G] {a x : G} {m : ℕ} (hm : 0 < m)
    (h : a ^ m = 1) (hx : x ∈ Subgroup.zpowers a) : ∃ i : Fin m, x = a ^ i.val := by
  have ha := (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h⟩).mem_powers_iff_mem_zpowers.mpr hx
  obtain ⟨n, rfl⟩ := ha
  exact ⟨⟨n % m, Nat.mod_lt _ hm⟩, (pow_mod_of_pow_eq_one h n).symm⟩

private lemma proj_eq_imp {a b : SL29} (h : proj a = proj b) : a = b ∨ a = -b := by
  letI : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hm : a / b ∈ Subgroup.center SL29 := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨c, hc, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hm
  change c ^ 2 = 1 at hc
  rcases sq_eq_one_iff.mp hc with rfl | rfl
  · left
    apply div_eq_one.mp
    apply Subtype.ext
    exact he.symm.trans (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  · right
    have hb : a / b = -(1 : SL29) := Subtype.ext
      (he.symm.trans (by ext i j; fin_cases i <;> fin_cases j <;> decide))
    calc
      a = (a / b) * b := (div_mul_cancel _ _).symm
      _ = -b := by rw [hb, neg_mul, one_mul]

private lemma r29_conj_ne (i j : Fin 3) (hi : i ≠ 0) :
    t29 * r29 ^ i.val * t29⁻¹ ≠ r29 ^ j.val ∧
    t29 * r29 ^ i.val * t29⁻¹ ≠ -(r29 ^ j.val) := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hi rfl).elim |
      constructor <;> intro he <;> have he' := congrArg (fun m : SL29 => m.1 0 1) he <;>
        revert he' <;> decide

private lemma cyclic_r_conj (x : PSL29) (hx : x ∈ Subgroup.zpowers (proj r29))
    (hy : proj t29 * x * (proj t29)⁻¹ ∈ Subgroup.zpowers (proj r29)) : x = 1 := by
  obtain ⟨i, hi⟩ := zpowers_residue (by decide) r29_cube hx
  obtain ⟨j, hj⟩ := zpowers_residue (by decide) r29_cube hy
  by_cases h : i = 0
  · simpa [h] using hi
  rw [hi] at hj
  have he := proj_eq_imp (show proj (t29 * r29 ^ i.val * t29⁻¹) = proj (r29 ^ j.val) by
    simpa only [map_mul, map_pow, map_inv] using hj)
  exact (he.elim (r29_conj_ne i j h).1 (r29_conj_ne i j h).2).elim

private lemma proj_t_no_conj (q : PSL29) : q * proj t29 * q⁻¹ ≠ proj t29 ^ 4 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL29) q
  change proj A * proj t29 * (proj A)⁻¹ ≠ proj t29 ^ 4
  intro h
  have he := proj_eq_imp (show proj (A * t29 * A⁻¹) = proj (t29 ^ 4) by
    simpa only [map_mul, map_pow, map_inv] using h)
  have ht : Matrix.trace (A * t29 * A⁻¹).1 = Matrix.trace t29.1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, Matrix.SpecialLinearGroup.coe_mul,
      ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
  rcases he with he | he
  · rw [he] at ht
    revert ht
    decide
  · rw [he] at ht
    revert ht
    decide

private lemma coprime_two_mod_seven (N : ℕ) (hN : N ≠ 0) :
    ∃ a : ℕ, a ≡ 2 [MOD 7] ∧ a.Coprime N := by
  have hp : Nat.Prime 7 := by decide
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hd : 7 ∣ N
    · obtain ⟨k, rfl⟩ := hd
      have hk : 0 < k := by omega
      obtain ⟨a, ha, ha'⟩ := ih k (by omega) (by omega)
      refine ⟨a, ha, ?_⟩
      have ha7 : a.Coprime 7 := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro h
        have hm := Nat.mod_eq_zero_of_dvd h
        change a % 7 = 2 % 7 at ha
        omega
      exact ha7.mul_right ha'
    · obtain ⟨a, ha, ha'⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hd) 2 1
      exact ⟨a, ha, Nat.coprime_of_mul_modEq_one 1 (by simpa using ha')⟩

private def liftDiag (a b : ℤ) : SL(2, ℤ) :=
  ⟨!![a * (2 - a * b), a * b - 1; 1 - a * b, b], by
    simp [Matrix.det_fin_two]
    ring⟩

private lemma diag_conj_red (N : ℕ) (a b : ℤ) (hab : (a : ZMod N) * (b : ZMod N) = 1) :
    red N (liftDiag a b * T) = red N (T ^ (a ^ 2) * liftDiag a b) := by
  rw [map_mul, map_mul]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  have hd : (red N (liftDiag a b)).1 = !![(a : ZMod N), 0; 0, (b : ZMod N)] := by
    ext i j
    change (((liftDiag a b).1 i j : ℤ) : ZMod N) = _
    fin_cases i <;> fin_cases j <;> norm_num [liftDiag, hab]
  have ht (k : ℤ) : (red N (T ^ k)).1 = !![(1 : ZMod N), (k : ZMod N); 0, 1] := by
    ext i j
    change (((T ^ k).1 i j : ℤ) : ZMod N) = _
    rw [ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp
  have hT : (red N T).1 = !![(1 : ZMod N), 1; 0, 1] := by
    simpa only [zpow_one, Int.cast_one] using ht 1
  rw [hd, hT, ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two, mul_assoc, hab]

private def g₁ : SL(2, ℤ) := T ^ 7 * R
private def g₂ : SL(2, ℤ) := T ^ 7
private def A : Subgroup SL(2, ℤ) := (Subgroup.zpowers (red 2 g₁)).comap (red 2)
private def B : Subgroup SL(2, ℤ) := (Subgroup.zpowers (red 2 g₂)).comap (red 2)
private noncomputable def C : Subgroup SL(2, ℤ) := (Subgroup.zpowers (proj r29)).comap phi
private noncomputable def Γ₁ : Subgroup SL(2, ℤ) := A ⊓ C

private lemma phi_g₁ : phi g₁ = proj r29 := by
  rw [g₁, map_mul, map_pow, phi_t_pow, one_mul, phi_r]

private lemma g₁_mem : g₁ ∈ Γ₁ :=
  ⟨Subgroup.mem_zpowers _, by
    change phi g₁ ∈ Subgroup.zpowers (proj r29)
    rw [phi_g₁]
    exact Subgroup.mem_zpowers _⟩

private lemma g₂_mem : g₂ ∈ B := Subgroup.mem_zpowers _

private lemma comap_index {G H : Type*} [Group G] [Group H] [Finite H]
    (f : G →* H) (K : Subgroup H) : (K.comap f).FiniteIndex :=
  Subgroup.finiteIndex_of_le (H := f.ker) fun g hg => by
    change f g = 1 at hg
    change f g ∈ K
    rw [hg]
    exact K.one_mem

private lemma B_index : B.FiniteIndex := comap_index _ _

private lemma Γ₁_index : Γ₁.FiniteIndex := by
  letI : A.FiniteIndex := comap_index _ _
  letI : C.FiniteIndex := comap_index _ _
  unfold Γ₁
  infer_instance

private lemma inter_level_two : Γ₁ ⊓ B ≤ CongruenceSubgroup.Gamma 2 := by
  intro g hg
  have ha : red 2 g ∈ Subgroup.zpowers (red 2 g₁) := hg.1.1
  have hb : red 2 g ∈ Subgroup.zpowers (red 2 g₂) := hg.2
  have ha2 : red 2 g₁ ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hb2 : red 2 g₂ ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨i, hi⟩ := zpowers_residue (by decide) ha2 ha
  obtain ⟨j, hj⟩ := zpowers_residue (by decide) hb2 hb
  change red 2 g = 1
  fin_cases i <;> fin_cases j
  · simpa using hi
  · simpa using hi
  · simpa using hj
  · have he : red 2 g₁ = red 2 g₂ := by simpa using hi.symm.trans hj
    have he' := congrArg (fun m : SL(2, ZMod 2) => m.1 0 1) he
    exfalso
    revert he'
    decide

private lemma Γ₁_noncong : ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ₁ := by
  rintro ⟨N, hN, hle⟩
  -- Normality and the trivial intersection of the conjugate cyclic groups force
  -- every element of the principal congruence subgroup into the kernel.
  have hk {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma N) : phi g = 1 := by
    have h1 : phi g ∈ Subgroup.zpowers (proj r29) := (hle hg).2
    have h2 : T * g * T⁻¹ ∈ CongruenceSubgroup.Gamma N := by
      change red N (T * g * T⁻¹) = 1
      change red N g = 1 at hg
      simp [hg]
    have h3 : phi (T * g * T⁻¹) ∈ Subgroup.zpowers (proj r29) := (hle h2).2
    exact cyclic_r_conj _ h1 (by simpa only [map_mul, map_inv, phi_t] using h3)
  obtain ⟨a, ha, haN⟩ := coprime_two_mod_seven N (by omega)
  let u := ZMod.unitOfCoprime a haN
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (↑(u⁻¹) : ZMod N)
  have hab : ((a : ℤ) : ZMod N) * (b : ZMod N) = 1 := by
    rw [hb, Int.cast_natCast]
    exact u.mul_inv
  -- Conjugation by a lift of diag(a, a⁻¹) sends T to T^(a²) modulo N.
  let δ := liftDiag (a : ℤ) b
  have hδ : δ * T * (T ^ ((a : ℤ) ^ 2) * δ)⁻¹ ∈ CongruenceSubgroup.Gamma N := by
    change red N (δ * T * (T ^ ((a : ℤ) ^ 2) * δ)⁻¹) = 1
    rw [map_mul, map_inv, diag_conj_red N _ _ hab, mul_inv_cancel]
  have hf := hk hδ
  rw [map_mul, map_inv, mul_inv_eq_one] at hf
  have hp : phi (T ^ ((a : ℤ) ^ 2)) = phi T ^ 4 := by
    rw [← Int.natCast_pow, zpow_natCast, map_pow, ← pow_mod_of_pow_eq_one phi_t_pow (a ^ 2)]
    change a % 7 = 2 % 7 at ha
    congr 1
    rw [Nat.pow_mod, ha]
  apply proj_t_no_conj (phi δ)
  rw [← phi_t]
  rw [map_mul, map_mul, hp] at hf
  rw [hf, mul_assoc, mul_inv_cancel, mul_one]

private noncomputable def sep (z : ℍ) : ℂ := E₆ z / eta (z : ℂ) ^ 12

private lemma sep_holo : MDiff sep := by
  have heta : MDiff (fun z : ℍ => eta (z : ℂ)) := fun z =>
    (differentiableAt_eta_of_mem_upperHalfPlaneSet z.2).mdifferentiableAt.comp z
      (mdifferentiable_coe z)
  exact E₆.holo'.div (heta.pow _) fun z => pow_ne_zero _ (eta_ne_zero z.2)

private lemma sep_sq_pt (z : ℍ) : sep z ^ 2 = kleinJ z - 1728 := by
  have h := discriminant_eq_E₄_cube_sub_E₆_sq z
  have hn := discriminant_ne_zero z
  unfold sep kleinJ
  rw [div_pow, ← pow_mul]
  change E₆ z ^ 2 / discriminant z = E₄ z ^ 3 / discriminant z - 1728
  field_simp [hn]
  linear_combination 1728 * h

private lemma sep_integral : IsIntegral jLine sep := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  have he : sep ^ 2 = kleinJ - 1728 := by
    funext z
    exact sep_sq_pt z
  rw [he]
  have hj : kleinJ - 1728 ∈ jLine :=
    jLine.sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) (jLine.natCast_mem _)
  exact isIntegral_algebraMap (x := (⟨_, hj⟩ : jLine))

private lemma q_shift (h : ℝ) (z : ℂ) :
    Periodic.qParam h (z + 1) = Complex.exp (2 * Real.pi * Complex.I / h) * Periodic.qParam h z := by
  unfold Periodic.qParam
  rw [← Complex.exp_add, ← add_div]
  congr 2
  ring

private lemma eta_T_pow (z : ℍ) : eta (T • z : ℍ) ^ 12 = -eta (z : ℂ) ^ 12 := by
  have hz : (↑(T • z) : ℂ) = (z : ℂ) + 1 := by
    rw [modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm]
  rw [hz]
  have hq : Periodic.qParam 1 ((z : ℂ) + 1) = Periodic.qParam 1 z := by
    rw [q_shift]
    simp [Complex.exp_two_pi_mul_I]
  have he (n : ℕ) : eta_q n ((z : ℂ) + 1) = eta_q n z := by
    dsimp only [eta_q]
    rw [hq]
  unfold eta
  simp only [he, q_shift, mul_pow]
  have h12 : Complex.exp (2 * Real.pi * Complex.I / (↑(24 : ℝ) : ℂ)) ^ 12 = -1 := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 2
    norm_num
    <;> ring
  rw [h12, neg_one_mul, neg_mul]

private lemma eta_S_pow (z : ℍ) :
    eta (S • z : ℍ) ^ 12 = -(z : ℂ) ^ 6 * eta (z : ℂ) ^ 12 := by
  have hs : eta (S • z : ℍ) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * eta z) := by
    rw [modular_S_smul]
    simpa [inv_neg, neg_div] using eta_comp_eq_csqrt_I_inv z.2
  have pow12 {w : ℂ} (hw : w ≠ 0) : Complex.sqrt w ^ 12 = w ^ 6 := by
    calc
      Complex.sqrt w ^ 12 = Complex.exp (6 * Complex.log w) := by
        rw [sqrt_eq_exp hw, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ = w ^ 6 := by
        rw [show (6 : ℂ) = ↑(6 : ℕ) by norm_num, Complex.exp_nat_mul, Complex.exp_log hw]
  rw [hs, mul_pow, inv_pow, mul_pow, pow12 Complex.I_ne_zero, pow12 z.ne_zero]
  rw [show (Complex.I : ℂ) ^ 6 = -1 by
    rw [show 6 = 4 + 2 by decide, pow_add, Complex.I_pow_four, Complex.I_sq, one_mul]]
  simp [mul_assoc]

private lemma form_S (k : ℤ) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    f (S • z) = (z : ℂ) ^ k * f z := by
  have h := slash_action_eqn'' f (show (S : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨S, rfl⟩) z
  have hd : denom (S : GL (Fin 2) ℝ) z = (z : ℂ) := by
    unfold denom
    change (((S.1 1 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((S.1 1 1 : ℤ) : ℝ) : ℂ) = _
    norm_num [S]
  simpa only [sl_moeb, hd] using h

private lemma form_T (k : ℤ) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    f (T • z) = f z := by
  have h := slash_action_eqn'' f (show (T : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨T, rfl⟩) z
  have hd : denom (T : GL (Fin 2) ℝ) z = 1 := by
    unfold denom
    change (((T.1 1 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((T.1 1 1 : ℤ) : ℝ) : ℂ) = _
    norm_num [T]
  simpa only [sl_moeb, hd, _root_.one_zpow, one_mul] using h

private lemma sep_s (z : ℍ) : sep (S • z) = -sep z := by
  unfold sep
  rw [form_S 6 E₆, eta_S_pow]
  simp only [zpow_ofNat]
  field_simp [z.ne_zero, eta_ne_zero z.2]
  <;> ring

private lemma sep_t (z : ℍ) : sep (T • z) = -sep z := by
  unfold sep
  rw [form_T 6 E₆, eta_T_pow, div_neg]

private lemma r_fixed : R • ρ = ρ := by
  rw [mul_smul, modular_S_smul, modular_T_smul]
  apply UpperHalfPlane.ext
  change (-(↑((1 : ℝ) +ᵥ ρ) : ℂ))⁻¹ = (ρ : ℂ)
  rw [coe_vadd, Complex.ofReal_one]
  symm
  apply eq_inv_of_mul_eq_one_left
  linear_combination -ρ_sq

private lemma e4_rho : E₄ ρ = 0 := by
  have h := form_S 4 E₄ (T • ρ)
  rw [← mul_smul, r_fixed, form_T] at h
  have hz : (↑(T • ρ) : ℂ) = 1 + (ρ : ℂ) := by
    rw [modular_T_smul, coe_vadd, Complex.ofReal_one]
  rw [hz, zpow_ofNat] at h
  have hs : (1 + (ρ : ℂ)) ^ 2 = (ρ : ℂ) := by
    linear_combination ρ_sq
  rw [show 4 = 2 * 2 by decide, pow_mul, hs, ρ_sq] at h
  by_contra hn
  have h1 : - (ρ : ℂ) - 1 = 1 := by
    apply mul_right_cancel₀ hn
    simpa using h.symm
  have him := congrArg Complex.im h1
  simp at him
  linarith [ρ.im_pos]

private lemma sep_rho_ne : sep ρ ≠ 0 := by
  intro h
  have he := sep_sq_pt ρ
  rw [h, zero_pow (by decide : 2 ≠ 0), kleinJ, e4_rho] at he
  norm_num at he


private abbrev V₂ := Fin 2 → ZMod 2

private def perm₂ : SL(2, ZMod 2) →* Equiv.Perm V₂ where
  toFun g := (Matrix.SpecialLinearGroup.toLin' g).toEquiv
  map_one' := by
    change (Matrix.SpecialLinearGroup.toLin' (1 : SL(2, ZMod 2))).toEquiv = 1
    rw [map_one]
    rfl
  map_mul' a b := by
    change (Matrix.SpecialLinearGroup.toLin' (a * b)).toEquiv =
      (Matrix.SpecialLinearGroup.toLin' a).toEquiv * (Matrix.SpecialLinearGroup.toLin' b).toEquiv
    rw [map_mul]
    rfl

private lemma vec_two (v : V₂) : v = ![v 0, v 1] := by
  funext i
  fin_cases i <;> rfl

private lemma perm₂_s : perm₂ (red 2 S) = Equiv.swap (![1, 0] : V₂) ![0, 1] := by
  apply Equiv.ext
  intro v
  conv_lhs => rw [vec_two v]
  conv_rhs => rw [vec_two v]
  generalize v 0 = a
  generalize v 1 = b
  fin_cases a <;> fin_cases b <;> funext i <;> fin_cases i <;> decide

private lemma perm₂_t : perm₂ (red 2 T) = Equiv.swap (![0, 1] : V₂) ![1, 1] := by
  apply Equiv.ext
  intro v
  conv_lhs => rw [vec_two v]
  conv_rhs => rw [vec_two v]
  generalize v 0 = a
  generalize v 1 = b
  fin_cases a <;> fin_cases b <;> funext i <;> fin_cases i <;> decide

private noncomputable def χ : SL(2, ℤ) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    (Equiv.Perm.sign.comp (perm₂.comp (red 2)))

private lemma χ_s : (χ S : ℂ) = -1 := by
  have h : (![1, 0] : V₂) ≠ ![0, 1] := by decide
  simp [χ, perm₂_s, Equiv.Perm.sign_swap h]

private lemma χ_t : (χ T : ℂ) = -1 := by
  have h : (![0, 1] : V₂) ≠ ![1, 1] := by decide
  simp [χ, perm₂_t, Equiv.Perm.sign_swap h]

private lemma sep_transform (g : SL(2, ℤ)) (z : ℍ) : sep (g • z) = (χ g : ℂ) * sep z := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {a | ∀ w : ℍ, sep (a • w) = (χ a : ℂ) * sep w}
      one_mem' := by
        intro w
        change sep ((1 : SL(2, ℤ)) • w) = (χ 1 : ℂ) * sep w
        simp
      mul_mem' := by
        intro a b ha hb w
        change ∀ w : ℍ, sep (a • w) = (χ a : ℂ) * sep w at ha
        change ∀ w : ℍ, sep (b • w) = (χ b : ℂ) * sep w at hb
        change sep ((a * b) • w) = (χ (a * b) : ℂ) * sep w
        rw [mul_smul, ha, hb, map_mul, Units.val_mul, mul_assoc]
      inv_mem' := by
        intro a ha w
        change ∀ w : ℍ, sep (a • w) = (χ a : ℂ) * sep w at ha
        change sep (a⁻¹ • w) = (χ a⁻¹ : ℂ) * sep w
        have h := ha (a⁻¹ • w)
        rw [← mul_smul, mul_inv_cancel, one_smul] at h
        rw [map_inv, h, ← mul_assoc]
        simp }
  have hh : Subgroup.closure ({S, T} : Set SL(2, ℤ)) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact fun w => by rw [sep_s, χ_s, neg_one_mul]
    · exact fun w => by rw [sep_t, χ_t, neg_one_mul]
  rw [SpecialLinearGroup.SL2Z_generators] at hh
  exact hh (Subgroup.mem_top g) z

private lemma sep_level_two (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma 2) (z : ℍ) :
    sep (g • z) = sep z := by
  change red 2 g = 1 at hg
  have hc : χ g = 1 := by simp [χ, hg]
  rw [sep_transform, hc, Units.val_one, one_mul]

private lemma sep_shift_ne : sep (T ^ 7 • ρ) ≠ sep ρ := by
  rw [sep_transform, map_pow, Units.val_pow_eq_pow_val, χ_t]
  norm_num
  intro h
  apply sep_rho_ne
  linear_combination -(1 / 2 : ℂ) * h


end MO219629

open MO219629

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219629.main) := by
  intro h
  have he := h Γ₁ B Γ₁_index B_index Γ₁_noncong
  have hm : sep ∈ M₀ (Γ₁ ⊓ B) :=
    ⟨sep_holo, fun g hg z => sep_level_two g (inter_level_two hg) z, sep_integral⟩
  rw [he] at hm
  -- The orbits of ρ under the two subgroups share g₂ • ρ. Every function
  -- in either algebra therefore takes equal values at these two points.
  let D := AlgHom.equalizer
    (Pi.evalAlgHom AlgebraicNumbers (fun _ : ℍ => ℂ) (g₂ • ρ))
    (Pi.evalAlgHom AlgebraicNumbers (fun _ : ℍ => ℂ) ρ)
  have h₁ : M₀ Γ₁ ≤ D := by
    intro f hf
    change f (g₂ • ρ) = f ρ
    have hi := hf.2.1 g₁ g₁_mem ρ
    rwa [g₁, mul_smul, r_fixed] at hi
  have h₂ : M₀ B ≤ D := by
    intro f hf
    exact hf.2.1 g₂ g₂_mem ρ
  exact sep_shift_ne ((sup_le h₁ h₂) hm)
