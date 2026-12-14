import OMAStatements.S_mo_508385

-- Problem: A f.g. residually soluble group that surjects onto $\mathbb{Z}$ and has all its soluble quotients virtually nilpotent
-- Upstream: formal-conjectures statements/mo-508385.lean:0 (declaration OMA.S_mo_508385.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_508385

namespace MO508385

/-- A cyclic subgroup of finite index gives Hirsch length at most one. -/
theorem virtNilp_of_zpowers {Q : Type} [Group Q] (x : Q)
    (hx : (Subgroup.zpowers x).FiniteIndex) : VirtNilpHirschLE Q 1 := by
  have hnil : Group.IsNilpotent (Subgroup.zpowers x) := by
    letI : CommGroup (Subgroup.zpowers x) :=
      { (inferInstance : Group (Subgroup.zpowers x)) with
        mul_comm := fun a b => by
          obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp a.2
          obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp b.2
          apply Subtype.ext
          change (a : Q) * b = b * a
          rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm] }
    infer_instance
  refine ⟨Subgroup.zpowers x, hx, hnil, ?_⟩
  refine ⟨1, fun i => if i = 0 then ⊥ else ⊤, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  · intro i hi g _ y hy
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [if_true] at hy ⊢
    rw [Subgroup.mem_bot] at hy ⊢
    simp [hy]
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨⟨x, Subgroup.mem_zpowers x⟩, by simp, ?_⟩
    intro y _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y.2
    refine ⟨k, 1, by simp, ?_⟩
    apply Subtype.ext
    simp [hk]
  · calc ((Finset.range 1).filter _).card ≤ (Finset.range 1).card := Finset.card_filter_le _ _
      _ = 1 := by simp

/-- If every element is `f * t ^ k * c` with `f` in a fixed finite set and `c` in the `n`-th
derived subgroup, then every soluble quotient is virtually cyclic. -/
theorem virtNilp_quot {G : Type} [Group G] (t : G)
    (hcov : ∀ n : ℕ, ∃ F : Finset G, ∀ g : G, ∃ f ∈ F, ∃ k : ℤ, ∃ c ∈ derivedSeries G n,
      g = f * t ^ k * c)
    (N : Subgroup G) [N.Normal] (hN : IsSolvable (G ⧸ N)) :
    VirtNilpHirschLE (G ⧸ N) 1 := by
  obtain ⟨n, hn⟩ := hN.solvable
  obtain ⟨F, hF⟩ := hcov n
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  set H := Subgroup.zpowers (π t) with hH
  apply virtNilp_of_zpowers (π t)
  have hfin : Finite ((G ⧸ N) ⧸ H) := by
    have hsurj : Function.Surjective
        (fun f : F => (QuotientGroup.mk (π (f : G)) : (G ⧸ N) ⧸ H)) := by
      intro q
      obtain ⟨q', rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨g, rfl⟩ := hπ q'
      obtain ⟨f, hf, k, c, hc, rfl⟩ := hF g
      have hc1 : π c = 1 := by
        have : π c ∈ derivedSeries (G ⧸ N) n := by
          rw [← map_derivedSeries_eq hπ n]
          exact Subgroup.mem_map_of_mem _ hc
        rw [hn] at this
        exact (Subgroup.mem_bot).mp this
      refine ⟨⟨f, hf⟩, ?_⟩
      simp only
      rw [QuotientGroup.eq]
      simp only [map_mul, map_zpow, hc1, mul_one, inv_mul_cancel_left]
      exact Subgroup.zpow_mem_zpowers _ _
    exact Finite.of_surjective _ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

noncomputable section

instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Coefficient ring: the 3-adic integers (2 is a unit, and `⋂ 3^k ℤ_[3] = 0`). -/
abbrev R := ℤ_[3]
abbrev Mat := Matrix (Fin 4) (Fin 4) R
/-- Ambient group: `GL₄(ℤ_[3]) × ℤ`; the `ℤ` factor records the exponent of `t`. -/
abbrev Amb := Matˣ × Multiplicative ℤ

/-- Elementary (transvection) unit `1 + c • E_ij`. -/
def E (i j : Fin 4) (h : i ≠ j) (c : R) : Matˣ :=
  ⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
    by rw [Matrix.transvection_mul_transvection_same (h := h)]; simp,
    by rw [Matrix.transvection_mul_transvection_same (h := h)]; simp⟩

theorem isUnit_four : IsUnit (4 : R) := by
  rw [PadicInt.isUnit_iff]
  have h1 : ‖((4 : ℤ) : R)‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ¬ ‖((4 : ℤ) : R)‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]; decide
  have : ‖((4 : ℤ) : R)‖ = 1 := le_antisymm h1 (not_lt.mp h2)
  simpa using this

/-- The unit `4` of `ℤ_[3]`. -/
noncomputable def u4 : Rˣ := isUnit_four.unit

/-- `t₀ = diag(1,1,1,4)`: conjugation scales the translation column by `4`. -/
noncomputable def tmat : Matˣ :=
  Units.map (Matrix.diagonalRingHom (Fin 4) R).toMonoidHom
    (MulEquiv.piUnits.symm ![1, 1, 1, u4])

/-- Generators: `E_ij(3)` for `i ≠ j`, `i ≠ 3` (level-3 elementary matrices of `SL₃(ℤ)` and
translations by `3 e_i`), together with `t = (diag(1,1,1,4), 1)`. -/
def gens : Set Amb :=
  {x | ∃ i j : Fin 4, ∃ h : i ≠ j, i ≠ 3 ∧ x = (E i j h 3, 1)} ∪
    {(tmat, Multiplicative.ofAdd 1)}

def Gsub : Subgroup Amb := Subgroup.closure gens

/-- The group: `G ≅ (3ℤ[1/2]³ ⋊ E₃(3)) ⋊ ⟨t⟩`. -/
abbrev Gp := ↥Gsub

noncomputable def tG : Gp := ⟨(tmat, Multiplicative.ofAdd 1),
  Subgroup.subset_closure (Or.inr rfl)⟩

def phi : Gp →* Multiplicative ℤ := (MonoidHom.snd _ _).comp Gsub.subtype

theorem gens_finite : gens.Finite := by
  apply Set.Finite.union _ (Set.finite_singleton _)
  apply (Set.finite_range (fun p : Fin 4 × Fin 4 =>
    if h : p.1 ≠ p.2 then ((E p.1 p.2 h 3, 1) : Amb) else 1)).subset
  rintro x ⟨i, j, h, _, rfl⟩
  exact ⟨(i, j), by simp [h]⟩

theorem Gp_fg : Group.FG Gp := by
  rw [Group.fg_iff_subgroup_fg]
  exact ⟨gens_finite.toFinset, by simp [Gsub]⟩

theorem phi_surj : Function.Surjective phi := by
  intro z
  refine ⟨tG ^ (Multiplicative.toAdd z), ?_⟩
  simp only [phi, tG, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    Subgroup.coe_zpow, Prod.pow_snd, MonoidHom.coe_snd]
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

/-- `g ≡ 1 (mod 3^k)`. -/
def Lv (k : ℕ) (g : Matˣ) : Prop := ∃ X : Mat, (g : Mat) = 1 + (3 : R) ^ k • X

theorem Lv_mono {a b : ℕ} {g : Matˣ} (h : Lv a g) (hab : b ≤ a) : Lv b g := by
  obtain ⟨X, hX⟩ := h
  refine ⟨(3 : R) ^ (a - b) • X, ?_⟩
  rw [hX, smul_smul, ← pow_add, Nat.add_sub_cancel' hab]

theorem Lv_comm {a b : ℕ} {g h : Matˣ} (hg : Lv a g) (hh : Lv b h) :
    Lv (a + b) (g * h * g⁻¹ * h⁻¹) := by
  obtain ⟨X, hX⟩ := hg
  obtain ⟨Y, hY⟩ := hh
  have hgh : (g : Mat) * h = h * g + (3 : R) ^ (a + b) • (X * Y - Y * X) := by
    rw [hX, hY]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, pow_add, smul_sub]
    rw [mul_comm ((3 : R) ^ b) ((3 : R) ^ a)]
    abel
  refine ⟨(X * Y - Y * X) * ↑g⁻¹ * ↑h⁻¹, ?_⟩
  simp only [Units.val_mul]
  rw [hgh, add_mul, add_mul, mul_assoc (h : Mat) g, Units.mul_inv, mul_one, Units.mul_inv,
    smul_mul_assoc, smul_mul_assoc, mul_assoc]

theorem padic_eq_zero (z : R) (h : ∀ k : ℕ, ∃ y : R, z = (3 : R) ^ k * y) : z = 0 := by
  by_contra hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨y, rfl⟩ := h k
  have h3 : ‖(3 : R)‖ = 1 / 3 := by
    have := PadicInt.norm_p (p := 3)
    simpa using this
  have : ‖(3 : R) ^ k * y‖ ≤ (1 / 3 : ℝ) ^ k := by
    rw [norm_mul, norm_pow, h3]
    calc (1 / 3 : ℝ) ^ k * ‖y‖ ≤ (1 / 3 : ℝ) ^ k * 1 := by
          gcongr; exact PadicInt.norm_le_one y
      _ = _ := mul_one _
  linarith

theorem Lv_all {g : Matˣ} (h : ∀ k, Lv k g) : g = 1 := by
  apply Units.ext
  ext a b
  have : ((g : Mat) - 1) a b = 0 := by
    apply padic_eq_zero
    intro k
    obtain ⟨X, hX⟩ := h k
    exact ⟨X a b, by rw [hX]; simp⟩
  simpa [sub_eq_zero] using this

theorem gens_Lv : ∀ x ∈ Gsub, Lv 1 x.1 := by
  let L : Subgroup Amb :=
    { carrier := {x | Lv 1 x.1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro x y ⟨X, hX⟩ ⟨Y, hY⟩
        refine ⟨X + Y + (3 : R) • (X * Y), ?_⟩
        simp only [Prod.fst_mul, Units.val_mul, hX, hY]
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
          pow_one, smul_add]
        abel
      inv_mem' := by
        rintro x ⟨X, hX⟩
        refine ⟨-(↑(x.1⁻¹) * X), ?_⟩
        have h1 := x.1.inv_mul
        rw [hX, mul_add, mul_one, mul_smul_comm] at h1
        simp only [Prod.fst_inv]
        rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
        exact h1 }
  have hle : Gsub ≤ L := by
    rw [Gsub, Subgroup.closure_le]
    rintro x (⟨i, j, h, _, rfl⟩ | hx)
    · refine ⟨Matrix.single i j 1, ?_⟩
      change Matrix.transvection i j 3 = _
      rw [Matrix.transvection, pow_one, Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨Matrix.single 3 3 1, ?_⟩
      have hu : ((u4 : Rˣ) : R) = 4 := IsUnit.unit_spec _
      ext a b
      fin_cases a <;> fin_cases b <;> simp [tmat, MulEquiv.piUnits, Matrix.diagonal, Matrix.single, hu] <;> norm_num
  exact fun x hx => hle hx

theorem comm_snd (a b : Multiplicative ℤ) : a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [mul_right_comm a b, mul_inv_cancel, one_mul, mul_inv_cancel]

theorem derived_Lv (n : ℕ) : ∀ x ∈ derivedSeries Gp (n + 1),
    (x : Amb).2 = 1 ∧ Lv (2 ^ n) (x : Amb).1 := by
  let C : ℕ → Subgroup Gp := fun k =>
    { carrier := {x | (x : Amb).2 = 1 ∧ Lv k (x : Amb).1}
      one_mem' := ⟨rfl, 0, by simp⟩
      mul_mem' := by
        rintro x y ⟨hx2, X, hX⟩ ⟨hy2, Y, hY⟩
        refine ⟨by simp [hx2, hy2], X + Y + (3 : R) ^ k • (X * Y), ?_⟩
        simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, hX, hY]
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_add]
        abel
      inv_mem' := by
        rintro x ⟨hx2, X, hX⟩
        refine ⟨by simp [hx2], -(↑((x : Amb).1⁻¹) * X), ?_⟩
        have h1 := (x : Amb).1.inv_mul
        rw [hX, mul_add, mul_one, mul_smul_comm] at h1
        simp only [Subgroup.coe_inv, Prod.fst_inv]
        rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
        exact h1 }
  suffices hs : derivedSeries Gp (n + 1) ≤ C (2 ^ n) from fun x hx => hs hx
  induction n with
  | zero =>
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro g _ h _
    refine ⟨?_, ?_⟩
    · simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul,
        Prod.snd_inv]
      exact comm_snd _ _
    · have := Lv_comm (gens_Lv _ g.2) (gens_Lv _ h.2)
      simpa [commutatorElement_def] using Lv_mono this (by norm_num)
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.commutator_le]
    intro g hg h hh
    obtain ⟨_, hg1⟩ := ih hg
    obtain ⟨_, hh1⟩ := ih hh
    refine ⟨?_, ?_⟩
    · simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul,
        Prod.snd_inv]
      exact comm_snd _ _
    · have := Lv_comm hg1 hh1
      rw [pow_succ, mul_two]
      simpa [commutatorElement_def] using this

/-- Residual solubility: `G ≤ Γ(3) × ℤ` and `[Γ(3^a), Γ(3^b)] ≤ Γ(3^(a+b))` in `GL₄(ℤ_[3])`. -/
theorem Gp_resid : (⨅ n : ℕ, derivedSeries Gp n) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_iInf] at hx
  have h2 : (x : Amb).2 = 1 := (derived_Lv 0 x (hx 1)).1
  have h1 : (x : Amb).1 = 1 := by
    apply Lv_all
    intro k
    exact Lv_mono (derived_Lv k x (hx (k + 1))).2 (Nat.lt_two_pow_self).le
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  exact Prod.ext h1 h2

/-- Diagonal of `t₀ ^ m`. -/
def dd (m : ℤ) (k : Fin 4) : R := (((![1, 1, 1, u4] : Fin 4 → Rˣ) k ^ m : Rˣ) : R)

theorem tmat_zpow_coe (m : ℤ) : ((tmat ^ m : Matˣ) : Mat) = Matrix.diagonal (dd m) := by
  rw [tmat, ← map_zpow, ← map_zpow]
  rfl

theorem dd_mul_neg (m : ℤ) (k : Fin 4) : dd m k * dd (-m) k = 1 := by
  simp only [dd, ← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one]

theorem conj_E (m : ℤ) (i j : Fin 4) (h : i ≠ j) (c : R) :
    MulAut.conj (tmat ^ m) (E i j h c) = E i j h (dd m i * c * dd (-m) j) := by
  apply Units.ext
  have hinv : (((tmat ^ m)⁻¹ : Matˣ) : Mat) = Matrix.diagonal (dd (-m)) := by
    rw [← zpow_neg, tmat_zpow_coe]
  simp only [MulAut.conj_apply, Units.val_mul, hinv, tmat_zpow_coe]
  ext a b
  simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬ (i = a ∧ j = a) := fun h' => h (h'.1.trans h'.2.symm)
    simp [this, dd_mul_neg]
  · by_cases hia : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := hia
      simp [hab]
    · simp [hab, hia]

theorem conj_conj (p q : ℤ) (g : Matˣ) :
    MulAut.conj (tmat ^ p) (MulAut.conj (tmat ^ q) g) = MulAut.conj (tmat ^ (p + q)) g := by
  simp only [MulAut.conj_apply, zpow_add]
  group

theorem dd_of_ne (m : ℤ) (k : Fin 4) (hk : k ≠ 3) : dd m k = 1 := by
  fin_cases k <;> simp_all [dd]

theorem dd_int (n : ℤ) (hn : 0 ≤ n) (k : Fin 4) : ∃ z : ℤ, dd n k = z := by
  by_cases hk : k = 3
  · subst hk
    refine ⟨4 ^ n.toNat, ?_⟩
    have hu : ((u4 : Rˣ) : R) = 4 := IsUnit.unit_spec _
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp [dd, hu]
  · exact ⟨1, by rw [dd_of_ne _ _ hk]; simp⟩

/-- Integral elementary matrices `E_ij(m)`, `m ∈ ℤ`, `i ≠ 3`. -/
def gensI : Set Matˣ := {g | ∃ i j : Fin 4, ∃ h : i ≠ j, ∃ m : ℤ, i ≠ 3 ∧ g = E i j h (m : R)}

def Isub : Subgroup Matˣ := Subgroup.closure gensI

/-- Elementary matrices over `ℤ`. -/
def EZ (i j : Fin 4) (h : i ≠ j) (c : ℤ) : (Matrix (Fin 4) (Fin 4) ℤ)ˣ :=
  ⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
    by rw [Matrix.transvection_mul_transvection_same (h := h)]; simp,
    by rw [Matrix.transvection_mul_transvection_same (h := h)]; simp⟩

def iota : (Matrix (Fin 4) (Fin 4) ℤ)ˣ →* Matˣ :=
  Units.map (Int.castRingHom R).mapMatrix.toMonoidHom

theorem Isub_le : Isub ≤ iota.range := by
  rw [Isub, Subgroup.closure_le]
  rintro g ⟨i, j, h, m, _, rfl⟩
  refine ⟨EZ i j h m, ?_⟩
  apply Units.ext
  ext a b
  simp [iota, EZ, E, Matrix.transvection, Matrix.single_apply, Matrix.one_apply]

/-- Elements of `G`, untwisted by `t`, become integral after conjugating by large powers. -/
def Tsub : Subgroup Amb where
  carrier := {x | ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
    MulAut.conj (tmat ^ (-n)) (x.1 * tmat ^ (-(Multiplicative.toAdd x.2))) ∈ Isub}
  one_mem' := ⟨0, fun n _ => by simp [Subgroup.one_mem]⟩
  mul_mem' := by
    rintro x y ⟨Na, ha⟩ ⟨Nb, hb⟩
    refine ⟨max Na (Nb + Multiplicative.toAdd x.2), fun n hn => ?_⟩
    have e : (x * y).1 * tmat ^ (-(Multiplicative.toAdd (x * y).2)) =
        (x.1 * tmat ^ (-(Multiplicative.toAdd x.2))) *
          MulAut.conj (tmat ^ (Multiplicative.toAdd x.2))
            (y.1 * tmat ^ (-(Multiplicative.toAdd y.2))) := by
      simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, MulAut.conj_apply, neg_add, zpow_add]
      group
    rw [e, map_mul, conj_conj]
    refine Subgroup.mul_mem _ (ha n (le_of_max_le_left hn)) ?_
    have := hb (n - Multiplicative.toAdd x.2) (by have := le_of_max_le_right hn; omega)
    convert this using 3
    ring
  inv_mem' := by
    rintro x ⟨Na, ha⟩
    refine ⟨Na - Multiplicative.toAdd x.2, fun n hn => ?_⟩
    have e : x⁻¹.1 * tmat ^ (-(Multiplicative.toAdd x⁻¹.2)) =
        MulAut.conj (tmat ^ (-(Multiplicative.toAdd x.2)))
          (x.1 * tmat ^ (-(Multiplicative.toAdd x.2)))⁻¹ := by
      simp only [Prod.fst_inv, Prod.snd_inv, toAdd_inv, MulAut.conj_apply, neg_neg]
      group
    rw [e, conj_conj, map_inv]
    refine Subgroup.inv_mem _ ?_
    have := ha (n + Multiplicative.toAdd x.2) (by omega)
    convert this using 3
    ring

theorem Gsub_le_T : Gsub ≤ Tsub := by
  rw [Gsub, Subgroup.closure_le]
  rintro x (⟨i, j, h, hi, rfl⟩ | hx)
  · refine ⟨0, fun n hn => ?_⟩
    simp only [toAdd_one, neg_zero, zpow_zero, mul_one, conj_E, neg_neg]
    rw [dd_of_ne _ _ hi, one_mul]
    obtain ⟨z, hz⟩ := dd_int n hn j
    rw [hz]
    exact Subgroup.subset_closure ⟨i, j, h, 3 * z, hi, by push_cast; rfl⟩
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨0, fun n _ => ?_⟩
    simp [Subgroup.one_mem]

/-- The kernel `3ℤ[1/2]³ ⋊ E₃(3)` is not finitely generated (unbounded powers of `4` in the
denominators of the translation column). -/
theorem phi_ker_not_fg : ¬ phi.ker.FG := by
  rintro ⟨S, hS⟩
  have hmem : ∀ s : Gp, s ∈ phi.ker → ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      MulAut.conj (tmat ^ (-n)) (s : Amb).1 ∈ Isub := by
    intro s hs
    obtain ⟨N, hN⟩ := Gsub_le_T s.2
    have h2 : (s : Amb).2 = 1 := hs
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    simpa [h2] using this
  have hbound : ∀ T : Finset Gp, (∀ s ∈ T, s ∈ phi.ker) → ∃ N : ℤ, ∀ s ∈ T, ∀ n : ℤ,
      N ≤ n → MulAut.conj (tmat ^ (-n)) (s : Amb).1 ∈ Isub := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a T _ ih =>
      intro hT
      obtain ⟨N1, h1⟩ := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
      obtain ⟨N2, h2⟩ := hmem a (hT a (Finset.mem_insert_self a T))
      refine ⟨max N1 N2, fun s hs n hn => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact h2 n (le_of_max_le_right hn)
      · exact h1 s hs n (le_of_max_le_left hn)
  have hSk : ∀ s ∈ S, s ∈ phi.ker := fun s hs => hS ▸ Subgroup.subset_closure hs
  obtain ⟨N, hN⟩ := hbound S hSk
  let B : Subgroup Gp :=
    { carrier := {x | (x : Amb).2 = 1 ∧
        ∀ n : ℤ, N ≤ n → MulAut.conj (tmat ^ (-n)) (x : Amb).1 ∈ Isub}
      one_mem' := ⟨rfl, fun n _ => by simp [Subgroup.one_mem]⟩
      mul_mem' := by
        rintro x y ⟨hx2, hx⟩ ⟨hy2, hy⟩
        refine ⟨by simp [hx2, hy2], fun n hn => ?_⟩
        simp only [Subgroup.coe_mul, Prod.fst_mul, map_mul]
        exact Subgroup.mul_mem _ (hx n hn) (hy n hn)
      inv_mem' := by
        rintro x ⟨hx2, hx⟩
        refine ⟨by simp [hx2], fun n hn => ?_⟩
        simp only [Subgroup.coe_inv, Prod.fst_inv, map_inv]
        exact Subgroup.inv_mem _ (hx n hn) }
  have hker : phi.ker ≤ B := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    exact ⟨MonoidHom.mem_ker.mp (hSk s hs), hN s hs⟩
  let M : ℤ := max N 0 + 1
  let e : Gp := ⟨(E 0 3 (by decide) 3, 1),
    Subgroup.subset_closure (Or.inl ⟨0, 3, by decide, by decide, rfl⟩)⟩
  let w : Gp := tG ^ M * e * tG ^ (-M)
  have hwk : w ∈ phi.ker := by
    rw [MonoidHom.mem_ker]
    have he : phi e = 1 := rfl
    simp only [w, map_mul, map_zpow, he, mul_one]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  have hw := (hker hwk).2 (M - 1) (by omega)
  have hw1 : (w : Amb).1 = MulAut.conj (tmat ^ M) (E 0 3 (by decide) 3) := by
    simp only [w, e, tG, Subgroup.coe_mul, Subgroup.coe_zpow, Prod.fst_mul,
      MulAut.conj_apply, zpow_neg, Subgroup.coe_inv, Prod.fst_inv]
    rfl
  rw [hw1, conj_conj, conj_E] at hw
  have hexp : -(M - 1) + M = 1 := by ring
  rw [hexp, dd_of_ne _ _ (by decide), one_mul] at hw
  obtain ⟨g, hg⟩ := Isub_le hw
  have hent := congrArg (fun u : Matˣ => (u : Mat) 0 3) hg
  simp only [iota, Units.coe_map, MonoidHom.coe_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    eq_intCast, E, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply] at hent
  have h4 : dd 1 3 * dd (-1) 3 = 1 := dd_mul_neg 1 3
  have hd1 : dd 1 3 = 4 := by
    have hu : ((u4 : Rˣ) : R) = 4 := IsUnit.unit_spec _
    simp [dd, hu]
  rw [hd1] at h4
  have key : (((4 * (g : Matrix (Fin 4) (Fin 4) ℤ) 0 3 : ℤ)) : R) = ((3 : ℤ) : R) := by
    push_cast
    simp at hent
    rw [hent, ← mul_assoc, mul_comm (4 : R) 3, mul_assoc, h4, mul_one]
  have := Int.cast_injective key
  omega

theorem E_mul (i j : Fin 4) (h : i ≠ j) (a b : R) : E i j h a * E i j h b = E i j h (a + b) := by
  apply Units.ext
  simp only [E, Units.val_mul]
  rw [Matrix.transvection_mul_transvection_same (h := h)]

theorem E_inv (i j : Fin 4) (h : i ≠ j) (a : R) : (E i j h a)⁻¹ = E i j h (-a) := by
  rw [inv_eq_iff_mul_eq_one, E_mul]
  apply Units.ext
  simp [E]

theorem E_zpow (i j : Fin 4) (h : i ≠ j) (a : R) (c : ℤ) : (E i j h a) ^ c = E i j h (c * a) := by
  induction c using Int.induction_on with
  | zero => apply Units.ext; simp [E]
  | succ k ih => rw [zpow_add_one, ih, E_mul]; push_cast; ring_nf
  | pred k ih => rw [zpow_sub_one, ih, E_inv, E_mul]; push_cast; ring_nf

theorem E_comm (i k j : Fin 4) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : R) :
    E i k hik a * E k j hkj b * (E i k hik a)⁻¹ * (E k j hkj b)⁻¹ = E i j hij (a * b) := by
  rw [E_inv, E_inv]
  apply Units.ext
  simp only [E, Units.val_mul, Matrix.transvection]
  have hki : k ≠ i := hik.symm
  have hjk : j ≠ k := hkj.symm
  have hji : j ≠ i := hij.symm
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne (h := hki), Matrix.single_mul_single_of_ne (h := hji),
    Matrix.single_mul_single_of_ne (h := hjk), Matrix.single_mul_single_of_ne (h := hik),
    zero_mul, mul_zero, add_zero, zero_add]
  have z1 : ∀ c d : R, Matrix.single i k c * Matrix.single i k d = 0 := fun c d =>
    Matrix.single_mul_single_of_ne (h := hki) ..
  have z2 : ∀ c d : R, Matrix.single k j c * Matrix.single i k d = 0 := fun c d =>
    Matrix.single_mul_single_of_ne (h := hji) ..
  have z3 : ∀ c d : R, Matrix.single i j c * Matrix.single i k d = 0 := fun c d =>
    Matrix.single_mul_single_of_ne (h := hji) ..
  have z4 : ∀ c d : R, Matrix.single k j c * Matrix.single k j d = 0 := fun c d =>
    Matrix.single_mul_single_of_ne (h := hjk) ..
  have z5 : ∀ c d : R, Matrix.single i j c * Matrix.single k j d = 0 := fun c d =>
    Matrix.single_mul_single_of_ne (h := hjk) ..
  simp only [z1, z2, z3, z4, z5, zero_mul, add_zero]
  ext x y
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp_all <;> ring

/-- Elementary matrices with disjoint indices commute. -/
theorem E_comm_disjoint (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hli : l ≠ i) (a b : R) : E i j hij a * E k l hkl b = E k l hkl b * E i j hij a := by
  apply Units.ext
  simp only [E, Units.val_mul, Matrix.transvection]
  have z1 : Matrix.single i j a * Matrix.single k l b = 0 :=
    Matrix.single_mul_single_of_ne (h := hjk) ..
  have z2 : Matrix.single k l b * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (h := hli) ..
  simp only [add_mul, mul_add, one_mul, mul_one, z1, z2, add_zero]
  abel

/-- Steinberg relation in conjugation form: `E_ij(a) E_jk(b) E_ij(a)⁻¹ = E_jk(b) E_ik(ab)`. -/
theorem E_conj_shared (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    E i j hij a * E j k hjk b * (E i j hij a)⁻¹ = E j k hjk b * E i k hik (a * b) := by
  have h := E_comm i j k hij hjk hik a b
  have hc : E i k hik (a * b) * E j k hjk b = E j k hjk b * E i k hik (a * b) :=
    E_comm_disjoint i k j k hik hjk (Ne.symm hjk) (Ne.symm hik) _ _
  rw [← hc, ← h]
  group

theorem E_memG (i j : Fin 4) (h : i ≠ j) (hi : i ≠ 3) (c : ℤ) (hc : (3 : ℤ) ∣ c) :
    ((E i j h (c : R), 1) : Amb) ∈ Gsub := by
  obtain ⟨d, rfl⟩ := hc
  have hg : ((E i j h 3, 1) : Amb) ∈ Gsub := Subgroup.subset_closure (Or.inl ⟨i, j, h, hi, rfl⟩)
  have := Subgroup.zpow_mem _ hg d
  convert this using 1
  refine Prod.ext ?_ ?_
  · change E i j h (((3 * d : ℤ)) : R) = (E i j h 3) ^ d
    rw [E_zpow]
    push_cast
    ring_nf
  · change (1 : Multiplicative ℤ) = 1 ^ d
    simp

theorem exists_third (i j : Fin 4) : ∃ k : Fin 4, k ≠ 3 ∧ k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

theorem three_dvd (n : ℕ) (c : ℤ) : (3 : ℤ) ∣ 3 ^ (2 ^ n) * c :=
  Dvd.dvd.mul_right (dvd_pow_self 3 (pow_ne_zero n (by norm_num))) c

/-- Level `3^(2^n)` elementary matrices (including translations) lie in `G^(n)`. -/
theorem elem_derived (n : ℕ) : ∀ (i j : Fin 4) (h : i ≠ j) (hi : i ≠ 3) (c : ℤ),
    (⟨(E i j h ((3 ^ (2 ^ n) * c : ℤ) : R), 1), E_memG i j h hi _ (three_dvd n c)⟩ : Gp) ∈
      derivedSeries Gp n := by
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro i j h hi c
    obtain ⟨k, hk3, hki, hkj⟩ := exists_third i j
    have ha := ih i k (Ne.symm hki) hi 1
    have hb := ih k j hkj hk3 c
    have hc := Subgroup.commutator_mem_commutator ha hb
    rw [← derivedSeries_succ] at hc
    convert hc using 1
    apply Subtype.ext
    simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.fst_inv]
      rw [E_comm i k j (Ne.symm hki) hkj h]
      congr 1
      push_cast
      rw [pow_succ 2 n, pow_mul]
      ring
    · simp

/-- Level-`3^M` elementary matrices of `G` (both the `SL₃` part and the translations). -/
def ElemSet (M : ℕ) : Set Gp :=
  {y | ∃ (i j : Fin 4) (h : i ≠ j), i ≠ 3 ∧ ∃ c : ℤ, (y : Amb) = (E i j h ((3 ^ M * c : ℤ) : R), 1)}


-- Integral row reduction and Mennicke symbols, following Andrew Putman,
-- The congruence subgroup problem for SL_n(Z), sections 2-5.
abbrev ZM := Matrix (Fin 3) (Fin 3) ℤ
abbrev U3 := ZMˣ

def m3 (a b c d e f g h i : ℤ) : ZM := !![a,b,c;d,e,f;g,h,i]

theorem mm (a b c d e f g h i j k l m n o p q r : ℤ) :
    m3 a b c d e f g h i * m3 j k l m n o p q r =
      m3 (a*j+b*m+c*p) (a*k+b*n+c*q) (a*l+b*o+c*r)
         (d*j+e*m+f*p) (d*k+e*n+f*q) (d*l+e*o+f*r)
         (g*j+h*m+i*p) (g*k+h*n+i*q) (g*l+h*o+i*r) := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [m3, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

theorem mone : (1 : ZM) = m3 1 0 0 0 1 0 0 0 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [m3]

def tr (i j : Fin 3) (c : ℤ) (h : i ≠ j := by decide) : U3 :=
  ⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
    by rw [Matrix.transvection_mul_transvection_same (h := h)]; simp,
    by rw [Matrix.transvection_mul_transvection_same (h := h)]; simp⟩

theorem tr_inv (i j : Fin 3) (c : ℤ) (h : i ≠ j) : (tr i j c h)⁻¹ = tr i j (-c) h :=
  Units.ext rfl

theorem v01 (z : ℤ) : (↑(tr 0 1 z) : ZM) = m3 1 z 0 0 1 0 0 0 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [tr, Matrix.transvection, m3]

theorem v02 (z : ℤ) : (↑(tr 0 2 z) : ZM) = m3 1 0 z 0 1 0 0 0 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [tr, Matrix.transvection, m3]

theorem v10 (z : ℤ) : (↑(tr 1 0 z) : ZM) = m3 1 0 0 z 1 0 0 0 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [tr, Matrix.transvection, m3]

theorem v12 (z : ℤ) : (↑(tr 1 2 z) : ZM) = m3 1 0 0 0 1 z 0 0 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [tr, Matrix.transvection, m3]

theorem v20 (z : ℤ) : (↑(tr 2 0 z) : ZM) = m3 1 0 0 0 1 0 z 0 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [tr, Matrix.transvection, m3]

theorem v21 (z : ℤ) : (↑(tr 2 1 z) : ZM) = m3 1 0 0 0 1 0 0 z 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [tr, Matrix.transvection, m3]

def bl (a b c d : ℤ) (h : a*d-b*c = 1) : U3 :=
  ⟨m3 a b 0 c d 0 0 0 1, m3 d (-b) 0 (-c) a 0 0 0 1,
    by rw [mm, mone]; congr 1 <;> first | ring1 | linear_combination h,
    by rw [mm, mone]; congr 1 <;> first | ring1 | linear_combination h⟩

theorem vb (a b c d : ℤ) (h : a*d-b*c = 1) :
    (↑(bl a b c d h) : ZM) = m3 a b 0 c d 0 0 0 1 := rfl

def rot := tr 2 0 1 * tr 0 2 (-1) * tr 2 0 1
def turn := rot * (tr 2 1 1 * tr 1 2 (-1) * tr 2 1 1)

theorem vr : (↑rot : ZM) = m3 0 0 (-1) 0 1 0 1 0 0 := by
  simp only [rot, Units.val_mul, v20, v02, mm]
  norm_num

theorem vt : (↑turn : ZM) = m3 0 (-1) 0 0 0 (-1) 1 0 0 := by
  simp only [turn, vr, Units.val_mul, v21, v12, mm]
  norm_num

section
variable {D : Type} [Group D] {L : ℤ} {f : U3 →* D}

def Kills (L : ℤ) (f : U3 →* D) : Prop :=
  ∀ (i j : Fin 3) (h : i ≠ j) (z : ℤ), L ∣ z → f (tr i j z h) = 1

def Symb (L : ℤ) (f : U3 →* D) (a b : ℤ) (x : D) : Prop :=
  L ∣ a-1 ∧ L ∣ b ∧ ∃ c d : ℤ, ∃ h : a*d-b*c = 1, L ∣ c ∧ L ∣ d-1 ∧ f (bl a b c d h) = x

variable {a b c d e : ℤ} {x y : D}

theorem bc (hf : Kills L f) (ha : L ∣ a-1) (hb : L ∣ b) (hc : L ∣ c) (hd : L ∣ d-1)
    (h : a*d-b*c = 1) (t : ℤ) :
    Commute (f (bl a b c d h)) (f (tr 0 2 t)) ∧
    Commute (f (bl a b c d h)) (f (tr 1 2 t)) ∧
    Commute (f (bl a b c d h)) (f (tr 2 0 t)) ∧
    Commute (f (bl a b c d h)) (f (tr 2 1 t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : bl a b c d h * tr 0 2 t = tr 0 2 ((a-1)*t) * tr 1 2 (c*t) * tr 0 2 t * bl a b c d h := by
      apply Units.ext
      simp only [Units.val_mul, vb, v02, v12, mm]
      congr 1 <;> ring
    simpa only [Commute, SemiconjBy, map_mul, hf _ _ _ _ (ha.mul_right t), hf _ _ _ _ (hc.mul_right t), one_mul, mul_one] using congrArg f he
  · have he : bl a b c d h * tr 1 2 t = tr 0 2 (b*t) * tr 1 2 ((d-1)*t) * tr 1 2 t * bl a b c d h := by
      apply Units.ext
      simp only [Units.val_mul, vb, v02, v12, mm]
      congr 1 <;> ring
    simpa only [Commute, SemiconjBy, map_mul, hf _ _ _ _ (hb.mul_right t), hf _ _ _ _ (hd.mul_right t), one_mul, mul_one] using congrArg f he
  · have he : bl a b c d h * tr 2 0 t = tr 2 0 t * bl a b c d h * tr 2 0 ((a-1)*(-t)) * tr 2 1 (b*(-t)) := by
      apply Units.ext
      simp only [Units.val_mul, vb, v20, v21, mm]
      congr 1 <;> ring
    simpa only [Commute, SemiconjBy, map_mul, hf _ _ _ _ (ha.mul_right (-t)), hf _ _ _ _ (hb.mul_right (-t)), one_mul, mul_one] using congrArg f he
  · have he : bl a b c d h * tr 2 1 t = tr 2 1 t * bl a b c d h * tr 2 0 (c*(-t)) * tr 2 1 ((d-1)*(-t)) := by
      apply Units.ext
      simp only [Units.val_mul, vb, v20, v21, mm]
      congr 1 <;> ring
    simpa only [Commute, SemiconjBy, map_mul, hf _ _ _ _ (hc.mul_right (-t)), hf _ _ _ _ (hd.mul_right (-t)), one_mul, mul_one] using congrArg f he

theorem br (hf : Kills L f) (ha : L ∣ a-1) (hb : L ∣ b) (hc : L ∣ c) (hd : L ∣ d-1)
    (h : a*d-b*c = 1) :
    Commute (f (bl a b c d h)) (f rot) ∧ Commute (f (bl a b c d h)) (f turn) := by
  have H := bc hf ha hb hc hd h
  have hr : Commute (f (bl a b c d h)) (f rot) := by
    simp only [rot, map_mul]
    exact (((H 1).2.2.1.mul_right (H (-1)).1).mul_right (H 1).2.2.1)
  refine ⟨hr, ?_⟩
  simp only [turn, map_mul]
  exact hr.mul_right (((H 1).2.2.2.mul_right (H (-1)).2.1).mul_right (H 1).2.2.2)

theorem Symb.shift (hf : Kills L f) (s : Symb L f a b x) (t : ℤ) :
    Symb L f (a + t*b) b x := by
  obtain ⟨ha,hb,c,d,h,hc,hd,rfl⟩ := s
  have H := bc hf ha hb hc hd h
  have co : Commute (f (bl a b c d h)) (f (tr 1 0 t)) := by
    have e : tr 1 0 t = tr 1 2 t * tr 2 0 1 * tr 1 2 (-t) * tr 2 0 (-1) := by
      apply Units.ext
      simp only [Units.val_mul, v10, v12, v20, mm]
      congr 1 <;> ring
    rw [e, map_mul, map_mul, map_mul]
    exact (((H t).2.1.mul_right (H 1).2.2.1).mul_right (H (-t)).2.1).mul_right (H (-1)).2.2.1
  have he : (a+t*b)*(d-t*b)-b*(c+t*(d-a)-t^2*b) = 1 := by linear_combination h
  refine ⟨by rw [show a+t*b-1 = a-1+t*b by ring]; exact dvd_add ha (hb.mul_left _),
    hb, _, _, he, ?_, ?_, ?_⟩
  · exact dvd_sub (dvd_add hc ((show L ∣ d-a by
      rw [show d-a = (d-1)-(a-1) by ring]; exact dvd_sub hd ha).mul_left _)) (hb.mul_left _)
  · rw [show d-t*b-1 = d-1-t*b by ring]; exact dvd_sub hd (hb.mul_left _)
  · have ee : tr 1 0 t * bl _ _ _ _ he = bl a b c d h * tr 1 0 t := by
      apply Units.ext
      simp only [Units.val_mul, vb, v10, mm]
      congr 1 <;> ring
    apply mul_left_cancel (a := f (tr 1 0 t))
    rw [← map_mul, ee, map_mul, co.eq]

theorem Symb.move (hf : Kills L f) (s : Symb L f a b x) {t : ℤ} (ht : L ∣ t) :
    Symb L f a (b + t*a) x := by
  obtain ⟨ha,hb,c,d,h,hc,hd,rfl⟩ := s
  have he : a*(d+t*c)-(b+t*a)*c = 1 := by linear_combination h
  refine ⟨ha, dvd_add hb (ht.mul_right _), _, _, he, hc, ?_, ?_⟩
  · rw [show d+t*c-1 = d-1+t*c by ring]; exact dvd_add hd (hc.mul_left _)
  · have ee : bl _ _ _ _ he = bl a b c d h * tr 0 1 t := by
      apply Units.ext
      simp only [Units.val_mul, vb, v01, mm]
      congr 1 <;> ring
    rw [ee, map_mul, hf _ _ _ _ ht, mul_one]

theorem Symb.prod (hf : Kills L f) (s : Symb L f a b x) (s' : Symb L f a e y) :
    Symb L f a (b*e) (x*y) := by
  obtain ⟨ha,hb,c,d,h,hc,hd,rfl⟩ := s
  obtain ⟨_,he,g,k,j,hg,hk,rfl⟩ := s'
  have H : a*(d-b*c*k)-b*e*(-c*g) = 1 := by linear_combination h - b*c*j
  have hd' : L ∣ d-b*c*k-1 := by
    rw [show d-b*c*k-1 = d-1-b*c*k by ring]
    exact dvd_sub hd ((hb.mul_right c).mul_right k)
  have hc' : L ∣ -c*g := (dvd_neg.mpr hc).mul_right g
  refine ⟨ha,hb.mul_right e,_,_,H,hc',hd',?_⟩
  have eq : tr 1 0 (-(c*k)) * tr 2 0 e * tr 0 2 g * bl a b c d h *
      turn * bl a e g k j =
      rot * bl _ _ _ _ H * rot⁻¹ * tr 0 1 b * turn := by
    have ri : (↑(rot⁻¹) : ZM) = m3 0 0 1 0 1 0 (-1) 0 0 := by
      apply_fun (fun z : ZM => (rot : ZM) * z)
      · dsimp only; rw [Units.mul_inv, vr, mm, mone]; norm_num
      · exact fun _ _ h1 => by simpa using congrArg (fun z : ZM => (↑rot⁻¹ : ZM) * z) h1
    apply Units.ext
    simp only [Units.val_mul, vb, v10, v20, v02, v01, vt, vr, ri, mm]
    congr 1 <;> first | ring1 | linear_combination -j | linear_combination j |
      linear_combination e*j | linear_combination -e*j |
      linear_combination c*k*j
  have h1 := (br hf ha he hg hk j).2
  have h2 := (br hf ha (hb.mul_right e) hc' hd' H).1
  have hh := congrArg f eq
  simp only [map_mul, map_inv, hf _ _ _ _ (dvd_neg.mpr (hc.mul_right k)), hf _ _ _ _ he,
    hf _ _ _ _ hg, hf _ _ _ _ hb, one_mul, mul_one, ← h2.eq, mul_inv_cancel_right,
    mul_assoc (f (bl a b c d h)), ← h1.eq] at hh
  exact (mul_right_cancel (by rw [mul_assoc]; exact hh)).symm

theorem Symb.pow (hf : Kills L f) (s : Symb L f a b x) {n : ℕ} (hn : 0 < n) :
    Symb L f a (b^n) (x^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simpa [h] using s
    · rw [pow_succ, pow_succ]; exact Symb.prod hf (ih (by omega)) s

theorem Symb.triv (hf : Kills L f) (s : Symb L f 1 b x) : x = 1 := by
  obtain ⟨_,hb,c,d,h,hc,_,rfl⟩ := s
  have he : bl 1 b c d h = tr 1 0 c * tr 0 1 b := by
    apply Units.ext
    simp only [Units.val_mul, vb, v10, v01, mm]
    congr 1 <;> first | ring1 | linear_combination h
  rw [he, map_mul, hf _ _ _ _ hc, hf _ _ _ _ hb, one_mul]

theorem primeStep (h : IsCoprime a b) (hb : b ≠ 0) :
    ∃ p : ℕ, 2 < p ∧ p.Prime ∧ ∃ t : ℤ, (p : ℤ) = a+t*b := by
  have hc : IsCoprime a (b.natAbs : ℤ) :=
    h.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr (dvd_refl b))
  obtain ⟨p,hp,hpr,hcon⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2
    (Int.natAbs_ne_zero.mpr hb) hc
  obtain ⟨t,ht⟩ := Int.natAbs_dvd.mp hcon.symm.dvd
  exact ⟨p,hp,hpr,t,by linear_combination ht⟩

theorem Symb.coprime (s : Symb L f a b x) : IsCoprime a b := by
  obtain ⟨_,_,c,d,h,_⟩ := s
  exact ⟨d,-c,by linear_combination h⟩

theorem Symb.sign (hf : Kills L f) (s : Symb L f a b x) (u : ℤ)
    (hu : u^2 = 1) (h : a ∣ b-u) : x = 1 := by
  obtain ⟨k,hk⟩ := h
  have ha := s.1
  have hb := s.2.1
  have ht : L ∣ -(b+k*(1-a)) := dvd_neg.mpr
    (dvd_add hb ((dvd_sub_comm.mp ha).mul_left _))
  have S := Symb.move hf s ht
  rw [show b + -(b+k*(1-a))*a = u*(1-a) by linear_combination (1-a)*hk] at S
  have T := Symb.shift hf S u
  rw [show a + u*(u*(1-a)) = 1 by linear_combination (1-a)*hu] at T
  exact Symb.triv hf T

theorem Symb.fermat (hf : Kills L f) (s : Symb L f a b x)
    {p : ℕ} (hp : p.Prime) (h : a = p ∨ a = -(p : ℤ)) {n : ℕ}
    (hn : 0 < n) (he : n = p-1 ∨ n*2 = p-1) : x^n = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : (a : ZMod p) = 0 := by rcases h with rfl|rfl <;> simp
  have hb : (b : ZMod p) ≠ 0 := by
    intro hb
    obtain ⟨i,j,hij⟩ := s.coprime
    have heq := congrArg (Int.castRingHom (ZMod p)) hij
    simp [ha,hb] at heq
  have heq : ((b : ZMod p)^n)^2 = 1 := by
    rcases he with he|he
    · rw [he, ZMod.pow_card_sub_one_eq_one hb, one_pow]
    · rw [← pow_mul, he, ZMod.pow_card_sub_one_eq_one hb]
  have hh (u : ℤ) (hu : u^2 = 1) (he : (b : ZMod p)^n = u) : x^n = 1 := by
    apply Symb.sign hf (Symb.pow hf s hn) u hu
    have hd : (p : ℤ) ∣ b^n-u := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr he
    rcases h with rfl|rfl
    · exact hd
    · exact neg_dvd.mpr hd
  rcases sq_eq_one_iff.mp heq with h|h
  · exact hh 1 (by decide) (by simpa using h)
  · exact hh (-1) (by decide) (by simpa using h)

theorem Symb.killNZ (hf : Kills L f) (s : Symb L f a b x) (hb : b ≠ 0) : x = 1 := by
  obtain ⟨p,hp,pp,t,ht⟩ := primeStep s.coprime hb
  have sp := Symb.shift hf s t
  rw [← ht] at sp
  have pc : IsCoprime (p : ℤ) ((p : ℤ)-1) := ⟨1,-1,by ring⟩
  obtain ⟨q,hq,pq,u,hu⟩ := primeStep (sp.coprime.mul_right pc).neg_left
    (mul_ne_zero hb (by omega))
  have sq := Symb.shift hf sp (-(u*(p-1 : ℤ)))
  rw [show (p : ℤ) + -(u*(p-1 : ℤ))*b = -(q : ℤ) by linear_combination hu] at sq
  have xp := Symb.fermat hf sp pp (Or.inl rfl) (n := p-1) (by omega) (Or.inl rfl)
  have xq := Symb.fermat hf sq pq (Or.inr rfl) (n := q-1) (by omega) (Or.inl rfl)
  have xsq : x^2 = 1 := by
    have hp' : x ^ ((p : ℤ)-1) = 1 := by
      rw [show (p : ℤ)-1 = ((p-1 : ℕ) : ℤ) by omega, zpow_natCast, xp]
    have hq' : x ^ ((q : ℤ)-1) = 1 := by
      rw [show (q : ℤ)-1 = ((q-1 : ℕ) : ℤ) by omega, zpow_natCast, xq]
    have id : (2 : ℤ) = ((p : ℤ)-1)*(u*b-1) - ((q : ℤ)-1) := by linear_combination hu
    change x^(2 : ℕ) = 1
    rw [← zpow_natCast, Nat.cast_ofNat, id, zpow_sub, zpow_mul, hp', hq', one_zpow, inv_one, mul_one]
  have oddkill (n : ℕ) (hn : n % 2 = 1) (hc : x^n = 1) : x = 1 := by
    rw [show n = 2*(n/2)+1 by omega, pow_succ, pow_mul, xsq, one_pow, one_mul] at hc
    exact hc
  have po := pp.eq_two_or_odd
  by_cases h : p % 4 = 3
  · exact oddkill ((p-1)/2) (by omega) (Symb.fermat hf sp pp (Or.inl rfl) (by omega)
      (Or.inr (by omega)))
  · have h4 : 4 ∣ (p : ℤ)-1 := by omega
    have hh : 4 ∣ (q : ℤ)+p := by
      rw [show (q : ℤ)+p = u * (b * (p-1 : ℤ)) by linear_combination hu]; exact (h4.mul_left b).mul_left u
    exact oddkill ((q-1)/2) (by omega) (Symb.fermat hf sq pq (Or.inr rfl) (by omega)
      (Or.inr (by omega)))

theorem Symb.kill (hf : Kills L f) (hl : L ≠ 0) (s : Symb L f a b x) : x = 1 := by
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by
      obtain ⟨r,t,h⟩ := s.coprime
      intro hh
      simp [hh] at h
    exact Symb.killNZ hf (Symb.move hf s (dvd_refl L)) (by simpa using mul_ne_zero hl ha)
  exact Symb.killNZ hf s hb

theorem stable {r s t : ℤ} (hc : c ≠ 0) (hl : L ∣ c-1)
    (h : a*r+b*s+c*t = 1) : ∃ z : ℤ, IsCoprime (b+a*(L*z)) c := by
  refine ⟨1-b^c.natAbs.factorial, Int.isCoprime_iff_nat_coprime.mpr ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hm hn
  have : Fact p.Prime := ⟨hp⟩
  have zero (z : ℤ) (hz : p ∣ z.natAbs) : (z : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hz)
  have h1 := zero _ hm
  have h2 := zero _ hn
  push_cast at h1
  by_cases hb : (b : ZMod p) = 0
  · obtain ⟨u,hu⟩ := hl
    have h3 := congrArg (Int.castRingHom (ZMod p)) hu
    have h4 := congrArg (Int.castRingHom (ZMod p)) h
    simp [hb,h2] at h3 h4
    simp [hb, Nat.factorial_ne_zero] at h1
    rcases h1 with ha|ha
    · simp [ha] at h4
    · simp [ha] at h3
  · have hd : p-1 ∣ c.natAbs.factorial := Nat.dvd_factorial
      (by have := hp.one_lt; omega)
      (le_trans (Nat.sub_le _ _) (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hn))
    obtain ⟨k,hk⟩ := hd
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow] at h1
    simp [hb] at h1

def red3 (n : ℕ) : U3 →* (Matrix (Fin 3) (Fin 3) (ZMod n))ˣ :=
  Units.map (Int.castRingHom (ZMod n)).mapMatrix.toMonoidHom

theorem redKills (n : ℕ) : Kills n (red3 n) := by
  intro i j h z hz
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  apply Units.ext
  ext r s
  simp [red3, tr, Matrix.transvection, Matrix.single_apply, Matrix.one_apply, hz']

theorem redDvd {n : ℕ} {A : U3} (h : red3 n A = 1) (i j : Fin 3) :
    (n : ℤ) ∣ (A : ZM) i j - (1 : ZM) i j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he := congrArg (fun B : (Matrix (Fin 3) (Fin 3) (ZMod n))ˣ =>
    (B : Matrix (Fin 3) (Fin 3) (ZMod n)) i j) h
  simpa [red3, Matrix.one_apply, sub_eq_zero] using he

theorem raw3 (A : ZM) : A = m3 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1)
    (A 1 2) (A 2 0) (A 2 1) (A 2 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rowFix {n : ℕ} (hn : 2 < (n : ℤ)) (hf : Kills n f) (A : U3) (h : red3 n A = 1) :
    ∃ B : U3, red3 n B = 1 ∧ f B = f A ∧
      (B : ZM) 2 0 = 0 ∧ (B : ZM) 2 1 = 0 ∧ (B : ZM) 2 2 = 1 := by
  let a := (A : ZM) 2 0
  let b := (A : ZM) 2 1
  let c := (A : ZM) 2 2
  have ha : (n : ℤ) ∣ a := by simpa [a, Matrix.one_apply] using redDvd h 2 0
  have hb : (n : ℤ) ∣ b := by simpa [b, Matrix.one_apply] using redDvd h 2 1
  have hc : (n : ℤ) ∣ c-1 := by simpa [c] using redDvd h 2 2
  have cne : c ≠ 0 := by
    intro hh
    rw [hh, zero_sub, dvd_neg] at hc
    exact (not_le.mpr (by omega : 1 < (n : ℤ))) (Int.le_of_dvd (by decide) hc)
  let I : ZM := ↑A⁻¹
  have hh : a*I 0 2 + b*I 1 2 + c*I 2 2 = 1 := by
    have := congrArg (fun X : ZM => X 2 2) A.mul_inv
    simpa [a,b,c,I,Matrix.mul_apply, Fin.sum_univ_succ, add_assoc] using this
  obtain ⟨z,r,s,hrs⟩ := stable cne hc hh
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hc
  let u := (n : ℤ)*((1-j)*r)
  let v := (n : ℤ)*((1-j)*s)
  let w := b+a*(n*z)
  have hw : (n : ℤ) ∣ w := dvd_add hb (dvd_mul_of_dvd_right (dvd_mul_right _ _) a)
  have hu : a + w*u + c*v = n := by
    dsimp [w,u,v]
    linear_combination hj + (n : ℤ)*(1-j)*hrs
  let P := tr 0 1 (n*z) * tr 1 0 u * tr 2 0 v * tr 0 2 (-k) *
    tr 2 0 (-(n : ℤ)) * tr 2 1 (-w) * tr 0 2 k
  have hp {E : Type} [Group E] (g : U3 →* E) (hg : Kills n g) : g P = 1 := by
    have hki : tr 0 2 (-k) = (tr 0 2 k)⁻¹ := (tr_inv _ _ _ _).symm
    simp only [P, map_mul, hg _ _ _ _ (dvd_mul_right (n : ℤ) z),
      hg _ _ _ _ (show (n : ℤ) ∣ u from dvd_mul_right _ _),
      hg _ _ _ _ (show (n : ℤ) ∣ v from dvd_mul_right _ _),
      hg _ _ _ _ (dvd_neg.mpr (dvd_refl (n : ℤ))), hg _ _ _ _ (dvd_neg.mpr hw),
      hki, map_inv, one_mul, mul_one, inv_mul_cancel]
  refine ⟨A*P, by rw [map_mul,h,hp _ (redKills n),one_mul], by rw [map_mul,hp _ hf,mul_one], ?_⟩
  have ee : c + (n : ℤ)*(-k) = 1 := by linear_combination hk
  have hw' : a*(n*z)+b = w := by unfold w; ring
  have ee' : (n : ℤ)*(-k)+c = 1 := by linarith
  simp only [P, ← mul_assoc, Units.val_mul]
  rw [raw3 (A : ZM)]
  simp only [ v01, v10, v20, v02, v21,
    mm, mul_zero, mul_one, add_zero, zero_add, show (A : ZM) 2 0 = a from rfl,
    show (A : ZM) 2 1 = b from rfl, show (A : ZM) 2 2 = c from rfl, hw', hu, ee',
    one_mul, add_neg_cancel, zero_mul]
  exact ⟨rfl,rfl,rfl⟩

theorem congrKill {n : ℕ} (hn : 2 < (n : ℤ)) (hf : Kills n f) (A : U3)
    (h : red3 n A = 1) : f A = 1 := by
  obtain ⟨B,hr,hf',h0,h1,h2⟩ := rowFix hn hf A h
  let a := (B : ZM) 0 0
  let b := (B : ZM) 0 1
  let c := (B : ZM) 1 0
  let d := (B : ZM) 1 1
  let u := (B : ZM) 0 2
  let v := (B : ZM) 1 2
  have ha : (n : ℤ) ∣ a-1 := redDvd hr 0 0
  have hb : (n : ℤ) ∣ b := by simpa [b,Matrix.one_apply] using redDvd hr 0 1
  have hc : (n : ℤ) ∣ c := by simpa [c,Matrix.one_apply] using redDvd hr 1 0
  have hd : (n : ℤ) ∣ d-1 := redDvd hr 1 1
  have hu : (n : ℤ) ∣ u := by simpa [u,Matrix.one_apply] using redDvd hr 0 2
  have hv : (n : ℤ) ∣ v := by simpa [v,Matrix.one_apply] using redDvd hr 1 2
  have det : a*d-b*c = 1 := by
    have hdet : IsUnit (a*d-b*c) := by
      have H := (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit
      simpa [Matrix.det_fin_three,h0,h1,h2,a,b,c,d] using H
    rcases Int.isUnit_iff.mp hdet with good|bad
    · exact good
    have H : (n : ℤ) ∣ 2 := by
      rw [show (2 : ℤ) = b*c - ((a-1)*d + (d-1)) by linear_combination bad]
      exact dvd_sub (hb.mul_right c) (dvd_add (ha.mul_right d) hd)
    exact False.elim ((not_le.mpr hn) (Int.le_of_dvd (by decide) H))
  have hs : Symb n f a b (f (bl a b c d det)) := ⟨ha,hb,c,d,det,hc,hd,rfl⟩
  have he : B = tr 0 2 u * tr 1 2 v * bl a b c d det := by
    apply Units.ext
    rw [raw3 (B : ZM),h0,h1,h2]
    simp only [Units.val_mul, v02,v12,vb,mm, mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add]
    rfl
  rw [← hf',he,map_mul,map_mul,hf _ _ _ _ hu,hf _ _ _ _ hv,one_mul,one_mul]
  exact Symb.kill hf (by omega) hs

end
def rk (q a b c d e g : ℤ) : ZM :=
  m3 (1+q^2*a*d) (q^2*a*e) (q^2*a*g)
     (q^2*b*d) (1+q^2*b*e) (q^2*b*g)
     (q^2*c*d) (q^2*c*e) (1+q^2*c*g)

def HasMat (H : Subgroup U3) (A : ZM) := ∃ g ∈ H, (g : ZM) = A

theorem hasMul {H : Subgroup U3} {A B : ZM} (h : HasMat H A) (k : HasMat H B) :
    HasMat H (A*B) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := k
  exact ⟨x*y,H.mul_mem hx hy,rfl⟩

theorem hasFactor {H : Subgroup U3} {X Y : U3} {A : ZM} (h : X ∈ H) (k : Y ∈ H)
    (he : (X : ZM) = A * (Y : ZM)) : HasMat H A := by
  refine ⟨X*Y⁻¹,H.mul_mem h (H.inv_mem k),?_⟩
  rw [Units.val_mul, he, mul_assoc, Units.mul_inv, mul_one]

theorem rkAdd (q a b c d e g u v w : ℤ) (h : a*d+b*e+c*g = 0) :
    rk q a b c d e g * rk q a b c u v w = rk q a b c (d+u) (e+v) (g+w) := by
  unfold rk
  rw [mm]
  congr 1
  · linear_combination q^4*a*u*h
  · linear_combination q^4*a*v*h
  · linear_combination q^4*a*w*h
  · linear_combination q^4*b*u*h
  · linear_combination q^4*b*v*h
  · linear_combination q^4*b*w*h
  · linear_combination q^4*c*u*h
  · linear_combination q^4*c*v*h
  · linear_combination q^4*c*w*h

section
variable {H : Subgroup U3} {q : ℤ}
def HasLevel (q : ℤ) (H : Subgroup U3) : Prop :=
  ∀ (i j : Fin 3) (h : i ≠ j) (z : ℤ), tr i j (q*z) h ∈ H

theorem pair01 (h : HasLevel q H) (a b c t : ℤ) :
    HasMat H (rk q a b c (b*t) (-a*t) 0) := by
  have hX := H.mul_mem (h 0 2 (by decide) a) (h 1 2 (by decide) b)
  have hY := H.mul_mem (h 2 0 (by decide) (b*t)) (h 2 1 (by decide) (-a*t))
  have hZ := H.mul_mem (h 2 0 (by decide) ((1-q*c)*(b*t)))
    (h 2 1 (by decide) ((1-q*c)*(-a*t)))
  apply hasFactor (H.mul_mem hX hY) (H.mul_mem hZ hX)
  simp only [Units.val_mul,v02,v12,v20,v21,rk,mm]
  congr 1 <;> ring

theorem pair02 (h : HasLevel q H) (a b c t : ℤ) :
    HasMat H (rk q a b c (c*t) 0 (-a*t)) := by
  have hX := H.mul_mem (h 0 1 (by decide) a) (h 2 1 (by decide) c)
  have hY := H.mul_mem (h 1 0 (by decide) (c*t)) (h 1 2 (by decide) (-a*t))
  have hZ := H.mul_mem (h 1 0 (by decide) ((1-q*b)*(c*t)))
    (h 1 2 (by decide) ((1-q*b)*(-a*t)))
  apply hasFactor (H.mul_mem hX hY) (H.mul_mem hZ hX)
  simp only [Units.val_mul,v01,v21,v10,v12,rk,mm]
  congr 1 <;> ring

theorem pair12 (h : HasLevel q H) (a b c t : ℤ) :
    HasMat H (rk q a b c 0 (c*t) (-b*t)) := by
  have hX := H.mul_mem (h 1 0 (by decide) b) (h 2 0 (by decide) c)
  have hY := H.mul_mem (h 0 1 (by decide) (c*t)) (h 0 2 (by decide) (-b*t))
  have hZ := H.mul_mem (h 0 1 (by decide) ((1-q*a)*(c*t)))
    (h 0 2 (by decide) ((1-q*a)*(-b*t)))
  apply hasFactor (H.mul_mem hX hY) (H.mul_mem hZ hX)
  simp only [Units.val_mul,v10,v20,v01,v02,rk,mm]
  congr 1 <;> ring

theorem hasRank (h : HasLevel q H) (a b c d e g r s t : ℤ)
    (hz : a*d+b*e+c*g = 0) (ho : a*r+b*s+c*t = 1) :
    HasMat H (rk q a b c d e g) := by
  have hh := hasMul (pair01 h a b c (d*s-e*r)) (hasMul (pair02 h a b c (d*t-g*r))
    (pair12 h a b c (e*t-g*s)))
  rw [rkAdd _ _ _ _ _ _ _ _ _ _ (by ring), rkAdd _ _ _ _ _ _ _ _ _ _ (by ring)] at hh
  convert hh using 2
  · linear_combination r*hz - d*ho
  · linear_combination s*hz - e*ho
  · linear_combination t*hz - g*ho

theorem normalLevel (h : HasLevel q H) (i j : Fin 3) (hij : i ≠ j) (z : ℤ) :
    tr i j (q^2*z) hij ∈ H.normalCore := by
  intro A
  let V : ZM := A
  let W : ZM := ↑A⁻¹
  have he (k : Fin 3) :
      V 0 i * W k 0 + V 1 i * W k 1 + V 2 i * W k 2 = if k = i then 1 else 0 := by
    have hh := congrArg (fun M : ZM => M k i) A.inv_mul
    simpa [V,W,Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, add_assoc, mul_comm] using hh
  have hj := he j
  rw [if_neg hij.symm] at hj
  have hi := he i
  rw [if_pos rfl] at hi
  obtain ⟨B,hB,hval⟩ := hasRank h (V 0 i) (V 1 i) (V 2 i)
    (z*W j 0) (z*W j 1) (z*W j 2) (W i 0) (W i 1) (W i 2)
    (by linear_combination z*hj) hi
  suffices A * tr i j (q^2*z) hij * A⁻¹ = B by rw [this]; exact hB
  apply Units.ext
  rw [hval, Units.val_mul, Units.val_mul]
  change V * (1 + Matrix.single i j (q^2*z)) * W = _
  have hv : V*W = 1 := A.mul_inv
  rw [mul_add,mul_one,add_mul,hv]
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
  simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ite_mul, zero_mul]
  fin_cases x <;> fin_cases y <;> simp [rk, m3] <;> ring

end

abbrev Z4 := Matrix (Fin 4) (Fin 4) ℤ
def upM (A : ZM) : Z4 :=
  !![A 0 0, A 0 1, A 0 2, 0; A 1 0, A 1 1, A 1 2, 0;
     A 2 0, A 2 1, A 2 2, 0; 0, 0, 0, 1]

def upHom : ZM →* Z4 where
  toFun := upM
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upM]
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upM,Matrix.mul_apply,Fin.sum_univ_succ]

def upU : U3 →* Z4ˣ := Units.map upHom

theorem upTr (i j : Fin 3) (h : i ≠ j) (z : ℤ) :
    upU (tr i j z h) = EZ i.castSucc j.castSucc (by simpa using h) z := by
  apply Units.ext
  change upM (Matrix.transvection i j z) = Matrix.transvection i.castSucc j.castSucc z
  ext x y
  have hc (i : Fin 3) : i.castSucc ≠ 3 := Fin.castSucc_ne_last i
  have eq (i : Fin 3) (j : Fin 3) : (i.castSucc = j.castSucc) ↔ i = j := by simp
  have e0 (i : Fin 3) : i.castSucc = 0 ↔ i = 0 := eq i 0
  have e1 (i : Fin 3) : i.castSucc = 1 ↔ i = 1 := eq i 1
  have e2 (i : Fin 3) : i.castSucc = 2 ↔ i = 2 := eq i 2
  fin_cases x <;> fin_cases y <;>
    simp [upM, Matrix.transvection, Matrix.single_apply, e0,e1,e2,hc]

def tailOK {S : Type} [Ring S] (A : Matrix (Fin 4) (Fin 4) S) : Prop :=
  ∀ j, A 3 j = if 3 = j then 1 else 0

theorem tail_prod {S : Type} [Ring S] (A B : Matrix (Fin 4) (Fin 4) S)
    (h : tailOK A) (j : Fin 4) : (A*B) 3 j = B 3 j := by
  simp [Matrix.mul_apply,h _,ite_mul]

theorem tail_inv {S : Type} [Ring S] (A : (Matrix (Fin 4) (Fin 4) S)ˣ)
    (h : tailOK (A : Matrix (Fin 4) (Fin 4) S)) :
    tailOK (↑A⁻¹ : Matrix (Fin 4) (Fin 4) S) := by
  intro j
  rw [← tail_prod _ (↑A⁻¹ : Matrix (Fin 4) (Fin 4) S) h j, Units.mul_inv, Matrix.one_apply]

theorem tail_Isub (A : Matˣ) (h : A ∈ Isub) : tailOK (A : Mat) := by
  let T : Subgroup Matˣ :=
    { carrier := {u | tailOK (u : Mat)}
      one_mem' := by intro j; exact Matrix.one_apply
      mul_mem' := by
        intro x y hx hy j
        exact (tail_prod _ _ hx j).trans (hy j)
      inv_mem' := fun {x} hx => tail_inv x hx }
  have ht : Isub ≤ T := by
    rw [Isub,Subgroup.closure_le]
    rintro _ ⟨i,j,h,z,hi,rfl⟩ k
    simp [E, Matrix.transvection, Matrix.one_apply, hi]
  exact ht h

def cut (A : Z4) : ZM := Matrix.of fun i j => A i.castSucc j.castSucc

theorem cut_mul (A B : Z4) (h : tailOK B) : cut (A*B) = cut A * cut B := by
  ext i j
  have hj : (3 : Fin 4) ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
  unfold Fin.castSucc at hj
  simp [cut,Matrix.mul_apply,Fin.sum_univ_succ,h _,hj,Fin.castSucc]

theorem cut_one : cut 1 = 1 := by
  ext i j
  simp [cut,Matrix.one_apply]

def cutU (A : Z4ˣ) (h : tailOK (A : Z4)) : U3 :=
  ⟨cut A,cut ↑A⁻¹,by rw [← cut_mul _ _ (tail_inv A h),Units.mul_inv,cut_one],
    by rw [← cut_mul _ _ h,Units.inv_mul,cut_one]⟩

theorem decomp4 (A : Z4ˣ) (h : tailOK (A : Z4)) :
    A = EZ 0 3 (by decide) ((A : Z4) 0 3) * EZ 1 3 (by decide) ((A : Z4) 1 3) *
    EZ 2 3 (by decide) ((A : Z4) 2 3) * upU (cutU A h) := by
  apply Units.ext
  have hc : (↑(upU (cutU A h)) : Z4) = upM (cut A) := rfl
  simp only [Units.val_mul, hc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upM,cut, EZ, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.single_apply, Matrix.one_apply, h _]

def insertZ : Z4ˣ →* Amb := iota.prod 1

def Deep (M : ℕ) : Subgroup Z4ˣ :=
  ((Subgroup.normalClosure (ElemSet M)).map Gsub.subtype).comap insertZ

theorem deepEZ (M : ℕ) (i j : Fin 4) (h : i ≠ j) (hi : i ≠ 3) (z : ℤ)
    (hz : (3 : ℤ)^(M+1) ∣ z) : EZ i j h z ∈ Deep M := by
  have h3 : (3 : ℤ) ∣ z := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero M)) hz
  have hm : (3 : ℤ)^M ∣ z := dvd_trans (pow_dvd_pow _ (Nat.le_succ M)) hz
  refine ⟨⟨(E i j h z,1),E_memG i j h hi z h3⟩, ?_, ?_⟩
  · obtain ⟨k,hk⟩ := hm
    exact Subgroup.subset_normalClosure ⟨i,j,h,hi,k,by simp [hk]⟩
  · refine Prod.ext ?_ rfl
    change E i j h z = iota (EZ i j h z)
    apply Units.ext
    ext a b
    simp [iota, EZ, E, Matrix.transvection, Matrix.single_apply, Matrix.one_apply]

theorem pconj (m : ℕ) (A B : Matˣ) (h : Lv m B) :
    Lv m (MulAut.conj A B) := by
  obtain ⟨X,hX⟩ := h
  refine ⟨(A : Mat) * X * ↑A⁻¹, ?_⟩
  simp only [MulAut.conj_apply, Units.val_mul, hX, mul_add, add_mul, mul_one, Units.mul_inv,
    mul_smul_comm, smul_mul_assoc]

theorem iota_red (m : ℕ) (A : Z4ˣ) (h : Lv m (iota A)) (i j : Fin 4) :
    (((A : Z4) i j : ℤ) : ZMod (3^m)) = if i = j then 1 else 0 := by
  obtain ⟨X,hX⟩ := h
  have he := congrArg (fun T : Mat => PadicInt.toZModPow m (T i j)) hX
  have hz : (3 : ZMod (3^m))^m = 0 := by
    have hh := ZMod.natCast_self (3^m)
    push_cast at hh
    exact hh
  have ht : PadicInt.toZModPow (p := 3) m 3 = 3 := by
    rw [show (3 : R) = 1+1+1 by norm_num, map_add, map_add, map_one]
    norm_num
  simpa [iota, Matrix.one_apply,ht,hz] using he

theorem iota_tail (A : Z4ˣ) (h : iota A ∈ Isub) : tailOK (A : Z4) := by
  intro j
  apply Int.cast_injective (α := R)
  simpa [iota] using tail_Isub (iota A) h j

theorem top_red (m : ℕ) (A : Z4ˣ) (h : Lv m (iota A)) (ht : tailOK (A : Z4)) :
    red3 (3^m) (cutU A ht) = 1 := by
  apply Units.ext
  ext i j
  simpa [red3,cutU,cut, Matrix.one_apply] using iota_red m A h i.castSucc j.castSucc

theorem deepInt (M : ℕ) (A : Z4ˣ) (h : Lv ((M+1)*2) (iota A)) (hi : iota A ∈ Isub) :
    A ∈ Deep M := by
  let n := (3 : ℕ)^((M+1)*2)
  have hn : 2 < (n : ℤ) := by
    have he : 3^1 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ (M+1)*2)
    omega
  have ht := iota_tail A hi
  have col (i : Fin 4) (hi : i ≠ 3) : EZ i 3 hi ((A : Z4) i 3) ∈ Deep M := by
    have hz := iota_red _ A h i 3
    rw [if_neg hi] at hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    push_cast at hd
    exact deepEZ M i 3 hi hi _ (dvd_trans (pow_dvd_pow _ (by omega)) hd)
  let H := (Deep M).comap upU
  have hlev : HasLevel ((3 : ℤ)^(M+1)) H := by
    intro i j hij z
    change upU _ ∈ Deep M
    rw [upTr]
    exact deepEZ M _ _ _ (Fin.castSucc_ne_last i) _ (dvd_mul_right _ _)
  let f := QuotientGroup.mk' H.normalCore
  have hf : Kills n f := by
    intro i j hij z hz
    obtain ⟨k,rfl⟩ := hz
    apply (QuotientGroup.eq_one_iff _).mpr
    unfold n
    push_cast
    rw [pow_mul]
    exact normalLevel hlev i j hij k
  have hk : cutU A ht ∈ H.normalCore :=
    (QuotientGroup.eq_one_iff _).mp (congrKill hn hf _ (top_red _ A h ht))
  have hu : upU (cutU A ht) ∈ Deep M := H.normalCore_le hk
  exact (decomp4 A ht).symm ▸ (Deep M).mul_mem
    ((Deep M).mul_mem ((Deep M).mul_mem (col 0 (by decide)) (col 1 (by decide)))
      (col 2 (by decide))) hu

/-- Deep congruence in the kernel forces membership in the relative elementary group. -/
theorem Gp_relCSP (M : ℕ) : ∃ m : ℕ, ∀ x : Gp, (x : Amb).2 = 1 → Lv m (x : Amb).1 →
    x ∈ Subgroup.normalClosure (ElemSet M) := by
  refine ⟨(M+1)*2, ?_⟩
  intro x hx hl
  obtain ⟨N,hN⟩ := Gsub_le_T x.2
  let u := tG ^ (-N)
  let y : Gp := u * x * u⁻¹
  have hy1 : (y : Amb).1 = MulAut.conj (tmat ^ (-N)) (x : Amb).1 := by
    simp only [y, u, tG, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow,
      Prod.fst_mul, Prod.fst_inv, MulAut.conj_apply]
    rfl
  have hy2 : (y : Amb).2 = 1 := by simp [y,hx]
  have hi : (y : Amb).1 ∈ Isub := by
    rw [hy1]
    simpa [hx] using hN N le_rfl
  have hv : Lv ((M+1)*2) (y : Amb).1 := by rw [hy1]; exact pconj _ _ _ hl
  obtain ⟨A,hA⟩ := Isub_le hi
  rw [← hA] at hv hi
  obtain ⟨w,hw,he⟩ := deepInt M A hv hi
  have hwy : w = y := by
    apply Subtype.ext
    change (w : Amb) = (iota A, 1) at he
    exact he.trans (Prod.ext hA hy2.symm)
  rw [hwy] at hw
  have hnorm : (Subgroup.normalClosure (ElemSet M)).Normal := inferInstance
  have hh := hnorm.conj_mem y hw u⁻¹
  simpa [y,mul_assoc] using hh

theorem Gp_congruence (n : ℕ) : ∃ m : ℕ, ∀ x : Gp, (x : Amb).2 = 1 → Lv m (x : Amb).1 →
    x ∈ derivedSeries Gp n := by
  obtain ⟨m, hm⟩ := Gp_relCSP (2 ^ n)
  refine ⟨m, fun x hx2 hx => ?_⟩
  refine Subgroup.normalClosure_le_normal ?_ (hm x hx2 hx)
  rintro y ⟨i, j, h, hi, c, hy⟩
  have := elem_derived n i j h hi c
  have hy' : y = ⟨(E i j h ((3 ^ (2 ^ n) * c : ℤ) : R), 1), E_memG i j h hi _ (three_dvd n c)⟩ :=
    Subtype.ext hy
  rw [hy']
  exact this

theorem Lv_of_red {m : ℕ} (A B : Matˣ)
    (h : ∀ i j, PadicInt.toZModPow m ((A : Mat) i j) = PadicInt.toZModPow m ((B : Mat) i j)) :
    Lv m (A⁻¹ * B) := by
  have hdiff : ∀ i j, ∃ y : R, (B : Mat) i j - (A : Mat) i j = (3 : R) ^ m * y := by
    intro i j
    have hk : (B : Mat) i j - (A : Mat) i j ∈ RingHom.ker (PadicInt.toZModPow (p := 3) m) := by
      rw [RingHom.mem_ker, map_sub, h, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hk
    obtain ⟨y, hy⟩ := hk
    refine ⟨y, ?_⟩
    rw [← hy]
    push_cast
    ring
  choose Y hY using hdiff
  refine ⟨(↑A⁻¹ : Mat) * Matrix.of Y, ?_⟩
  have hBA : (B : Mat) = A + (3 : R) ^ m • Matrix.of Y := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hY]
    ring
  rw [Units.val_mul, hBA, mul_add, Units.inv_mul, mul_smul_comm]

/-- Every derived subgroup of `G` has finite index modulo `⟨t⟩`. -/
theorem Gp_cover (n : ℕ) : ∃ F : Finset Gp, ∀ g : Gp, ∃ f ∈ F, ∃ k : ℤ,
    ∃ c ∈ derivedSeries Gp n, g = f * tG ^ k * c := by
  classical
  obtain ⟨m, hm⟩ := Gp_congruence n
  let l : Gp → ℤ := fun g => Multiplicative.toAdd (g : Amb).2
  let kp : Gp → Gp := fun g => g * tG ^ (-(l g))
  have hk2 : ∀ g, (kp g : Amb).2 = 1 := by
    intro g
    change (g : Amb).2 * ((Multiplicative.ofAdd (1 : ℤ)) ^ (-(l g))) = 1
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    change (g : Amb).2 * Multiplicative.ofAdd (-(Multiplicative.toAdd (g : Amb).2)) = 1
    rw [ofAdd_neg, ofAdd_toAdd, mul_inv_cancel]
  let red : Gp → Fin 4 → Fin 4 → ZMod (3 ^ m) := fun g i j =>
    PadicInt.toZModPow m (((kp g : Amb).1 : Mat) i j)
  let rep : (Fin 4 → Fin 4 → ZMod (3 ^ m)) → Gp := fun y =>
    if h : ∃ g, red g = y then h.choose else 1
  refine ⟨(Finset.univ : Finset (Fin 4 → Fin 4 → ZMod (3 ^ m))).image rep, fun g => ?_⟩
  have hex : ∃ g', red g' = red g := ⟨g, rfl⟩
  have hrep : red (rep (red g)) = red g := by
    simp only [rep, dif_pos hex]
    exact hex.choose_spec
  set f := rep (red g) with hf
  have hmemc : (kp f)⁻¹ * kp g ∈ derivedSeries Gp n := by
    apply hm
    · simp [hk2]
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv]
      apply Lv_of_red
      intro i j
      exact congrFun (congrFun hrep i) j
  refine ⟨f, Finset.mem_image.mpr ⟨red g, Finset.mem_univ _, rfl⟩, l g - l f,
    tG ^ (-(l g)) * ((kp f)⁻¹ * kp g) * (tG ^ (-(l g)))⁻¹, ?_, ?_⟩
  · exact (derivedSeries_normal Gp n).conj_mem _ hmemc _
  · simp only [kp]
    group

/-- Core construction (the mathematical content). -/
theorem core : ∃ (G : Type) (_ : Group G) (t : G) (φ : G →* Multiplicative ℤ),
    Group.FG G ∧ (⨅ n : ℕ, derivedSeries G n) = ⊥ ∧ Function.Surjective φ ∧ ¬ φ.ker.FG ∧
    ∀ n : ℕ, ∃ F : Finset G, ∀ g : G, ∃ f ∈ F, ∃ k : ℤ, ∃ c ∈ derivedSeries G n,
      g = f * t ^ k * c :=
  ⟨Gp, inferInstance, tG, phi, Gp_fg, Gp_resid, phi_surj, phi_ker_not_fg, Gp_cover⟩

end

end MO508385

theorem OMA.solution : type_of% @OMA.S_mo_508385.main := by
  obtain ⟨G, _, t, φ, hfg, hres, hsurj, hker, hcov⟩ := MO508385.core
  refine ⟨G, inferInstance, hfg, hres, ⟨φ, hsurj, hker⟩, 1, ?_⟩
  intro N _ hN
  exact MO508385.virtNilp_quot t hcov N hN
