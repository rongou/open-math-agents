import OMAStatements.S_arxiv_2101_09506
import Mathlib

namespace OMA.P_arxiv_2101_09506

open OMA.S_arxiv_2101_09506

/-! ## Characteristic 5 helpers -/

private lemma char5_zero {F : Type} [Field F] (h5 : CharP F 5) : (5 : F) = 0 :=
  CharP.cast_eq_zero F 5

private lemma char5_two_inv {F : Type} [Field F] (h5 : CharP F 5) : (2 : F)⁻¹ = -2 := by
  have h0 := char5_zero h5
  exact inv_eq_of_mul_eq_one_right (by linear_combination -h0)

private lemma char5_two_ne_zero {F : Type} [Field F] (h5 : CharP F 5) : (2 : F) ≠ 0 := by
  have h0 := char5_zero h5
  intro h; exact one_ne_zero (by linear_combination 3 * h - h0 : (1 : F) = 0)

private lemma char5_three_ne_zero {F : Type} [Field F] (h5 : CharP F 5) : (3 : F) ≠ 0 := by
  have h0 := char5_zero h5
  intro h; exact one_ne_zero (by linear_combination 2 * h - h0 : (1 : F) = 0)

private lemma char5_four_ne_zero {F : Type} [Field F] (h5 : CharP F 5) : (4 : F) ≠ 0 := by
  have h0 := char5_zero h5
  intro h; exact one_ne_zero (by linear_combination -h + h0 : (1 : F) = 0)

private lemma char5_smul_five {F : Type} [Field F] (h5 : CharP F 5)
    {V : Type} [AddCommGroup V] [Module F V] (x : V) : (5 : F) • x = 0 := by
  rw [char5_zero h5, zero_smul]

/-! ## Basic bilinearity helpers for `CommAlgMul` -/

private lemma mul_add_right {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (x y z : V) : A.mul x (y + z) = A.mul x y + A.mul x z := by
  rw [A.mul_comm, A.mul_add_left, A.mul_comm y x, A.mul_comm z x]

private lemma smul_mul_right {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (c : F) (x y : V) : A.mul x (c • y) = c • A.mul x y := by
  rw [A.mul_comm, A.smul_mul_left, A.mul_comm y x]

private lemma mul_zero_left {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (y : V) : A.mul 0 y = 0 := by
  have h := A.smul_mul_left 0 0 y; simpa using h

private lemma mul_zero_right {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (x : V) : A.mul x 0 = 0 := by
  rw [A.mul_comm, mul_zero_left]

private lemma mul_neg_left {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (x y : V) : A.mul (-x) y = -A.mul x y := by
  have h := A.smul_mul_left (-1) x y; simpa using h

private lemma mul_neg_right {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (x y : V) : A.mul x (-y) = -A.mul x y := by
  rw [A.mul_comm, mul_neg_left, A.mul_comm]

private lemma mul_sub_left {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (x y z : V) : A.mul (x - y) z = A.mul x z - A.mul y z := by
  rw [sub_eq_add_neg, A.mul_add_left, mul_neg_left, sub_eq_add_neg]

private lemma mul_sub_right {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (x y z : V) : A.mul x (y - z) = A.mul x y - A.mul x z := by
  rw [sub_eq_add_neg, mul_add_right, mul_neg_right, sub_eq_add_neg]

private lemma eigSet_add {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (a : V) (μ : F) {x y : V}
    (hx : x ∈ eigSet A a μ) (hy : y ∈ eigSet A a μ) : x + y ∈ eigSet A a μ := by
  show A.mul a (x + y) = μ • (x + y)
  rw [mul_add_right, hx, hy, smul_add]

private lemma eigSet_smul {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (a : V) (μ c : F) {x : V}
    (hx : x ∈ eigSet A a μ) : c • x ∈ eigSet A a μ := by
  show A.mul a (c • x) = μ • (c • x)
  rw [smul_mul_right, hx, smul_comm]

private lemma eigSet_zero {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (a : V) (μ : F) : (0 : V) ∈ eigSet A a μ := by
  show A.mul a 0 = μ • (0 : V); rw [mul_zero_right, smul_zero]

private lemma eigSet_neg {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (a : V) (μ : F) {x : V}
    (hx : x ∈ eigSet A a μ) : -x ∈ eigSet A a μ := by
  simpa using eigSet_smul A a μ (-1) hx

private lemma eigSet_sub {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (A : CommAlgMul F V) (a : V) (μ : F) {x y : V}
    (hx : x ∈ eigSet A a μ) (hy : y ∈ eigSet A a μ) : x - y ∈ eigSet A a μ := by
  rw [sub_eq_add_neg]; exact eigSet_add A a μ hx (eigSet_neg A a μ hy)

private lemma isAlgAut_symm {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    {A : CommAlgMul F V} {f : V ≃ₗ[F] V} (hf : IsAlgAut A f) : IsAlgAut A f.symm := by
  intro x y
  apply f.injective
  rw [f.apply_symm_apply, hf, f.apply_symm_apply, f.apply_symm_apply]

private lemma isAlgAut_trans {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    {A : CommAlgMul F V} {f g : V ≃ₗ[F] V} (hf : IsAlgAut A f) (hg : IsAlgAut A g) :
    IsAlgAut A (f.trans g) := by
  intro x y; change g (f (A.mul x y)) = A.mul (g (f x)) (g (f y)); rw [hf, hg]

private lemma isPrimMonsterHalfAxis_map {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    {A : CommAlgMul F V} {f : V ≃ₗ[F] V} (hf : IsAlgAut A f) {a : V}
    (ha : IsPrimMonsterHalfAxis A a) : IsPrimMonsterHalfAxis A (f a) := by
  have hfs := isAlgAut_symm hf
  have heig : ∀ (μ : F) (v : V), v ∈ eigSet A (f a) μ ↔ f.symm v ∈ eigSet A a μ := by
    intro μ v
    show A.mul (f a) v = μ • v ↔ A.mul a (f.symm v) = μ • f.symm v
    constructor
    · intro h
      have h1 := congrArg f.symm h
      rw [hfs, f.symm_apply_apply, map_smul] at h1; exact h1
    · intro h
      have h1 := congrArg f h
      rw [hf, map_smul, f.apply_symm_apply] at h1; exact h1
  rcases ha with ⟨hne, hidem, ⟨lam, hlam_a, hlam0, hlam2, hlamh, hdecomp⟩, h00, h02, h22, h02h, hhh⟩
  refine ⟨fun h => hne (f.injective (by simpa using h)), by rw [← hf, hidem], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨lam.comp f.symm.toLinearMap, by simp [hlam_a],
      fun v hv => hlam0 _ ((heig 0 v).mp hv),
      fun v hv => hlam2 _ ((heig 2 v).mp hv),
      fun v hv => hlamh _ ((heig _ v).mp hv), ?_⟩
    intro v
    rcases hdecomp (f.symm v) with ⟨v₀, hv₀, v₂, hv₂, vh, hvh, hsum⟩
    refine ⟨f v₀, (heig 0 _).mpr (by simpa using hv₀),
            f v₂, (heig 2 _).mpr (by simpa using hv₂),
            f vh, (heig _ _).mpr (by simpa using hvh), ?_⟩
    have h1 := congrArg f hsum
    simp only [f.apply_symm_apply, map_add, map_smul] at h1
    exact h1
  · intro x hx y hy
    exact (heig 0 _).mpr (by rw [hfs]; exact h00 _ ((heig 0 x).mp hx) _ ((heig 0 y).mp hy))
  · intro x hx y hy
    exact (heig 2 _).mpr (by rw [hfs]; exact h02 _ ((heig 0 x).mp hx) _ ((heig 2 y).mp hy))
  · intro x hx y hy
    rcases h22 _ ((heig 2 x).mp hx) _ ((heig 2 y).mp hy) with ⟨c, z, hz, heq⟩
    refine ⟨c, f z, (heig 0 _).mpr (by simpa using hz), ?_⟩
    have h1 := congrArg f heq
    rw [hf, f.apply_symm_apply, f.apply_symm_apply, map_add, map_smul] at h1; exact h1
  · intro x hx y hy
    have hx' : f.symm x ∈ eigSet A a 0 ∨ f.symm x ∈ eigSet A a 2 :=
      hx.imp (heig 0 x).mp (heig 2 x).mp
    exact (heig _ _).mpr (by rw [hfs]; exact h02h _ hx' _ ((heig _ y).mp hy))
  · intro x hx y hy
    rcases hhh _ ((heig _ x).mp hx) _ ((heig _ y).mp hy) with ⟨c, z₀, hz₀, z₂, hz₂, heq⟩
    refine ⟨c, f z₀, (heig 0 _).mpr (by simpa using hz₀), f z₂, (heig 2 _).mpr (by simpa using hz₂), ?_⟩
    have h1 := congrArg f heq
    rw [hf, f.apply_symm_apply, f.apply_symm_apply, map_add, map_add, map_smul] at h1; exact h1

private lemma gen_lem {F V : Type} [Field F] [AddCommGroup V] [Module F V] (A : CommAlgMul F V)
    (a : ℤ → V) (s : ℤ → ℕ → V) (T : Submodule F V) (h3 : ∀ r n, n % 3 ≠ 0 → s r n = s 0 n)
    (h1 : ∀ i j : ℤ, A.mul (a i) (a j) = (-2 : F) • (a i + a j) + s i (Int.natAbs (i - j)))
    (h2 : ∀ (i r : ℤ) (n : ℕ), n ≠ 0 → A.mul (a i) (s r n) = (-2 : F) • a i + a (i - n) + a (i + n) - s r n -
        starCoef (F := F) i r • (s (r - 1) n - s (r + 1) n))
    (hT : ∀ i, a i ∈ T → ∀ y ∈ T, A.mul (a i) y ∈ T) (h0 : a 0 ∈ T) (h1' : a 1 ∈ T) :
    (∀ i, a i ∈ T) ∧ ∀ r n, s r n ∈ T := by
  have key : ∀ r (n : ℕ), a r ∈ T → a (r + n) ∈ T → s r n ∈ T := fun r n hr hn => by
    have := T.add_mem (hT _ hr _ hn) (T.smul_mem 2 (T.add_mem hr hn))
    rw [h1] at this; convert this using 1; simp; module
  have hs := key 0 1 h0 h1'
  have step : ∀ i, a i ∈ T → a (i - 1) + a (i + 1) ∈ T := fun i hi => by
    have := T.add_mem (T.add_mem (hT _ hi _ hs) (T.smul_mem 2 hi)) hs
    rw [h2 i 0 1 one_ne_zero, h3 (0 - 1) 1 (by decide), h3 (0 + 1) 1 (by decide)] at this
    convert this using 1; simp; module
  have ha : ∀ i, a i ∈ T ∧ a (i + 1) ∈ T := by
    intro i; induction i using Int.induction_on with
    | zero => exact ⟨h0, h1'⟩
    | succ i ih => exact ⟨ih.2, (T.add_mem_iff_right (by simpa using ih.1)).1 (step _ ih.2)⟩
    | pred i ih => exact ⟨(T.add_mem_iff_left ih.2).1 (step _ ih.1), by simpa using ih.1⟩
  exact ⟨fun i => (ha i).1, fun r n => key r n (ha r).1 (ha _).1⟩

private def prodAlg {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (A : CommAlgMul F V) (B : CommAlgMul F W) : CommAlgMul F (V × W) where
  mul p q := (A.mul p.1 q.1, B.mul p.2 q.2)
  mul_comm p q := by rw [A.mul_comm, B.mul_comm]
  mul_add_left p q r := by simp [A.mul_add_left, B.mul_add_left]
  smul_mul_left c p q := by simp [A.smul_mul_left, B.smul_mul_left]

-- Linear independence of the four eigenspaces {1, 0, 2, -2} in char 5
private lemma eig_decomp_unique {F : Type} [Field F] (h5 : CharP F 5)
    {V : Type} [AddCommGroup V] [Module F V] {A : CommAlgMul F V} {a : V}
    (hidem : A.mul a a = a)
    {c₁ c₂ : F} {u₁ u₂ v₁ v₂ w₁ w₂ : V}
    (hu₁ : u₁ ∈ eigSet A a 0) (hu₂ : u₂ ∈ eigSet A a 0)
    (hv₁ : v₁ ∈ eigSet A a 2) (hv₂ : v₂ ∈ eigSet A a 2)
    (hw₁ : w₁ ∈ eigSet A a (2 : F)⁻¹) (hw₂ : w₂ ∈ eigSet A a (2 : F)⁻¹)
    (heq : c₁ • a + u₁ + v₁ + w₁ = c₂ • a + u₂ + v₂ + w₂) :
    c₁ • a = c₂ • a ∧ u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  have h2i := char5_two_inv h5
  have h0 := char5_zero h5
  set da := (c₁ - c₂) • a
  set du := u₁ - u₂
  set dv := v₁ - v₂
  set dw := w₁ - w₂
  have hsum : da + du + dv + dw = 0 := by
    dsimp [da, du, dv, dw]
    rw [sub_smul]
    calc (c₁ • a - c₂ • a) + (u₁ - u₂) + (v₁ - v₂) + (w₁ - w₂)
        = (c₁ • a + u₁ + v₁ + w₁) - (c₂ • a + u₂ + v₂ + w₂) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have ha1 : A.mul a da = da := by dsimp [da]; rw [smul_mul_right, hidem]
  have hu0 : A.mul a du = 0 := by
    have := eigSet_sub A a 0 hu₁ hu₂; simpa [eigSet, du] using this
  have hv2 : A.mul a dv = (2 : F) • dv := eigSet_sub A a 2 hv₁ hv₂
  have hwm2 : A.mul a dw = (-2 : F) • dw := by
    have := eigSet_sub A a (2 : F)⁻¹ hw₁ hw₂; rwa [h2i] at this
  have hM1 : da + (2 : F) • dv + (-2 : F) • dw = 0 := by
    have h := congrArg (A.mul a) hsum
    simp only [mul_add_right, mul_zero_right, ha1, hu0, hv2, hwm2, add_zero] at h
    exact h
  have hM2 : da + (4 : F) • dv + (4 : F) • dw = 0 := by
    have h := congrArg (A.mul a) hM1
    simp only [mul_add_right, smul_mul_right, mul_zero_right, ha1, hv2, hwm2, smul_smul] at h
    convert h using 2 <;> congr 1 <;> ring
  have hM3 : da + (3 : F) • dv + (2 : F) • dw = 0 := by
    have h := congrArg (A.mul a) hM2
    simp only [mul_add_right, smul_mul_right, mul_zero_right, ha1, hv2, hwm2, smul_smul] at h
    have c1 : (4 : F) * 2 = 3 := by linear_combination h0
    have c2 : (4 : F) * (-2) = 2 := by linear_combination -2 * h0
    rw [c1, c2] at h; exact h
  have h5v : ∀ x : V, (5 : F) • x = 0 := char5_smul_five h5
  -- Eliminate da: M2 - M1 = 2 dv + dw = 0; M3 - M1 = dv + 4 dw = 0
  have hE1 : (2 : F) • dv + dw = 0 := by
    have h : (da + (4 : F) • dv + (4 : F) • dw) - (da + (2 : F) • dv + (-2 : F) • dw) = 0 := by
      rw [hM2, hM1, sub_self]
    have c1 : (4 : F) - 2 = 2 := by ring
    have c2 : (4 : F) - (-2) = 1 := by linear_combination h0
    calc (2 : F) • dv + dw = ((4 : F) - 2) • dv + ((4 : F) - (-2)) • dw := by rw [c1, c2, one_smul]
      _ = (da + (4 : F) • dv + (4 : F) • dw) - (da + (2 : F) • dv + (-2 : F) • dw) := by module
      _ = 0 := h
  have hE2 : dv + (-1 : F) • dw = 0 := by
    have h : (da + (3 : F) • dv + (2 : F) • dw) - (da + (2 : F) • dv + (-2 : F) • dw) = 0 := by
      rw [hM3, hM1, sub_self]
    have c1 : (3 : F) - 2 = 1 := by ring
    have c2 : (2 : F) - (-2) = -1 := by linear_combination h0
    calc dv + (-1 : F) • dw = ((3 : F) - 2) • dv + ((2 : F) - (-2)) • dw := by rw [c1, c2, one_smul]
      _ = (da + (3 : F) • dv + (2 : F) • dw) - (da + (2 : F) • dv + (-2 : F) • dw) := by module
      _ = 0 := h
  have hdw : dw = 0 := by
    have h : (2 : F) • (dv + (-1 : F) • dw) - ((2 : F) • dv + dw) = 0 := by rw [hE2, hE1, smul_zero, sub_self]
    have h3 : (-3 : F) • dw = 0 := by
      calc (-3 : F) • dw = (2 : F) • (dv + (-1 : F) • dw) - ((2 : F) • dv + dw) := by module
        _ = 0 := h
    exact (smul_eq_zero.mp h3).resolve_left (neg_ne_zero.mpr (char5_three_ne_zero h5))
  have hdv : dv = 0 := by
    rw [hdw, smul_zero, add_zero] at hE2; exact hE2
  have hda : da = 0 := by
    rw [hdv, hdw, smul_zero, smul_zero, add_zero, add_zero] at hM1; exact hM1
  have hdu : du = 0 := by
    rw [hda, hdv, hdw, zero_add, add_zero, add_zero] at hsum; exact hsum
  refine ⟨sub_eq_zero.mp (by rwa [← sub_smul]), sub_eq_zero.mp hdu, sub_eq_zero.mp hdv, sub_eq_zero.mp hdw⟩

/-! ## Part 1: Explicit construction of the algebra `Ĥ` over any field `F` of characteristic 5 -/

private inductive HBasis : Type
  | a : ℤ → HBasis
  | s0 : ℕ → HBasis
  | s1 : ℕ → HBasis
  | s2 : ℕ → HBasis
  deriving DecidableEq

private abbrev Hhat (F : Type) [Field F] := HBasis →₀ F

private lemma ext2 {F M : Type} [Field F] [AddCommGroup M] [Module F M] (f g : Hhat F →ₗ[F] Hhat F →ₗ[F] M)
    (h : ∀ b₁ b₂, f (Finsupp.single b₁ 1) (Finsupp.single b₂ 1) = g (Finsupp.single b₁ 1) (Finsupp.single b₂ 1))
    (x y) : f x y = g x y := by
  rw [Finsupp.lhom_ext' fun b₁ => LinearMap.ext_ring (Finsupp.lhom_ext' fun b₂ => LinearMap.ext_ring (h b₁ b₂))]

private noncomputable def ha {F : Type} [Field F] (i : ℤ) : Hhat F :=
  Finsupp.single (HBasis.a i) 1

private noncomputable def hs {F : Type} [Field F] (r : ℤ) (n : ℕ) : Hhat F :=
  if n = 0 then 0
  else if n % 3 ≠ 0 then Finsupp.single (HBasis.s0 (n - 1)) 1
  else
    match r % 3 with
    | 0 => Finsupp.single (HBasis.s0 (n - 1)) 1
    | 1 => Finsupp.single (HBasis.s1 (n / 3 - 1)) 1
    | _ => Finsupp.single (HBasis.s2 (n / 3 - 1)) 1

private lemma hs_zero {F : Type} [Field F] (r : ℤ) : hs (F := F) r 0 = 0 := by
  simp [hs]

private lemma hs_mod3_eq {F : Type} [Field F] {r₁ r₂ : ℤ} (h : r₁ % 3 = r₂ % 3) (n : ℕ) :
    hs (F := F) r₁ n = hs r₂ n := by
  simp [hs, h]

private lemma hs_not_div3 {F : Type} [Field F] (r : ℤ) {n : ℕ} (hn : n % 3 ≠ 0) :
    hs (F := F) r n = hs 0 n := by
  simp [hs, hn]

private lemma hs_s0 {F : Type} [Field F] (j : ℕ) :
    hs (F := F) 0 (j + 1) = Finsupp.single (HBasis.s0 j) 1 := by
  simp [hs]

private lemma hs_s1 {F : Type} [Field F] (k : ℕ) :
    hs (F := F) 1 (3 * (k + 1)) = Finsupp.single (HBasis.s1 k) 1 := by
  have h1 : 3 * (k + 1) ≠ 0 := by omega
  have h2 : (3 * (k + 1)) % 3 = 0 := by omega
  unfold hs; rw [if_neg h1, if_neg (not_not.mpr h2)]; simp

private lemma hs_s2 {F : Type} [Field F] (k : ℕ) :
    hs (F := F) 2 (3 * (k + 1)) = Finsupp.single (HBasis.s2 k) 1 := by
  have h1 : 3 * (k + 1) ≠ 0 := by omega
  have h2 : (3 * (k + 1)) % 3 = 0 := by omega
  unfold hs; rw [if_neg h1, if_neg (not_not.mpr h2)]; simp

private lemma hrep {F : Type} [Field F] (b : HBasis) : (∃ i, Finsupp.single b (1 : F) = ha i) ∨
    ∃ r n, n ≠ 0 ∧ Finsupp.single b (1 : F) = hs r n := by
  cases b with
  | a i => exact Or.inl ⟨i, rfl⟩
  | s0 j => exact Or.inr ⟨0, j + 1, by omega, (hs_s0 j).symm⟩
  | s1 k => exact Or.inr ⟨1, 3 * (k + 1), by omega, (hs_s1 k).symm⟩
  | s2 k => exact Or.inr ⟨2, 3 * (k + 1), by omega, (hs_s2 k).symm⟩

private lemma span_top {F : Type} [Field F] (T : Submodule F (Hhat F)) (h : (∀ i, ha i ∈ T) ∧ ∀ r n, hs r n ∈ T) :
    T = ⊤ := by
  rw [eq_top_iff, ← Finsupp.basisSingleOne.span_eq, Submodule.span_le, Set.range_subset_iff]
  intro b; rcases hrep (F := F) b with ⟨i, e⟩ | ⟨r, n, -, e⟩ <;> simp [e, h.1, h.2]

private lemma starCoef_eq_zero {F : Type} [Field F] {i r : ℤ} (h : (i - r) % 3 = 0) :
    starCoef (F := F) i r = 0 := by
  dsimp only [starCoef]; rw [h]; rfl

private lemma starCoef_eq_neg_one {F : Type} [Field F] {i r : ℤ} (h : (i - r) % 3 = 1) :
    starCoef (F := F) i r = -1 := by
  dsimp only [starCoef]; rw [h]; rfl

private lemma starCoef_eq_one {F : Type} [Field F] {i r : ℤ} (h : (i - r) % 3 = 2) :
    starCoef (F := F) i r = 1 := by
  dsimp only [starCoef]; rw [h]; rfl

private noncomputable def hmulAS {F : Type} [Field F] (i r : ℤ) (n : ℕ) : Hhat F :=
  (-2 : F) • ha i + ha (i - n) + ha (i + n) - hs r n -
    starCoef (F := F) i r • (hs (r - 1) n - hs (r + 1) n)

private noncomputable def hmulSS {F : Type} [Field F] (r : ℤ) (i : ℕ) (t : ℤ) (j : ℕ) : Hhat F :=
  let d := Int.natAbs ((i : ℤ) - (j : ℤ))
  let s := i + j
  if i % 3 ≠ 0 ∨ j % 3 ≠ 0 then
    (2 : F) • (hs r i + hs t j) -
      (2 : F) • (hs 0 d + hs 1 d + hs 2 d + hs 0 s + hs 1 s + hs 2 s)
  else if r % 3 = t % 3 then
    (2 : F) • (hs r i + hs t j) - (hs r d + hs r s)
  else
    let u : ℤ := 3 - r % 3 - t % 3
    let T := fun m => hs r m + hs t m - hs u m
    (2 : F) • (T i + T j) - (T d + T s)

private def bRes : HBasis → ℤ
  | HBasis.a _ => 0
  | HBasis.s0 _ => 0
  | HBasis.s1 _ => 1
  | HBasis.s2 _ => 2

private def bLen : HBasis → ℕ
  | HBasis.a _ => 0
  | HBasis.s0 j => j + 1
  | HBasis.s1 k => 3 * (k + 1)
  | HBasis.s2 k => 3 * (k + 1)

private noncomputable def hmulBasis {F : Type} [Field F] : HBasis → HBasis → Hhat F
  | HBasis.a i, HBasis.a j => (-2 : F) • (ha i + ha j) + hs i (Int.natAbs (i - j))
  | HBasis.a i, b => hmulAS i (bRes b) (bLen b)
  | b, HBasis.a i => hmulAS i (bRes b) (bLen b)
  | b₁, b₂ => hmulSS (bRes b₁) (bLen b₁) (bRes b₂) (bLen b₂)

private lemma hmulSS_comm {F : Type} [Field F] (r : ℤ) (i : ℕ) (t : ℤ) (j : ℕ) :
    hmulSS (F := F) r i t j = hmulSS t j r i := by
  have hd : Int.natAbs ((i : ℤ) - (j : ℤ)) = Int.natAbs ((j : ℤ) - (i : ℤ)) := by
    rw [← Int.natAbs_neg]; congr 1; ring
  have hs_eq : i + j = j + i := Nat.add_comm i j
  dsimp only [hmulSS]
  by_cases h1 : i % 3 ≠ 0 ∨ j % 3 ≠ 0
  · have h1' : j % 3 ≠ 0 ∨ i % 3 ≠ 0 := h1.symm
    rw [if_pos h1, if_pos h1', hd, hs_eq, add_comm (hs r i) (hs t j)]
  · have h1' : ¬ (j % 3 ≠ 0 ∨ i % 3 ≠ 0) := fun h => h1 h.symm
    rw [if_neg h1, if_neg h1', hd, hs_eq]
    by_cases h2 : r % 3 = t % 3
    · rw [if_pos h2, if_pos h2.symm, add_comm (hs r i) (hs t j),
          hs_mod3_eq h2 (Int.natAbs ((j : ℤ) - (i : ℤ))), hs_mod3_eq h2 (j + i)]
    · have h2' : t % 3 ≠ r % 3 := fun h => h2 h.symm
      rw [if_neg h2, if_neg h2']
      have hu : (3 - r % 3 - t % 3 : ℤ) = 3 - t % 3 - r % 3 := by ring
      simp only [hu]
      have hT : ∀ m, hs (F := F) r m + hs t m - hs (3 - t % 3 - r % 3) m =
          hs t m + hs r m - hs (3 - t % 3 - r % 3) m := fun m => by abel
      simp only [hT]; abel

private lemma hmulBasis_comm {F : Type} [Field F] (b₁ b₂ : HBasis) :
    hmulBasis (F := F) b₁ b₂ = hmulBasis b₂ b₁ := by
  cases b₁ <;> cases b₂
  · rename_i i j
    simp only [hmulBasis]
    have hd : Int.natAbs (i - j) = Int.natAbs (j - i) := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hs_eq : hs (F := F) i (Int.natAbs (i - j)) = hs j (Int.natAbs (j - i)) := by
      by_cases hdiv : Int.natAbs (i - j) % 3 = 0
      · rw [hd]; apply hs_mod3_eq; omega
      · rw [hs_not_div3 i hdiv, hd, hs_not_div3 j (by rwa [← hd])]
    rw [add_comm (ha i), hs_eq]
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hmulSS_comm _ _ _ _
  · exact hmulSS_comm _ _ _ _
  · exact hmulSS_comm _ _ _ _
  · rfl
  · exact hmulSS_comm _ _ _ _
  · exact hmulSS_comm _ _ _ _
  · exact hmulSS_comm _ _ _ _
  · rfl
  · exact hmulSS_comm _ _ _ _
  · exact hmulSS_comm _ _ _ _
  · exact hmulSS_comm _ _ _ _

private noncomputable def hmulLin {F : Type} [Field F] (b₁ : HBasis) : Hhat F →ₗ[F] Hhat F :=
  Finsupp.linearCombination F (fun b₂ => hmulBasis b₁ b₂)

private noncomputable def hmulBilin {F : Type} [Field F] : Hhat F →ₗ[F] (Hhat F →ₗ[F] Hhat F) :=
  Finsupp.linearCombination F (fun b₁ => hmulLin b₁)

private noncomputable def hmul {F : Type} [Field F] (x y : Hhat F) : Hhat F :=
  hmulBilin x y

private lemma hmul_single {F : Type} [Field F] (b₁ b₂ : HBasis) :
    hmul (F := F) (Finsupp.single b₁ 1) (Finsupp.single b₂ 1) = hmulBasis b₁ b₂ := by
  simp [hmul, hmulBilin, hmulLin]

private lemma hmul_comm {F : Type} [Field F] (x y : Hhat F) : hmul x y = hmul y x :=
  ext2 hmulBilin hmulBilin.flip (fun b₁ b₂ => by simp [hmulBilin, hmulLin, hmulBasis_comm b₁]) x y

private noncomputable def HAlg {F : Type} [Field F] : CommAlgMul F (Hhat F) where
  mul := hmul
  mul_comm := hmul_comm
  mul_add_left x y z := by simp [hmul]
  smul_mul_left c x y := by simp [hmul]

private lemma hmul_ha_ha {F : Type} [Field F] (i j : ℤ) :
    hmul (F := F) (ha i) (ha j) = (-2 : F) • (ha i + ha j) + hs i (Int.natAbs (i - j)) := by
  rw [ha, ha, hmul_single]; rfl

private lemma hmul_ha_hs {F : Type} [Field F] (i r : ℤ) {n : ℕ} (hn : n ≠ 0) :
    hmul (F := F) (ha i) (hs r n) = hmulAS i r n := by
  · unfold hs
    rw [if_neg hn]
    by_cases h3 : n % 3 ≠ 0
    · rw [if_pos h3, ha, hmul_single]
      have hlen : bLen (HBasis.s0 (n - 1)) = n := by dsimp [bLen]; omega
      simp only [hmulBasis, bRes, hlen, hmulAS]
      rw [hs_not_div3 0 h3, hs_not_div3 r h3, hs_not_div3 (0 - 1) h3, hs_not_div3 (0 + 1) h3,
          hs_not_div3 (r - 1) h3, hs_not_div3 (r + 1) h3, sub_self, smul_zero, smul_zero]
    · push Not at h3
      rw [if_neg (not_not.mpr h3)]
      have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hmod with hr | hr | hr
      · simp only [hr]; rw [ha, hmul_single]
        have hlen : bLen (HBasis.s0 (n - 1)) = n := by dsimp [bLen]; omega
        simp only [hmulBasis, bRes, hlen, hmulAS]
        have hst : starCoef (F := F) i 0 = starCoef i r := by simp [starCoef]; congr 1; omega
        rw [hst, hs_mod3_eq (by omega : (0 : ℤ) % 3 = r % 3) n,
            hs_mod3_eq (by omega : (0 - 1 : ℤ) % 3 = (r - 1) % 3) n,
            hs_mod3_eq (by omega : (0 + 1 : ℤ) % 3 = (r + 1) % 3) n]
      · simp only [hr]; rw [ha, hmul_single]
        have hlen : bLen (HBasis.s1 (n / 3 - 1)) = n := by dsimp [bLen]; omega
        simp only [hmulBasis, bRes, hlen, hmulAS]
        have hst : starCoef (F := F) i 1 = starCoef i r := by simp [starCoef]; congr 1; omega
        rw [hst, hs_mod3_eq (by omega : (1 : ℤ) % 3 = r % 3) n,
            hs_mod3_eq (by omega : (1 - 1 : ℤ) % 3 = (r - 1) % 3) n,
            hs_mod3_eq (by omega : (1 + 1 : ℤ) % 3 = (r + 1) % 3) n]
      · simp only [hr]; rw [ha, hmul_single]
        have hlen : bLen (HBasis.s2 (n / 3 - 1)) = n := by dsimp [bLen]; omega
        simp only [hmulBasis, bRes, hlen, hmulAS]
        have hst : starCoef (F := F) i 2 = starCoef i r := by simp [starCoef]; congr 1; omega
        rw [hst, hs_mod3_eq (by omega : (2 : ℤ) % 3 = r % 3) n,
            hs_mod3_eq (by omega : (2 - 1 : ℤ) % 3 = (r - 1) % 3) n,
            hs_mod3_eq (by omega : (2 + 1 : ℤ) % 3 = (r + 1) % 3) n]

private lemma hmul_hs_hs {F : Type} [Field F] (r : ℤ) (i : ℕ) (t : ℤ) (j : ℕ)
    (hi : i ≠ 0) (hj : j ≠ 0) :
    hmul (F := F) (hs r i) (hs t j) = hmulSS r i t j := by
  have hsingle : ∀ (q : ℤ) (m : ℕ), m ≠ 0 →
      ∃ b : HBasis, hs (F := F) q m = Finsupp.single b 1 ∧ bLen b = m ∧
        (m % 3 = 0 → bRes b = q % 3) ∧ (∀ x, b ≠ HBasis.a x) := by
    intro q m hm
    by_cases h3 : m % 3 ≠ 0
    · refine ⟨HBasis.s0 (m - 1), ?_, by dsimp [bLen]; omega, fun h => (h3 h).elim, fun _ h => by cases h⟩
      simp [hs, hm, h3]
    · push Not at h3
      have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hmod with hq | hq | hq
      · refine ⟨HBasis.s0 (m - 1), ?_, by dsimp [bLen]; omega, fun _ => hq.symm, fun _ h => by cases h⟩
        simp [hs, hm, h3, hq]
      · refine ⟨HBasis.s1 (m / 3 - 1), ?_, by dsimp [bLen]; omega, fun _ => hq.symm, fun _ h => by cases h⟩
        simp [hs, hm, h3, hq]
      · refine ⟨HBasis.s2 (m / 3 - 1), ?_, by dsimp [bLen]; omega, fun _ => hq.symm, fun _ h => by cases h⟩
        simp [hs, hm, h3, hq]
  rcases hsingle r i hi with ⟨b₁, hb₁, hl₁, hr₁, hna₁⟩
  rcases hsingle t j hj with ⟨b₂, hb₂, hl₂, hr₂, hna₂⟩
  rw [hb₁, hb₂, hmul_single]
  have hmb : hmulBasis (F := F) b₁ b₂ = hmulSS (bRes b₁) (bLen b₁) (bRes b₂) (bLen b₂) := by
    cases b₁ with
    | a x => exact (hna₁ x rfl).elim
    | s0 _ => cases b₂ with | a y => exact (hna₂ y rfl).elim | s0 _ => rfl | s1 _ => rfl | s2 _ => rfl
    | s1 _ => cases b₂ with | a y => exact (hna₂ y rfl).elim | s0 _ => rfl | s1 _ => rfl | s2 _ => rfl
    | s2 _ => cases b₂ with | a y => exact (hna₂ y rfl).elim | s0 _ => rfl | s1 _ => rfl | s2 _ => rfl
  rw [hmb, hl₁, hl₂]
  by_cases h3 : i % 3 ≠ 0 ∨ j % 3 ≠ 0
  · simp only [hmulSS, if_pos h3]
    have hsi : hs (F := F) (bRes b₁) i = hs r i := by
      by_cases h3i : i % 3 ≠ 0
      · rw [hs_not_div3 (bRes b₁) h3i, hs_not_div3 r h3i]
      · push Not at h3i; exact hs_mod3_eq (by rw [hr₁ h3i]; omega) i
    have hsj : hs (F := F) (bRes b₂) j = hs t j := by
      by_cases h3j : j % 3 ≠ 0
      · rw [hs_not_div3 (bRes b₂) h3j, hs_not_div3 t h3j]
      · push Not at h3j; exact hs_mod3_eq (by rw [hr₂ h3j]; omega) j
    rw [hsi, hsj]
  · push Not at h3
    have hr1' : (bRes b₁) % 3 = r % 3 := by rw [hr₁ h3.1]; omega
    have hr2' : (bRes b₂) % 3 = t % 3 := by rw [hr₂ h3.2]; omega
    simp only [hmulSS, if_neg (by omega : ¬ (i % 3 ≠ 0 ∨ j % 3 ≠ 0)), hr1', hr2']
    have hsi : ∀ m, hs (F := F) (bRes b₁) m = hs r m := fun m => hs_mod3_eq hr1' m
    have hsj : ∀ m, hs (F := F) (bRes b₂) m = hs t m := fun m => hs_mod3_eq hr2' m
    simp only [hsi, hsj]

private def tau0B : HBasis → HBasis
  | HBasis.a i => HBasis.a (-i)
  | HBasis.s0 j => HBasis.s0 j
  | HBasis.s1 k => HBasis.s2 k
  | HBasis.s2 k => HBasis.s1 k

private lemma tau0B_inv : Function.Involutive tau0B := by
  intro b; cases b <;> simp [tau0B]

private def fB : HBasis → HBasis
  | HBasis.a i => HBasis.a (1 - i)
  | HBasis.s0 j => if (j + 1) % 3 = 0 then HBasis.s1 ((j + 1) / 3 - 1) else HBasis.s0 j
  | HBasis.s1 k => HBasis.s0 (3 * (k + 1) - 1)
  | HBasis.s2 k => HBasis.s2 k

private lemma fB_inv : Function.Involutive fB := by
  intro b; cases b with
  | a i => simp [fB]
  | s0 j =>
    dsimp [fB]
    split_ifs with h
    · dsimp [fB]; congr 1; omega
    · simp [h]
  | s1 k =>
    dsimp [fB]
    have h1 : (3 * (k + 1) - 1 + 1) % 3 = 0 := by omega
    have h2 : (3 * (k + 1) - 1 + 1) / 3 - 1 = k := by omega
    simp [h1, h2]
  | s2 k => rfl

private noncomputable def htau0 {F : Type} [Field F] : Hhat F ≃ₗ[F] Hhat F :=
  Finsupp.domLCongr (Equiv.ofBijective tau0B tau0B_inv.bijective)

private noncomputable def hf {F : Type} [Field F] : Hhat F ≃ₗ[F] Hhat F :=
  Finsupp.domLCongr (Equiv.ofBijective fB fB_inv.bijective)

private lemma htau0_ha {F : Type} [Field F] (i : ℤ) : htau0 (F := F) (ha i) = ha (-i) := by
  simp [htau0, ha, tau0B]

private lemma htau0_hs {F : Type} [Field F] (r : ℤ) (n : ℕ) : htau0 (F := F) (hs r n) = hs (-r) n := by
  by_cases hn : n = 0
  · subst hn; simp [hs]
  · by_cases h3 : n % 3 ≠ 0
    · simp [htau0, hs, hn, h3, tau0B]
    · push Not at h3
      have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hmod with hr | hr | hr
      · have hnr : (-r) % 3 = 0 := by omega
        simp [htau0, hs, hn, h3, hr, hnr, tau0B]
      · have hnr : (-r) % 3 = 2 := by omega
        simp [htau0, hs, hn, h3, hr, hnr, tau0B]
      · have hnr : (-r) % 3 = 1 := by omega
        simp [htau0, hs, hn, h3, hr, hnr, tau0B]

private lemma hf_ha {F : Type} [Field F] (i : ℤ) : hf (F := F) (ha i) = ha (1 - i) := by
  simp [hf, ha, fB]

private lemma hf_hs {F : Type} [Field F] (r : ℤ) (n : ℕ) : hf (F := F) (hs r n) = hs (1 - r) n := by
  by_cases hn : n = 0
  · subst hn; simp [hs]
  · by_cases h3 : n % 3 ≠ 0
    · have h3' : (n - 1 + 1) % 3 ≠ 0 := by omega
      simp [hf, hs, hn, h3, fB, h3']
    · push Not at h3
      have h3' : (n - 1 + 1) % 3 = 0 := by omega
      have hdiv : (n - 1 + 1) / 3 - 1 = n / 3 - 1 := by omega
      have hmul3 : 3 * (n / 3 - 1 + 1) - 1 = n - 1 := by omega
      have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hmod with hr | hr | hr
      · have hnr : (1 - r) % 3 = 1 := by omega
        simp [hf, hs, hn, h3, hr, hnr, fB, h3', hdiv]
      · have hnr : (1 - r) % 3 = 0 := by omega
        simp [hf, hs, hn, h3, hr, hnr, fB, hmul3]
      · have hnr : (1 - r) % 3 = 2 := by omega
        simp [hf, hs, hn, h3, hr, hnr, fB]

private lemma h_flip_aut {F : Type} [Field F] (φ : Hhat F ≃ₗ[F] Hhat F) (c : ℤ)
    (hφa : ∀ i : ℤ, φ (ha i) = ha (c - i))
    (hφs : ∀ (r : ℤ) (n : ℕ), φ (hs r n) = hs (c - r) n) : IsAlgAut HAlg φ := by
  have hbasis : ∀ b₁ b₂ : HBasis,
      φ (hmul (Finsupp.single b₁ 1) (Finsupp.single b₂ 1)) =
      hmul (φ (Finsupp.single b₁ 1)) (φ (Finsupp.single b₂ 1)) := by
    have hAS : ∀ (i r : ℤ) (n : ℕ), n ≠ 0 →
        φ (hmul (ha i) (hs r n)) = hmul (φ (ha i)) (φ (hs r n)) := by
      intro i r n hn
      rw [hmul_ha_hs _ _ hn, hφa, hφs, hmul_ha_hs _ _ hn]
      simp only [hmulAS, map_sub, map_add, map_smul, hφa, hφs]
      have h1 : c - (i - ↑n) = c - i + ↑n := by ring
      have h2 : c - (i + ↑n) = c - i - ↑n := by ring
      have h3 : c - (r - 1) = c - r + 1 := by ring
      have h4 : c - (r + 1) = c - r - 1 := by ring
      have hst : starCoef (F := F) i r = -starCoef (c - i) (c - r) := by
        dsimp only [starCoef]
        have hmod : (i - r) % 3 = 0 ∨ (i - r) % 3 = 1 ∨ (i - r) % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · have hm' : ((c - i) - (c - r)) % 3 = 0 := by omega
          rw [hm, hm']; simp
        · have hm' : ((c - i) - (c - r)) % 3 = 2 := by omega
          rw [hm, hm']; simp
        · have hm' : ((c - i) - (c - r)) % 3 = 1 := by omega
          rw [hm, hm']; simp
      rw [h1, h2, h3, h4, hst]
      module
    intro b₁ b₂
    rcases hrep (F := F) b₁ with ⟨i₁, hb₁⟩ | ⟨r₁, n₁, hn₁, hb₁⟩ <;>
      rcases hrep (F := F) b₂ with ⟨i₂, hb₂⟩ | ⟨r₂, n₂, hn₂, hb₂⟩
    · rw [hb₁, hb₂, hmul_ha_ha, hφa, hφa, hmul_ha_ha]
      simp only [map_add, map_smul, hφa, hφs]
      have hd : Int.natAbs ((c - i₁) - (c - i₂)) = Int.natAbs (i₁ - i₂) := by
        rw [show (c - i₁) - (c - i₂) = -(i₁ - i₂) by ring, Int.natAbs_neg]
      rw [hd]
    · rw [hb₁, hb₂]; exact hAS i₁ r₂ n₂ hn₂
    · rw [hb₁, hb₂, hmul_comm, hmul_comm (φ _)]; exact hAS i₂ r₁ n₁ hn₁
    · rw [hb₁, hb₂, hmul_hs_hs _ _ _ _ hn₁ hn₂, hφs, hφs, hmul_hs_hs _ _ _ _ hn₁ hn₂]
      simp only [hmulSS]
      by_cases h3 : n₁ % 3 ≠ 0 ∨ n₂ % 3 ≠ 0
      · rw [if_pos h3, if_pos h3]
        simp only [map_sub, map_add, map_smul, hφs]
        have hsum3 : ∀ m : ℕ, hs (F := F) (c - 0) m + hs (c - 1) m + hs (c - 2) m = hs 0 m + hs 1 m + hs 2 m := by
          intro m
          have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
          rcases hc with hc | hc | hc
          · rw [hs_mod3_eq (by omega : (c - 0) % 3 = (0 : ℤ) % 3),
                hs_mod3_eq (by omega : (c - 1) % 3 = (2 : ℤ) % 3),
                hs_mod3_eq (by omega : (c - 2) % 3 = (1 : ℤ) % 3)]; abel
          · rw [hs_mod3_eq (by omega : (c - 0) % 3 = (1 : ℤ) % 3),
                hs_mod3_eq (by omega : (c - 1) % 3 = (0 : ℤ) % 3),
                hs_mod3_eq (by omega : (c - 2) % 3 = (2 : ℤ) % 3)]; abel
          · rw [hs_mod3_eq (by omega : (c - 0) % 3 = (2 : ℤ) % 3),
                hs_mod3_eq (by omega : (c - 1) % 3 = (1 : ℤ) % 3),
                hs_mod3_eq (by omega : (c - 2) % 3 = (0 : ℤ) % 3)]; abel
        have h1 := hsum3 (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)))
        have h2 := hsum3 (n₁ + n₂)
        have h12 : hs (F := F) (c - 0) (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ))) +
            hs (c - 1) (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ))) +
            hs (c - 2) (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ))) +
            hs (c - 0) (n₁ + n₂) + hs (c - 1) (n₁ + n₂) + hs (c - 2) (n₁ + n₂) =
            hs 0 (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ))) +
            hs 1 (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ))) +
            hs 2 (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ))) +
            hs 0 (n₁ + n₂) + hs 1 (n₁ + n₂) + hs 2 (n₁ + n₂) := by
          calc _ = (hs (c - 0) (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ))) + hs (c - 1) (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ))) + hs (c - 2) (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)))) +
                   (hs (c - 0) (n₁ + n₂) + hs (c - 1) (n₁ + n₂) + hs (c - 2) (n₁ + n₂)) := by abel
            _ = _ := by rw [h1, h2]; abel
        rw [h12]
      · rw [if_neg h3, if_neg h3]
        have heq_iff : (r₁ % 3 = r₂ % 3) ↔ ((c - r₁) % 3 = (c - r₂) % 3) := by omega
        by_cases hrt : r₁ % 3 = r₂ % 3
        · rw [if_pos hrt, if_pos (heq_iff.mp hrt)]
          simp only [map_sub, map_add, map_smul, hφs]
        · rw [if_neg hrt, if_neg (mt heq_iff.mpr hrt)]
          simp only [map_sub, map_add, map_smul, hφs]
          have hu : (c - (3 - r₁ % 3 - r₂ % 3)) % 3 =
              (3 - (c - r₁) % 3 - (c - r₂) % 3) % 3 := by omega
          simp only [hs_mod3_eq hu]
  exact ext2 (hmulBilin.compr₂ φ.toLinearMap) (hmulBilin.compl₁₂ φ.toLinearMap φ.toLinearMap) hbasis

private lemma htau0_aut {F : Type} [Field F] : IsAlgAut (HAlg (F := F)) htau0 :=
  h_flip_aut htau0 0 (fun i => by simpa using htau0_ha i) (fun r n => by simpa using htau0_hs r n)

private lemma hf_aut {F : Type} [Field F] : IsAlgAut (HAlg (F := F)) hf :=
  h_flip_aut hf 1 hf_ha hf_hs

private lemma Hhat_two_generated {F : Type} [Field F] :
    IsTwoGenerated (HAlg (F := F)) (ha 0) (ha 1) := fun S hS h0 h1 =>
  span_top S (gen_lem HAlg ha hs S (fun r _ hn => hs_not_div3 r hn) hmul_ha_ha
    (fun i r _ hn => hmul_ha_hs i r hn) (fun _ hi _ hy => hS _ hi _ hy) h0 h1)

-- Eigenvectors of ad_{ha 0} in Ĥ
private noncomputable def hC {F : Type} [Field F] (n : ℕ) : Hhat F :=
  if n = 0 then 0 else (-2 : F) • ha 0 + ha n + ha (-n)

private noncomputable def hU {F : Type} [Field F] (n : ℕ) : Hhat F :=
  hC n + (2 : F) • hs 0 n

private noncomputable def hV {F : Type} [Field F] (n : ℕ) : Hhat F :=
  hC n - hs 0 n

private noncomputable def hW {F : Type} [Field F] (n : ℕ) : Hhat F :=
  ha n - ha (-n)

private noncomputable def hD {F : Type} [Field F] (n : ℕ) : Hhat F :=
  (-2 : F) • hs 0 n + hs 1 n + hs 2 n

private noncomputable def hWbar {F : Type} [Field F] (n : ℕ) : Hhat F :=
  hs 1 n - hs 2 n

private lemma hU_zero {F : Type} [Field F] : hU (F := F) 0 = 0 := by simp [hU, hC, hs_zero]
private lemma hV_zero {F : Type} [Field F] : hV (F := F) 0 = 0 := by simp [hV, hC, hs_zero]
private lemma hD_zero {F : Type} [Field F] : hD (F := F) 0 = 0 := by simp [hD, hs_zero]

private lemma hD_not_div3 {F : Type} [Field F] {n : ℕ} (hn : n % 3 ≠ 0) : hD (F := F) n = 0 := by
  simp only [hD, hs_not_div3 1 hn, hs_not_div3 2 hn]; module

private noncomputable def hlam0 {F : Type} [Field F] : Hhat F →ₗ[F] F :=
  Finsupp.linearCombination F (fun b => match b with | HBasis.a _ => 1 | _ => 0)

private lemma hlam0_ha {F : Type} [Field F] (i : ℤ) : hlam0 (F := F) (ha i) = 1 := by
  simp [hlam0, ha]

private lemma hlam0_hs {F : Type} [Field F] (r : ℤ) (n : ℕ) : hlam0 (F := F) (hs r n) = 0 := by
  unfold hs
  split_ifs
  · simp
  · simp [hlam0]
  · split <;> simp [hlam0]

private lemma hlam0_hmul {F : Type} [Field F] (h5 : CharP F 5) (x y : Hhat F) :
    hlam0 (HAlg.mul x y) = hlam0 x * hlam0 y := by
  have h0F := char5_zero h5
  have hbasis : ∀ b₁ b₂ : HBasis,
      hlam0 (HAlg.mul (Finsupp.single b₁ (1 : F)) (Finsupp.single b₂ 1)) =
      hlam0 (Finsupp.single b₁ (1 : F)) * hlam0 (Finsupp.single b₂ 1) := by
    intro b₁ b₂
    rcases hrep (F := F) b₁ with ⟨i₁, hb₁⟩ | ⟨r₁, n₁, hn₁, hb₁⟩ <;>
      rcases hrep (F := F) b₂ with ⟨i₂, hb₂⟩ | ⟨r₂, n₂, hn₂, hb₂⟩
    · rw [hb₁, hb₂]
      change hlam0 (hmul (ha i₁) (ha i₂)) = _
      rw [hmul_ha_ha]
      simp only [map_add, map_smul, hlam0_ha, hlam0_hs, smul_eq_mul, add_zero]
      linear_combination -h0F
    · rw [hb₁, hb₂]
      change hlam0 (hmul (ha i₁) (hs r₂ n₂)) = _
      rw [hmul_ha_hs _ _ hn₂]
      simp only [hmulAS, map_sub, map_add, map_smul, hlam0_ha, hlam0_hs, smul_eq_mul, mul_zero,
        sub_zero, mul_one]; ring
    · rw [hb₁, hb₂, HAlg.mul_comm]
      change hlam0 (hmul (ha i₂) (hs r₁ n₁)) = _
      rw [hmul_ha_hs _ _ hn₁]
      simp only [hmulAS, map_sub, map_add, map_smul, hlam0_ha, hlam0_hs, smul_eq_mul, mul_zero,
        sub_zero, mul_one]; ring
    · rw [hb₁, hb₂]
      change hlam0 (hmul (hs r₁ n₁) (hs r₂ n₂)) = _
      rw [hmul_hs_hs r₁ n₁ r₂ n₂ hn₁ hn₂, hlam0_hs, hlam0_hs, mul_zero]
      dsimp only [hmulSS]
      split_ifs <;> simp [hlam0_hs]
  exact ext2 (hmulBilin.compr₂ (hlam0 (F := F))) ((LinearMap.mul F F).compl₁₂ hlam0 hlam0) hbasis x y

private lemma hlam0_eig {F : Type} [Field F] (h5 : CharP F 5) {μ : F} (hμ : μ = 0 ∨ μ = 2 ∨ μ = (2 : F)⁻¹)
    {v : Hhat F} (hv : v ∈ eigSet HAlg (ha 0) μ) : hlam0 v = 0 := by
  have := congrArg hlam0 hv
  rw [hlam0_hmul h5, hlam0_ha, one_mul, map_smul, smul_eq_mul] at this
  rcases hμ with rfl | rfl | rfl
  · simpa using this
  · linear_combination -this
  · rw [char5_two_inv h5] at this; linear_combination 2 * this - hlam0 v * char5_zero h5

private lemma ha0_idem {F : Type} [Field F] (h5 : CharP F 5) : HAlg.mul (ha (F := F) 0) (ha 0) = ha 0 := by
  change hmul (ha 0) (ha 0) = ha 0
  rw [hmul_ha_ha, sub_self, Int.natAbs_zero, hs_zero, add_zero]
  have h0 := char5_zero h5
  have c1 : (-2 : F) + (-2 : F) = 1 := by linear_combination -h0
  calc (-2 : F) • (ha 0 + ha 0) = ((-2 : F) + (-2 : F)) • ha 0 := by module
    _ = ha 0 := by rw [c1, one_smul]

private lemma ha0_mul_ha {F : Type} [Field F] (i : ℤ) :
    HAlg.mul (ha (F := F) 0) (ha i) = (-2 : F) • (ha 0 + ha i) + hs 0 (Int.natAbs i) := by
  change hmul (ha 0) (ha i) = _
  rw [hmul_ha_ha, zero_sub, Int.natAbs_neg]

private lemma ha0_mul_hU {F : Type} [Field F] (h5 : CharP F 5) (n : ℕ) :
    hU (F := F) n ∈ eigSet HAlg (ha 0) 0 := by
  show HAlg.mul (ha 0) (hU n) = (0 : F) • hU n
  rw [zero_smul]
  by_cases hn : n = 0
  · subst hn; rw [hU_zero]; exact mul_zero_right HAlg _
  · simp only [hU, hC, if_neg hn, mul_add_right, smul_mul_right, ha0_idem h5, ha0_mul_ha,
      Int.natAbs_natCast, Int.natAbs_neg]
    have hmul_s : HAlg.mul (ha (F := F) 0) (hs 0 n) = (-2 : F) • ha 0 + ha (-↑n) + ha ↑n - hs 0 n := by
      change hmul (ha 0) (hs 0 n) = _
      rw [hmul_ha_hs _ _ hn]; simp [hmulAS, starCoef]
    rw [hmul_s]
    have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
    have h0 := char5_zero h5
    calc (-2 : F) • ha 0 + ((-2 : F) • (ha 0 + ha ↑n) + hs 0 n) +
           ((-2 : F) • (ha 0 + ha (-↑n)) + hs 0 n) +
           (2 : F) • ((-2 : F) • ha 0 + ha (-↑n) + ha ↑n - hs 0 n)
        = (-10 : F) • ha 0 := by module
      _ = (-2 : F) • ((5 : F) • ha 0) := by module
      _ = 0 := by rw [h5s, smul_zero]

private lemma ha0_mul_hV {F : Type} [Field F] (h5 : CharP F 5) (n : ℕ) :
    hV (F := F) n ∈ eigSet HAlg (ha 0) 2 := by
  show HAlg.mul (ha 0) (hV n) = (2 : F) • hV n
  by_cases hn : n = 0
  · subst hn; rw [hV_zero, smul_zero]; exact mul_zero_right HAlg _
  · simp only [hV, hC, if_neg hn, mul_sub_right, mul_add_right, smul_mul_right, ha0_idem h5, ha0_mul_ha,
      Int.natAbs_natCast, Int.natAbs_neg]
    have hmul_s : HAlg.mul (ha (F := F) 0) (hs 0 n) = (-2 : F) • ha 0 + ha (-↑n) + ha ↑n - hs 0 n := by
      change hmul (ha 0) (hs 0 n) = _
      rw [hmul_ha_hs _ _ hn]; simp [hmulAS, starCoef]
    rw [hmul_s]
    have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
    have hdiff : ((-2 : F) • ha (F := F) 0 + ((-2 : F) • (ha 0 + ha ↑n) + hs 0 n) +
        ((-2 : F) • (ha 0 + ha (-↑n)) + hs 0 n) - ((-2 : F) • ha 0 + ha (-↑n) + ha ↑n - hs 0 n)) -
        (2 : F) • ((-2 : F) • ha 0 + ha ↑n + ha (-↑n) - hs 0 n) =
        (-5 : F) • ha ↑n + (-5 : F) • ha (-↑n) + (5 : F) • hs 0 n := by module
    have hz : (-5 : F) • ha (F := F) ↑n + (-5 : F) • ha (-↑n) + (5 : F) • hs 0 n = 0 := by
      rw [neg_smul, neg_smul, h5s, h5s, h5s]; simp
    exact sub_eq_zero.mp (hdiff.trans hz)

private lemma ha0_mul_hW {F : Type} [Field F] (h5 : CharP F 5) (n : ℕ) :
    hW (F := F) n ∈ eigSet HAlg (ha 0) (2 : F)⁻¹ := by
  show HAlg.mul (ha 0) (hW n) = (2 : F)⁻¹ • hW n
  rw [char5_two_inv h5]
  simp only [hW, mul_sub_right, ha0_mul_ha, Int.natAbs_natCast, Int.natAbs_neg]
  module

private lemma ha0_mul_hD {F : Type} [Field F] (_h5 : CharP F 5) (n : ℕ) :
    hD (F := F) n ∈ eigSet HAlg (ha 0) 0 := by
  show HAlg.mul (ha 0) (hD n) = (0 : F) • hD n
  rw [zero_smul]
  by_cases hn : n = 0
  · subst hn; rw [hD_zero]; exact mul_zero_right HAlg _
  · simp only [hD, mul_add_right, smul_mul_right]
    change (-2 : F) • hmul (ha 0) (hs 0 n) + hmul (ha 0) (hs 1 n) + hmul (ha 0) (hs 2 n) = 0
    simp only [hmul_ha_hs _ _ hn]
    simp only [hmulAS]
    rw [starCoef_eq_zero (by omega), starCoef_eq_one (by omega), starCoef_eq_neg_one (by omega)]
    rw [hs_mod3_eq (by omega : (1 - 1 : ℤ) % 3 = (0 : ℤ) % 3),
        hs_mod3_eq (by omega : (1 + 1 : ℤ) % 3 = (2 : ℤ) % 3),
        hs_mod3_eq (by omega : (2 - 1 : ℤ) % 3 = (1 : ℤ) % 3),
        hs_mod3_eq (by omega : (2 + 1 : ℤ) % 3 = (0 : ℤ) % 3)]
    module

private lemma ha0_mul_hWbar {F : Type} [Field F] (h5 : CharP F 5) (n : ℕ) :
    hWbar (F := F) n ∈ eigSet HAlg (ha 0) (2 : F)⁻¹ := by
  show HAlg.mul (ha 0) (hWbar n) = (2 : F)⁻¹ • hWbar n
  rw [char5_two_inv h5]
  by_cases hn : n = 0
  · subst hn; simp [hWbar, hs_zero, mul_zero_right]
  · simp only [hWbar, mul_sub_right]
    change hmul (ha 0) (hs 1 n) - hmul (ha 0) (hs 2 n) = _
    simp only [hmul_ha_hs _ _ hn]
    simp only [hmulAS]
    rw [starCoef_eq_one (by omega), starCoef_eq_neg_one (by omega)]
    rw [hs_mod3_eq (by omega : (1 - 1 : ℤ) % 3 = (0 : ℤ) % 3),
        hs_mod3_eq (by omega : (1 + 1 : ℤ) % 3 = (2 : ℤ) % 3),
        hs_mod3_eq (by omega : (2 - 1 : ℤ) % 3 = (1 : ℤ) % 3),
        hs_mod3_eq (by omega : (2 + 1 : ℤ) % 3 = (0 : ℤ) % 3)]
    module

-- Span of eigenvectors for H0, H2, H_{-2}
private noncomputable def H0Sub (F : Type) [Field F] : Submodule F (Hhat F) :=
  Submodule.span F (Set.range (hU (F := F)) ∪ Set.range (hD (F := F)))

private noncomputable def H2Sub (F : Type) [Field F] : Submodule F (Hhat F) :=
  Submodule.span F (Set.range (hV (F := F)))

private noncomputable def Hm2Sub (F : Type) [Field F] : Submodule F (Hhat F) :=
  Submodule.span F (Set.range (hW (F := F)) ∪ Set.range (hWbar (F := F)))

private lemma H0Sub_le_eig {F : Type} [Field F] (h5 : CharP F 5) {x : Hhat F} (hx : x ∈ H0Sub F) :
    x ∈ eigSet HAlg (ha 0) 0 := by
  refine Submodule.span_induction (p := fun v _ => v ∈ eigSet HAlg (ha 0) 0) ?_ (eigSet_zero _ _ _)
    (fun _ _ _ _ h1 h2 => eigSet_add _ _ _ h1 h2) (fun c _ _ h => eigSet_smul _ _ _ c h) hx
  rintro v (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact ha0_mul_hU h5 n
  · exact ha0_mul_hD h5 n

private lemma H2Sub_le_eig {F : Type} [Field F] (h5 : CharP F 5) {x : Hhat F} (hx : x ∈ H2Sub F) :
    x ∈ eigSet HAlg (ha 0) 2 := by
  refine Submodule.span_induction (p := fun v _ => v ∈ eigSet HAlg (ha 0) 2) ?_ (eigSet_zero _ _ _)
    (fun _ _ _ _ h1 h2 => eigSet_add _ _ _ h1 h2) (fun c _ _ h => eigSet_smul _ _ _ c h) hx
  rintro v ⟨n, rfl⟩; exact ha0_mul_hV h5 n

private lemma Hm2Sub_le_eig {F : Type} [Field F] (h5 : CharP F 5) {x : Hhat F} (hx : x ∈ Hm2Sub F) :
    x ∈ eigSet HAlg (ha 0) (2 : F)⁻¹ := by
  refine Submodule.span_induction (p := fun v _ => v ∈ eigSet HAlg (ha 0) (2 : F)⁻¹) ?_ (eigSet_zero _ _ _)
    (fun _ _ _ _ h1 h2 => eigSet_add _ _ _ h1 h2) (fun c _ _ h => eigSet_smul _ _ _ c h) hx
  rintro v (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact ha0_mul_hW h5 n
  · exact ha0_mul_hWbar h5 n

private lemma hU_mem_H0 {F : Type} [Field F] (n : ℕ) : hU (F := F) n ∈ H0Sub F :=
  Submodule.subset_span (Or.inl ⟨n, rfl⟩)

private lemma hD_mem_H0 {F : Type} [Field F] (n : ℕ) : hD (F := F) n ∈ H0Sub F :=
  Submodule.subset_span (Or.inr ⟨n, rfl⟩)

private lemma hV_mem_H2 {F : Type} [Field F] (n : ℕ) : hV (F := F) n ∈ H2Sub F :=
  Submodule.subset_span ⟨n, rfl⟩

private lemma hW_mem_Hm2 {F : Type} [Field F] (n : ℕ) : hW (F := F) n ∈ Hm2Sub F :=
  Submodule.subset_span (Or.inl ⟨n, rfl⟩)

private lemma hWbar_mem_Hm2 {F : Type} [Field F] (n : ℕ) : hWbar (F := F) n ∈ Hm2Sub F :=
  Submodule.subset_span (Or.inr ⟨n, rfl⟩)

-- Every element of Ĥ decomposes into F·ha 0 + H0Sub + H2Sub + Hm2Sub
private lemma Hhat_decomp_sub {F : Type} [Field F] (h5 : CharP F 5) (x : Hhat F) :
    ∃ v₀ ∈ H0Sub F, ∃ v₂ ∈ H2Sub F, ∃ vh ∈ Hm2Sub F,
      x = (hlam0 x) • ha 0 + v₀ + v₂ + vh := by
  have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
  have hbasis : ∀ b : HBasis, ∃ v₀ ∈ H0Sub F, ∃ v₂ ∈ H2Sub F, ∃ vh ∈ Hm2Sub F,
      Finsupp.single b (1 : F) = (hlam0 (Finsupp.single b (1 : F))) • ha 0 + v₀ + v₂ + vh := by
    intro b; cases b with
    | a i =>
      change ∃ v₀ ∈ H0Sub F, ∃ v₂ ∈ H2Sub F, ∃ vh ∈ Hm2Sub F, ha i = (hlam0 (ha i)) • ha 0 + v₀ + v₂ + vh
      rw [hlam0_ha, one_smul]
      rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
      · by_cases hn : n = 0
        · subst hn; exact ⟨0, (H0Sub F).zero_mem, 0, (H2Sub F).zero_mem, 0, (Hm2Sub F).zero_mem, by simp⟩
        · refine ⟨hU n, hU_mem_H0 n, (2 : F) • hV n, (H2Sub F).smul_mem _ (hV_mem_H2 n),
            (-2 : F) • hW n, (Hm2Sub F).smul_mem _ (hW_mem_Hm2 n), ?_⟩
          simp only [hU, hV, hW, hC, if_neg hn]
          have hdiff : ha (F := F) ↑n - (ha 0 + ((-2 : F) • ha 0 + ha ↑n + ha (-↑n) + (2 : F) • hs 0 n) +
              (2 : F) • ((-2 : F) • ha 0 + ha ↑n + ha (-↑n) - hs 0 n) + (-2 : F) • (ha ↑n - ha (-↑n))) =
              (5 : F) • ha 0 + (-5 : F) • ha (-↑n) := by module
          have hz : (5 : F) • ha (F := F) 0 + (-5 : F) • ha (-↑n) = 0 := by rw [neg_smul, h5s, h5s]; simp
          exact sub_eq_zero.mp (hdiff.trans hz)
      · by_cases hn : n = 0
        · subst hn; exact ⟨0, (H0Sub F).zero_mem, 0, (H2Sub F).zero_mem, 0, (Hm2Sub F).zero_mem, by simp⟩
        · refine ⟨hU n, hU_mem_H0 n, (2 : F) • hV n, (H2Sub F).smul_mem _ (hV_mem_H2 n),
            (2 : F) • hW n, (Hm2Sub F).smul_mem _ (hW_mem_Hm2 n), ?_⟩
          simp only [hU, hV, hW, hC, if_neg hn]
          have hdiff : ha (F := F) (-↑n) - (ha 0 + ((-2 : F) • ha 0 + ha ↑n + ha (-↑n) + (2 : F) • hs 0 n) +
              (2 : F) • ((-2 : F) • ha 0 + ha ↑n + ha (-↑n) - hs 0 n) + (2 : F) • (ha ↑n - ha (-↑n))) =
              (5 : F) • ha 0 + (-5 : F) • ha ↑n := by module
          have hz : (5 : F) • ha (F := F) 0 + (-5 : F) • ha ↑n = 0 := by rw [neg_smul, h5s, h5s]; simp
          exact sub_eq_zero.mp (hdiff.trans hz)
    | s0 j =>
      rw [← hs_s0 j, hlam0_hs, zero_smul]; simp only [zero_add]
      refine ⟨(2 : F) • hU (j + 1), (H0Sub F).smul_mem _ (hU_mem_H0 _),
        (-2 : F) • hV (j + 1), (H2Sub F).smul_mem _ (hV_mem_H2 _), 0, (Hm2Sub F).zero_mem, ?_⟩
      simp only [hU, hV, add_zero]
      have hdiff : hs (F := F) 0 (j + 1) - ((2 : F) • (hC (j + 1) + (2 : F) • hs 0 (j + 1)) +
          (-2 : F) • (hC (j + 1) - hs 0 (j + 1))) = (-5 : F) • hs 0 (j + 1) := by module
      have hz : (-5 : F) • hs (F := F) 0 (j + 1) = 0 := by rw [neg_smul, h5s]; simp
      exact sub_eq_zero.mp (hdiff.trans hz)
    | s1 k =>
      let n := 3 * (k + 1)
      rw [← hs_s1 k, hlam0_hs, zero_smul]; simp only [zero_add]
      refine ⟨(-2 : F) • hD n + (2 : F) • hU n,
        (H0Sub F).add_mem ((H0Sub F).smul_mem _ (hD_mem_H0 n)) ((H0Sub F).smul_mem _ (hU_mem_H0 n)),
        (-2 : F) • hV n, (H2Sub F).smul_mem _ (hV_mem_H2 n),
        (-2 : F) • hWbar n, (Hm2Sub F).smul_mem _ (hWbar_mem_Hm2 n), ?_⟩
      simp only [hD, hU, hV, hWbar]
      have hdiff : hs (F := F) 1 n - (((-2 : F) • ((-2 : F) • hs 0 n + hs 1 n + hs 2 n) +
          (2 : F) • (hC n + (2 : F) • hs 0 n)) + (-2 : F) • (hC n - hs 0 n) + (-2 : F) • (hs 1 n - hs 2 n)) =
          (-10 : F) • hs 0 n + (5 : F) • hs 1 n := by module
      have hz : (-10 : F) • hs (F := F) 0 n + (5 : F) • hs 1 n = 0 := by
        calc (-10 : F) • hs (F := F) 0 n + (5 : F) • hs 1 n
            = (-2 : F) • ((5 : F) • hs 0 n) + (5 : F) • hs 1 n := by module
          _ = 0 := by rw [h5s, h5s]; simp
      exact sub_eq_zero.mp (hdiff.trans hz)
    | s2 k =>
      let n := 3 * (k + 1)
      rw [← hs_s2 k, hlam0_hs, zero_smul]; simp only [zero_add]
      refine ⟨(-2 : F) • hD n + (2 : F) • hU n,
        (H0Sub F).add_mem ((H0Sub F).smul_mem _ (hD_mem_H0 n)) ((H0Sub F).smul_mem _ (hU_mem_H0 n)),
        (-2 : F) • hV n, (H2Sub F).smul_mem _ (hV_mem_H2 n),
        (2 : F) • hWbar n, (Hm2Sub F).smul_mem _ (hWbar_mem_Hm2 n), ?_⟩
      simp only [hD, hU, hV, hWbar]
      have hdiff : hs (F := F) 2 n - (((-2 : F) • ((-2 : F) • hs 0 n + hs 1 n + hs 2 n) +
          (2 : F) • (hC n + (2 : F) • hs 0 n)) + (-2 : F) • (hC n - hs 0 n) + (2 : F) • (hs 1 n - hs 2 n)) =
          (-10 : F) • hs 0 n + (5 : F) • hs 2 n := by module
      have hz : (-10 : F) • hs (F := F) 0 n + (5 : F) • hs 2 n = 0 := by
        calc (-10 : F) • hs (F := F) 0 n + (5 : F) • hs 2 n
            = (-2 : F) • ((5 : F) • hs 0 n) + (5 : F) • hs 2 n := by module
          _ = 0 := by rw [h5s, h5s]; simp
      exact sub_eq_zero.mp (hdiff.trans hz)
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, (H0Sub F).zero_mem, 0, (H2Sub F).zero_mem, 0, (Hm2Sub F).zero_mem, by simp⟩
  | add x₁ x₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨u₁, hu₁, v₁, hv₁, w₁, hw₁, hx₁⟩
    rcases ih₂ with ⟨u₂, hu₂, v₂, hv₂, w₂, hw₂, hx₂⟩
    refine ⟨u₁ + u₂, (H0Sub F).add_mem hu₁ hu₂, v₁ + v₂, (H2Sub F).add_mem hv₁ hv₂,
      w₁ + w₂, (Hm2Sub F).add_mem hw₁ hw₂, ?_⟩
    rw [map_add, add_smul]; conv_lhs => rw [hx₁, hx₂]
    abel
  | single b c =>
    rcases hbasis b with ⟨u, hu, v, hv, w, hw, hb⟩
    refine ⟨c • u, (H0Sub F).smul_mem c hu, c • v, (H2Sub F).smul_mem c hv,
      c • w, (Hm2Sub F).smul_mem c hw, ?_⟩
    have hs1 : Finsupp.single b c = c • Finsupp.single b (1 : F) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs1, map_smul, smul_assoc]; conv_lhs => rw [hb]
    module

private lemma eig_eq_HSub {F : Type} [Field F] (h5 : CharP F 5) :
    (∀ x, x ∈ eigSet HAlg (ha (F := F) 0) 0 ↔ x ∈ H0Sub F) ∧
    (∀ x, x ∈ eigSet HAlg (ha (F := F) 0) 2 ↔ x ∈ H2Sub F) ∧
    (∀ x, x ∈ eigSet HAlg (ha (F := F) 0) (2 : F)⁻¹ ↔ x ∈ Hm2Sub F) := by
  have ha0ne : ha (F := F) 0 ≠ 0 := by
    intro h; have := congrArg (fun f : Hhat F => f (HBasis.a 0)) h; simp [ha] at this
  refine ⟨fun x => ⟨fun hx => ?_, H0Sub_le_eig h5⟩,
          fun x => ⟨fun hx => ?_, H2Sub_le_eig h5⟩,
          fun x => ⟨fun hx => ?_, Hm2Sub_le_eig h5⟩⟩
  · rcases Hhat_decomp_sub h5 x with ⟨v₀, hv₀, v₂, hv₂, vh, hvh, heq⟩
    have huniq := eig_decomp_unique h5 (ha0_idem h5) (c₁ := 0) (c₂ := hlam0 x) hx (H0Sub_le_eig h5 hv₀)
      (eigSet_zero _ _ _) (H2Sub_le_eig h5 hv₂) (eigSet_zero _ _ _) (Hm2Sub_le_eig h5 hvh)
      (by rw [zero_smul, zero_add, add_zero, add_zero]; exact heq)
    rw [huniq.2.1]; exact hv₀
  · rcases Hhat_decomp_sub h5 x with ⟨v₀, hv₀, v₂, hv₂, vh, hvh, heq⟩
    have huniq := eig_decomp_unique h5 (ha0_idem h5) (c₁ := 0) (c₂ := hlam0 x) (eigSet_zero _ _ _) (H0Sub_le_eig h5 hv₀)
      hx (H2Sub_le_eig h5 hv₂) (eigSet_zero _ _ _) (Hm2Sub_le_eig h5 hvh)
      (by rw [zero_smul, zero_add, zero_add, add_zero]; exact heq)
    rw [huniq.2.2.1]; exact hv₂
  · rcases Hhat_decomp_sub h5 x with ⟨v₀, hv₀, v₂, hv₂, vh, hvh, heq⟩
    have huniq := eig_decomp_unique h5 (ha0_idem h5) (c₁ := 0) (c₂ := hlam0 x) (eigSet_zero _ _ _) (H0Sub_le_eig h5 hv₀)
      (eigSet_zero _ _ _) (H2Sub_le_eig h5 hv₂) hx (Hm2Sub_le_eig h5 hvh)
      (by rw [zero_smul, zero_add, zero_add, zero_add]; exact heq)
    rw [huniq.2.2.2]; exact hvh

-- Lemma 1 (hC * hC, hC * hs) and the 6 closed-form fusion products on hU, hD, hV!
private lemma hmul_hC_hC {F : Type} [Field F] (h5 : CharP F 5) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    hmul (F := F) (hC i) (hC j) =
      hs 0 i + hs 0 j + hs (-↑i) (Int.natAbs ((i : ℤ) - j)) + hs ↑i (Int.natAbs ((i : ℤ) - j)) +
      hs (-↑i) (i + j) + hs ↑i (i + j) := by
  have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
  simp only [hC, if_neg hi, if_neg hj]
  change HAlg.mul ((-2 : F) • ha 0 + ha ↑i + ha (-↑i)) ((-2 : F) • ha 0 + ha ↑j + ha (-↑j)) = _
  simp only [HAlg.mul_add_left, mul_add_right, HAlg.smul_mul_left, smul_mul_right, ha0_idem h5,
    HAlg.mul_comm (ha ↑i) (ha 0), HAlg.mul_comm (ha (-↑i)) (ha 0), ha0_mul_ha, smul_add]
  simp only [show ∀ x y : Hhat F, HAlg.mul x y = hmul x y from fun _ _ => rfl,
    hmul_ha_ha, Int.natAbs_natCast, Int.natAbs_neg]
  have hd1 : Int.natAbs ((i : ℤ) - -↑j) = i + j := by
    rw [sub_neg_eq_add, ← Nat.cast_add, Int.natAbs_natCast]
  have hd2 : Int.natAbs (-(i : ℤ) - ↑j) = i + j := by
    rw [show -(i : ℤ) - ↑j = -((i + j : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
  have hd3 : Int.natAbs (-(i : ℤ) - -↑j) = Int.natAbs ((i : ℤ) - j) := by
    rw [show -(i : ℤ) - -↑j = -((i : ℤ) - j) by ring, Int.natAbs_neg]
  rw [hd1, hd2, hd3]
  have hdiff : ((-2 : F) • ((-2 : F) • ha (F := F) 0) + (-2 : F) • ((-2 : F) • (ha 0 + ha ↑j) + hs 0 j) +
      (-2 : F) • ((-2 : F) • (ha 0 + ha (-↑j)) + hs 0 j) +
      ((-2 : F) • ((-2 : F) • (ha 0 + ha ↑i) + hs 0 i) + ((-2 : F) • (ha ↑i + ha ↑j) + hs ↑i (Int.natAbs ((i : ℤ) - j))) +
        ((-2 : F) • (ha ↑i + ha (-↑j)) + hs ↑i (i + j))) +
      ((-2 : F) • ((-2 : F) • (ha 0 + ha (-↑i)) + hs 0 i) + ((-2 : F) • (ha (-↑i) + ha ↑j) + hs (-↑i) (i + j)) +
        ((-2 : F) • (ha (-↑i) + ha (-↑j)) + hs (-↑i) (Int.natAbs ((i : ℤ) - j))))) -
      (hs 0 i + hs 0 j + hs (-↑i) (Int.natAbs ((i : ℤ) - j)) + hs ↑i (Int.natAbs ((i : ℤ) - j)) +
        hs (-↑i) (i + j) + hs ↑i (i + j)) =
      (20 : F) • ha 0 + (-5 : F) • hs 0 i + (-5 : F) • hs 0 j := by module
  have hz : (20 : F) • ha (F := F) 0 + (-5 : F) • hs 0 i + (-5 : F) • hs 0 j = 0 := by
    calc (20 : F) • ha (F := F) 0 + (-5 : F) • hs 0 i + (-5 : F) • hs 0 j
        = (4 : F) • ((5 : F) • ha 0) - (5 : F) • hs 0 i - (5 : F) • hs 0 j := by module
      _ = 0 := by rw [h5s, h5s, h5s]; simp
  apply sub_eq_zero.mp; rw [← hdiff.trans hz]; module

private lemma hmul_hC_hs0 {F : Type} [Field F] (h5 : CharP F 5) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    hmul (F := F) (hC i) (hs 0 j) =
      (-2 : F) • hC i - (2 : F) • hC j + hC (Int.natAbs ((i : ℤ) - j)) + hC (i + j) := by
  have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
  conv_lhs => simp only [hC, if_neg hi]
  change HAlg.mul ((-2 : F) • ha 0 + ha ↑i + ha (-↑i)) (hs 0 j) = _
  simp only [HAlg.mul_add_left, HAlg.smul_mul_left]
  change (-2 : F) • hmul (ha 0) (hs 0 j) + hmul (ha ↑i) (hs 0 j) + hmul (ha (-↑i)) (hs 0 j) = _
  simp only [hmul_ha_hs _ _ hj]
  simp only [hmulAS]
  have hst0 : starCoef (F := F) 0 0 = 0 := by simp [starCoef]
  have hst_sum : starCoef (F := F) ↑i 0 + starCoef (-↑i) 0 = 0 := by
    have hm : (i : ℤ) % 3 = 0 ∨ (i : ℤ) % 3 = 1 ∨ (i : ℤ) % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · rw [starCoef_eq_zero (by omega), starCoef_eq_zero (by omega)]; ring
    · rw [starCoef_eq_neg_one (by omega), starCoef_eq_one (by omega)]; ring
    · rw [starCoef_eq_one (by omega), starCoef_eq_neg_one (by omega)]; ring
  have hst_cancel : starCoef (F := F) ↑i 0 • (hs (F := F) (0 - 1) j - hs (0 + 1) j) +
      starCoef (F := F) (-↑i) 0 • (hs (0 - 1) j - hs (0 + 1) j) = 0 := by
    rw [← add_smul, hst_sum, zero_smul]
  have h1 : ha (F := F) (-(i : ℤ) - ↑j) = ha (-((i + j : ℕ) : ℤ)) := by congr 1; push_cast; ring
  have h2 : ha (F := F) ((i : ℤ) + ↑j) = ha (((i + j : ℕ) : ℤ)) := by rw [Nat.cast_add]
  have h3 : ha (F := F) ((i : ℤ) - ↑j) + ha (-(i : ℤ) + ↑j) =
      (2 : F) • ha 0 + hC (Int.natAbs ((i : ℤ) - j)) := by
    by_cases hij : i = j
    · subst hij; simp [hC]; module
    · have hne : Int.natAbs ((i : ℤ) - j) ≠ 0 := by omega
      simp only [hC, if_neg hne]
      by_cases hle : j ≤ i
      · have he1 : ((Int.natAbs ((i : ℤ) - j) : ℕ) : ℤ) = (i : ℤ) - j := by omega
        rw [he1, show -((i : ℤ) - j) = -(i : ℤ) + j by ring]; module
      · have he1 : ((Int.natAbs ((i : ℤ) - j) : ℕ) : ℤ) = -(i : ℤ) + j := by omega
        rw [he1, show -(-(i : ℤ) + j) = (i : ℤ) - j by ring]; module
  have hne_s : i + j ≠ 0 := by omega
  have h4 : ha (F := F) ((i + j : ℕ) : ℤ) + ha (-((i + j : ℕ) : ℤ)) = (2 : F) • ha 0 + hC (i + j) := by
    simp only [hC, if_neg hne_s]; module
  have h5c : ha (F := F) (-↑j) + ha ↑j = (2 : F) • ha 0 + hC j := by
    simp only [hC, if_neg hj]; module
  rw [hst0, zero_smul, sub_zero, h1, h2]
  have hlhs : (-2 : F) • ((-2 : F) • ha (F := F) 0 + ha (0 - ↑j) + ha (0 + ↑j) - hs 0 j) +
      ((-2 : F) • ha ↑i + ha (↑i - ↑j) + ha (((i + j : ℕ) : ℤ)) - hs 0 j -
        starCoef (F := F) ↑i 0 • (hs (0 - 1) j - hs (0 + 1) j)) +
      ((-2 : F) • ha (-↑i) + ha (-((i + j : ℕ) : ℤ)) + ha (-↑i + ↑j) - hs 0 j -
        starCoef (F := F) (-↑i) 0 • (hs (0 - 1) j - hs (0 + 1) j)) =
      (4 : F) • ha 0 + (-2 : F) • (ha (-↑j) + ha ↑j) + (-2 : F) • (ha ↑i + ha (-↑i)) +
      (ha (↑i - ↑j) + ha (-↑i + ↑j)) + (ha (((i + j : ℕ) : ℤ)) + ha (-((i + j : ℕ) : ℤ))) -
      (starCoef (F := F) ↑i 0 • (hs (0 - 1) j - hs (0 + 1) j) + starCoef (F := F) (-↑i) 0 • (hs (0 - 1) j - hs (0 + 1) j)) := by
    simp only [zero_sub, zero_add]; module
  rw [hlhs, hst_cancel, sub_zero, h5c, h3, h4]
  have hci : ha (F := F) ↑i + ha (-↑i) = (2 : F) • ha 0 + hC i := by simp [hC, hi]; module
  rw [hci]; module

private lemma hmul_hC_hD {F : Type} [Field F] (h5 : CharP F 5) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    hmul (F := F) (hC i) (hD j) = if i % 3 = 0 then 0 else (2 : F) • hD j := by
  by_cases hj3 : j % 3 ≠ 0
  · rw [hD_not_div3 hj3, smul_zero, ite_self]; exact mul_zero_right HAlg _
  · push Not at hj3
    have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
    simp only [hC, if_neg hi, hD]
    change HAlg.mul ((-2 : F) • ha 0 + ha ↑i + ha (-↑i)) ((-2 : F) • hs 0 j + hs 1 j + hs 2 j) = _
    simp only [HAlg.mul_add_left, mul_add_right, HAlg.smul_mul_left, smul_mul_right]
    change (-2 : F) • ((-2 : F) • hmul (ha 0) (hs 0 j) + hmul (ha 0) (hs 1 j) + hmul (ha 0) (hs 2 j)) +
        ((-2 : F) • hmul (ha ↑i) (hs 0 j) + hmul (ha ↑i) (hs 1 j) + hmul (ha ↑i) (hs 2 j)) +
        ((-2 : F) • hmul (ha (-↑i)) (hs 0 j) + hmul (ha (-↑i)) (hs 1 j) + hmul (ha (-↑i)) (hs 2 j)) = _
    simp only [hmul_ha_hs _ _ hj, hmulAS]
    rw [hs_mod3_eq (by omega : (0 - 1 : ℤ) % 3 = (2 : ℤ) % 3),
        hs_mod3_eq (by omega : (0 + 1 : ℤ) % 3 = (1 : ℤ) % 3),
        hs_mod3_eq (by omega : (1 - 1 : ℤ) % 3 = (0 : ℤ) % 3),
        hs_mod3_eq (by omega : (1 + 1 : ℤ) % 3 = (2 : ℤ) % 3),
        hs_mod3_eq (by omega : (2 - 1 : ℤ) % 3 = (1 : ℤ) % 3),
        hs_mod3_eq (by omega : (2 + 1 : ℤ) % 3 = (0 : ℤ) % 3)]
    have h00 : starCoef (F := F) 0 0 = 0 := starCoef_eq_zero (by omega)
    have h01 : starCoef (F := F) 0 1 = 1 := starCoef_eq_one (by omega)
    have h02 : starCoef (F := F) 0 2 = -1 := starCoef_eq_neg_one (by omega)
    rw [h00, h01, h02]
    have himod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases himod with hm | hm | hm
    · rw [if_pos hm]
      have s1 : starCoef (F := F) ↑i 0 = 0 := starCoef_eq_zero (by omega)
      have s2 : starCoef (F := F) ↑i 1 = 1 := starCoef_eq_one (by omega)
      have s3 : starCoef (F := F) ↑i 2 = -1 := starCoef_eq_neg_one (by omega)
      have s4 : starCoef (F := F) (-↑i) 0 = 0 := starCoef_eq_zero (by omega)
      have s5 : starCoef (F := F) (-↑i) 1 = 1 := starCoef_eq_one (by omega)
      have s6 : starCoef (F := F) (-↑i) 2 = -1 := starCoef_eq_neg_one (by omega)
      rw [s1, s2, s3, s4, s5, s6]; module
    · rw [if_neg (by omega)]
      have s1 : starCoef (F := F) ↑i 0 = -1 := starCoef_eq_neg_one (by omega)
      have s2 : starCoef (F := F) ↑i 1 = 0 := starCoef_eq_zero (by omega)
      have s3 : starCoef (F := F) ↑i 2 = 1 := starCoef_eq_one (by omega)
      have s4 : starCoef (F := F) (-↑i) 0 = 1 := starCoef_eq_one (by omega)
      have s5 : starCoef (F := F) (-↑i) 1 = -1 := starCoef_eq_neg_one (by omega)
      have s6 : starCoef (F := F) (-↑i) 2 = 0 := starCoef_eq_zero (by omega)
      rw [s1, s2, s3, s4, s5, s6]
      have hr0 : (-2 : F) • ((-2 : F) • ha (F := F) 0 + ha (0 - ↑j) + ha (0 + ↑j) - hs 0 j - (0 : F) • (hs 2 j - hs 1 j)) +
          ((-2 : F) • ha 0 + ha (0 - ↑j) + ha (0 + ↑j) - hs 1 j - (1 : F) • (hs 0 j - hs 2 j)) +
          ((-2 : F) • ha 0 + ha (0 - ↑j) + ha (0 + ↑j) - hs 2 j - (-1 : F) • (hs 1 j - hs 0 j)) = 0 := by module
      have hr1 : (-2 : F) • ((-2 : F) • ha (F := F) ↑i + ha (↑i - ↑j) + ha (↑i + ↑j) - hs 0 j - (-1 : F) • (hs 2 j - hs 1 j)) +
          ((-2 : F) • ha ↑i + ha (↑i - ↑j) + ha (↑i + ↑j) - hs 1 j - (0 : F) • (hs 0 j - hs 2 j)) +
          ((-2 : F) • ha ↑i + ha (↑i - ↑j) + ha (↑i + ↑j) - hs 2 j - (1 : F) • (hs 1 j - hs 0 j)) =
          (3 : F) • hs 0 j - (3 : F) • hs 2 j := by module
      have hr2 : (-2 : F) • ((-2 : F) • ha (F := F) (-↑i) + ha (-↑i - ↑j) + ha (-↑i + ↑j) - hs 0 j - (1 : F) • (hs 2 j - hs 1 j)) +
          ((-2 : F) • ha (-↑i) + ha (-↑i - ↑j) + ha (-↑i + ↑j) - hs 1 j - (-1 : F) • (hs 0 j - hs 2 j)) +
          ((-2 : F) • ha (-↑i) + ha (-↑i - ↑j) + ha (-↑i + ↑j) - hs 2 j - (0 : F) • (hs 1 j - hs 0 j)) =
          (3 : F) • hs 0 j - (3 : F) • hs 1 j := by module
      rw [hr0, hr1, hr2, smul_zero, zero_add]
      have hdiff : (((3 : F) • hs (F := F) 0 j - (3 : F) • hs 2 j) + ((3 : F) • hs 0 j - (3 : F) • hs 1 j)) -
          (2 : F) • ((-2 : F) • hs 0 j + hs 1 j + hs 2 j) =
          (10 : F) • hs 0 j + (-5 : F) • hs 1 j + (-5 : F) • hs 2 j := by module
      have h10 : (10 : F) • hs (F := F) 0 j = 0 := by
        rw [show (10 : F) = (2 : F) * 5 by ring, mul_smul, h5s, smul_zero]
      have h5n : ∀ x : Hhat F, (-5 : F) • x = 0 := fun x => by rw [neg_smul, h5s, neg_zero]
      exact sub_eq_zero.mp (hdiff.trans (by simp only [h10, h5n, add_zero]))
    · rw [if_neg (by omega)]
      have s1 : starCoef (F := F) ↑i 0 = 1 := starCoef_eq_one (by omega)
      have s2 : starCoef (F := F) ↑i 1 = -1 := starCoef_eq_neg_one (by omega)
      have s3 : starCoef (F := F) ↑i 2 = 0 := starCoef_eq_zero (by omega)
      have s4 : starCoef (F := F) (-↑i) 0 = -1 := starCoef_eq_neg_one (by omega)
      have s5 : starCoef (F := F) (-↑i) 1 = 0 := starCoef_eq_zero (by omega)
      have s6 : starCoef (F := F) (-↑i) 2 = 1 := starCoef_eq_one (by omega)
      rw [s1, s2, s3, s4, s5, s6]
      have hr0 : (-2 : F) • ((-2 : F) • ha (F := F) 0 + ha (0 - ↑j) + ha (0 + ↑j) - hs 0 j - (0 : F) • (hs 2 j - hs 1 j)) +
          ((-2 : F) • ha 0 + ha (0 - ↑j) + ha (0 + ↑j) - hs 1 j - (1 : F) • (hs 0 j - hs 2 j)) +
          ((-2 : F) • ha 0 + ha (0 - ↑j) + ha (0 + ↑j) - hs 2 j - (-1 : F) • (hs 1 j - hs 0 j)) = 0 := by module
      have hr1 : (-2 : F) • ((-2 : F) • ha (F := F) ↑i + ha (↑i - ↑j) + ha (↑i + ↑j) - hs 0 j - (1 : F) • (hs 2 j - hs 1 j)) +
          ((-2 : F) • ha ↑i + ha (↑i - ↑j) + ha (↑i + ↑j) - hs 1 j - (-1 : F) • (hs 0 j - hs 2 j)) +
          ((-2 : F) • ha ↑i + ha (↑i - ↑j) + ha (↑i + ↑j) - hs 2 j - (0 : F) • (hs 1 j - hs 0 j)) =
          (3 : F) • hs 0 j - (3 : F) • hs 1 j := by module
      have hr2 : (-2 : F) • ((-2 : F) • ha (F := F) (-↑i) + ha (-↑i - ↑j) + ha (-↑i + ↑j) - hs 0 j - (-1 : F) • (hs 2 j - hs 1 j)) +
          ((-2 : F) • ha (-↑i) + ha (-↑i - ↑j) + ha (-↑i + ↑j) - hs 1 j - (0 : F) • (hs 0 j - hs 2 j)) +
          ((-2 : F) • ha (-↑i) + ha (-↑i - ↑j) + ha (-↑i + ↑j) - hs 2 j - (1 : F) • (hs 1 j - hs 0 j)) =
          (3 : F) • hs 0 j - (3 : F) • hs 2 j := by module
      rw [hr0, hr1, hr2, smul_zero, zero_add]
      have hdiff : (((3 : F) • hs (F := F) 0 j - (3 : F) • hs 1 j) + ((3 : F) • hs 0 j - (3 : F) • hs 2 j)) -
          (2 : F) • ((-2 : F) • hs 0 j + hs 1 j + hs 2 j) =
          (10 : F) • hs 0 j + (-5 : F) • hs 1 j + (-5 : F) • hs 2 j := by module
      have h10 : (10 : F) • hs (F := F) 0 j = 0 := by
        rw [show (10 : F) = (2 : F) * 5 by ring, mul_smul, h5s, smul_zero]
      have h5n : ∀ x : Hhat F, (-5 : F) • x = 0 := fun x => by rw [neg_smul, h5s, neg_zero]
      exact sub_eq_zero.mp (hdiff.trans (by simp only [h10, h5n, add_zero]))

private lemma hmul_hs0_hD {F : Type} [Field F] (h5 : CharP F 5) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    hmul (F := F) (hs 0 i) (hD j) = if i % 3 = 0 then 0 else (2 : F) • hD j := by
  by_cases hj3 : j % 3 ≠ 0
  · rw [hD_not_div3 hj3, smul_zero, ite_self]; exact mul_zero_right HAlg _
  · push Not at hj3
    have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
    dsimp only [hD]
    change HAlg.mul (hs 0 i) ((-2 : F) • hs 0 j + hs 1 j + hs 2 j) = _
    simp only [mul_add_right, smul_mul_right]
    change (-2 : F) • hmul (hs 0 i) (hs 0 j) + hmul (hs 0 i) (hs 1 j) + hmul (hs 0 i) (hs 2 j) = _
    rw [hmul_hs_hs _ _ _ _ hi hj, hmul_hs_hs _ _ _ _ hi hj, hmul_hs_hs _ _ _ _ hi hj]
    simp only [hmulSS]
    by_cases hi3 : i % 3 = 0
    · rw [if_pos hi3]
      have hnot : ¬ (i % 3 ≠ 0 ∨ j % 3 ≠ 0) := by omega
      simp only [if_neg hnot]
      have e01 : (0 : ℤ) % 3 ≠ (1 : ℤ) % 3 := by decide
      have e02 : (0 : ℤ) % 3 ≠ (2 : ℤ) % 3 := by decide
      simp only [if_true, if_neg e01, if_neg e02]
      have u01 : (3 - (0 : ℤ) % 3 - (1 : ℤ) % 3 : ℤ) = 2 := by decide
      have u02 : (3 - (0 : ℤ) % 3 - (2 : ℤ) % 3 : ℤ) = 1 := by decide
      simp only [u01, u02]; module
    · rw [if_neg hi3]
      have hor : i % 3 ≠ 0 ∨ j % 3 ≠ 0 := Or.inl hi3
      simp only [if_pos hor]
      module

-- Let's state the 6 fusion lemmas directly for membership in H0Sub / H2Sub (handling i=0, i%3≠0 cleanly)!
private lemma hU_mul_hU_mem {F : Type} [Field F] (h5 : CharP F 5) (i j : ℕ) :
    HAlg.mul (hU (F := F) i) (hU j) ∈ H0Sub F := by
  by_cases hi : i = 0
  · subst hi; rw [hU_zero, mul_zero_left]; exact (H0Sub F).zero_mem
  by_cases hj : j = 0
  · subst hj; rw [hU_zero, mul_zero_right]; exact (H0Sub F).zero_mem
  have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
  let d := Int.natAbs ((i : ℤ) - j)
  let s := i + j
  let uij : Hhat F := (-2 : F) • hU i - (2 : F) • hU j + hU d + hU s
  have hmem : -uij - (2 : F) • hD d - (2 : F) • hD s ∈ H0Sub F := by
    have hu : uij ∈ H0Sub F :=
      (H0Sub F).add_mem ((H0Sub F).add_mem ((H0Sub F).sub_mem
        ((H0Sub F).smul_mem _ (hU_mem_H0 i)) ((H0Sub F).smul_mem _ (hU_mem_H0 j)))
        (hU_mem_H0 d)) (hU_mem_H0 s)
    exact (H0Sub F).sub_mem ((H0Sub F).sub_mem ((H0Sub F).neg_mem hu)
      ((H0Sub F).smul_mem _ (hD_mem_H0 d))) ((H0Sub F).smul_mem _ (hD_mem_H0 s))
  have heq : HAlg.mul (hU (F := F) i) (hU j) =
      if i % 3 = 0 ∨ j % 3 = 0 then -uij else -uij - (2 : F) • hD d - (2 : F) • hD s := by
    -- Expand (hC i + 2 hs 0 i) * (hC j + 2 hs 0 j)
    have hexp : HAlg.mul (hU (F := F) i) (hU j) =
        hmul (hC i) (hC j) + (2 : F) • hmul (hC i) (hs 0 j) + (2 : F) • hmul (hC j) (hs 0 i) +
        (4 : F) • hmul (hs 0 i) (hs 0 j) := by
      dsimp only [hU]
      simp only [HAlg.mul_add_left, mul_add_right, HAlg.smul_mul_left, smul_mul_right]
      simp only [show ∀ x y : Hhat F, HAlg.mul x y = hmul x y from fun _ _ => rfl]
      rw [hmul_comm (hs 0 i) (hC j)]; module
    rw [hexp, hmul_hC_hC h5 hi hj, hmul_hC_hs0 h5 hi hj, hmul_hC_hs0 h5 hj hi, hmul_hs_hs _ _ _ _ hi hj]
    have hd_sym : Int.natAbs ((j : ℤ) - i) = d := by
      dsimp only [d]; rw [← Int.natAbs_neg]; congr 1; ring
    have hs_sym : j + i = s := Nat.add_comm j i
    rw [hd_sym, hs_sym]
    have h4_eq : ∀ x : Hhat F, (4 : F) • x = -x := fun x => by
      have : (4 : F) • x - (-x) = (5 : F) • x := by module
      exact sub_eq_zero.mp (this.trans (h5s x))
    -- Simplify hs_0 * hs_0 in both cases!
    by_cases hij3 : i % 3 = 0 ∨ j % 3 = 0
    · rw [if_pos hij3]
      have hss0 : hmulSS (F := F) 0 i 0 j = (2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s) := by
        dsimp only [hmulSS]
        by_cases hor : i % 3 ≠ 0 ∨ j % 3 ≠ 0
        · rw [if_pos hor]
          have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
          have hs3 : s % 3 ≠ 0 := by dsimp only [s]; omega
          rw [hs_not_div3 1 hd3, hs_not_div3 2 hd3, hs_not_div3 1 hs3, hs_not_div3 2 hs3]
          have : ((2 : F) • (hs (F := F) 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 0 d + hs 0 d + hs 0 s + hs 0 s + hs 0 s)) -
              ((2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s)) = (-5 : F) • hs 0 d + (-5 : F) • hs 0 s := by module
          exact sub_eq_zero.mp (this.trans (by rw [neg_smul, neg_smul, h5s, h5s]; simp))
        · rw [if_neg hor, if_pos rfl]
      have hsig : hs (F := F) (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s =
          (2 : F) • hs 0 d + (2 : F) • hs 0 s := by
        rcases hij3 with hi0 | hj0
        · simp only [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (0 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (0 : ℤ) % 3)]; module
        · by_cases hi0 : i % 3 = 0
          · simp only [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (0 : ℤ) % 3),
                hs_mod3_eq (by omega : (i : ℤ) % 3 = (0 : ℤ) % 3)]; module
          · have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
            have hs3 : s % 3 ≠ 0 := by dsimp only [s]; omega
            rw [hs_not_div3 (-↑i) hd3, hs_not_div3 (↑i) hd3, hs_not_div3 (-↑i) hs3, hs_not_div3 (↑i) hs3]; module
      rw [hss0]
      have hdiff : (hs (F := F) 0 i + hs 0 j + hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s +
          (2 : F) • ((-2 : F) • hC i - (2 : F) • hC j + hC d + hC s) +
          (2 : F) • ((-2 : F) • hC j - (2 : F) • hC i + hC d + hC s) +
          (4 : F) • ((2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s))) - (-uij) =
          (hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s - ((2 : F) • hs 0 d + (2 : F) • hs 0 s)) +
          (-10 : F) • hC i + (-10 : F) • hC j + (5 : F) • hC d + (5 : F) • hC s +
          (5 : F) • hs 0 i + (5 : F) • hs 0 j := by
        dsimp only [uij, hU]; module
      rw [hsig, sub_self, zero_add] at hdiff
      have h10ns : ∀ x : Hhat F, (-10 : F) • x = 0 := fun x => by
        rw [show (-10 : F) = (-2 : F) * 5 by ring, mul_smul, h5s, smul_zero]
      have hz : (-10 : F) • hC (F := F) i + (-10 : F) • hC j + (5 : F) • hC d + (5 : F) • hC s +
          (5 : F) • hs 0 i + (5 : F) • hs 0 j = 0 := by
        simp only [h10ns, h5s, add_zero]
      exact sub_eq_zero.mp (hdiff.trans hz)
    · rw [if_neg hij3]
      push Not at hij3
      have hor : i % 3 ≠ 0 ∨ j % 3 ≠ 0 := Or.inl hij3.1
      have hss0 : hmulSS (F := F) 0 i 0 j =
          (2 : F) • (hs 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 1 d + hs 2 d + hs 0 s + hs 1 s + hs 2 s) := by
        dsimp only [hmulSS]; rw [if_pos hor]
      have hsig : ∀ m, hs (F := F) (-↑i) m + hs ↑i m = hs 1 m + hs 2 m := by
        intro m
        have hm : i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hm with hm | hm
        · rw [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (2 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (1 : ℤ) % 3)]; abel
        · rw [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (1 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (2 : ℤ) % 3)]
      rw [hss0]
      have hdiff : (hs (F := F) 0 i + hs 0 j + hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s +
          (2 : F) • ((-2 : F) • hC i - (2 : F) • hC j + hC d + hC s) +
          (2 : F) • ((-2 : F) • hC j - (2 : F) • hC i + hC d + hC s) +
          (4 : F) • ((2 : F) • (hs 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 1 d + hs 2 d + hs 0 s + hs 1 s + hs 2 s))) -
          (-uij - (2 : F) • hD d - (2 : F) • hD s) =
          ((hs (-↑i) d + hs ↑i d) - (hs 1 d + hs 2 d)) + ((hs (-↑i) s + hs ↑i s) - (hs 1 s + hs 2 s)) +
          (-10 : F) • hC i + (-10 : F) • hC j + (5 : F) • hC d + (5 : F) • hC s +
          (5 : F) • hs 0 i + (5 : F) • hs 0 j + (-10 : F) • hs 0 d + (-5 : F) • hs 1 d + (-5 : F) • hs 2 d +
          (-10 : F) • hs 0 s + (-5 : F) • hs 1 s + (-5 : F) • hs 2 s := by
        dsimp only [uij, hU, hD]; module
      rw [hsig d, hsig s, sub_self, sub_self, zero_add, zero_add] at hdiff
      have h10ns : ∀ x : Hhat F, (-10 : F) • x = 0 := fun x => by
        rw [show (-10 : F) = (-2 : F) * 5 by ring, mul_smul, h5s, smul_zero]
      have h5ns : ∀ x : Hhat F, (-5 : F) • x = 0 := fun x => by rw [neg_smul, h5s, neg_zero]
      have hz : (-10 : F) • hC (F := F) i + (-10 : F) • hC j + (5 : F) • hC d + (5 : F) • hC s +
          (5 : F) • hs 0 i + (5 : F) • hs 0 j + (-10 : F) • hs 0 d + (-5 : F) • hs 1 d + (-5 : F) • hs 2 d +
          (-10 : F) • hs 0 s + (-5 : F) • hs 1 s + (-5 : F) • hs 2 s = 0 := by
        simp only [h10ns, h5ns, h5s, add_zero]
      exact sub_eq_zero.mp (hdiff.trans hz)
  rw [heq]
  split_ifs
  · exact (H0Sub F).neg_mem ((H0Sub F).add_mem ((H0Sub F).add_mem ((H0Sub F).sub_mem
      ((H0Sub F).smul_mem _ (hU_mem_H0 i)) ((H0Sub F).smul_mem _ (hU_mem_H0 j)))
      (hU_mem_H0 d)) (hU_mem_H0 s))
  · exact hmem

private lemma hU_mul_hD_mem {F : Type} [Field F] (h5 : CharP F 5) (i j : ℕ) :
    HAlg.mul (hU (F := F) i) (hD j) ∈ H0Sub F := by
  by_cases hi : i = 0
  · subst hi; rw [hU_zero, mul_zero_left]; exact (H0Sub F).zero_mem
  by_cases hj : j = 0
  · subst hj; rw [hD_zero, mul_zero_right]; exact (H0Sub F).zero_mem
  have hexp : HAlg.mul (hU (F := F) i) (hD j) = hmul (hC i) (hD j) + (2 : F) • hmul (hs 0 i) (hD j) := by
    dsimp only [hU]; simp only [HAlg.mul_add_left, HAlg.smul_mul_left]; rfl
  rw [hexp, hmul_hC_hD h5 hi hj, hmul_hs0_hD h5 hi hj]
  split_ifs
  · simp [(H0Sub F).zero_mem]
  · exact (H0Sub F).add_mem ((H0Sub F).smul_mem _ (hD_mem_H0 j)) ((H0Sub F).smul_mem _ ((H0Sub F).smul_mem _ (hD_mem_H0 j)))

private lemma hD_mul_hD_mem {F : Type} [Field F] (h5 : CharP F 5) (i j : ℕ) :
    HAlg.mul (hD (F := F) i) (hD j) ∈ H0Sub F := by
  by_cases hi : i = 0
  · subst hi; rw [hD_zero, mul_zero_left]; exact (H0Sub F).zero_mem
  by_cases hj : j = 0
  · subst hj; rw [hD_zero, mul_zero_right]; exact (H0Sub F).zero_mem
  by_cases hi3 : i % 3 ≠ 0
  · rw [hD_not_div3 hi3, mul_zero_left]; exact (H0Sub F).zero_mem
  by_cases hj3 : j % 3 ≠ 0
  · rw [hD_not_div3 hj3, mul_zero_right]; exact (H0Sub F).zero_mem
  push Not at hi3 hj3
  have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
  let d := Int.natAbs ((i : ℤ) - j)
  let s := i + j
  have heq : HAlg.mul (hD (F := F) i) (hD j) = hD i + hD j + (2 : F) • hD d + (2 : F) • hD s := by
    dsimp only [hD]
    simp only [HAlg.mul_add_left, mul_add_right, HAlg.smul_mul_left, smul_mul_right]
    change (-2 : F) • ((-2 : F) • hmul (hs 0 i) (hs 0 j) + hmul (hs 0 i) (hs 1 j) + hmul (hs 0 i) (hs 2 j)) +
        ((-2 : F) • hmul (hs 1 i) (hs 0 j) + hmul (hs 1 i) (hs 1 j) + hmul (hs 1 i) (hs 2 j)) +
        ((-2 : F) • hmul (hs 2 i) (hs 0 j) + hmul (hs 2 i) (hs 1 j) + hmul (hs 2 i) (hs 2 j)) = _
    simp only [hmul_hs_hs _ _ _ _ hi hj, hmulSS, if_neg (by omega : ¬ (i % 3 ≠ 0 ∨ j % 3 ≠ 0))]
    have e01 : (0 : ℤ) % 3 ≠ (1 : ℤ) % 3 := by decide
    have e02 : (0 : ℤ) % 3 ≠ (2 : ℤ) % 3 := by decide
    have e10 : (1 : ℤ) % 3 ≠ (0 : ℤ) % 3 := by decide
    have e12 : (1 : ℤ) % 3 ≠ (2 : ℤ) % 3 := by decide
    have e20 : (2 : ℤ) % 3 ≠ (0 : ℤ) % 3 := by decide
    have e21 : (2 : ℤ) % 3 ≠ (1 : ℤ) % 3 := by decide
    simp only [if_true, if_neg e01, if_neg e02, if_neg e10, if_neg e12, if_neg e20, if_neg e21]
    have u01 : (3 - (0 : ℤ) % 3 - (1 : ℤ) % 3 : ℤ) = 2 := by decide
    have u02 : (3 - (0 : ℤ) % 3 - (2 : ℤ) % 3 : ℤ) = 1 := by decide
    have u10 : (3 - (1 : ℤ) % 3 - (0 : ℤ) % 3 : ℤ) = 2 := by decide
    have u12 : (3 - (1 : ℤ) % 3 - (2 : ℤ) % 3 : ℤ) = 0 := by decide
    have u20 : (3 - (2 : ℤ) % 3 - (0 : ℤ) % 3 : ℤ) = 1 := by decide
    have u21 : (3 - (2 : ℤ) % 3 - (1 : ℤ) % 3 : ℤ) = 0 := by decide
    simp only [u01, u02, u10, u12, u20, u21]
    have hrow0 : (-2 : F) • ((2 : F) • (hs (F := F) 0 i + hs 0 j) - (hs 0 d + hs 0 s)) +
          ((2 : F) • (hs 0 i + hs 1 i - hs 2 i + (hs 0 j + hs 1 j - hs 2 j)) -
            (hs 0 d + hs 1 d - hs 2 d + (hs 0 s + hs 1 s - hs 2 s))) +
          ((2 : F) • (hs 0 i + hs 2 i - hs 1 i + (hs 0 j + hs 2 j - hs 1 j)) -
            (hs 0 d + hs 2 d - hs 1 d + (hs 0 s + hs 2 s - hs 1 s))) = 0 := by module
    have hrow1 : (-2 : F) • ((2 : F) • (hs (F := F) 1 i + hs 0 i - hs 2 i + (hs 1 j + hs 0 j - hs 2 j)) -
            (hs 1 d + hs 0 d - hs 2 d + (hs 1 s + hs 0 s - hs 2 s))) +
          ((2 : F) • (hs 1 i + hs 1 j) - (hs 1 d + hs 1 s)) +
          ((2 : F) • (hs 1 i + hs 2 i - hs 0 i + (hs 1 j + hs 2 j - hs 0 j)) -
            (hs 1 d + hs 2 d - hs 0 d + (hs 1 s + hs 2 s - hs 0 s))) =
          (-6 : F) • (hs 0 i + hs 0 j) + (6 : F) • (hs 2 i + hs 2 j) +
          (3 : F) • (hs 0 d + hs 0 s) - (3 : F) • (hs 2 d + hs 2 s) := by module
    have hrow2 : (-2 : F) • ((2 : F) • (hs (F := F) 2 i + hs 0 i - hs 1 i + (hs 2 j + hs 0 j - hs 1 j)) -
            (hs 2 d + hs 0 d - hs 1 d + (hs 2 s + hs 0 s - hs 1 s))) +
          ((2 : F) • (hs 2 i + hs 1 i - hs 0 i + (hs 2 j + hs 1 j - hs 0 j)) -
            (hs 2 d + hs 1 d - hs 0 d + (hs 2 s + hs 1 s - hs 0 s))) +
          ((2 : F) • (hs 2 i + hs 2 j) - (hs 2 d + hs 2 s)) =
          (-6 : F) • (hs 0 i + hs 0 j) + (6 : F) • (hs 1 i + hs 1 j) +
          (3 : F) • (hs 0 d + hs 0 s) - (3 : F) • (hs 1 d + hs 1 s) := by module
    rw [hrow0, hrow1, hrow2, smul_zero, zero_add]
    have hdiff : (((-6 : F) • (hs (F := F) 0 i + hs 0 j) + (6 : F) • (hs 2 i + hs 2 j) +
          (3 : F) • (hs 0 d + hs 0 s) - (3 : F) • (hs 2 d + hs 2 s)) +
        ((-6 : F) • (hs 0 i + hs 0 j) + (6 : F) • (hs 1 i + hs 1 j) +
          (3 : F) • (hs 0 d + hs 0 s) - (3 : F) • (hs 1 d + hs 1 s))) -
        ((-2 : F) • hs 0 i + hs 1 i + hs 2 i + ((-2 : F) • hs 0 j + hs 1 j + hs 2 j) +
          (2 : F) • ((-2 : F) • hs 0 d + hs 1 d + hs 2 d) + (2 : F) • ((-2 : F) • hs 0 s + hs 1 s + hs 2 s)) =
        (5 : F) • ((-2 : F) • hs 0 i + hs 1 i + hs 2 i) + (5 : F) • ((-2 : F) • hs 0 j + hs 1 j + hs 2 j) +
        (-5 : F) • ((-2 : F) • hs 0 d + hs 1 d + hs 2 d) + (-5 : F) • ((-2 : F) • hs 0 s + hs 1 s + hs 2 s) := by module
    have h5ns : ∀ x : Hhat F, (-5 : F) • x = 0 := fun x => by rw [neg_smul, h5s, neg_zero]
    exact sub_eq_zero.mp (hdiff.trans (by simp only [h5s, h5ns, add_zero]))
  rw [heq]
  exact (H0Sub F).add_mem ((H0Sub F).add_mem ((H0Sub F).add_mem (hD_mem_H0 i) (hD_mem_H0 j))
    ((H0Sub F).smul_mem _ (hD_mem_H0 d))) ((H0Sub F).smul_mem _ (hD_mem_H0 s))

private lemma hU_mul_hV_mem {F : Type} [Field F] (h5 : CharP F 5) (i j : ℕ) :
    HAlg.mul (hU (F := F) i) (hV j) ∈ H2Sub F := by
  by_cases hi : i = 0
  · subst hi; rw [hU_zero, mul_zero_left]; exact (H2Sub F).zero_mem
  by_cases hj : j = 0
  · subst hj; rw [hV_zero, mul_zero_right]; exact (H2Sub F).zero_mem
  have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
  let d := Int.natAbs ((i : ℤ) - j)
  let s := i + j
  let vij : Hhat F := (-2 : F) • hV i - (2 : F) • hV j + hV d + hV s
  have heq : HAlg.mul (hU (F := F) i) (hV j) = vij := by
    have hexp : HAlg.mul (hU (F := F) i) (hV j) =
        hmul (hC i) (hC j) - hmul (hC i) (hs 0 j) + (2 : F) • hmul (hC j) (hs 0 i) -
        (2 : F) • hmul (hs 0 i) (hs 0 j) := by
      dsimp only [hU, hV]
      simp only [HAlg.mul_add_left, mul_sub_right, HAlg.smul_mul_left]
      simp only [show ∀ x y : Hhat F, HAlg.mul x y = hmul x y from fun _ _ => rfl]
      rw [hmul_comm (hs 0 i) (hC j)]; module
    rw [hexp, hmul_hC_hC h5 hi hj, hmul_hC_hs0 h5 hi hj, hmul_hC_hs0 h5 hj hi, hmul_hs_hs _ _ _ _ hi hj]
    have hd_sym : Int.natAbs ((j : ℤ) - i) = d := by
      dsimp only [d]; rw [← Int.natAbs_neg]; congr 1; ring
    have hs_sym : j + i = s := Nat.add_comm j i
    rw [hd_sym, hs_sym]
    by_cases hij3 : i % 3 = 0 ∨ j % 3 = 0
    · have hss0 : hmulSS (F := F) 0 i 0 j = (2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s) := by
        dsimp only [hmulSS]
        by_cases hor : i % 3 ≠ 0 ∨ j % 3 ≠ 0
        · rw [if_pos hor]
          have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
          have hs3 : s % 3 ≠ 0 := by dsimp only [s]; omega
          rw [hs_not_div3 1 hd3, hs_not_div3 2 hd3, hs_not_div3 1 hs3, hs_not_div3 2 hs3]
          have : ((2 : F) • (hs (F := F) 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 0 d + hs 0 d + hs 0 s + hs 0 s + hs 0 s)) -
              ((2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s)) = (-5 : F) • hs 0 d + (-5 : F) • hs 0 s := by module
          exact sub_eq_zero.mp (this.trans (by rw [neg_smul, neg_smul, h5s, h5s]; simp))
        · rw [if_neg hor, if_pos rfl]
      have hsig : hs (F := F) (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s = (2 : F) • hs 0 d + (2 : F) • hs 0 s := by
        rcases hij3 with hi0 | hj0
        · simp only [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (0 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (0 : ℤ) % 3)]; module
        · by_cases hi0 : i % 3 = 0
          · simp only [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (0 : ℤ) % 3),
                hs_mod3_eq (by omega : (i : ℤ) % 3 = (0 : ℤ) % 3)]; module
          · have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
            have hs3 : s % 3 ≠ 0 := by dsimp only [s]; omega
            rw [hs_not_div3 (-↑i) hd3, hs_not_div3 (↑i) hd3, hs_not_div3 (-↑i) hs3, hs_not_div3 (↑i) hs3]; module
      rw [hss0]
      have hdiff : (hs (F := F) 0 i + hs 0 j + hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s -
          ((-2 : F) • hC i - (2 : F) • hC j + hC d + hC s) +
          (2 : F) • ((-2 : F) • hC j - (2 : F) • hC i + hC d + hC s) -
          (2 : F) • ((2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s))) - vij =
          (hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s - ((2 : F) • hs 0 d + (2 : F) • hs 0 s)) +
          (-5 : F) • hs 0 i + (-5 : F) • hs 0 j + (5 : F) • hs 0 d + (5 : F) • hs 0 s := by
        dsimp only [vij, hV]; module
      rw [hsig, sub_self, zero_add] at hdiff
      have hz : (-5 : F) • hs (F := F) 0 i + (-5 : F) • hs 0 j + (5 : F) • hs 0 d + (5 : F) • hs 0 s = 0 := by
        simp [neg_smul, h5s]
      exact sub_eq_zero.mp (hdiff.trans hz)
    · push Not at hij3
      have hor : i % 3 ≠ 0 ∨ j % 3 ≠ 0 := Or.inl hij3.1
      have hss0 : hmulSS (F := F) 0 i 0 j =
          (2 : F) • (hs 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 1 d + hs 2 d + hs 0 s + hs 1 s + hs 2 s) := by
        dsimp only [hmulSS]; rw [if_pos hor]
      have hsig : ∀ m, hs (F := F) (-↑i) m + hs ↑i m = hs 1 m + hs 2 m := by
        intro m
        have hm : i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hm with hm | hm
        · rw [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (2 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (1 : ℤ) % 3)]; abel
        · rw [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (1 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (2 : ℤ) % 3)]
      rw [hss0]
      have hdiff : (hs (F := F) 0 i + hs 0 j + hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s -
          ((-2 : F) • hC i - (2 : F) • hC j + hC d + hC s) +
          (2 : F) • ((-2 : F) • hC j - (2 : F) • hC i + hC d + hC s) -
          (2 : F) • ((2 : F) • (hs 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 1 d + hs 2 d + hs 0 s + hs 1 s + hs 2 s))) - vij =
          ((hs (-↑i) d + hs ↑i d) - (hs 1 d + hs 2 d)) + ((hs (-↑i) s + hs ↑i s) - (hs 1 s + hs 2 s)) +
          (-5 : F) • hs 0 i + (-5 : F) • hs 0 j +
          (5 : F) • hs 0 d + (5 : F) • hs 1 d + (5 : F) • hs 2 d +
          (5 : F) • hs 0 s + (5 : F) • hs 1 s + (5 : F) • hs 2 s := by
        dsimp only [vij, hV]; module
      rw [hsig d, hsig s, sub_self, sub_self, zero_add, zero_add] at hdiff
      have hz : (-5 : F) • hs (F := F) 0 i + (-5 : F) • hs 0 j +
          (5 : F) • hs 0 d + (5 : F) • hs 1 d + (5 : F) • hs 2 d +
          (5 : F) • hs 0 s + (5 : F) • hs 1 s + (5 : F) • hs 2 s = 0 := by
        simp [neg_smul, h5s]
      exact sub_eq_zero.mp (hdiff.trans hz)
  rw [heq]
  exact (H2Sub F).add_mem ((H2Sub F).add_mem ((H2Sub F).sub_mem
    ((H2Sub F).smul_mem _ (hV_mem_H2 i)) ((H2Sub F).smul_mem _ (hV_mem_H2 j)))
    (hV_mem_H2 d)) (hV_mem_H2 s)

private lemma hD_mul_hV_mem {F : Type} [Field F] (h5 : CharP F 5) (i j : ℕ) :
    HAlg.mul (hD (F := F) i) (hV j) ∈ H2Sub F := by
  by_cases hi : i = 0
  · subst hi; rw [hD_zero, mul_zero_left]; exact (H2Sub F).zero_mem
  by_cases hj : j = 0
  · subst hj; rw [hV_zero, mul_zero_right]; exact (H2Sub F).zero_mem
  have hexp : HAlg.mul (hD (F := F) i) (hV j) = hmul (hC j) (hD i) - hmul (hs 0 j) (hD i) := by
    rw [HAlg.mul_comm]; dsimp only [hV]; simp only [mul_sub_left]; rfl
  rw [hexp, hmul_hC_hD h5 hj hi, hmul_hs0_hD h5 hj hi, sub_self]
  exact (H2Sub F).zero_mem

private lemma hV_mul_hV_mem {F : Type} [Field F] (h5 : CharP F 5) (i j : ℕ) :
    HAlg.mul (hV (F := F) i) (hV j) ∈ H0Sub F := by
  by_cases hi : i = 0
  · subst hi; rw [hV_zero, mul_zero_left]; exact (H0Sub F).zero_mem
  by_cases hj : j = 0
  · subst hj; rw [hV_zero, mul_zero_right]; exact (H0Sub F).zero_mem
  have h5s : ∀ x : Hhat F, (5 : F) • x = 0 := char5_smul_five h5
  let d := Int.natAbs ((i : ℤ) - j)
  let s := i + j
  let uij : Hhat F := (-2 : F) • hU i - (2 : F) • hU j + hU d + hU s
  have heq : HAlg.mul (hV (F := F) i) (hV j) =
      if i % 3 = 0 ∨ j % 3 = 0 then (-2 : F) • uij else (-2 : F) • uij - hD d - hD s := by
    have hexp : HAlg.mul (hV (F := F) i) (hV j) =
        hmul (hC i) (hC j) - hmul (hC i) (hs 0 j) - hmul (hC j) (hs 0 i) + hmul (hs 0 i) (hs 0 j) := by
      dsimp only [hV]
      simp only [mul_sub_left, mul_sub_right]
      simp only [show ∀ x y : Hhat F, HAlg.mul x y = hmul x y from fun _ _ => rfl]
      rw [hmul_comm (hs 0 i) (hC j)]; module
    rw [hexp, hmul_hC_hC h5 hi hj, hmul_hC_hs0 h5 hi hj, hmul_hC_hs0 h5 hj hi, hmul_hs_hs _ _ _ _ hi hj]
    have hd_sym : Int.natAbs ((j : ℤ) - i) = d := by
      dsimp only [d]; rw [← Int.natAbs_neg]; congr 1; ring
    have hs_sym : j + i = s := Nat.add_comm j i
    rw [hd_sym, hs_sym]
    by_cases hij3 : i % 3 = 0 ∨ j % 3 = 0
    · rw [if_pos hij3]
      have hss0 : hmulSS (F := F) 0 i 0 j = (2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s) := by
        dsimp only [hmulSS]
        by_cases hor : i % 3 ≠ 0 ∨ j % 3 ≠ 0
        · rw [if_pos hor]
          have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
          have hs3 : s % 3 ≠ 0 := by dsimp only [s]; omega
          rw [hs_not_div3 1 hd3, hs_not_div3 2 hd3, hs_not_div3 1 hs3, hs_not_div3 2 hs3]
          have : ((2 : F) • (hs (F := F) 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 0 d + hs 0 d + hs 0 s + hs 0 s + hs 0 s)) -
              ((2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s)) = (-5 : F) • hs 0 d + (-5 : F) • hs 0 s := by module
          exact sub_eq_zero.mp (this.trans (by rw [neg_smul, neg_smul, h5s, h5s]; simp))
        · rw [if_neg hor, if_pos rfl]
      have hsig : hs (F := F) (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s = (2 : F) • hs 0 d + (2 : F) • hs 0 s := by
        rcases hij3 with hi0 | hj0
        · simp only [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (0 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (0 : ℤ) % 3)]; module
        · by_cases hi0 : i % 3 = 0
          · simp only [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (0 : ℤ) % 3),
                hs_mod3_eq (by omega : (i : ℤ) % 3 = (0 : ℤ) % 3)]; module
          · have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
            have hs3 : s % 3 ≠ 0 := by dsimp only [s]; omega
            rw [hs_not_div3 (-↑i) hd3, hs_not_div3 (↑i) hd3, hs_not_div3 (-↑i) hs3, hs_not_div3 (↑i) hs3]; module
      rw [hss0]
      have hdiff : (hs (F := F) 0 i + hs 0 j + hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s -
          ((-2 : F) • hC i - (2 : F) • hC j + hC d + hC s) -
          ((-2 : F) • hC j - (2 : F) • hC i + hC d + hC s) +
          ((2 : F) • (hs 0 i + hs 0 j) - (hs 0 d + hs 0 s))) - (-2 : F) • uij =
          (hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s - ((2 : F) • hs 0 d + (2 : F) • hs 0 s)) +
          (-5 : F) • hs 0 i + (-5 : F) • hs 0 j + (5 : F) • hs 0 d + (5 : F) • hs 0 s := by
        dsimp only [uij, hU]; module
      rw [hsig, sub_self, zero_add] at hdiff
      have hz : (-5 : F) • hs (F := F) 0 i + (-5 : F) • hs 0 j + (5 : F) • hs 0 d + (5 : F) • hs 0 s = 0 := by
        simp [neg_smul, h5s]
      exact sub_eq_zero.mp (hdiff.trans hz)
    · rw [if_neg hij3]
      push Not at hij3
      have hor : i % 3 ≠ 0 ∨ j % 3 ≠ 0 := Or.inl hij3.1
      have hss0 : hmulSS (F := F) 0 i 0 j =
          (2 : F) • (hs 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 1 d + hs 2 d + hs 0 s + hs 1 s + hs 2 s) := by
        dsimp only [hmulSS]; rw [if_pos hor]
      have hsig : ∀ m, hs (F := F) (-↑i) m + hs ↑i m = hs 1 m + hs 2 m := by
        intro m
        have hm : i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hm with hm | hm
        · rw [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (2 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (1 : ℤ) % 3)]; abel
        · rw [hs_mod3_eq (by omega : (-(i : ℤ)) % 3 = (1 : ℤ) % 3),
              hs_mod3_eq (by omega : (i : ℤ) % 3 = (2 : ℤ) % 3)]
      rw [hss0]
      have hdiff : (hs (F := F) 0 i + hs 0 j + hs (-↑i) d + hs ↑i d + hs (-↑i) s + hs ↑i s -
          ((-2 : F) • hC i - (2 : F) • hC j + hC d + hC s) -
          ((-2 : F) • hC j - (2 : F) • hC i + hC d + hC s) +
          ((2 : F) • (hs 0 i + hs 0 j) - (2 : F) • (hs 0 d + hs 1 d + hs 2 d + hs 0 s + hs 1 s + hs 2 s))) -
          ((-2 : F) • uij - hD d - hD s) =
          ((hs (-↑i) d + hs ↑i d) - (hs 1 d + hs 2 d)) + ((hs (-↑i) s + hs ↑i s) - (hs 1 s + hs 2 s)) +
          (-5 : F) • hs 0 i + (-5 : F) • hs 0 j := by
        dsimp only [uij, hU, hD]; module
      rw [hsig d, hsig s, sub_self, sub_self, zero_add, zero_add] at hdiff
      have hz : (-5 : F) • hs (F := F) 0 i + (-5 : F) • hs 0 j = 0 := by simp [neg_smul, h5s]
      exact sub_eq_zero.mp (hdiff.trans hz)
  rw [heq]
  have hu : uij ∈ H0Sub F :=
    (H0Sub F).add_mem ((H0Sub F).add_mem ((H0Sub F).sub_mem
      ((H0Sub F).smul_mem _ (hU_mem_H0 i)) ((H0Sub F).smul_mem _ (hU_mem_H0 j)))
      (hU_mem_H0 d)) (hU_mem_H0 s)
  split_ifs
  · exact (H0Sub F).smul_mem _ hu
  · exact (H0Sub F).sub_mem ((H0Sub F).sub_mem ((H0Sub F).smul_mem _ hu) (hD_mem_H0 d)) (hD_mem_H0 s)

-- Action of htau0 on H0Sub, H2Sub, Hm2Sub
private lemma htau0_on_H0 {F : Type} [Field F] {x : Hhat F} (hx : x ∈ H0Sub F) : htau0 x = x := by
  refine Submodule.span_induction (p := fun v _ => htau0 v = v) ?_ (map_zero _)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2]) (fun c _ _ h => by rw [map_smul, h]) hx
  rintro v (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · by_cases hn : n = 0
    · subst hn; rw [hU_zero, map_zero]
    · simp only [hU, hC, if_neg hn, map_add, map_smul, htau0_ha, htau0_hs, neg_zero, neg_neg]; abel
  · simp only [hD, map_add, map_smul, htau0_hs, neg_zero]
    rw [hs_mod3_eq (by omega : (-1 : ℤ) % 3 = (2 : ℤ) % 3),
        hs_mod3_eq (by omega : (-2 : ℤ) % 3 = (1 : ℤ) % 3)]; abel

private lemma htau0_on_H2 {F : Type} [Field F] {x : Hhat F} (hx : x ∈ H2Sub F) : htau0 x = x := by
  refine Submodule.span_induction (p := fun v _ => htau0 v = v) ?_ (map_zero _)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2]) (fun c _ _ h => by rw [map_smul, h]) hx
  rintro v ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst hn; rw [hV_zero, map_zero]
  · simp only [hV, hC, if_neg hn, map_sub, map_add, map_smul, htau0_ha, htau0_hs, neg_zero, neg_neg]; abel

private lemma htau0_on_Hm2 {F : Type} [Field F] {x : Hhat F} (hx : x ∈ Hm2Sub F) : htau0 x = -x := by
  refine Submodule.span_induction (p := fun v _ => htau0 v = -v) ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, neg_add]) (fun c _ _ h => by rw [map_smul, h, smul_neg]) hx
  rintro v (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · simp only [hW, map_sub, htau0_ha, neg_neg]; abel
  · simp only [hWbar, map_sub, htau0_hs]
    rw [hs_mod3_eq (by omega : (-1 : ℤ) % 3 = (2 : ℤ) % 3),
        hs_mod3_eq (by omega : (-2 : ℤ) % 3 = (1 : ℤ) % 3)]; abel

private lemma Hhat_axis_a0 {F : Type} [Field F] (h5 : CharP F 5) :
    IsPrimMonsterHalfAxis (HAlg (F := F)) (ha 0) := by
  have heigs := eig_eq_HSub (F := F) h5
  have ha0ne : ha (F := F) 0 ≠ 0 := by
    intro h; have := congrArg (fun f : Hhat F => f (HBasis.a 0)) h; simp [ha] at this
  refine ⟨ha0ne, ha0_idem h5, ⟨hlam0, hlam0_ha 0, fun v => hlam0_eig h5 (by simp), fun v => hlam0_eig h5 (by simp),
      fun v => hlam0_eig h5 (by simp), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases Hhat_decomp_sub h5 x with ⟨v₀, hv₀, v₂, hv₂, vh, hvh, heq⟩
    exact ⟨v₀, H0Sub_le_eig h5 hv₀, v₂, H2Sub_le_eig h5 hv₂, vh, Hm2Sub_le_eig h5 hvh, heq⟩
  · -- 0 * 0 ⊆ 0
    intro x hx y hy
    rw [heigs.1] at hx hy ⊢
    refine Submodule.span_induction (p := fun u _ => HAlg.mul u y ∈ H0Sub F) ?_
      (by rw [mul_zero_left]; exact (H0Sub F).zero_mem)
      (fun _ _ _ _ h1 h2 => by rw [HAlg.mul_add_left]; exact (H0Sub F).add_mem h1 h2)
      (fun c _ _ h => by rw [HAlg.smul_mul_left]; exact (H0Sub F).smul_mem c h) hx
    rintro u (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine Submodule.span_induction (p := fun w _ => HAlg.mul (hU i) w ∈ H0Sub F) ?_
        (by rw [mul_zero_right]; exact (H0Sub F).zero_mem)
        (fun _ _ _ _ h1 h2 => by rw [mul_add_right]; exact (H0Sub F).add_mem h1 h2)
        (fun c _ _ h => by rw [smul_mul_right]; exact (H0Sub F).smul_mem c h) hy
      rintro w (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact hU_mul_hU_mem h5 i j
      · exact hU_mul_hD_mem h5 i j
    · refine Submodule.span_induction (p := fun w _ => HAlg.mul (hD i) w ∈ H0Sub F) ?_
        (by rw [mul_zero_right]; exact (H0Sub F).zero_mem)
        (fun _ _ _ _ h1 h2 => by rw [mul_add_right]; exact (H0Sub F).add_mem h1 h2)
        (fun c _ _ h => by rw [smul_mul_right]; exact (H0Sub F).smul_mem c h) hy
      rintro w (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · rw [HAlg.mul_comm]; exact hU_mul_hD_mem h5 j i
      · exact hD_mul_hD_mem h5 i j
  · -- 0 * 2 ⊆ 2
    intro x hx y hy
    rw [heigs.1] at hx; rw [heigs.2.1] at hy ⊢
    refine Submodule.span_induction (p := fun u _ => HAlg.mul u y ∈ H2Sub F) ?_
      (by rw [mul_zero_left]; exact (H2Sub F).zero_mem)
      (fun _ _ _ _ h1 h2 => by rw [HAlg.mul_add_left]; exact (H2Sub F).add_mem h1 h2)
      (fun c _ _ h => by rw [HAlg.smul_mul_left]; exact (H2Sub F).smul_mem c h) hx
    rintro u (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine Submodule.span_induction (p := fun w _ => HAlg.mul (hU i) w ∈ H2Sub F) ?_
        (by rw [mul_zero_right]; exact (H2Sub F).zero_mem)
        (fun _ _ _ _ h1 h2 => by rw [mul_add_right]; exact (H2Sub F).add_mem h1 h2)
        (fun c _ _ h => by rw [smul_mul_right]; exact (H2Sub F).smul_mem c h) hy
      rintro w ⟨j, rfl⟩; exact hU_mul_hV_mem h5 i j
    · refine Submodule.span_induction (p := fun w _ => HAlg.mul (hD i) w ∈ H2Sub F) ?_
        (by rw [mul_zero_right]; exact (H2Sub F).zero_mem)
        (fun _ _ _ _ h1 h2 => by rw [mul_add_right]; exact (H2Sub F).add_mem h1 h2)
        (fun c _ _ h => by rw [smul_mul_right]; exact (H2Sub F).smul_mem c h) hy
      rintro w ⟨j, rfl⟩; exact hD_mul_hV_mem h5 i j
  · -- 2 * 2 ⊆ {1, 0} (in fact ⊆ 0!)
    intro x hx y hy
    rw [heigs.2.1] at hx hy
    have hmem : HAlg.mul x y ∈ H0Sub F := by
      refine Submodule.span_induction (p := fun u _ => HAlg.mul u y ∈ H0Sub F) ?_
        (by rw [mul_zero_left]; exact (H0Sub F).zero_mem)
        (fun _ _ _ _ h1 h2 => by rw [HAlg.mul_add_left]; exact (H0Sub F).add_mem h1 h2)
        (fun c _ _ h => by rw [HAlg.smul_mul_left]; exact (H0Sub F).smul_mem c h) hx
      rintro u ⟨i, rfl⟩
      refine Submodule.span_induction (p := fun w _ => HAlg.mul (hV i) w ∈ H0Sub F) ?_
        (by rw [mul_zero_right]; exact (H0Sub F).zero_mem)
        (fun _ _ _ _ h1 h2 => by rw [mul_add_right]; exact (H0Sub F).add_mem h1 h2)
        (fun c _ _ h => by rw [smul_mul_right]; exact (H0Sub F).smul_mem c h) hy
      rintro w ⟨j, rfl⟩; exact hV_mul_hV_mem h5 i j
    exact ⟨0, HAlg.mul x y, H0Sub_le_eig h5 hmem, by simp⟩
  · -- {0, 2} * (-2) ⊆ (-2) via htau0_aut!
    intro x hx y hy
    have htx : htau0 x = x := by
      rcases hx with h0 | h2
      · exact htau0_on_H0 ((heigs.1 x).mp h0)
      · exact htau0_on_H2 ((heigs.2.1 x).mp h2)
    have hty : htau0 y = -y := htau0_on_Hm2 ((heigs.2.2 y).mp hy)
    have htxy : htau0 (HAlg.mul x y) = -(HAlg.mul x y) := by
      rw [htau0_aut, htx, hty, mul_neg_right]
    rcases Hhat_decomp_sub h5 (HAlg.mul x y) with ⟨v₀, hv₀, v₂, hv₂, vh, hvh, hdec⟩
    have htau_dec : htau0 (HAlg.mul x y) = (hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ - vh := by
      conv_lhs => rw [hdec]
      simp only [map_add, map_smul, htau0_ha, neg_zero, htau0_on_H0 hv₀,
        htau0_on_H2 hv₂, htau0_on_Hm2 hvh]; abel
    have heq0 : (hlam0 (HAlg.mul x y) + hlam0 (HAlg.mul x y)) • ha 0 + (v₀ + v₀) + (v₂ + v₂) + (0 : Hhat F) =
        (0 : F) • ha 0 + 0 + 0 + 0 := by
      have h1 : (hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ - vh = -((hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ + vh) := by
        rw [← htau_dec, ← hdec]; exact htxy
      have h2 : ((hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ - vh) +
          ((hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ + vh) = 0 := by rw [h1, neg_add_cancel]
      calc _ = ((hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ - vh) +
          ((hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ + vh) := by module
        _ = 0 := h2
        _ = _ := by simp
    have huniq := eig_decomp_unique h5 (ha0_idem h5)
      (eigSet_add _ _ _ (H0Sub_le_eig h5 hv₀) (H0Sub_le_eig h5 hv₀)) (eigSet_zero _ _ _)
      (eigSet_add _ _ _ (H2Sub_le_eig h5 hv₂) (H2Sub_le_eig h5 hv₂)) (eigSet_zero _ _ _)
      (eigSet_zero _ _ _) (eigSet_zero _ _ _) heq0
    have h2ne := char5_two_ne_zero h5
    have h_a : (hlam0 (HAlg.mul x y)) • ha (F := F) 0 = 0 := by
      have h2a : (2 : F) • ((hlam0 (HAlg.mul x y)) • ha (F := F) 0) = 0 := by
        calc _ = (hlam0 (HAlg.mul x y) + hlam0 (HAlg.mul x y)) • ha 0 := by module
          _ = 0 := by simpa using huniq.1
      exact (smul_eq_zero.mp h2a).resolve_left h2ne
    have h_v0 : v₀ = 0 := by
      have h2v : (2 : F) • v₀ = 0 := by
        calc _ = v₀ + v₀ := by module
          _ = 0 := huniq.2.1
      exact (smul_eq_zero.mp h2v).resolve_left h2ne
    have h_v2 : v₂ = 0 := by
      have h2v : (2 : F) • v₂ = 0 := by
        calc _ = v₂ + v₂ := by module
          _ = 0 := huniq.2.2.1
      exact (smul_eq_zero.mp h2v).resolve_left h2ne
    rw [hdec, h_a, h_v0, h_v2, zero_add, zero_add, zero_add]
    exact Hm2Sub_le_eig h5 hvh
  · -- (-2) * (-2) ⊆ {1, 0, 2} via htau0_aut!
    intro x hx y hy
    have htx : htau0 x = -x := htau0_on_Hm2 ((heigs.2.2 x).mp hx)
    have hty : htau0 y = -y := htau0_on_Hm2 ((heigs.2.2 y).mp hy)
    have htxy : htau0 (HAlg.mul x y) = HAlg.mul x y := by
      rw [htau0_aut, htx, hty, mul_neg_left, mul_neg_right, neg_neg]
    rcases Hhat_decomp_sub h5 (HAlg.mul x y) with ⟨v₀, hv₀, v₂, hv₂, vh, hvh, hdec⟩
    have htau_dec : htau0 (HAlg.mul x y) = (hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ - vh := by
      conv_lhs => rw [hdec]
      simp only [map_add, map_smul, htau0_ha, neg_zero, htau0_on_H0 hv₀,
        htau0_on_H2 hv₂, htau0_on_Hm2 hvh]; abel
    have h2vh : (2 : F) • vh = 0 := by
      have h1 : (hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ + vh =
          (hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ - vh := by rw [← hdec, ← htau_dec, htxy]
      calc (2 : F) • vh = ((hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ + vh) -
          ((hlam0 (HAlg.mul x y)) • ha 0 + v₀ + v₂ - vh) := by module
        _ = 0 := sub_eq_zero.mpr h1
    have hvh0 : vh = 0 := (smul_eq_zero.mp h2vh).resolve_left (char5_two_ne_zero h5)
    refine ⟨hlam0 (HAlg.mul x y), v₀, H0Sub_le_eig h5 hv₀, v₂, H2Sub_le_eig h5 hv₂, ?_⟩
    conv_lhs => rw [hdec]
    rw [hvh0, add_zero]

private lemma Hhat_inf_dim {F : Type} [Field F] : ¬ FiniteDimensional F (Hhat F) := by
  intro hfin
  have : Infinite HBasis := Infinite.of_injective HBasis.a (fun _ _ h => HBasis.a.inj h)
  have : Finite HBasis := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis HBasis F (Hhat F))
  exact not_finite HBasis

/-! ## Part 2: `Ĥ` satisfies `(Ĥ₁)–(Ĥ₇)` and `λ₁ = λ₂ = 1` -/

private lemma Hhat_satisfies_relations {F : Type} [Field F] :
    SatisfiesHhatRelations (HAlg (F := F)) (ha 0) (ha 1) := by
  refine ⟨ha, hs, rfl, rfl, hs_zero, fun r _ hn => hs_not_div3 r hn,
    fun _ _ n h => hs_mod3_eq h n, fun i j => hmul_ha_ha i j, ?_, ?_, ?_, ?_⟩
  · intro i r n hn
    change hmul (ha i) (hs r n) = _
    rw [hmul_ha_hs _ _ hn]; dsimp only [hmulAS]
  · intro r t i j hi hj hor
    change hmul (hs r i) (hs t j) = _
    rw [hmul_hs_hs r i t j hi hj]; simp [hmulSS, hor]
  · intro r t i j hi hj hi3 hj3 hrt
    change hmul (hs r i) (hs t j) = _
    rw [hmul_hs_hs r i t j hi hj]
    have hnot : ¬ (i % 3 ≠ 0 ∨ j % 3 ≠ 0) := by omega
    simp [hmulSS, hnot, hrt]
  · intro r t i j hi hj hi3 hj3 hrt
    change hmul (hs r i) (hs t j) = _
    rw [hmul_hs_hs r i t j hi hj]
    have hnot : ¬ (i % 3 ≠ 0 ∨ j % 3 ≠ 0) := by omega
    simp [hmulSS, hnot, hrt]

private lemma Hhat_hasLambda12One {F : Type} [Field F] (h5 : CharP F 5) :
    HasLambda12One (HAlg (F := F)) (ha 0) (ha 1) := by
  have heigs := eig_eq_HSub (F := F) h5
  refine ⟨hlam0, htau0, hf, hlam0_ha 0,
    fun v => hlam0_eig h5 (by simp), fun v => hlam0_eig h5 (by simp), fun v => hlam0_eig h5 (by simp),
    by simp [htau0_ha],
    fun v hv => htau0_on_H0 ((heigs.1 v).mp hv),
    fun v hv => htau0_on_H2 ((heigs.2.1 v).mp hv),
    fun v hv => htau0_on_Hm2 ((heigs.2.2 v).mp hv),
    hf_aut, by simp [hf_ha], by simp [hf_ha], hlam0_ha 1, ?_⟩
  rw [htau0_ha, hf_ha, hlam0_ha]

/-! ## Part 3: Counterexample `Ĥ⁺ = Ĥ × F` disproving Theorem 1 of arXiv:2101.09506 -/

private lemma hlam0_htau0 {F : Type} [Field F] (x : Hhat F) : hlam0 (htau0 x) = hlam0 x := by
  have : hlam0 ∘ₗ htau0.toLinearMap = hlam0 (F := F) :=
    Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by cases b <;> simp [hlam0, htau0, tau0B])
  exact congr($this x)

private lemma hlam0_hf {F : Type} [Field F] (x : Hhat F) : hlam0 (hf x) = hlam0 x := by
  have : hlam0 ∘ₗ hf.toLinearMap = hlam0 (F := F) :=
    Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by cases b <;> simp [hlam0, hf, fB]; split_ifs <;> rfl)
  exact congr($this x)

private def idx36 : HBasis → Option (Fin 3 × Bool)
  | HBasis.s0 2 => some (0, false)
  | HBasis.s1 0 => some (1, false)
  | HBasis.s2 0 => some (2, false)
  | HBasis.s0 5 => some (0, true)
  | HBasis.s1 1 => some (1, true)
  | HBasis.s2 1 => some (2, true)
  | _ => none

private def epsFin3 {F : Type} [Field F] (r t : Fin 3) : F :=
  match r.val, t.val with
  | 0, 1 | 1, 2 | 2, 0 => 1
  | 1, 0 | 2, 1 | 0, 2 => -1
  | _, _ => 0

private lemma epsFin3_neg {F : Type} [Field F] (r t : Fin 3) :
    epsFin3 (F := F) (-r) (-t) = -epsFin3 r t := by
  have h2 : (-2 : Fin 3) = 1 := rfl
  fin_cases r <;> fin_cases t <;> simp [epsFin3, h2]

private lemma epsFin3_one_sub {F : Type} [Field F] (r t : Fin 3) :
    epsFin3 (F := F) (1 - r) (1 - t) = -epsFin3 r t := by
  fin_cases r <;> fin_cases t <;> simp [epsFin3]

private def omegaBasis {F : Type} [Field F] (b₁ b₂ : HBasis) : F :=
  match idx36 b₁, idx36 b₂ with
  | some (r, false), some (t, true) => epsFin3 r t
  | some (t, true), some (r, false) => epsFin3 r t
  | _, _ => 0

private lemma omegaBasis_comm {F : Type} [Field F] (b₁ b₂ : HBasis) :
    omegaBasis (F := F) b₁ b₂ = omegaBasis b₂ b₁ := by
  dsimp only [omegaBasis]
  cases idx36 b₁ with
  | none =>
    cases idx36 b₂ with
    | none => rfl
    | some p₂ => rcases p₂ with ⟨_, f₂⟩; cases f₂ <;> rfl
  | some p₁ =>
    rcases p₁ with ⟨r₁, f₁⟩
    cases idx36 b₂ with
    | none => cases f₁ <;> rfl
    | some p₂ => rcases p₂ with ⟨r₂, f₂⟩; cases f₁ <;> cases f₂ <;> rfl

private lemma idx36_tau0B (b : HBasis) :
    idx36 (tau0B b) = (idx36 b).map (fun p => (-p.1, p.2)) := by
  cases b with
  | a _ => rfl
  | s0 j =>
    match j with
    | 2 => rfl
    | 5 => rfl
    | 0 => rfl
    | 1 => rfl
    | 3 => rfl
    | 4 => rfl
    | n + 6 => rfl
  | s1 k =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rfl
  | s2 k =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rfl

private lemma idx36_fB (b : HBasis) :
    idx36 (fB b) = (idx36 b).map (fun p => (1 - p.1, p.2)) := by
  cases b with
  | a _ => rfl
  | s0 j =>
    match j with
    | 2 => rfl
    | 5 => rfl
    | 0 => rfl
    | 1 => rfl
    | 3 => rfl
    | 4 => rfl
    | n + 6 =>
      dsimp only [fB]
      split_ifs with h
      · have hk : (n + 6 + 1) / 3 - 1 ≥ 2 := by omega
        match hq : (n + 6 + 1) / 3 - 1 with
        | 0 => omega
        | 1 => omega
        | m + 2 => rfl
      · rfl
  | s1 k =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      have hge : 3 * (n + 2 + 1) - 1 ≥ 6 := by omega
      dsimp only [fB]
      match hq : 3 * (n + 2 + 1) - 1 with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | m + 6 => rfl
  | s2 k =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rfl

private lemma omegaBasis_tau0B {F : Type} [Field F] (b₁ b₂ : HBasis) :
    omegaBasis (F := F) (tau0B b₁) (tau0B b₂) = -omegaBasis b₁ b₂ := by
  dsimp only [omegaBasis]
  rw [idx36_tau0B, idx36_tau0B]
  cases idx36 b₁ with
  | none => cases idx36 b₂ <;> simp
  | some p₁ =>
    cases idx36 b₂ with
    | none => simp
    | some p₂ =>
      rcases p₁ with ⟨r₁, f₁⟩; rcases p₂ with ⟨r₂, f₂⟩
      cases f₁ <;> cases f₂ <;> simp [epsFin3_neg]

private lemma omegaBasis_fB {F : Type} [Field F] (b₁ b₂ : HBasis) :
    omegaBasis (F := F) (fB b₁) (fB b₂) = -omegaBasis b₁ b₂ := by
  dsimp only [omegaBasis]
  rw [idx36_fB, idx36_fB]
  cases idx36 b₁ with
  | none => cases idx36 b₂ <;> simp
  | some p₁ =>
    cases idx36 b₂ with
    | none => simp
    | some p₂ =>
      rcases p₁ with ⟨r₁, f₁⟩; rcases p₂ with ⟨r₂, f₂⟩
      cases f₁ <;> cases f₂ <;> simp [epsFin3_one_sub]

private noncomputable def omegaLin {F : Type} [Field F] (b₁ : HBasis) : Hhat F →ₗ[F] F :=
  Finsupp.linearCombination F (fun b₂ => omegaBasis b₁ b₂)

private noncomputable def omegaBilin {F : Type} [Field F] : Hhat F →ₗ[F] (Hhat F →ₗ[F] F) :=
  Finsupp.linearCombination F (fun b₁ => omegaLin b₁)

private noncomputable def omega {F : Type} [Field F] (x y : Hhat F) : F :=
  omegaBilin x y

private lemma omega_single {F : Type} [Field F] (b₁ b₂ : HBasis) :
    omega (F := F) (Finsupp.single b₁ 1) (Finsupp.single b₂ 1) = omegaBasis b₁ b₂ := by
  simp [omega, omegaBilin, omegaLin]

private lemma omega_comm {F : Type} [Field F] (x y : Hhat F) : omega x y = omega y x :=
  ext2 omegaBilin omegaBilin.flip (fun b₁ b₂ => by simp [omegaBilin, omegaLin, omegaBasis_comm b₁]) x y

private lemma omega_ha_left {F : Type} [Field F] (i : ℤ) (y : Hhat F) :
    omega (F := F) (ha i) y = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp [omega]
  | add y₁ y₂ ih₁ ih₂ => simp only [omega, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂, add_zero]
  | single b₂ c₂ =>
    have h1 : Finsupp.single b₂ c₂ = c₂ • Finsupp.single b₂ (1 : F) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, ha]; change omegaBilin (Finsupp.single (HBasis.a i) 1) (c₂ • Finsupp.single b₂ 1) = 0
    rw [map_smul, show omegaBilin (Finsupp.single (HBasis.a i) (1 : F)) (Finsupp.single b₂ (1 : F)) =
      omegaBasis (HBasis.a i) b₂ from omega_single (HBasis.a i) b₂]
    simp [omegaBasis, idx36]

private lemma omega_htau0 {F : Type} [Field F] (x y : Hhat F) :
    omega (htau0 x) (htau0 y) = -omega x y :=
  ext2 (omegaBilin.compl₁₂ htau0.toLinearMap htau0.toLinearMap) (-omegaBilin)
    (fun b₁ b₂ => by simp [htau0, omegaBilin, omegaLin, omegaBasis_tau0B]) x y

private lemma omega_hf {F : Type} [Field F] (x y : Hhat F) :
    omega (hf x) (hf y) = -omega x y :=
  ext2 (omegaBilin.compl₁₂ hf.toLinearMap hf.toLinearMap) (-omegaBilin)
    (fun b₁ b₂ => by simp [hf, omegaBilin, omegaLin, omegaBasis_fB]) x y

private abbrev HPlus (F : Type) [Field F] := Hhat F × F

private noncomputable def HPlusAlg {F : Type} [Field F] : CommAlgMul F (HPlus F) where
  mul p q := (HAlg.mul p.1 q.1, (-2 : F) * (hlam0 p.1 * q.2 + hlam0 q.1 * p.2) + omega p.1 q.1)
  mul_comm p q := by
    apply Prod.ext
    · exact HAlg.mul_comm p.1 q.1
    · dsimp only; rw [omega_comm p.1 q.1]; ring
  mul_add_left p q r := by
    apply Prod.ext
    · exact HAlg.mul_add_left p.1 q.1 r.1
    · change (-2 : F) * (hlam0 (p.1 + q.1) * r.2 + hlam0 r.1 * (p.2 + q.2)) + omegaBilin (p.1 + q.1) r.1 =
        ((-2 : F) * (hlam0 p.1 * r.2 + hlam0 r.1 * p.2) + omegaBilin p.1 r.1) +
        ((-2 : F) * (hlam0 q.1 * r.2 + hlam0 r.1 * q.2) + omegaBilin q.1 r.1)
      simp only [map_add, LinearMap.add_apply]; ring
  smul_mul_left c p q := by
    apply Prod.ext
    · exact HAlg.smul_mul_left c p.1 q.1
    · change (-2 : F) * (hlam0 (c • p.1) * q.2 + hlam0 q.1 * (c * p.2)) + omegaBilin (c • p.1) q.1 =
        c * ((-2 : F) * (hlam0 p.1 * q.2 + hlam0 q.1 * p.2) + omegaBilin p.1 q.1)
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

private noncomputable def tau0Plus {F : Type} [Field F] : HPlus F ≃ₗ[F] HPlus F :=
  LinearEquiv.prodCongr htau0 (LinearEquiv.neg F)

private noncomputable def fPlus {F : Type} [Field F] : HPlus F ≃ₗ[F] HPlus F :=
  LinearEquiv.prodCongr hf (LinearEquiv.neg F)

private lemma tau0Plus_aut {F : Type} [Field F] : IsAlgAut (HPlusAlg (F := F)) tau0Plus := by
  intro p q
  apply Prod.ext
  · exact htau0_aut p.1 q.1
  · change -((-2 : F) * (hlam0 p.1 * q.2 + hlam0 q.1 * p.2) + omega p.1 q.1) =
      (-2 : F) * (hlam0 (htau0 p.1) * (-q.2) + hlam0 (htau0 q.1) * (-p.2)) + omega (htau0 p.1) (htau0 q.1)
    rw [hlam0_htau0, hlam0_htau0, omega_htau0]; ring

private lemma fPlus_aut {F : Type} [Field F] : IsAlgAut (HPlusAlg (F := F)) fPlus := by
  intro p q
  apply Prod.ext
  · exact hf_aut p.1 q.1
  · change -((-2 : F) * (hlam0 p.1 * q.2 + hlam0 q.1 * p.2) + omega p.1 q.1) =
      (-2 : F) * (hlam0 (hf p.1) * (-q.2) + hlam0 (hf q.1) * (-p.2)) + omega (hf p.1) (hf q.1)
    rw [hlam0_hf, hlam0_hf, omega_hf]; ring

private lemma HPlus_mul_a0 {F : Type} [Field F] (p : HPlus F) :
    HPlusAlg.mul (ha 0, (0 : F)) p = (HAlg.mul (ha 0) p.1, (-2 : F) * p.2) := by
  apply Prod.ext
  · rfl
  · dsimp only [HPlusAlg]; rw [hlam0_ha, omega_ha_left]; ring

private lemma HPlus_axis_a0 {F : Type} [Field F] (h5 : CharP F 5) :
    IsPrimMonsterHalfAxis (HPlusAlg (F := F)) (ha 0, 0) := by
  have h2i := char5_two_inv h5
  have h2ne := char5_two_ne_zero h5
  have h4ne := char5_four_ne_zero h5
  have heigs := eig_eq_HSub (F := F) h5
  rcases Hhat_axis_a0 (F := F) h5 with ⟨ha0ne, ha0idem, -,
    h00, h02, h22, h02h, hhh⟩
  have heig0 : ∀ p : HPlus F, p ∈ eigSet HPlusAlg (ha 0, 0) 0 ↔ p.1 ∈ eigSet HAlg (ha 0) 0 ∧ p.2 = 0 := by
    intro p; constructor
    · intro hp
      have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
      rw [HPlus_mul_a0] at h1 h2
      refine ⟨h1, ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul, zero_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr h2ne)
    · rintro ⟨h1, h2⟩
      show HPlusAlg.mul (ha 0, 0) p = (0 : F) • p
      rw [HPlus_mul_a0]; exact Prod.ext h1 (by simp [h2])
  have heig2 : ∀ p : HPlus F, p ∈ eigSet HPlusAlg (ha 0, 0) 2 ↔ p.1 ∈ eigSet HAlg (ha 0) 2 ∧ p.2 = 0 := by
    intro p; constructor
    · intro hp
      have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
      rw [HPlus_mul_a0] at h1 h2
      refine ⟨h1, ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul] at h2
      have h4p : (4 : F) * p.2 = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp h4p).resolve_left h4ne
    · rintro ⟨h1, h2⟩
      show HPlusAlg.mul (ha 0, 0) p = (2 : F) • p
      rw [HPlus_mul_a0]; exact Prod.ext h1 (by simp [h2])
  have heigh : ∀ p : HPlus F, p ∈ eigSet HPlusAlg (ha 0, 0) (2 : F)⁻¹ ↔ p.1 ∈ eigSet HAlg (ha 0) (2 : F)⁻¹ := by
    intro p; constructor
    · intro hp; have h1 := congrArg Prod.fst hp; rw [HPlus_mul_a0] at h1; exact h1
    · intro h1
      show HPlusAlg.mul (ha 0, 0) p = (2 : F)⁻¹ • p
      rw [HPlus_mul_a0, h2i]; exact Prod.ext (by rwa [h2i] at h1) (by simp)
  have homega_zero_of_fix : ∀ x y : Hhat F, htau0 x = x → htau0 y = y → omega x y = 0 := by
    intro x y hx hy
    have h1 : omega x y = -omega x y := by
      calc omega x y = omega (htau0 x) (htau0 y) := by rw [hx, hy]
        _ = -omega x y := omega_htau0 x y
    have h2 : (2 : F) * omega x y = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have homega_zero_of_neg : ∀ x y : Hhat F, htau0 x = -x → htau0 y = -y → omega x y = 0 := by
    intro x y hx hy
    have h1 : omega x y = -omega x y := by
      have h' := omega_htau0 x y
      rw [hx, hy] at h'
      change omega (-x) (-y) = -omega x y at h'
      have hneg : omega (-x) (-y) = omega x y := by
        dsimp only [omega]; rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      rw [hneg] at h'; exact h'
    have h2 : (2 : F) * omega x y = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  refine ⟨fun h => ha0ne (congrArg Prod.fst h), by rw [HPlus_mul_a0, ha0idem]; simp,
    ⟨hlam0.comp (LinearMap.fst F (Hhat F) F), by simp [hlam0_ha],
      fun p hp => hlam0_eig h5 (by simp) ((heig0 p).mp hp).1,
      fun p hp => hlam0_eig h5 (by simp) ((heig2 p).mp hp).1,
      fun p hp => hlam0_eig h5 (by simp) ((heigh p).mp hp), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rcases Hhat_decomp_sub h5 p.1 with ⟨v₀, hv₀, v₂, hv₂, vh, hvh, hsum⟩
    refine ⟨(v₀, 0), (heig0 _).mpr ⟨H0Sub_le_eig h5 hv₀, rfl⟩, (v₂, 0), (heig2 _).mpr ⟨H2Sub_le_eig h5 hv₂, rfl⟩,
            (vh, p.2), (heigh _).mpr (Hm2Sub_le_eig h5 hvh), ?_⟩
    exact Prod.ext (by simpa using hsum) (by simp)
  · intro p hp q hq
    rcases (heig0 p).mp hp with ⟨hp1, hp2⟩; rcases (heig0 q).mp hq with ⟨hq1, hq2⟩
    refine (heig0 _).mpr ⟨h00 _ hp1 _ hq1, ?_⟩
    dsimp only [HPlusAlg]; rw [hp2, hq2]
    have hom := homega_zero_of_fix p.1 q.1 (htau0_on_H0 ((heigs.1 _).mp hp1)) (htau0_on_H0 ((heigs.1 _).mp hq1))
    rw [hom]; ring
  · intro p hp q hq
    rcases (heig0 p).mp hp with ⟨hp1, hp2⟩; rcases (heig2 q).mp hq with ⟨hq1, hq2⟩
    refine (heig2 _).mpr ⟨h02 _ hp1 _ hq1, ?_⟩
    dsimp only [HPlusAlg]; rw [hp2, hq2]
    have hom := homega_zero_of_fix p.1 q.1 (htau0_on_H0 ((heigs.1 _).mp hp1)) (htau0_on_H2 ((heigs.2.1 _).mp hq1))
    rw [hom]; ring
  · intro p hp q hq
    rcases (heig2 p).mp hp with ⟨hp1, hp2⟩; rcases (heig2 q).mp hq with ⟨hq1, hq2⟩
    rcases h22 _ hp1 _ hq1 with ⟨c, z, hz, heq⟩
    refine ⟨c, (z, 0), (heig0 _).mpr ⟨hz, rfl⟩, ?_⟩
    apply Prod.ext
    · exact heq
    · dsimp only [HPlusAlg]; rw [hp2, hq2]
      have hom := homega_zero_of_fix p.1 q.1 (htau0_on_H2 ((heigs.2.1 _).mp hp1)) (htau0_on_H2 ((heigs.2.1 _).mp hq1))
      rw [hom]; simp
  · intro p hp q hq
    have hp1 : p.1 ∈ eigSet HAlg (ha 0) 0 ∨ p.1 ∈ eigSet HAlg (ha 0) 2 :=
      hp.imp (fun h => ((heig0 p).mp h).1) (fun h => ((heig2 p).mp h).1)
    exact (heigh _).mpr (h02h _ hp1 _ ((heigh q).mp hq))
  · intro p hp q hq
    have hp1 := (heigh p).mp hp; have hq1 := (heigh q).mp hq
    rcases hhh _ hp1 _ hq1 with ⟨c, z₀, hz₀, z₂, hz₂, heq⟩
    refine ⟨c, (z₀, 0), (heig0 _).mpr ⟨hz₀, rfl⟩, (z₂, 0), (heig2 _).mpr ⟨hz₂, rfl⟩, ?_⟩
    apply Prod.ext
    · exact heq
    · dsimp only [HPlusAlg]
      have hlp := hlam0_eig h5 (by simp) hp1
      have hlq := hlam0_eig h5 (by simp) hq1
      have hom := homega_zero_of_neg p.1 q.1 (htau0_on_Hm2 ((heigs.2.2 _).mp hp1)) (htau0_on_Hm2 ((heigs.2.2 _).mp hq1))
      rw [hlp, hlq, hom]; simp

private lemma HPlus_two_generated {F : Type} [Field F] :
    IsTwoGenerated (HPlusAlg (F := F)) (ha 0, 0) (ha 1, 0) := by
  intro S hS h0 h1
  have hmul_a_y : ∀ (i : ℤ) (y : Hhat F), HPlusAlg.mul (ha i, 0) (y, 0) = (HAlg.mul (ha i) y, 0) := by
    intro i y; exact Prod.ext rfl (by dsimp only [HPlusAlg]; rw [omega_ha_left]; ring)
  have hT := span_top (S.comap (LinearMap.inl F _ F)) (gen_lem HAlg ha hs _ (fun r _ hn => hs_not_div3 r hn)
    hmul_ha_ha (fun i r _ hn => hmul_ha_hs i r hn) (fun i hi y hy => by
      simpa [hmul_a_y] using hS _ (Submodule.mem_comap.1 hi) _ (Submodule.mem_comap.1 hy)) h0 h1)
  have hall : ∀ x : Hhat F, (x, (0 : F)) ∈ S := fun x => by simpa using hT.ge (Submodule.mem_top (x := x))
  have hz : ((0 : Hhat F), (1 : F)) ∈ S := by
    have hm := hS _ (hall (hs 0 3)) _ (hall (hs 1 6))
    have hom : omega (F := F) (hs 0 3) (hs 1 6) = 1 := by
      have h03 : hs (F := F) 0 3 = Finsupp.single (HBasis.s0 2) 1 := hs_s0 2
      have h16 : hs (F := F) 1 6 = Finsupp.single (HBasis.s1 1) 1 := hs_s1 1
      rw [h03, h16, omega_single]; simp [omegaBasis, idx36, epsFin3]
    have hprod : HPlusAlg.mul (hs (F := F) 0 3, (0 : F)) (hs 1 6, (0 : F)) =
        (HAlg.mul (hs 0 3) (hs 1 6), (1 : F)) := by
      exact Prod.ext rfl (by dsimp only [HPlusAlg]; rw [hom]; ring)
    rw [hprod] at hm
    have hsub := S.sub_mem hm (hall (HAlg.mul (hs 0 3) (hs 1 6)))
    convert hsub using 1; apply Prod.ext <;> simp
  rw [eq_top_iff]; rintro ⟨x, c⟩ _
  have hcomb := S.add_mem (hall x) (S.smul_mem c hz)
  convert hcomb using 1; apply Prod.ext <;> simp

private lemma HPlus_hasLambda12One {F : Type} [Field F] (h5 : CharP F 5) :
    HasLambda12One (HPlusAlg (F := F)) (ha 0, 0) (ha 1, 0) := by
  have heigs := eig_eq_HSub (F := F) h5
  have h2ne := char5_two_ne_zero h5
  have h4ne := char5_four_ne_zero h5
  refine ⟨hlam0.comp (LinearMap.fst F (Hhat F) F), tau0Plus, fPlus, by simp [hlam0_ha],
    fun p hp => by
      have h1 := congrArg Prod.fst hp; rw [HPlus_mul_a0] at h1
      exact hlam0_eig h5 (by simp) h1,
    fun p hp => by
      have h1 := congrArg Prod.fst hp; rw [HPlus_mul_a0] at h1
      exact hlam0_eig h5 (by simp) h1,
    fun p hp => by
      have h1 := congrArg Prod.fst hp; rw [HPlus_mul_a0] at h1
      exact hlam0_eig h5 (by simp) h1,
    by exact Prod.ext (by simp [tau0Plus, htau0_ha]) (by simp [tau0Plus]),
    fun p hp => by
      have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; rw [HPlus_mul_a0] at h1 h2
      simp only [Prod.smul_snd, smul_eq_mul, zero_mul] at h2
      have hp2 : p.2 = 0 := (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr h2ne)
      exact Prod.ext (htau0_on_H0 ((heigs.1 _).mp h1)) (by simp [tau0Plus, hp2]),
    fun p hp => by
      have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; rw [HPlus_mul_a0] at h1 h2
      simp only [Prod.smul_snd, smul_eq_mul] at h2
      have hp2 : p.2 = 0 := (mul_eq_zero.mp (by linear_combination -h2 : (4 : F) * p.2 = 0)).resolve_left h4ne
      exact Prod.ext (htau0_on_H2 ((heigs.2.1 _).mp h1)) (by simp [tau0Plus, hp2]),
    fun p hp => by
      have h1 := congrArg Prod.fst hp; rw [HPlus_mul_a0] at h1
      exact Prod.ext (htau0_on_Hm2 ((heigs.2.2 _).mp h1)) (by simp [tau0Plus]),
    fPlus_aut,
    by exact Prod.ext (by simp [fPlus, hf_ha]) (by simp [fPlus]),
    by exact Prod.ext (by simp [fPlus, hf_ha]) (by simp [fPlus]),
    by simp [hlam0_ha],
    by simp [tau0Plus, fPlus, htau0_ha, hf_ha, hlam0_ha]⟩

private lemma HPlus_frob {F : Type} [Field F] (h5 : CharP F 5) :
    ∃ β : HPlus F →ₗ[F] HPlus F →ₗ[F] F,
      (∀ x y, β x y = β y x) ∧
      (∀ x y z, β (HPlusAlg.mul x y) z = β x (HPlusAlg.mul y z)) ∧
      β (ha 0, 0) (ha 0, 0) = 1 := by
  let L : HPlus F →ₗ[F] F := hlam0.comp (LinearMap.fst F (Hhat F) F)
  let β : HPlus F →ₗ[F] HPlus F →ₗ[F] F := LinearMap.smulRight L L
  refine ⟨β, fun x y => by simp [β, mul_comm], fun x y z => ?_, by simp [β, L, hlam0_ha]⟩
  simp only [β, LinearMap.smulRight_apply, L, LinearMap.comp_apply, LinearMap.fst_apply]
  change hlam0 (HAlg.mul x.1 y.1) * hlam0 z.1 = hlam0 x.1 * hlam0 (HAlg.mul y.1 z.1)
  rw [hlam0_hmul h5, hlam0_hmul h5]; ring

private lemma HPlus_no_hom {F : Type} [Field F] (h5 : CharP F 5)
    {H : Type} [AddCommGroup H] [Module F H] (A : CommAlgMul F H) (a₀ a₁ : H)
    (hrel : SatisfiesHhatRelations A a₀ a₁) :
    ¬ ∃ φ : H →ₗ[F] HPlus F, IsAlgHom A HPlusAlg φ ∧ φ a₀ = (ha 0, 0) ∧ φ a₁ = (ha 1, 0) := by
  rintro ⟨φ, hhom, hφ0, hφ1⟩
  obtain ⟨a, s, rfl, rfl, -, h3, -, h1, h2, -, -, hH5⟩ := hrel
  obtain ⟨-, key⟩ := gen_lem (prodAlg A HAlg) (fun i => (a i, ha i)) (fun r n => (s r n, hs r n))
    ((LinearMap.fst F _ F).comp φ).graph (fun r n hn => Prod.ext (h3 r n hn) (hs_not_div3 r hn))
    (fun i j => Prod.ext (h1 i j) (hmul_ha_ha i j)) (fun i r n hn => Prod.ext (h2 i r n hn) (hmul_ha_hs i r hn))
    (fun i hi y hy => by
      simp only [LinearMap.mem_graph_iff, LinearMap.comp_apply, LinearMap.fst_apply] at *
      change HAlg.mul _ _ = (φ (A.mul _ _)).1; rw [hhom, hi, hy]; rfl)
    (by simp [hφ0]) (by simp [hφ1])
  simp only [LinearMap.mem_graph_iff, LinearMap.comp_apply, LinearMap.fst_apply] at key
  have heq_s : A.mul (s 0 3) (s 1 6) = A.mul (s 1 3) (s 0 6) := by
    have h1 := hH5 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2 := hH5 1 0 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h1 h2
    rw [h1, h2]
    have hT : ∀ q : ℕ, s 0 q + s 1 q - s (3 - (0 : ℤ) % 3 - (1 : ℤ) % 3) q =
        s 1 q + s 0 q - s (3 - (1 : ℤ) % 3 - (0 : ℤ) % 3) q := fun q => by
      have : (3 - (0 : ℤ) % 3 - (1 : ℤ) % 3) = (3 - (1 : ℤ) % 3 - (0 : ℤ) % 3) := by decide
      rw [this, add_comm (s 0 q)]
    simp only [hT]
  have hφ_eq := congrArg (fun x => (φ x).2) heq_s
  rw [hhom, hhom] at hφ_eq
  dsimp only [HPlusAlg] at hφ_eq
  have hom1 : omega (F := F) (hs 0 3) (hs 1 6) = 1 := by
    rw [hs_s0 2, hs_s1 1, omega_single]; simp [omegaBasis, idx36, epsFin3]
  have hom2 : omega (F := F) (hs 1 3) (hs 0 6) = -1 := by
    rw [hs_s1 0, hs_s0 5, omega_single]; simp [omegaBasis, idx36, epsFin3]
  simp only [← key, hlam0_hs, zero_mul, add_zero, mul_zero, hom1, hom2] at hφ_eq
  exact char5_two_ne_zero h5 (by linear_combination hφ_eq : (2 : F) = 0)

/-! ## Main Theorem Proof -/

private theorem main_proof : type_of% @main := by
  intro F _ h5
  refine ⟨⟨Hhat F, inferInstance, inferInstance, HAlg, ha 0, ha 1, ?_, Hhat_hasLambda12One h5,
      Hhat_satisfies_relations, Hhat_inf_dim⟩,
    ⟨HPlus F, inferInstance, inferInstance, HPlusAlg, (ha 0, 0), (ha 1, 0), ?_,
      HPlus_hasLambda12One h5, HPlus_frob h5, fun H _ _ A a₀ a₁ hrel => HPlus_no_hom h5 A a₀ a₁ hrel⟩⟩
  · refine ⟨Hhat_axis_a0 h5, ?_, Hhat_two_generated, hf, hf_aut, by simp [hf_ha], by simp [hf_ha]⟩
    have hax1 := isPrimMonsterHalfAxis_map hf_aut (Hhat_axis_a0 (F := F) h5)
    simpa [hf_ha] using hax1
  · refine ⟨HPlus_axis_a0 h5, ?_, HPlus_two_generated, fPlus, fPlus_aut,
      by apply Prod.ext <;> simp [fPlus, hf_ha], by apply Prod.ext <;> simp [fPlus, hf_ha]⟩
    have hax1 := isPrimMonsterHalfAxis_map fPlus_aut (HPlus_axis_a0 (F := F) h5)
    convert hax1 using 1; apply Prod.ext <;> simp [fPlus, hf_ha]

end OMA.P_arxiv_2101_09506

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_09506.main :=
  OMA.P_arxiv_2101_09506.main_proof
