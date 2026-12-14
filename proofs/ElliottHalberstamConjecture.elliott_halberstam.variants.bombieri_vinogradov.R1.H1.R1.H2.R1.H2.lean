import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1_H2_R1
import Mathlib
noncomputable section
namespace V
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
instance (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _
abbrev D := DirichletCharacter ℂ
abbrev Z := ZMod
abbrev Λ := ArithmeticFunction.vonMangoldt
abbrev μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
abbrev ζ : ArithmeticFunction ℝ := ArithmeticFunction.zeta
abbrev φ := Nat.totient
abbrev β := Nat.divisorsAntidiagonal
abbrev γ := @Nat.mem_divisorsAntidiagonal
abbrev η := @Nat.right_ne_zero_of_mem_divisorsAntidiagonal
abbrev θ := @ArithmeticFunction.mul_apply
abbrev κ := @mul_le_mul_of_nonneg_left
abbrev ν := @mul_le_mul_of_nonneg_right
abbrev σ := @mul_le_mul
abbrev τ := @mul_nonneg
abbrev ψ := @abs_of_nonneg
abbrev ω := Real.log_natCast_nonneg
abbrev Γ := @Real.log_le_log
abbrev Δ := @div_le_div_of_nonneg_right
abbrev Θ := @Finset.sum_congr
abbrev Ξ := @Finset.sum_le_sum
abbrev Φ := @Finset.sum_le_sum_of_subset_of_nonneg
abbrev Ψ := @Finset.mem_Icc
abbrev Ω := @Finset.mem_filter
abbrev υ := @Finset.mem_range
abbrev ς := @norm_sum_le
abbrev Α := @pow_le_pow_left₀
abbrev Β := Real.fourierChar
abbrev Ε := @ZMod.stdAddChar
abbrev Ζ := @ArithmeticFunction.vonMangoldt_nonneg
abbrev Η := @ArithmeticFunction.vonMangoldt_le_log
abbrev Κ := ArithmeticFunction.moebius_eq_or
abbrev Μ := @ArithmeticFunction.zeta_apply_ne
abbrev Ν := @DirichletCharacter.norm_le_one
abbrev Ο := @norm_nonneg
abbrev Ρ := @sq_nonneg
abbrev Τ := @Real.sqrt_nonneg
abbrev Υ := @Real.sqrt_le_sqrt
abbrev Χ := @Complex.normSq_eq_conj_mul_self
abbrev À := @Nat.le_div_iff_mul_le
abbrev Á := @Nat.pos_of_ne_zero
abbrev Â := @MeasureTheory.integral_indicator
abbrev Ã := @norm_mul
abbrev Ä := @Finset.mul_sum
abbrev Å := @Finset.sum_mul
abbrev Æ := @Finset.sum_nonneg
abbrev Ç := @Finset.sum_eq_zero
abbrev È := @Finset.sum_add_distrib
abbrev É := @Complex.norm_real
abbrev Ê := @Complex.ofReal_sum
abbrev Ë := @Complex.ofReal_mul
abbrev Ì := Complex.I
abbrev Í := Complex.exp
abbrev Î := @Complex.normSq_eq_norm_sq
abbrev Ï := @Complex.norm_conj
abbrev Ð := @Nat.mul_comm
abbrev Ñ := @Nat.mul_pos
abbrev Ò := @Nat.ne_of_gt
abbrev Ó := @Nat.cast_mul
abbrev Ô := @Nat.one_le_iff_ne_zero
abbrev Õ := @Nat.le_of_lt_succ
abbrev Ö := @Nat.le_mul_of_pos_right
abbrev Ø := @Nat.lt_floor_add_one
abbrev Ù := ArithmeticFunction.vonMangoldt_mul_zeta
abbrev Ú := Real.continuous_fourierChar
abbrev Û := @Circle.smul_def
abbrev Ü := @Nat.pow_log_le_self
abbrev Ý := @Real.log_nonneg
abbrev Þ := @Real.log_mul
abbrev ß := @Real.sqrt_eq_rpow
abbrev à := @Real.sq_sqrt
abbrev á := @Real.rpow_mul
abbrev â := @Finset.sum_comm
abbrev ã := @Finset.le_sup'
abbrev ä := @norm_add_le
abbrev å := @pow_nonneg
abbrev æ := @MeasureTheory.ae_of_all
abbrev ç := @Finset.sum_filter
abbrev è := @Real.log_le_sub_one_of_pos
abbrev é := @Real.mul_self_sqrt
abbrev ê := @nsmul_eq_mul
section
open Finset

lemma č
    {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (y : ℕ) :
    ∑ n ∈ Icc 1 y, ∑ pr ∈ β n,
        F pr.1 pr.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij
    (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases mem_sigma.1 hx with ⟨hn, hp⟩
    rcases γ.1 hp with ⟨a, hn0⟩
    have g : Ne x.2.1 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have h : Ne x.2.2 0 := η hp
    apply mem_sigma.2
    constructor
    · exact Ψ.2 ⟨Ô.2 g, by
        calc
          x.2.1 ≤ x.2.1 * x.2.2 :=
            Ö x.2.1 (Á h)
          _ = x.1 := a
          _ ≤ y := (Ψ.1 hn).2⟩
    · apply Ψ.2
      constructor
      · exact Ô.2 h
      · apply (À (Á g)).2
        simpa [Ð, a] using (Ψ.1 hn).2
  · intro x hx z hz f
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at f
    rcases f with ⟨rfl, rfl⟩
    have e := (γ.1
      (mem_sigma.1 hx).2).1
    have d := (γ.1
      (mem_sigma.1 hz).2).1
    have i : n = n' := e.symm.trans d
    cases i
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases mem_sigma.1 hz with ⟨hm, hk⟩
    have b : 0 < m := (Ψ.1 hm).1
    have c : 0 < k := (Ψ.1 hk).1
    have a : m * k ≤ y :=
      (by
        have := (À b).1 (Ψ.1 hk).2
        simpa [Ð] using this)
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply mem_sigma.2
      constructor
      · exact Ψ.2 ⟨Ñ b c, a⟩
      · exact γ.2 ⟨rfl,
          (Ñ b c).ne'⟩
    · rfl
  · intro x hx
    rfl

def ë (q : ℕ) : Finset (D q) := by
  classical
  exact univ.filter IsPrimitive
def ô (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    (χ : D q) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)), a n * χ (n : Z q)
def ù {q : ℕ} (a : (Z q)ˣ → ℂ)
    (χ : D q) : ℂ := by
  letI : Fintype (Z q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * χ (x : Z q)

def ð (a b : ℕ → ℂ)
    (M N Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if m * n ≤ Y then a m * b n * χ ((m * n : ℕ) : Z q) else 0
def Ė (a b : ℕ → ℂ)
    (M N X : ℕ) {q : ℕ} (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖ð a b M N Y q χ‖
def ą (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, ‖a m‖ ^ 2
def ċ (a : ℕ → ℂ) (n : ℤ) : ℂ :=
  a n.toNat
def ñ (a : ℕ → ℂ) (M q : ℕ)
    (χ : D q) : ℂ :=
  ô (ċ a) 0 M q χ
def ú (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc (0 : ℤ) (M : ℤ), ‖ċ a n‖ ^ 2
def ě (a b : ℕ → ℂ) (M N q : ℕ)
    (χ : D q) : ℂ :=
  ñ a M q χ * ñ b N q χ

lemma aj {q : ℕ} [NeZero q] (x : Z q) :
    star (Ε x) = Ε (-x) := by
  have a : 0 < ringChar (Z q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Á (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply a (φ := Ε) x)
lemma ab {q : ℕ} [NeZero q] (x y : Z q) :
    (∑ a : Z q,
        star (Ε (x * a)) * Ε (y * a)) =
      if x = y then (q : ℂ) else 0 := by
  have b (a : Z q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [aj, ← AddChar.map_add_eq_mul, b]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := Z q) (R' := ℂ) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def Ĝ {q : ℕ} [NeZero q] (f : Z q → ℂ)
    (a : Z q) : ℂ :=
  ∑ x, f x * Ε (x * a)
lemma bd {q : ℕ} [NeZero q] (f : Z q → ℂ) :
    (∑ a : Z q, star (Ĝ f a) * Ĝ f a) =
      (q : ℂ) * ∑ x, star (f x) * f x := by
  classical
  unfold Ĝ
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, x]
    rw [â]
  have b (a x y : Z q) :
      star (Ε (x * a)) * star (f x) *
          (f y * Ε (y * a)) =
        (star (f x) * f y) *
          (star (Ε (x * a)) * Ε (y * a)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ab]
  simp [mul_ite]
  rw [← Å]
  ring

lemma ay (q : ℕ) (f : D q → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ ë q, f χ ≤ ∑ χ, f χ := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := ë q) hf
lemma a1 {q : ℕ} (χ : D q)
    (x : (Z q)ˣ) :
    star (χ (x : Z q)) = χ ((x : Z q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
lemma ū {q : ℕ} [NeZero q]
    (x y : (Z q)ˣ) :
    (∑ χ : D q,
        star (χ (x : Z q)) * χ (y : Z q)) =
      if x = y then ((φ q) : ℂ) else 0 := by
  simp_rw [a1]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      x.isUnit (y : Z q))
lemma b7 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q,
        star (ù a χ) * ù a χ) =
      ((φ q) : ℂ) * ∑ x, star (a x) * a x := by
  classical
  unfold ù
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, y]
    rw [â]
  have b (χ : D q) (x y : (Z q)ˣ) :
      star (χ (x : Z q)) * star (a x) *
          (a y * χ (y : Z q)) =
        (star (a x) * a y) *
          (star (χ (x : Z q)) * χ (y : Z q)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ū]
  simp [mul_ite]
  rw [← Å]
  ring
lemma a6 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q, ‖ù a χ‖ ^ 2) =
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Î]
  push_cast
  simpa only [Χ, RCLike.star_def] using
    (b7 a)
lemma Ŭ {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    ∑ χ ∈ ë q, ‖ù a χ‖ ^ 2 ≤
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ ≤ ∑ χ : D q,
        ‖ù a χ‖ ^ 2 :=
      ay q _ (fun χ => Ρ ‖ù a χ‖)
    _ = _ := a6 a

lemma ō {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ x : Z q, star (χ x) * χ x) = ((φ q) : ℂ) := by
  calc
    _ = ∑ x : Z q, (star χ * χ) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : Z q, (1 : D q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      convert ZMod.card_units_eq_totient q
lemma ak {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      (q : ℂ) * ((φ q) : ℂ) := by
  calc
    _ = ∑ a : Z q,
        star (Ĝ (fun x => χ x) a) *
          Ĝ (fun x => χ x) a := by
      simp only [Ĝ, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : ℂ) * ∑ x : Z q, star (χ x) * χ x :=
      bd (fun x => χ x)
    _ = _ := by rw [ō]
lemma Ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive Ε c]
  simp_rw [star_mul]
  have b (a : Z q) :
      star (gaussSum χ Ε) * star (χ⁻¹ a) *
          (χ⁻¹ a * gaussSum χ Ε) =
        (star (χ⁻¹ a) * χ⁻¹ a) *
          (star (gaussSum χ Ε) * gaussSum χ Ε) := by
    ring
  simp_rw [b]
  rw [← Å]
  rw [ō (χ := χ⁻¹)]
lemma Ō {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    star (gaussSum χ Ε) * gaussSum χ Ε =
      (q : ℂ) := by
  have b : ((φ q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  apply mul_left_cancel₀ b
  calc
    ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) =
      ∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a) :=
      (Ŗ c).symm
    _ = (q : ℂ) * ((φ q) : ℂ) := ak χ
    _ = ((φ q) : ℂ) * (q : ℂ) := by ring
lemma ż {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    Complex.normSq (gaussSum χ Ε) = (q : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Χ]
  simpa only [RCLike.star_def] using Ō a
lemma ļ {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    ‖gaussSum χ Ε‖ ^ 2 = (q : ℝ) := by
  rw [← Î]
  exact ż a

lemma be {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι → ι → ℝ) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (d : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : ℝ} (c : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ B) (b : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j ≤
      B * ∑ i ∈ s, b i ^ 2 := by
  have a (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) ≤ b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have g : 2 * (b i * b j) ≤ b i ^ 2 + b j ^ 2 := by
      nlinarith [Ρ (b i - b j)]
    nlinarith [ν g (hk i hi j hj)]
  have e (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j ≤ B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Θ rfl
        intro i hi
        exact d i hi j hj
      _ ≤ B := c j hj
  have f :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) ≤
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Ä]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Ξ fun i hi => Ξ fun j hj =>
          a i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [È, Ä]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [â]
        simp_rw [Ä]
      _ ≤ (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Ξ fun i hi =>
            κ (c i hi) (Ρ (b i))
        · exact Ξ fun j hj =>
            κ (e j hj) (Ρ (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Å]
        ring
  linarith

lemma ŵ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℝ) : ℂ) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have a (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [a]
  simp_rw [map_sum, map_mul, Å, Ä]
  rw [â]
  apply Θ rfl
  intro i hi
  rw [â]
  apply Θ rfl
  intro j hj
  apply Θ rfl
  intro r hr
  ring
lemma Ŷ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ)
    (k : ι → ι → ℝ)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 ≤ k i j)
    (c : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : ℝ} (e : ∀ i ∈ si, ∑ j ∈ si, k i j ≤ B)
    (d : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ ≤ k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 ≤
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : ℂ := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have a := ŵ sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ) = G at a
  have f : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re a
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := f
    _ ≤ ‖G‖ := Complex.re_le_norm G
    _ ≤ ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact ς _ _
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Ξ fun i hi => ς _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Θ rfl
      intro i hi
      apply Θ rfl
      intro j hj
      simp only [Ã, Ï]
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Ξ fun i hi => Ξ fun j hj =>
        κ (d i hi j hj)
          (τ (Ο _) (Ο _))
    _ ≤ B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      be si k hk c e (fun i => ‖b i‖)
lemma Ű {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, g (e a) ≤ ∑ b, g b := by
  have c : univ.image e ⊆ (univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ univ.image e, g b :=
      (sum_image he.injOn).symm
    _ ≤ ∑ b, g b :=
      Φ c (by
        intro b hb d
        exact hg b)

lemma a7 {D : ℕ} (hD : 0 < D) {z : ℚ}
    (e : z.den ≤ D) (hz : Ne z 0) :
    (1 : ℝ) / (D : ℝ) ≤ |(z : ℝ)| := by
  have b : 1 ≤ z.num.natAbs :=
    Ô.2 (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hz))
  have f : (1 : ℝ) ≤ |(z.num : ℝ)| := by
    calc
      (1 : ℝ) ≤ (z.num.natAbs : ℝ) := by exact_mod_cast b
      _ = |(z.num : ℝ)| := by simp
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have a : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
  have c : (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := by
    gcongr
  calc
    (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := c
    _ ≤ |(z.num : ℝ)| / (z.den : ℝ) := by gcongr
    _ = |(z : ℝ)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos a]
lemma az {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (hx : x.den ≤ Q) (hy : y.den ≤ Q) (c : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(x : ℝ) - (y : ℝ)| := by
  let z : ℚ := x - y
  have d : Ne z 0 := sub_ne_zero.2 c
  have b : z.den ≤ x.den * y.den :=
    Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have a : z.den ≤ Q ^ 2 := by
    calc
      z.den ≤ x.den * y.den := b
      _ ≤ Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    a7 (D := Q ^ 2) (Nat.pow_pos hQ) a d
def ĩ (x y : ℚ) : ℝ :=
  min |(x : ℝ) - (y : ℝ)| (1 - |(x : ℝ) - (y : ℝ)|)
lemma b0 {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (o : 0 ≤ x) (k : x < 1) (n : 0 ≤ y) (m : y < 1)
    (e : x.den ≤ Q) (c : y.den ≤ Q) (j : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ x y := by
  have f := az hQ e c j
  have a : |x - y| < (1 : ℚ) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : ℚ := 1 - |x - y|
  have d : 0 < w := sub_pos.2 a
  have i : w.den ≤ Q ^ 2 := by
    have g : (x - y).den ≤ Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul e c
    simpa [w] using g
  have b : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(w : ℝ)| := by
    simpa only [Nat.cast_pow] using
      a7 (D := Q ^ 2) (Nat.pow_pos hQ) i d.ne'
  have h : |(w : ℝ)| = 1 - |(x : ℝ) - (y : ℝ)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast d
  rw [ĩ, le_min_iff]
  exact And.intro f (h ▸ b)

def ø {q : ℕ} (a : (Z q)ˣ) : ℚ :=
  (a.1.val : ℚ) / (q : ℚ)
lemma ł {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    Nat.Coprime a.1.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
lemma bf {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).den = q := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  have d : ((ø a).den : ℤ) = (q : ℤ) := by
    simpa [ø] using Rat.den_div_eq_of_coprime b c
  exact Int.ofNat_inj.1 d
lemma a8 {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).num = (a.1.val : ℤ) := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  simpa [ø] using Rat.num_div_eq_of_coprime b c
abbrev Ā (Q : ℕ) :=
  Sigma fun q : {q : ℕ // q ∈ Icc 1 Q} => (Z q.1)ˣ
def í {Q : ℕ} (i : Ā Q) : ℚ :=
  ø i.2
lemma Ő {Q : ℕ} (i : Ā Q) :
    (í i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  exact bf i.2
lemma ĝ {Q : ℕ} (i : Ā Q) :
    0 ≤ í i := by
  unfold í ø
  positivity
lemma Ğ {Q : ℕ} (i : Ā Q) :
    í i < 1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  unfold í ø
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
lemma ī (Q : ℕ) :
    Function.Injective (í (Q := Q)) := by
  intro x y g
  have e : 0 < x.1.1 := (Ψ.1 x.1.2).1
  have f : 0 < y.1.1 := (Ψ.1 y.1.2).1
  let _ : NeZero x.1.1 := ⟨e.ne'⟩
  let _ : NeZero y.1.1 := ⟨f.ne'⟩
  have i : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (í x).den := (Ő x).symm
      _ = (í y).den := congrArg Rat.den g
      _ = y.1.1 := Ő y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at i
          have k : q = r := Subtype.ext i
          subst r
          have h : (a.1.val : ℤ) = (b.1.val : ℤ) := by
            calc
              (a.1.val : ℤ) = (ø a).num := (a8 a).symm
              _ = (ø b).num := congrArg Rat.num g
              _ = (b.1.val : ℤ) := a8 b
          have d : a.1.val = b.1.val := Int.ofNat_inj.1 h
          have c : a.val = b.val := ZMod.val_injective q.1 d
          have j : a = b := Units.ext c
          subst b
          rfl
lemma ű {Q : ℕ} (hQ : 0 < Q)
    {x y : Ā Q} (b : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ (í x) (í y) := by
  apply b0 hQ
  · exact ĝ x
  · exact Ğ x
  · exact ĝ y
  · exact Ğ y
  · rw [Ő]
    exact (Ψ.1 x.1.2).2
  · rw [Ő]
    exact (Ψ.1 y.1.2).2
  · intro a
    exact b (ī Q a)

def ì (x : ℝ) : ℂ :=
  circleMap 0 1 (2 * π * x)
@[simp]
lemma ŷ (x : ℝ) : ‖ì x‖ = 1 := by
  simp [ì]
@[simp]
lemma bp : ì 0 = 1 := by
  simp [ì, circleMap_zero]
lemma ē (x y : ℝ) :
    ì (x + y) = ì x * ì y := by
  simpa [ì, mul_add] using
    (circleMap_zero_mul 1 1 (2 * π * x) (2 * π * y)).symm
lemma š (n : ℕ) (x : ℝ) :
    ì ((n : ℝ) * x) = ì x ^ n := by
  rw [ì, ì, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
lemma bq : ì 1 = 1 := by
  simp [ì, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
lemma b8 (n : ℕ) : ì (n : ℝ) = 1 := by
  calc
    ì (n : ℝ) = ì ((n : ℝ) * 1) := by simp
    _ = ì 1 ^ n := š n 1
    _ = 1 := by simp
@[simp]
lemma į (x : ℝ) :
    conj (ì x) = ì (-x) := by
  rw [ì, ì, conj_circleMap_zero]
  congr 2
  ring
def ò (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range N, ì ((j : ℝ) * x)
lemma bo (N : ℕ) (x : ℝ) :
    conj (ò N x) = ò N (-x) := by
  simp [ò, į]
lemma bg (N : ℕ) (x : ℝ) :
    ò N (1 - x) = conj (ò N x) := by
  rw [ò, ò]
  simp_rw [map_sum]
  apply Θ rfl
  intro j hj
  calc
    ì ((j : ℝ) * (1 - x)) =
        ì ((j : ℝ) + (-((j : ℝ) * x))) := by
      congr 1
      ring
    _ = ì (j : ℝ) * ì (-((j : ℝ) * x)) :=
      ē _ _
    _ = 1 * conj (ì ((j : ℝ) * x)) := by
      rw [b8, į]
    _ = conj (ì ((j : ℝ) * x)) := one_mul _
@[simp]
lemma Ž (N : ℕ) (x : ℝ) :
    ‖ò N (-x)‖ = ‖ò N x‖ := by
  rw [← bo]
  exact Ï _
@[simp]
lemma al (N : ℕ) (x : ℝ) :
    ‖ò N (1 - x)‖ = ‖ò N x‖ := by
  rw [bg]
  exact Ï _
@[simp]
lemma ž (N : ℕ) (x : ℝ) :
    ‖ò N |x|‖ = ‖ò N x‖ := by
  by_cases a : 0 ≤ x
  · rw [ψ a]
  · rw [abs_of_neg (lt_of_not_ge a), Ž]
def þ (x : ℝ) : ℝ := min |x| (1 - |x|)
lemma b9 {x : ℝ} (b : Ne x 0) (a : |x| < 1) :
    0 < þ x := by
  rw [þ, lt_min_iff]
  exact And.intro (abs_pos.2 b) (sub_pos.2 a)
def ā (N : ℕ) (x : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ‖ò N x‖ ^ 2
@[simp]
lemma af (N : ℕ) (x : ℝ) :
    ā N (-x) = ā N x := by
  unfold ā
  rw [Ž]
lemma b1 (N : ℕ) (x : ℝ) :
    0 ≤ ā N x := by
  unfold ā
  positivity
@[simp]
lemma br (x : ℝ) : ā 0 x = 0 := by
  simp [ā]
lemma bh (N : ℕ) (x : ℝ) :
    ‖ò N x‖ ≤ N := by
  calc
    ‖ò N x‖ ≤ ∑ j ∈ range N, ‖ì ((j : ℝ) * x)‖ :=
      ς _ _
    _ = N := by simp
lemma am (N : ℕ) (x : ℝ) :
    ā N x ≤ 2 * N := by
  by_cases a : N = 0
  · simp [a]
  have c : (0 : ℝ) < N := by exact_mod_cast Á a
  have b : ‖ò N x‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    exact Α (Ο _) (bh N x) 2
  calc
    ā N x ≤ (2 / (N : ℝ)) * (N : ℝ) ^ 2 := by
      exact κ b (by positivity)
    _ = 2 * N := by field_simp
lemma bi (N : ℕ) (x : ℝ) :
    ò N x = ∑ j ∈ range N, ì x ^ j := by
  apply Θ rfl
  intro j hj
  exact š j x
lemma au (N : ℕ) (x : ℝ) :
    ò N x * (ì x - 1) = ì x ^ N - 1 := by
  rw [bi]
  exact geom_sum_mul (ì x) N
lemma ś {x : ℝ}
    (f : 0 ≤ x) (hx : x ≤ 1 / 2) :
    4 * x ≤ ‖ì x - 1‖ := by
  have a : 0 ≤ π * x := τ pi_pos.le f
  have b : |π * x| ≤ π / 2 := by
    rw [ψ a]
    nlinarith [pi_pos]
  have c := Real.mul_abs_le_abs_sin b
  rw [ψ a] at c
  rw [ì, circleMap_zero]
  norm_num
  have d : (2 : ℂ) * π * x * Ì =
      Ì * ((2 * π * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [d, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * π * x) / 2 = π * x by ring]
  rw [norm_eq_abs, abs_mul, ψ (by norm_num : (0 : ℝ) ≤ 2)]
  have e : 2 / π * (π * x) = 2 * x := by
    field_simp [pi_ne_zero]
  nlinarith [pi_pos]
lemma Ŧ {N : ℕ} {x : ℝ}
    (d : 0 < x) (hx : x ≤ 1 / 2) :
    ‖ò N x‖ ≤ 1 / (2 * x) := by
  have e := ś d.le hx
  have a := congrArg norm (au N x)
  rw [Ã] at a
  have b : ‖ì x ^ N - 1‖ ≤ 2 := by
    calc
      ‖ì x ^ N - 1‖ ≤
          ‖ì x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [ŷ]
  have c : ‖ò N x‖ * ‖ì x - 1‖ ≤ 2 := by
    rw [a]
    exact b
  have g : ‖ò N x‖ * (4 * x) ≤ 2 := by
    calc
      ‖ò N x‖ * (4 * x) ≤
          ‖ò N x‖ * ‖ì x - 1‖ :=
        κ e (Ο _)
      _ ≤ 2 := c
  have f : ‖ò N x‖ * (2 * x) ≤ 1 := by
    nlinarith [Ο (ò N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) d)).2 f
lemma Ĵ {N : ℕ} {x : ℝ}
    (f : Ne x 0) (e : |x| < 1) :
    ‖ò N x‖ ≤ 1 / (2 * þ x) := by
  have d : 0 < |x| := abs_pos.2 f
  by_cases a : |x| ≤ 1 / 2
  · have b : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ ≤ 1 / (2 * |x|) := Ŧ d a
      _ = 1 / (2 * þ x) := by rw [þ, b]
  · have a' : 1 - |x| ≤ 1 / 2 := by linarith
    have c : 0 < 1 - |x| := sub_pos.2 e
    have b : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ = ‖ò N (1 - |x|)‖ := (al N |x|).symm
      _ ≤ 1 / (2 * (1 - |x|)) := Ŧ c a'
      _ = 1 / (2 * þ x) := by rw [þ, b]
lemma Ŝ {N : ℕ} (hN : 0 < N)
    {x : ℝ} (d : Ne x 0) (c : |x| < 1) :
    ā N x ≤ 1 / (2 * (N : ℝ) * þ x ^ 2) := by
  have a := b9 d c
  have b := Ĵ (N := N) d c
  have e : ‖ò N x‖ ^ 2 ≤ (1 / (2 * þ x)) ^ 2 :=
    Α (Ο _) b 2
  unfold ā
  calc
    2 / (N : ℝ) * ‖ò N x‖ ^ 2 ≤
        2 / (N : ℝ) * (1 / (2 * þ x)) ^ 2 := by
      exact κ e (by positivity)
    _ = 1 / (2 * (N : ℝ) * þ x ^ 2) := by
      field_simp [Ò hN, ne_of_gt a]
lemma Ţ (x y : ℚ) :
    þ ((x : ℝ) - (y : ℝ)) = ĩ x y := rfl
lemma ag {N : ℕ} (hN : 0 < N)
    {x y : ℚ} (e : 0 ≤ x) (b : x < 1)
    (d : 0 ≤ y) (c : y < 1) (h : Ne x y) :
    ā N ((x : ℝ) - (y : ℝ)) ≤
      1 / (2 * (N : ℝ) * ĩ x y ^ 2) := by
  have e' : (0 : ℝ) ≤ x := by exact_mod_cast e
  have b' : (x : ℝ) < 1 := by exact_mod_cast b
  have d' : (0 : ℝ) ≤ y := by exact_mod_cast d
  have c' : (y : ℝ) < 1 := by exact_mod_cast c
  have a : Ne (x : ℝ) (y : ℝ) := by exact_mod_cast h
  have g : Ne ((x : ℝ) - (y : ℝ)) 0 := sub_ne_zero.2 a
  have f : |(x : ℝ) - (y : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [Ţ] using
    Ŝ hN g f

def õ (Q : ℕ) : Finset (Ā Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    let : Fintype (Z q.1)ˣ := Fintype.ofFinite _
    exact univ
@[simp]
lemma bj {Q : ℕ} (x : Ā Q) : x ∈ õ Q := by
  rcases x with ⟨q, a⟩; simp [õ]

lemma bk {α : Type*} [DecidableEq α] {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset α) (d f : α → ℝ)
    (hd : ∀ y ∈ S, 0 ≤ d y)
    (t : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ |d y - d z|)
    (w : ∀ y ∈ S, f y ≤ 2 * N)
    (x : ∀ y ∈ S, 0 < d y → f y ≤ 1 / (2 * N * (d y) ^ 2)) :
    ∑ y ∈ S, f y ≤ 2 * N + 3 / δ := by
  let a (y : α) : ℕ := ⌊d y / δ⌋₊
  have p : Set.InjOn a S := by
    intro y hy z hz e
    by_contra hne
    have ø := Nat.floor_le (div_nonneg (hd y hy) hδ.le)
    have ö := Ø (d y / δ)
    have ù := Nat.floor_le (div_nonneg (hd z hz) hδ.le)
    have ú := Ø (d z / δ)
    have î : |d y / δ - d z / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith [show (a y : ℝ) = (a z : ℝ) by exact_mod_cast e]
    have q : δ / δ ≤ |d y - d z| / δ := Δ (t y hy z hz hne) hδ.le
    rw [div_self hδ.ne', ← abs_of_pos hδ, ← abs_div, sub_div] at q
    linarith
  let m : ℕ := ⌊1 / ((N : ℝ) * δ)⌋₊ + 1
  let M : ℕ := (S.image a).sup id + 1
  let g (k : ℕ) : ℝ := if k < m then 2 * N else 1 / (2 * N * ((k : ℝ) * δ) ^ 2)
  have í : (0 : ℝ) < N := by exact_mod_cast hN
  have ë : ∀ y ∈ S, f y ≤ g (a y) := by
    intro y hy
    dsimp [g]
    split_ifs with o
    · exact w y hy
    · have n : 1 ≤ a y := by omega
      have v : (a y : ℝ) * δ ≤ d y := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (hd y hy) hδ.le))
      have c : 0 < (a y : ℝ) * δ := by positivity
      exact (x y hy (c.trans_le v)).trans (by gcongr)
  have ì : ∑ y ∈ S, f y ≤ ∑ k ∈ range (max m M), g k := by
    calc ∑ y ∈ S, f y ≤ ∑ y ∈ S, g (a y) := Ξ ë
      _ = ∑ k ∈ S.image a, g k := (sum_image fun y hy z hz h => p hy hz h).symm
      _ ≤ ∑ k ∈ range (max m M), g k := by
        refine Φ (fun k hk => υ.2 ?_) (fun k _ _ => by dsimp [g]; split_ifs <;> positivity)
        have ð : k ≤ (S.image a).sup id := le_sup (f := id) hk
        omega
  have u : ∑ k ∈ range (max m M), g k = (∑ k ∈ range m, g k) + ∑ k ∈ Ico m (max m M), g k := by
    rw [← sum_range_add_sum_Ico _ (le_max_left m M)]
  have ò : ∑ k ∈ range m, g k ≤ 2 * N + 2 / δ := by
    have e : ∑ k ∈ range m, g k = (m : ℝ) * (2 * N) := by
      calc _ = ∑ _k ∈ range m, (2 * (N : ℝ)) := Θ rfl fun k hk => by simp [g, υ.1 hk]
        _ = _ := by simp
    rw [e]
    have s : ((m - 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) * δ) := Nat.floor_le (by positivity)
    have ï' : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; ring
    rw [ï', add_mul, one_mul]
    have : ((m - 1 : ℕ) : ℝ) * (2 * N) ≤ 2 / δ := by
      calc _ ≤ (1 / ((N : ℝ) * δ)) * (2 * N) := ν s (by positivity)
        _ = 2 / δ := by field_simp
    linarith
  have j : ∀ b, m ≤ b → ∑ k ∈ Ico m b, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (m : ℝ) - 1 / (b : ℝ) := by
    intro b hb; induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; push_cast; ring
  have ô : ∑ k ∈ Ico m (max m M), g k ≤ 1 / δ := by
    calc ∑ k ∈ Ico m (max m M), g k
        ≤ ∑ k ∈ Ico m (max m M), (1 / ((N : ℝ) * δ ^ 2)) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Ξ fun k hk => ?_
          have ó : m ≤ k := (mem_Ico.1 hk).1
          have n : 1 ≤ k := by omega
          have ñ : (1 : ℝ) ≤ k := by exact_mod_cast n
          have õ : (0 : ℝ) < k := by linarith
          dsimp [g]; rw [if_neg (by omega)]
          have r : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
            rw [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          calc 1 / (2 * (N : ℝ) * ((k : ℝ) * δ) ^ 2) = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (2 * (k : ℝ) ^ 2)) := by field_simp
            _ ≤ _ := κ r (by positivity)
      _ = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ) - 1 / ((max m M : ℕ) : ℝ)) := by
          rw [← Ä, j _ (le_max_left m M)]
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ)) :=
          κ (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * ((N : ℝ) * δ) := by
          refine κ ?_ (by positivity)
          have o : 1 / ((N : ℝ) * δ) < (m : ℝ) := by
            have := Ø (1 / ((N : ℝ) * δ)); dsimp [m]; push_cast; linarith
          have i : (0 : ℝ) < m := by positivity
          rw [div_le_iff₀ i]; have := (div_lt_iff₀ (show (0 : ℝ) < (N : ℝ) * δ by positivity)).1 o; linarith
      _ = 1 / δ := by field_simp
  linarith [show 2 / δ + 1 / δ = 3 / δ by ring]

lemma bl {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N) (x : Ā Q) :
    ∑ y ∈ õ Q, ā N ((í x : ℝ) - (í y : ℝ)) ≤
      18 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
  let f (y : Ā Q) : ℝ := ā N ((í x : ℝ) - (í y : ℝ))
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have j : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < δ := by positivity
  have a : ∀ (S : Finset (Ā Q)) (s c : ℝ), (s = 1 ∨ s = -1) →
      (∀ y ∈ S, y ≠ x ∧ þ ((í x : ℝ) - (í y : ℝ)) = s * (í y : ℝ) + c) →
      ∑ y ∈ S, f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 := by
    intro S s c hs hS
    have g := bk hN hδ S (fun y => s * (í y : ℝ) + c) f
      (fun y hy => by rw [← (hS y hy).2]; exact le_min (abs_nonneg _) (by
        have o : (0 : ℝ) ≤ í x := by exact_mod_cast ĝ x
        have n : (í x : ℝ) < 1 := by exact_mod_cast Ğ x
        have r : (0 : ℝ) ≤ í y := by exact_mod_cast ĝ y
        have q : (í y : ℝ) < 1 := by exact_mod_cast Ğ y
        rw [sub_nonneg, abs_le]; constructor <;> linarith))
      (fun y hy z hz e => by
        have i : |s * (í y : ℝ) + c - (s * (í z : ℝ) + c)| = |(í y : ℝ) - (í z : ℝ)| := by
          rcases hs with rfl | rfl
          · simp
          · rw [show (-1 : ℝ) * (í y : ℝ) + c - ((-1 : ℝ) * (í z : ℝ) + c) =
              -((í y : ℝ) - (í z : ℝ)) by ring, abs_neg]
        rw [i]
        exact (ű hQ e).trans (min_le_left _ _))
      (fun y _ => am N _)
      (fun y hy _ => by
        rw [← (hS y hy).2, Ţ]
        exact ag hN (ĝ x) (Ğ x)
          (ĝ y) (Ğ y) (fun h => (hS y hy).1 (ī Q h).symm))
    simpa [δ] using g
  let E := (õ Q).erase x
  have m := (sum_filter_add_sum_filter_not E (fun y => (í x : ℝ) < (í y : ℝ)) f).symm
  have t := (sum_filter_add_sum_filter_not (E.filter fun y => (í x : ℝ) < (í y : ℝ))
    (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2) f).symm
  have p := (sum_filter_add_sum_filter_not (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ))
    (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2) f).symm
  have i : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (-(í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_left (by linarith)]; ring
  have w : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (1 + (í x : ℝ)) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  have v : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (í x : ℝ) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_left (by linarith)]; ring
  have u : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (1 - (í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_right (by linarith)]; ring
  have k : f x ≤ 2 * N := by simpa [f] using am N 0
  have b := sum_erase_add (õ Q) f (bj x)
  change (∑ y ∈ E, f y) + f x = ∑ y ∈ õ Q, f y at b
  linarith [show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity]

def Ą {ι : Type*} (L : ℕ) (x : ι → ℝ)
    (r : Fin L × Fin L) (i : ι) : ℂ :=
  ì ((r.1 : ℕ) * x i) * ì (-((r.2 : ℕ) * x i))
lemma ba {ι : Type*} (L : ℕ) (x : ι → ℝ) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (Ą L x r i) * Ą L x r j =
      ò L (x j - x i) * conj (ò L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Ą, map_mul, į]
  simp only [neg_neg]
  have b (u v : Fin L) :
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := by
    calc
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì (-((u : ℕ) * x i) + (v : ℕ) * x i) *
          ì ((u : ℕ) * x j + (-((v : ℕ) * x j))) := by
            rw [ē, ē]
      _ = ì
          ((-((u : ℕ) * x i) + (v : ℕ) * x i) +
            ((u : ℕ) * x j + (-((v : ℕ) * x j)))) :=
        (ē _ _).symm
      _ = ì
          ((u : ℕ) * (x j - x i) + (-((v : ℕ) * (x j - x i)))) := by
        congr 1
        ring
      _ = ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := ē _ _
  simp_rw [b]
  simp_rw [← Ä]
  rw [← Å]
  have a : (∑ u : Fin L, ì ((u : ℕ) * (x j - x i))) =
      ò L (x j - x i) := by
    rw [ò]
    exact (sum_range (fun u => ì ((u : ℝ) * (x j - x i)))).symm
  have c : (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
      conj (ò L (x j - x i)) := by
    calc
      (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
          ∑ v : Fin L, conj (ì ((v : ℕ) * (x j - x i))) := by
        apply Θ rfl
        intro v hv
        rw [į]
      _ = conj (∑ v : Fin L, ì ((v : ℕ) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (ò L (x j - x i)) := by rw [a]
  rw [a, c]
lemma ah {ι : Type*} {N : ℕ} (hN : 0 < N)
    (x : ι → ℝ) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (Ą (2 * N) x r i) *
          Ą (2 * N) x r j‖ =
      (N : ℝ) * ā (2 * N) (x j - x i) := by
  rw [ba, Ã, Ï]
  unfold ā
  have a : Ne (N : ℝ) 0 := by exact_mod_cast Ò hN
  push_cast
  field_simp [a]
lemma a9 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ r ∈ (univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ õ Q,
          Ą (2 * N)
            (fun y => (í y : ℝ)) r i * b i‖ ^ 2 ≤
      ((N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2)) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  let a : Ā Q → ℝ := fun y => (í y : ℝ)
  let k : Ā Q → Ā Q → ℝ := fun i j =>
    (N : ℝ) * ā (2 * N) (a j - a i)
  apply Ŷ
    (univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (õ Q) (Ą (2 * N) a) b k
  · intro i hi j hj
    dsimp [k]
    exact τ (Nat.cast_nonneg N) (b1 _ _)
  · intro i hi j hj
    dsimp [k, a]
    congr 1
    rw [show (í j : ℝ) - (í i : ℝ) =
      -((í i : ℝ) - (í j : ℝ)) by ring, af]
  · intro i hi
    have c := bl hQ
      (Ñ (by norm_num : 0 < 2) hN) i
    dsimp [k, a]
    calc
      ∑ j ∈ õ Q, (N : ℝ) *
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) =
        (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) := by
            rw [Ä]
      _ = (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í i : ℝ) - (í j : ℝ)) := by
        congr 1
        apply Θ rfl
        intro j hj
        rw [show (í j : ℝ) - (í i : ℝ) =
          -((í i : ℝ) - (í j : ℝ)) by ring, af]
      _ ≤ (N : ℝ) *
          (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2)) := by
        gcongr
      _ = (N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2) := by ring
  · intro i hi j hj
    simpa using (ah hN a i j).le
def Č {Q : ℕ} (b : Ā Q → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ õ Q,
    ì ((n : ℝ) * (í i : ℝ)) * b i
def ė (N : ℕ) :
    Fin N × Fin N → Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
lemma ŝ (N : ℕ) :
    Function.Injective (ė N) := by
  intro p q b
  have a : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) b
  have c : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) b
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact a
lemma Ų {Q N : ℕ}
    (b : Ā Q → ℂ) (p : Fin N × Fin N) :
    ∑ i ∈ õ Q,
        Ą (2 * N) (fun y => (í y : ℝ))
          (ė N p) i * b i =
      Č b p.1.1 := by
  apply Θ rfl
  intro i hi
  dsimp [Ą, ė, Č]
  congr 1
  rw [← ē]
  congr 1
  push_cast
  ring
lemma Ş {Q N : ℕ}
    (b : Ā Q → ℂ) :
    (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ õ Q,
          Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) → ℝ := fun r =>
    ‖∑ i ∈ õ Q,
      Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2
  have a := ŝ N
  have c := Ű (ė N) a g
    (fun r => Ρ _)
  have d : ∑ p : Fin N × Fin N, g (ė N p) =
      (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, Ų]
    simp only [sum_const, card_univ, Fintype.card_fin, ê]
    rw [Ä]
  rw [← d]
  exact c
lemma bm {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  have c := Ş (N := N) b
  have a := a9 hQ hN b
  have h : (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      (N : ℝ) *
        (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          ∑ i ∈ õ Q, ‖b i‖ ^ 2) := by
    exact c.trans (by simpa [mul_assoc] using a)
  have d : (0 : ℝ) < N := by exact_mod_cast hN
  have f : ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left d).1 h
  apply f.trans
  have g : 0 ≤ ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by positivity
  have e : 18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
    push_cast
    nlinarith [Ρ (Q : ℝ)]
  exact ν e g
def Ă {Q : ℕ} (a : ℕ → ℂ) (N : ℕ)
    (i : Ā Q) : ℂ :=
  ∑ n ∈ range N,
    a n * ì ((n : ℝ) * (í i : ℝ))
lemma an {Q N : ℕ} (a : ℕ → ℂ) :
    (((∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 : ℝ) : ℝ) :
        ℂ) =
      ∑ n ∈ range N, a n *
        Č (Q := Q)
          (fun i : Ā Q => conj (Ă (Q := Q) a N i)) n := by
  have b (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [b, Ă, Ä]
  rw [â]
  simp_rw [Č, Ä]
  apply Θ rfl
  intro n hn
  apply Θ rfl
  intro i hi
  ring
lemma b2 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (a : ℕ → ℂ) :
    ∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : Ā Q → ℂ := fun i => Ă a N i
  let E : ℝ := ∑ i ∈ õ Q, ‖S i‖ ^ 2
  let c : ℝ := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : Ā Q → ℂ := fun i => conj (S i)
  let T : ℕ → ℂ := fun n => Č b n
  let B : ℝ := 36 * ((N : ℝ) + (Q : ℝ) ^ 2)
  have e : 0 ≤ E := by dsimp [E]; positivity
  have k := an (Q := Q) (N := N) a
  change (E : ℂ) = ∑ n ∈ range N, a n * T n at k
  have h : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : ℂ)‖ := by simp [ψ e]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm k
  have o : E ≤ ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := h
      _ ≤ ∑ n ∈ range N, ‖a n * T n‖ := ς _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Θ rfl
        intro n hn
        rw [Ã]
  have r : E ^ 2 ≤ (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    Α e o 2
  have s := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have p : E ^ 2 ≤ c * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact r.trans (by simpa [c] using s)
  have d := bm hQ hN b
  have j : ∑ n ∈ range N, ‖T n‖ ^ 2 ≤ B * E := by
    rw [sum_range]
    simpa [T, B, b, E] using d
  have f : 0 ≤ c := by dsimp [c]; positivity
  have t : E ^ 2 ≤ c * (B * E) :=
    p.trans (κ j f)
  by_cases m : E = 0
  · change E ≤ B * c
    rw [m]
    dsimp [B, c]
    positivity
  · have g : 0 < E := lt_of_le_of_ne e (Ne.symm m)
    have q : E ≤ c * B := by
      apply (mul_le_mul_iff_of_pos_right g).1
      nlinarith [t]
    change E ≤ B * c
    nlinarith

lemma ŧ {q : ℕ} [NeZero q]
    (n : ℤ) (u : (Z q)ˣ) :
    ì ((n : ℝ) * (ø u : ℝ)) =
      Ε ((n : Z q) * (u : Z q)) := by
  rw [show (n : Z q) * (u : Z q) =
    (n * u.1.val : ℤ) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [ì, circleMap_zero]
  unfold ø
  push_cast
  field_simp [NeZero.ne q]
lemma a2 {q : ℕ} [NeZero q]
    (χ : D q) (f : Z q → ℂ) :
    ∑ u : (Z q)ˣ, χ (u : Z q) * f u =
      ∑ x : Z q, χ x * f x := by
  classical
  let s : Finset (Z q) := univ.filter IsUnit
  have c : (∑ u : (Z q)ˣ, χ (u : Z q) * f u) =
      ∑ x ∈ s, χ x * f x := by
    apply sum_bij (s := (univ : Finset (Z q)ˣ))
      (t := s) (fun u hu => (u : Z q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv e
      exact Units.ext e
    · intro x hx
      have a : IsUnit x := by simpa [s] using hx
      exact ⟨a.unit, Finset.mem_univ _, a.unit_spec⟩
    · intro u hu
      rfl
  rw [c]
  apply sum_subset (filter_subset _ _)
  intro x g d
  have b : ¬IsUnit x := by simpa [s] using d
  rw [MulChar.map_nonunit χ b, zero_mul]
def î (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    [NeZero q] (u : (Z q)ˣ) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)),
    a n * Ε ((n : Z q) * (u : Z q))
lemma ĵ {q : ℕ} [NeZero q]
    {χ : D q} (d : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    gaussSum χ⁻¹ Ε * ô a M N q χ =
      ù (î a M N q) χ⁻¹ := by
  classical
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact d
  have c (n : ℤ) :
      ∑ u : (Z q)ˣ,
          χ⁻¹ (u : Z q) *
            Ε ((n : Z q) * (u : Z q)) =
        χ (n : Z q) * gaussSum χ⁻¹ Ε := by
    calc
      _ = ∑ x : Z q,
          χ⁻¹ x * Ε ((n : Z q) * x) :=
        a2 χ⁻¹ _
      _ = gaussSum χ⁻¹ (Ε.mulShift (n : Z q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive Ε b (n : Z q))
  unfold ô ù î
  rw [Ä]
  simp_rw [Å]
  rw [â]
  apply Θ rfl
  intro n hn
  calc
    gaussSum χ⁻¹ Ε * (a n * χ (n : Z q)) =
        a n * (χ (n : Z q) * gaussSum χ⁻¹ Ε) := by ring
    _ = a n * ∑ u : (Z q)ˣ,
        χ⁻¹ (u : Z q) * Ε ((n : Z q) * (u : Z q)) := by
      rw [c n]
    _ = ∑ u : (Z q)ˣ,
        a n * (χ⁻¹ (u : Z q) *
          Ε ((n : Z q) * (u : Z q))) := by
      rw [Ä]
    _ = ∑ u : (Z q)ˣ,
        a n * Ε ((n : Z q) * (u : Z q)) *
          χ⁻¹ (u : Z q) := by
      apply Θ rfl
      intro u hu
      ring
lemma ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
      ‖ù (î a M N q) χ⁻¹‖ ^ 2 := by
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact c
  calc
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
        ‖gaussSum χ⁻¹ Ε‖ ^ 2 *
          ‖ô a M N q χ‖ ^ 2 := by
      rw [ļ b]
    _ = ‖gaussSum χ⁻¹ Ε * ô a M N q χ‖ ^ 2 := by
      rw [Ã]
      ring
    _ = _ := by
      rw [ĵ c a M N]
lemma bb (q : ℕ) (f : D q → ℝ) :
    ∑ χ ∈ ë q, f χ⁻¹ =
      ∑ χ ∈ ë q, f χ := by
  classical
  apply sum_bij (s := ë q) (t := ë q)
    (fun χ hchi => χ⁻¹)
  · intro χ hchi
    have a : IsPrimitive χ := by
      simpa [ë] using hchi
    have b : IsPrimitive χ⁻¹ := by
      rw [isPrimitive_def, conductor_inv]
      exact a
    simpa [ë] using b
  · intro χ hchi c d heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro c d
    refine ⟨c⁻¹, ?_, ?_⟩
    · have a : IsPrimitive c := by
        simpa [ë] using d
      have b : IsPrimitive c⁻¹ := by
        rw [isPrimitive_def, conductor_inv]
        exact a
      simpa [ë] using b
    · simp
  · intro χ hchi
    rfl
lemma ĺ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  classical
  let b : (Z q)ˣ → ℂ := î a M N q
  let S : ℝ := ∑ χ ∈ ë q,
    ‖ô a M N q χ‖ ^ 2
  let E : ℝ := ∑ u : (Z q)ˣ, ‖b u‖ ^ 2
  have e : (q : ℝ) * S =
      ∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Ä]
    apply Θ rfl
    intro χ hchi
    have c : IsPrimitive χ := by
      simpa [ë] using hchi
    exact ŗ c a M N
  have h :
      (∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2) =
        ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 := by
    exact bb q (fun χ => ‖ù b χ‖ ^ 2)
  have d :
      ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 ≤
        (φ q : ℝ) * E := by
    simpa [E] using Ŭ b
  have f : (q : ℝ) * S ≤ (φ q : ℝ) * E := by
    rw [e, h]
    exact d
  have g : 0 < (φ q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  change ((q : ℝ) / (φ q : ℝ)) * S ≤ E
  calc
    ((q : ℝ) / (φ q : ℝ)) * S =
        ((q : ℝ) * S) / (φ q : ℝ) := by ring
    _ ≤ ((φ q : ℝ) * E) / (φ q : ℝ) := by
      exact (div_le_div_iff_of_pos_right g).2 f
    _ = E := by field_simp
lemma Ŏ {R : Type*} [AddCommMonoid R]
    (f : ℤ → R) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Ioc M (M + (N : ℤ)), f n =
      ∑ k ∈ range N, f (M + (k : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have a : M ≤ M + (N : ℤ) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one a]
      rw [sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
def ÿ (a : ℤ → ℂ) (M : ℤ) (k : ℕ) : ℂ :=
  a (M + (k : ℤ) + 1)
lemma Ī
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    î a M N q u =
      ì (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) *
        Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [î, Ŏ]
  unfold Ă ÿ í
  rw [Ä]
  apply Θ rfl
  intro k hk
  rw [← ŧ (M + (k : ℤ) + 1) u]
  rw [show (((M + (k : ℤ) + 1 : ℤ) : ℝ) * (ø u : ℝ)) =
      (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) +
        ((k : ℝ) * (ø u : ℝ)) by
    push_cast
    ring]
  rw [ē]
  ring
lemma Ē
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î a M N q u‖ =
      ‖Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [Ī hq a M N u]
  rw [Ã, ŷ, one_mul]
lemma Ũ {Q : ℕ} (f : Ā Q → ℝ) :
    ∑ i ∈ õ Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (Z q.1)ˣ, f ⟨q, u⟩ := by
  unfold õ
  rw [sum_sigma]
def đ (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2
lemma ŏ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    đ a M N q =
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  simp [đ, NeZero.ne q]
lemma Ļ
    (Q : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, đ a M N q =
      ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 := by
  rw [Ũ]
  rw [← Finset.sum_attach (Icc 1 Q) (đ a M N)]
  apply Θ rfl
  intro q b
  let _ : NeZero q.1 := ⟨Ò (Ψ.1 q.2).1⟩
  rw [ŏ]
  apply Θ rfl
  intro u hu
  rw [Ē q.2 a M N u]
lemma ai (M : ℤ) (N Q : ℕ) (a : ℤ → ℂ)
    (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  by_cases b : N = 0
  · subst N
    simp [ô]
  have e : 0 < N := Á b
  have d : 0 < Q := Nat.zero_lt_of_lt hQ
  have c :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
          ∑ χ ∈ ë q,
            ‖ô a M N q χ‖ ^ 2) ≤
        ∑ q ∈ Icc 1 Q, đ a M N q := by
    apply Ξ
    intro q hq
    let _ : NeZero q := ⟨Ò (Ψ.1 hq).1⟩
    rw [ŏ]
    exact ĺ a M N
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, đ a M N q := c
    _ = ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 :=
      Ļ Q a M N
    _ ≤ 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ k ∈ range N, ‖ÿ a M k‖ ^ 2 :=
      b2 d e (ÿ a M)
    _ = 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
      rw [Ŏ (fun n => ‖a n‖ ^ 2) M N]
      rfl

lemma ų (M N Q : ℕ) (a b : ℕ → ℂ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        ‖ě a b M N q χ‖ ≤
      √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N) := by
  let S := (Icc 1 Q).sigma ë
  let w (i : Σ q : ℕ, D q) : ℝ := √((i.1 : ℝ) / (φ i.1))
  have d : ∀ (L : ℕ) (c : ℕ → ℂ),
      ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 ≤
        36 * ((L : ℝ) + (Q : ℝ) ^ 2) * ú c L := fun L c => by
    have f : ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖ñ c L q χ‖ ^ 2 := by
      rw [sum_sigma]; refine Θ rfl fun q _ => ?_
      rw [Ä]; refine Θ rfl fun χ _ => ?_
      dsimp [w]; rw [mul_pow, à (by positivity)]
    rw [f]; simpa [ñ, ú] using
      ai 0 L Q (ċ c) hQ
  have g : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      ‖ě a b M N q χ‖ =
      ∑ i ∈ S, (w i * ‖ñ a M i.1 i.2‖) * (w i * ‖ñ b N i.1 i.2‖) := by
    rw [sum_sigma]; refine Θ rfl fun q _ => ?_
    rw [Ä]; refine Θ rfl fun χ _ => ?_
    change ((q : ℝ) / (φ q)) * ‖ñ a M q χ * ñ b N q χ‖ = _
    rw [Ã]; dsimp [w]
    have e : √((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q)) = (q : ℝ) / (φ q) := é (by positivity)
    calc ((q : ℝ) / (φ q)) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖)
        = (√((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q))) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖) := by rw [e]
      _ = _ := by ring
  rw [g]
  exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans (σ (Υ (d M a)) (Υ (d N b)) (Τ _) (Τ _))
end
section
open Set
def ï (a b : ℝ) : ℝ → ℂ :=
  (Icc a b).indicator fun _ => 1
lemma Ģ (a b : ℝ) : Integrable (ï a b) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma av (a b : ℝ) (c : a ≤ b) :
    ∫ x : ℝ, ï a b x = (b - a : ℂ) := by
  rw [ï, Â measurableSet_Icc]
  simp [c]
lemma ņ (a b ξ : ℝ) (c : a ≤ b) :
    𝓕 (ï a b) ξ =
      ∫ x in a..b, Í ((-2 * π * Ì * (ξ : ℂ)) * x) := by
  rw [Real.fourier_eq]
  simp only [ï, Û, Real.fourierChar_apply]
  rw [intervalIntegral.integral_of_le c, ← integral_Icc_eq_integral_Ioc,
    ← Â measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases d : x ∈ Icc a b
  · simp only [indicator_of_mem d, smul_eq_mul, mul_one]
    congr 1
    push_cast
    simp
    ring
  · simp [d]
lemma a3 (a b ξ : ℝ) (c : a ≤ b) (d : Ne ξ 0) :
    𝓕 (ï a b) ξ =
      (Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)) /
        (-2 * π * Ì * (ξ : ℂ)) := by
  rw [ņ a b ξ c]
  have e : Ne (-2 * π * Ì * (ξ : ℂ)) 0 := by
    norm_num [d, pi_ne_zero]
  simpa using
    (integral_exp_mul_complex (a := a) (b := b) e)
lemma ę (a b ξ : ℝ) (e : a ≤ b)
    (f : Ne ξ 0) :
    ‖𝓕 (ï a b) ξ‖ ≤ 1 / (π * |ξ|) := by
  rw [a3 a b ξ e f, norm_div]
  have c :
      ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ ≤ 2 := by
    calc
      _ ≤ ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b)‖ +
          ‖Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ :=
        norm_sub_le _ _
      _ = 2 := by
        simp [Complex.norm_exp]
        norm_num
  have d :
      ‖-2 * π * Ì * (ξ : ℂ)‖ = 2 * π * |ξ| := by
    simp [ψ pi_pos.le, norm_eq_abs]
  rw [d]
  calc
    _ ≤ 2 / (2 * π * |ξ|) :=
      Δ c (by positivity)
    _ = 1 / (π * |ξ|) := by
      field_simp
lemma Ĕ (a b ξ : ℝ) (c : a ≤ b) :
    ‖𝓕 (ï a b) ξ‖ ≤ b - a := by
  calc
    ‖𝓕 (ï a b) ξ‖ ≤ ∫ x : ℝ, ‖ï a b x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        Β volume (innerₗ ℝ) (ï a b) ξ
    _ = b - a := by
      simp only [ï, norm_indicator_eq_indicator_norm, norm_one]
      rw [Â measurableSet_Icc]
      simp [c]

def ă (ε L : ℝ) : ℝ → ℂ :=
  (ε : ℂ)⁻¹ •
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε))
lemma Ŕ (ε L : ℝ) : Integrable (ă ε L) := by
  have h := (Ģ 0 ε).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ)
    (Ģ (-2 * ε) (L + ε))
  change Integrable (fun x : ℝ => (ε : ℂ)⁻¹ *
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε)) x)
  exact h.const_mul ((ε : ℂ)⁻¹)
lemma Ń (ε L ξ : ℝ) :
    𝓕 (ă ε L) ξ =
      (ε : ℂ)⁻¹ * 𝓕 (ï 0 ε) ξ *
        𝓕 (ï (-2 * ε) (L + ε)) ξ := by
  rw [ă]
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      ((ε : ℂ)⁻¹ •
        (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
          ï (-2 * ε) (L + ε))) ξ = _
  rw [VectorFourier.fourierIntegral_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have a := Real.fourier_mul_convolution_eq
    (Ģ 0 ε)
    (Ģ (-2 * ε) (L + ε)) ξ
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
        ï (-2 * ε) (L + ε)) ξ = _ at a
  rw [a]
  ring
lemma ő (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) :
    ‖𝓕 (ă ε L) ξ‖ ≤ L + 3 * ε := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d : ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤ L + 3 * ε := by
    convert Ĕ (-2 * ε) (L + ε) ξ b using 1
    ring
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (L + 3 * ε) := by gcongr
    _ = L + 3 * ε := by field_simp [a.ne']
lemma ş (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (f : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d := ę
    (-2 * ε) (L + ε) ξ b f
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (π * |ξ|) := by field_simp [a.ne']
lemma Œ (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (b : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤
      1 / (ε * π ^ 2 * |ξ| ^ 2) := by
  have c : -2 * ε ≤ L + ε := by linarith
  have f := ę 0 ε ξ a.le b
  have e := ę
    (-2 * ε) (L + ε) ξ c b
  have d : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, d]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * (1 / (π * |ξ|)) *
        (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (ε * π ^ 2 * |ξ| ^ 2) := by
      field_simp [a.ne', pi_ne_zero, abs_ne_zero.2 b]
def Ď (A : ℝ) : ℝ → ℝ :=
  (Icc 0 A⁻¹).indicator fun _ => A
def ď (A ε : ℝ) : ℝ → ℝ :=
  (Ioc A⁻¹ ε⁻¹).indicator fun x => x⁻¹
def Ę (ε : ℝ) : ℝ → ℝ :=
  (Ioi ε⁻¹).indicator fun x => ε⁻¹ * x ^ (-2 : ℝ)
def ü (A ε : ℝ) : ℝ → ℝ :=
  Ď A + ď A ε + Ę ε
def Ĉ (A ε : ℝ) (x : ℝ) : ℝ :=
  ü A ε |x|
lemma Ŋ (A : ℝ) : Integrable (Ď A) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma ŋ (A ε : ℝ) (hA : 0 < A) :
    Integrable (ď A ε) := by
  have a : ContinuousOn (fun x : ℝ => x⁻¹) (Icc A⁻¹ ε⁻¹) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt ((inv_pos.2 hA).trans_le hx.1)
  exact IntegrableOn.integrable_indicator
    (a.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
lemma ŕ (ε : ℝ) (c : 0 < ε) :
    Integrable (Ę ε) := by
  have b := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
    (inv_pos.2 c)
  exact IntegrableOn.integrable_indicator (b.const_mul ε⁻¹) measurableSet_Ioi
lemma œ (A ε : ℝ)
    (hA : 0 < A) (a : 0 < ε) :
    Integrable (ü A ε) := by
  exact ((Ŋ A).add (ŋ A ε hA)).add
    (ŕ ε a)
lemma ac (A : ℝ) (hA : 0 < A) :
    ∫ x : ℝ, Ď A x = 1 := by
  rw [Ď, Â measurableSet_Icc]
  simp only [integral_const, Measure.real, smul_eq_mul]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.toReal_ofReal (inv_nonneg.2 hA.le)]
  field_simp [hA.ne']
lemma ad (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, ď A ε x = log (A / ε) := by
  have b : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hA a).2 c
  rw [ď, Â measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le b]
  rw [integral_inv_of_pos (inv_pos.2 hA) (inv_pos.2 a)]
  congr 1
  field_simp [hA.ne', a.ne']
lemma ao (ε : ℝ) (b : 0 < ε) :
    ∫ x : ℝ, Ę ε x = 1 := by
  rw [Ę, Â measurableSet_Ioi]
  rw [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (inv_pos.2 b)]
  norm_num [Real.rpow_neg_one, b.ne']
lemma Ř (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (b : ε ≤ A) :
    ∫ x : ℝ, ü A ε x = 2 + log (A / ε) := by
  have d := Ŋ A
  have c := ŋ A ε hA
  have e := ŕ ε a
  change ∫ x : ℝ, (Ď A x + ď A ε x) +
    Ę ε x = _
  calc
    _ = (∫ x : ℝ, Ď A x + ď A ε x) +
        ∫ x : ℝ, Ę ε x := integral_add (d.add c) e
    _ = ((∫ x : ℝ, Ď A x) +
          ∫ x : ℝ, ď A ε x) +
        ∫ x : ℝ, Ę ε x := by rw [integral_add d c]
    _ = 2 + log (A / ε) := by
      rw [ac A hA,
        ad A ε hA a b,
        ao ε a]
      ring
lemma Ĺ (A ε x : ℝ)
    (hA : 0 < A) (g : 0 < ε) (hx : x < 0) :
    ü A ε x = 0 := by
  have f : 0 < A⁻¹ := inv_pos.2 hA
  have e : 0 < ε⁻¹ := inv_pos.2 g
  have b : x ∉ Icc (0 : ℝ) A⁻¹ := fun a =>
    (not_le_of_gt hx) a.1
  have c : x ∉ Ioc A⁻¹ ε⁻¹ := fun a =>
    (not_lt_of_ge f.le) (a.1.trans hx)
  have d : x ∉ Ioi ε⁻¹ := fun a =>
    (not_lt_of_ge e.le) (a.trans hx)
  simp [ü, Ď, ď,
    Ę, b, c, d]
lemma Ľ (A ε : ℝ) (hA : 0 < A)
    (d : 0 < ε) : Integrable (Ĉ A ε) := by
  have b := œ A ε hA d
  have a : IntegrableOn (Ĉ A ε) (Ioi (0 : ℝ)) := by
    refine b.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [Ĉ, abs_of_pos (mem_Ioi.1 hx)]
  change IntegrableOn (fun x : ℝ => ü A ε |x|)
    (Ioi (0 : ℝ)) at a
  have c : IntegrableOn (Ĉ A ε) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def, Ĉ, abs_neg, neg_preimage,
      neg_Iic, neg_zero] using
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi a)
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact c.union a
lemma a4 (A ε : ℝ) (hA : 0 < A)
    (b : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, Ĉ A ε x =
      4 + 2 * log (A / ε) := by
  change ∫ x : ℝ, ü A ε |x| = _
  rw [integral_comp_abs]
  have a :
      ∫ x : ℝ in Ioi 0, ü A ε x =
        ∫ x : ℝ, ü A ε x := by
    rw [← Â measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hxzero
    by_cases d : x ∈ Ioi (0 : ℝ)
    · simp [d]
    · simp only [Set.indicator_apply, if_neg d]
      exact (Ĺ A ε x hA b
        (lt_of_le_of_ne (not_lt.1 d) hxzero)).symm
  rw [a, Ř A ε hA b c]
  ring
lemma ae {A ε : ℝ} (hA : 0 ≤ A) (a : 0 ≤ ε) (ξ : ℝ) :
    0 ≤ Ĉ A ε ξ := by
  unfold Ĉ ü Ď ď Ę
  have c : 0 ≤ (Icc (0 : ℝ) A⁻¹).indicator (fun _ => A) |ξ| := indicator_nonneg (fun _ _ => hA) _
  have d : 0 ≤ (Ioc A⁻¹ ε⁻¹).indicator (fun x => x⁻¹) |ξ| := indicator_nonneg (fun x hx => inv_nonneg.2 ((inv_nonneg.2 hA).trans hx.1.le)) _
  have b : 0 ≤ (Ioi ε⁻¹).indicator (fun x => ε⁻¹ * x ^ (-2 : ℝ)) |ξ| := indicator_nonneg (fun x hx => τ (inv_nonneg.2 a) (rpow_nonneg ((inv_nonneg.2 a).trans hx.le) _)) _
  simp only [Pi.add_apply]; linarith

lemma ĕ {A ε L : ℝ} (a : 0 < ε) (hL : 0 ≤ L)
    (p : L + 3 * ε ≤ A) (ξ : ℝ) :
    ‖𝓕 (ă ε L) ξ‖ ≤ Ĉ A ε ξ := by
  have n : 0 < A := by linarith
  have j : ε ≤ A := by linarith
  have m : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ n a).2 j
  unfold Ĉ ü Ď ď Ę
  by_cases c : |ξ| ≤ A⁻¹
  · have b : |ξ| ∈ Icc (0 : ℝ) A⁻¹ := ⟨abs_nonneg ξ, c⟩
    have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge c h.1
    have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge (c.trans m) h
    simp only [Pi.add_apply, indicator_of_mem b, indicator_of_notMem e, indicator_of_notMem d, add_zero]
    exact (ő ε L ξ a hL).trans p
  · push Not at c
    have f : ξ ≠ 0 := abs_pos.1 ((inv_pos.2 n).trans c)
    by_cases i : |ξ| ≤ ε⁻¹
    · have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have b : |ξ| ∈ Ioc A⁻¹ ε⁻¹ := ⟨c, i⟩
      have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge i h
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_mem b, indicator_of_notMem d, zero_add, add_zero]
      have o : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := ş ε L ξ a hL f
        _ ≤ 1 / (1 * |ξ|) := one_div_le_one_div_of_le (by positivity) (ν o (abs_nonneg ξ))
        _ = |ξ|⁻¹ := by simp
    · push Not at i
      have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge h.2 i
      have b : |ξ| ∈ Ioi ε⁻¹ := i
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_notMem e, indicator_of_mem b, zero_add]
      have k : (1 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (ε * π ^ 2 * |ξ| ^ 2) := Œ ε L ξ a hL f
        _ ≤ 1 / (ε * 1 * |ξ| ^ 2) := one_div_le_one_div_of_le (by positivity)
            (ν (κ k a.le) (Ρ _))
        _ = ε⁻¹ * |ξ| ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (abs_nonneg ξ), rpow_natCast]
            field_simp [a.ne', abs_ne_zero.2 f]

lemma Į (ε L : ℝ) (a : 0 < ε) (hL : 0 ≤ L) :
    Integrable (𝓕 (ă ε L)) :=
  (Ľ (L + 3 * ε) ε (by linarith) a).mono'
    (VectorFourier.fourierIntegral_continuous Ú (innerSL ℝ).continuous₂
      (Ŕ ε L)).aestronglyMeasurable
    (æ volume fun ξ => ĕ a hL le_rfl ξ)

lemma ů (ε L x : ℝ) (a : 0 < ε) (e : -ε ≤ x) (f : x ≤ L + ε) :
    ă ε L x = 1 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = ï 0 ε := by
    funext t; by_cases b : t ∈ Icc (0 : ℝ) ε
    · have d : x - t ∈ Icc (-2 * ε) (L + ε) := ⟨by linarith [b.2], by linarith [b.1]⟩
      simp only [ï, Set.indicator_apply, if_pos b, if_pos d, one_mul]
    · simp only [ï, Set.indicator_apply, if_neg b, zero_mul]
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 1
  rw [c, av 0 ε a.le]; norm_num [a.ne']

lemma Ň (ε L x : ℝ) (hx : L + 2 * ε < x) :
    ă ε L x = 0 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0 := by
    funext t; by_cases a : t ∈ Icc (0 : ℝ) ε
    · have b : x - t ∉ Icc (-2 * ε) (L + ε) := fun h => by linarith [a.2, h.2]
      simp only [ï, Set.indicator_apply, if_pos a, if_neg b, mul_zero]; rfl
    · simp only [ï, Set.indicator_apply, if_neg a, zero_mul]; rfl
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0
  rw [c]; simp

lemma Ķ (ε L x : ℝ) (b : 0 < ε) (hL : 0 ≤ L)
    (a : ContinuousAt (ă ε L) x) :
    ă ε L x = ∫ ξ : ℝ, Β (ξ * x) • 𝓕 (ă ε L) ξ := by
  have h := (Ŕ ε L).fourierInv_fourier_eq (Į ε L b hL) a
  rw [Real.fourierInv_eq] at h; simpa [mul_comm] using h.symm
end

section
open Finset

lemma Ě (a : ℕ → ℂ) (N q : ℕ) (χ : D q) :
    ñ a N q χ = ∑ n ∈ Icc 1 N, a n * χ (n : Z q) := by
  unfold ñ ô ċ
  simp only [zero_add]
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro n hn; have e := (mem_Ioc.1 hn).1
    have d : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← d]; simp

lemma û (a : ℕ → ℂ) (N : ℕ) :
    ú a N = ą a N := by
  unfold ú ą ċ
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

lemma Ÿ (X M N : ℕ) (hX : 2 ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    16 + 4 * log ((X : ℝ) + 1) ≤ 40 * log ((X * M * N : ℕ) : ℝ) := by
  have e : X ≤ X * M * N := by simpa [mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_left X hM) hN
  have f : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have g : (X : ℝ) ≤ ((X * M * N : ℕ) : ℝ) := by exact_mod_cast e
  have a : (1 / 2 : ℝ) ≤ log 2 := by
    have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
  have d : (1 / 2 : ℝ) ≤ log ((X * M * N : ℕ) : ℝ) :=
    a.trans (Γ (by norm_num) (by linarith))
  have c : (X : ℝ) + 1 ≤ ((X * M * N : ℕ) : ℝ) ^ 2 := by nlinarith
  have b : log ((X : ℝ) + 1) ≤ 2 * log ((X * M * N : ℕ) : ℝ) := by
    have := Γ (by positivity) c
    simpa [log_pow] using this
  linarith

lemma ğ (X M N Q : ℕ) (a b : ℕ → ℂ)
    (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė a b M N X χ ≤
      (16 + 4 * log ((X : ℝ) + 1)) *
        (√(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
          √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)) := by
  let ε : ℝ := (log ((X + 1 : ℕ) : ℝ) - log X) / 4
  let A : ℝ := log X + 3 * ε
  have ď : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have f : 0 < ε := by
    dsimp [ε]; have := log_lt_log (by positivity) (show (X : ℝ) < ((X + 1 : ℕ) : ℝ) by push_cast; linarith); linarith
  have ö : 0 < A := by dsimp [A]; linarith [ω X]
  have ò : ε ≤ A := by dsimp [A]; linarith [ω X]
  let t (ξ : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ := Β (ξ * log n) • c n
  let P q (χ : D q) (ξ : ℝ) : ℂ := ě (t ξ a) (t ξ b) M N q χ
  let Mf : ℝ → ℝ := Ĉ A ε
  have s : ∀ ξ c L, ú (t ξ c) L = ú c L := fun ξ c L => by
    rw [û, û]
    unfold ą; exact Θ rfl fun n _ => by simp [t]
  have h : ∀ ξ q (χ : D q),
      P q χ ξ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) •
        (a m * b n * χ ((m * n : ℕ) : Z q)) := by
    intro ξ q χ; dsimp [P]; unfold ě
    rw [Ě, Ě, sum_mul_sum]
    refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
    have Ć : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := (Ψ.1 hm).1; omega)
    have Ā : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (Ψ.1 hn).1; omega)
    have ā : Β (ξ * log ((m * n : ℕ) : ℝ)) =
        Β (ξ * log m) * Β (ξ * log n) := by
      rw [Ó, Þ Ć.ne' Ā.ne', mul_add, AddChar.map_add_eq_mul]
    rw [ā]; simp only [t, Û, Circle.coe_mul, Ó, map_mul]; ring
  have i : ∀ q (χ : D q), Continuous (P q χ) := fun q χ => by
    have Ă : P q χ = fun ξ => ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        ((Β (ξ * log ((m * n : ℕ) : ℝ)) : ℂ) * (a m * b n * χ ((m * n : ℕ) : Z q))) := by
      funext ξ; rw [h]; exact Θ rfl fun _ _ => Θ rfl fun _ _ => rfl
    rw [Ă]; refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
    exact (Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).mul continuous_const
  have g : Integrable Mf := Ľ A ε ö f
  have e : ∀ ξ, 0 ≤ Mf ξ := ae ö.le f.le
  have d : ∀ q (χ : D q), Integrable fun ξ => Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    let B : ℝ := ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ‖a m * b n * χ ((m * n : ℕ) : Z q)‖
    refine (g.mul_const B).mono'
      (g.aestronglyMeasurable.mul (i q χ).norm.aestronglyMeasurable)
      (æ volume fun ξ => ?_)
    rw [norm_of_nonneg (τ (e ξ) (Ο _))]
    refine κ ?_ (e ξ)
    rw [h]; exact (ς _ _).trans (Ξ fun m _ => (ς _ _).trans (Ξ fun n _ => by simp))
  have w : ∀ q (χ : D q),
      Ė a b M N X χ ≤ ∫ ξ, Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    refine sup'_le _ _ fun Y hY => ?_
    have Ą : Y ≤ X := Õ (υ.1 hY)
    rcases Y with _ | Y
    · have č : ð a b M N 0 q χ = 0 := by
        unfold ð; refine Ç fun m hm => Ç fun n hn => ?_
        have := (Ψ.1 hm).1; have := (Ψ.1 hn).1; have := Ñ (by omega : 0 < m) (by omega : 0 < n); simp [show ¬ m * n ≤ 0 by omega]
      rw [č, norm_zero]; exact integral_nonneg fun ξ => τ (e ξ) (Ο _)
    · set Y' := Y + 1
      let F := 𝓕 (ă ε (log Y'))
      have Ď : 4 * ε ≤ log ((Y' + 1 : ℕ) : ℝ) - log Y' := by
        have õ : (0 : ℝ) < Y' := by exact_mod_cast (show 1 ≤ Y' by omega)
        have ù : (0 : ℝ) < X := by linarith
        have ì : log ((X + 1 : ℕ) : ℝ) - log X = log (1 + 1 / (X : ℝ)) := by
          rw [← log_div (by positivity) ù.ne']; congr 1; push_cast; field_simp
        have ÿ : log ((Y' + 1 : ℕ) : ℝ) - log Y' = log (1 + 1 / (Y' : ℝ)) := by
          rw [← log_div (by positivity) õ.ne']; congr 1; push_cast; field_simp
        have Č : (1 : ℝ) + 1 / (X : ℝ) ≤ 1 + 1 / (Y' : ℝ) := by gcongr
        dsimp [ε]; rw [show 4 * ((log ((X + 1 : ℕ) : ℝ) - log X) / 4) = log ((X + 1 : ℕ) : ℝ) - log X by ring, ì, ÿ]
        exact Γ (by positivity) Č
      have ø : ∀ k : ℕ, 1 ≤ k → (if k ≤ Y' then (1 : ℂ) else 0) = ∫ ξ, Β (ξ * log k) • F ξ := fun k þ => by
        have ċ : 0 ≤ log k := ω k
        by_cases í : k ≤ Y'
        · rw [if_pos í]
          have Ċ : log k ≤ log Y' := Γ (by exact_mod_cast þ) (by exact_mod_cast í)
          have p : ContinuousAt (ă ε (log Y')) (log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) (log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun y hy =>
                ů ε (log Y') y f hy.1.le hy.2.le)
          rw [← ů ε (log Y') (log k) f (by linarith) (by linarith)]
          exact Ķ ε (log Y') (log k) f (ω Y') p
        · rw [if_neg í]
          have ï : log Y' + 2 * ε < log k := by
            have := Γ (by positivity) (by exact_mod_cast (show Y' + 1 ≤ k by omega) : ((Y' + 1 : ℕ) : ℝ) ≤ k); linarith
          have p : ContinuousAt (ă ε (log Y')) (log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) (log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ï) fun y hy => Ň ε (log Y') y hy)
          rw [← Ň ε (log Y') (log k) ï]
          exact Ķ ε (log Y') (log k) f (ω Y') p
      have j : Integrable F := Į ε (log Y') f (ω Y')
      have o : ∀ m n : ℕ, Integrable fun ξ =>
          Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := fun m n => by
        have ì : Integrable fun ξ => Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ :=
          j.norm.mono'
            ((Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).aestronglyMeasurable.mul j.aestronglyMeasurable)
            (æ volume fun ξ => by simp)
        exact ì.mul_const _
      have ü : ð a b M N Y' q χ = ∫ ξ, F ξ * P q χ ξ := by
        unfold ð
        calc _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ∫ ξ, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := by
              refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
              rw [integral_mul_const, ← ø (m * n) (Ñ (Ψ.1 hm).1 (Ψ.1 hn).1)]; split_ifs <;> simp
          _ = ∑ m ∈ Icc 1 M, ∫ ξ, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              Θ rfl fun m _ => (integral_finsetSum _ fun n _ => o m n).symm
          _ = ∫ ξ, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              (integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => o m n).symm
          _ = _ := integral_congr_ae (æ volume fun ξ => by
              dsimp only; symm; rw [h, Ä]
              refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; simp only [Û]; ring)
      have ô : log Y' + 3 * ε ≤ A := by
        dsimp [A]; linarith [Γ (show (0 : ℝ) < Y' by exact_mod_cast (show 1 ≤ Y' by omega)) (show (Y' : ℝ) ≤ X by exact_mod_cast Ą)]
      have î : ∀ ξ, ‖F ξ * P q χ ξ‖ ≤ Mf ξ * ‖P q χ ξ‖ := fun ξ => by
        rw [Ã]; exact ν (ĕ f (ω Y') ô ξ) (Ο _)
      have v : Integrable fun ξ => ‖F ξ * P q χ ξ‖ :=
        (d q χ).mono' ((j.aestronglyMeasurable.mul (i q χ).aestronglyMeasurable).norm)
          (æ volume fun ξ => by rw [norm_of_nonneg (Ο _)]; exact î ξ)
      rw [ü]
      exact (norm_integral_le_integral_norm _).trans (integral_mono v (d q χ) î)
  let K : ℝ := √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
      √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)
  have r : (fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖) =
      fun ξ => ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) := by
    funext ξ; rw [Ä]; refine Θ rfl fun q _ => ?_
    rw [← mul_assoc, mul_comm (Mf ξ), mul_assoc, Ä]
  have x : Integrable fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by
    rw [r]; exact integrable_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _
  have u : ∫ ξ, Mf ξ ≤ 16 + 4 * log ((X : ℝ) + 1) := by
    dsimp [Mf]; rw [a4 A ε ö f ò]
    have ý : 1 / ((X : ℝ) + 1) ≤ log ((X + 1 : ℕ) : ℝ) - log X := by
      have ì := è (show (0 : ℝ) < (X : ℝ) / ((X : ℝ) + 1) by positivity)
      rw [log_div (by positivity) (by positivity)] at ì
      have ÿ : (X : ℝ) / ((X : ℝ) + 1) - 1 = -(1 / ((X : ℝ) + 1)) := by field_simp; ring
      push_cast; linarith
    have z : 1 / (4 * ((X : ℝ) + 1)) ≤ ε := by
      have : 1 / (4 * ((X : ℝ) + 1)) = (1 / ((X : ℝ) + 1)) / 4 := by field_simp
      dsimp [ε]; linarith
    have ó : A ≤ 2 * ((X : ℝ) + 1) := by
      have đ : log X ≤ (X : ℝ) - 1 := è (by positivity)
      have Đ : log ((X + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
        have := è (show (0 : ℝ) < ((X + 1 : ℕ) : ℝ) by positivity)
        have : ((X + 1 : ℕ) : ℝ) - 1 = (X : ℝ) := by push_cast; ring
        linarith
      dsimp [A, ε]; linarith [ω X]
    have ñ : A / ε ≤ 8 * ((X : ℝ) + 1) ^ 2 :=
      (div_le_div₀ (by positivity) ó (by positivity) z).trans (by field_simp; ring_nf; rfl)
    have ć : log 8 ≤ 6 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
      have := è (show (0 : ℝ) < 2 by norm_num); push_cast; linarith
    have ĉ : log (A / ε) ≤ 6 + 2 * log ((X : ℝ) + 1) := by
      calc log (A / ε) ≤ log (8 * ((X : ℝ) + 1) ^ 2) := Γ (by positivity) ñ
        _ = log 8 + 2 * log ((X : ℝ) + 1) := by rw [Þ (by norm_num) (by positivity), log_pow]; ring
        _ ≤ _ := by linarith
    linarith
  calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ∫ ξ, Mf ξ * ‖P q χ ξ‖ :=
        Ξ fun q _ => κ (Ξ fun χ _ => w q χ) (by positivity)
    _ = ∑ q ∈ Icc 1 Q, ∫ ξ, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        Θ rfl fun q _ => by rw [← integral_finsetSum _ fun χ _ => d q χ, ← integral_const_mul]
    _ = ∫ ξ, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        (integral_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _).symm
    _ = ∫ ξ, Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by rw [← r]
    _ ≤ ∫ ξ, Mf ξ * K := integral_mono x (g.mul_const K) fun ξ =>
        κ (by simpa only [K, P, s] using ų M N Q (t ξ a) (t ξ b) hQ) (e ξ)
    _ = (∫ ξ, Mf ξ) * K := integral_mul_const K _
    _ ≤ (16 + 4 * log ((X : ℝ) + 1)) * K := ν u (by dsimp [K]; positivity)
def a5 {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (b : ℕ) : ArithmeticFunction R :=
  ⟨fun n => if n ≤ b then a n else 0, by simp⟩
@[simp]
def Đ (u : ℕ) : ArithmeticFunction ℝ :=
  a5 Λ u
def ň (v : ℕ) : ArithmeticFunction ℝ :=
  a5 μ v
def ģ (v : ℕ) : ArithmeticFunction ℝ :=
  ň v * ArithmeticFunction.log
def Ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  Đ u * ň v * ζ
def ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.log - Đ u * ζ) *
    (μ - ň v)
def Ċ (a : ArithmeticFunction ℝ)
    (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc 1 y, (a n : ℂ) * f n
def ř (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ Λ y f
def ľ (v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ģ v) y f
def Ł (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Ĥ u v) y f
def Ĭ (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ĥ u v) y f
def Ź (u y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Đ u) y f

lemma ap (u v : ℕ) :
    Λ =
      ģ v - Ĥ u v + ĥ u v + Đ u := by
  have a :
      ζ *
          μ = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  calc
    Λ =
        ArithmeticFunction.log *
          μ :=
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
    _ = ģ v - Ĥ u v + ĥ u v + Đ u := by
      calc
        ArithmeticFunction.log *
            μ =
          ģ v - Ĥ u v + ĥ u v + Đ u +
            Đ u *
              (ζ *
                μ - 1) := by
            unfold ģ Ĥ ĥ
            ring
        _ = _ := by rw [a]; simp
lemma b3 (v n : ℕ) :
    ģ v n =
      ∑ pr ∈ β n,
        (if pr.1 ≤ v then
          (μ pr.1)
        else 0) * log pr.2 := by
  unfold ģ
  rw [θ]
  apply Θ rfl
  intro pr a
  simp [ň, a5, ArithmeticFunction.log_apply]
lemma b4 (u v n : ℕ) :
    Ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then Λ fc.1 else 0) *
            (if fc.2 ≤ v then
              (μ fc.2)
            else 0)) *
          (ζ pr.2) := by
  unfold Ĥ
  rw [θ]
  apply Θ rfl
  intro pr b
  apply congrArg (fun value : ℝ =>
    value * (ζ pr.2))
  rw [θ]
  apply Θ rfl
  intro fc a
  simp [Đ, ň, a5]
lemma ź (u : ℕ) :
    ArithmeticFunction.log - Đ u * ζ =
      (Λ - Đ u) * ζ := by
  rw [← Ù]
  ring
lemma b5 (u v n : ℕ) :
    ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2)) *
          (if pr.2 ≤ v then 0 else
            (μ pr.2)) := by
  rw [ĥ, ź]
  rw [θ]
  apply Θ rfl
  intro pr f
  have c :
      ((Λ - Đ u) *
          ζ) pr.1 =
        ∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2) := by
    rw [θ]
    apply Θ rfl
    intro fc e
    have d :
        (Λ - Đ u) fc.1 =
          if fc.1 ≤ u then 0 else Λ fc.1 := by
      change Λ fc.1 -
        (if fc.1 ≤ u then Λ fc.1 else 0) = _
      by_cases a : fc.1 ≤ u <;> simp [a]
    rw [d]
  have b :
      (μ - ň v) pr.2 =
        if pr.2 ≤ v then 0 else
          (μ pr.2) := by
    change (μ pr.2) -
      (if pr.2 ≤ v then
        (μ pr.2) else 0) = _
    by_cases a : pr.2 ≤ v <;> simp [a]
  rw [c, b]

lemma b6 {X u M N Q A B : ℝ} (hX : 0 ≤ X) (hu : 0 < u) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 ≤ Q) (g : M * N ≤ X) (c : u ≤ 2 * M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (e : 4 * M ^ 2 * N * Q ^ 2 ≤ 4 * A ^ 2) (h : X * Q / √u ≤ B) :
    √(((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N)) ≤ 2 * X + 2 * B + 2 * A + 2 * (√X * Q ^ 2) := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have j : 4 * M ^ 2 * N ^ 2 ≤ 4 * X ^ 2 := by nlinarith [τ hM hN]
  have k : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * B ^ 2 := by
    have b : M * N ^ 2 * u ≤ 2 * X ^ 2 := by
      have := κ c (show 0 ≤ M * N ^ 2 by positivity)
      nlinarith [τ hM hN]
    have a := (le_div_iff₀ hu).2 b
    have f : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * (X * Q / √u) ^ 2 := by
      rw [div_pow, mul_pow, à hu.le]
      calc 2 * M * N ^ 2 * Q ^ 2 = 2 * (M * N ^ 2) * Q ^ 2 := by ring
        _ ≤ 2 * (2 * X ^ 2 / u) * Q ^ 2 := ν (κ a (by norm_num)) (Ρ _)
        _ = 4 * (X ^ 2 * Q ^ 2 / u) := by ring
    nlinarith [show 0 ≤ X * Q / √u by positivity]
  have i : 2 * M * N * Q ^ 4 ≤ 4 * (√X * Q ^ 2) ^ 2 := by
    rw [mul_pow, à hX]; nlinarith [å hQ 4]
  have d : ((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N) =
      4 * M ^ 2 * N ^ 2 + 4 * M ^ 2 * N * Q ^ 2 + 2 * M * N ^ 2 * Q ^ 2 + 2 * M * N * Q ^ 4 := by ring
  rw [d]; nlinarith [show 0 ≤ √X * Q ^ 2 by positivity]

lemma ţ (a b : ℕ → ℂ) (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q)
    (P : ℕ → Prop) [DecidablePred P] (ú : a 1 = 0)
    (ha : ∀ m, 1 ≤ m → ‖a m‖ ≤ log m) (hb : ∀ n, 1 ≤ n → n ≤ X → ‖b n‖ ≤ 1)
    (ì : ∀ k ≤ Nat.log 2 X, ¬ P k →
      ∀ m, 2 ^ k < m → m ≤ 2 * 2 ^ k → ∀ n, 1 ≤ n → n ≤ X / 2 ^ k → a m * b n = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (z : ∀ k ≤ Nat.log 2 X, P k →
      √((((2 * (2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * (2 * (2 ^ k : ℕ) : ℝ)) *
        ((((X / 2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((X / 2 ^ k : ℕ) : ℝ))) ≤ C) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      11520 * log X ^ 3 * C := by
  let K := (range (Nat.log 2 X + 1)).filter P
  let c (k m : ℕ) : ℂ := if 2 ^ k < m ∧ m ≤ 2 * 2 ^ k then a m else 0
  have v : ∀ Y ≤ X, ∀ q (χ : D q),
      ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ K, ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
    intro Y hYX q χ
    have ô : ∀ m ∈ Icc 1 Y, a m = ∑ k ∈ range (Nat.log 2 X + 1), c k m := by
      intro m hm
      have ā := (Ψ.1 hm).1; have Ă : m ≤ X := (Ψ.1 hm).2.trans hYX
      by_cases t : m = 1
      · subst t; rw [ú]; symm; refine Ç fun k _ => ?_
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); simp [c]
      · set r := Nat.log 2 (m - 1)
        have g : 2 ^ r < m := by have := Ü 2 (show m - 1 ≠ 0 by omega); dsimp [r]; omega
        have ù : m ≤ 2 * 2 ^ r := by have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m - 1); rw [pow_succ'] at this; dsimp [r]; omega
        rw [sum_eq_single r]
        · simp [c, g, ù]
        · intro k _ hk; simp only [c, ite_eq_right_iff]; intro ⟨t', ò'⟩; exfalso; apply hk
          exact (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.2 ⟨by omega, by rw [pow_succ']; omega⟩).symm
        · intro h; exact absurd (υ.2 (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))) h
    have t : ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ range (Nat.log 2 X + 1),
          ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) := by
      calc _ = ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), (∑ k ∈ range (Nat.log 2 X + 1), c k m) * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m hm => Θ rfl fun n _ => by rw [← ô m hm]
        _ = ∑ m ∈ Icc 1 Y, ∑ k ∈ range (Nat.log 2 X + 1), ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m _ => by simp_rw [Å]; exact â
        _ = _ := â
    rw [t]
    have ò : ∀ k ∈ range (Nat.log 2 X + 1),
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) =
          ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
      intro k _; unfold ð
      rw [sum_sigma', sum_sigma']
      refine sum_bij_ne_zero (fun x _ _ => x) ?_ (fun _ _ _ _ _ _ h => h) ?_ ?_
      · rintro ⟨m, n⟩ hx hne; simp only [mem_sigma, Ψ] at hx ⊢
        have g : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k := by by_contra hc; simp [c, hc] at hne
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        have ó : n ≤ X / 2 ^ k := (À (by positivity)).2 (by
          calc n * 2 ^ k ≤ n * m := Nat.mul_le_mul_left n g.1.le
            _ = m * n := Ð n m
            _ ≤ X := d.trans hYX)
        exact ⟨⟨hx.1.1, g.2⟩, ⟨hx.2.1, ó⟩⟩
      · rintro ⟨m, n⟩ hy hne; simp only [mem_sigma, Ψ] at hy
        have d : m * n ≤ Y := by by_contra hc; simp [hc] at hne
        refine ⟨⟨m, n⟩, mem_sigma.2 ⟨Ψ.2 ⟨hy.1.1, (Ö m (by omega : 0 < n)).trans d⟩,
          Ψ.2 ⟨hy.2.1, (À (by omega : 0 < m)).2 (by simpa [Ð] using d)⟩⟩,
          by simpa [d] using hne, rfl⟩
      · rintro ⟨m, n⟩ hx _; simp only [mem_sigma, Ψ] at hx
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        simp [d]
    rw [Θ rfl ò]; symm
    refine sum_subset (filter_subset _ _) fun k hk ï => ?_
    unfold ð
    refine Ç fun m _ => Ç fun n hn => ?_
    by_cases e : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k
    · simp [c, e, ì k (Nat.lt_succ_iff.1 (υ.1 hk)) (fun hp => ï (Ω.2 ⟨hk, hp⟩)) m e.1 e.2 n (Ψ.1 hn).1 (Ψ.1 hn).2]
    · simp [c, e]
  have i : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      ∑ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ := by
    calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ∑ k ∈ K, Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ :=
          Ξ fun q _ => κ (Ξ fun χ _ =>
            sup'_le _ _ fun Y hY => by
              rw [v Y (Õ (υ.1 hY)) q χ]
              exact (ς _ _).trans (Ξ fun k _ =>
                ã (f := fun y => ‖ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) y q χ‖) hY)) (by positivity)
      _ = _ := by simp_rw [â (s := ë _), Ä]; exact â
  have ö : 0 ≤ log X := ω X
  have p : ∀ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ ≤ 2880 * log X ^ 2 * C := by
    intro k hk
    have o : k ≤ Nat.log 2 X := Nat.lt_succ_iff.1 (υ.1 (Ω.1 hk).1)
    let M : ℕ := 2 * 2 ^ k; let N : ℕ := X / 2 ^ k
    have j := ğ X M N Q (c k) b hX hQ
    rw [û, û] at j
    have õ : ą (c k) M ≤ (M : ℝ) * log M ^ 2 := by
      calc ∑ m ∈ Icc 1 M, ‖c k m‖ ^ 2 ≤ ∑ _m ∈ Icc 1 M, log M ^ 2 := Ξ fun m hm => by
            have ø : ‖c k m‖ ≤ log M := by
              by_cases î : 2 ^ k < m ∧ m ≤ M
              · dsimp [c]; rw [if_pos î]
                exact (ha m (Ψ.1 hm).1).trans (Γ (by exact_mod_cast (Ψ.1 hm).1) (by exact_mod_cast î.2))
              · rw [show c k m = 0 by simp [c, M, î], norm_zero]; exact ω _
            exact Α (Ο _) ø 2
        _ = _ := by simp
    have ñ : ą b N ≤ N := by
      calc ∑ n ∈ Icc 1 N, ‖b n‖ ^ 2 ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := Ξ fun n hn => by
            have := hb n (Ψ.1 hn).1 ((Ψ.1 hn).2.trans (Nat.div_le_self X _))
            nlinarith [Ο (b n)]
        _ = _ := by simp
    have ý : 16 + 4 * log ((X : ℝ) + 1) ≤ 40 * log X := by
      simpa using Ÿ X 1 1 hX (by norm_num) (by norm_num)
    have ü : log M ≤ 2 * log X := by
      have í : 2 ^ k ≤ X := (Nat.pow_le_pow_right (by omega) o).trans (Ü 2 (by omega))
      dsimp [M]; rw [Ó, Nat.cast_ofNat, Þ (by norm_num) (by positivity)]
      linarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX),
        Γ (by positivity) (show ((2 ^ k : ℕ) : ℝ) ≤ X by exact_mod_cast í)]
    have u : √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ą (c k) M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ą b N) ≤ 36 * log M * C := by
      calc _ ≤ √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * log M ^ 2)) *
              √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) :=
            σ (Υ (κ õ (by positivity)))
              (Υ (κ ñ (by positivity))) (Τ _) (Τ _)
        _ = 36 * log M * √((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) := by
            rw [← sqrt_mul (by positivity),
              show 36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * log M ^ 2) * (36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) =
                (36 * log M) ^ 2 * ((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) by ring,
              sqrt_mul (Ρ _), sqrt_sq (by have := ω M; positivity)]
        _ ≤ 36 * log M * C := by
            refine κ ?_ (by have := ω M; positivity)
            simpa [M, N, Ó, Nat.cast_ofNat] using z k o (Ω.1 hk).2
    calc _ ≤ (16 + 4 * log ((X : ℝ) + 1)) * (36 * log M * C) :=
          j.trans (κ u (by have := Ý (show (1 : ℝ) ≤ X + 1 by linarith [show (2 : ℝ) ≤ X by exact_mod_cast hX]); positivity))
      _ ≤ (40 * log X) * (36 * (2 * log X) * C) := by gcongr
      _ = 2880 * log X ^ 2 * C := by ring
  have w : (K.card : ℝ) ≤ 4 * log X := by
    have þ : (Nat.log 2 X : ℝ) * log 2 ≤ log X := by
      simpa [log_pow] using Γ (by positivity) (show ((2 : ℝ) ^ Nat.log 2 X) ≤ X by exact_mod_cast Ü 2 (by omega))
    have ÿ : (1 / 2 : ℝ) ≤ log 2 := by have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    have Ā : (K.card : ℝ) ≤ Nat.log 2 X + 1 := by exact_mod_cast (card_filter_le _ _).trans (by simp)
    nlinarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX)]
  calc _ ≤ ∑ _k ∈ K, (2880 * log X ^ 2 * C) := i.trans (Ξ p)
    _ = (K.card : ℝ) * (2880 * log X ^ 2 * C) := by simp
    _ ≤ (4 * log X) * (2880 * log X ^ 2 * C) := ν w (by positivity)
    _ = 11520 * log X ^ 3 * C := by ring

def Ć (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖Ĭ u v Y (fun n => χ (n : Z q))‖
def ń (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u v X q χ
def Ġ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2)
lemma Ť (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ń u u X Q ≤ 11520 * log X ^ 3 * Ġ X u Q := by
  let a (m : ℕ) : ℂ := ((∑ p ∈ β m,
    (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 : ℝ) : ℂ)
  let b (n : ℕ) : ℂ := if n ≤ u then 0 else ((μ n : ℝ) : ℂ)
  have s : ∀ Y q (χ : D q),
      Ĭ u u Y (fun n => χ (n : Z q)) =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold Ĭ Ċ
    simp_rw [b5, Ê, Ë, Å]
    rw [← č (fun m n => a m * b n * χ ((m * n : ℕ) : Z q)) Y]
    refine Θ rfl fun k _ => Θ rfl fun p hp => ?_
    rw [(γ.1 hp).1]; dsimp [a, b]; by_cases h : p.2 ≤ u <;> simp [h]
  have d : ń u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ń Ć; simp_rw [s]
  rw [d]
  have e : ∀ m ≤ u, a m = 0 := fun m hm => by
    dsimp [a]; rw [Complex.ofReal_eq_zero]; refine Ç fun p hp => ?_
    have : p.1 ≤ u := ((Ö p.1 (Á (η hp))).trans_eq (γ.1 hp).1).trans hm
    simp [this]
  refine ţ a b X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ u < X / 2 ^ k)
    (e 1 hu) ?_ ?_ ?_ (Ġ X u Q) (by unfold Ġ; positivity) ?_
  · intro m _
    have v : 0 ≤ ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 :=
      Æ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
    have r : ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 ≤ log m := by
      calc _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 :=
            Ξ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
        _ = (Λ * ζ) m := (θ (f := Λ) (g := ζ) (n := m)).symm
        _ = log m := by rw [Ù]; rfl
    simpa only [a, É, norm_eq_abs, ψ v] using r
  · intro n _ _; dsimp [b]; by_cases h : n ≤ u
    · simp [h]
    · rw [if_neg h]; rcases Κ n with h0 | h0 | h0 <;> simp [h0]
  · intro k _ x m _ z n _ y
    by_cases w : u < 2 * 2 ^ k
    · simp [b, show n ≤ u by omega]
    · simp [e m (by omega)]
  · intro k _ ⟨w, h2⟩
    have t : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have c : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have j : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((X : ℝ) * Q / √u) ^ 2 := by
      have o : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * u ≤ (X : ℝ) ^ 2 := by
        calc _ ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) :=
              κ (by exact_mod_cast h2.le) (by positivity)
          _ = (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) ^ 2 := by ring
          _ ≤ (X : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) by positivity]
      have i := (le_div_iff₀ c).2 o
      rw [div_pow, mul_pow, à c.le]
      calc 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 =
            4 * (((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ)) * (Q : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((X : ℝ) ^ 2 / u) * (Q : ℝ) ^ 2 := ν (κ i (by norm_num)) (Ρ _)
        _ = 4 * ((X : ℝ) ^ 2 * (Q : ℝ) ^ 2 / u) := by ring
    have ì := b6 (by positivity) c (by positivity) (by positivity) (by positivity)
      t (by exact_mod_cast w.le) (by positivity) (by positivity) j le_rfl
    unfold Ġ; linarith

def ö (_ : ℤ) : ℂ := 1
lemma ĭ
    {q : ℕ} [NeZero q] (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î ö M N q u‖ =
      ‖ò N (ø u : ℝ)‖ := by
  have a : q ∈ Icc 1 q :=
    Ψ.2 ⟨NeZero.pos q, le_rfl⟩
  rw [Ē a
    ö M N u]
  simp [Ă, ÿ,
    ö, ò, í]
lemma ax {q : ℕ} [NeZero q] (hq : 1 < q) (u : (Z q)ˣ) :
    0 < u.1.val := by
  have a := ł u
  have c : Ne u.1.val 0 := by
    intro b
    have : q = 1 := by simpa [b] using a
    omega
  exact Á c
lemma ŭ (N : ℕ) {q : ℕ} [NeZero q]
    (hq : 1 < q) (u : (Z q)ˣ) :
    ‖ò N (ø u : ℝ)‖ ≤
      ((q : ℝ) / 2) *
        (((u.1.val : ℝ))⁻¹ + ((q - u.1.val : ℕ) : ℝ)⁻¹) := by
  have e : 0 < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have g : 0 < u.1.val := ax hq u
  have i : 0 < (u.1.val : ℝ) := by exact_mod_cast g
  have c : u.1.val < q := ZMod.val_lt u.val
  have n : u.1.val ≤ q := c.le
  have h : 0 < q - u.1.val := Nat.sub_pos_of_lt c
  have j : 0 < ((q - u.1.val : ℕ) : ℝ) := by exact_mod_cast h
  have d : (ø u : ℝ) = (u.1.val : ℝ) / (q : ℝ) := by
    unfold ø
    push_cast
    rfl
  have b : 0 < (ø u : ℝ) := by rw [d]; positivity
  have m : (ø u : ℝ) < 1 := by
    rw [d, div_lt_one e]
    exact_mod_cast c
  have o := Ĵ (N := N)
    b.ne' (by rw [abs_of_pos b]; exact m)
  apply o.trans
  rw [þ, abs_of_pos b]
  by_cases k : (ø u : ℝ) ≤ 1 - (ø u : ℝ)
  · rw [min_eq_left k, d]
    have a : 1 / (2 * ((u.1.val : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * (u.1.val : ℝ)⁻¹ := by
      field_simp [e.ne', i.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_right (inv_nonneg.2 j.le)) (by positivity)
  · rw [min_eq_right (le_of_not_ge k), d]
    have f : 1 - (u.1.val : ℝ) / (q : ℝ) =
        ((q - u.1.val : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub n]
      field_simp [e.ne']
    rw [f]
    have a : 1 / (2 * (((q - u.1.val : ℕ) : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * ((q - u.1.val : ℕ) : ℝ)⁻¹ := by
      field_simp [e.ne', j.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_left (inv_nonneg.2 i.le)) (by positivity)
def ĉ (q a : ℕ) : ℝ :=
  ((q : ℝ) / 2) * (((a : ℝ))⁻¹ + ((q - a : ℕ) : ℝ)⁻¹)
def ũ (q : ℕ) : Finset ℕ :=
  univ.image fun u : (Z q)ˣ => u.1.val
lemma aq {q : ℕ} [NeZero q] (hq : 1 < q) :
    ũ q ⊆ Ico 1 q := by
  intro a ha
  rw [ũ] at ha
  rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
  exact mem_Ico.2 ⟨ax hq u, ZMod.val_lt u.val⟩
lemma Ś {q : ℕ} [NeZero q] :
    ∑ u : (Z q)ˣ, ĉ q u.1.val =
      ∑ a ∈ ũ q, ĉ q a := by
  rw [ũ]
  symm
  apply sum_image
  intro u hu v hv b
  apply Units.ext
  exact ZMod.val_injective q b
lemma Ů (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ Ico 1 q, ĉ q a =
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  have d :
      (∑ a ∈ Ico 1 q, ((q - a : ℕ) : ℝ)⁻¹) =
        ∑ a ∈ Ico 1 q, (a : ℝ)⁻¹ := by
    simpa using
      (Finset.sum_Ico_reflect (fun a : ℕ => (a : ℝ)⁻¹) 1
        (m := q) (n := q) (by omega))
  have c : Ico 1 q = Icc 1 (q - 1) := by
    ext a
    simp only [mem_Ico, Ψ]
    omega
  have b :
      (∑ a ∈ Ico 1 q, (a : ℝ)⁻¹) =
        (harmonic (q - 1) : ℝ) := by
    rw [c, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold ĉ
  rw [← Ä]
  rw [È]
  rw [d, b]
  ring
lemma ť (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  calc
    (∑ u : (Z q)ˣ,
        ‖î ö M N q u‖) =
        ∑ u : (Z q)ˣ, ‖ò N (ø u : ℝ)‖ := by
      apply Θ rfl
      intro u hu
      exact ĭ M N u
    _ ≤ ∑ u : (Z q)ˣ, ĉ q u.1.val := by
      apply Ξ
      intro u hu
      exact ŭ N hq u
    _ = ∑ a ∈ ũ q, ĉ q a :=
      Ś
    _ ≤ ∑ a ∈ Ico 1 q, ĉ q a := by
      apply Φ (aq hq)
      intro a c b
      unfold ĉ
      positivity
    _ = (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      Ů q hq.le
lemma Ż (q : ℕ) (hq : 1 < q) :
    (harmonic (q - 1) : ℝ) ≤ 2 * log (2 * (q : ℝ)) := by
  have g : 1 ≤ q := hq.le
  have b : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have c : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast b
  have d : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.sub_le q 1
  have f : log ((q - 1 : ℕ) : ℝ) ≤ log (q : ℝ) :=
    Γ c d
  have i : 0 ≤ log (q : ℝ) := Ý (by exact_mod_cast g)
  have e : (1 / 2 : ℝ) ≤ log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have a : log (2 * (q : ℝ)) =
      log 2 + log (q : ℝ) := by
    rw [Þ (by norm_num : Ne (2 : ℝ) 0)]
    exact_mod_cast (Ò (lt_trans Nat.zero_lt_one hq))
  calc
    (harmonic (q - 1) : ℝ) ≤ 1 + log ((q - 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (q - 1)
    _ ≤ 2 * log (2 * (q : ℝ)) := by
      rw [a]
      linarith
lemma aa (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      2 * (q : ℝ) * log (2 * (q : ℝ)) := by
  calc
    _ ≤ (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      ť M N hq
    _ ≤ (q : ℝ) * (2 * log (2 * (q : ℝ))) := by
      exact κ (Ż q hq) (by positivity)
    _ = 2 * (q : ℝ) * log (2 * (q : ℝ)) := by ring
lemma Ņ (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : D q) :
    ‖ù
        (î ö M N q) χ‖ ≤
      2 * (q : ℝ) * log (2 * (q : ℝ)) := by
  unfold ù
  calc
    ‖∑ u : (Z q)ˣ,
        î ö M N q u *
          χ (u : Z q)‖ ≤
        ∑ u : (Z q)ˣ,
          ‖î ö M N q u *
            χ (u : Z q)‖ := ς _ _
    _ = ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ := by
      apply Θ rfl
      intro u hu
      rw [Ã, DirichletCharacter.unit_norm_eq_one, mul_one]
    _ ≤ _ := aa M N hq
lemma bn {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : D q}
    (g : IsPrimitive χ) (M : ℤ) (N : ℕ) :
    ‖ô ö M N q χ‖ ≤
      2 * √ (q : ℝ) * log (2 * (q : ℝ)) := by
  have d : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact g
  have b : 0 ≤ (q : ℝ) := by positivity
  have c : 0 < √ (q : ℝ) := sqrt_pos.2 (by
    exact_mod_cast (lt_trans Nat.zero_lt_one hq))
  have f : ‖gaussSum χ⁻¹ Ε‖ = √ (q : ℝ) := by
    have i := ļ d
    nlinarith [à b, Ο (gaussSum χ⁻¹ Ε),
      Τ (q : ℝ)]
  have a := congrArg norm
    (ĵ g ö M N)
  rw [Ã, f] at a
  have h := Ņ M N hq χ⁻¹
  have e :
      √ (q : ℝ) *
          ‖ô ö M N q χ‖ ≤
        √ (q : ℝ) *
          (2 * √ (q : ℝ) * log (2 * (q : ℝ))) := by
    calc
      _ = ‖ù
          (î ö M N q) χ⁻¹‖ := a
      _ ≤ 2 * (q : ℝ) * log (2 * (q : ℝ)) := h
      _ = √ (q : ℝ) *
          (2 * √ (q : ℝ) * log (2 * (q : ℝ))) := by
        let L : ℝ := log (2 * (q : ℝ))
        change 2 * (q : ℝ) * L =
          √ (q : ℝ) * (2 * √ (q : ℝ) * L)
        calc
          2 * (q : ℝ) * L =
              2 * (√ (q : ℝ) * √ (q : ℝ)) * L := by
            rw [é b]
          _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left c).1 e

lemma a0 {q : ℕ} (hq : 1 < q) {χ : D q}
    (a : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : Z q)‖ ≤ 2 * √q * log (2 * q) := by
  have : NeZero q := ⟨by omega⟩
  have h := bn hq a 0 N
  have b : ô ö 0 N q χ = ∑ n ∈ Icc 1 N, χ (n : Z q) := by
    change ñ (fun _ => (1 : ℂ)) N q χ = _
    simpa using Ě (fun _ => (1 : ℂ)) N q χ
  rwa [b] at h

lemma ar {q : ℕ} (hq : 1 < q) {χ : D q}
    (e : χ.IsPrimitive) {L X : ℕ} (o : L ≤ X) :
    ‖∑ n ∈ Icc 1 L, (log n : ℂ) * χ (n : Z q)‖ ≤
      4 * √q * log (2 * q) * log ((X + 1 : ℕ) : ℝ) := by
  let S (k : ℕ) : ℂ := ∑ n ∈ Icc 1 k, χ (n : Z q)
  let PV : ℝ := 2 * √q * log (2 * q)
  have i : 0 ≤ PV := by
    have : (1 : ℝ) ≤ 2 * q := by exact_mod_cast (show 1 ≤ 2 * q by omega)
    dsimp [PV]; have := Ý this; positivity
  have g : ∀ k : ℕ, ‖S k‖ ≤ PV := fun k => a0 hq e k
  have a : ∀ k : ℕ, ∑ n ∈ Icc 1 k, (log n : ℂ) * χ (n : Z q) =
      (log k : ℂ) * S k - ∑ j ∈ Icc 1 (k - 1), ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j := by
    intro k; induction k with
    | zero => simp [S]
    | succ k ih =>
      rcases k with _ | k
      · simp [S]
      · rw [sum_Icc_succ_top (by omega), ih]
        have f : χ ((k + 1 + 1 : ℕ) : Z q) = S (k + 2) - S (k + 1) := by
          dsimp [S]; rw [sum_Icc_succ_top (by omega)]; ring
        rw [f, show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega,
          sum_Icc_succ_top (by omega), show k + 1 - 1 + 1 = k + 1 by omega]
        push_cast; ring
  have c : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Icc 1 (k - 1), (log ((j + 1 : ℕ) : ℝ) - log j) = log k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega, sum_Icc_succ_top (by omega),
          ih (by omega), show k + 1 - 1 + 1 = k + 1 by omega]; ring
  rcases L with _ | L
  · simp only [show Icc 1 0 = ∅ by decide, sum_empty, norm_zero]
    exact τ (by dsimp [PV] at i; linarith) (ω (X + 1))
  · rw [a (L + 1)]
    have b : log ((L + 1 : ℕ) : ℝ) ≤ log ((X + 1 : ℕ) : ℝ) :=
      Γ (by positivity) (by exact_mod_cast (show L + 1 ≤ X + 1 by omega))
    have p : ‖(log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ ≤ log ((L + 1 : ℕ) : ℝ) * PV := by
      rw [Ã, É, norm_eq_abs, ψ (ω _)]
      exact κ (g _) (ω _)
    have r : ‖∑ j ∈ Icc 1 L, ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ ≤ log ((L + 1 : ℕ) : ℝ) * PV := by
      calc _ ≤ ∑ j ∈ Icc 1 L, ‖((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ := ς _ _
        _ ≤ ∑ j ∈ Icc 1 L, (log ((j + 1 : ℕ) : ℝ) - log j) * PV := by
          refine Ξ fun j hj => ?_
          have d : 0 ≤ log ((j + 1 : ℕ) : ℝ) - log j := by
            have m : 0 < j := by have := (Ψ.1 hj).1; omega
            have := Γ (show (0 : ℝ) < j by exact_mod_cast m) (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ j)
            linarith
          rw [Ã, É, norm_eq_abs, ψ d]
          exact κ (g j) d
        _ = (∑ j ∈ Icc 1 L, (log ((j + 1 : ℕ) : ℝ) - log j)) * PV := (Å ..).symm
        _ = log ((L + 1 : ℕ) : ℝ) * PV := by
          have h := c (L + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h; rw [h]
    calc _ ≤ ‖(log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ + ‖∑ j ∈ Icc 1 L, ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ := norm_sub_le _ _
      _ ≤ 2 * PV * log ((L + 1 : ℕ) : ℝ) := by linarith
      _ ≤ 2 * PV * log ((X + 1 : ℕ) : ℝ) := κ b (by positivity)
      _ = 4 * √q * log (2 * q) * log ((X + 1 : ℕ) : ℝ) := by dsimp [PV]; ring

def ó (u v m : ℕ) : ℝ :=
  ∑ p ∈ β m,
    (if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)

lemma Ħ (u v m : ℕ) :
    |ó u v m| ≤ log m := by
  calc |ó u v m|
      ≤ ∑ p ∈ β m, |(if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 := by
        refine Ξ fun p hp => ?_
        have a : |if p.1 ≤ u then Λ p.1 else 0| ≤ Λ p.1 := by
          by_cases h : p.1 ≤ u <;> simp [h, ψ Ζ]
        have b : |if p.2 ≤ v then μ p.2 else 0| ≤ 1 := by
          by_cases h : p.2 ≤ v
          · rw [if_pos h]; rcases Κ p.2 with h0 | a' | b'
            · simp [h0]
            · simp [a']
            · simp [b']
          · simp [h]
        have c : ζ p.2 = 1 := by
          simp [Μ (η hp)]
        rw [abs_mul, c, mul_one]
        exact (σ a b (abs_nonneg _) Ζ).trans (by simp)
    _ = (Λ * ζ) m :=
        (θ (f := Λ) (g := ζ) (n := m)).symm
    _ = log m := by rw [Ù]; rfl

def ć (u v Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ (Icc 1 Y).filter (fun m => u < m), ∑ n ∈ Icc 1 (Y / m),
    (ó u v m : ℂ) * χ ((m * n : ℕ) : Z q)

def ý (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ć u v Y q χ‖
def ķ (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u v X q χ
def ħ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2)

lemma Š (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ķ u u X Q ≤ 11520 * log X ^ 3 * ħ X u Q := by
  let a (m : ℕ) : ℂ := if u < m then (ó u u m : ℂ) else 0
  have i : ∀ Y q (χ : D q),
      ć u u Y q χ =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold ć; rw [ç]
    exact Θ rfl fun m _ => by by_cases h : u < m <;> simp [a, h]
  have c : ķ u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ķ ý; simp_rw [i]
  rw [c]
  refine ţ a (fun _ => 1) X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ 2 ^ k < u * u)
    (by simp [a]; omega) ?_ (fun _ _ _ => by simp) ?_ (ħ X u Q)
    (by unfold ħ; positivity) ?_
  · intro m _; dsimp [a]; by_cases h : u < m
    · rw [if_pos h, É, norm_eq_abs]; exact Ħ u u m
    · simp [h, ω]
  · intro k _ o m t s n _ _
    by_cases b : u < 2 * 2 ^ k
    · have r : ó u u m = 0 := by
        unfold ó; refine Ç fun p hp => ?_
        by_cases d : p.1 ≤ u ∧ p.2 ≤ u
        · exfalso; have := (γ.1 hp).1; have := Nat.mul_le_mul d.1 d.2; omega
        · by_cases b' : p.1 ≤ u <;> by_cases j' : p.2 ≤ u <;> simp_all
      simp [a, r]
    · simp [a, show ¬ u < m by omega]
  · intro k _ ⟨b, j⟩
    have e : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have f : ((2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast (show 2 ^ k ≤ u ^ 2 by simpa [pow_two] using j.le)
    have g : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((u : ℝ) * √X * Q) ^ 2 := by
      have b' : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 * X := by
        calc _ = ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) := by ring
          _ ≤ (u : ℝ) ^ 2 * X := σ f e (by positivity) (Ρ _)
      rw [mul_pow, mul_pow, à (by positivity)]
      nlinarith [ν b' (Ρ (Q : ℝ))]
    exact b6 (by positivity) (by exact_mod_cast (show 0 < u by omega)) (by positivity) (by positivity) (by positivity)
      e (by exact_mod_cast b.le) (by positivity) (by positivity) g le_rfl

def ġ (X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ř Y (fun n => χ (n : Z q))‖

def bc (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

def Ĩ (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

lemma aw (Q : ℕ) (g : ∀ q, D q → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q, g q χ ≤ C) :
    ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) ^ 2 * C := by
  have a : ∀ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) * C := by
    intro q hq
    have b : 0 < q := by have := (Ψ.1 hq).1; omega
    have : NeZero q := ⟨by omega⟩
    have c : (ë q).card ≤ (φ q) := by
      simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using
        card_le_univ (ë q)
    have d : (0 : ℝ) < (φ q) := by exact_mod_cast Nat.totient_pos.2 b
    calc _ ≤ ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, C :=
          κ (Ξ fun χ hchi => hg q hq χ hchi) (by positivity)
      _ = ((q : ℝ) / (φ q)) * ((ë q).card * C) := by simp
      _ ≤ ((q : ℝ) / (φ q)) * ((φ q) * C) := by gcongr
      _ = (q : ℝ) * C := by field_simp
      _ ≤ (Q : ℝ) * C := ν (by exact_mod_cast (Ψ.1 hq).2) hC
  calc _ ≤ ∑ _q ∈ Icc 2 Q, (Q : ℝ) * C := Ξ a
    _ = ((Icc 2 Q).card : ℝ) * ((Q : ℝ) * C) := by simp
    _ ≤ (Q : ℝ) * ((Q : ℝ) * C) := ν (by exact_mod_cast (by simp : (Icc 2 Q).card ≤ Q)) (by positivity)
    _ = (Q : ℝ) ^ 2 * C := by ring

lemma Ŵ (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) +
      (2 * (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) +
        11520 * log X ^ 3 * ħ X u Q) +
      (11520 * log X ^ 3 * Ġ X u Q) +
      ((u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ)) := by
  let B1 : ℝ := 4 * (u : ℝ) * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)
  let B2 : ℝ := 2 * (u : ℝ) * log u * √Q * log (2 * Q)
  let B4 : ℝ := (u : ℝ) * log ((u + 1 : ℕ) : ℝ)
  have x : 0 ≤ log (2 * (Q : ℝ)) := Ý (by exact_mod_cast (show 1 ≤ 2 * Q by omega))
  have ô : 0 ≤ B1 + B2 + B4 := by
    dsimp [B1, B2, B4]; have := ω (X + 1); have := ω u; have := ω (u + 1); positivity
  have í : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q,
      ġ X q χ ≤
        (B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ := by
    intro q hq χ hchi
    have s : 1 < q := by have := (Ψ.1 hq).1; omega
    have r : q ≤ Q := (Ψ.1 hq).2
    have c : χ.IsPrimitive := (Ω.1 hchi).2
    let g (n : ℕ) : ℂ := χ (n : Z q)
    have v : 2 * √q * log (2 * q) ≤ 2 * √Q * log (2 * Q) := by
      have := Υ (show (q : ℝ) ≤ Q by exact_mod_cast r)
      have := Γ (by positivity) (show 2 * (q : ℝ) ≤ 2 * Q by exact_mod_cast Nat.mul_le_mul_left 2 r)
      have := Ý (show (1 : ℝ) ≤ 2 * q by exact_mod_cast (show 1 ≤ 2 * q by omega))
      gcongr
    refine sup'_le _ _ fun Y hY => ?_
    have ð : Y ≤ X := Õ (υ.1 hY)
    let Fc := (Icc 1 Y).filter (fun m => m ≤ u)
    have a : (Fc.card : ℝ) ≤ u := by
      exact_mod_cast ((card_le_card fun m b => Ψ.2 ⟨(Ψ.1 (Ω.1 b).1).1, (Ω.1 b).2⟩).trans (by simp : (Icc 1 u).card ≤ u))
    have z : ř Y g = ľ u Y g - Ł u u Y g + Ĭ u u Y g + Ź u Y g := by
      unfold ř ľ Ł Ĭ Ź Ċ
      simp_rw [← sum_sub_distrib, ← È]
      refine Θ rfl fun n _ => ?_
      have h : Λ n = ģ u n - Ĥ u u n + ĥ u u n + Đ u n := by
        simpa [sub_eq_add_neg] using congrFun (congrArg DFunLike.coe (ap u u)) n
      rw [h]; push_cast; ring
    have ú : ‖ľ u Y g‖ ≤ B1 := by
      have i : ľ u Y g = ∑ m ∈ Fc, (μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n := by
        unfold ľ Ċ; simp_rw [b3, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (log p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (log p.2 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by rw [(γ.1 hp).1]
        rw [d, č (fun m n => ((if m ≤ u then μ m else 0 : ℝ) : ℂ) * (log n : ℂ) * g (m * n)) Y,
          ç]
        refine Θ rfl fun m _ => ?_
        by_cases b : m ≤ u
        · simp only [b, ↓reduceIte, Ä]; refine Θ rfl fun n _ => ?_; dsimp only [g]; rw [Ó, map_mul]; ring
        · simp [b]
      rw [i]
      calc _ ≤ ∑ m ∈ Fc, ‖(μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n‖ := ς _ _
        _ ≤ ∑ _m ∈ Fc, (4 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) := Ξ fun m _ => by
          rw [Ã, Ã]
          have ì : ‖(μ m : ℂ)‖ ≤ 1 := by rcases Κ m with h0 | h0 | h0 <;> simp [h0]
          have o : ‖∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n‖ ≤ 4 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) := by
            have := ar s c ((Nat.div_le_self Y m).trans ð)
            have := ω (X + 1)
            calc _ ≤ 2 * (2 * √q * log (2 * q)) * log ((X + 1 : ℕ) : ℝ) := by dsimp only [g]; linarith
              _ ≤ 2 * (2 * √Q * log (2 * Q)) * log ((X + 1 : ℕ) : ℝ) := by gcongr
              _ = _ := by ring
          have ñ : ‖(μ m : ℂ)‖ * ‖g m‖ ≤ 1 :=
            (σ ì (Ν χ _) (Ο _) zero_le_one).trans (by norm_num)
          exact (σ ñ o (Ο _) zero_le_one).trans (by linarith)
        _ ≤ B1 := by
          simp only [sum_const, ê]
          exact (ν a (by have := ω (X + 1); positivity)).trans_eq (by dsimp [B1]; ring)
    have ù : ‖Ł u u Y g‖ ≤ B2 + ý u u X q χ := by
      have i : Ł u u Y g = (∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n) + ć u u Y q χ := by
        unfold Ł Ċ; simp_rw [b4, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal,
            ((∑ f ∈ p.1.divisorsAntidiagonal, (if f.1 ≤ u then Λ f.1 else 0) * (if f.2 ≤ u then μ f.2 else 0) : ℝ) : ℂ) *
              (ζ p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, (ó u u p.1 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by
            have õ : ζ p.2 = 1 := by simp [Μ (η hp)]
            rw [(γ.1 hp).1, õ]; simp [ó]
        rw [d, č (fun m n => (ó u u m : ℂ) * g (m * n)) Y,
          ← sum_filter_add_sum_filter_not (Icc 1 Y) (fun m => m ≤ u)]
        congr 1
        · refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; dsimp [g]; rw [Ó, map_mul]; ring
        · unfold ć; congr 1; ext m; simp only [Ω, not_le]
      rw [i]
      have î : ‖∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ ≤ B2 := by
        calc _ ≤ ∑ m ∈ Fc, ‖(ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ := ς _ _
          _ ≤ ∑ _m ∈ Fc, (log u * (2 * √Q * log (2 * Q))) := Ξ fun m b => by
            rw [Ã, Ã]
            have ö : ‖(ó u u m : ℂ)‖ ≤ log u := by
              rw [É, norm_eq_abs]
              exact (Ħ u u m).trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 b).1).1) (by exact_mod_cast (Ω.1 b).2))
            have w : ‖∑ n ∈ Icc 1 (Y / m), g n‖ ≤ 2 * √Q * log (2 * Q) := (a0 s c (Y / m)).trans v
            exact (σ (σ ö (Ν χ _) (Ο _) (ω u)) w (Ο _) (by have := ω u; positivity)).trans_eq (by ring)
          _ ≤ B2 := by
            simp only [sum_const, ê]
            exact (ν a (by have := ω u; positivity)).trans_eq (by dsimp [B2]; ring)
      exact (ä _ _).trans (add_le_add î (ã (f := fun y => ‖ć u u y q χ‖) hY))
    have ø : ‖Ĭ u u Y g‖ ≤ Ć u u X q χ :=
      ã (f := fun y => ‖Ĭ u u y g‖) hY
    have ü : ‖Ź u Y g‖ ≤ B4 := by
      unfold Ź Ċ
      calc _ ≤ ∑ n ∈ Icc 1 Y, ‖(Đ u n : ℂ) * g n‖ := ς _ _
        _ = ∑ n ∈ Fc, ‖(Λ n : ℂ) * g n‖ := by
          rw [ç]; refine Θ rfl fun n _ => ?_
          change ‖((if n ≤ u then Λ n else 0 : ℝ) : ℂ) * _‖ = _; by_cases h : n ≤ u <;> simp [h]
        _ ≤ ∑ _n ∈ Fc, log ((u + 1 : ℕ) : ℝ) := Ξ fun n hn => by
          rw [Ã, É, norm_eq_abs, ψ Ζ]
          have d : Λ n ≤ log ((u + 1 : ℕ) : ℝ) :=
            Η.trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 hn).1).1) (by exact_mod_cast Nat.le_succ_of_le (Ω.1 hn).2))
          exact (σ d (Ν χ _) (Ο _) (ω _)).trans (by simp)
        _ ≤ B4 := by simp only [sum_const, ê]; exact ν a (ω _)
    rw [z]
    have := ä (ľ u Y g - Ł u u Y g + Ĭ u u Y g) (Ź u Y g)
    have := ä (ľ u Y g - Ł u u Y g) (Ĭ u u Y g)
    have := norm_sub_le (ľ u Y g) (Ł u u Y g)
    linarith
  have ò := aw Q (fun _ _ => B1 + B2 + B4) (B1 + B2 + B4) ô (fun _ _ _ _ => le_refl _)
  have e : Icc 2 Q ⊆ Icc 1 Q := fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩
  have t : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ ≤ ķ u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖ć u u y q χ‖) (υ.2 (Nat.succ_pos X))))
  have j : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ ≤ ń u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖Ĭ u u y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X))))
  have ï : Ĩ X Q ≤
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, (B1 + B2 + B4)) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ) := by
    unfold Ĩ
    calc _ ≤ ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ((B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ) :=
          Ξ fun q hq => κ (Ξ fun χ hchi => í q hq χ hchi) (by positivity)
      _ = _ := by simp only [È, mul_add]
  have þ := t.trans (Š u X Q hu hX hQ)
  have û := j.trans (Ť u X Q hu hX hQ)
  have ÿ : (Q : ℝ) ^ 2 * (B1 + B2 + B4) =
      4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) +
      2 * (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) +
      (u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ) := by dsimp [B1, B2, B4]; ring
  linarith

set_option maxHeartbeats 800000 in
lemma Ū (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (400000 * log ((X : ℝ) * Q) ^ 3) *
        ((X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2) := by
  let L : ℝ := log ((X : ℝ) * Q)
  let S : ℝ := (X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2
  have Ā : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have o : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have a : (0 : ℝ) < X := by linarith
  have j : (0 : ℝ) < Q := by linarith
  have i : 0 ≤ S := by dsimp [S]; positivity
  have ö : (1 / 2 : ℝ) ≤ L := by
    have ú : (1 / 2 : ℝ) ≤ log 2 := by have := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    exact ú.trans (Γ (by norm_num) (by nlinarith))
  have m : 0 ≤ L := by linarith
  have k : log X ≤ L := Γ a (by nlinarith)
  have p : log (2 * Q) ≤ L := Γ (by positivity) (by nlinarith)
  have e : log ((X + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have ù : log 2 ≤ L := Γ (by norm_num) (by nlinarith)
    calc log ((X + 1 : ℕ) : ℝ) ≤ log (2 * X) := Γ (by positivity) (by push_cast; linarith)
      _ = log 2 + log X := Þ (by norm_num) a.ne'
      _ ≤ 2 * L := by linarith
  have d : √X = (X : ℝ) ^ (1 / 2 : ℝ) := ß X
  have t : (X : ℝ) ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity, show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have b : √X * (Q : ℝ) ^ 2 ≤ S := by rw [d]; dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity]
  have c : (X : ℝ) ^ (5 / 6 : ℝ) * Q ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have ì : L ^ 2 ≤ 2 * L ^ 3 := by nlinarith [Ρ L]
  by_cases ă : X ≤ Q ^ 2
  · have ę : (X : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast ă
    have s := ğ X 1 X Q (fun _ => 1) (fun n => (Λ n : ℂ)) hX hQ
    rw [û, û] at s
    have ø : ą (fun _ => (1 : ℂ)) 1 = 1 := by simp [ą]
    have ó : ą (fun n => (Λ n : ℂ)) X ≤ X * log X ^ 2 := by
      calc ∑ n ∈ Icc 1 X, ‖(Λ n : ℂ)‖ ^ 2 ≤ ∑ _n ∈ Icc 1 X, log X ^ 2 := Ξ fun n hn => by
            have ú : ‖(Λ n : ℂ)‖ ≤ log X := by
              rw [É, norm_eq_abs, ψ Ζ]
              exact Η.trans (Γ (by exact_mod_cast (Ψ.1 hn).1) (by exact_mod_cast (Ψ.1 hn).2))
            nlinarith [Ο (Λ n : ℂ)]
        _ = _ := by simp
    have Č : ∑ q' ∈ Icc 1 Q, ((q' : ℝ) / q'.totient) * ∑ χ ∈ ë q',
        Ė (fun _ => 1) (fun n => (Λ n : ℂ)) 1 X X χ = bc X Q :=
      Θ rfl fun q' _ => congrArg _ (Θ rfl fun χ _ =>
        sup'_congr (H := by simp) rfl fun Y hY => congrArg norm (by
          have Ě := Õ (υ.1 hY)
          simp only [ð, ř, one_mul, Icc_self, sum_singleton]
          rw [← ç]; congr 1; ext n; simp only [Ω, Ψ]; omega))
    rw [Č, ø, Nat.cast_one, mul_one] at s
    have ú : √(36 * (1 + (Q : ℝ) ^ 2)) ≤ 9 * Q := sqrt_le_iff.2 ⟨by positivity, by nlinarith [Ρ ((Q : ℝ) - 1)]⟩
    have ù : √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 9 * Q * √X * log X := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ 36 * (2 * (Q : ℝ) ^ 2) * ((X : ℝ) * log X ^ 2) := σ (by linarith) ó (by unfold ą; positivity) (by positivity)
        _ ≤ 81 * (Q : ℝ) ^ 2 * X * log X ^ 2 := by nlinarith [τ (Ρ (Q : ℝ)) (τ a.le (Ρ (log X)))]
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, à a.le]; ring
    have Ĉ : 16 + 4 * log ((X : ℝ) + 1) ≤ 40 * L := by have : log ((X : ℝ) + 1) ≤ 2 * L := (by simpa [Nat.cast_add, Nat.cast_one] using e); linarith
    have ü : √(36 * (1 + (Q : ℝ) ^ 2)) * √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 81 * S * L := by
      calc _ ≤ (9 * Q) * (9 * Q * √X * log X) := σ ú ù (Τ _) (by positivity)
        _ = 81 * (√X * (Q : ℝ) ^ 2) * log X := by ring
        _ ≤ _ := by nlinarith [σ b k (ω X) i]
    have ď : Ĩ X Q ≤ bc X Q :=
      Φ (fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩)
        (fun q _ _ => τ (by positivity) (Æ fun χ _ =>
          (Ο _).trans (ã (f := fun y => ‖ř y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X)))))
    calc Ĩ X Q ≤ (40 * L) * (81 * S * L) := ď.trans (s.trans (σ Ĉ ü (by positivity) (by positivity)))
      _ = 3240 * S * L ^ 2 := by ring
      _ ≤ 3240 * S * (2 * L ^ 3) := κ ì (by positivity)
      _ ≤ _ := by nlinarith [τ i (å m 3)]
  have g : ∀ r : ℝ, 1 ≤ r → r ≤ X →
      r * (Q : ℝ) ^ 2 * √Q ≤ S → (X : ℝ) * Q / √r ≤ 2 * S → r * √X * Q ≤ S →
      Ĩ X Q ≤ (400000 * L ^ 3) * S := by
    intro r ô Ċ ċ Ď ĉ
    let u : ℕ := Nat.ceil r
    have ā : 0 < r := by linarith only [ô]
    have w : r ≤ u := Nat.le_ceil r
    have ï : (u : ℝ) ≤ 2 * r := by have := Nat.ceil_lt_add_one ā.le; linarith only [this, ô]
    have Ē : 1 ≤ u := Ô.2 fun h => by have : (u : ℝ) = 0 := (by simp [h]); linarith only [this, ô, w]
    have ÿ : u ≤ X := Nat.ceil_le.2 Ċ
    have Ă : (u : ℝ) * (Q : ℝ) ^ 2 * √Q ≤ 2 * S :=
      (ν (ν ï (Ρ _)) (Τ _)).trans (by linarith only [ċ])
    have č : (X : ℝ) * Q / √u ≤ 2 * S :=
      (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 ā) (Υ w)).trans Ď
    have Ę : (u : ℝ) * √X * Q ≤ 2 * S :=
      (ν (ν ï (Τ _)) j.le).trans (by linarith only [ĉ])
    have ñ := Ŵ u X Q Ē hX hQ
    dsimp [ħ, Ġ] at ñ
    have ý : log u ≤ L := (Γ (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast ÿ)).trans k
    have z : log ((u + 1 : ℕ) : ℝ) ≤ 2 * L := (Γ (by positivity) (by exact_mod_cast Nat.add_le_add_right ÿ 1)).trans e
    have õ : (u : ℝ) * (Q : ℝ) ^ 2 ≤ 2 * S :=
      le_trans (by simpa using κ (by simpa using Υ o : (1 : ℝ) ≤ √Q) (by positivity : (0 : ℝ) ≤ (u : ℝ) * (Q : ℝ) ^ 2)) Ă
    have v : S * L ^ 2 ≤ 2 * (S * L ^ 3) := by have := κ ì i; linarith only [this]
    have þ : S * L ≤ 4 * (S * L ^ 3) := by have := κ (show L ≤ 4 * L ^ 3 by nlinarith only [ö, Ρ L]) i; linarith only [this]
    have ù : (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) ≤ 8 * (S * L ^ 3) := by
      have ć : log (2 * Q) * log ((X + 1 : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
        have := σ p e (ω (X + 1)) m; linarith only [this, show L * (2 * L) = 2 * L ^ 2 by ring]
      have î := σ Ă ć (τ (Ý (by linarith only [o])) (ω (X + 1))) (by positivity)
      linarith only [î, show (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) = ((u : ℝ) * (Q : ℝ) ^ 2 * √Q) * (log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) by ring, v]
    have ē : (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) ≤ 4 * (S * L ^ 3) := by
      have ć : log u * log (2 * Q) ≤ L ^ 2 := by simpa [sq] using σ ý p (Ý (by linarith only [o])) m
      have î := σ Ă ć (τ (ω u) (Ý (by linarith only [o]))) (by positivity)
      linarith only [î, show (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) = (u : ℝ) * (Q : ℝ) ^ 2 * √Q * (log u * log (2 * Q)) by ring, v]
    have Đ : log X ^ 3 ≤ L ^ 3 := Α (ω X) k 3
    have ė : (u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ) ≤ 16 * (S * L ^ 3) := by
      have î := σ õ z (ω (u + 1)) (by positivity); linarith only [î, þ]
    have ø := σ Đ (show 2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, Ę, b]) (by positivity) (å m 3)
    have ó := σ Đ (show 2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, b]) (by positivity) (å m 3)
    linarith only [ñ, ù, ē, ė, ø, ó, show 0 ≤ S * L ^ 3 by positivity]
  have ò : (Q : ℝ) ^ 2 ≤ X := by exact_mod_cast (show Q ^ 2 ≤ X by omega)
  by_cases Ą : Q ^ 3 ≤ X
  · have Ć : (Q : ℝ) ^ 3 ≤ X := by exact_mod_cast Ą
    let r : ℝ := (X : ℝ) ^ (1 / 3 : ℝ)
    have đ : (Q : ℝ) ≤ r := by
      have : (Q : ℝ) ^ (3 : ℝ) ≤ X := by simpa [rpow_natCast] using Ć
      calc (Q : ℝ) = ((Q : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← á j.le]; norm_num
        _ ≤ r := rpow_le_rpow (by positivity) this (by norm_num)
    refine g r (one_le_rpow (by linarith only [Ā]) (by norm_num))
      ((rpow_le_rpow_of_exponent_le (by linarith only [Ā]) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one X)) ?_ ?_ ?_
    · calc r * (Q : ℝ) ^ 2 * √Q ≤ r * (Q : ℝ) ^ 2 * √r := κ (Υ đ) (by positivity)
        _ = (r * √r) * (Q : ℝ) ^ 2 := by ring
        _ = √X * (Q : ℝ) ^ 2 := by rw [d, ß]; dsimp [r]; rw [← á a.le, ← rpow_add a]; norm_num
        _ ≤ S := b
    · calc (X : ℝ) * Q / √r = ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 6 : ℝ)) * Q := by
            rw [ß]; dsimp [r]; rw [← á a.le, rpow_one]; norm_num; ring
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [← rpow_sub a]; norm_num
        _ ≤ 2 * S := by linarith only [c, i]
    · calc r * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [d]; dsimp [r]; rw [← rpow_add a]; norm_num
        _ ≤ S := c
  · have í : (X : ℝ) ≤ (Q : ℝ) ^ (3 : ℝ) := by simpa [rpow_natCast] using (show (X : ℝ) ≤ (Q : ℝ) ^ 3 by exact_mod_cast (show X ≤ Q ^ 3 by omega))
    have ĕ : (X : ℝ) ^ (1 / 6 : ℝ) ≤ √Q := by
      rw [ß]; exact (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    have Ĕ : (X : ℝ) ^ (2 / 3 : ℝ) ≤ (Q : ℝ) ^ 2 :=
      (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    refine g ((X : ℝ) / (Q : ℝ) ^ 2) ((one_le_div (by positivity)).2 ò) (div_le_self a.le (by nlinarith only [o])) ?_ ?_ ?_
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * (Q : ℝ) ^ 2 * √Q = (X : ℝ) * √Q := by field_simp
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) * √Q := by rw [← rpow_add a]; norm_num
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * √Q * √Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [mul_assoc, é j.le]
        _ ≤ S := c
    · calc (X : ℝ) * Q / √((X : ℝ) / (Q : ℝ) ^ 2) = (X : ℝ) * Q / (√X / Q) := by rw [sqrt_div a.le, sqrt_sq j.le]
        _ = √X * (Q : ℝ) ^ 2 := by have : √X ≠ 0 := (sqrt_pos.2 a).ne'; field_simp; rw [à a.le]
        _ ≤ 2 * S := by linarith only [b, i]
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ) / Q := by
            rw [d, ← rpow_add a, show (5 / 6 + 2 / 3 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one a.ne']; field_simp
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * (Q : ℝ) ^ 2 / Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by field_simp
        _ ≤ S := c
end
end V

open scoped Classical in
theorem OMA_LS8_H2.sol :
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2) := by
  refine ⟨400000, by norm_num, fun x k hx hk => ?_⟩
  refine le_trans ?_ (V.Ū x k hx hk)
  dsimp only
  have h1 : ∀ χ : DirichletCharacter ℂ 1, χ = 1 := fun χ => by ext a; simp [Subsingleton.elim a 1]
  rw [← Finset.insert_Icc_succ_left_eq_Icc hk, Finset.sum_insert (by simp)]
  unfold V.Ĩ
  change _ + ∑ d ∈ Finset.Icc 2 k, _ ≤ _
  refine (add_le_add ?_ (Finset.sum_le_sum fun d _ => ?_)).trans (by rw [zero_add])
  · exact le_of_eq (mul_eq_zero_of_right _ (div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun χ hχ => absurd (h1 χ) (by simp only [Finset.mem_erase] at hχ; exact hχ.1)))))
  · rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun χ hχ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_of_mem_erase hχ)).2⟩)
      fun χ _ _ => (norm_nonneg _).trans (Finset.le_sup' (f := fun y => ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖) (Finset.mem_range.2 (Nat.succ_pos x)))) (by positivity)

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1_H2_R1.H2 :=
  OMA_LS8_H2.sol
