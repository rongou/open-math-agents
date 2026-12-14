import OMAReductions.R_mo_130089_R1
import Mathlib

/-!
# Proof of `mo-130089.R1.H1`

We prove that for any number field `K`, prime `p` not dividing `NumberField.discr K`, and `r : ℕ`,
the number of subrings `S` of `NumberField.RingOfIntegers K` of index `p ^ r` such that either
`p ^ 2 • x ∈ S` for all `x` or the additive quotient is 2-generated is at most the corresponding
count in `Fin (Module.finrank ℚ K) → ℤ`.

The proof reduces to the finite quotient rings modulo `p ^ r`, uses non-degeneracy of the trace
form modulo `p` to decompose the mod-`p` reduction into finite fields, constructs an explicit
block-preserving injection from mod-`p` subrings into partitions of `Fin n`, and proves the
fiberwise inequality both in the `p ^ 2`-exponent regime (via Pascal induction on Grassmannians)
and in the 2-generated regime (via idempotent lifting and rank-`≤ 4` block classification).
-/

namespace Mo130089H1

open Classical

section Toolkit

/-- Newton step for lifting idempotents modulo powers of `p`. -/
private def idemStep {R : Type*} [CommRing R] (x : R) : R :=
  3 * x ^ 2 - 2 * x ^ 3

private lemma idemStep_mem {R : Type*} [CommRing R] (S : Subring R) {x : R} (hx : x ∈ S) :
    idemStep x ∈ S := by
  unfold idemStep
  exact S.sub_mem (S.mul_mem (natCast_mem S 3) (S.pow_mem hx 2))
    (S.mul_mem (natCast_mem S 2) (S.pow_mem hx 3))

private lemma idemStep_sub_self {R : Type*} [CommRing R] (x : R) :
    idemStep x - x = -(x ^ 2 - x) * (2 * x - 1) := by
  unfold idemStep; ring

private lemma idemStep_sq_sub {R : Type*} [CommRing R] (x : R) :
    (idemStep x) ^ 2 - idemStep x = (x ^ 2 - x) ^ 2 * (4 * x ^ 2 - 4 * x - 3) := by
  unfold idemStep; ring

private lemma idemStep_iterate_mem {R : Type*} [CommRing R] (S : Subring R) {x : R}
    (hx : x ∈ S) (k : ℕ) : (idemStep^[k]) x ∈ S := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact idemStep_mem S ih

private lemma idemStep_iterate_dvd {R : Type*} [CommRing R] (p : ℕ) (x : R)
    (hx : (p : R) ∣ x ^ 2 - x) (k : ℕ) :
    (p : R) ^ (2 ^ k) ∣ ((idemStep^[k]) x) ^ 2 - (idemStep^[k]) x ∧
      (p : R) ∣ (idemStep^[k]) x - x := by
  induction k with
  | zero =>
    simpa using hx
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · rw [idemStep_sq_sub, pow_succ, pow_mul]
      have hsq : ((p : R) ^ 2 ^ k) ^ 2 ∣ (((idemStep^[k]) x) ^ 2 - (idemStep^[k]) x) ^ 2 :=
        pow_dvd_pow_of_dvd h1 2
      exact dvd_mul_of_dvd_left hsq _
    · have hstep : (p : R) ∣ idemStep ((idemStep^[k]) x) - (idemStep^[k]) x := by
        rw [idemStep_sub_self]
        have hp1 : (p : R) ∣ ((idemStep^[k]) x) ^ 2 - (idemStep^[k]) x :=
          dvd_trans (dvd_pow_self (p : R) (by positivity)) h1
        exact dvd_mul_of_dvd_left (dvd_neg.mpr hp1) _
      have hadd := dvd_add hstep h2
      simpa [sub_add_sub_cancel] using hadd

/-- Lifting an idempotent modulo `p` inside any subring `S` of a commutative ring killed by `p^r`. -/
private lemma idempotent_lift_in_subring {R : Type*} [CommRing R] (p r : ℕ)
    (hpr : (p : R) ^ r = 0) (S : Subring R) {x : R} (hx : x ∈ S) (hmod : (p : R) ∣ x ^ 2 - x) :
    ∃ e : R, e ∈ S ∧ e ^ 2 = e ∧ (p : R) ∣ e - x := by
  refine ⟨(idemStep^[r]) x, idemStep_iterate_mem S hx r, ?_, (idemStep_iterate_dvd p x hmod r).2⟩
  have h1 := (idemStep_iterate_dvd p x hmod r).1
  have hle : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  have hzero : (p : R) ^ (2 ^ r) = 0 := by
    rw [← Nat.add_sub_of_le hle, pow_add, hpr, zero_mul]
  rw [hzero, zero_dvd_iff, sub_eq_zero] at h1
  exact h1

/-- Two idempotents in a ring killed by `p^r` that agree modulo `p` are equal. -/
private lemma idempotent_unique {R : Type*} [CommRing R] (p r : ℕ)
    (hpr : (p : R) ^ r = 0) {u v : R} (hu : u ^ 2 = u) (hv : v ^ 2 = v)
    (huv : (p : R) ∣ u - v) : u = v := by
  have hcube : (u - v) ^ 3 = u - v := by
    calc (u - v) ^ 3
        = u * u ^ 2 - 3 * u ^ 2 * v + 3 * u * v ^ 2 - v * v ^ 2 := by ring
      _ = u * u - 3 * u * v + 3 * u * v - v * v := by rw [hu, hv]
      _ = u ^ 2 - v ^ 2 := by ring
      _ = u - v := by rw [hu, hv]
  have hpow : ∀ k : ℕ, (u - v) ^ (3 ^ k) = u - v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, hcube]
  have hdvd : (p : R) ^ (3 ^ r) ∣ (u - v) ^ (3 ^ r) := pow_dvd_pow_of_dvd huv (3 ^ r)
  rw [hpow r] at hdvd
  have hle : r ≤ 3 ^ r := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) r)
  have hzero : (p : R) ^ (3 ^ r) = 0 := by
    rw [← Nat.add_sub_of_le hle, pow_add, hpr, zero_mul]
  rw [hzero, zero_dvd_iff, sub_eq_zero] at hdvd
  exact hdvd

/-- Raising a congruence modulo `p^k` (`k ≥ 1`) to the `p`-th power improves it to `p^(k+1)`. -/
private lemma pow_prime_dvd_sub {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {a b : R} {k : ℕ} (hk : 1 ≤ k) (h : (p : R) ^ k ∣ a - b) :
    (p : R) ^ (k + 1) ∣ a ^ p - b ^ p := by
  rcases h with ⟨z, hz⟩
  have ha : a = (p : R) ^ k * z + b := by
    rw [← hz]; ring
  rw [ha, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
    add_sub_cancel_right]
  have hp_pos : 0 < p := hp.pos
  have hrange : Finset.range p = Finset.range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp_pos]
  rw [hrange, Finset.sum_range_succ]
  apply dvd_add
  · refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hi_pos : 0 < i + 1 := Nat.succ_pos i
    have hi_lt : i + 1 < p := by omega
    have hch : p ∣ Nat.choose p (i + 1) := hp.dvd_choose_self hi_pos.ne' hi_lt
    rcases hch with ⟨m, hm⟩
    have hpow_dvd : (p : R) ^ k ∣ ((p : R) ^ k * z) ^ (i + 1) := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) (Nat.le_mul_of_pos_right k hi_pos)) _
    have hchR : (p : R) ∣ (Nat.choose p (i + 1) : R) := by
      refine ⟨(m : R), ?_⟩
      rw [← Nat.cast_mul, ← hm]
    have hmul := mul_dvd_mul hpow_dvd hchR
    rw [← pow_succ] at hmul
    calc (p : R) ^ (k + 1)
        ∣ ((p : R) ^ k * z) ^ (i + 1) * (Nat.choose p (i + 1) : R) := hmul
      _ ∣ (((p : R) ^ k * z) ^ (i + 1) * (Nat.choose p (i + 1) : R)) * b ^ (p - (i + 1)) :=
          dvd_mul_right _ _
      _ = ((p : R) ^ k * z) ^ (i + 1) * b ^ (p - (i + 1)) * (Nat.choose p (i + 1) : R) := by
          ring
  · have hkp : k + 1 ≤ k * p := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    rw [hsub, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
      mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) hkp) _

/-- Trace of a nilpotent endomorphism over a field is zero (in any characteristic). -/
private lemma nilpotent_trace_eq_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (f : Module.End F V) {k : ℕ} (hf : f ^ k = 0) :
    LinearMap.trace F V f = 0 := by
  suffices ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module F W] [Module.Finite F W],
      Module.finrank F W = n → ∀ (g : Module.End F W), g ^ k = 0 →
      LinearMap.trace F W g = 0 by
    exact this (Module.finrank F V) V rfl f hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ hdim g hg
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hker_ne_top : LinearMap.ker g ≠ ⊤ := by
        intro htop
        apply hg0
        ext x
        have : x ∈ LinearMap.ker g := by rw [htop]; trivial
        simpa using this
      have hker_ne_bot : LinearMap.ker g ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective g := LinearMap.ker_eq_bot.mp hbot
        have hinjk : Function.Injective (g ^ k) := by
          clear hg hf ih
          induction k with
          | zero => exact Function.injective_id
          | succ m ihm =>
            rw [pow_succ']
            exact hinj.comp ihm
        apply hg0
        ext x
        have hx0 : (g ^ k) x = (g ^ k) 0 := by simp [hg]
        have hx : x = 0 := hinjk hx0
        simp [hx]
      let K := LinearMap.ker g
      have hK_pos : 0 < Module.finrank F K := by
        by_contra h0
        have h0' : Module.finrank F K = 0 := by omega
        have : Subsingleton K := Module.finrank_zero_iff.mp h0'
        apply hker_ne_bot
        rw [Submodule.eq_bot_iff]
        intro x hx
        have : (⟨x, hx⟩ : K) = 0 := Subsingleton.elim _ _
        exact congrArg Subtype.val this
      have hQ_lt : Module.finrank F (W ⧸ K) < n := by
        have hrk := Submodule.finrank_quotient_add_finrank K
        omega
      -- Choose a complementary subspace `C` to `K` in `W` so `W ≃ₗ[F] K × C`.
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
      let e : (K × C) ≃ₗ[F] W := Submodule.prodEquivOfIsCompl K C hC
      let g' : Module.End F (K × C) := e.symm.conj g
      have htr : LinearMap.trace F W g = LinearMap.trace F (K × C) g' := by
        exact (LinearMap.trace_conj' g e.symm).symm
      -- Compute trace on `K × C` using bases of `K` and `C`.
      let bK := Module.finBasis F K
      let bC := Module.finBasis F C
      let bKC : Module.Basis (Fin (Module.finrank F K) ⊕ Fin (Module.finrank F C)) F (K × C) :=
        bK.prod bC
      rw [htr, LinearMap.trace_eq_matrix_trace F bKC g']
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Fintype.sum_sum_type]
      have he_apply : ∀ p : K × C, e p = (p.1 : W) + (p.2 : W) := fun _ => rfl
      have hg'K : ∀ x : K, g' (x, 0) = 0 := by
        intro x
        simp only [g', LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_symm]
        rw [he_apply]
        simp only [ZeroMemClass.coe_zero, add_zero, LinearMap.mem_ker.mp x.2, map_zero]
      -- First sum over `K`: `g` is `0` on `K`!
      have hsumK : ∑ i : Fin (Module.finrank F K),
          LinearMap.toMatrix bKC bKC g' (Sum.inl i) (Sum.inl i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [LinearMap.toMatrix_apply]
        have hbi : bKC (Sum.inl i) = (bK i, 0) := by simp [bKC, Module.Basis.prod_apply]
        rw [hbi, hg'K, map_zero, Finsupp.zero_apply]
      -- Second sum over `C`: equals trace of the induced nilpotent endomorphism on `C`!
      let pC : (K × C) →ₗ[F] C := LinearMap.snd F K C
      let iC : C →ₗ[F] (K × C) := LinearMap.inr F K C
      let gC : Module.End F C := pC.comp (g'.comp iC)
      have hsumC : ∑ j : Fin (Module.finrank F C),
          LinearMap.toMatrix bKC bKC g' (Sum.inr j) (Sum.inr j) =
          LinearMap.trace F C gC := by
        rw [LinearMap.trace_eq_matrix_trace F bC gC]
        simp only [Matrix.trace, Matrix.diag_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        have hbj : bKC (Sum.inr j) = (0, bC j) := by simp [bKC, Module.Basis.prod_apply]
        rw [hbj]
        simp [bKC, gC, pC, iC, Module.Basis.prod_repr_inr]
      -- Show `gC ^ k = 0` because `g'` maps `K × 0` to `0`!
      have hgC_pow : ∀ m : ℕ, ∀ y : C, (gC ^ m) y = ((g' ^ m) (0, y)).2 := by
        intro m
        induction m with
        | zero => intro y; rfl
        | succ m ihm =>
          intro y
          rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply]
          have hdecomp : (g' ^ m) (0, y) = (((g' ^ m) (0, y)).1, 0) + (0, ((g' ^ m) (0, y)).2) := by
            ext <;> simp
          conv_rhs => rw [hdecomp, map_add, hg'K, zero_add]
          rfl
      have hgC_nilp : gC ^ k = 0 := by
        ext y
        rw [hgC_pow k y]
        have hg'_nilp : g' ^ k = 0 := by
          have : g' ^ k = e.symm.conj (g ^ k) := by
            clear hg hf ih
            induction k with
            | zero =>
              ext ⟨x, y⟩ <;> simp [g']
            | succ m ihm =>
              rw [pow_succ, pow_succ, ihm]
              ext ⟨x, y⟩ <;> simp [g']
          rw [this, hg]; simp
        rw [hg'_nilp]; rfl
      have hdimC : Module.finrank F C = Module.finrank F (W ⧸ K) := by
        have h1 := Submodule.finrank_quotient_add_finrank K
        have h2 := Submodule.finrank_add_eq_of_isCompl hC
        omega
      rw [hsumK, zero_add, hsumC]
      exact ih (Module.finrank F C) (hdimC ▸ hQ_lt) C rfl gC hgC_nilp

/-- Corner ring `{x : A // e * x = x}` associated to an idempotent `e` in a commutative ring `A`. -/
private abbrev Corner (A : Type*) [CommRing A] (e : A) := {x : A // e * x = x}

private def cornerCommRing {A : Type*} [CommRing A] {e : A} (he : e ^ 2 = e) :
    CommRing (Corner A e) where
  add x y := ⟨x.1 + y.1, by rw [mul_add, x.2, y.2]⟩
  zero := ⟨0, mul_zero e⟩
  neg x := ⟨-x.1, by rw [mul_neg, x.2]⟩
  sub x y := ⟨x.1 - y.1, by rw [mul_sub, x.2, y.2]⟩
  mul x y := ⟨x.1 * y.1, by rw [← mul_assoc, x.2]⟩
  one := ⟨e, by simpa [sq] using he⟩
  nsmul n x := ⟨n • x.1, by rw [mul_smul_comm, x.2]⟩
  zsmul z x := ⟨z • x.1, by rw [mul_smul_comm, x.2]⟩
  natCast n := ⟨n * e, by rw [mul_left_comm, ← sq, he]⟩
  intCast z := ⟨z * e, by rw [mul_left_comm, ← sq, he]⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.1 = (n : ℤ) • a.1 + a.1
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := Subtype.ext (by
    change Int.negSucc n • a.1 = -(((n + 1 : ℕ) : ℤ) • a.1)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext a.2
  mul_one a := Subtype.ext (by change a.1 * e = a.1; rw [mul_comm, a.2])
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  natCast_zero := Subtype.ext (by change (0 : ℕ) * e = 0; simp)
  natCast_succ n := Subtype.ext (by change ((n + 1 : ℕ) : A) * e = (n : A) * e + e; simp [add_mul])
  intCast_ofNat n := Subtype.ext (by change ((n : ℤ) : A) * e = (n : A) * e; simp)
  intCast_negSucc n := Subtype.ext (by
    change (Int.negSucc n : A) * e = -(((n + 1 : ℕ) : A) * e)
    rw [Int.cast_negSucc, neg_mul])

private def cornerAlgebra {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {e : A} (he : e ^ 2 = e) :
    @Algebra R (Corner A e) _ (cornerCommRing he).toSemiring :=
  letI := cornerCommRing he
  { algebraMap :=
      { toFun := fun r => ⟨algebraMap R A r * e, by rw [mul_left_comm, ← sq, he]⟩
        map_one' := Subtype.ext (by change algebraMap R A 1 * e = e; simp)
        map_mul' := fun r s => Subtype.ext (by
          change algebraMap R A (r * s) * e = (algebraMap R A r * e) * (algebraMap R A s * e)
          rw [map_mul]
          calc algebraMap R A r * algebraMap R A s * e
              = algebraMap R A r * algebraMap R A s * e ^ 2 := by rw [he]
            _ = (algebraMap R A r * e) * (algebraMap R A s * e) := by ring)
        map_zero' := Subtype.ext (by change algebraMap R A 0 * e = 0; simp)
        map_add' := fun r s => Subtype.ext (by
          change algebraMap R A (r + s) * e = algebraMap R A r * e + algebraMap R A s * e
          simp [add_mul]) }
    smul := fun r x => ⟨r • x.1, by rw [mul_smul_comm, x.2]⟩
    commutes' := fun r x => mul_comm _ _
    smul_def' := fun r x => Subtype.ext (by
      change r • x.1 = algebraMap R A r * e * x.1
      rw [mul_assoc, x.2, Algebra.smul_def]) }

/-- A finite reduced commutative `F`-algebra decomposes via pairwise orthogonal primitive idempotents
whose corner rings are fields. -/
private lemma reduced_decomp_idempotents {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    [Finite A] [Module.Finite F A] [IsReduced A] :
    ∃ (m : ℕ) (e : Fin m → A),
      (∀ i, e i ≠ 0) ∧
      (∀ i, (e i) ^ 2 = e i) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∑ i, e i = 1) ∧
      (∀ i, ∀ x : A, e i * x = x → x ≠ 0 → ∃ y : A, e i * y = y ∧ x * y = e i) := by
  suffices ∀ n : ℕ, ∀ (B : Type _) [CommRing B] [Algebra F B] [Finite B] [Module.Finite F B]
      [IsReduced B], Module.finrank F B = n →
      ∃ (m : ℕ) (e : Fin m → B),
        (∀ i, e i ≠ 0) ∧
        (∀ i, (e i) ^ 2 = e i) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∑ i, e i = 1) ∧
        (∀ i, ∀ x : B, e i * x = x → x ≠ 0 → ∃ y : B, e i * y = y ∧ x * y = e i) by
    exact this (Module.finrank F A) A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ _ _ _ hdim
    by_cases hsub : Subsingleton B
    · refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_,
        fun i => i.elim0⟩
      exact Subsingleton.elim _ _
    · have : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hdom : ∀ a b : B, a * b = 0 → a = 0 ∨ b = 0
      · have : NoZeroDivisors B := ⟨fun {_ _} => hdom _ _⟩
        have : IsDomain B := NoZeroDivisors.to_isDomain B
        have hfld : IsField B := Finite.isField_of_domain B
        refine ⟨1, fun _ => 1, fun _ => one_ne_zero, fun _ => one_pow 2,
          fun i j hij => (hij (Subsingleton.elim i j)).elim, by simp, ?_⟩
        intro _ x _ hx
        obtain ⟨y, hy⟩ := hfld.mul_inv_cancel hx
        exact ⟨y, one_mul y, hy⟩
      · push Not at hdom
        rcases hdom with ⟨a, b, hab, ha0, hb0⟩
        let lm : Module.End F B := Algebra.lmul F B a
        let I := LinearMap.ker lm
        let J := LinearMap.range lm
        have hIJ_disj : Disjoint I J := by
          rw [Submodule.disjoint_def]
          intro x hxI hxJ
          rcases hxJ with ⟨y, rfl⟩
          have hax : a * (a * y) = 0 := hxI
          have hsq : (a * y) ^ 2 = 0 := by
            calc (a * y) ^ 2 = (a * (a * y)) * y := by ring
              _ = 0 * y := by rw [hax]
              _ = 0 := zero_mul y
          exact IsReduced.eq_zero (a * y) ⟨2, hsq⟩
        have hIJ_top : I ⊔ J = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq I J
          have h2 : I ⊓ J = ⊥ := disjoint_iff.mp hIJ_disj
          rw [h2, finrank_bot, add_zero] at h1
          have h3 : Module.finrank F J + Module.finrank F I = Module.finrank F B :=
            LinearMap.finrank_range_add_finrank_ker lm
          omega
        have h1mem : (1 : B) ∈ I ⊔ J := by rw [hIJ_top]; trivial
        rcases Submodule.mem_sup.mp h1mem with ⟨u, huI, v, hvJ, huv1⟩
        have huv0 : u * v = 0 := by
          rcases hvJ with ⟨y, rfl⟩
          have hau : a * u = 0 := huI
          calc u * (a * y) = (a * u) * y := by ring
            _ = 0 * y := by rw [hau]
            _ = 0 := zero_mul y
        have hu2 : u ^ 2 = u := by
          calc u ^ 2 = u * (u + v) - u * v := by ring
            _ = u * 1 - 0 := by rw [huv1, huv0]
            _ = u := by ring
        have hv2 : v ^ 2 = v := by
          calc v ^ 2 = v * (u + v) - u * v := by ring
            _ = v * 1 - 0 := by rw [huv1, huv0]
            _ = v := by ring
        have hu0 : u ≠ 0 := by
          intro h
          rw [h, zero_add] at huv1
          rcases hvJ with ⟨y, hy⟩
          have h1 : b = b * 1 := (mul_one b).symm
          rw [← huv1, ← hy] at h1
          have : b * (a * y) = 0 := by
            calc b * (a * y) = (a * b) * y := by ring
              _ = 0 := by rw [hab, zero_mul]
          exact hb0 (h1.trans this)
        have hv0 : v ≠ 0 := by
          intro h
          rw [h, add_zero] at huv1
          have hau : a * u = 0 := huI
          rw [huv1, mul_one] at hau
          exact ha0 hau
        -- Split `B` into `Corner B u` and `Corner B v`, both with strictly smaller finrank.
        let _ : CommRing (Corner B u) := cornerCommRing hu2
        let _ : Algebra F (Corner B u) := cornerAlgebra hu2
        let _ : CommRing (Corner B v) := cornerCommRing hv2
        let _ : Algebra F (Corner B v) := cornerAlgebra hv2
        have hcorner_red : ∀ {e : B} (he : e ^ 2 = e),
            let _ := cornerCommRing he
            IsReduced (Corner B e) := by
          intro e he
          let _ := cornerCommRing he
          have hpow : ∀ (x : Corner B e) (k : ℕ), 1 ≤ k → (x ^ k).1 = x.1 ^ k := by
            intro x k hk
            induction k with
            | zero => omega
            | succ m ihm =>
              cases m with
              | zero => simp
              | succ m =>
                rw [pow_succ x (m + 1), pow_succ x.1 (m + 1)]
                change (x ^ (m + 1)).1 * x.1 = x.1 ^ (m + 1) * x.1
                rw [ihm (by omega)]
          refine ⟨fun x ⟨k, hk⟩ => Subtype.ext ?_⟩
          cases k with
          | zero =>
            have he0 : e = 0 := congrArg Subtype.val hk
            have hx : e * x.1 = x.1 := x.2
            have h0 : e * x.1 = 0 := by
              have := congrArg (· * x.1) he0
              simpa using this
            exact hx.symm.trans h0
          | succ m =>
            have h1 : x.1 ^ (m + 1) = 0 := by
              rw [← hpow x (m + 1) (Nat.succ_pos m), hk]; rfl
            exact IsReduced.eq_zero x.1 ⟨m + 1, h1⟩
        have : IsReduced (Corner B u) := hcorner_red hu2
        have : IsReduced (Corner B v) := hcorner_red hv2
        let eSplit : B ≃ₗ[F] (Corner B u × Corner B v) :=
          { toFun := fun x =>
              (⟨u * x, by rw [← mul_assoc, ← sq, hu2]⟩,
               ⟨v * x, by rw [← mul_assoc, ← sq, hv2]⟩)
            invFun := fun p => p.1.1 + p.2.1
            map_add' := fun x y => Prod.ext (Subtype.ext (mul_add u x y)) (Subtype.ext (mul_add v x y))
            map_smul' := fun c x => Prod.ext (Subtype.ext (mul_smul_comm c u x))
              (Subtype.ext (mul_smul_comm c v x))
            left_inv := fun x => by
              change u * x + v * x = x
              rw [← add_mul, huv1, one_mul]
            right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
              apply Prod.ext <;> apply Subtype.ext
              · change u * (x + y) = x
                rw [mul_add, hx]
                have : u * y = 0 := by rw [← hy, ← mul_assoc, huv0, zero_mul]
                rw [this, add_zero]
              · change v * (x + y) = y
                rw [mul_add, hy]
                have : v * x = 0 := by rw [← hx, ← mul_assoc, mul_comm v u, huv0, zero_mul]
                rw [this, zero_add] }
        have hfinU : Module.Finite F (Corner B u) :=
          Module.Finite.of_surjective (LinearMap.fst F _ _ |>.comp eSplit.toLinearMap)
            (Prod.fst_surjective.comp eSplit.surjective)
        have hfinV : Module.Finite F (Corner B v) :=
          Module.Finite.of_surjective (LinearMap.snd F _ _ |>.comp eSplit.toLinearMap)
            (Prod.snd_surjective.comp eSplit.surjective)
        have hdimSum : Module.finrank F (Corner B u) + Module.finrank F (Corner B v) = n := by
          rw [← hdim, eSplit.finrank_eq, Module.finrank_prod]
        have hposU : 0 < Module.finrank F (Corner B u) := by
          by_contra h0
          have hzero : Module.finrank F (Corner B u) = 0 := by omega
          have hsubU : Subsingleton (Corner B u) := Module.finrank_zero_iff.mp hzero
          have : (⟨u, by simpa [sq] using hu2⟩ : Corner B u) = ⟨0, mul_zero u⟩ :=
            Subsingleton.elim _ _
          exact hu0 (congrArg Subtype.val this)
        have hposV : 0 < Module.finrank F (Corner B v) := by
          by_contra h0
          have hzero : Module.finrank F (Corner B v) = 0 := by omega
          have hsubV : Subsingleton (Corner B v) := Module.finrank_zero_iff.mp hzero
          have : (⟨v, by simpa [sq] using hv2⟩ : Corner B v) = ⟨0, mul_zero v⟩ :=
            Subsingleton.elim _ _
          exact hv0 (congrArg Subtype.val this)
        obtain ⟨m1, e1, h1ne, h1sq, h1orth, h1sum, h1fld⟩ :=
          ih (Module.finrank F (Corner B u)) (by omega) (Corner B u) rfl
        obtain ⟨m2, e2, h2ne, h2sq, h2orth, h2sum, h2fld⟩ :=
          ih (Module.finrank F (Corner B v)) (by omega) (Corner B v) rfl
        refine ⟨m1 + m2, Fin.addCases (fun i => (e1 i).1) (fun j => (e2 j).1), ?_, ?_, ?_, ?_, ?_⟩
        · intro k
          induction k using Fin.addCases with
          | left i =>
            simp only [Fin.addCases_left]
            intro hi; apply h1ne i; exact Subtype.ext hi
          | right j =>
            simp only [Fin.addCases_right]
            intro hj; apply h2ne j; exact Subtype.ext hj
        · intro k
          induction k using Fin.addCases with
          | left i =>
            simp only [Fin.addCases_left]
            have h := h1sq i
            rw [sq] at h
            have hv := congrArg Subtype.val h
            change (e1 i).1 ^ 2 = (e1 i).1
            rw [sq]; exact hv
          | right j =>
            simp only [Fin.addCases_right]
            have h := h2sq j
            rw [sq] at h
            have hv := congrArg Subtype.val h
            change (e2 j).1 ^ 2 = (e2 j).1
            rw [sq]; exact hv
        · intro k1 k2 hne
          induction k1 using Fin.addCases with
          | left i1 =>
            induction k2 using Fin.addCases with
            | left i2 =>
              simp only [Fin.addCases_left]
              have hi : i1 ≠ i2 := fun h => hne (by subst h; rfl)
              exact congrArg Subtype.val (h1orth i1 i2 hi)
            | right j2 =>
              simp only [Fin.addCases_left, Fin.addCases_right]
              calc (e1 i1).1 * (e2 j2).1 = (u * (e1 i1).1) * (v * (e2 j2).1) := by
                    rw [(e1 i1).2, (e2 j2).2]
                _ = (u * v) * ((e1 i1).1 * (e2 j2).1) := by ring
                _ = 0 := by rw [huv0, zero_mul]
          | right j1 =>
            induction k2 using Fin.addCases with
            | left i2 =>
              simp only [Fin.addCases_left, Fin.addCases_right]
              calc (e2 j1).1 * (e1 i2).1 = (v * (e2 j1).1) * (u * (e1 i2).1) := by
                    rw [(e2 j1).2, (e1 i2).2]
                _ = (u * v) * ((e2 j1).1 * (e1 i2).1) := by ring
                _ = 0 := by rw [huv0, zero_mul]
            | right j2 =>
              simp only [Fin.addCases_right]
              have hj : j1 ≠ j2 := fun h => hne (by subst h; rfl)
              exact congrArg Subtype.val (h2orth j1 j2 hj)
        · rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right]
          have hs1 : ∑ i : Fin m1, (e1 i).1 = u := by
            have h := congrArg Subtype.val h1sum
            have hval : ∀ (s : Finset (Fin m1)), (∑ i ∈ s, e1 i).1 = ∑ i ∈ s, (e1 i).1 := by
              intro s
              induction s using Finset.cons_induction with
              | empty => rfl
              | cons a s ha ihs =>
                rw [Finset.sum_cons, Finset.sum_cons]
                change (e1 a).1 + (∑ i ∈ s, e1 i).1 = (e1 a).1 + ∑ i ∈ s, (e1 i).1
                rw [ihs]
            rw [hval Finset.univ] at h
            exact h
          have hs2 : ∑ j : Fin m2, (e2 j).1 = v := by
            have h := congrArg Subtype.val h2sum
            have hval : ∀ (s : Finset (Fin m2)), (∑ j ∈ s, e2 j).1 = ∑ j ∈ s, (e2 j).1 := by
              intro s
              induction s using Finset.cons_induction with
              | empty => rfl
              | cons a s ha ihs =>
                rw [Finset.sum_cons, Finset.sum_cons]
                change (e2 a).1 + (∑ j ∈ s, e2 j).1 = (e2 a).1 + ∑ j ∈ s, (e2 j).1
                rw [ihs]
            rw [hval Finset.univ] at h
            exact h
          rw [hs1, hs2, huv1]
        · intro k
          induction k using Fin.addCases with
          | left i =>
            simp only [Fin.addCases_left]
            intro x hx hx0
            have hux : u * x = x := by
              rw [← hx, ← mul_assoc, (e1 i).2]
            obtain ⟨y, hy1, hy2⟩ := h1fld i ⟨x, hux⟩ (Subtype.ext hx) (fun h => hx0 (congrArg Subtype.val h))
            exact ⟨y.1, congrArg Subtype.val hy1, congrArg Subtype.val hy2⟩
          | right j =>
            simp only [Fin.addCases_right]
            intro x hx hx0
            have hvx : v * x = x := by
              rw [← hx, ← mul_assoc, (e2 j).2]
            obtain ⟨y, hy1, hy2⟩ := h2fld j ⟨x, hvx⟩ (Subtype.ext hx) (fun h => hx0 (congrArg Subtype.val h))
            exact ⟨y.1, congrArg Subtype.val hy1, congrArg Subtype.val hy2⟩

/-- In a finite field of characteristic `p`, any two subrings of the same cardinality are equal
(each equals `{x | x ^ q = x}`). -/
private lemma finfield_subring_eq_of_card_eq {K : Type*} [Field K] [Fintype K]
    (S₁ S₂ : Subring K) (hcard : Fintype.card S₁ = Fintype.card S₂) : S₁ = S₂ := by
  set q := Fintype.card S₁
  have hmem : ∀ (S : Subring K), Fintype.card S = q → ∀ x ∈ S, x ^ q = x := by
    intro S hS x hx
    by_cases hx0 : x = 0
    · subst hx0
      have hq : 0 < q := by rw [← hS]; exact Fintype.card_pos
      exact zero_pow hq.ne'
    · letI : Field S := Finite.isField_of_domain S |>.toField
      let u : Sˣ := Units.mk0 ⟨x, hx⟩ (fun h => hx0 (by simpa using congrArg Subtype.val h))
      have hord : u ^ (Fintype.card Sˣ) = 1 := pow_card_eq_one
      have hcu : Fintype.card Sˣ + 1 = q := by
        rw [← hS, Fintype.card_units]
        have : 1 ≤ Fintype.card S := Fintype.card_pos
        omega
      have hu1 : (⟨x, hx⟩ : S) ^ (q - 1) = 1 := by
        have h1 := congrArg (fun z : Sˣ => (z : S)) hord
        simp only [Units.val_pow_eq_pow_val, Units.val_one] at h1
        have hqsub : Fintype.card Sˣ = q - 1 := by omega
        rw [← hqsub]; exact h1
      have h2 : (⟨x, hx⟩ : S) ^ q = ⟨x, hx⟩ := by
        have hq : 1 ≤ q := by rw [← hS]; exact Fintype.card_pos
        have hpow_eq : (⟨x, hx⟩ : S) ^ q = (⟨x, hx⟩ : S) ^ (q - 1) * ⟨x, hx⟩ := by
          conv_lhs => rw [← Nat.sub_add_cancel hq]
          exact pow_succ _ _
        rw [hpow_eq, hu1, one_mul]
      simpa using congrArg Subtype.val h2
  -- Show both `S₁` and `S₂` equal the root set of `X^q - X` in `K`.
  let f : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hf_ne : f ≠ 0 := by
    intro h0
    have hq2 : 2 ≤ q := by
      rw [show q = Fintype.card S₁ from rfl]
      exact Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
    have hc := congrArg (fun P : Polynomial K => P.coeff q) h0
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ite_true, show ¬(1 = q) by omega, ite_false, sub_zero] at hc
    exact one_ne_zero hc
  have hdeg : f.natDegree ≤ q := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
    have hq1 : 1 ≤ q := by rw [show q = Fintype.card S₁ from rfl]; exact Fintype.card_pos
    exact max_le le_rfl hq1
  let rootsFin : Finset K := f.roots.toFinset
  have hroots_card : rootsFin.card ≤ q := by
    calc rootsFin.card ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ q := hdeg
  have hsub : ∀ (S : Subring K), Fintype.card S = q →
      (Finset.univ.filter (· ∈ S) : Finset K) = rootsFin := by
    intro S hS
    have hle : Finset.univ.filter (· ∈ S) ⊆ rootsFin := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
      simp [f, hmem S hS x hx.2]
    have hcard_f : (Finset.univ.filter (· ∈ S)).card = q := by
      rw [← hS, Fintype.card_subtype]
    exact Finset.eq_of_subset_of_card_le hle (hcard_f.symm ▸ hroots_card)
  have heq := (hsub S₁ rfl).trans (hsub S₂ hcard.symm).symm
  ext x
  have hx := Finset.ext_iff.mp heq x
  simpa using hx

/-- The number of ring homomorphisms between two finite fields `K₁ →+* K₂` with `|K₁| = p ^ d`
is at most `d`. -/
private lemma finfield_ringHom_card_le {p d : ℕ} [Fact p.Prime] {K₁ K₂ : Type*}
    [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁]
    [Field K₂] [Fintype K₂] [Algebra (ZMod p) K₂]
    (hcard : Fintype.card K₁ = p ^ d) :
    Nat.card (K₁ →+* K₂) ≤ d := by
  have hdim_eq : Module.finrank (ZMod p) K₁ = d := by
    have hc : Fintype.card K₁ = (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) K₁ :=
      Module.card_eq_pow_finrank (K := ZMod p) (V := K₁)
    rw [hcard, ZMod.card] at hc
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hc.symm
  rw [← hdim_eq]
  have hfin : Finite (K₁ →+* K₂) :=
    Finite.of_injective (fun f : K₁ →+* K₂ => (f : K₁ → K₂)) DFunLike.coe_injective
  letI : Fintype (K₁ →+* K₂) := Fintype.ofFinite (K₁ →+* K₂)
  rw [Nat.card_eq_fintype_card]
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := K₁ˣ)
  let P : Polynomial (ZMod p) := minpoly (ZMod p) (α : K₁)
  have hint : IsIntegral (ZMod p) (α : K₁) := Algebra.IsIntegral.isIntegral _
  have hP_ne : P ≠ 0 := minpoly.ne_zero hint
  have hP_deg : P.natDegree ≤ Module.finrank (ZMod p) K₁ := by
    have h1 := IntermediateField.adjoin.finrank hint
    have h2 : Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {(α : K₁)}).toSubmodule ≤
        Module.finrank (ZMod p) K₁ :=
      Submodule.finrank_le _
    exact h1.symm.trans_le h2
  -- Every `f : K₁ →+* K₂` is determined by `f (α : K₁)`, which is a root of `P.map (algebraMap (ZMod p) K₂)`.
  let Q : Polynomial K₂ := P.map (algebraMap (ZMod p) K₂)
  have hQ_ne : Q ≠ 0 := Polynomial.map_ne_zero hP_ne
  have hQ_deg : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
  have heval_inj : Function.Injective (fun f : K₁ →+* K₂ => f (α : K₁)) := by
    intro f g hfg
    ext x
    by_cases hx0 : x = 0
    · simp [hx0]
    · let u : K₁ˣ := Units.mk0 x hx0
      obtain ⟨k, hk⟩ := hα u
      have hxu : x = (α : K₁) ^ k := by
        have := congrArg (fun z : K₁ˣ => (z : K₁)) hk
        simpa [u] using this.symm
      dsimp only at hfg
      rw [hxu, map_zpow₀, map_zpow₀, hfg]
  have heval_root : ∀ f : K₁ →+* K₂, f (α : K₁) ∈ Q.roots.toFinset := by
    intro f
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    have hcomp : f.comp (algebraMap (ZMod p) K₁) = algebraMap (ZMod p) K₂ := by
      ext z
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
      simp
    have h1 : Polynomial.aeval (α : K₁) P = 0 := minpoly.aeval (ZMod p) (α : K₁)
    rw [Polynomial.aeval_def] at h1
    have h2 := congrArg f h1
    rw [map_zero, Polynomial.hom_eval₂, hcomp] at h2
    change Q.eval (f (α : K₁)) = 0
    rw [Polynomial.eval_map]; exact h2
  have hcard_le : Fintype.card (K₁ →+* K₂) ≤ Q.roots.toFinset.card := by
    let emb : (K₁ →+* K₂) ↪ Q.roots.toFinset :=
      ⟨fun f => ⟨f (α : K₁), heval_root f⟩, fun f g h => heval_inj (congrArg Subtype.val h)⟩
    have h1 := Fintype.card_le_of_injective emb emb.injective
    rwa [Fintype.card_coe] at h1
  calc Fintype.card (K₁ →+* K₂)
      ≤ Q.roots.toFinset.card := hcard_le
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ P.natDegree := hQ_deg
    _ ≤ Module.finrank (ZMod p) K₁ := hP_deg

end Toolkit

section ReductionToFinite

/-- Predicate appearing in `mo-130089.R1.H1` for an arbitrary ring `A`. -/
private def H1Prop {A : Type*} [Ring A] (p : ℕ) (S : Subring A) : Prop :=
  (∀ x : A, p ^ 2 • x ∈ S) ∨
    ∃ g h : A, ∀ x : A, ∃ k l : ℤ, x - k • g - l • h ∈ S

/-- If an additive subgroup has finite index `q > 0`, then `q • x` lies in it for every `x`. -/
private lemma index_nsmul_mem_of_index_eq {A : Type*} [AddCommGroup A]
    (H : AddSubgroup A) {q : ℕ} (hq : 0 < q) (hidx : H.index = q) (x : A) :
    q • x ∈ H := by
  have hcard : Nat.card (A ⧸ H) = q := by
    simpa [AddSubgroup.index] using hidx
  have hfin : Finite (A ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype (A ⧸ H) := Fintype.ofFinite (A ⧸ H)
  have hfcard : Fintype.card (A ⧸ H) = q := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hzero : q • (x : A ⧸ H) = 0 := by
    rw [← hfcard]
    exact card_nsmul_eq_zero
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hzero
  exact hzero

/-- Bijection between index-`q` subrings of `A` satisfying `H1Prop p` and index-`q` subrings of
a quotient ring `R` via a surjective ring hom `π : A →+* R` whose kernel is `{q • x | x : A}`. -/
private lemma encard_subring_eq_of_surj {A R : Type*} [CommRing A] [CommRing R]
    (p q : ℕ) (hq : 0 < q) (π : A →+* R) (hsurj : Function.Surjective π)
    (hker : ∀ x : A, π x = 0 ↔ ∃ y : A, x = q • y) :
    {S : Subring A | S.toAddSubgroup.index = q ∧ H1Prop p S}.encard =
    {T : Subring R | T.toAddSubgroup.index = q ∧ H1Prop p T}.encard := by
  -- Helper: any `S` of index `q` contains `ker π`.
  have hker_le : ∀ S : Subring A, S.toAddSubgroup.index = q →
      ∀ x : A, π x = 0 → x ∈ S := by
    intro S hS x hx
    rcases (hker x).mp hx with ⟨y, rfl⟩
    exact index_nsmul_mem_of_index_eq S.toAddSubgroup hq hS y
  -- Helper: `S.comap π` / `S.map π` index equality when `ker π ≤ S`.
  have hidx_comap : ∀ T : Subring R, (T.comap π).toAddSubgroup.index = T.toAddSubgroup.index := by
    intro T
    exact AddSubgroup.index_comap_of_surjective T.toAddSubgroup (f := π.toAddMonoidHom) hsurj
  have hcomap_map : ∀ S : Subring A, (∀ x, π x = 0 → x ∈ S) → (S.map π).comap π = S := by
    intro S hS
    ext x
    simp only [Subring.mem_comap, Subring.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hsub : x - y ∈ S := hS (x - y) (by simp [map_sub, hyx])
      have := S.add_mem hsub hy
      simpa using this
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hmap_comap : ∀ T : Subring R, (T.comap π).map π = T := by
    intro T
    ext y
    simp only [Subring.mem_map, Subring.mem_comap]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, hy, rfl⟩
  have hP_comap : ∀ T : Subring R, H1Prop p (T.comap π) ↔ H1Prop p T := by
    intro T
    unfold H1Prop
    constructor
    · rintro (h | ⟨g, h, hgh⟩)
      · left; intro y; obtain ⟨x, rfl⟩ := hsurj y
        simpa [map_nsmul] using h x
      · right; refine ⟨π g, π h, fun y => ?_⟩
        obtain ⟨x, rfl⟩ := hsurj y
        obtain ⟨k, l, hkl⟩ := hgh x
        refine ⟨k, l, ?_⟩
        simpa [map_sub, map_zsmul] using hkl
    · rintro (h | ⟨g, h, hgh⟩)
      · left; intro x
        show π (p ^ 2 • x) ∈ T
        rw [map_nsmul]; exact h (π x)
      · right
        obtain ⟨g₀, rfl⟩ := hsurj g
        obtain ⟨h₀, rfl⟩ := hsurj h
        refine ⟨g₀, h₀, fun x => ?_⟩
        obtain ⟨k, l, hkl⟩ := hgh (π x)
        refine ⟨k, l, ?_⟩
        show π (x - k • g₀ - l • h₀) ∈ T
        simpa [map_sub, map_zsmul] using hkl
  -- Build a bijection between the two sets!
  let SA := {S : Subring A | S.toAddSubgroup.index = q ∧ H1Prop p S}
  let TR := {T : Subring R | T.toAddSubgroup.index = q ∧ H1Prop p T}
  have e : SA ≃ TR :=
    { toFun := fun S => ⟨S.1.map π, by
        have hcm := hcomap_map S.1 (hker_le S.1 S.2.1)
        refine ⟨?_, ?_⟩
        · rw [← hidx_comap (S.1.map π), hcm]; exact S.2.1
        · rw [← hP_comap (S.1.map π), hcm]; exact S.2.2⟩
      invFun := fun T => ⟨T.1.comap π, ⟨by rw [hidx_comap]; exact T.2.1,
        (hP_comap T.1).mpr T.2.2⟩⟩
      left_inv := fun S => Subtype.ext (hcomap_map S.1 (hker_le S.1 S.2.1))
      right_inv := fun T => Subtype.ext (hmap_comap T.1) }
  exact Set.encard_congr e

/-- For `q = 1`, the only subring of index `1` is `⊤`, which satisfies `H1Prop p`. -/
private lemma encard_subring_index_one {A : Type*} [Ring A] (p : ℕ) :
    {S : Subring A | S.toAddSubgroup.index = 1 ∧ H1Prop p S}.encard = 1 := by
  have hset : {S : Subring A | S.toAddSubgroup.index = 1 ∧ H1Prop p S} = {⊤} := by
    ext S
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hidx, _⟩
      have htop : S.toAddSubgroup = ⊤ := AddSubgroup.index_eq_one.mp hidx
      ext x
      simpa using (show x ∈ S.toAddSubgroup by rw [htop]; trivial)
    · rintro rfl
      refine ⟨AddSubgroup.index_eq_one.mpr rfl, Or.inl fun _ => trivial⟩
  rw [hset, Set.encard_singleton]

/-- Given a commutative ring `O` with a `ℤ`-basis `b : Module.Basis (Fin n) ℤ O` and `q ≥ 1`,
the quotient `O ⧸ Ideal.span {(q : O)}` is linearly equivalent over `ℤ` to `Fin n → ZMod q`. -/
private noncomputable def quotSpanBasisEquiv {O : Type*} [CommRing O] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ O) (q : ℕ) [NeZero q] :
    (O ⧸ Ideal.span {(q : O)}) ≃ₗ[ℤ] (Fin n → ZMod q) := by
  let φ : O →ₗ[ℤ] (Fin n → ZMod q) :=
    { toFun := fun x i => (b.repr x i : ZMod q)
      map_add' := fun x y => by
        ext i
        change (b.repr (x + y) i : ZMod q) = (b.repr x i : ZMod q) + (b.repr y i : ZMod q)
        rw [map_add, Finsupp.add_apply, Int.cast_add]
      map_smul' := fun c x => by
        ext i
        change (b.repr (c • x) i : ZMod q) = c • (b.repr x i : ZMod q)
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul] }
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm (fun i => ((v i).val : ℤ))), ?_⟩
    ext i
    change ((b.repr (b.repr.symm (Finsupp.equivFunOnFinite.symm (fun i => ((v i).val : ℤ)))) i : ℤ) : ZMod q) = v i
    rw [LinearEquiv.apply_symm_apply]
    change (((v i).val : ℤ) : ZMod q) = v i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hker : LinearMap.ker φ = (Ideal.span {(q : O)}).restrictScalars ℤ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    constructor
    · intro hx
      have hdvd : ∀ i : Fin n, (q : ℤ) ∣ b.repr x i := by
        intro i
        have hi : (b.repr x i : ZMod q) = 0 := congrFun hx i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
      choose c hc using hdvd
      refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), ?_⟩
      apply b.repr.injective
      ext i
      have hqmul : (q : O) * b.repr.symm (Finsupp.equivFunOnFinite.symm c) =
          (q : ℤ) • b.repr.symm (Finsupp.equivFunOnFinite.symm c) := by
        rw [zsmul_eq_mul, Int.cast_natCast]
      rw [hqmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
      exact hc i
    · rintro ⟨y, rfl⟩
      ext i
      change (b.repr ((q : O) * y) i : ZMod q) = 0
      have hqmul : (q : O) * y = (q : ℤ) • y := by rw [zsmul_eq_mul, Int.cast_natCast]
      rw [hqmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul]
  let e1 : (O ⧸ LinearMap.ker φ) ≃ₗ[ℤ] (Fin n → ZMod q) :=
    φ.quotKerEquivOfSurjective hsurj
  exact (Submodule.quotEquivOfEq _ _ hker).symm.trans e1

/-- Ring homomorphism `ZMod q →+* R` whenever `(q : R) = 0` and `NeZero q`. -/
private def zmodRingHomOfNatCastZero {R : Type*} [CommRing R] (q : ℕ) [NeZero q]
    (hq : (q : R) = 0) : ZMod q →+* R where
  toFun x := (x.val : R)
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : ZMod q).val = 1 % q := by simpa using (ZMod.val_natCast (n := q) 1)
    rw [h1]
    have hmod : ((1 % q : ℕ) : R) = (1 : R) := by
      have hdiv := Nat.div_add_mod 1 q
      have hcast : ((q * (1 / q) + 1 % q : ℕ) : R) = (1 : R) := by rw [hdiv]; simp
      rw [Nat.cast_add, Nat.cast_mul, hq, zero_mul, zero_add] at hcast
      exact hcast
    exact hmod
  map_add' x y := by
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (x.val + y.val) q
    have hcast : ((q * ((x.val + y.val) / q) + (x.val + y.val) % q : ℕ) : R) =
        ((x.val + y.val : ℕ) : R) := by rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, hq, zero_mul, zero_add, Nat.cast_add] at hcast
    exact hcast
  map_mul' x y := by
    rw [ZMod.val_mul]
    have hdiv := Nat.div_add_mod (x.val * y.val) q
    have hcast : ((q * ((x.val * y.val) / q) + (x.val * y.val) % q : ℕ) : R) =
        ((x.val * y.val : ℕ) : R) := by rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, hq, zero_mul, zero_add, Nat.cast_mul] at hcast
    exact hcast

/-- Canonical `ZMod q`-algebra structure on `O ⧸ Ideal.span {(q : O)}` for `[NeZero q]`. -/
private def quotSpanZModAlgebra {O : Type*} [CommRing O] (q : ℕ) [NeZero q] :
    Algebra (ZMod q) (O ⧸ Ideal.span {(q : O)}) :=
  (zmodRingHomOfNatCastZero q (R := O ⧸ Ideal.span {(q : O)}) (by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(q : O)})), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _))).toAlgebra

/-- The reduction modulo `p` of `O` with non-vanishing discriminant modulo `p` is reduced. -/
private lemma quotSpan_isReduced_of_not_dvd_discr {O : Type*} [CommRing O] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ O) {p : ℕ} [hp : Fact p.Prime]
    (hd : ¬ ((p : ℤ) ∣ Algebra.discr ℤ b)) :
    IsReduced (O ⧸ Ideal.span {(p : O)}) := by
  let E := O ⧸ Ideal.span {(p : O)}
  let π : O →+* E := Ideal.Quotient.mk (Ideal.span {(p : O)})
  let _ : Algebra (ZMod p) E := quotSpanZModAlgebra p
  have hπ_int : ∀ z : ℤ, π (z : O) = algebraMap (ZMod p) E (z : ZMod p) := by
    intro z
    rw [map_intCast, map_intCast]
  -- Build a `ZMod p`-basis `eB` of `E` from `b`.
  let eLin : E ≃ₗ[ℤ] (Fin n → ZMod p) := quotSpanBasisEquiv b p
  let eMod : E ≃ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := eLin
      invFun := eLin.symm
      left_inv := eLin.left_inv
      right_inv := eLin.right_inv
      map_add' := eLin.map_add'
      map_smul' := fun c x => by
        obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
        have hsmul : (z : ZMod p) • x = z • x := by
          rw [Algebra.smul_def, map_intCast, zsmul_eq_mul]
        change eLin ((z : ZMod p) • x) = (z : ZMod p) • eLin x
        rw [hsmul, eLin.map_smul]
        ext i; simp }
  let eB : Module.Basis (Fin n) (ZMod p) E := Module.Basis.ofEquivFun eMod
  have heB_apply : ∀ i : Fin n, eB i = π (b i) := by
    intro i
    apply eMod.injective
    ext j
    have h1 : eMod (eB i) j = if i = j then 1 else 0 := by
      simp [eB, Pi.single_apply, eq_comm]
    have h2 : eMod (π (b i)) j = if i = j then 1 else 0 := by
      change (b.repr (b i) j : ZMod p) = if i = j then 1 else 0
      rw [b.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    rw [h1, h2]
  have hrepr_mod : ∀ x : O, ∀ i : Fin n, eB.repr (π x) i = (b.repr x i : ZMod p) := by
    intro x i
    rfl
  -- Trace compatibility: `(Algebra.trace ℤ O x : ZMod p) = Algebra.trace (ZMod p) E (π x)`.
  have htrace_mod : ∀ x : O,
      (Algebra.trace ℤ O x : ZMod p) = Algebra.trace (ZMod p) E (π x) := by
    intro x
    rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace eB]
    simp only [Matrix.trace, Matrix.diag_apply, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change (b.repr (x * b i) i : ZMod p) = eB.repr (π x * eB i) i
    rw [heB_apply i, ← map_mul, hrepr_mod]
  -- Non-vanishing of the trace matrix determinant over `ZMod p`.
  let M : Matrix (Fin n) (Fin n) (ZMod p) :=
    fun i j => Algebra.trace (ZMod p) E (eB i * eB j)
  have hM_eq : M = (Int.castRingHom (ZMod p)).mapMatrix (Algebra.traceMatrix ℤ b) := by
    ext i j
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    rw [heB_apply i, heB_apply j, ← map_mul, ← htrace_mod]
    rfl
  have hdet_ne : M.det ≠ 0 := by
    rw [hM_eq, ← RingHom.map_det, ← Algebra.discr_def]
    intro h0
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  -- Conclude `IsReduced E` using `nilpotent_trace_eq_zero`.
  have : Module.Finite (ZMod p) E := Module.Finite.of_basis eB
  refine ⟨fun x ⟨k, hk⟩ => ?_⟩
  have htr0 : ∀ j : Fin n, Algebra.trace (ZMod p) E (x * eB j) = 0 := by
    intro j
    have hnilp : (Algebra.lmul (ZMod p) E (x * eB j)) ^ k = 0 := by
      rw [← map_pow, mul_pow, hk, zero_mul, map_zero]
    exact nilpotent_trace_eq_zero (Algebra.lmul (ZMod p) E (x * eB j)) hnilp
  let v : Fin n → ZMod p := fun i => eB.repr x i
  have hMv : M.mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, v]
    have hsum : ∑ i : Fin n, Algebra.trace (ZMod p) E (eB j * eB i) * eB.repr x i =
        Algebra.trace (ZMod p) E (x * eB j) := by
      have hx : x = ∑ i : Fin n, eB.repr x i • eB i := (eB.sum_repr x).symm
      conv_rhs => rw [hx, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (eB.repr x i), mul_comm (eB i) (eB j)]
    rw [hsum, htr0 j]
  have hv0 : v = 0 := by
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
    have h := congrArg (M⁻¹.mulVec) hMv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact h
  rw [← eB.sum_repr x]
  apply Finset.sum_eq_zero
  intro i _
  have : eB.repr x i = 0 := congrFun hv0 i
  simp [this]

end ReductionToFinite

section ModPAndInjection

/-- View a subring of a `ZMod p`-algebra as a `ZMod p`-submodule. -/
private def subringToZModSubmodule {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] (A : Subring E) : Submodule (ZMod p) E where
  carrier := A
  add_mem' := A.add_mem
  zero_mem' := A.zero_mem
  smul_mem' c x hx := by
    rw [← ZMod.natCast_zmod_val c, Algebra.smul_def, map_natCast]
    exact A.mul_mem (natCast_mem A c.val) hx

/-- Lifting pairwise orthogonal idempotents from `E = R / p R` to `R` (where `p^r = 0`). -/
private lemma lift_orth_idempotents {R E : Type*} [CommRing R] [CommRing E]
    {p r m : ℕ} (hpr : (p : R) ^ r = 0)
    (ρ : R →+* E) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : R, ρ x = 0 ↔ (p : R) ∣ x)
    (e : Fin m → E) (hesq : ∀ i, (e i) ^ 2 = e i)
    (heorth : ∀ i j, i ≠ j → e i * e j = 0) (hesum : ∑ i, e i = 1) :
    ∃ e' : Fin m → R,
      (∀ i, ρ (e' i) = e i) ∧
      (∀ i, (e' i) ^ 2 = e' i) ∧
      (∀ i j, i ≠ j → e' i * e' j = 0) ∧
      (∑ i, e' i = 1) := by
  have hlift : ∀ i : Fin m, ∃ u : R, u ^ 2 = u ∧ ρ u = e i := by
    intro i
    obtain ⟨x, hx⟩ := hsurj (e i)
    have hmod : (p : R) ∣ x ^ 2 - x := (hker _).mp (by simp [hx, hesq i])
    obtain ⟨u, _, hu2, hux⟩ := idempotent_lift_in_subring p r hpr ⊤ (trivial : x ∈ (⊤ : Subring R)) hmod
    refine ⟨u, hu2, ?_⟩
    have h0 : ρ (u - x) = 0 := (hker _).mpr hux
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans hx
  choose e' he'2 he'ρ using hlift
  have he'orth : ∀ i j, i ≠ j → e' i * e' j = 0 := by
    intro i j hij
    have hsq : (e' i * e' j) ^ 2 = e' i * e' j := by
      rw [mul_pow, he'2 i, he'2 j]
    have hmod : (p : R) ∣ e' i * e' j - 0 := by
      rw [sub_zero]
      exact (hker _).mp (by rw [map_mul, he'ρ i, he'ρ j, heorth i j hij])
    exact idempotent_unique p r hpr hsq (zero_pow (by norm_num)) hmod
  have he'sum : ∑ i, e' i = 1 := by
    have hsq : (∑ i, e' i) ^ 2 = ∑ i, e' i := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simpa [sq] using he'2 i
      · intro j _ hji; exact he'orth i j (Ne.symm hji)
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hmod : (p : R) ∣ (∑ i, e' i) - 1 := by
      exact (hker _).mp (by rw [map_sub, map_sum, map_one, Finset.sum_congr rfl (fun i _ => he'ρ i), hesum, sub_self])
    exact idempotent_unique p r hpr hsq (one_pow 2) hmod
  exact ⟨e', he'ρ, he'2, he'orth, he'sum⟩

/-- If an idempotent `e'` of `R` reduces mod `p` into `T.map ρ`, then `e' ∈ T`. -/
private lemma idempotent_mem_of_map_mem {R E : Type*} [CommRing R] [CommRing E]
    {p r : ℕ} (hpr : (p : R) ^ r = 0)
    (ρ : R →+* E) (hker : ∀ x : R, ρ x = 0 ↔ (p : R) ∣ x)
    (T : Subring R) {e' : R} (he'2 : e' ^ 2 = e') (hmem : ρ e' ∈ T.map ρ) :
    e' ∈ T := by
  rcases hmem with ⟨x, hxT, hxρ⟩
  have hmod : (p : R) ∣ x ^ 2 - x := (hker _).mp (by
    rw [map_sub, map_pow, hxρ, ← map_pow, he'2, sub_self])
  obtain ⟨u, huT, hu2, hux⟩ := idempotent_lift_in_subring p r hpr T hxT hmod
  have huρ : ρ u = ρ e' := by
    have h0 : ρ (u - x) = 0 := (hker _).mpr hux
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans hxρ
  have heq : e' = u := idempotent_unique p r hpr he'2 hu2 ((hker _).mp (by rw [map_sub, huρ, sub_self]))
  rwa [heq]

/-- Characterization of 2-generated additive quotients in a ring killed by `p^r`:
`R / T` is generated by at most 2 elements iff `codim_{F_p}(T.map ρ) ≤ 2`. -/
private lemma twoGen_iff_codim_le_two {R E : Type*} [CommRing R] [CommRing E]
    {p r : ℕ} [Fact p.Prime] (hpr : (p : R) ^ r = 0)
    [Algebra (ZMod p) E] [Module.Finite (ZMod p) E]
    (ρ : R →+* E) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : R, ρ x = 0 ↔ (p : R) ∣ x)
    (T : Subring R) :
    (∃ g h : R, ∀ x : R, ∃ k l : ℤ, x - k • g - l • h ∈ T) ↔
      Module.finrank (ZMod p) E -
        Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (T.map ρ)) ≤ 2 := by
  let A : Submodule (ZMod p) E := subringToZModSubmodule (T.map ρ)
  have hqdim : Module.finrank (ZMod p) (E ⧸ A) =
      Module.finrank (ZMod p) E - Module.finrank (ZMod p) A := by
    have h := Submodule.finrank_quotient_add_finrank A
    omega
  rw [← hqdim]
  constructor
  · rintro ⟨g, h, hgh⟩
    let q : E →ₗ[ZMod p] (E ⧸ A) := Submodule.mkQ A
    let S : Set (E ⧸ A) := {q (ρ g), q (ρ h)}
    have hspan : Submodule.span (ZMod p) S = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective A y
      obtain ⟨x, rfl⟩ := hsurj y₀
      obtain ⟨k, l, hkl⟩ := hgh x
      have hmemA : ρ (x - k • g - l • h) ∈ A := ⟨x - k • g - l • h, hkl, rfl⟩
      have hq0 : q (ρ (x - k • g - l • h)) = 0 := (Submodule.Quotient.mk_eq_zero A).mpr hmemA
      have hsmul : ∀ (z : ℤ) (u : R), ρ (z • u) = (z : ZMod p) • ρ u := by
        intro z u
        rw [map_zsmul, zsmul_eq_mul, Algebra.smul_def, map_intCast]
      have hlin : q (ρ x) = (k : ZMod p) • q (ρ g) + (l : ZMod p) • q (ρ h) := by
        have h1 : q (ρ x) - (k : ZMod p) • q (ρ g) - (l : ZMod p) • q (ρ h) = 0 := by
          simp only [map_sub, hsmul, map_smul] at hq0
          exact hq0
        exact sub_eq_zero.mp (by rw [← sub_sub]; exact h1)
      change q (ρ x) ∈ Submodule.span (ZMod p) S
      rw [hlin]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    let fs : Finset (E ⧸ A) := {q (ρ g), q (ρ h)}
    have hle : Module.finrank (ZMod p) (E ⧸ A) ≤ fs.card := by
      have hfin := finrank_span_le_card (R := ZMod p) (s := (fs : Set (E ⧸ A)))
      have htop : Submodule.span (ZMod p) (fs : Set (E ⧸ A)) = ⊤ := by
        simpa [fs, S] using hspan
      rw [htop, finrank_top] at hfin
      simpa using hfin
    exact hle.trans (Finset.card_le_two)
  · intro hdim
    let d := Module.finrank (ZMod p) (E ⧸ A)
    let bQ := Module.finBasis (ZMod p) (E ⧸ A)
    let v : Fin 2 → E := fun i =>
      if h : i.val < d then
        Classical.choose (Submodule.Quotient.mk_surjective A (bQ ⟨i.val, h⟩))
      else 0
    have hv_span : ∀ y : E, ∃ (a b : ZMod p), y - a • v 0 - b • v 1 ∈ A := by
      intro y
      have hy : Submodule.mkQ A y = ∑ j : Fin d, bQ.repr (Submodule.mkQ A y) j • bQ j :=
        (bQ.sum_repr (Submodule.mkQ A y)).symm
      let c0 : ZMod p := if h : 0 < d then bQ.repr (Submodule.mkQ A y) ⟨0, h⟩ else 0
      let c1 : ZMod p := if h : 1 < d then bQ.repr (Submodule.mkQ A y) ⟨1, h⟩ else 0
      refine ⟨c0, c1, ?_⟩
      rw [← Submodule.Quotient.mk_eq_zero A]
      change Submodule.mkQ A (y - c0 • v 0 - c1 • v 1) = 0
      rw [map_sub, map_sub, map_smul, map_smul, hy]
      have hv_mk : ∀ (i : Fin 2) (hi : i.val < d), Submodule.mkQ A (v i) = bQ ⟨i.val, hi⟩ := by
        intro i hi
        simp only [v, hi, dite_true]
        exact Classical.choose_spec (Submodule.Quotient.mk_surjective A (bQ ⟨i.val, hi⟩))
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hd_cases with hd0 | hd1 | hd2
      · have hsum0 : ∑ j : Fin d, bQ.repr (Submodule.mkQ A y) j • bQ j = 0 :=
          Finset.sum_eq_zero fun j _ => (Nat.not_lt_zero j.val (hd0 ▸ j.isLt)).elim
        rw [hsum0]
        simp [c0, c1, hd0]
      · have h0 : 0 < d := by omega
        have h1 : ¬ (1 < d) := by omega
        have hsum : ∑ j : Fin d, bQ.repr (Submodule.mkQ A y) j • bQ j =
            bQ.repr (Submodule.mkQ A y) ⟨0, h0⟩ • bQ ⟨0, h0⟩ := by
          rw [Finset.sum_eq_single ⟨0, h0⟩]
          · intro j _ hj; exfalso; apply hj; ext; omega
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]
        simp [c0, c1, h0, h1, hv_mk 0 h0]
      · have h0 : 0 < d := by omega
        have h1 : 1 < d := by omega
        have hsum : ∑ j : Fin d, bQ.repr (Submodule.mkQ A y) j • bQ j =
            bQ.repr (Submodule.mkQ A y) ⟨0, h0⟩ • bQ ⟨0, h0⟩ +
            bQ.repr (Submodule.mkQ A y) ⟨1, h1⟩ • bQ ⟨1, h1⟩ := by
          have huniv : (Finset.univ : Finset (Fin d)) = {⟨0, h0⟩, ⟨1, h1⟩} := by
            ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have : j.val = 0 ∨ j.val = 1 := by omega
            rcases this with hj | hj
            · left; ext; exact hj
            · right; ext; exact hj
          rw [huniv, Finset.sum_pair (by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; exact absurd hv (by decide))]
        rw [hsum]
        simp [c0, c1, h0, h1, hv_mk 0 h0, hv_mk 1 h1]
    obtain ⟨g, hg⟩ := hsurj (v 0)
    obtain ⟨h, hh⟩ := hsurj (v 1)
    refine ⟨g, h, ?_⟩
    -- Prove by induction on `k` that every `x : R` is in `T + ℤ g + ℤ h + p^k R`.
    have hstep : ∀ k : ℕ, ∀ x : R,
        ∃ (t : R) (_ : t ∈ T) (a b : ℤ) (y : R), x = t + a • g + b • h + (p : R) ^ k * y := by
      intro k
      induction k with
      | zero =>
        intro x
        exact ⟨0, T.zero_mem, 0, 0, x, by simp⟩
      | succ k ih =>
        intro x
        obtain ⟨t, ht, a, b, y, hxy⟩ := ih x
        obtain ⟨a0, b0, hab0⟩ := hv_span (ρ y)
        rcases hab0 with ⟨t0, ht0, ht0ρ⟩
        have hdiff_ker : ρ (y - (t0 + (a0.val : ℤ) • g + (b0.val : ℤ) • h)) = 0 := by
          rw [map_sub, map_add, map_add, map_zsmul, map_zsmul, ht0ρ, hg, hh]
          have hsmul0 : (a0.val : ℤ) • v 0 = a0 • v 0 := by
            rw [zsmul_eq_mul, Int.cast_natCast, Algebra.smul_def,
              ← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_zmod_val]
          have hsmul1 : (b0.val : ℤ) • v 1 = b0 • v 1 := by
            rw [zsmul_eq_mul, Int.cast_natCast, Algebra.smul_def,
              ← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_zmod_val]
          rw [hsmul0, hsmul1]
          abel
        rcases (hker _).mp hdiff_ker with ⟨y', hy'⟩
        have hy_eq : y = t0 + (a0.val : ℤ) • g + (b0.val : ℤ) • h + (p : R) * y' := by
          rw [← hy']; abel
        refine ⟨t + (p : R) ^ k * t0, T.add_mem ht (T.mul_mem (T.pow_mem (natCast_mem T p) k) ht0),
          a + ((p : ℤ) ^ k) * (a0.val : ℤ), b + ((p : ℤ) ^ k) * (b0.val : ℤ), y', ?_⟩
        rw [hxy, hy_eq, pow_succ]
        simp only [add_zsmul, mul_zsmul, zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow,
          Int.cast_natCast]
        ring
    intro x
    obtain ⟨t, ht, a, b, y, hxy⟩ := hstep r x
    rw [hpr, zero_mul, add_zero] at hxy
    refine ⟨a, b, ?_⟩
    have : x - a • g - b • h = t := by rw [hxy]; abel
    rwa [this]

/-- Key counting lemma for the mod-`p` injection: for `d > 0` dividing `f`, the number of
`x : Fin f` with `(x.val + s) % d = u` (for any `u < d`) is `f / d`. -/
private lemma card_fin_mod_eq {f d s u : ℕ} (hd : 0 < d) (hdf : d ∣ f) (hu : u < d) :
    (Finset.univ.filter (fun x : Fin f => (x.val + s) % d = u)).card = f / d := by
  rcases hdf with ⟨k, rfl⟩
  rw [Nat.mul_div_cancel_left k hd]
  -- Explicit bijection `Fin k ≃ {x : Fin (d * k) // (x.val + s) % d = u}`!
  let u' : ℕ := (u + d - s % d) % d
  have hu' : u' < d := Nat.mod_lt _ hd
  have hmod_u' : (u' + s) % d = u := by
    have hs : s % d < d := Nat.mod_lt s hd
    have h1 : (u' + s) % d = (u' + s % d) % d := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : (u' + s % d) % d = ((u + d - s % d) + s % d) % d := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  let fwd : Fin k → {x : Fin (d * k) // (x.val + s) % d = u} := fun q =>
    ⟨⟨d * q.val + u', by
        have hq : q.val + 1 ≤ k := q.isLt
        have : d * q.val + d ≤ d * k := by
          calc d * q.val + d = d * (q.val + 1) := by ring
            _ ≤ d * k := Nat.mul_le_mul_left d hq
        omega⟩,
     by
      change (d * q.val + u' + s) % d = u
      rw [add_assoc, Nat.mul_add_mod, hmod_u']⟩
  let bwd : {x : Fin (d * k) // (x.val + s) % d = u} → Fin k := fun x =>
    ⟨x.1.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (mul_comm d k ▸ x.1.isLt)⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro q1 q2 hq
      have hv : d * q1.val + u' = d * q2.val + u' := congrArg (fun z => z.1.val) hq
      ext
      have : d * q1.val = d * q2.val := by omega
      exact Nat.eq_of_mul_eq_mul_left hd this
    · rintro ⟨x, hx⟩
      refine ⟨bwd ⟨x, hx⟩, Subtype.ext (Fin.ext ?_)⟩
      change d * (x.val / d) + u' = x.val
      have hxmod : x.val % d = u' := by
        have h1 : (x.val % d + s % d) % d = u := by
          rw [← Nat.add_mod]; exact hx
        have h2 : (u' + s % d) % d = u := by
          rw [← Nat.mod_add_mod, add_comm, ← Nat.add_mod, add_comm]; exact hmod_u'
        have hxlt : x.val % d < d := Nat.mod_lt _ hd
        have hslt : s % d < d := Nat.mod_lt _ hd
        have hsum1 : x.val % d + s % d < 2 * d := by omega
        have hsum2 : u' + s % d < 2 * d := by omega
        by_cases hc1 : x.val % d + s % d < d
        · rw [Nat.mod_eq_of_lt hc1] at h1
          by_cases hc2 : u' + s % d < d
          · rw [Nat.mod_eq_of_lt hc2] at h2; omega
          · have : (u' + s % d) % d = u' + s % d - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [this] at h2; omega
        · have : (x.val % d + s % d) % d = x.val % d + s % d - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at h1
          by_cases hc2 : u' + s % d < d
          · rw [Nat.mod_eq_of_lt hc2] at h2; omega
          · have : (u' + s % d) % d = u' + s % d - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [this] at h2; omega
      rw [← hxmod, Nat.div_add_mod]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin, Fintype.card_subtype] at hcard
  exact hcard.symm

end ModPAndInjection

section GrassmannAndP2

/-- Elementary inequality `x^d + y^d ≤ (x + y)^d` for natural numbers when `d ≥ 1`. -/
private lemma nat_pow_add_pow_le_add_pow (x y d : ℕ) (hd : 1 ≤ d) :
    x ^ d + y ^ d ≤ (x + y) ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d =>
      have hih := ih (by omega)
      calc x ^ (d + 1 + 1) + y ^ (d + 1 + 1)
          = x ^ (d + 1) * x + y ^ (d + 1) * y := by ring
        _ ≤ x ^ (d + 1) * (x + y) + y ^ (d + 1) * (x + y) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right x y))
              (Nat.mul_le_mul_left _ (Nat.le_add_left y x))
        _ = (x ^ (d + 1) + y ^ (d + 1)) * (x + y) := by ring
        _ ≤ (x + y) ^ (d + 1) * (x + y) := Nat.mul_le_mul_right _ hih
        _ = (x + y) ^ (d + 1 + 1) := by ring

/-- Number of `a`-dimensional `F`-subspaces of `Fin m → F`. -/
private noncomputable def grassCard (F : Type*) [Field F] [Fintype F] (m a : ℕ) : ℕ :=
  Fintype.card {U : Submodule F (Fin m → F) // Module.finrank F U = a}

private lemma grassCard_zero_right (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    grassCard F m 0 = 1 := by
  unfold grassCard
  have hsub : Subsingleton {U : Submodule F (Fin m → F) // Module.finrank F U = 0} := by
    refine ⟨fun U₁ U₂ => Subtype.ext ?_⟩
    have h1 : U₁.1 = ⊥ := Submodule.finrank_eq_zero.mp U₁.2
    have h2 : U₂.1 = ⊥ := Submodule.finrank_eq_zero.mp U₂.2
    exact h1.trans h2.symm
  let _ : Unique {U : Submodule F (Fin m → F) // Module.finrank F U = 0} :=
    uniqueOfSubsingleton ⟨⊥, finrank_bot F (Fin m → F)⟩
  exact Fintype.card_unique

private lemma grassCard_eq_zero_of_lt (F : Type*) [Field F] [Fintype F] {m a : ℕ} (h : m < a) :
    grassCard F m a = 0 := by
  unfold grassCard
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun U => ?_⟩
  have hle : Module.finrank F U.1 ≤ m := by
    calc Module.finrank F U.1 ≤ Module.finrank F (Fin m → F) := Submodule.finrank_le _
      _ = m := by simp
  omega

/-- Pascal recurrence for finite-field Grassmannians:
`G(F, m + 1, a + 1) = G(F, m, a + 1) + |F|^(m - a) * G(F, m, a)`. -/
private lemma grassCard_succ_succ (F : Type*) [Field F] [Fintype F] (m a : ℕ) :
    grassCard F (m + 1) (a + 1) =
      grassCard F m (a + 1) + (Fintype.card F) ^ (m - a) * grassCard F m a := by
  by_cases ham : m < a
  · rw [grassCard_eq_zero_of_lt F (by omega), grassCard_eq_zero_of_lt F (by omega),
      grassCard_eq_zero_of_lt F ham, mul_zero, add_zero]
  · push Not at ham
    let V := Fin (m + 1) → F
    let W := Fin m → F
    let cons0 : W →ₗ[F] V :=
      { toFun := fun w => Fin.cons 0 w
        map_add' := fun w1 w2 => by
          ext i; refine Fin.cases ?_ ?_ i
          · change (0 : F) = 0 + 0; simp
          · intro j; rfl
        map_smul' := fun c w => by
          ext i; refine Fin.cases ?_ ?_ i
          · change (0 : F) = c * 0; simp
          · intro j; rfl }
    have hcons0_inj : Function.Injective cons0 := by
      intro w1 w2 h
      ext j
      have := congrFun h j.succ
      simpa [cons0] using this
    let ev0 : V →ₗ[F] F := LinearMap.proj 0
    have hfinrank_map : ∀ U' : Submodule F W,
        Module.finrank F (U'.map cons0) = Module.finrank F U' := fun U' =>
      (Submodule.equivMapOfInjective cons0 hcons0_inj U').finrank_eq.symm
    let Total := {U : Submodule F V // Module.finrank F U = a + 1}
    let P (U : Total) : Prop := ∀ v ∈ U.1, v 0 = 0
    have hsplit : Fintype.card Total =
        Fintype.card {U : Total // P U} + Fintype.card {U : Total // ¬ P U} := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl P).symm
    -- Part 1: `{U : Total // P U} ≃ {U' : Submodule F W // finrank F U' = a + 1}`.
    have hpart1 : Fintype.card {U : Total // P U} = grassCard F m (a + 1) := by
      let fwd : {U' : Submodule F W // Module.finrank F U' = a + 1} → {U : Total // P U} :=
        fun U' =>
          ⟨⟨U'.1.map cons0, by rw [hfinrank_map, U'.2]⟩,
           by
            rintro v ⟨w, _, rfl⟩; simp [cons0]⟩
      have hbij : Function.Bijective fwd := by
        refine ⟨?_, ?_⟩
        · intro U1 U2 h
          have hm : U1.1.map cons0 = U2.1.map cons0 := congrArg (fun z => z.1.1) h
          apply Subtype.ext
          ext w
          have h1 : cons0 w ∈ U1.1.map cons0 ↔ cons0 w ∈ U2.1.map cons0 := by rw [hm]
          simpa [Submodule.mem_map, hcons0_inj.eq_iff] using h1
        · rintro ⟨⟨U, hU⟩, hPU⟩
          let U' : Submodule F W := U.comap cons0
          have hmap : U'.map cons0 = U := by
            ext v
            simp only [Submodule.mem_map, U', Submodule.mem_comap]
            constructor
            · rintro ⟨w, hw, rfl⟩; exact hw
            · intro hv
              have hv0 : v 0 = 0 := hPU v hv
              refine ⟨Fin.tail v, ?_, ?_⟩
              · have heq : cons0 (Fin.tail v) = v := by
                  ext i; refine Fin.cases ?_ ?_ i
                  · simpa [cons0] using hv0.symm
                  · intro j; simp [cons0, Fin.tail]
                rwa [heq]
              · ext i; refine Fin.cases ?_ ?_ i
                · simpa [cons0] using hv0.symm
                · intro j; simp [cons0, Fin.tail]
          have hdim' : Module.finrank F U' = a + 1 := by
            rw [← hfinrank_map, hmap, hU]
          exact ⟨⟨U', hdim'⟩, Subtype.ext (Subtype.ext hmap)⟩
      exact (Fintype.card_of_bijective hbij).symm
    -- Part 2: `{U : Total // ¬ P U} ≃ Σ U' : {U' : Submodule F W // finrank F U' = a}, (W ⧸ U'.1)`.
    let Base := {U' : Submodule F W // Module.finrank F U' = a}
    have hpart2 : Fintype.card {U : Total // ¬ P U} =
        (Fintype.card F) ^ (m - a) * grassCard F m a := by
      let liftU : (Σ U' : Base, W ⧸ U'.1) → {U : Total // ¬ P U} := fun ⟨U', c⟩ =>
        let w := Quotient.out c
        let U : Submodule F V := U'.1.map cons0 ⊔ Submodule.span F {Fin.cons 1 w}
        have hnotmem : Fin.cons 1 w ∉ U'.1.map cons0 := by
          rintro ⟨z, _, hz⟩
          have h0 := congrFun hz 0
          simp [cons0] at h0
        have hdisj : Disjoint (U'.1.map cons0) (Submodule.span F {Fin.cons 1 w}) := by
          rw [Submodule.disjoint_def]
          intro x hx1 hx2
          rw [Submodule.mem_span_singleton] at hx2
          rcases hx2 with ⟨r, rfl⟩
          by_cases hr : r = 0
          · simp [hr]
          · exfalso
            apply hnotmem
            have hinv := Submodule.smul_mem _ r⁻¹ hx1
            simpa [smul_smul, inv_mul_cancel₀ hr] using hinv
        have hdimU : Module.finrank F U = a + 1 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U'.1.map cons0)
            (Submodule.span F {Fin.cons 1 w})
          have hinf : U'.1.map cons0 ⊓ Submodule.span F {Fin.cons 1 w} = ⊥ :=
            disjoint_iff.mp hdisj
          rw [hinf, finrank_bot, add_zero, hfinrank_map, U'.2] at h1
          have hspan1 : Module.finrank F (Submodule.span F {(Fin.cons (α := fun _ => F) (1 : F) w : V)}) = 1 :=
            finrank_span_singleton (fun h0 => by
              have h0' := congrFun h0 (0 : Fin (m + 1))
              simp only [Fin.cons_zero, Pi.zero_apply] at h0'
              exact one_ne_zero h0')
          rw [hspan1] at h1
          exact h1
        have hnotP : ¬ P ⟨U, hdimU⟩ := by
          intro hP
          have hmem : (Fin.cons (α := fun _ => F) (1 : F) w : V) ∈ U :=
            Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
          have := hP (Fin.cons 1 w) hmem
          simp at this
        ⟨⟨U, hdimU⟩, hnotP⟩
      have hcomap_lift : ∀ (U' : Base) (c : W ⧸ U'.1),
          (liftU ⟨U', c⟩).1.1.comap cons0 = U'.1 := by
        intro U' c
        ext z
        simp only [Submodule.mem_comap, liftU, Submodule.mem_sup, Submodule.mem_map,
          Submodule.mem_span_singleton]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨r, rfl⟩, hsum⟩
          have h0 : r = 0 := by
            have := congrFun hsum (0 : Fin (m + 1))
            change (cons0 y) 0 + r * (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c)) 0 = (cons0 z) 0 at this
            simp only [cons0, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, mul_one, zero_add] at this
            exact this
          subst h0
          simp only [zero_smul, add_zero] at hsum
          rwa [← hcons0_inj hsum]
        · intro hz
          exact ⟨cons0 z, ⟨z, hz, rfl⟩, 0, ⟨0, by simp⟩, by simp⟩
      have hbij : Function.Bijective liftU := by
        refine ⟨?_, ?_⟩
        · rintro ⟨U1, c1⟩ ⟨U2, c2⟩ heq
          have hU12 : U1 = U2 := by
            apply Subtype.ext
            have hc := congrArg (fun z : {U : Total // ¬ P U} => z.1.1.comap cons0) heq
            simpa [hcomap_lift] using hc
          subst hU12
          congr 1
          have hmem : (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c1) : V) ∈ (liftU ⟨U1, c2⟩).1.1 := by
            rw [← heq]
            exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
          rcases Submodule.mem_sup.mp hmem with ⟨v1, hv1, v2, hv2, hsum⟩
          rcases Submodule.mem_map.mp hv1 with ⟨y, hy, rfl⟩
          rcases Submodule.mem_span_singleton.mp hv2 with ⟨r, rfl⟩
          have hr1 : r = 1 := by
            have := congrFun hsum (0 : Fin (m + 1))
            change (cons0 y) 0 + r * (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c2)) 0 =
              (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c1)) 0 at this
            simp only [cons0, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, mul_one, zero_add] at this
            exact this
          subst hr1
          have hdiff : Quotient.out c1 - Quotient.out c2 = y := by
            ext j
            have hj := congrFun hsum j.succ
            change (cons0 y) j.succ + 1 * (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c2)) j.succ =
              (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c1)) j.succ at hj
            simp only [cons0, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ, one_mul] at hj
            calc Quotient.out c1 j - Quotient.out c2 j
                = (y j + Quotient.out c2 j) - Quotient.out c2 j := by rw [← hj]
              _ = y j := by ring
          have hsub : Quotient.out c1 - Quotient.out c2 ∈ U1.1 := hdiff ▸ hy
          have hqeq : Submodule.Quotient.mk (p := U1.1) (Quotient.out c1) =
              Submodule.Quotient.mk (p := U1.1) (Quotient.out c2) :=
            (Submodule.Quotient.eq U1.1).mpr hsub
          simpa using hqeq
        · rintro ⟨⟨U, hU⟩, hnotP⟩
          dsimp only [P] at hnotP
          push Not at hnotP
          rcases hnotP with ⟨v, hvU, hv0⟩
          let v1 : V := (v 0)⁻¹ • v
          have hv1U : v1 ∈ U := Submodule.smul_mem U _ hvU
          have hv1_0 : v1 0 = 1 := by change (v 0)⁻¹ * v 0 = 1; exact inv_mul_cancel₀ hv0
          have hv1_eq : v1 = (Fin.cons (α := fun _ => F) 1 (Fin.tail v1) : V) := by
            ext i; refine Fin.cases ?_ ?_ i
            · change v1 0 = 1; exact hv1_0
            · intro j; simp only [Fin.cons_succ]; rfl
          let U' : Submodule F W := U.comap cons0
          -- Compute `finrank F U' = a` via restriction of `ev0` to `U`.
          let evU : U →ₗ[F] F := ev0.comp U.subtype
          have hevU_surj : Function.Surjective evU := by
            intro r
            refine ⟨⟨r • v1, Submodule.smul_mem U r hv1U⟩, ?_⟩
            change r * v1 0 = r
            rw [hv1_0, mul_one]
          have hker_eq : Module.finrank F (LinearMap.ker evU) = Module.finrank F U' := by
            let eKer : U' ≃ₗ[F] LinearMap.ker evU :=
              { toFun := fun w => ⟨⟨cons0 w.1, w.2⟩, by change (cons0 w.1) 0 = 0; simp [cons0]⟩
                invFun := fun u => ⟨Fin.tail u.1.1, by
                  have hu0 : u.1.1 0 = 0 := u.2
                  have heq : cons0 (Fin.tail u.1.1) = u.1.1 := by
                    ext i; refine Fin.cases ?_ ?_ i
                    · simpa [cons0] using hu0.symm
                    · intro j; simp [cons0, Fin.tail]
                  show cons0 (Fin.tail u.1.1) ∈ U
                  rw [heq]; exact u.1.2⟩
                map_add' := fun w1 w2 => by
                  apply Subtype.ext; apply Subtype.ext; exact map_add cons0 w1.1 w2.1
                map_smul' := fun r w => by
                  apply Subtype.ext; apply Subtype.ext; exact map_smul cons0 r w.1
                left_inv := fun w => by ext j; simp [cons0, Fin.tail]
                right_inv := fun u => by
                  apply Subtype.ext; apply Subtype.ext; ext i
                  have hu0 : u.1.1 0 = 0 := u.2
                  refine Fin.cases ?_ ?_ i
                  · simpa [cons0] using hu0.symm
                  · intro j; simp [cons0, Fin.tail] }
            exact eKer.finrank_eq.symm
          have hdimU' : Module.finrank F U' = a := by
            have hrk := LinearMap.finrank_range_add_finrank_ker evU
            have hrg : LinearMap.range evU = ⊤ := LinearMap.range_eq_top.mpr hevU_surj
            rw [hrg, finrank_top, Module.finrank_self, hker_eq, hU] at hrk
            omega
          let c : W ⧸ U' := Submodule.Quotient.mk (Fin.tail v1)
          refine ⟨⟨⟨U', hdimU'⟩, c⟩, Subtype.ext (Subtype.ext ?_)⟩
          -- Show `U'.map cons0 ⊔ span {Fin.cons 1 (Quotient.out c)} = U`.
          have hout_sub : Quotient.out c - Fin.tail v1 ∈ U' := by
            rw [← Submodule.Quotient.eq U']
            simpa [c] using Quotient.out_eq c
          have hout_mem : (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c) : V) ∈ U := by
            have hdiff : (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c) : V) - v1 =
                cons0 (Quotient.out c - Fin.tail v1) := by
              rw [hv1_eq]
              ext i; refine Fin.cases ?_ ?_ i
              · change (1 : F) - 1 = 0; simp
              · intro j; change Quotient.out c j - Fin.tail v1 j = Quotient.out c j - Fin.tail v1 j; rfl
            have h1 : (Fin.cons (α := fun _ => F) (1 : F) (Quotient.out c) : V) =
                cons0 (Quotient.out c - Fin.tail v1) + v1 := by
              rw [← hdiff]; abel
            rw [h1]
            exact U.add_mem hout_sub hv1U
          apply Submodule.eq_of_le_of_finrank_eq
          · refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hout_mem))
            rintro _ ⟨w, hw, rfl⟩; exact hw
          · rw [(liftU ⟨⟨U', hdimU'⟩, c⟩).1.2, hU]
      rw [← Fintype.card_of_bijective hbij, Fintype.card_sigma]
      have hfib : ∀ U' : Base, Fintype.card (W ⧸ U'.1) = (Fintype.card F) ^ (m - a) := by
        intro U'
        have hqdim : Module.finrank F (W ⧸ U'.1) = m - a := by
          have h1 := Submodule.finrank_quotient_add_finrank U'.1
          have h2 : Module.finrank F W = m := by simp [W]
          rw [U'.2, h2] at h1
          omega
        rw [Module.card_eq_pow_finrank (K := F) (V := W ⧸ U'.1), hqdim]
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      rfl
    change Fintype.card Total = _
    rw [hsplit, hpart1, hpart2]

/-- Grassmannian comparison: for a finite field `F` of `ZMod p`-dimension `d ≥ 1`,
`G(F, m, a) ≤ G(ZMod p, m, a) ^ d`. -/
private lemma grassCard_le_pow {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (m a : ℕ) :
    grassCard F m a ≤ (grassCard (ZMod p) m a) ^ (Module.finrank (ZMod p) F) := by
  set d := Module.finrank (ZMod p) F
  have hd : 1 ≤ d := Module.finrank_pos (R := ZMod p) (M := F)
  have hcardF : Fintype.card F = (Fintype.card (ZMod p)) ^ d := by
    exact Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  induction m generalizing a with
  | zero =>
    cases a with
    | zero => simp [grassCard_zero_right]
    | succ a =>
      rw [grassCard_eq_zero_of_lt F (Nat.succ_pos a),
        grassCard_eq_zero_of_lt (ZMod p) (Nat.succ_pos a)]
      exact Nat.zero_le _
  | succ m ih =>
    cases a with
    | zero => simp [grassCard_zero_right]
    | succ a =>
      rw [grassCard_succ_succ F m a, grassCard_succ_succ (ZMod p) m a, hcardF]
      calc grassCard F m (a + 1) + ((Fintype.card (ZMod p)) ^ d) ^ (m - a) * grassCard F m a
          ≤ (grassCard (ZMod p) m (a + 1)) ^ d +
              ((Fintype.card (ZMod p)) ^ d) ^ (m - a) * (grassCard (ZMod p) m a) ^ d :=
            Nat.add_le_add (ih (a + 1)) (Nat.mul_le_mul_left _ (ih a))
        _ = (grassCard (ZMod p) m (a + 1)) ^ d +
              ((Fintype.card (ZMod p)) ^ (m - a) * grassCard (ZMod p) m a) ^ d := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d (m - a)]
        _ ≤ (grassCard (ZMod p) m (a + 1) +
              (Fintype.card (ZMod p)) ^ (m - a) * grassCard (ZMod p) m a) ^ d :=
            nat_pow_add_pow_le_add_pow _ _ d hd

/-- Uniqueness of lifts modulo `p^2`: in any commutative ring `R₂` killed by `p^2`,
if two subrings `T₁, T₂` have the same reduction mod `p` (which is a finite reduced `ZMod p`-algebra)
and the same intersection with `p R₂`, then `T₁ = T₂`. -/
private lemma subring_eq_of_mod_p_and_inter_p {R₂ E : Type*} [CommRing R₂] [CommRing E]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : (p : R₂) ^ 2 = 0)
    [Algebra (ZMod p) E] [Finite E] [IsReduced E]
    (ρ : R₂ →+* E) (hker : ∀ x : R₂, ρ x = 0 ↔ (p : R₂) ∣ x)
    (T₁ T₂ : Subring R₂)
    (hmap : T₁.map ρ = T₂.map ρ)
    (hinter : ∀ x : R₂, (p : R₂) ∣ x → (x ∈ T₁ ↔ x ∈ T₂)) :
    T₁ = T₂ := by
  -- Every element `a` of a finite reduced `ZMod p`-algebra satisfies `a ^ q = a` for some `q = p^N` (`N ≥ 1`).
  have hpow_self : ∀ a : E, ∃ N : ℕ, 1 ≤ N ∧ a ^ (p ^ N) = a := by
    intro a
    -- In a finite ring, `k ↦ a^(p^k)` repeats: `a^(p^i) = a^(p^(i+j))` with `j ≥ 1`.
    -- Since `E` is reduced and char `p`, Frobenius `x ↦ x^p` is injective!
    have hfrob_inj : Function.Injective (fun x : E => x ^ p) := by
      intro x y hxy
      by_cases hsub : Subsingleton E
      · exact Subsingleton.elim x y
      · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
        have hchar : CharP E p :=
          charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
        have hsub0 : (x - y) ^ p = 0 := by
          dsimp only at hxy
          rw [sub_pow_char, hxy, sub_self]
        exact sub_eq_zero.mp (IsReduced.eq_zero (x - y) ⟨p, hsub0⟩)
    have hpow_inj : ∀ k : ℕ, Function.Injective (fun x : E => x ^ (p ^ k)) := by
      intro k
      induction k with
      | zero => intro x y hxy; simpa using hxy
      | succ k ihk =>
        have hcomp : (fun x : E => x ^ (p ^ (k + 1))) = (fun x : E => x ^ p) ∘ (fun x : E => x ^ (p ^ k)) := by
          funext x; dsimp; rw [pow_succ, pow_mul]
        rw [hcomp]
        exact hfrob_inj.comp ihk
    -- Pigeonhole on `k ↦ a^(p^k)`.
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ (p ^ k))
    wlog hlt : i < j generalizing i j
    · exact this j i hij_ne.symm hij_eq.symm (by omega)
    refine ⟨j - i, by omega, ?_⟩
    apply hpow_inj i
    dsimp only
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    exact hij_eq.symm
  -- Helper: if `x - y ∈ p R₂` and `N ≥ 1`, then `x ^ (p ^ N) = y ^ (p ^ N)` in `R₂` (where `p^2 = 0`).
  have hpow_eq : ∀ (x y : R₂) (N : ℕ), 1 ≤ N → (p : R₂) ∣ x - y →
      x ^ (p ^ N) = y ^ (p ^ N) := by
    intro x y N hN hdvd
    have hstep1 : (p : R₂) ^ 2 ∣ x ^ p - y ^ p :=
      pow_prime_dvd_sub hp.out (k := 1) le_rfl (by simpa using hdvd)
    rw [hp2, zero_dvd_iff, sub_eq_zero] at hstep1
    have hN' : p ^ N = p * p ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
    rw [hN', pow_mul, pow_mul, hstep1]
  -- Prove `T₁ ≤ T₂` (and symmetrically `T₂ ≤ T₁`).
  have hle : ∀ (A B : Subring R₂), A.map ρ = B.map ρ →
      (∀ x : R₂, (p : R₂) ∣ x → (x ∈ A ↔ x ∈ B)) → A ≤ B := by
    intro A B hAB hABi x hxA
    have hxρ : ρ x ∈ B.map ρ := by rw [← hAB]; exact ⟨x, hxA, rfl⟩
    rcases hxρ with ⟨y, hyB, hyρ⟩
    obtain ⟨N, hN, haN⟩ := hpow_self (ρ x)
    have hxy_dvd : (p : R₂) ∣ x - y := (hker _).mp (by rw [map_sub, hyρ, sub_self])
    have hxN_eq : x ^ (p ^ N) = y ^ (p ^ N) := hpow_eq x y N hN hxy_dvd
    have hxN_B : x ^ (p ^ N) ∈ B := by rw [hxN_eq]; exact B.pow_mem hyB _
    have hdiff_dvd : (p : R₂) ∣ x - x ^ (p ^ N) :=
      (hker _).mp (by rw [map_sub, map_pow, haN, sub_self])
    have hdiff_A : x - x ^ (p ^ N) ∈ A := A.sub_mem hxA (A.pow_mem hxA _)
    have hdiff_B : x - x ^ (p ^ N) ∈ B := (hABi _ hdiff_dvd).mp hdiff_A
    have := B.add_mem hdiff_B hxN_B
    simpa using this
  exact le_antisymm (hle T₁ T₂ hmap hinter)
    (hle T₂ T₁ hmap.symm (fun x hx => (hinter x hx).symm))

end GrassmannAndP2

section BlockInjectionAndP2Fiber

/-- For a finite `ZMod p`-algebra `E` decomposed by primitive orthogonal idempotents `e : Fin m → E`
whose corners are fields of `ZMod p`-dimensions `f : Fin m → ℕ`, we construct an explicit
injection `Subring E ↪ Subring ((Σ i : Fin m, Fin (f i)) → ZMod p)` preserving codimension
and matching block dimensions `(d_j, k_j)`. -/
private structure ReducedDecomp {p : ℕ} [Fact p.Prime] (E : Type*) [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] where
  m : ℕ
  e : Fin m → E
  hne : ∀ i, e i ≠ 0
  hsq : ∀ i, (e i) ^ 2 = e i
  horth : ∀ i j, i ≠ j → e i * e j = 0
  hsum : ∑ i, e i = 1
  hfld : ∀ i, ∀ x : E, e i * x = x → x ≠ 0 → ∃ y : E, e i * y = y ∧ x * y = e i

private noncomputable def ReducedDecomp.cornerField {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E) (i : Fin D.m) :
    Field (Corner E (D.e i)) :=
  letI : CommRing (Corner E (D.e i)) := cornerCommRing (D.hsq i)
  have hnt : Nontrivial (Corner E (D.e i)) := ⟨⟨1, 0, fun h => D.hne i (congrArg Subtype.val h)⟩⟩
  have hisf : IsField (Corner E (D.e i)) :=
    { exists_pair_ne := ⟨1, 0, fun h => D.hne i (congrArg Subtype.val h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx => by
        have hx0 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
        obtain ⟨y, hy1, hy2⟩ := D.hfld i x.1 x.2 hx0
        exact ⟨⟨y, hy1⟩, Subtype.ext hy2⟩ }
  hisf.toField

private noncomputable def ReducedDecomp.f {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E) (i : Fin D.m) : ℕ :=
  letI := cornerCommRing (D.hsq i)
  letI := cornerAlgebra (R := ZMod p) (D.hsq i)
  Module.finrank (ZMod p) (Corner E (D.e i))

private lemma ReducedDecomp.f_pos {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E) (i : Fin D.m) :
    0 < D.f i := by
  letI := cornerCommRing (D.hsq i)
  letI := cornerAlgebra (R := ZMod p) (D.hsq i)
  haveI : Nontrivial (Corner E (D.e i)) := ⟨⟨1, 0, fun h => D.hne i (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos (R := ZMod p) (M := Corner E (D.e i))

/-- Ring equivalence `E ≃+* Π i : Fin D.m, Corner E (D.e i)`. -/
private def ReducedDecomp.ringEquivPi {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E) :
    letI : ∀ i, CommRing (Corner E (D.e i)) := fun i => cornerCommRing (D.hsq i)
    E ≃+* (∀ i : Fin D.m, Corner E (D.e i)) := by
  letI : ∀ i, CommRing (Corner E (D.e i)) := fun i => cornerCommRing (D.hsq i)
  refine
    { toFun := fun x i => ⟨D.e i * x, by rw [← mul_assoc, ← sq, D.hsq i]⟩
      invFun := fun v => ∑ i : Fin D.m, (v i).1
      left_inv := fun x => by
        dsimp only
        rw [← Finset.sum_mul, D.hsum, one_mul]
      right_inv := fun v => by
        ext i
        change D.e i * (∑ j : Fin D.m, (v j).1) = (v i).1
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · exact (v i).2
        · intro j _ hji
          rw [← (v j).2, ← mul_assoc, D.horth i j (Ne.symm hji), zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      map_mul' := fun x y => by
        ext i
        change D.e i * (x * y) = (D.e i * x) * (D.e i * y)
        calc D.e i * (x * y) = (D.e i) ^ 2 * (x * y) := by rw [D.hsq i]
          _ = (D.e i * x) * (D.e i * y) := by ring
      map_add' := fun x y => by
        ext i
        change D.e i * (x + y) = D.e i * x + D.e i * y
        rw [mul_add] }

private lemma ReducedDecomp.sum_f_eq_finrank {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E) :
    ∑ i : Fin D.m, D.f i = Module.finrank (ZMod p) E := by
  letI : ∀ i, CommRing (Corner E (D.e i)) := fun i => cornerCommRing (D.hsq i)
  letI : ∀ i, Algebra (ZMod p) (Corner E (D.e i)) := fun i => cornerAlgebra (D.hsq i)
  let eqR := D.ringEquivPi
  let eqL : E ≃ₗ[ZMod p] (∀ i : Fin D.m, Corner E (D.e i)) :=
    { toFun := eqR
      invFun := eqR.symm
      left_inv := eqR.left_inv
      right_inv := eqR.right_inv
      map_add' := eqR.map_add'
      map_smul' := fun c x => by
        ext i
        change D.e i * (c • x) = c • (D.e i * x)
        rw [mul_smul_comm] }
  rw [eqL.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- Canonical index type `Σ i : Fin D.m, Fin (D.f i)` of cardinality `Module.finrank (ZMod p) E`. -/
private abbrev ReducedDecomp.Idx {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E) :=
  Σ i : Fin D.m, Fin (D.f i)

/-- Canonical `ZMod p`-algebra structure on any subring of a `ZMod p`-algebra. -/
private def subringZModAlgebra {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] (A : Subring E) : Algebra (ZMod p) A :=
  (zmodRingHomOfNatCastZero p (R := A) (by
    apply Subtype.ext
    change ((p : ℕ) : E) = 0
    rw [← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_self, map_zero])).toAlgebra

/-- Canonical subfield of `Corner E (D.e i)` of cardinality `p ^ d` (if one exists). -/
private noncomputable def ReducedDecomp.canonSubfield {p : ℕ} [Fact p.Prime] {E : Type*}
    [CommRing E] [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E)
    (i : Fin D.m) (d : ℕ) :
    letI := cornerCommRing (D.hsq i)
    Subring (Corner E (D.e i)) :=
  letI := cornerCommRing (D.hsq i)
  if h : ∃ S : Subring (Corner E (D.e i)), Fintype.card S = p ^ d then
    Classical.choose h
  else ⊥

/-- For every `(i₀, i, d)` where `Corner E (D.e i₀)` has a subfield of size `p ^ d`,
there is an injection `(canonSubfield i₀ d →+* Corner E (D.e i)) ↪ Fin d`. -/
private noncomputable def ReducedDecomp.encodeHom {p : ℕ} [Fact p.Prime] {E : Type*}
    [CommRing E] [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E)
    (i₀ i : Fin D.m) (d : ℕ)
    (hd : letI := cornerCommRing (D.hsq i₀); ∃ S : Subring (Corner E (D.e i₀)), Fintype.card S = p ^ d) :
    letI := cornerCommRing (D.hsq i₀)
    letI := cornerCommRing (D.hsq i)
    (D.canonSubfield i₀ d →+* Corner E (D.e i)) ↪ Fin d := by
  letI : CommRing (Corner E (D.e i₀)) := cornerCommRing (D.hsq i₀)
  letI : CommRing (Corner E (D.e i)) := cornerCommRing (D.hsq i)
  letI : Algebra (ZMod p) (Corner E (D.e i₀)) := cornerAlgebra (D.hsq i₀)
  letI : Algebra (ZMod p) (Corner E (D.e i)) := cornerAlgebra (D.hsq i)
  let S : Subring (Corner E (D.e i₀)) := D.canonSubfield i₀ d
  have hScard : Fintype.card S = p ^ d := by
    simp only [S, ReducedDecomp.canonSubfield, hd, dite_true]
    exact Classical.choose_spec hd
  have hdom0 : IsDomain (Corner E (D.e i₀)) := by
    have : Nontrivial (Corner E (D.e i₀)) :=
      ⟨⟨1, 0, fun h => D.hne i₀ (congrArg Subtype.val h)⟩⟩
    have : NoZeroDivisors (Corner E (D.e i₀)) := ⟨fun {x y} hxy => by
      by_cases hx : x = 0
      · left; exact hx
      · right
        obtain ⟨z, hz1, hz2⟩ := D.hfld i₀ x.1 x.2 (fun h => hx (Subtype.ext h))
        apply Subtype.ext
        have hxy1 : x.1 * y.1 = 0 := congrArg Subtype.val hxy
        calc y.1 = D.e i₀ * y.1 := y.2.symm
          _ = (x.1 * z) * y.1 := by rw [hz2]
          _ = (x.1 * y.1) * z := by ring
          _ = 0 := by rw [hxy1, zero_mul]⟩
    exact NoZeroDivisors.to_isDomain _
  have hisfS : IsField S := Finite.isField_of_domain S
  let S1 := {x : Corner E (D.e i₀) // x ∈ S}
  letI : Field S1 := hisfS.toField
  letI : Algebra (ZMod p) S1 :=
    (zmodRingHomOfNatCastZero p (R := S1) (by
      apply Subtype.ext; apply Subtype.ext
      change ((p : ℕ) : E) * D.e i₀ = 0
      rw [← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_self, map_zero, zero_mul])).toAlgebra
  have hS1card : Fintype.card S1 = p ^ d := (Fintype.card_congr (Equiv.refl _)).trans hScard
  have hisf : IsField (Corner E (D.e i)) :=
    { exists_pair_ne := ⟨1, 0, fun h => D.hne i (congrArg Subtype.val h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx => by
        obtain ⟨y, hy1, hy2⟩ := D.hfld i x.1 x.2 (fun h => hx (Subtype.ext h))
        exact ⟨⟨y, hy1⟩, Subtype.ext hy2⟩ }
  let F2 := Corner E (D.e i)
  letI : Field F2 := hisf.toField
  letI : Algebra (ZMod p) F2 :=
    (zmodRingHomOfNatCastZero p (R := F2) (by
      apply Subtype.ext
      change ((p : ℕ) : E) * D.e i = 0
      rw [← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_self, map_zero, zero_mul])).toAlgebra
  have hle : Nat.card (S1 →+* F2) ≤ d :=
    finfield_ringHom_card_le (p := p) (d := d) (K₁ := S1) (K₂ := F2) hS1card
  have hfin : Finite (S1 →+* F2) :=
    Finite.of_injective (fun f : S1 →+* F2 => (f : S1 → F2)) DFunLike.coe_injective
  letI : Fintype (S1 →+* F2) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hle
  let eHom : (S →+* Corner E (D.e i)) ≃ (S1 →+* F2) :=
    { toFun := fun f =>
        { toFun := f
          map_one' := f.map_one
          map_mul' := f.map_mul
          map_zero' := f.map_zero
          map_add' := f.map_add }
      invFun := fun f =>
        { toFun := f
          map_one' := f.map_one
          map_mul' := f.map_mul
          map_zero' := f.map_zero
          map_add' := f.map_add }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact eHom.toEmbedding.trans ((Fintype.equivFin (S1 →+* F2)).toEmbedding.trans (Fin.castLEEmb hle))

/-- Data extracted from a subring `A : Subring E` via its primitive orthogonal idempotents. -/
private structure SubringDecomp {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] (D : ReducedDecomp (p := p) E) (A : Subring E) where
  t : ℕ
  a : Fin t → A
  hane : ∀ j, a j ≠ 0
  hasq : ∀ j, (a j) ^ 2 = a j
  haorth : ∀ j₁ j₂, j₁ ≠ j₂ → a j₁ * a j₂ = 0
  hasum : ∑ j, a j = 1
  hafld : ∀ j, ∀ x : A, a j * x = x → x ≠ 0 → ∃ y : A, a j * y = y ∧ x * y = a j
  blockOf : Fin D.m → Fin t
  hblock_eq : ∀ i, (a (blockOf i)).1 * D.e i = D.e i
  hblock_zero : ∀ i j, j ≠ blockOf i → (a j).1 * D.e i = 0
  d : Fin t → ℕ
  hd_pos : ∀ j, 0 < d j
  hd_dvd : ∀ i, d (blockOf i) ∣ D.f i
  hd_eq : ∀ j,
    letI := cornerCommRing (hasq j)
    letI := subringZModAlgebra (p := p) A
    letI := cornerAlgebra (R := ZMod p) (hasq j)
    Module.finrank (ZMod p) (Corner A (a j)) = d j
  s : Fin D.m → ℕ
  hs_lt : ∀ i, s i < d (blockOf i)
  hmin_zero : ∀ j, ∀ i₀ : Fin D.m, blockOf i₀ = j → (∀ i, blockOf i = j → i₀ ≤ i) → s i₀ = 0
  hrecover : ∀ (i₀ i : Fin D.m), blockOf i = blockOf i₀ → (∀ i', blockOf i' = blockOf i₀ → i₀ ≤ i') →
    letI := cornerCommRing (D.hsq i₀)
    letI := cornerCommRing (D.hsq i)
    ∃ (hd : ∃ S : Subring (Corner E (D.e i₀)), Fintype.card S = p ^ d (blockOf i₀))
      (ψ : D.canonSubfield i₀ (d (blockOf i₀)) →+* Corner E (D.e i)),
      (i = i₀ → ∀ y, (ψ y).1 = y.1.1) ∧
      (i ≠ i₀ → s i = (D.encodeHom i₀ i (d (blockOf i₀)) hd ψ).val) ∧
      (∀ x : E, x ∈ A →
        ∃ (hx0 : (⟨D.e i₀ * x, by rw [← mul_assoc, ← sq, D.hsq i₀]⟩ : Corner E (D.e i₀)) ∈
            D.canonSubfield i₀ (d (blockOf i₀))),
          ψ ⟨⟨D.e i₀ * x, _⟩, hx0⟩ = ⟨D.e i * x, by rw [← mul_assoc, ← sq, D.hsq i]⟩) ∧
      (∀ y : D.canonSubfield i₀ (d (blockOf i₀)),
        ∃ z : A, (a (blockOf i₀)).1 * z.1 = z.1 ∧ z.1 * D.e i₀ = y.1.1 ∧ z.1 * D.e i = (ψ y).1)
  rel : D.Idx → D.Idx → Prop
  hrel_def : ∀ x y : D.Idx,
    rel x y ↔ blockOf x.1 = blockOf y.1 ∧
      (x.2.val + s x.1) % d (blockOf x.1) = (y.2.val + s y.1) % d (blockOf x.1)
  phiA : Subring (D.Idx → ZMod p)
  hphiA_def : ∀ v : D.Idx → ZMod p, v ∈ phiA ↔ ∀ x y : D.Idx, rel x y → v x = v y

/-- Existence of `SubringDecomp D A` for any subring `A : Subring E`. -/
private lemma ReducedDecomp.exists_subringDecomp {p : ℕ} [Fact p.Prime] {E : Type*}
    [CommRing E] [Algebra (ZMod p) E] [Fintype E] [IsReduced E]
    (D : ReducedDecomp (p := p) E) (A : Subring E) : Nonempty (SubringDecomp D A) := by
  letI : Algebra (ZMod p) A := subringZModAlgebra (p := p) A
  haveI : IsReduced A := ⟨fun x ⟨k, hk⟩ => Subtype.ext (IsReduced.eq_zero x.1 ⟨k, by
    simpa using congrArg Subtype.val hk⟩)⟩
  have : Module.Finite (ZMod p) A :=
    Module.finite_def.mpr ⟨Finset.univ, by
      rw [eq_top_iff]; intro x _; exact Submodule.subset_span (R := ZMod p) (M := A) (by simp)⟩
  have hdec := reduced_decomp_idempotents (F := ZMod p) (A := A)
  let t := Classical.choose hdec
  let hdec1 := Classical.choose_spec hdec
  let a : Fin t → A := Classical.choose hdec1
  rcases Classical.choose_spec hdec1 with ⟨hane, hasq, haorth, hasum, hafld⟩
  -- For each `i : Fin D.m`, there is a unique `j : Fin t` with `(a j).1 * D.e i = D.e i`.
  have hex_block : ∀ i : Fin D.m, ∃ j : Fin t, (a j).1 * D.e i = D.e i := by
    intro i
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ j : Fin t, (a j).1 * D.e i = 0 := by
      intro j
      let x := (a j).1 * D.e i
      have hx_e : D.e i * x = x := by
        change D.e i * ((a j).1 * D.e i) = (a j).1 * D.e i
        calc D.e i * ((a j).1 * D.e i) = (a j).1 * (D.e i) ^ 2 := by ring
          _ = (a j).1 * D.e i := by rw [D.hsq i]
      have hx2 : x ^ 2 = x := by
        have ha2 : (a j).1 ^ 2 = (a j).1 := by
          have := congrArg Subtype.val (hasq j); simpa [sq] using this
        change ((a j).1 * D.e i) ^ 2 = (a j).1 * D.e i
        rw [mul_pow, ha2, D.hsq i]
      by_cases hx0 : x = 0
      · exact hx0
      · exfalso
        obtain ⟨y, hy1, hy2⟩ := D.hfld i x hx_e hx0
        have hxe : x = D.e i := by
          calc x = D.e i * x := hx_e.symm
            _ = (x * y) * x := by rw [hy2]
            _ = x ^ 2 * y := by ring
            _ = x * y := by rw [hx2]
            _ = D.e i := hy2
        exact hnone j hxe
    have hsum_val : (∑ j : Fin t, (a j).1) = 1 := by
      have h := congrArg Subtype.val hasum
      simpa using h
    have he0 : D.e i = 0 := by
      calc D.e i = 1 * D.e i := (one_mul _).symm
        _ = (∑ j : Fin t, (a j).1) * D.e i := by rw [hsum_val]
        _ = ∑ j : Fin t, (a j).1 * D.e i := Finset.sum_mul _ _ _
        _ = 0 := Finset.sum_eq_zero (fun j _ => hall0 j)
    exact D.hne i he0
  let blockOf : Fin D.m → Fin t := fun i => Classical.choose (hex_block i)
  have hblock_eq : ∀ i, (a (blockOf i)).1 * D.e i = D.e i :=
    fun i => Classical.choose_spec (hex_block i)
  have hblock_zero : ∀ i j, j ≠ blockOf i → (a j).1 * D.e i = 0 := by
    intro i j hj
    have horth : (a j).1 * (a (blockOf i)).1 = 0 := by
      simpa using congrArg Subtype.val (haorth j (blockOf i) hj)
    calc (a j).1 * D.e i = (a j).1 * ((a (blockOf i)).1 * D.e i) := by rw [hblock_eq i]
      _ = ((a j).1 * (a (blockOf i)).1) * D.e i := by ring
      _ = 0 := by rw [horth, zero_mul]
  let d : Fin t → ℕ := fun j =>
    letI := cornerCommRing (hasq j)
    letI := cornerAlgebra (R := ZMod p) (hasq j)
    Module.finrank (ZMod p) (Corner A (a j))
  have hd_pos : ∀ j, 0 < d j := by
    intro j
    letI := cornerCommRing (hasq j)
    letI := cornerAlgebra (R := ZMod p) (hasq j)
    have : Nontrivial (Corner A (a j)) := ⟨⟨1, 0, fun h => hane j (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos (R := ZMod p) (M := Corner A (a j))
  let proj (i : Fin D.m) :
      letI := cornerCommRing (hasq (blockOf i))
      letI := cornerCommRing (D.hsq i)
      Corner A (a (blockOf i)) →+* Corner E (D.e i) :=
    letI := cornerCommRing (hasq (blockOf i))
    letI := cornerCommRing (D.hsq i)
    { toFun := fun x => ⟨D.e i * x.1.1, by rw [← mul_assoc, ← sq, D.hsq i]⟩
      map_one' := Subtype.ext (by
        change D.e i * (a (blockOf i)).1 = D.e i
        rw [mul_comm, hblock_eq i])
      map_mul' := fun x y => Subtype.ext (by
        change D.e i * (x.1.1 * y.1.1) = (D.e i * x.1.1) * (D.e i * y.1.1)
        calc D.e i * (x.1.1 * y.1.1) = (D.e i) ^ 2 * (x.1.1 * y.1.1) := by rw [D.hsq i]
          _ = (D.e i * x.1.1) * (D.e i * y.1.1) := by ring)
      map_zero' := Subtype.ext (by change D.e i * 0 = 0; simp)
      map_add' := fun x y => Subtype.ext (by
        change D.e i * (x.1.1 + y.1.1) = D.e i * x.1.1 + D.e i * y.1.1
        rw [mul_add]) }
  have hproj_inj : ∀ i : Fin D.m, Function.Injective (proj i) := by
    intro i x y hxy
    letI := cornerCommRing (hasq (blockOf i))
    letI := cornerCommRing (D.hsq i)
    by_contra hne
    have hsub_ne : (x - y).1 ≠ 0 := fun h => hne (sub_eq_zero.mp (Subtype.ext h))
    obtain ⟨z, hz1, hz2⟩ := hafld (blockOf i) (x - y).1 (x - y).2 hsub_ne
    have h0 : proj i (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 : proj i (1 : Corner A (a (blockOf i))) = 0 := by
      have : (x - y) * ⟨z, hz1⟩ = 1 := Subtype.ext hz2
      rw [← this, map_mul, h0, zero_mul]
    rw [map_one] at h1
    exact D.hne i (congrArg Subtype.val h1)
  have hd_dvd : ∀ i : Fin D.m, d (blockOf i) ∣ D.f i := by
    intro i
    letI : CommRing (Corner A (a (blockOf i))) := cornerCommRing (hasq (blockOf i))
    letI : Algebra (ZMod p) (Corner A (a (blockOf i))) := cornerAlgebra (hasq (blockOf i))
    have hisfA : IsField (Corner A (a (blockOf i))) :=
      { exists_pair_ne := ⟨1, 0, fun h => hane (blockOf i) (congrArg Subtype.val h)⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx => by
          obtain ⟨y, hy1, hy2⟩ := hafld (blockOf i) x.1 x.2 (fun h => hx (Subtype.ext h))
          exact ⟨⟨y, hy1⟩, Subtype.ext hy2⟩ }
    let FA := Corner A (a (blockOf i))
    letI : Field FA := hisfA.toField
    letI : CommRing (Corner E (D.e i)) := cornerCommRing (D.hsq i)
    letI : Algebra (ZMod p) (Corner E (D.e i)) := cornerAlgebra (D.hsq i)
    letI : Algebra FA (Corner E (D.e i)) := (proj i).toAlgebra
    have hcardA : Fintype.card FA = p ^ d (blockOf i) := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner A (a (blockOf i)))
      rw [ZMod.card] at hc
      exact hc
    have hcardE : Fintype.card (Corner E (D.e i)) = p ^ D.f i := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner E (D.e i))
      rw [ZMod.card] at hc
      exact hc
    have hcardEF : Fintype.card (Corner E (D.e i)) =
        (Fintype.card FA) ^ Module.finrank FA (Corner E (D.e i)) :=
      Module.card_eq_pow_finrank (K := FA) (V := Corner E (D.e i))
    rw [hcardE, hcardA, ← pow_mul] at hcardEF
    have hmul := (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hcardEF
    exact ⟨Module.finrank FA (Corner E (D.e i)), hmul⟩
  have hex_subf : ∀ i₀ : Fin D.m,
      letI := cornerCommRing (D.hsq i₀)
      ∃ S : Subring (Corner E (D.e i₀)), Fintype.card S = p ^ d (blockOf i₀) := by
    intro i₀
    letI := cornerCommRing (hasq (blockOf i₀))
    letI := cornerAlgebra (R := ZMod p) (hasq (blockOf i₀))
    letI := cornerCommRing (D.hsq i₀)
    refine ⟨(proj i₀).range, ?_⟩
    have hbij : Function.Bijective (fun x : Corner A (a (blockOf i₀)) =>
        (⟨proj i₀ x, ⟨x, rfl⟩⟩ : (proj i₀).range)) :=
      ⟨fun x y h => hproj_inj i₀ (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    have hcard_eq : Fintype.card (Corner A (a (blockOf i₀))) = Fintype.card (proj i₀).range :=
      Fintype.card_congr (Equiv.ofBijective _ hbij)
    have hcard_c : Fintype.card (Corner A (a (blockOf i₀))) = p ^ d (blockOf i₀) := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner A (a (blockOf i₀)))
      rwa [ZMod.card] at hc
    convert hcard_eq.symm.trans hcard_c
  have hrange_eq_canon : ∀ i₀ : Fin D.m,
      letI := cornerCommRing (hasq (blockOf i₀))
      letI := cornerCommRing (D.hsq i₀)
      (proj i₀).range = D.canonSubfield i₀ (d (blockOf i₀)) := by
    intro i₀
    letI : CommRing (Corner A (a (blockOf i₀))) := cornerCommRing (hasq (blockOf i₀))
    letI : Algebra (ZMod p) (Corner A (a (blockOf i₀))) := cornerAlgebra (hasq (blockOf i₀))
    letI : CommRing (Corner E (D.e i₀)) := cornerCommRing (D.hsq i₀)
    have hcard_rg : Fintype.card (proj i₀).range = p ^ d (blockOf i₀) := by
      have hbij : Function.Bijective (fun x : Corner A (a (blockOf i₀)) =>
          (⟨proj i₀ x, ⟨x, rfl⟩⟩ : (proj i₀).range)) :=
        ⟨fun x y h => hproj_inj i₀ (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
      have hcard_eq : Fintype.card (Corner A (a (blockOf i₀))) = Fintype.card (proj i₀).range :=
        Fintype.card_congr (Equiv.ofBijective _ hbij)
      rw [← hcard_eq]
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner A (a (blockOf i₀)))
      rwa [ZMod.card] at hc
    have hcard_can : Fintype.card (D.canonSubfield i₀ (d (blockOf i₀))) = p ^ d (blockOf i₀) := by
      simp only [ReducedDecomp.canonSubfield, hex_subf i₀, dite_true]
      exact Classical.choose_spec (hex_subf i₀)
    have hisf : IsField (Corner E (D.e i₀)) :=
      { exists_pair_ne := ⟨1, 0, fun h => D.hne i₀ (congrArg Subtype.val h)⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx => by
          obtain ⟨y, hy1, hy2⟩ := D.hfld i₀ x.1 x.2 (fun h => hx (Subtype.ext h))
          exact ⟨⟨y, hy1⟩, Subtype.ext hy2⟩ }
    let F0 := Corner E (D.e i₀)
    letI : Field F0 := hisf.toField
    let S1 : Subring F0 :=
      { carrier := ((proj i₀).range : Set (Corner E (D.e i₀)))
        mul_mem' := (proj i₀).range.mul_mem'
        one_mem' := (proj i₀).range.one_mem'
        add_mem' := (proj i₀).range.add_mem'
        zero_mem' := (proj i₀).range.zero_mem'
        neg_mem' := (proj i₀).range.neg_mem' }
    let S2 : Subring F0 :=
      { carrier := (D.canonSubfield i₀ (d (blockOf i₀)) : Set (Corner E (D.e i₀)))
        mul_mem' := (D.canonSubfield i₀ (d (blockOf i₀))).mul_mem'
        one_mem' := (D.canonSubfield i₀ (d (blockOf i₀))).one_mem'
        add_mem' := (D.canonSubfield i₀ (d (blockOf i₀))).add_mem'
        zero_mem' := (D.canonSubfield i₀ (d (blockOf i₀))).zero_mem'
        neg_mem' := (D.canonSubfield i₀ (d (blockOf i₀))).neg_mem' }
    have hS12 : Fintype.card S1 = Fintype.card S2 := by
      have h1 : Fintype.card S1 = Fintype.card (proj i₀).range := Fintype.card_congr (Equiv.refl _)
      have h2 : Fintype.card S2 = Fintype.card (D.canonSubfield i₀ (d (blockOf i₀))) :=
        Fintype.card_congr (Equiv.refl _)
      rw [h1, h2, hcard_rg, hcard_can]
    have heq := finfield_subring_eq_of_card_eq S1 S2 hS12
    ext x
    have hx := SetLike.ext_iff.mp heq x
    exact hx
  let mkEA (i₀ : Fin D.m) :
      letI := cornerCommRing (hasq (blockOf i₀))
      letI := cornerCommRing (D.hsq i₀)
      Corner A (a (blockOf i₀)) ≃+* D.canonSubfield i₀ (d (blockOf i₀)) :=
    letI := cornerCommRing (hasq (blockOf i₀))
    letI := cornerCommRing (D.hsq i₀)
    RingEquiv.ofBijective
      ({ toFun := fun x => ⟨proj i₀ x, hrange_eq_canon i₀ ▸ ⟨x, rfl⟩⟩
         map_one' := Subtype.ext (map_one (proj i₀))
         map_mul' := fun x y => Subtype.ext (map_mul (proj i₀) x y)
         map_zero' := Subtype.ext (map_zero (proj i₀))
         map_add' := fun x y => Subtype.ext (map_add (proj i₀) x y) } :
        Corner A (a (blockOf i₀)) →+* D.canonSubfield i₀ (d (blockOf i₀)))
      ⟨fun u v h => hproj_inj i₀ (congrArg Subtype.val h), fun y => by
        have hy : y.1 ∈ (proj i₀).range := (hrange_eq_canon i₀).symm ▸ y.2
        rcases hy with ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx⟩⟩
  let mkPsi (i₀ i : Fin D.m) (hblk : blockOf i = blockOf i₀) :
      letI := cornerCommRing (D.hsq i₀)
      letI := cornerCommRing (D.hsq i)
      D.canonSubfield i₀ (d (blockOf i₀)) →+* Corner E (D.e i) :=
    letI := cornerCommRing (hasq (blockOf i₀))
    letI := cornerCommRing (D.hsq i₀)
    letI := cornerCommRing (D.hsq i)
    let proj_i : Corner A (a (blockOf i₀)) →+* Corner E (D.e i) :=
      { toFun := fun x => ⟨D.e i * x.1.1, by rw [← mul_assoc, ← sq, D.hsq i]⟩
        map_one' := Subtype.ext (by
          change D.e i * (a (blockOf i₀)).1 = D.e i
          rw [← hblk, mul_comm, hblock_eq i])
        map_mul' := fun x y => Subtype.ext (by
          change D.e i * (x.1.1 * y.1.1) = (D.e i * x.1.1) * (D.e i * y.1.1)
          calc D.e i * (x.1.1 * y.1.1) = (D.e i) ^ 2 * (x.1.1 * y.1.1) := by rw [D.hsq i]
            _ = (D.e i * x.1.1) * (D.e i * y.1.1) := by ring)
        map_zero' := Subtype.ext (by change D.e i * 0 = 0; simp)
        map_add' := fun x y => Subtype.ext (by
          change D.e i * (x.1.1 + y.1.1) = D.e i * x.1.1 + D.e i * y.1.1
          rw [mul_add]) }
    proj_i.comp (mkEA i₀).symm.toRingHom
  let filtOf (i : Fin D.m) : Finset (Fin D.m) :=
    Finset.univ.filter (fun i' : Fin D.m => blockOf i' = blockOf i)
  have hfiltOf_ne : ∀ i, (filtOf i).Nonempty := fun i =>
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  let minOf (i : Fin D.m) : Fin D.m := (filtOf i).min' (hfiltOf_ne i)
  have hminOf_blk : ∀ i, blockOf (minOf i) = blockOf i := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem (filtOf i) (hfiltOf_ne i))).2
  have hminOf_le : ∀ i i', blockOf i' = blockOf i → minOf i ≤ i' := fun i i' hi' =>
    Finset.min'_le (filtOf i) i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩)
  have hminOf_eq : ∀ i₀ i, blockOf i = blockOf i₀ → (∀ i', blockOf i' = blockOf i₀ → i₀ ≤ i') →
      minOf i = i₀ := by
    intro i₀ i hblk hmin
    apply le_antisymm
    · exact hminOf_le i i₀ hblk.symm
    · exact hmin (minOf i) ((hminOf_blk i).trans hblk)
  let s : Fin D.m → ℕ := fun i =>
    if i = minOf i then 0
    else (D.encodeHom (minOf i) i (d (blockOf (minOf i))) (hex_subf (minOf i))
      (mkPsi (minOf i) i (hminOf_blk i).symm)).val
  have hs_lt : ∀ i, s i < d (blockOf i) := by
    intro i
    dsimp only [s]
    split_ifs with h
    · exact hd_pos (blockOf i)
    · exact (D.encodeHom (minOf i) i (d (blockOf (minOf i))) (hex_subf (minOf i))
        (mkPsi (minOf i) i (hminOf_blk i).symm)).isLt.trans_eq (congrArg d (hminOf_blk i))
  let rel : D.Idx → D.Idx → Prop := fun x y =>
    blockOf x.1 = blockOf y.1 ∧
      (x.2.val + s x.1) % d (blockOf x.1) = (y.2.val + s y.1) % d (blockOf x.1)
  let phiA : Subring (D.Idx → ZMod p) :=
    { carrier := {v | ∀ x y : D.Idx, rel x y → v x = v y}
      mul_mem' := fun {v1 v2} h1 h2 x y hxy => by
        change v1 x * v2 x = v1 y * v2 y; rw [h1 x y hxy, h2 x y hxy]
      one_mem' := fun _ _ _ => rfl
      add_mem' := fun {v1 v2} h1 h2 x y hxy => by
        change v1 x + v2 x = v1 y + v2 y; rw [h1 x y hxy, h2 x y hxy]
      zero_mem' := fun _ _ _ => rfl
      neg_mem' := fun {v} hv x y hxy => by
        change -v x = -v y; rw [hv x y hxy] }
  have hrecover : ∀ (i₀ i : Fin D.m), blockOf i = blockOf i₀ → (∀ i', blockOf i' = blockOf i₀ → i₀ ≤ i') →
      letI := cornerCommRing (D.hsq i₀)
      letI := cornerCommRing (D.hsq i)
      ∃ (hd : ∃ S : Subring (Corner E (D.e i₀)), Fintype.card S = p ^ d (blockOf i₀))
        (ψ : D.canonSubfield i₀ (d (blockOf i₀)) →+* Corner E (D.e i)),
        (i = i₀ → ∀ y, (ψ y).1 = y.1.1) ∧
        (i ≠ i₀ → s i = (D.encodeHom i₀ i (d (blockOf i₀)) hd ψ).val) ∧
        (∀ x : E, x ∈ A →
          ∃ (hx0 : (⟨D.e i₀ * x, by rw [← mul_assoc, ← sq, D.hsq i₀]⟩ : Corner E (D.e i₀)) ∈
              D.canonSubfield i₀ (d (blockOf i₀))),
            ψ ⟨⟨D.e i₀ * x, _⟩, hx0⟩ = ⟨D.e i * x, by rw [← mul_assoc, ← sq, D.hsq i]⟩) ∧
        (∀ y : D.canonSubfield i₀ (d (blockOf i₀)),
          ∃ z : A, (a (blockOf i₀)).1 * z.1 = z.1 ∧ z.1 * D.e i₀ = y.1.1 ∧ z.1 * D.e i = (ψ y).1) := by
    intro i₀ i hblk hmin
    letI := cornerCommRing (hasq (blockOf i₀))
    letI := cornerCommRing (D.hsq i₀)
    letI := cornerCommRing (D.hsq i)
    have hmkPsi_apply : ∀ z : Corner A (a (blockOf i₀)),
        (mkPsi i₀ i hblk (mkEA i₀ z)).1 = D.e i * z.1.1 := by
      intro z
      change D.e i * (((mkEA i₀).symm (mkEA i₀ z)).1).1 = D.e i * z.1.1
      rw [RingEquiv.symm_apply_apply]
    refine ⟨hex_subf i₀, mkPsi i₀ i hblk, ?_, ?_, ?_, ?_⟩
    · intro hii y
      have hy : y.1 ∈ (proj i₀).range := (hrange_eq_canon i₀).symm ▸ y.2
      rcases hy with ⟨z, hz⟩
      have heq : mkEA i₀ z = y := Subtype.ext hz
      rw [← heq, hmkPsi_apply z, hii]
      rfl
    · intro hne
      have hm : minOf i = i₀ := hminOf_eq i₀ i hblk hmin
      have hne' : i ≠ minOf i := by rwa [hm]
      simp only [s, hne', ite_false]
      subst hm
      rfl
    · intro x hxA
      let z : Corner A (a (blockOf i₀)) :=
        ⟨a (blockOf i₀) * ⟨x, hxA⟩, by rw [← mul_assoc, ← sq, hasq (blockOf i₀)]⟩
      have hz0 : proj i₀ z = ⟨D.e i₀ * x, by rw [← mul_assoc, ← sq, D.hsq i₀]⟩ := by
        apply Subtype.ext
        change D.e i₀ * ((a (blockOf i₀)).1 * x) = D.e i₀ * x
        calc D.e i₀ * ((a (blockOf i₀)).1 * x) = ((a (blockOf i₀)).1 * D.e i₀) * x := by ring
          _ = D.e i₀ * x := by rw [hblock_eq i₀]
      have hx0 : (⟨D.e i₀ * x, by rw [← mul_assoc, ← sq, D.hsq i₀]⟩ : Corner E (D.e i₀)) ∈
          D.canonSubfield i₀ (d (blockOf i₀)) := by
        rw [← hrange_eq_canon i₀]
        exact ⟨z, hz0⟩
      refine ⟨hx0, ?_⟩
      have heq : (⟨⟨D.e i₀ * x, _⟩, hx0⟩ : D.canonSubfield i₀ (d (blockOf i₀))) = mkEA i₀ z :=
        Subtype.ext hz0.symm
      rw [heq]
      apply Subtype.ext
      rw [hmkPsi_apply z]
      change D.e i * ((a (blockOf i₀)).1 * x) = D.e i * x
      calc D.e i * ((a (blockOf i₀)).1 * x) = ((a (blockOf i)).1 * D.e i) * x := by rw [hblk]; ring
        _ = D.e i * x := by rw [hblock_eq i]
    · intro y
      have hy : y.1 ∈ (proj i₀).range := (hrange_eq_canon i₀).symm ▸ y.2
      rcases hy with ⟨z, hz⟩
      refine ⟨z.1, congrArg Subtype.val z.2, ?_, ?_⟩
      · rw [mul_comm]; exact congrArg Subtype.val hz
      · have heq : mkEA i₀ z = y := Subtype.ext hz
        rw [← heq, hmkPsi_apply z, mul_comm]
  exact ⟨
    { t := t, a := a, hane := hane, hasq := hasq, haorth := haorth, hasum := hasum, hafld := hafld
      blockOf := blockOf, hblock_eq := hblock_eq, hblock_zero := hblock_zero
      d := d, hd_pos := hd_pos, hd_dvd := hd_dvd, hd_eq := fun _ => rfl
      s := s, hs_lt := hs_lt
      hmin_zero := fun j i₀ hblk hmin => by
        have hm : minOf i₀ = i₀ := hminOf_eq i₀ i₀ rfl (fun i' hi' => hmin i' (hi'.trans hblk))
        simp [s, hm]
      hrecover := hrecover
      rel := rel, hrel_def := fun _ _ => Iff.rfl
      phiA := phiA, hphiA_def := fun _ => Iff.rfl }⟩

private noncomputable def ReducedDecomp.subringDecomp {p : ℕ} [Fact p.Prime] {E : Type*}
    [CommRing E] [Algebra (ZMod p) E] [Fintype E] [IsReduced E]
    (D : ReducedDecomp (p := p) E) (A : Subring E) : SubringDecomp D A :=
  Classical.choice (D.exists_subringDecomp A)

/-- Injectivity of `A ↦ (D.subringDecomp A).phiA`. -/
private lemma ReducedDecomp.phiA_injective {p : ℕ} [Fact p.Prime] {E : Type*}
    [CommRing E] [Algebra (ZMod p) E] [Fintype E] [IsReduced E]
    (D : ReducedDecomp (p := p) E) :
    Function.Injective (fun A : Subring E => (D.subringDecomp A).phiA) := by
  intro A₁ A₂ hphi
  set S₁ := D.subringDecomp A₁
  set S₂ := D.subringDecomp A₂
  have hrel_equiv : ∀ (S : ∀ A, SubringDecomp D A) (A : Subring E),
      (∀ x, (S A).rel x x) ∧ (∀ x y, (S A).rel x y → (S A).rel y x) ∧
      (∀ x y z, (S A).rel x y → (S A).rel y z → (S A).rel x z) := by
    intro S A
    refine ⟨fun x => ((S A).hrel_def x x).mpr ⟨rfl, rfl⟩,
      fun x y h => ?_, fun x y z h1 h2 => ?_⟩
    · rcases ((S A).hrel_def x y).mp h with ⟨hb, hm⟩
      exact ((S A).hrel_def y x).mpr ⟨hb.symm, by rw [← hb]; exact hm.symm⟩
    · rcases ((S A).hrel_def x y).mp h1 with ⟨hb1, hm1⟩
      rcases ((S A).hrel_def y z).mp h2 with ⟨hb2, hm2⟩
      exact ((S A).hrel_def x z).mpr ⟨hb1.trans hb2, hm1.trans (hb1 ▸ hm2)⟩
  have hrel_iff : ∀ x y : D.Idx, S₁.rel x y ↔ S₂.rel x y := by
    intro x y
    have hmem : ∀ (A : Subring E), (D.subringDecomp A).rel x y ↔
        ∀ v ∈ (D.subringDecomp A).phiA, v x = v y := by
      intro A
      constructor
      · intro hxy v hv; exact ((D.subringDecomp A).hphiA_def v).mp hv x y hxy
      · intro hall
        by_contra hnot
        let v : D.Idx → ZMod p := fun z => if (D.subringDecomp A).rel x z then 1 else 0
        have hv : v ∈ (D.subringDecomp A).phiA := by
          rw [(D.subringDecomp A).hphiA_def]
          intro u w huw
          have heq := hrel_equiv D.subringDecomp A
          have hiff : (D.subringDecomp A).rel x u ↔ (D.subringDecomp A).rel x w :=
            ⟨fun h => heq.2.2 x u w h huw, fun h => heq.2.2 x w u h (heq.2.1 u w huw)⟩
          simp [v, hiff]
        have hxy := hall v hv
        have hxx : (D.subringDecomp A).rel x x := (hrel_equiv D.subringDecomp A).1 x
        simp only [v, hxx, ite_true, hnot, ite_false] at hxy
        exact one_ne_zero hxy
    dsimp only at hphi
    rw [hmem A₁, hmem A₂, hphi]
  have hblk_iff : ∀ i i' : Fin D.m,
      S₁.blockOf i = S₁.blockOf i' ↔ S₂.blockOf i = S₂.blockOf i' := by
    intro i i'
    have hex : ∀ (A : Subring E), (D.subringDecomp A).blockOf i = (D.subringDecomp A).blockOf i' ↔
        ∃ (a : Fin (D.f i)) (b : Fin (D.f i')), (D.subringDecomp A).rel ⟨i, a⟩ ⟨i', b⟩ := by
      intro A
      set S := D.subringDecomp A
      constructor
      · intro hb
        have hd_pos := S.hd_pos (S.blockOf i)
        have hd_le : S.d (S.blockOf i) ≤ D.f i' := Nat.le_of_dvd (D.f_pos i') (hb ▸ S.hd_dvd i')
        let a : Fin (D.f i) := ⟨0, D.f_pos i⟩
        let u := (0 + S.s i) % S.d (S.blockOf i)
        have hu : u < S.d (S.blockOf i) := Nat.mod_lt _ hd_pos
        have hcnt := card_fin_mod_eq hd_pos (hb ▸ S.hd_dvd i') hu (s := S.s i')
        have hpos : 0 < (Finset.univ.filter (fun b : Fin (D.f i') =>
            (b.val + S.s i') % S.d (S.blockOf i) = u)).card := by
          rw [hcnt]
          exact Nat.div_pos hd_le hd_pos
        obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp hpos
        refine ⟨a, b, (S.hrel_def ⟨i, a⟩ ⟨i', b⟩).mpr ⟨hb, ?_⟩⟩
        exact (Finset.mem_filter.mp hb_mem).2.symm
      · rintro ⟨a, b, hab⟩
        exact ((S.hrel_def ⟨i, a⟩ ⟨i', b⟩).mp hab).1
    rw [hex A₁, hex A₂]
    exact exists_congr fun a => exists_congr fun b => hrel_iff ⟨i, a⟩ ⟨i', b⟩
  have hd_eq : ∀ i₀ : Fin D.m, (∀ i', S₁.blockOf i' = S₁.blockOf i₀ → i₀ ≤ i') →
      S₁.d (S₁.blockOf i₀) = S₂.d (S₂.blockOf i₀) := by
    intro i₀ hmin1
    have hmin2 : ∀ i', S₂.blockOf i' = S₂.blockOf i₀ → i₀ ≤ i' := fun i' hi' =>
      hmin1 i' ((hblk_iff i' i₀).mpr hi')
    have hs1 : S₁.s i₀ = 0 := S₁.hmin_zero (S₁.blockOf i₀) i₀ rfl hmin1
    have hs2 : S₂.s i₀ = 0 := S₂.hmin_zero (S₂.blockOf i₀) i₀ rfl hmin2
    have hfilt : Finset.univ.filter (fun x : Fin (D.f i₀) => (x.val + S₁.s i₀) % S₁.d (S₁.blockOf i₀) = 0) =
        Finset.univ.filter (fun x : Fin (D.f i₀) => (x.val + S₂.s i₀) % S₂.d (S₂.blockOf i₀) = 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : S₁.rel ⟨i₀, ⟨0, D.f_pos i₀⟩⟩ ⟨i₀, x⟩ ↔
          (x.val + S₁.s i₀) % S₁.d (S₁.blockOf i₀) = 0 := by
        rw [S₁.hrel_def]
        simp [hs1, eq_comm]
      have h2 : S₂.rel ⟨i₀, ⟨0, D.f_pos i₀⟩⟩ ⟨i₀, x⟩ ↔
          (x.val + S₂.s i₀) % S₂.d (S₂.blockOf i₀) = 0 := by
        rw [S₂.hrel_def]
        simp [hs2, eq_comm]
      rw [← h1, ← h2, hrel_iff]
    have hc1 := card_fin_mod_eq (S₁.hd_pos (S₁.blockOf i₀)) (S₁.hd_dvd i₀)
      (S₁.hd_pos (S₁.blockOf i₀)) (s := S₁.s i₀)
    have hc2 := card_fin_mod_eq (S₂.hd_pos (S₂.blockOf i₀)) (S₂.hd_dvd i₀)
      (S₂.hd_pos (S₂.blockOf i₀)) (s := S₂.s i₀)
    have hdiv_eq : D.f i₀ / S₁.d (S₁.blockOf i₀) = D.f i₀ / S₂.d (S₂.blockOf i₀) := by
      rw [← hc1, ← hc2, hfilt]
    have hm1 : D.f i₀ / S₁.d (S₁.blockOf i₀) * S₁.d (S₁.blockOf i₀) = D.f i₀ :=
      Nat.div_mul_cancel (S₁.hd_dvd i₀)
    have hm2 : D.f i₀ / S₂.d (S₂.blockOf i₀) * S₂.d (S₂.blockOf i₀) = D.f i₀ :=
      Nat.div_mul_cancel (S₂.hd_dvd i₀)
    have hq_pos : 0 < D.f i₀ / S₁.d (S₁.blockOf i₀) :=
      Nat.div_pos (Nat.le_of_dvd (D.f_pos i₀) (S₁.hd_dvd i₀)) (S₁.hd_pos (S₁.blockOf i₀))
    rw [← hdiv_eq] at hm2
    exact Nat.eq_of_mul_eq_mul_left hq_pos (hm1.trans hm2.symm)
  have hs_eq : ∀ i₀ i : Fin D.m, S₁.blockOf i = S₁.blockOf i₀ →
      (∀ i', S₁.blockOf i' = S₁.blockOf i₀ → i₀ ≤ i') → S₁.s i = S₂.s i := by
    intro i₀ i hblk1 hmin1
    have hblk2 : S₂.blockOf i = S₂.blockOf i₀ := (hblk_iff i i₀).mp hblk1
    have hmin2 : ∀ i', S₂.blockOf i' = S₂.blockOf i₀ → i₀ ≤ i' := fun i' hi' =>
      hmin1 i' ((hblk_iff i' i₀).mpr hi')
    have hs01 : S₁.s i₀ = 0 := S₁.hmin_zero _ i₀ rfl hmin1
    have hs02 : S₂.s i₀ = 0 := S₂.hmin_zero _ i₀ rfl hmin2
    have hdeq : S₁.d (S₁.blockOf i₀) = S₂.d (S₂.blockOf i₀) := hd_eq i₀ hmin1
    set d0 := S₁.d (S₁.blockOf i₀)
    have hd0_pos : 0 < d0 := S₁.hd_pos (S₁.blockOf i₀)
    have hs1_lt : S₁.s i < d0 := by change S₁.s i < S₁.d (S₁.blockOf i₀); rw [← hblk1]; exact S₁.hs_lt i
    have hs2_lt : S₂.s i < d0 := by rw [hdeq, ← hblk2]; exact S₂.hs_lt i
    have hle_f : d0 ≤ D.f i := Nat.le_of_dvd (D.f_pos i) (by change S₁.d (S₁.blockOf i₀) ∣ D.f i; rw [← hblk1]; exact S₁.hd_dvd i)
    let xval := (d0 - S₁.s i) % d0
    have hxlt : xval < D.f i := lt_of_lt_of_le (Nat.mod_lt _ hd0_pos) hle_f
    let x : Fin (D.f i) := ⟨xval, hxlt⟩
    have hr1 : S₁.rel ⟨i₀, ⟨0, D.f_pos i₀⟩⟩ ⟨i, x⟩ := by
      rw [S₁.hrel_def]
      refine ⟨hblk1.symm, ?_⟩
      simp only [hs01, add_zero, Nat.zero_mod]
      change 0 = (xval + S₁.s i) % d0
      have h1 : (xval + S₁.s i) % d0 = ((d0 - S₁.s i) + S₁.s i) % d0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, Nat.sub_add_cancel (le_of_lt hs1_lt), Nat.mod_self]
    have hr2 : S₂.rel ⟨i₀, ⟨0, D.f_pos i₀⟩⟩ ⟨i, x⟩ := (hrel_iff _ _).mp hr1
    have hm2 := ((S₂.hrel_def _ _).mp hr2).2
    simp only [hs02, add_zero, Nat.zero_mod] at hm2
    have hm2' : (xval + S₂.s i) % d0 = 0 := by rw [hdeq]; exact hm2.symm
    have h2 : ((d0 - S₁.s i) + S₂.s i) % d0 = 0 := by
      rw [Nat.add_mod, ← Nat.mod_mod (d0 - S₁.s i) d0, ← Nat.add_mod]
      exact hm2'
    by_cases hle12 : S₁.s i ≤ S₂.s i
    · have hlt : S₂.s i - S₁.s i < d0 := by omega
      have : (d0 - S₁.s i) + S₂.s i = d0 + (S₂.s i - S₁.s i) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at h2
      omega
    · have hlt : d0 - S₁.s i + S₂.s i < d0 := by omega
      rw [Nat.mod_eq_of_lt hlt] at h2
      omega
  have hle_sub : ∀ x : E, x ∈ A₁ → x ∈ A₂ := by
    intro x hx1
    have hex_blk2 : ∀ j₂ : Fin S₂.t, ∃ z : A₂,
        (S₂.a j₂).1 * z.1 = z.1 ∧ ∀ i : Fin D.m, S₂.blockOf i = j₂ → z.1 * D.e i = D.e i * x := by
      intro j₂
      have hne_blk : (Finset.univ.filter (fun i : Fin D.m => S₂.blockOf i = j₂)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall0 : ∀ i : Fin D.m, (S₂.a j₂).1 * D.e i = 0 := by
          intro i
          apply S₂.hblock_zero i j₂
          intro heq
          have : i ∈ Finset.univ.filter (fun i : Fin D.m => S₂.blockOf i = j₂) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩
          rw [hempty] at this; exact Finset.notMem_empty i this
        have ha0 : (S₂.a j₂).1 = 0 := by
          calc (S₂.a j₂).1 = (S₂.a j₂).1 * 1 := (mul_one _).symm
            _ = (S₂.a j₂).1 * ∑ i : Fin D.m, D.e i := by rw [D.hsum]
            _ = ∑ i : Fin D.m, (S₂.a j₂).1 * D.e i := Finset.mul_sum _ _ _
            _ = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
        exact S₂.hane j₂ (Subtype.ext ha0)
      let filt2 := Finset.univ.filter (fun i : Fin D.m => S₂.blockOf i = j₂)
      let i₀ := filt2.min' hne_blk
      have hi₀_blk2 : S₂.blockOf i₀ = j₂ := (Finset.mem_filter.mp (Finset.min'_mem filt2 hne_blk)).2
      have hmin2 : ∀ i', S₂.blockOf i' = S₂.blockOf i₀ → i₀ ≤ i' := fun i' hi' =>
        Finset.min'_le _ i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'.trans hi₀_blk2⟩)
      have hmin1 : ∀ i', S₁.blockOf i' = S₁.blockOf i₀ → i₀ ≤ i' := fun i' hi' =>
        hmin2 i' ((hblk_iff i' i₀).mp hi')
      have hdeq : S₁.d (S₁.blockOf i₀) = S₂.d (S₂.blockOf i₀) := hd_eq i₀ hmin1
      letI := cornerCommRing (D.hsq i₀)
      obtain ⟨hd1, ψ1, _, _, hx1_rec, _⟩ := S₁.hrecover i₀ i₀ rfl hmin1
      obtain ⟨hx0_1, _⟩ := hx1_rec x hx1
      have hx0_2 : (⟨D.e i₀ * x, by rw [← mul_assoc, ← sq, D.hsq i₀]⟩ : Corner E (D.e i₀)) ∈
          D.canonSubfield i₀ (S₂.d (S₂.blockOf i₀)) := hdeq ▸ hx0_1
      obtain ⟨hd2, ψ2_0, hψ2_self, _, _, hψ2_surj⟩ := S₂.hrecover i₀ i₀ rfl hmin2
      obtain ⟨z, hz_a, hz_i0, _⟩ := hψ2_surj ⟨⟨D.e i₀ * x, _⟩, hx0_2⟩
      refine ⟨z, hi₀_blk2 ▸ hz_a, ?_⟩
      intro i hi_blk2
      have hi_blk2' : S₂.blockOf i = S₂.blockOf i₀ := hi_blk2.trans hi₀_blk2.symm
      have hi_blk1' : S₁.blockOf i = S₁.blockOf i₀ := (hblk_iff i i₀).mpr hi_blk2'
      letI := cornerCommRing (D.hsq i)
      obtain ⟨hd1i, ψ1i, h1_self, h1_enc, h1_mem, _⟩ := S₁.hrecover i₀ i hi_blk1' hmin1
      obtain ⟨hd2i, ψ2i, h2_self, h2_enc, h2_mem, _⟩ := S₂.hrecover i₀ i hi_blk2' hmin2
      obtain ⟨hx0_z, hψ2_z⟩ := h2_mem z.1 z.2
      have hz_eq0 : (⟨⟨D.e i₀ * z.1, by rw [← mul_assoc, ← sq, D.hsq i₀]⟩, hx0_z⟩ :
          D.canonSubfield i₀ (S₂.d (S₂.blockOf i₀))) = ⟨⟨D.e i₀ * x, _⟩, hx0_2⟩ := by
        apply Subtype.ext; apply Subtype.ext
        change D.e i₀ * z.1 = D.e i₀ * x
        rw [mul_comm, hz_i0]
      have hz_i_eq : z.1 * D.e i = (ψ2i ⟨⟨D.e i₀ * x, _⟩, hx0_2⟩).1 := by
        rw [mul_comm, ← hz_eq0]
        exact (congrArg Subtype.val hψ2_z).symm
      rw [hz_i_eq]
      by_cases hii₀ : i = i₀
      · rw [h2_self hii₀, hii₀]
      · have hsi : S₁.s i = S₂.s i := hs_eq i₀ i hi_blk1' hmin1
        obtain ⟨hx0_1', hψ1_x⟩ := h1_mem x hx1
        have h12 : (D.encodeHom i₀ i (S₁.d (S₁.blockOf i₀)) hd1i ψ1i).val =
            (D.encodeHom i₀ i (S₂.d (S₂.blockOf i₀)) hd2i ψ2i).val := by
          rw [← h1_enc hii₀, ← h2_enc hii₀, hsi]
        have hgen : ∀ (d₁ d₂ : ℕ) (he : d₁ = d₂)
            (hd₁ : ∃ S : Subring (Corner E (D.e i₀)), Fintype.card S = p ^ d₁)
            (hd₂ : ∃ S : Subring (Corner E (D.e i₀)), Fintype.card S = p ^ d₂)
            (f₁ : D.canonSubfield i₀ d₁ →+* Corner E (D.e i))
            (f₂ : D.canonSubfield i₀ d₂ →+* Corner E (D.e i)),
            (D.encodeHom i₀ i d₁ hd₁ f₁).val = (D.encodeHom i₀ i d₂ hd₂ f₂).val →
            ∀ (u : Corner E (D.e i₀)) (hu₁ : u ∈ D.canonSubfield i₀ d₁)
              (hu₂ : u ∈ D.canonSubfield i₀ d₂),
            (f₂ ⟨u, hu₂⟩).1 = (f₁ ⟨u, hu₁⟩).1 := by
          rintro d₁ _ rfl hd₁ hd₂ f₁ f₂ hval u hu₁ hu₂
          have hfin : D.encodeHom i₀ i d₁ hd₁ f₁ = D.encodeHom i₀ i d₁ hd₁ f₂ := by
            ext; exact hval
          have hf : f₁ = f₂ := (D.encodeHom i₀ i d₁ hd₁).injective hfin
          subst hf; rfl
        rw [hgen _ _ hdeq hd1i hd2i ψ1i ψ2i h12 _ hx0_1' hx0_2]
        exact congrArg Subtype.val hψ1_x
    choose z hz_a hz_e using hex_blk2
    let zsum : A₂ := ∑ j₂ : Fin S₂.t, z j₂
    have hzsum_eq : (zsum : E) = x := by
      have he_eq : ∀ i : Fin D.m, (zsum : E) * D.e i = D.e i * x := by
        intro i
        rw [show (zsum : E) = ∑ j₂ : Fin S₂.t, (z j₂).1 by simp [zsum]]
        rw [Finset.sum_mul, Finset.sum_eq_single (S₂.blockOf i)]
        · exact hz_e (S₂.blockOf i) i rfl
        · intro j₂ _ hj₂
          calc (z j₂).1 * D.e i = ((S₂.a j₂).1 * (z j₂).1) * D.e i := by rw [hz_a j₂]
            _ = (z j₂).1 * ((S₂.a j₂).1 * D.e i) := by ring
            _ = 0 := by rw [S₂.hblock_zero i j₂ hj₂, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      calc (zsum : E) = (zsum : E) * 1 := (mul_one _).symm
        _ = (zsum : E) * ∑ i : Fin D.m, D.e i := by rw [D.hsum]
        _ = ∑ i : Fin D.m, (zsum : E) * D.e i := Finset.mul_sum _ _ _
        _ = ∑ i : Fin D.m, D.e i * x := Finset.sum_congr rfl (fun i _ => he_eq i)
        _ = (∑ i : Fin D.m, D.e i) * x := (Finset.sum_mul _ _ _).symm
        _ = 1 * x := by rw [D.hsum]
        _ = x := one_mul x
    rw [← hzsum_eq]
    exact zsum.2
  have hge_sub : ∀ x : E, x ∈ A₂ → x ∈ A₁ := by
    intro x hx2
    have hex_blk1 : ∀ j₁ : Fin S₁.t, ∃ z : A₁,
        (S₁.a j₁).1 * z.1 = z.1 ∧ ∀ i : Fin D.m, S₁.blockOf i = j₁ → z.1 * D.e i = D.e i * x := by
      intro j₁
      have hne_blk : (Finset.univ.filter (fun i : Fin D.m => S₁.blockOf i = j₁)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall0 : ∀ i : Fin D.m, (S₁.a j₁).1 * D.e i = 0 := by
          intro i
          apply S₁.hblock_zero i j₁
          intro heq
          have : i ∈ Finset.univ.filter (fun i : Fin D.m => S₁.blockOf i = j₁) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩
          rw [hempty] at this; exact Finset.notMem_empty i this
        have ha0 : (S₁.a j₁).1 = 0 := by
          calc (S₁.a j₁).1 = (S₁.a j₁).1 * 1 := (mul_one _).symm
            _ = (S₁.a j₁).1 * ∑ i : Fin D.m, D.e i := by rw [D.hsum]
            _ = ∑ i : Fin D.m, (S₁.a j₁).1 * D.e i := Finset.mul_sum _ _ _
            _ = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
        exact S₁.hane j₁ (Subtype.ext ha0)
      let filt1 := Finset.univ.filter (fun i : Fin D.m => S₁.blockOf i = j₁)
      let i₀ := filt1.min' hne_blk
      have hi₀_blk1 : S₁.blockOf i₀ = j₁ := (Finset.mem_filter.mp (Finset.min'_mem filt1 hne_blk)).2
      have hmin1 : ∀ i', S₁.blockOf i' = S₁.blockOf i₀ → i₀ ≤ i' := fun i' hi' =>
        Finset.min'_le _ i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'.trans hi₀_blk1⟩)
      have hmin2 : ∀ i', S₂.blockOf i' = S₂.blockOf i₀ → i₀ ≤ i' := fun i' hi' =>
        hmin1 i' ((hblk_iff i' i₀).mpr hi')
      have hdeq : S₁.d (S₁.blockOf i₀) = S₂.d (S₂.blockOf i₀) := hd_eq i₀ hmin1
      letI := cornerCommRing (D.hsq i₀)
      obtain ⟨hd2, ψ2, _, _, hx2_rec, _⟩ := S₂.hrecover i₀ i₀ rfl hmin2
      obtain ⟨hx0_2, _⟩ := hx2_rec x hx2
      have hx0_1 : (⟨D.e i₀ * x, by rw [← mul_assoc, ← sq, D.hsq i₀]⟩ : Corner E (D.e i₀)) ∈
          D.canonSubfield i₀ (S₁.d (S₁.blockOf i₀)) := hdeq.symm ▸ hx0_2
      obtain ⟨hd1, ψ1_0, _, _, _, hψ1_surj⟩ := S₁.hrecover i₀ i₀ rfl hmin1
      obtain ⟨z, hz_a, hz_i0, _⟩ := hψ1_surj ⟨⟨D.e i₀ * x, _⟩, hx0_1⟩
      refine ⟨z, hi₀_blk1 ▸ hz_a, ?_⟩
      intro i hi_blk1
      have hi_blk1' : S₁.blockOf i = S₁.blockOf i₀ := hi_blk1.trans hi₀_blk1.symm
      have hi_blk2' : S₂.blockOf i = S₂.blockOf i₀ := (hblk_iff i i₀).mp hi_blk1'
      letI := cornerCommRing (D.hsq i)
      obtain ⟨hd1i, ψ1i, h1_self, h1_enc, h1_mem, _⟩ := S₁.hrecover i₀ i hi_blk1' hmin1
      obtain ⟨hd2i, ψ2i, h2_self, h2_enc, h2_mem, _⟩ := S₂.hrecover i₀ i hi_blk2' hmin2
      obtain ⟨hx0_z, hψ1_z⟩ := h1_mem z.1 z.2
      have hz_eq0 : (⟨⟨D.e i₀ * z.1, by rw [← mul_assoc, ← sq, D.hsq i₀]⟩, hx0_z⟩ :
          D.canonSubfield i₀ (S₁.d (S₁.blockOf i₀))) = ⟨⟨D.e i₀ * x, _⟩, hx0_1⟩ := by
        apply Subtype.ext; apply Subtype.ext
        change D.e i₀ * z.1 = D.e i₀ * x
        rw [mul_comm, hz_i0]
      have hz_i_eq : z.1 * D.e i = (ψ1i ⟨⟨D.e i₀ * x, _⟩, hx0_1⟩).1 := by
        rw [mul_comm, ← hz_eq0]
        exact (congrArg Subtype.val hψ1_z).symm
      rw [hz_i_eq]
      by_cases hii₀ : i = i₀
      · rw [h1_self hii₀, hii₀]
      · have hsi : S₁.s i = S₂.s i := hs_eq i₀ i hi_blk1' hmin1
        obtain ⟨hx0_2', hψ2_x⟩ := h2_mem x hx2
        have h12 : (D.encodeHom i₀ i (S₂.d (S₂.blockOf i₀)) hd2i ψ2i).val =
            (D.encodeHom i₀ i (S₁.d (S₁.blockOf i₀)) hd1i ψ1i).val := by
          rw [← h1_enc hii₀, ← h2_enc hii₀, hsi]
        have hgen : ∀ (d₁ d₂ : ℕ) (he : d₁ = d₂)
            (hd₁ : ∃ S : Subring (Corner E (D.e i₀)), Fintype.card S = p ^ d₁)
            (hd₂ : ∃ S : Subring (Corner E (D.e i₀)), Fintype.card S = p ^ d₂)
            (f₁ : D.canonSubfield i₀ d₁ →+* Corner E (D.e i))
            (f₂ : D.canonSubfield i₀ d₂ →+* Corner E (D.e i)),
            (D.encodeHom i₀ i d₁ hd₁ f₁).val = (D.encodeHom i₀ i d₂ hd₂ f₂).val →
            ∀ (u : Corner E (D.e i₀)) (hu₁ : u ∈ D.canonSubfield i₀ d₁)
              (hu₂ : u ∈ D.canonSubfield i₀ d₂),
            (f₂ ⟨u, hu₂⟩).1 = (f₁ ⟨u, hu₁⟩).1 := by
          rintro d₁ _ rfl hd₁ hd₂ f₁ f₂ hval u hu₁ hu₂
          have hfin : D.encodeHom i₀ i d₁ hd₁ f₁ = D.encodeHom i₀ i d₁ hd₁ f₂ := by
            ext; exact hval
          have hf : f₁ = f₂ := (D.encodeHom i₀ i d₁ hd₁).injective hfin
          subst hf; rfl
        rw [hgen _ _ hdeq.symm hd2i hd1i ψ2i ψ1i h12 _ hx0_2' hx0_1]
        exact congrArg Subtype.val hψ2_x
    choose z hz_a hz_e using hex_blk1
    let zsum : A₁ := ∑ j₁ : Fin S₁.t, z j₁
    have hzsum_eq : (zsum : E) = x := by
      have he_eq : ∀ i : Fin D.m, (zsum : E) * D.e i = D.e i * x := by
        intro i
        rw [show (zsum : E) = ∑ j₁ : Fin S₁.t, (z j₁).1 by simp [zsum]]
        rw [Finset.sum_mul, Finset.sum_eq_single (S₁.blockOf i)]
        · exact hz_e (S₁.blockOf i) i rfl
        · intro j₁ _ hj₁
          calc (z j₁).1 * D.e i = ((S₁.a j₁).1 * (z j₁).1) * D.e i := by rw [hz_a j₁]
            _ = (z j₁).1 * ((S₁.a j₁).1 * D.e i) := by ring
            _ = 0 := by rw [S₁.hblock_zero i j₁ hj₁, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      calc (zsum : E) = (zsum : E) * 1 := (mul_one _).symm
        _ = (zsum : E) * ∑ i : Fin D.m, D.e i := by rw [D.hsum]
        _ = ∑ i : Fin D.m, (zsum : E) * D.e i := Finset.mul_sum _ _ _
        _ = ∑ i : Fin D.m, D.e i * x := Finset.sum_congr rfl (fun i _ => he_eq i)
        _ = (∑ i : Fin D.m, D.e i) * x := (Finset.sum_mul _ _ _).symm
        _ = 1 * x := by rw [D.hsum]
        _ = x := one_mul x
    rw [← hzsum_eq]
    exact zsum.2
  exact le_antisymm hle_sub hge_sub

/-- Block size `k j = (∑_{blockOf i = j} f i) / d j` of each idempotent block of `A`. -/
private noncomputable def SubringDecomp.k {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) (j : Fin S.t) : ℕ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin D.m => S.blockOf i = j), D.f i) / S.d j

private lemma SubringDecomp.d_mul_k {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) (j : Fin S.t) :
    S.d j * S.k j = ∑ i ∈ Finset.univ.filter (fun i : Fin D.m => S.blockOf i = j), D.f i := by
  unfold SubringDecomp.k
  have hdvd : S.d j ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin D.m => S.blockOf i = j), D.f i := by
    apply Finset.dvd_sum
    intro i hi
    have hb : S.blockOf i = j := (Finset.mem_filter.mp hi).2
    rw [← hb]
    exact S.hd_dvd i
  exact Nat.mul_div_cancel' hdvd

private lemma SubringDecomp.block_nonempty {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) (j : Fin S.t) :
    (Finset.univ.filter (fun i : Fin D.m => S.blockOf i = j)).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hall0 : ∀ i : Fin D.m, (S.a j).1 * D.e i = 0 := by
    intro i
    apply S.hblock_zero i j
    intro heq
    have : i ∈ Finset.univ.filter (fun i : Fin D.m => S.blockOf i = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩
    rw [hempty] at this; exact Finset.notMem_empty i this
  have ha0 : (S.a j).1 = 0 := by
    calc (S.a j).1 = (S.a j).1 * 1 := (mul_one _).symm
      _ = (S.a j).1 * ∑ i : Fin D.m, D.e i := by rw [D.hsum]
      _ = ∑ i : Fin D.m, (S.a j).1 * D.e i := Finset.mul_sum _ _ _
      _ = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
  exact S.hane j (Subtype.ext ha0)

private lemma SubringDecomp.k_pos {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) (j : Fin S.t) : 0 < S.k j := by
  obtain ⟨i, hi⟩ := S.block_nonempty j
  have hsum_pos : 0 < ∑ i' ∈ Finset.univ.filter (fun i' : Fin D.m => S.blockOf i' = j), D.f i' :=
    lt_of_lt_of_le (D.f_pos i) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
  have hm := S.d_mul_k j
  by_contra h0
  have hk0 : S.k j = 0 := by omega
  rw [hk0, mul_zero] at hm
  omega

/-- Equivalence classes of `S.rel` on `D.Idx`: for each `j : Fin S.t` and `u : Fin (S.d j)`,
`BlockClass S j u` has cardinality `S.k j`. -/
private abbrev SubringDecomp.BlockClass {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) (j : Fin S.t) (u : Fin (S.d j)) :=
  {x : D.Idx // S.blockOf x.1 = j ∧ (x.2.val + S.s x.1) % S.d j = u.val}

private lemma SubringDecomp.card_blockClass {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) (j : Fin S.t) (u : Fin (S.d j)) :
    Fintype.card (S.BlockClass j u) = S.k j := by
  let filt := Finset.univ.filter (fun i : Fin D.m => S.blockOf i = j)
  let eqv : S.BlockClass j u ≃ Σ i : filt, {x : Fin (D.f i.1) // (x.val + S.s i.1) % S.d j = u.val} :=
    { toFun := fun ⟨⟨i, x⟩, h1, h2⟩ => ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩, ⟨x, h2⟩⟩
      invFun := fun ⟨⟨i, hi⟩, ⟨x, hx⟩⟩ => ⟨⟨i, x⟩, (Finset.mem_filter.mp hi).2, hx⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr eqv, Fintype.card_sigma]
  have hterm : ∀ i : filt,
      Fintype.card {x : Fin (D.f i.1) // (x.val + S.s i.1) % S.d j = u.val} = D.f i.1 / S.d j := by
    intro i
    rw [Fintype.card_subtype]
    have hb : S.blockOf i.1 = j := (Finset.mem_filter.mp i.2).2
    exact card_fin_mod_eq (S.hd_pos j) (hb ▸ S.hd_dvd i.1) u.isLt
  simp only [hterm]
  have hsum_eq : ∑ i : filt, D.f i.1 / S.d j = ∑ i ∈ filt, D.f i / S.d j :=
    Finset.sum_attach filt (fun i => D.f i / S.d j)
  rw [hsum_eq]
  have hmul : S.d j * ∑ i ∈ filt, D.f i / S.d j = S.d j * S.k j := by
    rw [Finset.mul_sum, S.d_mul_k j]
    apply Finset.sum_congr rfl
    intro i hi
    have hb : S.blockOf i = j := (Finset.mem_filter.mp hi).2
    exact Nat.mul_div_cancel' (hb ▸ S.hd_dvd i)
  exact Nat.eq_of_mul_eq_mul_left (S.hd_pos j) hmul

/-- Decomposition of `D.Idx` into the equivalence classes `BlockClass S j u`. -/
private def SubringDecomp.idxEquiv {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) :
    D.Idx ≃ Σ j : Fin S.t, Σ u : Fin (S.d j), S.BlockClass j u where
  toFun x :=
    ⟨S.blockOf x.1,
     ⟨(x.2.val + S.s x.1) % S.d (S.blockOf x.1), Nat.mod_lt _ (S.hd_pos _)⟩,
     ⟨x, rfl, rfl⟩⟩
  invFun y := y.2.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, u, ⟨x, h1, h2⟩⟩
    cases h1
    have hu : (⟨(x.2.val + S.s x.1) % S.d (S.blockOf x.1), Nat.mod_lt _ (S.hd_pos _)⟩ : Fin (S.d (S.blockOf x.1))) = u :=
      Fin.ext h2
    cases hu
    rfl

private lemma SubringDecomp.finrank_A_eq {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) :
    Module.finrank (ZMod p) (subringToZModSubmodule (p := p) A) = ∑ j : Fin S.t, S.d j := by
  letI : Algebra (ZMod p) A := subringZModAlgebra (p := p) A
  letI : ∀ j, CommRing (Corner A (S.a j)) := fun j => cornerCommRing (S.hasq j)
  letI : ∀ j, Algebra (ZMod p) (Corner A (S.a j)) := fun j => cornerAlgebra (S.hasq j)
  let e2 : A ≃ (∀ j : Fin S.t, Corner A (S.a j)) :=
    { toFun := fun x j => ⟨S.a j * x, by rw [← mul_assoc, ← sq, S.hasq j]⟩
      invFun := fun v => ∑ j : Fin S.t, (v j).1
      left_inv := fun x => by
        dsimp only; rw [← Finset.sum_mul, S.hasum, one_mul]
      right_inv := fun v => by
        funext j; apply Subtype.ext
        change S.a j * (∑ k : Fin S.t, (v k).1) = (v j).1
        rw [Finset.mul_sum, Finset.sum_eq_single j]
        · exact (v j).2
        · intro k _ hkj; rw [← (v k).2, ← mul_assoc, S.haorth j k (Ne.symm hkj), zero_mul]
        · intro hj; exact (hj (Finset.mem_univ j)).elim }
  have hc1 : Fintype.card (subringToZModSubmodule (p := p) A) =
      p ^ Module.finrank (ZMod p) (subringToZModSubmodule (p := p) A) := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := subringToZModSubmodule (p := p) A)
    rwa [ZMod.card] at this
  have hc2 : Fintype.card (subringToZModSubmodule (p := p) A) = p ^ (∑ j : Fin S.t, S.d j) := by
    have h0 : Fintype.card (subringToZModSubmodule (p := p) A) = Fintype.card A :=
      Fintype.card_congr (Equiv.refl _)
    rw [h0, Fintype.card_congr e2, Fintype.card_pi]
    have hcj : ∀ j : Fin S.t, Fintype.card (Corner A (S.a j)) = p ^ S.d j := fun j => by
      have := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner A (S.a j))
      rwa [ZMod.card, S.hd_eq j] at this
    rw [Finset.prod_congr rfl (fun j _ => hcj j), Finset.prod_pow_eq_pow_sum]
  exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) (hc1.symm.trans hc2)

private lemma sigma_fin_ext {t : ℕ} {d : Fin t → ℕ} {j₁ j₂ : Fin t}
    {u₁ : Fin (d j₁)} {u₂ : Fin (d j₂)} (hj : j₁ = j₂) (hu : u₁.val = u₂.val) :
    (⟨j₁, u₁⟩ : Σ j, Fin (d j)) = ⟨j₂, u₂⟩ := by
  cases hj; congr 1; exact Fin.ext hu

private lemma SubringDecomp.finrank_phiA_eq {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) :
    Module.finrank (ZMod p) (subringToZModSubmodule (p := p) S.phiA) = ∑ j : Fin S.t, S.d j := by
  let Q := Σ j : Fin S.t, Fin (S.d j)
  let eQ : subringToZModSubmodule (p := p) S.phiA ≃ₗ[ZMod p] (Q → ZMod p) :=
    { toFun := fun v q =>
        have hne : Nonempty (S.BlockClass q.1 q.2) := by
          have hc := S.card_blockClass q.1 q.2
          have hpos := S.k_pos q.1
          exact Fintype.card_pos_iff.mp (hc ▸ hpos)
        v.1 (Classical.arbitrary (S.BlockClass q.1 q.2)).1
      invFun := fun w =>
        ⟨fun x => w ⟨S.blockOf x.1, ⟨(x.2.val + S.s x.1) % S.d (S.blockOf x.1), Nat.mod_lt _ (S.hd_pos _)⟩⟩,
         by
          change (fun x => _) ∈ S.phiA
          rw [S.hphiA_def]
          intro x y hxy
          rcases (S.hrel_def x y).mp hxy with ⟨h1, h2⟩
          congr 1
          exact sigma_fin_ext h1 (by change (x.2.val + S.s x.1) % S.d (S.blockOf x.1) =
            (y.2.val + S.s y.1) % S.d (S.blockOf y.1); rw [← h1]; exact h2)⟩
      left_inv := fun v => by
        apply Subtype.ext; ext x
        dsimp only
        have hne : Nonempty (S.BlockClass (S.blockOf x.1)
            ⟨(x.2.val + S.s x.1) % S.d (S.blockOf x.1), Nat.mod_lt _ (S.hd_pos _)⟩) :=
          ⟨⟨x, rfl, rfl⟩⟩
        let y := Classical.arbitrary (S.BlockClass (S.blockOf x.1)
            ⟨(x.2.val + S.s x.1) % S.d (S.blockOf x.1), Nat.mod_lt _ (S.hd_pos _)⟩)
        have hrel : S.rel y.1 x := (S.hrel_def y.1 x).mpr ⟨y.2.1, by rw [y.2.1]; exact y.2.2⟩
        exact (S.hphiA_def v.1).mp v.2 y.1 x hrel
      right_inv := fun w => by
        ext ⟨j, u⟩
        dsimp only
        have hne : Nonempty (S.BlockClass j u) :=
          Fintype.card_pos_iff.mp ((S.card_blockClass j u) ▸ S.k_pos j)
        let y := Classical.arbitrary (S.BlockClass j u)
        have h1 : S.blockOf y.1.1 = j := y.2.1
        have h2 : (y.1.2.val + S.s y.1.1) % S.d j = u.val := y.2.2
        congr 1
        exact sigma_fin_ext h1 (by change (y.1.2.val + S.s y.1.1) % S.d (S.blockOf y.1.1) = u.val; rw [h1]; exact h2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [eQ.finrank_eq, Module.finrank_pi_fintype]
  simp [Q, Fintype.card_sigma]

private lemma SubringDecomp.finrank_cornerE {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) (j : Fin S.t) :
    have ha2 : (S.a j).1 ^ 2 = (S.a j).1 := by
      have := congrArg Subtype.val (S.hasq j); simpa [sq] using this
    letI := cornerCommRing ha2
    letI := cornerAlgebra (R := ZMod p) ha2
    Module.finrank (ZMod p) (Corner E (S.a j).1) = S.d j * S.k j := by
  have ha2 : (S.a j).1 ^ 2 = (S.a j).1 := by
    have := congrArg Subtype.val (S.hasq j); simpa [sq] using this
  letI := cornerCommRing ha2
  letI := cornerAlgebra (R := ZMod p) ha2
  letI : ∀ i, CommRing (Corner E (D.e i)) := fun i => cornerCommRing (D.hsq i)
  letI : ∀ i, Algebra (ZMod p) (Corner E (D.e i)) := fun i => cornerAlgebra (D.hsq i)
  let filt := Finset.univ.filter (fun i : Fin D.m => S.blockOf i = j)
  let eqL : Corner E (S.a j).1 ≃ₗ[ZMod p] (∀ i : filt, Corner E (D.e i.1)) :=
    { toFun := fun x i => ⟨D.e i.1 * x.1, by rw [← mul_assoc, ← sq, D.hsq i.1]⟩
      invFun := fun v =>
        ⟨∑ i : filt, (v i).1, by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hb : S.blockOf i.1 = j := (Finset.mem_filter.mp i.2).2
          calc (S.a j).1 * (v i).1 = (S.a j).1 * (D.e i.1 * (v i).1) := by rw [(v i).2]
            _ = ((S.a (S.blockOf i.1)).1 * D.e i.1) * (v i).1 := by rw [hb]; ring
            _ = D.e i.1 * (v i).1 := by rw [S.hblock_eq i.1]
            _ = (v i).1 := (v i).2⟩
      left_inv := fun x => by
        apply Subtype.ext
        change ∑ i : filt, D.e i.1 * x.1 = x.1
        rw [Finset.univ_eq_attach, Finset.sum_attach filt (fun i => D.e i * x.1)]
        have hfull : ∑ i ∈ filt, D.e i * x.1 = ∑ i : Fin D.m, D.e i * x.1 := by
          apply Finset.sum_subset (Finset.subset_univ filt)
          intro i _ hi
          have hne : j ≠ S.blockOf i := by
            intro heq; apply hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩
          calc D.e i * x.1 = D.e i * ((S.a j).1 * x.1) := by rw [x.2]
            _ = ((S.a j).1 * D.e i) * x.1 := by ring
            _ = 0 := by rw [S.hblock_zero i j hne, zero_mul]
        rw [hfull, ← Finset.sum_mul, D.hsum, one_mul]
      right_inv := fun v => by
        funext i; apply Subtype.ext
        change D.e i.1 * ∑ k : filt, (v k).1 = (v i).1
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · exact (v i).2
        · intro k _ hki
          have hne : i.1 ≠ k.1 := fun h => hki (Subtype.ext h.symm)
          rw [← (v k).2, ← mul_assoc, D.horth i.1 k.1 hne, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      map_add' := fun x y => by funext i; exact Subtype.ext (mul_add (D.e i.1) x.1 y.1)
      map_smul' := fun c x => by funext i; exact Subtype.ext (mul_smul_comm c (D.e i.1) x.1) }
  change Module.finrank (ZMod p) (Corner E (S.a j).1) = S.d j * S.k j
  rw [eqL.finrank_eq, Module.finrank_pi_fintype, S.d_mul_k j]
  exact Finset.sum_coe_sort filt (fun i => D.f i)

/-- Helper: given a finite-dimensional vector space `V` over a finite field `F` of dimension `k`
with a 1-dimensional subspace `L` (e.g. `F ∙ 1`), the number of `F`-subspaces `U` with
`L ≤ U ≤ V` and `finrank F V - finrank F U = a` equals `grassCard F (k - 1) (k - 1 - a)`
(when `a ≤ k - 1`, and `0` otherwise). -/
private lemma card_submodules_ge_line {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V]
    (L : Submodule F V) (k a : ℕ) (hk : Module.finrank F V = k) (hL : Module.finrank F L = 1) :
    Fintype.card {U : Submodule F V // L ≤ U ∧ Module.finrank F V - Module.finrank F U = a} =
      if a ≤ k - 1 then grassCard F (k - 1) (k - 1 - a) else 0 := by
  have hqdim : Module.finrank F (V ⧸ L) = k - 1 := by
    have h := Submodule.finrank_quotient_add_finrank L
    omega
  let eQ : (V ⧸ L) ≃ₗ[F] (Fin (k - 1) → F) :=
    (Module.finBasisOfFinrankEq F (V ⧸ L) hqdim).equivFun
  -- Bijection between `{U : Submodule F V // L ≤ U}` and `Submodule F (Fin (k - 1) → F)`.
  let mapSub : {U : Submodule F V // L ≤ U} → Submodule F (Fin (k - 1) → F) :=
    fun U => (U.1.map L.mkQ).map eQ.toLinearMap
  have hfinrank_mapSub : ∀ U : {U : Submodule F V // L ≤ U},
      Module.finrank F (mapSub U) = Module.finrank F U.1 - 1 := by
    intro U
    have h1 : Module.finrank F (mapSub U) = Module.finrank F (U.1.map L.mkQ) :=
      (Submodule.equivMapOfInjective eQ.toLinearMap eQ.injective _).finrank_eq.symm
    rw [h1]
    have hker : LinearMap.ker (L.mkQ.comp U.1.subtype) = L.comap U.1.subtype := by
      ext x; simp [Submodule.Quotient.mk_eq_zero]
    have hker_dim : Module.finrank F (LinearMap.ker (L.mkQ.comp U.1.subtype)) = 1 := by
      rw [hker]
      let eL : L ≃ₗ[F] L.comap U.1.subtype :=
        { toFun := fun x => ⟨⟨x.1, U.2 x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [← eL.finrank_eq, hL]
    have hrk := LinearMap.finrank_range_add_finrank_ker (L.mkQ.comp U.1.subtype)
    have hrg : LinearMap.range (L.mkQ.comp U.1.subtype) = U.1.map L.mkQ := by
      ext y; simp [LinearMap.mem_range, Submodule.mem_map]
    rw [hrg, hker_dim] at hrk
    omega
  have h1_le_dim : ∀ U : {U : Submodule F V // L ≤ U}, 1 ≤ Module.finrank F U.1 := fun U =>
    hL ▸ Submodule.finrank_mono U.2
  have hdim_le_k : ∀ U : {U : Submodule F V // L ≤ U}, Module.finrank F U.1 ≤ k := fun U =>
    hk ▸ Submodule.finrank_le U.1
  split_ifs with ha
  · unfold grassCard
    let fwd : {U : Submodule F V // L ≤ U ∧ Module.finrank F V - Module.finrank F U = a} →
        {W : Submodule F (Fin (k - 1) → F) // Module.finrank F W = k - 1 - a} :=
      fun U => ⟨mapSub ⟨U.1, U.2.1⟩, by
        rw [hfinrank_mapSub ⟨U.1, U.2.1⟩]
        have h1 : 1 ≤ Module.finrank F U.1 := h1_le_dim ⟨U.1, U.2.1⟩
        have h2 : Module.finrank F U.1 ≤ k := hdim_le_k ⟨U.1, U.2.1⟩
        have h3 : k - Module.finrank F U.1 = a := hk ▸ U.2.2
        dsimp only
        omega⟩
    have hbij : Function.Bijective fwd := by
      refine ⟨?_, ?_⟩
      · intro U1 U2 h
        have hm : (U1.1.map L.mkQ).map eQ.toLinearMap = (U2.1.map L.mkQ).map eQ.toLinearMap :=
          congrArg Subtype.val h
        have hmQ : U1.1.map L.mkQ = U2.1.map L.mkQ := by
          ext y
          have hy : eQ y ∈ (U1.1.map L.mkQ).map eQ.toLinearMap ↔
              eQ y ∈ (U2.1.map L.mkQ).map eQ.toLinearMap := by rw [hm]
          simpa [Submodule.mem_map, eQ.injective.eq_iff] using hy
        apply Subtype.ext
        have hcomap : ∀ U : Submodule F V, L ≤ U → (U.map L.mkQ).comap L.mkQ = U := by
          intro U hLU
          ext x
          simp only [Submodule.mem_comap, Submodule.mem_map]
          constructor
          · rintro ⟨y, hyU, hyx⟩
            have hsub : x - y ∈ L := (Submodule.Quotient.eq L).mp hyx.symm
            have := U.add_mem (hLU hsub) hyU
            simpa using this
          · intro hx; exact ⟨x, hx, rfl⟩
        rw [← hcomap U1.1 U1.2.1, ← hcomap U2.1 U2.2.1, hmQ]
      · rintro ⟨W, hW⟩
        let U : Submodule F V := (W.comap eQ.toLinearMap).comap L.mkQ
        have hLU : L ≤ U := by
          intro x hx
          change eQ (Submodule.Quotient.mk x) ∈ W
          rw [(Submodule.Quotient.mk_eq_zero L).mpr hx, map_zero]
          exact W.zero_mem
        have hmapU : mapSub ⟨U, hLU⟩ = W := by
          ext z
          simp only [mapSub, Submodule.mem_map, U, Submodule.mem_comap]
          constructor
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact hx
          · intro hz
            obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective L (eQ.symm z)
            refine ⟨eQ.symm z, ⟨x, ?_, hx⟩, eQ.apply_symm_apply z⟩
            change eQ (L.mkQ x) ∈ W
            rw [show L.mkQ x = eQ.symm z from hx, eQ.apply_symm_apply]
            exact hz
        have hdimU : Module.finrank F V - Module.finrank F U = a := by
          have h1 := hfinrank_mapSub ⟨U, hLU⟩
          rw [hmapU, hW] at h1
          dsimp only at h1
          have h2 : 1 ≤ Module.finrank F U := h1_le_dim ⟨U, hLU⟩
          have h3 : Module.finrank F U ≤ k := hdim_le_k ⟨U, hLU⟩
          have h4 : k - Module.finrank F U = a := by omega
          exact hk.symm ▸ h4
        exact ⟨⟨U, hLU, hdimU⟩, Subtype.ext hmapU⟩
    exact Fintype.card_of_bijective hbij
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun U => ?_⟩
    have h1 : 1 ≤ Module.finrank F U.1 := h1_le_dim ⟨U.1, U.2.1⟩
    have h2 : Module.finrank F U.1 ≤ k := hdim_le_k ⟨U.1, U.2.1⟩
    have h3 : k - Module.finrank F U.1 = a := hk ▸ U.2.2
    omega

private abbrev P2Comp {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Fintype E] {D : ReducedDecomp (p := p) E} {A : Subring E}
    (S : SubringDecomp D A) (c2 : ℕ) :=
  {c : ∀ j : Fin S.t, Fin (S.d j * (S.k j - 1) + 1) //
    (∀ j, S.d j ∣ (c j).val) ∧ ∑ j, (c j).val = c2}

private lemma fiber_p2_pass_quot {p r : ℕ} {B B₂ C : Type}
    [CommRing B] [CommRing B₂] [CommRing C] [Fintype B] [Fintype B₂] [Fintype C]
    (f : B →+* B₂) (hf_surj : Function.Surjective f)
    (hf_ker : ∀ x : B, f x = 0 ↔ ∃ y : B, x = p ^ 2 • y)
    (g : B →+* C) (g₂ : B₂ →+* C) (hg : g₂.comp f = g) (A₀ : Subring C) :
    Fintype.card {T : Subring B // T.toAddSubgroup.index = p ^ r ∧ T.map g = A₀ ∧ ∀ x : B, p ^ 2 • x ∈ T} =
    Fintype.card {T : Subring B₂ // T.toAddSubgroup.index = p ^ r ∧ T.map g₂ = A₀} := by
  have hidx : ∀ T : Subring B₂, (T.comap f).toAddSubgroup.index = T.toAddSubgroup.index := fun T =>
    AddSubgroup.index_comap_of_surjective T.toAddSubgroup (f := f.toAddMonoidHom) hf_surj
  have hmap_comap : ∀ T : Subring B₂, (T.comap f).map f = T := by
    intro T; ext y; simp only [Subring.mem_map, Subring.mem_comap]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => let ⟨x, hx⟩ := hf_surj y; ⟨x, hx.symm ▸ hy, hx⟩⟩
  have hcomap_map : ∀ T : Subring B, (∀ x : B, p ^ 2 • x ∈ T) → (T.map f).comap f = T := by
    intro T hT; ext x; simp only [Subring.mem_comap, Subring.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases (hf_ker (x - y)).mp (by simp [map_sub, hyx]) with ⟨z, hz⟩
      have hmem : x - y ∈ T := hz ▸ hT z
      simpa using T.add_mem hmem hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have hmap_g : ∀ T : Subring B, (T.map f).map g₂ = T.map g := by
    intro T; rw [Subring.map_map, hg]
  let e : {T : Subring B // T.toAddSubgroup.index = p ^ r ∧ T.map g = A₀ ∧ ∀ x : B, p ^ 2 • x ∈ T} ≃
      {T : Subring B₂ // T.toAddSubgroup.index = p ^ r ∧ T.map g₂ = A₀} :=
    { toFun := fun T => ⟨T.1.map f, ⟨by rw [← hidx, hcomap_map T.1 T.2.2.2]; exact T.2.1,
        by rw [hmap_g]; exact T.2.2.1⟩⟩
      invFun := fun T => ⟨T.1.comap f, ⟨by rw [hidx]; exact T.2.1,
        by rw [← hmap_g, hmap_comap]; exact T.2.2,
        fun x => by
          show f (p ^ 2 • x) ∈ T.1
          have : f (p ^ 2 • x) = 0 := (hf_ker _).mpr ⟨x, rfl⟩
          rw [this]; exact T.1.zero_mem⟩⟩
      left_inv := fun T => Subtype.ext (hcomap_map T.1 T.2.2.2)
      right_inv := fun T => Subtype.ext (hmap_comap T.1) }
  exact Fintype.card_congr e

/-- Step A of the `p^2`-exponent fiber inequality: upper bound on `R₂` via Grassmannians. -/
private lemma fiber_p2_lhs_bound {p r : ℕ} [Fact p.Prime]
    {R₂ E : Type} [CommRing R₂] [CommRing E] [Fintype R₂] [Fintype E]
    [Algebra (ZMod p) E] [IsReduced E]
    (D : ReducedDecomp (p := p) E)
    (hr2 : 2 ≤ r)
    (hcardR₂ : Fintype.card R₂ = (p ^ 2) ^ Fintype.card D.Idx)
    (hp2 : (p : R₂) ^ 2 = 0)
    (ρ₂ : R₂ →+* E) (hρ₂_surj : Function.Surjective ρ₂)
    (hρ₂_ker : ∀ x : R₂, ρ₂ x = 0 ↔ (p : R₂) ∣ x)
    (A : Subring E)
    (hrc1 : Fintype.card D.Idx - ∑ j : Fin (D.subringDecomp A).t, (D.subringDecomp A).d j ≤ r) :
    let S := D.subringDecomp A
    let c2 := r - (Fintype.card D.Idx - ∑ j : Fin S.t, S.d j)
    Fintype.card {T : Subring R₂ // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂ = A} ≤
      ∑ c : P2Comp S c2, ∏ j : Fin S.t,
        (grassCard (ZMod p) (S.k j - 1) (S.k j - 1 - (c.1 j).val / S.d j)) ^ S.d j := by
  set S := D.subringDecomp A
  set n := Fintype.card D.Idx
  set c1 := n - ∑ j : Fin S.t, S.d j
  set c2 := r - c1
  have hdimE : Module.finrank (ZMod p) E = n := by
    rw [← D.sum_f_eq_finrank]
    simp [n, Fintype.card_sigma]
  have hcardE : Fintype.card E = p ^ n := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := E)
    rwa [ZMod.card, hdimE] at hc
  have hc1_le : ∑ j : Fin S.t, S.d j ≤ n := by
    rw [← hdimE, ← S.finrank_A_eq]
    exact Submodule.finrank_le _
  have hcardA : Fintype.card A = p ^ (∑ j : Fin S.t, S.d j) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := subringToZModSubmodule (p := p) A)
    rw [ZMod.card, S.finrank_A_eq] at hc
    exact (Fintype.card_congr (Equiv.refl _)).trans hc
  -- Step A: Upper bound LHS via `V(T) := {y : E | μ y ∈ T}` (an `A`-submodule of `E` containing `A` of codim `c2`).
  let μ : E →+ R₂ :=
    { toFun := fun y => (p : R₂) * Function.surjInv hρ₂_surj y
      map_zero' := by
        have h0 : ρ₂ (Function.surjInv hρ₂_surj 0) = 0 := Function.surjInv_eq hρ₂_surj 0
        rcases (hρ₂_ker _).mp h0 with ⟨z, hz⟩
        rw [hz, ← mul_assoc, ← sq, hp2, zero_mul]
      map_add' := fun y₁ y₂ => by
        have h1 : ρ₂ (Function.surjInv hρ₂_surj (y₁ + y₂) -
            (Function.surjInv hρ₂_surj y₁ + Function.surjInv hρ₂_surj y₂)) = 0 := by
          rw [map_sub, map_add, Function.surjInv_eq hρ₂_surj, Function.surjInv_eq hρ₂_surj,
            Function.surjInv_eq hρ₂_surj, sub_self]
        rcases (hρ₂_ker _).mp h1 with ⟨z, hz⟩
        have hmul : (p : R₂) * (Function.surjInv hρ₂_surj (y₁ + y₂) -
            (Function.surjInv hρ₂_surj y₁ + Function.surjInv hρ₂_surj y₂)) = 0 := by
          rw [hz, ← mul_assoc, ← sq, hp2, zero_mul]
        rw [mul_sub, mul_add, sub_eq_zero] at hmul
        exact hmul }
  have hμ_ρ₂ : ∀ x : R₂, μ (ρ₂ x) = (p : R₂) * x := by
    intro x
    have h0 : ρ₂ (Function.surjInv hρ₂_surj (ρ₂ x) - x) = 0 := by
      rw [map_sub, Function.surjInv_eq hρ₂_surj, sub_self]
    rcases (hρ₂_ker _).mp h0 with ⟨z, hz⟩
    have hmul : (p : R₂) * (Function.surjInv hρ₂_surj (ρ₂ x) - x) = 0 := by
      rw [hz, ← mul_assoc, ← sq, hp2, zero_mul]
    rw [mul_sub, sub_eq_zero] at hmul
    exact hmul
  have hμ_mul : ∀ (x : R₂) (y : E), x * μ y = μ (ρ₂ x * y) := by
    intro x y
    obtain ⟨z, rfl⟩ := hρ₂_surj y
    rw [hμ_ρ₂ z, ← map_mul, hμ_ρ₂ (x * z)]
    ring
  have hμ_inj : Function.Injective μ := by
    -- `μ` maps `E` surjectively onto `RingHom.ker ρ₂`, and both have cardinality `p^n`!
    have hker_card : Fintype.card (RingHom.ker ρ₂) = p ^ n := by
      let qE : (R₂ ⧸ (RingHom.ker ρ₂).toAddSubgroup) ≃+ E :=
        (RingHom.quotientKerEquivOfSurjective hρ₂_surj).toAddEquiv
      have hmul : Fintype.card (R₂ ⧸ (RingHom.ker ρ₂).toAddSubgroup) * Fintype.card (RingHom.ker ρ₂) =
          Fintype.card R₂ := by
        have h1 := AddSubgroup.index_mul_card (RingHom.ker ρ₂).toAddSubgroup
        rw [AddSubgroup.index, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card] at h1
        have h2 : Fintype.card (RingHom.ker ρ₂).toAddSubgroup = Fintype.card (RingHom.ker ρ₂) :=
          Fintype.card_congr (Equiv.refl _)
        rwa [h2] at h1
      rw [Fintype.card_congr qE.toEquiv, hcardE, hcardR₂, show (p ^ 2) ^ n = p ^ n * p ^ n by ring] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos n) hmul
    let μ' : E → RingHom.ker ρ₂ := fun y =>
      ⟨μ y, (hρ₂_ker _).mpr ⟨Function.surjInv hρ₂_surj y, rfl⟩⟩
    have hμ'_surj : Function.Surjective μ' := by
      rintro ⟨x, hx⟩
      rcases (hρ₂_ker x).mp hx with ⟨z, rfl⟩
      exact ⟨ρ₂ z, Subtype.ext (hμ_ρ₂ z)⟩
    have hμ'_bij : Function.Bijective μ' :=
      (Fintype.bijective_iff_surjective_and_card μ').mpr ⟨hμ'_surj, hcardE.trans hker_card.symm⟩
    exact fun y₁ y₂ h => hμ'_bij.1 (Subtype.ext h)
  -- Define `V_of_T` sending `T` to a tuple of `A_j`-subspaces `U_j` of `Corner E (S.a j).1` containing `A_j`!
  letI : Algebra (ZMod p) A := subringZModAlgebra (p := p) A
  let ha2 : ∀ j : Fin S.t, (S.a j).1 ^ 2 = (S.a j).1 := fun j => by
    have := congrArg Subtype.val (S.hasq j); simpa [sq] using this
  -- For each `j`, build the `Field` structure on `Corner A (S.a j)` and `Module` structure on `Corner E (S.a j).1`.
  let AjField (j : Fin S.t) : Field (Corner A (S.a j)) :=
    letI := cornerCommRing (S.hasq j)
    ({ exists_pair_ne := ⟨1, 0, fun h => S.hane j (congrArg Subtype.val h)⟩
       mul_comm := mul_comm
       mul_inv_cancel := fun {x} hx => by
         obtain ⟨y, hy1, hy2⟩ := S.hafld j x.1 x.2 (fun h => hx (Subtype.ext h))
         exact ⟨⟨y, hy1⟩, Subtype.ext hy2⟩ } : IsField (Corner A (S.a j))).toField
  let EjMod (j : Fin S.t) :
      letI := AjField j
      letI := cornerCommRing (ha2 j)
      Module (Corner A (S.a j)) (Corner E (S.a j).1) :=
    letI : Field (Corner A (S.a j)) := AjField j
    letI : CommRing (Corner E (S.a j).1) := cornerCommRing (ha2 j)
    { smul := fun c x => ⟨c.1.1 * x.1, by
        have hc2 : (S.a j).1 * c.1.1 = c.1.1 := congrArg Subtype.val c.2
        rw [← mul_assoc, hc2]⟩
      one_smul := fun x => Subtype.ext x.2
      mul_smul := fun c₁ c₂ x => Subtype.ext (mul_assoc c₁.1.1 c₂.1.1 x.1)
      smul_zero := fun c => Subtype.ext (mul_zero c.1.1)
      smul_add := fun c x y => Subtype.ext (mul_add c.1.1 x.1 y.1)
      add_smul := fun c₁ c₂ x => Subtype.ext (add_mul c₁.1.1 c₂.1.1 x.1)
      zero_smul := fun x => Subtype.ext (zero_mul x.1) }
  let LineJ (j : Fin S.t) :
      letI := AjField j
      letI := cornerCommRing (ha2 j)
      letI := EjMod j
      Submodule (Corner A (S.a j)) (Corner E (S.a j).1) :=
    letI := AjField j
    letI := cornerCommRing (ha2 j)
    letI := EjMod j
    Submodule.span (Corner A (S.a j)) {(1 : Corner E (S.a j).1)}
  -- Target type of tuples `(c, U)` on `R₂`:
  let TupleR (c : P2Comp S c2) := ∀ j : Fin S.t,
    letI := AjField j
    letI := cornerCommRing (ha2 j)
    letI := EjMod j
    {U : Submodule (Corner A (S.a j)) (Corner E (S.a j).1) //
      LineJ j ≤ U ∧
      Module.finrank (Corner A (S.a j)) (Corner E (S.a j).1) -
        Module.finrank (Corner A (S.a j)) U = (c.1 j).val / S.d j}
  -- Construct an injection `{T : Subring R₂ // T.index = p^r ∧ T.map ρ₂ = A} ↪ Σ c : Comp, TupleR c`.
  have hcard_Aj : ∀ j : Fin S.t, Fintype.card (Corner A (S.a j)) = p ^ S.d j := by
    intro j
    letI := cornerCommRing (S.hasq j)
    letI := cornerAlgebra (R := ZMod p) (S.hasq j)
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner A (S.a j))
    rw [ZMod.card, S.hd_eq j] at hc
    exact (Fintype.card_congr (Equiv.refl _)).trans hc
  have hdim_Ej : ∀ j : Fin S.t,
      letI := AjField j
      letI := cornerCommRing (ha2 j)
      letI := EjMod j
      Module.finrank (Corner A (S.a j)) (Corner E (S.a j).1) = S.k j := by
    intro j
    letI := AjField j
    letI := cornerCommRing (ha2 j)
    letI := EjMod j
    have hcE : Fintype.card (Corner E (S.a j).1) = p ^ (S.d j * S.k j) := by
      letI := cornerAlgebra (R := ZMod p) (ha2 j)
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner E (S.a j).1)
      rw [ZMod.card, S.finrank_cornerE j] at hc
      exact (Fintype.card_congr (Equiv.refl _)).trans hc
    have hcMod : Fintype.card (Corner E (S.a j).1) =
        (Fintype.card (Corner A (S.a j))) ^ Module.finrank (Corner A (S.a j)) (Corner E (S.a j).1) :=
      Module.card_eq_pow_finrank (K := Corner A (S.a j)) (V := Corner E (S.a j).1)
    rw [hcE, hcard_Aj j, ← pow_mul] at hcMod
    have hmul := (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hcMod
    exact Nat.eq_of_mul_eq_mul_left (S.hd_pos j) hmul.symm
  have hdim_LineJ : ∀ j : Fin S.t,
      letI := AjField j
      letI := cornerCommRing (ha2 j)
      letI := EjMod j
      Module.finrank (Corner A (S.a j)) (LineJ j) = 1 := by
    intro j
    letI := AjField j
    letI := cornerCommRing (ha2 j)
    letI := EjMod j
    exact finrank_span_singleton (fun h => S.hane j (Subtype.ext (congrArg (fun z : Corner E (S.a j).1 => z.1) h)))
  -- Build the injection from `{T : Subring R₂ // ...}` into `Σ c : Comp, TupleR c`!
  have hlhs_le : Fintype.card {T : Subring R₂ // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂ = A} ≤
      Fintype.card (Σ c : P2Comp S c2, TupleR c) := by
    -- For each `T`, define `Uj T j := {x : Corner E (S.a j).1 | μ x.1 ∈ T}`!
    let Uj (T : {T : Subring R₂ // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂ = A}) (j : Fin S.t) :
        letI := AjField j
        letI := cornerCommRing (ha2 j)
        letI := EjMod j
        Submodule (Corner A (S.a j)) (Corner E (S.a j).1) :=
      letI := AjField j
      letI := cornerCommRing (ha2 j)
      letI := EjMod j
      { carrier := {x : Corner E (S.a j).1 | μ x.1 ∈ T.1}
        add_mem' := fun {x y} hx hy => by
          change μ (x.1 + y.1) ∈ T.1; rw [map_add]; exact T.1.add_mem hx hy
        zero_mem' := by change μ 0 ∈ T.1; rw [map_zero]; exact T.1.zero_mem
        smul_mem' := fun c {x} hx => by
          change μ (c.1.1 * x.1) ∈ T.1
          have hcA : c.1.1 ∈ T.1.map ρ₂ := by rw [T.2.2]; exact c.1.2
          rcases hcA with ⟨t, htT, htρ⟩
          rw [← htρ, ← hμ_mul]
          exact T.1.mul_mem htT hx }
    have hLine_le : ∀ T j,
        letI := AjField j
        letI := cornerCommRing (ha2 j)
        letI := EjMod j
        LineJ j ≤ Uj T j := by
      intro T j
      letI := AjField j
      letI := cornerCommRing (ha2 j)
      letI := EjMod j
      refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      change μ (S.a j).1 ∈ T.1
      have haA : (S.a j).1 ∈ T.1.map ρ₂ := by rw [T.2.2]; exact (S.a j).2
      rcases haA with ⟨t, htT, htρ⟩
      rw [← htρ, hμ_ρ₂]
      exact T.1.mul_mem (natCast_mem T.1 p) htT
    have hcard_prod : ∀ T : {T : Subring R₂ // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂ = A},
        ∏ j : Fin S.t, Fintype.card (Uj T j) = p ^ (n - c2) := by
      intro T
      -- First: `|T ∩ ker ρ₂| = ∏ j, |Uj T j|`.
      let eV : {y : E // μ y ∈ T.1} ≃ ∀ j : Fin S.t, Uj T j :=
        { toFun := fun y j =>
            ⟨⟨(S.a j).1 * y.1, by rw [← mul_assoc, ← sq, ha2 j]⟩, by
              change μ ((S.a j).1 * y.1) ∈ T.1
              have haA : (S.a j).1 ∈ T.1.map ρ₂ := by rw [T.2.2]; exact (S.a j).2
              rcases haA with ⟨t, htT, htρ⟩
              rw [← htρ, ← hμ_mul]
              exact T.1.mul_mem htT y.2⟩
          invFun := fun v =>
            ⟨∑ j : Fin S.t, (v j).1.1, by
              rw [map_sum]; exact T.1.toAddSubgroup.sum_mem (fun j _ => (v j).2)⟩
          left_inv := fun y => Subtype.ext (by
            dsimp only
            rw [← Finset.sum_mul]
            have hsum : ∑ j : Fin S.t, (S.a j).1 = 1 := by simpa using congrArg Subtype.val S.hasum
            rw [hsum, one_mul])
          right_inv := fun v => by
            funext j; apply Subtype.ext; apply Subtype.ext
            change (S.a j).1 * ∑ k : Fin S.t, (v k).1.1 = (v j).1.1
            rw [Finset.mul_sum, Finset.sum_eq_single j]
            · exact (v j).1.2
            · intro k _ hkj
              have horth : (S.a j).1 * (S.a k).1 = 0 := by
                simpa using congrArg Subtype.val (S.haorth j k (Ne.symm hkj))
              rw [← (v k).1.2, ← mul_assoc, horth, zero_mul]
            · intro hj; exact (hj (Finset.mem_univ j)).elim }
      rw [← Fintype.card_pi, ← Fintype.card_congr eV]
      -- Second: `|T| = |A| * |{y : E // μ y ∈ T}|`, and `|T| * p ^ r = p ^ (2 * n)`!
      let fT : T.1 →+ A :=
        { toFun := fun x => ⟨ρ₂ x.1, (SetLike.ext_iff.mp T.2.2 (ρ₂ x.1)).mp ⟨x.1, x.2, rfl⟩⟩
          map_zero' := Subtype.ext (map_zero ρ₂)
          map_add' := fun x y => Subtype.ext (map_add ρ₂ x.1 y.1) }
      have hfT_surj : Function.Surjective fT := by
        intro y
        have hy : y.1 ∈ T.1.map ρ₂ := T.2.2.symm ▸ y.2
        rcases hy with ⟨x, hx, hxy⟩
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      have hfT_ker : Fintype.card fT.ker = Fintype.card {y : E // μ y ∈ T.1} := by
        let eK : {y : E // μ y ∈ T.1} ≃ fT.ker :=
          { toFun := fun y => ⟨⟨μ y.1, y.2⟩, Subtype.ext (by
              change ρ₂ (μ y.1) = 0
              exact (hρ₂_ker _).mpr ⟨Function.surjInv hρ₂_surj y.1, rfl⟩)⟩
            invFun := fun x =>
              let h0 : ρ₂ x.1.1 = 0 := congrArg Subtype.val x.2
              let z := Classical.choose ((hρ₂_ker x.1.1).mp h0)
              ⟨ρ₂ z, by
                rw [hμ_ρ₂ z, ← Classical.choose_spec ((hρ₂_ker x.1.1).mp h0)]
                exact x.1.2⟩
            left_inv := fun y => Subtype.ext (hμ_inj (by
              dsimp only
              have h0 : ρ₂ (μ y.1) = 0 := (hρ₂_ker _).mpr ⟨Function.surjInv hρ₂_surj y.1, rfl⟩
              rw [hμ_ρ₂, ← Classical.choose_spec ((hρ₂_ker (μ y.1)).mp h0)]))
            right_inv := fun x => Subtype.ext (Subtype.ext (by
              dsimp only
              have h0 : ρ₂ x.1.1 = 0 := congrArg Subtype.val x.2
              rw [hμ_ρ₂, ← Classical.choose_spec ((hρ₂_ker x.1.1).mp h0)])) }
        exact (Fintype.card_congr eK).symm
      have hmulT := AddSubgroup.index_mul_card fT.ker
      rw [AddSubgroup.index, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, hfT_ker] at hmulT
      have hqT : Fintype.card (T.1 ⧸ fT.ker) = Fintype.card A :=
        Fintype.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective fT hfT_surj).toEquiv
      rw [hqT] at hmulT
      have hcardT0 : Fintype.card T.1 * p ^ r = p ^ (2 * n) := by
        have h1 := AddSubgroup.index_mul_card T.1.toAddSubgroup
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, T.2.1, hcardR₂, mul_comm,
          ← pow_mul] at h1
        have h2 : Fintype.card T.1.toAddSubgroup = Fintype.card T.1 := Fintype.card_congr (Equiv.refl _)
        rwa [h2] at h1
      have hcardT : p ^ (∑ j : Fin S.t, S.d j) * Fintype.card {y : E // μ y ∈ T.1} * p ^ r =
          p ^ (2 * n) := by
        rw [← hcardA, hmulT]; exact hcardT0
      have hexp_eq : p ^ (∑ j : Fin S.t, S.d j) * Fintype.card {y : E // μ y ∈ T.1} * p ^ r =
          p ^ (∑ j : Fin S.t, S.d j) * p ^ (n - c2) * p ^ r := by
        rw [hcardT]
        have hsum_exp : (∑ j : Fin S.t, S.d j) + (n - c2) + r = 2 * n := by
          have hc2_le : c2 ≤ n := by
            have hgeA : p ^ (∑ j : Fin S.t, S.d j) ≤ Fintype.card T.1 := by
              rw [← hmulT, hcardA]
              exact Nat.le_mul_of_pos_right _ (Fintype.card_pos_iff.mpr ⟨⟨0, by simp [T.1.zero_mem]⟩⟩)
            have h2 : p ^ (∑ j : Fin S.t, S.d j) * p ^ r ≤ p ^ (2 * n) := by
              calc p ^ (∑ j : Fin S.t, S.d j) * p ^ r ≤ Fintype.card T.1 * p ^ r :=
                    Nat.mul_le_mul_right _ hgeA
                _ = p ^ (2 * n) := hcardT0
            rw [← pow_add] at h2
            have he2 := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h2
            omega
          omega
        rw [← pow_add, ← pow_add, hsum_exp]
      have hpos1 : 0 < p ^ (∑ j : Fin S.t, S.d j) := pow_pos (Fact.out : p.Prime).pos _
      have hpos2 : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
      exact Nat.eq_of_mul_eq_mul_left hpos1 (Nat.eq_of_mul_eq_mul_right hpos2 hexp_eq)
    -- Map `T` to `(c(T), Uj T)`!
    let cOfT (T : {T : Subring R₂ // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂ = A}) : P2Comp S c2 :=
      let c : Fin S.t → ℕ := fun j =>
        letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
        S.d j * (S.k j - Module.finrank (Corner A (S.a j)) (Uj T j))
      have hc_le : ∀ j, c j < S.d j * (S.k j - 1) + 1 := fun j => by
        letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
        have h1 : 1 ≤ Module.finrank (Corner A (S.a j)) (Uj T j) :=
          (hdim_LineJ j) ▸ Submodule.finrank_mono (hLine_le T j)
        have hle : c j ≤ S.d j * (S.k j - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      ⟨fun j => ⟨c j, hc_le j⟩, by
        refine ⟨fun j => dvd_mul_right _ _, ?_⟩
        · have hcard_Uj : ∀ j : Fin S.t,
              letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
              Fintype.card (Uj T j) = p ^ (S.d j * Module.finrank (Corner A (S.a j)) (Uj T j)) := by
            intro j
            letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
            have hc := Module.card_eq_pow_finrank (K := Corner A (S.a j)) (V := Uj T j)
            rw [hcard_Aj j, ← pow_mul] at hc
            exact (Fintype.card_congr (Equiv.refl _)).trans hc
          have hprod := hcard_prod T
          rw [Finset.prod_congr rfl (fun j _ => hcard_Uj j), Finset.prod_pow_eq_pow_sum] at hprod
          have hsum_u : ∑ j : Fin S.t,
              (letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
               S.d j * Module.finrank (Corner A (S.a j)) (Uj T j)) = n - c2 :=
            (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hprod
          have hsum_dk : ∑ j : Fin S.t, S.d j * S.k j = n := by
            simp only [S.d_mul_k]
            rw [Finset.sum_fiberwise_of_maps_to (g := S.blockOf) (fun _ _ => Finset.mem_univ _),
              D.sum_f_eq_finrank, hdimE]
          have hsum_add : (∑ j : Fin S.t, c j) +
              (∑ j : Fin S.t, (letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
                S.d j * Module.finrank (Corner A (S.a j)) (Uj T j))) = n := by
            rw [← Finset.sum_add_distrib, ← hsum_dk]
            apply Finset.sum_congr rfl
            intro j _
            letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
            have hle : Module.finrank (Corner A (S.a j)) (Uj T j) ≤ S.k j :=
              (hdim_Ej j) ▸ Submodule.finrank_le _
            dsimp only [c]
            rw [← mul_add, Nat.sub_add_cancel hle]
          have hc2_le : c2 ≤ n := by
            by_contra hgt
            push Not at hgt
            have h0 : n - c2 = 0 := Nat.sub_eq_zero_of_le (le_of_lt hgt)
            rw [h0] at hsum_u
            have hge : ∑ j : Fin S.t, S.d j ≤ 0 := by
              rw [← hsum_u]
              apply Finset.sum_le_sum
              intro j _
              letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
              have h1 : 1 ≤ Module.finrank (Corner A (S.a j)) (Uj T j) :=
                (hdim_LineJ j) ▸ Submodule.finrank_mono (hLine_le T j)
              exact Nat.le_mul_of_pos_right _ h1
            have hn0 : n = 0 := by
              rw [← hsum_dk]
              apply Finset.sum_eq_zero
              intro j _
              have : S.d j = 0 := Nat.le_zero.mp (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hge)
              have := S.hd_pos j
              omega
            have hcard1 : Fintype.card R₂ = 1 := by rw [hcardR₂, hn0, pow_zero]
            have hidx1 : T.1.toAddSubgroup.index = 1 := by
              have h1 := AddSubgroup.index_mul_card T.1.toAddSubgroup
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard1] at h1
              exact Nat.eq_one_of_mul_eq_one_right h1
            rw [T.2.1] at hidx1
            have : 1 < p ^ r := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
            omega
          change ∑ j : Fin S.t, c j = c2
          omega⟩
    let emb : {T : Subring R₂ // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂ = A} →
        Σ c : P2Comp S c2, TupleR c :=
      fun T => ⟨cOfT T, fun j =>
        ⟨Uj T j, hLine_le T j, by
          letI := AjField j; letI := cornerCommRing (ha2 j); letI := EjMod j
          rw [hdim_Ej j]
          exact (Nat.mul_div_cancel_left _ (S.hd_pos j)).symm⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro T₁ T₂ heq
      apply Subtype.ext
      apply subring_eq_of_mod_p_and_inter_p (p := p) hp2 ρ₂ hρ₂_ker T₁.1 T₂.1
        (T₁.2.2.trans T₂.2.2.symm)
      intro x hx
      rcases hx with ⟨z, rfl⟩
      rw [← hμ_ρ₂ z]
      have hUeq : ∀ j : Fin S.t, (Uj T₁ j : Set (Corner E (S.a j).1)) =
          (Uj T₂ j : Set (Corner E (S.a j).1)) := by
        intro j
        have hc : cOfT T₁ = cOfT T₂ := (Sigma.ext_iff.mp heq).1
        have htu : HEq (emb T₁).2 (emb T₂).2 := (Sigma.ext_iff.mp heq).2
        have hgen : ∀ (c₁ c₂ : P2Comp S c2) (hc : c₁ = c₂) (u₁ : TupleR c₁) (u₂ : TupleR c₂),
            HEq u₁ u₂ → ((u₁ j).1 : Set (Corner E (S.a j).1)) = ((u₂ j).1 : Set (Corner E (S.a j).1)) := by
          rintro c₁ _ rfl u₁ u₂ h; cases h; rfl
        exact hgen _ _ hc (emb T₁).2 (emb T₂).2 htu
      have hiff : ∀ y : E, μ y ∈ T₁.1 ↔ μ y ∈ T₂.1 := by
        intro y
        have hy_sum : y = ∑ j : Fin S.t, (S.a j).1 * y := by
          rw [← Finset.sum_mul]
          have hsum : ∑ j : Fin S.t, (S.a j).1 = 1 := by simpa using congrArg Subtype.val S.hasum
          rw [hsum, one_mul]
        have hcomp : ∀ (T : {T : Subring R₂ // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂ = A}),
            μ y ∈ T.1 ↔ ∀ j : Fin S.t, (⟨(S.a j).1 * y, by rw [← mul_assoc, ← sq, ha2 j]⟩ : Corner E (S.a j).1) ∈ Uj T j := by
          intro T
          constructor
          · intro hyT j
            change μ ((S.a j).1 * y) ∈ T.1
            have haA : (S.a j).1 ∈ T.1.map ρ₂ := by rw [T.2.2]; exact (S.a j).2
            rcases haA with ⟨t, htT, htρ⟩
            rw [← htρ, ← hμ_mul]
            exact T.1.mul_mem htT hyT
          · intro hall
            rw [hy_sum, map_sum]
            exact T.1.toAddSubgroup.sum_mem (fun j _ => hall j)
        rw [hcomp T₁, hcomp T₂]
        exact forall_congr' fun j => Set.ext_iff.mp (hUeq j) _
      exact hiff (ρ₂ z)
    exact Fintype.card_le_of_injective emb hemb_inj
  refine hlhs_le.trans ?_
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro c _
  rw [Fintype.card_pi]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j _
  letI := AjField j
  letI := cornerCommRing (ha2 j)
  letI := EjMod j
  have hLcard := card_submodules_ge_line (LineJ j) (S.k j) ((c.1 j).val / S.d j) (hdim_Ej j) (hdim_LineJ j)
  have hle : (c.1 j).val / S.d j ≤ S.k j - 1 :=
    Nat.div_le_of_le_mul (Nat.lt_succ_iff.mp (c.1 j).isLt)
  simp only [hle, ite_true] at hLcard
  rw [hLcard]
  letI : Algebra (ZMod p) (Corner A (S.a j)) :=
    (zmodRingHomOfNatCastZero p (R := Corner A (S.a j)) (by
      apply Subtype.ext; apply Subtype.ext
      change ((p : ℕ) : E) * (S.a j).1 = 0
      rw [← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_self, map_zero, zero_mul])).toAlgebra
  have hdim_Aj : Module.finrank (ZMod p) (Corner A (S.a j)) = S.d j := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner A (S.a j))
    rw [hcard_Aj j, ZMod.card] at hc
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hc.symm
  exact (grassCard_le_pow (p := p) (F := Corner A (S.a j)) (S.k j - 1)
    (S.k j - 1 - (c.1 j).val / S.d j)).trans_eq (by rw [hdim_Aj])

/-- Step B of the `p^2`-exponent fiber inequality: lower bound on `D.Idx → ZMod (p ^ 2)`. -/
private lemma fiber_p2_rhs_bound {p r : ℕ} [Fact p.Prime]
    {E : Type} [CommRing E] [Fintype E] [Algebra (ZMod p) E] [IsReduced E]
    (D : ReducedDecomp (p := p) E) (A : Subring E)
    (hrc1 : Fintype.card D.Idx - ∑ j : Fin (D.subringDecomp A).t, (D.subringDecomp A).d j ≤ r) :
    letI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
    let S := D.subringDecomp A
    let c2 := r - (Fintype.card D.Idx - ∑ j : Fin S.t, S.d j)
    let ρ₂_s : (D.Idx → ZMod (p ^ 2)) →+* (D.Idx → ZMod p) :=
      Pi.ringHom fun i => (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)).comp (Pi.evalRingHom _ i)
    ∑ c : P2Comp S c2, ∏ j : Fin S.t,
        (grassCard (ZMod p) (S.k j - 1) (S.k j - 1 - (c.1 j).val / S.d j)) ^ S.d j ≤
      Fintype.card {T : Subring (D.Idx → ZMod (p ^ 2)) //
        T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂_s = S.phiA} := by
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  set S := D.subringDecomp A
  set n := Fintype.card D.Idx
  set c1 := n - ∑ j : Fin S.t, S.d j
  set c2 := r - c1
  let ρ₂_s : (D.Idx → ZMod (p ^ 2)) →+* (D.Idx → ZMod p) :=
    Pi.ringHom fun i => (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)).comp (Pi.evalRingHom _ i)
  have hdimE : Module.finrank (ZMod p) E = n := by
    rw [← D.sum_f_eq_finrank]
    simp [n, Fintype.card_sigma]
  have hc1_le : ∑ j : Fin S.t, S.d j ≤ n := by
    rw [← hdimE, ← S.finrank_A_eq]
    exact Submodule.finrank_le _
  let TupleS (c : P2Comp S c2) := ∀ j : Fin S.t, Fin (S.d j) →
    {W : Submodule (ZMod p) (Fin (S.k j - 1) → ZMod p) //
      Module.finrank (ZMod p) W = S.k j - 1 - (c.1 j).val / S.d j}
  have hsum_eq : ∑ c : P2Comp S c2, ∏ j : Fin S.t,
      (grassCard (ZMod p) (S.k j - 1) (S.k j - 1 - (c.1 j).val / S.d j)) ^ S.d j =
      Fintype.card (Σ c : P2Comp S c2, TupleS c) := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.card_fun, Fintype.card_fin]; rfl
  change ∑ c : P2Comp S c2, _ ≤ Fintype.card {T : Subring (D.Idx → ZMod (p ^ 2)) //
      T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂_s = S.phiA}
  rw [hsum_eq]
  -- Construct an injection `(Σ c : P2Comp S c2, TupleS c) ↪ {T : Subring (D.Idx → ZMod (p ^ 2)) // ...}`.
  have hrhs_ge : Fintype.card (Σ c : P2Comp S c2, TupleS c) ≤
      Fintype.card {T : Subring (D.Idx → ZMod (p ^ 2)) //
        T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂_s = S.phiA} := by
    -- For each `(j, u)`, pick an equivalence `S.BlockClass j u ≃ Fin (S.k j)`, and identify
    -- `(S.BlockClass j u → ZMod p)` with `(Fin (S.k j) → ZMod p)`.
    let eqB (j : Fin S.t) (u : Fin (S.d j)) : S.BlockClass j u ≃ Fin (S.k j) :=
      Fintype.equivFinOfCardEq (S.card_blockClass j u)
    -- Map `W : Submodule (ZMod p) (Fin (S.k j - 1) → ZMod p)` to a subspace of `Fin (S.k j) → ZMod p` containing constants:
    -- `{v : Fin (S.k j) → ZMod p | (fun m : Fin (S.k j - 1) => v ⟨m.val + 1, ...⟩ - v ⟨0, ...⟩) ∈ W}`!
    let diffMap (j : Fin S.t) : (Fin (S.k j) → ZMod p) →ₗ[ZMod p] (Fin (S.k j - 1) → ZMod p) :=
      { toFun := fun v m => v ⟨m.val + 1, by have := S.k_pos j; omega⟩ - v ⟨0, S.k_pos j⟩
        map_add' := fun v1 v2 => by ext m; simp; ring
        map_smul' := fun r v => by ext m; simp [mul_sub] }
    have hdiff_surj : ∀ j : Fin S.t, Function.Surjective (diffMap j) := by
      intro j w
      refine ⟨fun x => if h : x.val = 0 then 0 else w ⟨x.val - 1, by have := x.isLt; omega⟩, ?_⟩
      ext m
      change (if h : m.val + 1 = 0 then 0 else w ⟨m.val + 1 - 1, _⟩) - (if h : (0 : ℕ) = 0 then 0 else _) = w m
      simp
    have hdiff_ker : ∀ j : Fin S.t, ∀ v : Fin (S.k j) → ZMod p,
        diffMap j v = 0 ↔ ∀ x y : Fin (S.k j), v x = v y := by
      intro j v
      constructor
      · intro h0 x y
        have hx : ∀ z : Fin (S.k j), v z = v ⟨0, S.k_pos j⟩ := by
          intro z
          by_cases hz : z.val = 0
          · congr 1; ext; exact hz
          · have hm : z.val - 1 < S.k j - 1 := by omega
            have h := congrFun h0 ⟨z.val - 1, hm⟩
            change v ⟨z.val - 1 + 1, _⟩ - v ⟨0, S.k_pos j⟩ = 0 at h
            have hz' : (⟨z.val - 1 + 1, by have := z.isLt; omega⟩ : Fin (S.k j)) = z := by
              have hz_pos : 0 < z.val := Nat.pos_of_ne_zero hz
              exact Fin.ext (by dsimp only; omega)
            rw [hz'] at h
            exact sub_eq_zero.mp h
        rw [hx x, hx y]
      · intro hconst
        ext m
        change v ⟨m.val + 1, _⟩ - v ⟨0, S.k_pos j⟩ = 0
        rw [hconst _ ⟨0, S.k_pos j⟩, sub_self]
    -- Lift any `W : TupleS c` to a `S.phiA`-submodule `V_s` of `D.Idx → ZMod p` containing `S.phiA`.
    let VsOf (c : P2Comp S c2) (W : TupleS c) : Submodule (ZMod p) (D.Idx → ZMod p) :=
      { carrier := {v : D.Idx → ZMod p | ∀ (j : Fin S.t) (u : Fin (S.d j)),
          diffMap j (fun x => v ((eqB j u).symm x).1) ∈ (W j u).1}
        add_mem' := fun {v1 v2} h1 h2 j u => by
          have : (fun x => (v1 + v2) ((eqB j u).symm x).1) =
              (fun x => v1 ((eqB j u).symm x).1) + (fun x => v2 ((eqB j u).symm x).1) := rfl
          rw [this, map_add]; exact (W j u).1.add_mem (h1 j u) (h2 j u)
        zero_mem' := fun j u => by
          have : (fun x => (0 : D.Idx → ZMod p) ((eqB j u).symm x).1) = 0 := rfl
          rw [this, map_zero]; exact (W j u).1.zero_mem
        smul_mem' := fun r {v} hv j u => by
          have : (fun x => (r • v) ((eqB j u).symm x).1) =
              r • (fun x => v ((eqB j u).symm x).1) := rfl
          rw [this, map_smul]; exact (W j u).1.smul_mem r (hv j u) }
    -- `A_lift := {x : D.Idx → ZMod (p^2) | ∀ i1 i2, S.rel i1 i2 → x i1 = x i2}`.
    let Alift : Subring (D.Idx → ZMod (p ^ 2)) :=
      { carrier := {x | ∀ i₁ i₂ : D.Idx, S.rel i₁ i₂ → x i₁ = x i₂}
        mul_mem' := fun {x y} hx hy i₁ i₂ h => by change x i₁ * y i₁ = x i₂ * y i₂; rw [hx _ _ h, hy _ _ h]
        one_mem' := fun _ _ _ => rfl
        add_mem' := fun {x y} hx hy i₁ i₂ h => by change x i₁ + y i₁ = x i₂ + y i₂; rw [hx _ _ h, hy _ _ h]
        zero_mem' := fun _ _ _ => rfl
        neg_mem' := fun {x} hx i₁ i₂ h => by change -x i₁ = -x i₂; rw [hx _ _ h] }
    -- `μ_s : (D.Idx → ZMod p) →+ (D.Idx → ZMod (p ^ 2))` sending `v ↦ fun i => (p : ZMod (p^2)) * (v i).val`.
    let μ_s : (D.Idx → ZMod p) →+ (D.Idx → ZMod (p ^ 2)) :=
      { toFun := fun v i => (p : ZMod (p ^ 2)) * ((v i).val : ZMod (p ^ 2))
        map_zero' := by ext i; simp
        map_add' := fun v1 v2 => by
          ext i
          change (p : ZMod (p ^ 2)) * (((v1 i + v2 i).val : ℕ) : ZMod (p ^ 2)) =
            (p : ZMod (p ^ 2)) * ((v1 i).val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * ((v2 i).val : ZMod (p ^ 2))
          rw [ZMod.val_add]
          have hdiv := Nat.div_add_mod ((v1 i).val + (v2 i).val) p
          have hp2z : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
            rw [← sq]; exact_mod_cast (ZMod.natCast_self (p ^ 2))
          have hcast : (((v1 i).val + (v2 i).val : ℕ) : ZMod (p ^ 2)) =
              (p : ZMod (p ^ 2)) * ((((v1 i).val + (v2 i).val) / p : ℕ) : ZMod (p ^ 2)) +
              ((((v1 i).val + (v2 i).val) % p : ℕ) : ZMod (p ^ 2)) := by
            conv_lhs => rw [← hdiv]
            push_cast; rfl
          calc (p : ZMod (p ^ 2)) * ((((v1 i).val + (v2 i).val) % p : ℕ) : ZMod (p ^ 2))
              = (p : ZMod (p ^ 2)) * (((v1 i).val + (v2 i).val : ℕ) : ZMod (p ^ 2)) := by
                rw [hcast, mul_add, ← mul_assoc, hp2z, zero_mul, zero_add]
            _ = (p : ZMod (p ^ 2)) * ((v1 i).val : ZMod (p ^ 2)) +
                (p : ZMod (p ^ 2)) * ((v2 i).val : ZMod (p ^ 2)) := by
                rw [Nat.cast_add, mul_add] }
    have hμs_inj : Function.Injective μ_s := by
      intro v1 v2 h
      ext i
      have hi : ((p * (v1 i).val : ℕ) : ZMod (p ^ 2)) = ((p * (v2 i).val : ℕ) : ZMod (p ^ 2)) := by
        push_cast; exact congrFun h i
      have hmod : (p * (v1 i).val : ℕ) % (p ^ 2) = (p * (v2 i).val : ℕ) % (p ^ 2) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mp hi
      have hlt1 : p * (v1 i).val < p ^ 2 := by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left (v1 i).val_lt (Fact.out : p.Prime).pos
      have hlt2 : p * (v2 i).val < p ^ 2 := by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left (v2 i).val_lt (Fact.out : p.Prime).pos
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      have hval := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hmod
      exact ZMod.val_injective p hval
    have hμs_mul : ∀ (a : D.Idx → ZMod (p ^ 2)) (v : D.Idx → ZMod p),
        a * μ_s v = μ_s (ρ₂_s a * v) := by
      intro a v; ext i
      change a i * ((p : ZMod (p ^ 2)) * ((v i).val : ZMod (p ^ 2))) =
        (p : ZMod (p ^ 2)) * (((ρ₂_s a i * v i).val : ℕ) : ZMod (p ^ 2))
      have hp2z : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← sq]; exact_mod_cast (ZMod.natCast_self (p ^ 2))
      have ha_mod : (ρ₂_s a i).val = (a i).val % p := by
        change (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a i)).val = (a i).val % p
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
      have hprod_mod : ((ρ₂_s a i * v i).val : ℕ) = ((a i).val * (v i).val) % p := by
        rw [ZMod.val_mul, ha_mod, Nat.mod_mul_mod]
      rw [hprod_mod]
      have hdiv := Nat.div_add_mod ((a i).val * (v i).val) p
      have hcast : (((a i).val * (v i).val : ℕ) : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) * ((((a i).val * (v i).val) / p : ℕ) : ZMod (p ^ 2)) +
          ((((a i).val * (v i).val) % p : ℕ) : ZMod (p ^ 2)) := by
        conv_lhs => rw [← hdiv]
        push_cast; rfl
      calc a i * ((p : ZMod (p ^ 2)) * ((v i).val : ZMod (p ^ 2)))
          = (p : ZMod (p ^ 2)) * (((a i).val : ZMod (p ^ 2)) * ((v i).val : ZMod (p ^ 2))) := by
            rw [ZMod.natCast_zmod_val]; ring
        _ = (p : ZMod (p ^ 2)) * (((a i).val * (v i).val : ℕ) : ZMod (p ^ 2)) := by
            rw [Nat.cast_mul]
        _ = (p : ZMod (p ^ 2)) * ((((a i).val * (v i).val) % p : ℕ) : ZMod (p ^ 2)) := by
            rw [hcast, mul_add, ← mul_assoc, hp2z, zero_mul, zero_add]
    have hμs_ker : ∀ v, ρ₂_s (μ_s v) = 0 := by
      intro v; ext i
      change (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p))
        ((p : ZMod (p ^ 2)) * ((v i).val : ZMod (p ^ 2))) = 0
      rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hVs_mul : ∀ (c : P2Comp S c2) (W : TupleS c) (a : D.Idx → ZMod p) (v : D.Idx → ZMod p),
        a ∈ S.phiA → v ∈ VsOf c W → a * v ∈ VsOf c W := by
      intro c W a v ha hv j u
      -- On `S.BlockClass j u`, `a` is constant (say `a₀`)!
      have hconst : ∀ x y : Fin (S.k j), a ((eqB j u).symm x).1 = a ((eqB j u).symm y).1 := by
        intro x y
        apply (S.hphiA_def a).mp ha
        rw [S.hrel_def]
        have hx := ((eqB j u).symm x).2
        have hy := ((eqB j u).symm y).2
        exact ⟨hx.1.trans hy.1.symm, by rw [hx.1]; exact hx.2.trans hy.2.symm⟩
      let a₀ := a ((eqB j u).symm ⟨0, S.k_pos j⟩).1
      have hfun : (fun x => (a * v) ((eqB j u).symm x).1) =
          a₀ • (fun x => v ((eqB j u).symm x).1) := by
        ext x
        change a ((eqB j u).symm x).1 * v ((eqB j u).symm x).1 = a₀ * v ((eqB j u).symm x).1
        rw [hconst x ⟨0, S.k_pos j⟩]
      rw [hfun, map_smul]
      exact (W j u).1.smul_mem a₀ (hv j u)
    -- Construct subring `Ts c W := Alift + μ_s(VsOf c W)`.
    let Ts (c : P2Comp S c2) (W : TupleS c) : Subring (D.Idx → ZMod (p ^ 2)) :=
      { carrier := {x | ∃ a ∈ Alift, ∃ v ∈ VsOf c W, x = a + μ_s v}
        one_mem' := ⟨1, Alift.one_mem, 0, (VsOf c W).zero_mem, by simp⟩
        zero_mem' := ⟨0, Alift.zero_mem, 0, (VsOf c W).zero_mem, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a1, ha1, v1, hv1, rfl⟩ ⟨a2, ha2, v2, hv2, rfl⟩
          exact ⟨a1 + a2, Alift.add_mem ha1 ha2, v1 + v2, (VsOf c W).add_mem hv1 hv2, by
            rw [map_add]; abel⟩
        neg_mem' := by
          rintro _ ⟨a, ha, v, hv, rfl⟩
          exact ⟨-a, Alift.neg_mem ha, -v, (VsOf c W).neg_mem hv, by rw [map_neg]; abel⟩
        mul_mem' := by
          rintro _ _ ⟨a1, ha1, v1, hv1, rfl⟩ ⟨a2, ha2, v2, hv2, rfl⟩
          have hρ1 : ρ₂_s a1 ∈ S.phiA := by
            rw [S.hphiA_def]; intro i₁ i₂ h
            change ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a1 i₁) =
              ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a1 i₂)
            rw [ha1 i₁ i₂ h]
          have hρ2 : ρ₂_s a2 ∈ S.phiA := by
            rw [S.hphiA_def]; intro i₁ i₂ h
            change ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a2 i₁) =
              ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a2 i₂)
            rw [ha2 i₁ i₂ h]
          have hμμ : μ_s v1 * μ_s v2 = 0 := by
            ext i
            change ((p : ZMod (p ^ 2)) * ((v1 i).val : ZMod (p ^ 2))) *
              ((p : ZMod (p ^ 2)) * ((v2 i).val : ZMod (p ^ 2))) = 0
            have hp2z : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
              rw [← sq]; exact_mod_cast (ZMod.natCast_self (p ^ 2))
            calc _ = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
                  (((v1 i).val : ZMod (p ^ 2)) * ((v2 i).val : ZMod (p ^ 2))) := by ring
              _ = 0 := by rw [hp2z, zero_mul]
          refine ⟨a1 * a2, Alift.mul_mem ha1 ha2, ρ₂_s a1 * v2 + ρ₂_s a2 * v1,
            (VsOf c W).add_mem (hVs_mul c W _ _ hρ1 hv2) (hVs_mul c W _ _ hρ2 hv1), ?_⟩
          rw [map_add, ← hμs_mul a1 v2, ← hμs_mul a2 v1]
          calc (a1 + μ_s v1) * (a2 + μ_s v2)
              = a1 * a2 + (a1 * μ_s v2 + a2 * μ_s v1) + μ_s v1 * μ_s v2 := by ring
            _ = a1 * a2 + (a1 * μ_s v2 + a2 * μ_s v1) := by rw [hμμ, add_zero] }
    have hTs_map : ∀ c W, (Ts c W).map ρ₂_s = S.phiA := by
      intro c W; ext y; simp only [Subring.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, v, _, rfl⟩, rfl⟩
        rw [map_add, hμs_ker v, add_zero, S.hphiA_def]
        intro i₁ i₂ h
        change ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a i₁) =
          ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a i₂)
        rw [ha i₁ i₂ h]
      · intro hy
        let a : D.Idx → ZMod (p ^ 2) := fun i => ((y i).val : ZMod (p ^ 2))
        have ha : a ∈ Alift := fun i₁ i₂ h => by
          change ((y i₁).val : ZMod (p ^ 2)) = ((y i₂).val : ZMod (p ^ 2))
          rw [(S.hphiA_def y).mp hy i₁ i₂ h]
        refine ⟨a, ⟨a, ha, 0, (VsOf c W).zero_mem, by simp⟩, ?_⟩
        ext i
        change ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) ((y i).val : ZMod (p ^ 2)) = y i
        rw [map_natCast, ZMod.natCast_zmod_val]
    have hTs_inter : ∀ c W v, μ_s v ∈ Ts c W ↔ v ∈ VsOf c W := by
      intro c W v
      constructor
      · rintro ⟨a, ha, v', hv', heq⟩
        -- Since `ρ₂_s (μ_s v) = 0`, `ρ₂_s a = 0`, so `a = μ_s w` where `w ∈ S.phiA ⊆ VsOf c W`!
        have ha0 : ρ₂_s a = 0 := by
          have := congrArg ρ₂_s heq
          rw [hμs_ker v, map_add, hμs_ker v', add_zero] at this
          exact this.symm
        have hcoord : ∀ i : D.Idx, p ∣ (a i).val := fun i => by
          have hi : (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)) (a i) = 0 := congrFun ha0 i
          rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hi
          exact (ZMod.natCast_eq_zero_iff (a i).val p).mp hi
        let w : D.Idx → ZMod p := fun i => (((a i).val / p : ℕ) : ZMod p)
        have ha_eq : a = μ_s w := by
          ext i
          change a i = (p : ZMod (p ^ 2)) * ((((a i).val / p : ℕ) : ZMod p).val : ZMod (p ^ 2))
          have hlt : (a i).val / p < p := by
            have := (a i).val_lt
            exact (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr (by rwa [← sq])
          rw [ZMod.val_natCast_of_lt hlt, ← Nat.cast_mul, Nat.mul_div_cancel' (hcoord i),
            ZMod.natCast_zmod_val]
        have hw_phi : w ∈ S.phiA := by
          rw [S.hphiA_def]; intro i₁ i₂ h
          change (((a i₁).val / p : ℕ) : ZMod p) = (((a i₂).val / p : ℕ) : ZMod p)
          rw [ha i₁ i₂ h]
        have hw_Vs : w ∈ VsOf c W := by
          intro j u
          have hconst : ∀ x y : Fin (S.k j), w ((eqB j u).symm x).1 = w ((eqB j u).symm y).1 := by
            intro x y; apply (S.hphiA_def w).mp hw_phi; rw [S.hrel_def]
            have hx := ((eqB j u).symm x).2; have hy := ((eqB j u).symm y).2
            exact ⟨hx.1.trans hy.1.symm, by rw [hx.1]; exact hx.2.trans hy.2.symm⟩
          rw [(hdiff_ker j _).mpr hconst]; exact (W j u).1.zero_mem
        rw [ha_eq, ← map_add] at heq
        have hv_eq := hμs_inj heq
        rw [hv_eq]
        exact (VsOf c W).add_mem hw_Vs hv'
      · intro hv; exact ⟨0, Alift.zero_mem, v, hv, by simp⟩
    -- Compute `|VsOf c W| = p ^ (n - c2)` and hence `(Ts c W).index = p ^ r`!
    have hVs_card : ∀ c W, Fintype.card (VsOf c W) = p ^ (n - c2) := by
      intro c W
      let eAll : (D.Idx → ZMod p) ≃ₗ[ZMod p]
          (∀ j : Fin S.t, ∀ u : Fin (S.d j), Fin (S.k j) → ZMod p) :=
        { toFun := fun v j u x => v ((eqB j u).symm x).1
          invFun := fun f z =>
            let ⟨j, u, y⟩ := S.idxEquiv z
            f j u (eqB j u y)
          left_inv := fun v => by
            ext z; dsimp only; rw [Equiv.symm_apply_apply]; rfl
          right_inv := fun f => by
            funext j u x
            dsimp only
            have hidx : S.idxEquiv ((eqB j u).symm x).1 = ⟨j, u, (eqB j u).symm x⟩ := by
              have h := S.idxEquiv.right_inv ⟨j, u, (eqB j u).symm x⟩
              exact h
            rw [hidx, Equiv.apply_symm_apply]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let eSub : VsOf c W ≃ ∀ j : Fin S.t, ∀ u : Fin (S.d j),
          ((W j u).1.comap (diffMap j)) :=
        { toFun := fun v j u => ⟨eAll v.1 j u, v.2 j u⟩
          invFun := fun f => ⟨eAll.symm (fun j u => (f j u).1), fun j u => by
            change diffMap j (eAll (eAll.symm (fun j u => (f j u).1)) j u) ∈ (W j u).1
            rw [eAll.apply_symm_apply]; exact (f j u).2⟩
          left_inv := fun v => Subtype.ext (eAll.symm_apply_apply v.1)
          right_inv := fun f => by
            funext j u; apply Subtype.ext
            exact congrFun (congrFun (eAll.apply_symm_apply (fun j u => (f j u).1)) j) u }
      rw [Fintype.card_congr eSub, Fintype.card_pi]
      have hcard_ju : ∀ j u, Fintype.card ((W j u).1.comap (diffMap j)) =
          p ^ (S.k j - (c.1 j).val / S.d j) := by
        intro j u
        have hker1 : Module.finrank (ZMod p) (LinearMap.ker (diffMap j)) = 1 := by
          have hrk := LinearMap.finrank_range_add_finrank_ker (diffMap j)
          have hrg : LinearMap.range (diffMap j) = ⊤ := LinearMap.range_eq_top.mpr (hdiff_surj j)
          rw [hrg, finrank_top] at hrk
          simp only [Module.finrank_pi, Fintype.card_fin] at hrk
          have := S.k_pos j; omega
        have hcomap_dim : Module.finrank (ZMod p) ((W j u).1.comap (diffMap j)) =
            S.k j - (c.1 j).val / S.d j := by
          -- Restriction of `diffMap j` to `comap` maps surjectively onto `(W j u).1` with kernel `ker (diffMap j)`!
          let g : ((W j u).1.comap (diffMap j)) →ₗ[ZMod p] (W j u).1 :=
            { toFun := fun x => ⟨diffMap j x.1, x.2⟩
              map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
              map_smul' := fun r x => Subtype.ext (map_smul _ r x.1) }
          have hg_surj : Function.Surjective g := fun y =>
            let ⟨x, hx⟩ := hdiff_surj j y.1
            ⟨⟨x, by show diffMap j x ∈ (W j u).1; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
          have hg_ker : Module.finrank (ZMod p) (LinearMap.ker g) = 1 := by
            let eK : LinearMap.ker (diffMap j) ≃ₗ[ZMod p] LinearMap.ker g :=
              { toFun := fun x => ⟨⟨x.1, by change diffMap j x.1 ∈ (W j u).1; rw [x.2]; exact (W j u).1.zero_mem⟩,
                  Subtype.ext x.2⟩
                invFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            rw [← eK.finrank_eq, hker1]
          have hrk := LinearMap.finrank_range_add_finrank_ker g
          have hrg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg_surj
          rw [hrg, finrank_top, hg_ker, (W j u).2] at hrk
          have hle : (c.1 j).val / S.d j ≤ S.k j - 1 :=
            Nat.div_le_of_le_mul (Nat.lt_succ_iff.mp (c.1 j).isLt)
          have hk := S.k_pos j
          omega
        have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := (W j u).1.comap (diffMap j))
        rwa [ZMod.card, hcomap_dim] at hc
      simp only [Fintype.card_pi, hcard_ju, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum_dk : ∑ j : Fin S.t, S.d j * S.k j = n := by
        simp only [S.d_mul_k]
        rw [Finset.sum_fiberwise_of_maps_to (g := S.blockOf) (fun _ _ => Finset.mem_univ _),
          D.sum_f_eq_finrank, hdimE]
      have hsum_add : (∑ j : Fin S.t, (S.k j - (c.1 j).val / S.d j) * S.d j) + c2 = n := by
        have hsum_c : ∑ j : Fin S.t, (c.1 j).val = c2 := c.2.2
        calc (∑ j : Fin S.t, (S.k j - (c.1 j).val / S.d j) * S.d j) + c2
            = (∑ j : Fin S.t, (S.k j - (c.1 j).val / S.d j) * S.d j) + ∑ j : Fin S.t, (c.1 j).val := by
              rw [hsum_c]
          _ = ∑ j : Fin S.t, ((S.k j - (c.1 j).val / S.d j) * S.d j + (c.1 j).val) :=
              (Finset.sum_add_distrib).symm
          _ = ∑ j : Fin S.t, S.d j * S.k j := by
              apply Finset.sum_congr rfl
              intro j _
              have hdvd := c.2.1 j
              have hle : (c.1 j).val ≤ S.d j * S.k j :=
                le_trans (Nat.lt_succ_iff.mp (c.1 j).isLt) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
              rw [mul_comm, Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]
          _ = n := hsum_dk
      have : ∑ j : Fin S.t, (S.k j - (c.1 j).val / S.d j) * S.d j = n - c2 := by omega
      exact this
    have hTs_idx : ∀ c W, (Ts c W).toAddSubgroup.index = p ^ r := by
      intro c W
      -- `|Ts c W| = |S.phiA| * |VsOf c W| = p^(∑ d_j) * p^(n - c2) = p^(2n - r)`.
      let fT : Ts c W →+ S.phiA :=
        { toFun := fun x => ⟨ρ₂_s x.1, (hTs_map c W) ▸ ⟨x.1, x.2, rfl⟩⟩
          map_zero' := Subtype.ext (map_zero ρ₂_s)
          map_add' := fun x y => Subtype.ext (map_add ρ₂_s x.1 y.1) }
      have hfT_surj : Function.Surjective fT := fun y =>
        let ⟨x, hx, hxy⟩ := (SetLike.ext_iff.mp (hTs_map c W) y.1).mpr y.2
        ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      have hfT_ker : Fintype.card fT.ker = Fintype.card (VsOf c W) := by
        let eK : VsOf c W ≃ fT.ker :=
          { toFun := fun v => ⟨⟨μ_s v.1, (hTs_inter c W v.1).mpr v.2⟩, Subtype.ext (hμs_ker v.1)⟩
            invFun := fun x =>
              have hx0 : ρ₂_s x.1.1 = 0 := congrArg Subtype.val x.2
              have hcoord : ∀ i : D.Idx, p ∣ (x.1.1 i).val := fun i => by
                have hi : (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)) (x.1.1 i) = 0 := congrFun hx0 i
                rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hi
                exact (ZMod.natCast_eq_zero_iff (x.1.1 i).val p).mp hi
              let w : D.Idx → ZMod p := fun i => (((x.1.1 i).val / p : ℕ) : ZMod p)
              have hμw : μ_s w = x.1.1 := by
                ext i
                change (p : ZMod (p ^ 2)) * ((((x.1.1 i).val / p : ℕ) : ZMod p).val : ZMod (p ^ 2)) = x.1.1 i
                have hlt : (x.1.1 i).val / p < p :=
                  (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr (by rw [← sq]; exact (x.1.1 i).val_lt)
                rw [ZMod.val_natCast_of_lt hlt, ← Nat.cast_mul, Nat.mul_div_cancel' (hcoord i),
                  ZMod.natCast_zmod_val]
              ⟨w, (hTs_inter c W w).mp (hμw.symm ▸ x.1.2)⟩
            left_inv := fun v => Subtype.ext (hμs_inj (by
              ext i
              change (p : ZMod (p ^ 2)) * (((((μ_s v.1 i).val / p : ℕ) : ZMod p).val : ℕ) : ZMod (p ^ 2)) =
                μ_s v.1 i
              have hv : (μ_s v.1 i).val = p * (v.1 i).val := by
                change ((p : ZMod (p ^ 2)) * ((v.1 i).val : ZMod (p ^ 2))).val = p * (v.1 i).val
                rw [← Nat.cast_mul, ZMod.val_natCast_of_lt (by
                  rw [sq]; exact Nat.mul_lt_mul_of_pos_left (v.1 i).val_lt (Fact.out : p.Prime).pos)]
              rw [hv, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos,
                ZMod.val_natCast_of_lt (v.1 i).val_lt]
              rfl))
            right_inv := fun x => Subtype.ext (Subtype.ext (by
              ext i
              have hx0 : ρ₂_s x.1.1 = 0 := congrArg Subtype.val x.2
              have hcoord : p ∣ (x.1.1 i).val := by
                have hi : (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)) (x.1.1 i) = 0 := congrFun hx0 i
                rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hi
                exact (ZMod.natCast_eq_zero_iff (x.1.1 i).val p).mp hi
              have hlt : (x.1.1 i).val / p < p :=
                (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr (by rw [← sq]; exact (x.1.1 i).val_lt)
              change (p : ZMod (p ^ 2)) * ((((x.1.1 i).val / p : ℕ) : ZMod p).val : ZMod (p ^ 2)) = x.1.1 i
              rw [ZMod.val_natCast_of_lt hlt, ← Nat.cast_mul, Nat.mul_div_cancel' hcoord,
                ZMod.natCast_zmod_val])) }
        exact (Fintype.card_congr eK).symm
      have hcard_phiA : Fintype.card S.phiA = p ^ (∑ j : Fin S.t, S.d j) := by
        have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := subringToZModSubmodule (p := p) S.phiA)
        rw [ZMod.card, S.finrank_phiA_eq] at hc
        exact (Fintype.card_congr (Equiv.refl _)).trans hc
      have hcardTs : Fintype.card (Ts c W) = p ^ (∑ j : Fin S.t, S.d j) * p ^ (n - c2) := by
        have hmul := AddSubgroup.index_mul_card fT.ker
        rw [AddSubgroup.index, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, hfT_ker, hVs_card c W] at hmul
        have hq : Fintype.card ((Ts c W) ⧸ fT.ker) = Fintype.card S.phiA :=
          Fintype.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective fT hfT_surj).toEquiv
        rw [hq, hcard_phiA] at hmul
        exact hmul.symm
      have hmul2 := AddSubgroup.index_mul_card (Ts c W).toAddSubgroup
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul2
      have hcard_eq : Fintype.card (Ts c W).toAddSubgroup = Fintype.card (Ts c W) :=
        Fintype.card_congr (Equiv.refl _)
      rw [hcard_eq, hcardTs] at hmul2
      have hcardAll : Fintype.card (D.Idx → ZMod (p ^ 2)) = p ^ (2 * n) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, ← pow_mul]
      rw [hcardAll] at hmul2
      have hc2_le : c2 ≤ n := by
        have hsum_dk : ∑ j : Fin S.t, S.d j * S.k j = n := by
          simp only [S.d_mul_k]
          rw [Finset.sum_fiberwise_of_maps_to (g := S.blockOf) (fun _ _ => Finset.mem_univ _),
            D.sum_f_eq_finrank, hdimE]
        rw [← c.2.2, ← hsum_dk]
        exact Finset.sum_le_sum fun j _ =>
          le_trans (Nat.lt_succ_iff.mp (c.1 j).isLt) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hsum_exp : r + ((∑ j : Fin S.t, S.d j) + (n - c2)) = 2 * n := by omega
      have hmul3 : p ^ r * (p ^ (∑ j : Fin S.t, S.d j) * p ^ (n - c2)) = p ^ (2 * n) := by
        rw [← pow_add, ← pow_add, hsum_exp]
      exact Nat.eq_of_mul_eq_mul_right
        (mul_pos (pow_pos (Fact.out : p.Prime).pos _) (pow_pos (Fact.out : p.Prime).pos _))
        (hmul2.trans hmul3.symm)
    -- Injectivity of `(c, W) ↦ Ts c W`!
    let embS : (Σ c : P2Comp S c2, TupleS c) →
        {T : Subring (D.Idx → ZMod (p ^ 2)) // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂_s = S.phiA} :=
      fun ⟨c, W⟩ => ⟨Ts c W, hTs_idx c W, hTs_map c W⟩
    have hembS_inj : Function.Injective embS := by
      rintro ⟨c₁, W₁⟩ ⟨c₂, W₂⟩ heq
      have hT : Ts c₁ W₁ = Ts c₂ W₂ := congrArg Subtype.val heq
      have hV : ∀ v : D.Idx → ZMod p, v ∈ VsOf c₁ W₁ ↔ v ∈ VsOf c₂ W₂ := by
        intro v; rw [← hTs_inter c₁ W₁ v, ← hTs_inter c₂ W₂ v, hT]
      have hW_eq : ∀ j u, (W₁ j u).1 = (W₂ j u).1 := by
        intro j u
        ext w
        obtain ⟨f0, hf0⟩ := hdiff_surj j w
        let v : D.Idx → ZMod p := fun z =>
          let ⟨j', u', y⟩ := S.idxEquiv z
          if h : j' = j then
            if hu : (h ▸ u') = u then f0 (eqB j u (by subst h; subst hu; exact y)) else 0
          else 0
        have hv_on : ∀ (j' : Fin S.t) (u' : Fin (S.d j')),
            (fun x => v ((eqB j' u').symm x).1) =
              if h : j' = j then
                if hu : (h ▸ u') = u then (fun x => f0 (h ▸ x)) else 0
              else 0 := by
          intro j' u'
          funext x
          dsimp only [v]
          have hidx : S.idxEquiv ((eqB j' u').symm x).1 = ⟨j', u', (eqB j' u').symm x⟩ :=
            S.idxEquiv.right_inv ⟨j', u', (eqB j' u').symm x⟩
          rw [hidx]
          split_ifs with h1 h2
          · subst h1; subst h2; simp
          · rfl
          · rfl
        have hv_mem : ∀ (c : P2Comp S c2) (W : TupleS c), v ∈ VsOf c W ↔ w ∈ (W j u).1 := by
          intro c W
          constructor
          · intro hv
            have h := hv j u
            rw [hv_on j u] at h
            simpa [hf0] using h
          · intro hw j' u'
            rw [hv_on j' u']
            split_ifs with h1 h2
            · subst h1; subst h2; simpa [hf0] using hw
            · rw [map_zero]; exact (W j' u').1.zero_mem
            · rw [map_zero]; exact (W j' u').1.zero_mem
        rw [← hv_mem c₁ W₁, ← hv_mem c₂ W₂, hV v]
      have hc_eq : c₁ = c₂ := by
        apply Subtype.ext; funext j; apply Fin.ext
        let u0 : Fin (S.d j) := ⟨0, S.hd_pos j⟩
        set q1 := (c₁.1 j).val / S.d j
        set q2 := (c₂.1 j).val / S.d j
        have hdim : S.k j - 1 - q1 = S.k j - 1 - q2 := by
          dsimp only [q1, q2]
          rw [← (W₁ j u0).2, ← (W₂ j u0).2, hW_eq j u0]
        have hle1 : q1 ≤ S.k j - 1 :=
          Nat.div_le_of_le_mul (Nat.lt_succ_iff.mp (c₁.1 j).isLt)
        have hle2 : q2 ≤ S.k j - 1 :=
          Nat.div_le_of_le_mul (Nat.lt_succ_iff.mp (c₂.1 j).isLt)
        have hsum1 : q1 + (S.k j - 1 - q1) = S.k j - 1 := Nat.add_sub_of_le hle1
        have hsum2 : q2 + (S.k j - 1 - q2) = S.k j - 1 := Nat.add_sub_of_le hle2
        have hq : q1 = q2 := by omega
        calc (c₁.1 j).val = S.d j * q1 := (Nat.mul_div_cancel' (c₁.2.1 j)).symm
          _ = S.d j * q2 := by rw [hq]
          _ = (c₂.1 j).val := Nat.mul_div_cancel' (c₂.2.1 j)
      subst hc_eq
      congr 1
      funext j u
      exact Subtype.ext (hW_eq j u)
    exact Fintype.card_le_of_injective embS hembS_inj
  exact hrhs_ge

/-- Complete `p^2 • x ∈ T` fiber inequality for any fixed mod-`p` subring `A : Subring E`. -/
private lemma fiber_p2_card_le {p r : ℕ} [Fact p.Prime]
    {R R₂ E : Type} [CommRing R] [CommRing R₂] [CommRing E]
    [Fintype R] [Fintype R₂] [Fintype E]
    [Algebra (ZMod p) E] [IsReduced E]
    (D : ReducedDecomp (p := p) E)
    (hr2 : 2 ≤ r)
    (hcardR₂ : Fintype.card R₂ = (p ^ 2) ^ Fintype.card D.Idx)
    (hp2 : (p : R₂) ^ 2 = 0)
    (π₂ : R →+* R₂) (hπ₂_surj : Function.Surjective π₂)
    (hπ₂_ker : ∀ x : R, π₂ x = 0 ↔ ∃ y : R, x = p ^ 2 • y)
    (ρ : R →+* E) (ρ₂ : R₂ →+* E) (hρ_comp : ρ₂.comp π₂ = ρ)
    (hρ₂_surj : Function.Surjective ρ₂)
    (hρ₂_ker : ∀ x : R₂, ρ₂ x = 0 ↔ (p : R₂) ∣ x)
    (A : Subring E) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
    let ρ_s : (D.Idx → ZMod (p ^ r)) →+* (D.Idx → ZMod p) :=
      Pi.ringHom fun i => (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).comp (Pi.evalRingHom _ i)
    Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ T.map ρ = A ∧ ∀ x : R, p ^ 2 • x ∈ T} ≤
    Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) //
      T.toAddSubgroup.index = p ^ r ∧ T.map ρ_s = (D.subringDecomp A).phiA ∧
      ∀ x : D.Idx → ZMod (p ^ r), p ^ 2 • x ∈ T} := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  set S := D.subringDecomp A
  let ρ_s : (D.Idx → ZMod (p ^ r)) →+* (D.Idx → ZMod p) :=
    Pi.ringHom fun i => (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).comp (Pi.evalRingHom _ i)
  let π₂_s : (D.Idx → ZMod (p ^ r)) →+* (D.Idx → ZMod (p ^ 2)) :=
    Pi.ringHom fun i => (ZMod.castHom (Nat.pow_dvd_pow p hr2) (ZMod (p ^ 2))).comp (Pi.evalRingHom _ i)
  let ρ₂_s : (D.Idx → ZMod (p ^ 2)) →+* (D.Idx → ZMod p) :=
    Pi.ringHom fun i => (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)).comp (Pi.evalRingHom _ i)
  have hπ₂s_surj : Function.Surjective π₂_s := by
    intro v
    have h1 : Function.Surjective (ZMod.castHom (Nat.pow_dvd_pow p hr2) (ZMod (p ^ 2))) :=
      ZMod.ringHom_surjective _
    choose f hf using fun i => h1 (v i)
    exact ⟨f, by ext i; exact hf i⟩
  have hπ₂s_ker : ∀ x : D.Idx → ZMod (p ^ r),
      π₂_s x = 0 ↔ ∃ y : D.Idx → ZMod (p ^ r), x = p ^ 2 • y := by
    intro x
    constructor
    · intro hx
      have hcoord : ∀ i : D.Idx, ∃ c : ZMod (p ^ r), x i = (p ^ 2 : ℕ) • c := by
        intro i
        have hi : (ZMod.castHom (Nat.pow_dvd_pow p hr2) (ZMod (p ^ 2))) (x i) = 0 := congrFun hx i
        have hi' : ((x i).val : ZMod (p ^ 2)) = 0 := by
          rw [← ZMod.natCast_zmod_val (x i), map_natCast] at hi
          exact hi
        have hdvd : p ^ 2 ∣ (x i).val := (ZMod.natCast_eq_zero_iff (x i).val (p ^ 2)).mp hi'
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(q : ZMod (p ^ r)), ?_⟩
        rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
      choose y hy using hcoord
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      ext i
      change (ZMod.castHom (Nat.pow_dvd_pow p hr2) (ZMod (p ^ 2))) (p ^ 2 • y i) = 0
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hρs_comp : ρ₂_s.comp π₂_s = ρ_s := by
    apply RingHom.ext; intro x; ext i
    change ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)
      (ZMod.castHom (Nat.pow_dvd_pow p hr2) (ZMod (p ^ 2)) (x i)) =
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x i)
    rw [← RingHom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  have hpassR := fiber_p2_pass_quot (p := p) (r := r) π₂ hπ₂_surj hπ₂_ker ρ ρ₂ hρ_comp A
  have hpassS := fiber_p2_pass_quot (p := p) (r := r) π₂_s hπ₂s_surj hπ₂s_ker ρ_s ρ₂_s hρs_comp S.phiA
  refine le_trans (le_of_eq hpassR) (le_trans ?_ (le_of_eq (hpassS.symm.trans (Fintype.card_congr (Equiv.refl _)))))
  by_cases hrc1 : r < Fintype.card D.Idx - ∑ j : Fin S.t, S.d j
  · set n := Fintype.card D.Idx
    have hdimE : Module.finrank (ZMod p) E = n := by
      rw [← D.sum_f_eq_finrank]; simp [n, Fintype.card_sigma]
    have hcardE : Fintype.card E = p ^ n := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := E)
      rwa [ZMod.card, hdimE] at hc
    have hcardA : Fintype.card A = p ^ (∑ j : Fin S.t, S.d j) := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := subringToZModSubmodule (p := p) A)
      rw [ZMod.card, S.finrank_A_eq] at hc
      exact (Fintype.card_congr (Equiv.refl _)).trans hc
    have hempty : IsEmpty {T : Subring R₂ // T.toAddSubgroup.index = p ^ r ∧ T.map ρ₂ = A} := by
      refine ⟨fun ⟨T, hidx, hmap⟩ => ?_⟩
      have hcardT : Fintype.card T * p ^ r = Fintype.card R₂ := by
        have h1 := AddSubgroup.index_mul_card T.toAddSubgroup
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hidx, mul_comm] at h1
        have h2 : Fintype.card T.toAddSubgroup = Fintype.card T := Fintype.card_congr (Equiv.refl _)
        rwa [h2] at h1
      have hker_card : Fintype.card (RingHom.ker ρ₂) = p ^ n := by
        let qE : (R₂ ⧸ (RingHom.ker ρ₂).toAddSubgroup) ≃+ E :=
          (RingHom.quotientKerEquivOfSurjective hρ₂_surj).toAddEquiv
        have hmul : Fintype.card (R₂ ⧸ (RingHom.ker ρ₂).toAddSubgroup) * Fintype.card (RingHom.ker ρ₂) =
            Fintype.card R₂ := by
          have h1 := AddSubgroup.index_mul_card (RingHom.ker ρ₂).toAddSubgroup
          rw [AddSubgroup.index, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Nat.card_eq_fintype_card] at h1
          have h2 : Fintype.card (RingHom.ker ρ₂).toAddSubgroup = Fintype.card (RingHom.ker ρ₂) :=
            Fintype.card_congr (Equiv.refl _)
          rwa [h2] at h1
        rw [Fintype.card_congr qE.toEquiv, hcardE, hcardR₂, show (p ^ 2) ^ n = p ^ n * p ^ n by ring] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos n) hmul
      have hle_pre : Fintype.card T ≤ Fintype.card (A.comap ρ₂) := by
        have hsub : T ≤ A.comap ρ₂ := by
          intro x hx; show ρ₂ x ∈ A; rw [← hmap]; exact ⟨x, hx, rfl⟩
        exact Fintype.card_le_of_injective (fun x : T => (⟨x.1, hsub x.2⟩ : A.comap ρ₂))
          (fun x y h => Subtype.ext (Subtype.mk.inj h))
      have hpre_card : Fintype.card (A.comap ρ₂) = p ^ n * Fintype.card A := by
        let f : A.comap ρ₂ →+ A :=
          { toFun := fun x => ⟨ρ₂ x.1, x.2⟩
            map_zero' := Subtype.ext (map_zero ρ₂)
            map_add' := fun x y => Subtype.ext (map_add ρ₂ x.1 y.1) }
        have hf_surj : Function.Surjective f := fun y =>
          let ⟨x, hx⟩ := hρ₂_surj y.1
          ⟨⟨x, by show ρ₂ x ∈ A; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
        have hf_ker : Fintype.card f.ker = Fintype.card (RingHom.ker ρ₂) := by
          let eK : f.ker ≃ RingHom.ker ρ₂ :=
            { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
              invFun := fun x => ⟨⟨x.1, by show ρ₂ x.1 ∈ A; rw [x.2]; exact A.zero_mem⟩, Subtype.ext x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.card_congr eK
        have hmul := AddSubgroup.index_mul_card f.ker
        rw [AddSubgroup.index, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, hf_ker, hker_card] at hmul
        have hq : Fintype.card ((A.comap ρ₂) ⧸ f.ker) = Fintype.card A :=
          Fintype.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
        rw [hq, mul_comm] at hmul
        exact hmul.symm
      rw [hpre_card, hcardA] at hle_pre
      have hbound : p ^ (2 * n) ≤ p ^ n * p ^ (∑ j : Fin S.t, S.d j) * p ^ r := by
        calc p ^ (2 * n) = (p ^ 2) ^ n := by rw [pow_mul]
          _ = Fintype.card R₂ := hcardR₂.symm
          _ = Fintype.card T * p ^ r := hcardT.symm
          _ ≤ (p ^ n * p ^ (∑ j : Fin S.t, S.d j)) * p ^ r := Nat.mul_le_mul_right _ hle_pre
      rw [← pow_add, ← pow_add] at hbound
      have hexp := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hbound
      omega
    rw [Fintype.card_eq_zero_iff.mpr hempty]
    exact Nat.zero_le _
  · push Not at hrc1
    exact (fiber_p2_lhs_bound D hr2 hcardR₂ hp2 ρ₂ hρ₂_surj hρ₂_ker A hrc1).trans
      (fiber_p2_rhs_bound D A hrc1)

end BlockInjectionAndP2Fiber

section TwoGenBlocks

/-- Nakayama-style lemma in any ring killed by `p^r`: if an additive subgroup `M` satisfies
`∀ y, ∃ m ∈ M, ∃ z, y = m + p * z` (i.e. `M + p B = B`), then `M = ⊤`. -/
private lemma addSubgroup_eq_top_of_mod_p {B : Type*} [CommRing B] {p r : ℕ}
    (hpr : (p : B) ^ r = 0) (M : AddSubgroup B)
    (hmod : ∀ x : B, ∃ m ∈ M, ∃ y : B, x = m + (p : B) * y) : M = ⊤ := by
  have hstep : ∀ k : ℕ, ∀ x : B, ∃ m ∈ M, ∃ y : B, x = m + (p : B) ^ k * y := by
    intro k
    induction k with
    | zero => intro x; exact ⟨0, M.zero_mem, x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨m, hm, y, hxy⟩ := ih x
      obtain ⟨m', hm', y', hy⟩ := hmod y
      refine ⟨m + p ^ k • m', M.add_mem hm (M.nsmul_mem hm' _), y', ?_⟩
      rw [hxy, hy, nsmul_eq_mul, Nat.cast_pow, pow_succ]
      ring
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, hm, y, hxy⟩ := hstep r x
  rw [hpr, zero_mul, add_zero] at hxy
  rwa [hxy]

/-- Block Lemma 1 (`codim = 0`, i.e., `T.map ρ_B = ⊤`): the only subring is `⊤`, of index `1 = p^0`. -/
private lemma block_codim0_card {B E_B : Type*} [CommRing B] [CommRing E_B] [Fintype B]
    {p r : ℕ} [Fact p.Prime] (hpr : (p : B) ^ r = 0)
    (ρ : B →+* E_B) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : B, ρ x = 0 ↔ (p : B) ∣ x) (s : ℕ) :
    Fintype.card {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = ⊤} =
      if s = 0 then 1 else 0 := by
  have htop : ∀ T : Subring B, T.map ρ = ⊤ → T = ⊤ := by
    intro T hT
    have hM : T.toAddSubgroup = ⊤ := by
      apply addSubgroup_eq_top_of_mod_p hpr
      intro x
      have hx : ρ x ∈ T.map ρ := by rw [hT]; trivial
      rcases hx with ⟨t, htT, htρ⟩
      rcases (hker (x - t)).mp (by rw [map_sub, htρ, sub_self]) with ⟨y, hy⟩
      exact ⟨t, htT, y, by rw [← hy]; abel⟩
    ext x
    simpa using (show x ∈ T.toAddSubgroup by rw [hM]; trivial)
  split_ifs with hs0
  · subst hs0
    have hsub : Subsingleton {T : Subring B // T.toAddSubgroup.index = p ^ 0 ∧ T.map ρ = ⊤} :=
      ⟨fun T₁ T₂ => Subtype.ext ((htop T₁.1 T₁.2.2).trans (htop T₂.1 T₂.2.2).symm)⟩
    have hmap_top : (⊤ : Subring B).map ρ = ⊤ := by
      ext y; simp only [Subring.mem_map, Subring.mem_top, true_and, iff_true]
      exact hsurj y
    let _ : Unique {T : Subring B // T.toAddSubgroup.index = p ^ 0 ∧ T.map ρ = ⊤} :=
      uniqueOfSubsingleton ⟨⊤, by simpa using AddSubgroup.index_top, hmap_top⟩
    exact Fintype.card_unique
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨T, hidx, hmap⟩ => ?_⟩
    rw [htop T hmap] at hidx
    have h1 : (⊤ : Subring B).toAddSubgroup.index = 1 := AddSubgroup.index_top
    rw [h1] at hidx
    have hgt : 1 < p ^ s := one_lt_pow₀ (Fact.out : p.Prime).one_lt hs0
    omega

/-- In `ZMod (p ^ r)`, for any `s ≤ r`, there is a unique additive subgroup of index `p ^ s`,
namely `AddSubgroup.zmultiples (p ^ s : ZMod (p ^ r))` (and none if `s > r`). -/
private lemma zmod_pow_addSubgroup_unique {p r s : ℕ} [Fact p.Prime] (hs : s ≤ r) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
    ∀ L : AddSubgroup (ZMod (p ^ r)), L.index = p ^ s ↔
      L = AddSubgroup.zmultiples ((p ^ s : ℕ) : ZMod (p ^ r)) := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  -- Compute the index of `L₀ = zmultiples (p^s)` first.
  let L₀ : AddSubgroup (ZMod (p ^ r)) := AddSubgroup.zmultiples ((p ^ s : ℕ) : ZMod (p ^ r))
  have hL₀_mem : ∀ x : ZMod (p ^ r), x ∈ L₀ ↔ p ^ s ∣ x.val := by
    intro x
    simp only [L₀, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hdvd : (p ^ s : ℤ) ∣ (x.val : ℤ) := by
        have hsub : (((x.val : ℤ) - ((p ^ s : ℕ) : ℤ) * k : ℤ) : ZMod (p ^ r)) = 0 := by
          rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
          have : (k : ZMod (p ^ r)) * ((p ^ s : ℕ) : ZMod (p ^ r)) = x := by
            rw [← zsmul_eq_mul]; exact hk
          rw [mul_comm, this, sub_self]
        have hdvd_r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
        have hdvd_s : ((p ^ s : ℕ) : ℤ) ∣ ((p ^ r : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hs)
        have h1 : ((p ^ s : ℕ) : ℤ) ∣ (x.val : ℤ) - ((p ^ s : ℕ) : ℤ) * k := dvd_trans hdvd_s hdvd_r
        have h2 : ((p ^ s : ℕ) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) * k := dvd_mul_right _ _
        have h3 := dvd_add h1 h2
        simpa using h3
      exact Int.ofNat_dvd.mp hdvd
    · rintro ⟨q, hq⟩
      refine ⟨(q : ℤ), ?_⟩
      rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm, ← hq, ZMod.natCast_zmod_val]
  have hL₀_idx : L₀.index = p ^ s := by
    letI : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
    let f : ZMod (p ^ r) →+ ZMod (p ^ s) := (ZMod.castHom (Nat.pow_dvd_pow p hs) (ZMod (p ^ s))).toAddMonoidHom
    have hf_surj : Function.Surjective f := ZMod.ringHom_surjective _
    have hf_ker : f.ker = L₀ := by
      ext x
      rw [AddMonoidHom.mem_ker, hL₀_mem]
      change ZMod.castHom (Nat.pow_dvd_pow p hs) (ZMod (p ^ s)) x = 0 ↔ p ^ s ∣ x.val
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
      simp [ZMod.natCast_eq_zero_iff]
    rw [← hf_ker, AddSubgroup.index]
    have hq := Fintype.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    rw [Nat.card_eq_fintype_card, hq, ZMod.card]
  intro L
  constructor
  · intro hidx
    -- By Lagrange, `p ^ s • x ∈ L` for all `x`, so `L₀ ≤ L`!
    have hle : L₀ ≤ L := by
      intro x hx
      rw [AddSubgroup.mem_zmultiples_iff] at hx
      rcases hx with ⟨k, rfl⟩
      have h1 : (p ^ s) • (1 : ZMod (p ^ r)) ∈ L :=
        index_nsmul_mem_of_index_eq L (pow_pos (Fact.out : p.Prime).pos s) hidx 1
      rw [nsmul_eq_mul, mul_one] at h1
      exact L.zsmul_mem h1 k
    -- Same cardinality (since both have index `p^s`) implies `L = L₀`!
    have hcard_eq : Fintype.card L₀ = Fintype.card L := by
      have h1 := AddSubgroup.index_mul_card L₀
      have h2 := AddSubgroup.index_mul_card L
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hL₀_idx] at h1
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hidx] at h2
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos s) (h1.trans h2.symm)
    have hfin_sub : (Finset.univ.filter (· ∈ L₀) : Finset (ZMod (p ^ r))) =
        Finset.univ.filter (· ∈ L) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hle hx.2⟩
      · rw [← Fintype.card_subtype, ← Fintype.card_subtype, hcard_eq]
    ext x
    have hx := Finset.ext_iff.mp hfin_sub x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx.symm
  · rintro rfl; exact hL₀_idx

/-- Block Lemma 2 (`(d, k) = (1, 2)`): for any rank-2 free `ZMod (p^r)`-algebra `B` (`r ≥ 1`),
the number of subrings of index `p ^ s` with mod-`p` image `⊥` is `1` if `1 ≤ s ≤ r` and `0` otherwise. -/
private lemma block_rank2_card {B E_B : Type*} [CommRing B] [CommRing E_B] [Fintype B] [Fintype E_B]
    {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hpr : (p : B) ^ r = 0)
    (hcardB : Fintype.card B = (p ^ r) ^ 2)
    [Algebra (ZMod p) E_B] (hdimE : Module.finrank (ZMod p) E_B = 2)
    (ρ : B →+* E_B) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : B, ρ x = 0 ↔ (p : B) ∣ x) (s : ℕ) :
    Fintype.card {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = ⊥} =
      if 1 ≤ s ∧ s ≤ r then 1 else 0 := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  letI : Algebra (ZMod (p ^ r)) B := (zmodRingHomOfNatCastZero (p ^ r) (by exact_mod_cast hpr)).toAlgebra
  -- Pick `ω ∈ B` whose image `ρ ω` is not in `⊥ : Subring E_B` (i.e. not a `ZMod p`-multiple of `1`).
  have hex_ω : ∃ ω : B, ρ ω ∉ (⊥ : Subring E_B) := by
    by_contra hnone
    push Not at hnone
    have hbot : (⊥ : Subring E_B) = ⊤ := by
      ext y; simp only [Subring.mem_top, iff_true]
      obtain ⟨x, rfl⟩ := hsurj y; exact hnone x
    have hdim1 : Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (⊥ : Subring E_B)) ≤ 1 := by
      have hspan : subringToZModSubmodule (p := p) (⊥ : Subring E_B) ≤ Submodule.span (ZMod p) {(1 : E_B)} := by
        intro y hy
        change y ∈ (⊥ : Subring E_B) at hy
        rw [Subring.mem_bot] at hy
        rcases hy with ⟨z, rfl⟩
        rw [Submodule.mem_span_singleton]
        exact ⟨(z : ZMod p), by rw [Algebra.smul_def, map_intCast, mul_one]⟩
      calc Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (⊥ : Subring E_B))
          ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) {(1 : E_B)}) := Submodule.finrank_mono hspan
        _ ≤ 1 := by
            by_cases h1 : (1 : E_B) = 0
            · rw [h1, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le 1
            · exact le_of_eq (finrank_span_singleton h1)
    have htop_dim : Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (⊥ : Subring E_B)) = 2 := by
      rw [hbot]
      have : subringToZModSubmodule (p := p) (⊤ : Subring E_B) = ⊤ := by ext; simp [subringToZModSubmodule]
      rw [this, finrank_top, hdimE]
    omega
  obtain ⟨ω, hω⟩ := hex_ω
  -- Show `(a, b) ↦ a • 1 + b • ω` is an additive bijection `(ZMod (p^r) × ZMod (p^r)) ≃+ B`!
  let φ : (ZMod (p ^ r) × ZMod (p ^ r)) →+ B :=
    { toFun := fun ab => ab.1 • (1 : B) + ab.2 • ω
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul]; abel }
  have hφ_surj : Function.Surjective φ := by
    have htop : φ.range = ⊤ := by
      apply addSubgroup_eq_top_of_mod_p hpr
      intro x
      -- `{1, ρ ω}` spans `E_B` (since `dim E_B = 2` and `ρ ω ∉ F_p · 1`).
      have h1ne : (1 : E_B) ≠ 0 := by
        intro h0
        have : Subsingleton E_B := subsingleton_of_zero_eq_one h0.symm
        have := Module.finrank_zero_of_subsingleton (R := ZMod p) (M := E_B)
        omega
      have hspan_E : Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {ρ ω} = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hdisj : Disjoint (Submodule.span (ZMod p) {(1 : E_B)}) (Submodule.span (ZMod p) {ρ ω}) := by
          rw [Submodule.disjoint_def]
          intro y hy1 hy2
          rw [Submodule.mem_span_singleton] at hy1 hy2
          rcases hy1 with ⟨c1, rfl⟩
          rcases hy2 with ⟨c2, h2⟩
          by_cases hc2 : c2 = 0
          · simp [hc2] at h2; exact h2.symm
          · exfalso; apply hω
            have hρω : ρ ω = (c2⁻¹ * c1) • (1 : E_B) := by
              calc ρ ω = c2⁻¹ • (c2 • ρ ω) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
                _ = c2⁻¹ • (c1 • (1 : E_B)) := by rw [h2]
                _ = (c2⁻¹ * c1) • (1 : E_B) := by rw [smul_smul]
            rw [hρω, Algebra.smul_def, mul_one, ← ZMod.natCast_zmod_val (c2⁻¹ * c1), map_natCast]
            exact natCast_mem ⊥ _
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span (ZMod p) {(1 : E_B)}) (Submodule.span (ZMod p) {ρ ω})
        rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton h1ne,
          finrank_span_singleton (fun h0 => hω (by rw [h0]; exact Subring.zero_mem ⊥))] at h1
        omega
      have hmem : ρ x ∈ Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {ρ ω} := by
        rw [hspan_E]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨_, h1, _, h2, hsum⟩
      rcases Submodule.mem_span_singleton.mp h1 with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp h2 with ⟨b, rfl⟩
      let ab : ZMod (p ^ r) × ZMod (p ^ r) := ((a.val : ZMod (p ^ r)), (b.val : ZMod (p ^ r)))
      have hρφ : ρ (φ ab) = ρ x := by
        have hsm : ∀ (n : ℕ) (u : B), ρ ((n : ZMod (p ^ r)) • u) = (n : ZMod p) • ρ u := by
          intro n u
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast, map_natCast]
        change ρ ((a.val : ZMod (p ^ r)) • (1 : B) + (b.val : ZMod (p ^ r)) • ω) = ρ x
        rw [map_add, hsm, hsm, map_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact hsum
      rcases (hker (x - φ ab)).mp (by rw [map_sub, hρφ, sub_self]) with ⟨y, hy⟩
      exact ⟨φ ab, ⟨ab, rfl⟩, y, by rw [← hy]; abel⟩
    intro x
    have : x ∈ φ.range := by rw [htop]; trivial
    exact this
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, ?_⟩
    rw [Fintype.card_prod, ZMod.card, hcardB, sq]
  let eB : (ZMod (p ^ r) × ZMod (p ^ r)) ≃+ B := AddEquiv.ofBijective φ hφ_bij
  -- Every subring `T : Subring B` contains `ZMod (p^r) · 1`!
  have hone_le : ∀ (T : Subring B) (a : ZMod (p ^ r)), a • (1 : B) ∈ T := by
    intro T a
    rw [← ZMod.natCast_zmod_val a, Algebra.smul_def, map_natCast, mul_one]
    exact natCast_mem T a.val
  -- Define `L(T) := {b : ZMod (p^r) | b • ω ∈ T}`.
  let LofT (T : Subring B) : AddSubgroup (ZMod (p ^ r)) :=
    { carrier := {b | b • ω ∈ T}
      zero_mem' := by simp [T.zero_mem]
      add_mem' := fun {b1 b2} h1 h2 => by change (b1 + b2) • ω ∈ T; rw [add_smul]; exact T.add_mem h1 h2
      neg_mem' := fun {b} h => by change (-b) • ω ∈ T; rw [neg_smul]; exact T.neg_mem h }
  have hT_iff : ∀ (T : Subring B) (a b : ZMod (p ^ r)), eB (a, b) ∈ T ↔ b ∈ LofT T := by
    intro T a b
    change a • (1 : B) + b • ω ∈ T ↔ b • ω ∈ T
    constructor
    · intro h
      have := T.sub_mem h (hone_le T a)
      simpa using this
    · intro h; exact T.add_mem (hone_le T a) h
  have hT_idx : ∀ T : Subring B, T.toAddSubgroup.index = (LofT T).index := by
    intro T
    let q : (B ⧸ T.toAddSubgroup) ≃ (ZMod (p ^ r) ⧸ LofT T) :=
      { toFun := QuotientAddGroup.lift T.toAddSubgroup
          ((QuotientAddGroup.mk' (LofT T)).comp ((AddMonoidHom.snd (ZMod (p ^ r)) (ZMod (p ^ r))).comp eB.symm.toAddMonoidHom))
          (fun x hx => by
            change QuotientAddGroup.mk (eB.symm x).2 = (0 : ZMod (p ^ r) ⧸ LofT T)
            rw [QuotientAddGroup.eq_zero_iff]
            have hx' : eB (eB.symm x) ∈ T := by simpa using hx
            exact (hT_iff T (eB.symm x).1 (eB.symm x).2).mp hx')
        invFun := QuotientAddGroup.lift (LofT T)
          ((QuotientAddGroup.mk' T.toAddSubgroup).comp (eB.toAddMonoidHom.comp (AddMonoidHom.inr (ZMod (p ^ r)) (ZMod (p ^ r)))))
          (fun b hb => by
            change QuotientAddGroup.mk (eB (0, b)) = (0 : B ⧸ T.toAddSubgroup)
            rw [QuotientAddGroup.eq_zero_iff]
            exact (hT_iff T 0 b).mpr hb)
        left_inv := fun qx => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective T.toAddSubgroup qx
          change QuotientAddGroup.mk (eB (0, (eB.symm x).2)) = QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq]
          have h3 : -(eB (0, (eB.symm x).2)) + eB (eB.symm x) = (eB.symm x).1 • (1 : B) := by
            change -((0 : ZMod (p ^ r)) • (1 : B) + (eB.symm x).2 • ω) +
              ((eB.symm x).1 • (1 : B) + (eB.symm x).2 • ω) = _
            rw [zero_smul, zero_add]; abel
          rw [eB.apply_symm_apply] at h3
          change -(eB (0, (eB.symm x).2)) + x ∈ T
          rw [h3]; exact hone_le T _
        right_inv := fun qb => by
          obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (LofT T) qb
          change QuotientAddGroup.mk (eB.symm (eB (0, b))).2 = QuotientAddGroup.mk b
          rw [eB.symm_apply_apply] }
    rw [AddSubgroup.index, AddSubgroup.index]
    exact Nat.card_congr q
  -- Note `LofT T` is determined by `s`: if `1 ≤ s ≤ r`, `LofT T = zmultiples (p^s)`, which gives a UNIQUE subring!
  split_ifs with hsr
  · rcases hsr with ⟨hs1, hsr⟩
    -- Uniqueness: any `T` with `T.index = p^s` has `LofT T = zmultiples (p^s)`.
    have huniq : ∀ T₁ T₂ : {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = ⊥}, T₁ = T₂ := by
      intro T₁ T₂
      apply Subtype.ext
      have hL1 : LofT T₁.1 = AddSubgroup.zmultiples ((p ^ s : ℕ) : ZMod (p ^ r)) :=
        (zmod_pow_addSubgroup_unique hsr (LofT T₁.1)).mp (by rw [← hT_idx]; exact T₁.2.1)
      have hL2 : LofT T₂.1 = AddSubgroup.zmultiples ((p ^ s : ℕ) : ZMod (p ^ r)) :=
        (zmod_pow_addSubgroup_unique hsr (LofT T₂.1)).mp (by rw [← hT_idx]; exact T₂.2.1)
      ext x
      have hx : x = eB (eB.symm x) := (eB.apply_symm_apply x).symm
      rw [hx, hT_iff T₁.1, hT_iff T₂.1, hL1, hL2]
    -- Existence: `T₀ := {eB (a, b) | b ∈ zmultiples (p^s)}` IS a subring with `T₀.index = p^s` and `T₀.map ρ = ⊥`!
    let L₀ : AddSubgroup (ZMod (p ^ r)) := AddSubgroup.zmultiples ((p ^ s : ℕ) : ZMod (p ^ r))
    have hL₀_ideal : ∀ (c b : ZMod (p ^ r)), b ∈ L₀ → c * b ∈ L₀ := by
      intro c b hb
      rw [AddSubgroup.mem_zmultiples_iff] at hb ⊢
      rcases hb with ⟨k, rfl⟩
      refine ⟨(c.val : ℤ) * k, ?_⟩
      rw [mul_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hps_mul_mem : ∀ (b : ZMod (p ^ r)), b ∈ L₀ → (b • ω) * (b • ω) ∈ {x : B | (eB.symm x).2 ∈ L₀} := by
      intro b hb
      -- Write `ω * ω = eB (c0, c1) = c0 • 1 + c1 • ω`; then `(b • ω)^2 = (b^2 * c0) • 1 + (b^2 * c1) • ω`,
      -- and `b^2 * c1 ∈ L₀`!
      set c := eB.symm (ω * ω)
      have hω2 : ω * ω = c.1 • (1 : B) + c.2 • ω := (eB.apply_symm_apply (ω * ω)).symm
      have hmul : (b • ω) * (b • ω) = eB (b * b * c.1, b * b * c.2) := by
        change (b • ω) * (b • ω) = (b * b * c.1) • (1 : B) + (b * b * c.2) • ω
        rw [smul_mul_smul_comm, hω2, smul_add, smul_smul, smul_smul]
      change (eB.symm ((b • ω) * (b • ω))).2 ∈ L₀
      rw [hmul, eB.symm_apply_apply]
      have hmem1 := hL₀_ideal (b * c.2) b hb
      rwa [show b * c.2 * b = b * b * c.2 by ring] at hmem1
    let T₀ : Subring B :=
      { carrier := {x : B | (eB.symm x).2 ∈ L₀}
        one_mem' := by
          have h1 : (1 : B) = eB (1, 0) := by change (1 : B) = (1 : ZMod (p ^ r)) • (1 : B) + (0 : ZMod (p ^ r)) • ω; simp
          change (eB.symm 1).2 ∈ L₀; rw [h1, eB.symm_apply_apply]; exact L₀.zero_mem
        zero_mem' := by change (eB.symm 0).2 ∈ L₀; rw [map_zero]; exact L₀.zero_mem
        add_mem' := fun {x y} hx hy => by
          change (eB.symm (x + y)).2 ∈ L₀; rw [map_add]; exact L₀.add_mem hx hy
        neg_mem' := fun {x} hx => by
          change (eB.symm (-x)).2 ∈ L₀; rw [map_neg]; exact L₀.neg_mem hx
        mul_mem' := fun {x y} hx hy => by
          set u := eB.symm x
          set v := eB.symm y
          have hx' : x = u.1 • (1 : B) + u.2 • ω := (eB.apply_symm_apply x).symm
          have hy' : y = v.1 • (1 : B) + v.2 • ω := (eB.apply_symm_apply y).symm
          set c := eB.symm (ω * ω)
          have hω2 : ω * ω = c.1 • (1 : B) + c.2 • ω := (eB.apply_symm_apply (ω * ω)).symm
          have hxy : x * y = eB (u.1 * v.1 + u.2 * v.2 * c.1, u.1 * v.2 + v.1 * u.2 + u.2 * v.2 * c.2) := by
            rw [hx', hy']
            change (u.1 • (1 : B) + u.2 • ω) * (v.1 • (1 : B) + v.2 • ω) =
              (u.1 * v.1 + u.2 * v.2 * c.1) • (1 : B) + (u.1 * v.2 + v.1 * u.2 + u.2 * v.2 * c.2) • ω
            simp only [Algebra.smul_def, map_add, map_mul, mul_one]
            have hω2' : ω * ω = algebraMap (ZMod (p ^ r)) B c.1 + algebraMap (ZMod (p ^ r)) B c.2 * ω := by
              simpa [Algebra.smul_def] using hω2
            calc (algebraMap (ZMod (p ^ r)) B u.1 + algebraMap (ZMod (p ^ r)) B u.2 * ω) *
                  (algebraMap (ZMod (p ^ r)) B v.1 + algebraMap (ZMod (p ^ r)) B v.2 * ω)
                = algebraMap (ZMod (p ^ r)) B u.1 * algebraMap (ZMod (p ^ r)) B v.1 +
                  (algebraMap (ZMod (p ^ r)) B u.1 * algebraMap (ZMod (p ^ r)) B v.2 +
                   algebraMap (ZMod (p ^ r)) B v.1 * algebraMap (ZMod (p ^ r)) B u.2) * ω +
                  (algebraMap (ZMod (p ^ r)) B u.2 * algebraMap (ZMod (p ^ r)) B v.2) * (ω * ω) := by ring
              _ = algebraMap (ZMod (p ^ r)) B u.1 * algebraMap (ZMod (p ^ r)) B v.1 +
                  (algebraMap (ZMod (p ^ r)) B u.1 * algebraMap (ZMod (p ^ r)) B v.2 +
                   algebraMap (ZMod (p ^ r)) B v.1 * algebraMap (ZMod (p ^ r)) B u.2) * ω +
                  (algebraMap (ZMod (p ^ r)) B u.2 * algebraMap (ZMod (p ^ r)) B v.2) *
                    (algebraMap (ZMod (p ^ r)) B c.1 + algebraMap (ZMod (p ^ r)) B c.2 * ω) := by rw [hω2']
              _ = _ := by ring
          change (eB.symm (x * y)).2 ∈ L₀
          rw [hxy, eB.symm_apply_apply]
          have hmem3 := hL₀_ideal (u.2 * c.2) v.2 hy
          rw [show u.2 * c.2 * v.2 = u.2 * v.2 * c.2 by ring] at hmem3
          exact L₀.add_mem (L₀.add_mem (hL₀_ideal u.1 v.2 hy) (hL₀_ideal v.1 u.2 hx)) hmem3 }
    have hLofT₀ : LofT T₀ = L₀ := by
      ext b
      change (eB.symm (b • ω)).2 ∈ L₀ ↔ b ∈ L₀
      have hb : b • ω = eB (0, b) := by change b • ω = (0 : ZMod (p ^ r)) • (1 : B) + b • ω; simp
      rw [hb, eB.symm_apply_apply]
    have hT₀_idx : T₀.toAddSubgroup.index = p ^ s := by
      rw [hT_idx T₀, hLofT₀]
      exact (zmod_pow_addSubgroup_unique hsr L₀).mpr rfl
    have hT₀_map : T₀.map ρ = ⊥ := by
      apply le_antisymm _ bot_le
      rintro y ⟨x, hx, rfl⟩
      have hx' : x = (eB.symm x).1 • (1 : B) + (eB.symm x).2 • ω := (eB.apply_symm_apply x).symm
      have hb_mem : (eB.symm x).2 ∈ L₀ := hx
      rw [AddSubgroup.mem_zmultiples_iff] at hb_mem
      rcases hb_mem with ⟨k, hk⟩
      have hρb : ρ ((eB.symm x).2 • ω) = 0 := by
        rw [← hk, zsmul_eq_mul, Algebra.smul_def, map_mul, map_mul, map_mul, map_natCast, map_natCast]
        have hps0 : ((p ^ s : ℕ) : E_B) = 0 := by
          rw [Nat.cast_pow]
          have hp0 : (p : E_B) = 0 := by
            rw [← map_natCast (algebraMap (ZMod p) E_B), ZMod.natCast_self, map_zero]
          rw [hp0, zero_pow (by omega)]
        rw [hps0, mul_zero, zero_mul]
      rw [hx', map_add, hρb, add_zero, ← ZMod.natCast_zmod_val (eB.symm x).1, Algebra.smul_def,
        map_mul, map_natCast, map_natCast, map_one, mul_one]
      exact natCast_mem (⊥ : Subring E_B) _
    have hsub : Subsingleton {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = ⊥} := ⟨huniq⟩
    let _ : Unique {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = ⊥} :=
      uniqueOfSubsingleton ⟨T₀, hT₀_idx, hT₀_map⟩
    exact Fintype.card_unique
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨T, hidx, hmap⟩ => ?_⟩
    have hLidx : (LofT T).index = p ^ s := by rw [← hT_idx]; exact hidx
    by_cases hs0 : s = 0
    · subst hs0
      have hLtop : LofT T = ⊤ := AddSubgroup.index_eq_one.mp (by simpa using hLidx)
      have hωT : ω ∈ T := by
        have : (1 : ZMod (p ^ r)) ∈ LofT T := by rw [hLtop]; trivial
        simpa [LofT] using this
      have : ρ ω ∈ (⊥ : Subring E_B) := by rw [← hmap]; exact ⟨ω, hωT, rfl⟩
      exact hω this
    · have hsgt : r < s := by omega
      have hle : (LofT T).index ≤ p ^ r := by
        have h1 := AddSubgroup.index_mul_card (LofT T)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at h1
        have hpos : 1 ≤ Fintype.card (LofT T) := Fintype.card_pos_iff.mpr ⟨⟨0, (LofT T).zero_mem⟩⟩
        calc (LofT T).index ≤ (LofT T).index * Fintype.card (LofT T) := Nat.le_mul_of_pos_right _ hpos
          _ = p ^ r := h1
      rw [hLidx] at hle
      have : p ^ r < p ^ s := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hsgt
      omega

/-- Helper for Block Lemma 3 (`(d, k) = (2, 2)`): given a subfield `A_B ⊆ E_B` of `ZMod p`-dimension 2
and at least one subring `T_ref ≤ B` mapping onto `A_B`, Newton-Hensel lifting produces a canonical
quadratic root `v₀ ∈ B` belonging to EVERY subring `T ≤ B` with `T.map ρ = A_B`. -/
private lemma block_rank4_exists_v0 {B E_B : Type*} [CommRing B] [CommRing E_B] [Fintype B] [Fintype E_B]
    {p r : ℕ} [Fact p.Prime] (hpr : (p : B) ^ r = 0)
    [Algebra (ZMod p) E_B] (hdimE : Module.finrank (ZMod p) E_B = 4)
    (ρ : B →+* E_B) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : B, ρ x = 0 ↔ (p : B) ∣ x)
    (A_B : Subring E_B)
    (hdimA : Module.finrank (ZMod p) (subringToZModSubmodule (p := p) A_B) = 2)
    (hAfld : ∀ x ∈ A_B, x ≠ 0 → ∃ y ∈ A_B, x * y = 1)
    (T_ref : Subring B) (hT_ref : T_ref.map ρ = A_B) :
    ∃ (v₀ : B) (c1 c0 : ℤ),
      v₀ ^ 2 + (c1 : B) * v₀ + (c0 : B) = 0 ∧
      ρ v₀ ∈ A_B ∧ ρ v₀ ∉ (⊥ : Subring E_B) ∧
      (∀ T : Subring B, T.map ρ = A_B → v₀ ∈ T) := by
  have h1ne : (1 : E_B) ≠ 0 := by
    intro h0
    have : Subsingleton E_B := subsingleton_of_zero_eq_one h0.symm
    have := Module.finrank_zero_of_subsingleton (R := ZMod p) (M := E_B)
    omega
  haveI : Nontrivial E_B := ⟨⟨1, 0, h1ne⟩⟩
  have hcharE : CharP E_B p := charP_of_injective_algebraMap (algebraMap (ZMod p) E_B).injective p
  have hcardA : Fintype.card A_B = p ^ 2 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := subringToZModSubmodule (p := p) A_B)
    rw [ZMod.card, hdimA] at hc
    exact (Fintype.card_congr (Equiv.refl _)).trans hc
  have hex_α : ∃ α : E_B, α ∈ A_B ∧ α ∉ (⊥ : Subring E_B) := by
    by_contra hnone
    push Not at hnone
    have hle : subringToZModSubmodule (p := p) A_B ≤ Submodule.span (ZMod p) {(1 : E_B)} := by
      intro y hy
      have hyb : y ∈ (⊥ : Subring E_B) := hnone y hy
      rw [Subring.mem_bot] at hyb
      rcases hyb with ⟨z, rfl⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨(z : ZMod p), by rw [Algebra.smul_def, map_intCast, mul_one]⟩
    have hdim_le := Submodule.finrank_mono hle
    rw [hdimA, finrank_span_singleton h1ne] at hdim_le
    omega
  obtain ⟨α, hαA, hαnotbot⟩ := hex_α
  have hisfA : IsField A_B :=
    { exists_pair_ne := ⟨1, 0, fun h => h1ne (congrArg Subtype.val h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx => by
        obtain ⟨y, hyA, hxy⟩ := hAfld x.1 x.2 (fun h => hx (Subtype.ext h))
        exact ⟨⟨y, hyA⟩, Subtype.ext hxy⟩ }
  let FA := {x : E_B // x ∈ A_B}
  letI : Field FA := hisfA.toField
  have hval_pow : ∀ (u : FA) (k : ℕ), (u ^ k).1 = u.1 ^ k := by
    intro u k; induction k with
    | zero => rfl
    | succ k ihk => rw [pow_succ, pow_succ]; change (u ^ k).1 * u.1 = _; rw [ihk]
  have hval_natCast : ∀ n : ℕ, ((n : FA) : E_B) = (n : E_B) := by
    intro n; induction n with
    | zero => rfl
    | succ n ihn => rw [Nat.cast_succ, Nat.cast_succ]; change ((n : FA) : E_B) + 1 = _; rw [ihn]
  have hα_pow : α ^ (p ^ 2) = α := by
    have hα0 : α ≠ 0 := fun h => hαnotbot (by rw [h]; exact Subring.zero_mem ⊥)
    let u : FAˣ := Units.mk0 ⟨α, hαA⟩ (fun h => hα0 (congrArg Subtype.val h))
    have hord : u ^ Fintype.card FAˣ = 1 := pow_card_eq_one
    have hcFA : Fintype.card FA = p ^ 2 := (Fintype.card_congr (Equiv.refl _)).trans hcardA
    have hcu : Fintype.card FAˣ = p ^ 2 - 1 := by rw [Fintype.card_units, hcFA]
    have h1 : (⟨α, hαA⟩ : FA) ^ (p ^ 2 - 1) = 1 := by
      have hval1 := congrArg (fun z : FAˣ => (z : FA)) hord
      rw [Units.val_pow_eq_pow_val, Units.val_one, hcu] at hval1
      exact hval1
    have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (Fact.out : p.Prime).pos
    have h2 : (⟨α, hαA⟩ : FA) ^ (p ^ 2) = ⟨α, hαA⟩ := by
      have : (⟨α, hαA⟩ : FA) ^ (p ^ 2) = (⟨α, hαA⟩ : FA) ^ (p ^ 2 - 1) * ⟨α, hαA⟩ := by
        conv_lhs => rw [← Nat.sub_add_cancel hp2_pos]
        exact pow_succ _ _
      rw [this, h1, one_mul]
    rw [← hval_pow ⟨α, hαA⟩ (p ^ 2), h2]
  have hcharFA : CharP FA p := CharP.mk fun n => by
    constructor
    · intro h
      have hv : (n : E_B) = 0 := by rw [← hval_natCast n]; exact congrArg Subtype.val h
      exact (CharP.cast_eq_zero_iff E_B p n).mp hv
    · intro h
      apply Subtype.ext
      exact (hval_natCast n).trans ((CharP.cast_eq_zero_iff E_B p n).mpr h)
  have hroots_Fp : ∀ x : FA, x ^ p = x → x.1 ∈ (⊥ : Subring E_B) := by
    let P : Polynomial FA := Polynomial.X ^ p - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun Q : Polynomial FA => Q.coeff p) h0
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, ite_true, show ¬(1 = p) by omega, ite_false, sub_zero] at hc
      exact one_ne_zero hc
    have hP_deg : P.natDegree ≤ p := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
      exact max_le le_rfl (Fact.out : p.Prime).pos
    let botFin : Finset FA := Finset.univ.image (fun z : ZMod p => (z.val : FA))
    have hbot_card : botFin.card = p := by
      have hinj : Function.Injective (fun z : ZMod p => (z.val : FA)) := by
        intro z1 z2 h
        have hv : ((z1.val : ℕ) : E_B) = ((z2.val : ℕ) : E_B) := by
          have h1 := congrArg Subtype.val h
          rw [hval_natCast z1.val, hval_natCast z2.val] at h1
          exact h1
        rw [← map_natCast (algebraMap (ZMod p) E_B), ← map_natCast (algebraMap (ZMod p) E_B),
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hv
        exact (algebraMap (ZMod p) E_B).injective hv
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    have hsub : botFin ⊆ P.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨z, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      have hnp : ∀ n : ℕ, (n : FA) ^ p = (n : FA) := by
        intro n; induction n with
        | zero => rw [Nat.cast_zero, zero_pow (Fact.out : p.Prime).ne_zero]
        | succ n ihn => rw [Nat.cast_succ, add_pow_char, ihn, one_pow]
      exact hnp z.val
    have heq_fin : botFin = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hbot_card]
        exact le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hP_deg))
    intro x hx
    have hx_mem : x ∈ botFin := by
      rw [heq_fin, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, hx]
    rcases Finset.mem_image.mp hx_mem with ⟨z, _, rfl⟩
    rw [hval_natCast z.val]
    exact natCast_mem (⊥ : Subring E_B) z.val
  have hα_frob_ne : α ^ p ≠ α := by
    intro h
    apply hαnotbot
    apply hroots_Fp ⟨α, hαA⟩
    apply Subtype.ext
    rw [hval_pow ⟨α, hαA⟩ p]
    exact h
  have htr_bot : -(α + α ^ p) ∈ (⊥ : Subring E_B) := by
    apply Subring.neg_mem
    have hmem : α + α ^ p ∈ A_B := A_B.add_mem hαA (A_B.pow_mem hαA p)
    apply hroots_Fp ⟨α + α ^ p, hmem⟩
    apply Subtype.ext
    rw [hval_pow _ p]
    change (α + α ^ p) ^ p = α + α ^ p
    rw [add_pow_char, ← pow_mul, ← sq, hα_pow, add_comm]
  have hnm_bot : α * α ^ p ∈ (⊥ : Subring E_B) := by
    have hmem : α * α ^ p ∈ A_B := A_B.mul_mem hαA (A_B.pow_mem hαA p)
    apply hroots_Fp ⟨α * α ^ p, hmem⟩
    apply Subtype.ext
    rw [hval_pow _ p]
    change (α * α ^ p) ^ p = α * α ^ p
    rw [mul_pow, ← pow_mul, ← sq, hα_pow, mul_comm]
  rw [Subring.mem_bot] at htr_bot hnm_bot
  rcases htr_bot with ⟨c1, hc1⟩
  rcases hnm_bot with ⟨c0, hc0⟩
  let g (x : B) : B := x ^ 2 + (c1 : B) * x + (c0 : B)
  let g' (x : B) : B := 2 * x + (c1 : B)
  have hg_α : α ^ 2 + (c1 : E_B) * α + (c0 : E_B) = 0 := by rw [hc1, hc0]; ring
  have hg'_α : 2 * α + (c1 : E_B) = α - α ^ p := by rw [hc1]; ring
  have hg'_ne : 2 * α + (c1 : E_B) ≠ 0 := by rw [hg'_α]; exact sub_ne_zero.mpr hα_frob_ne.symm
  have hunit_B : ∀ x : B, ρ x ∈ A_B → ρ x ≠ 0 → IsUnit x := by
    intro x hxA hx0
    obtain ⟨yE, _, hxyE⟩ := hAfld (ρ x) hxA hx0
    obtain ⟨y, hy⟩ := hsurj yE
    have hdvd : (p : B) ∣ 1 - x * y := (hker _).mp (by rw [map_sub, map_one, map_mul, hy, hxyE, sub_self])
    rcases hdvd with ⟨z, hz⟩
    have hnilp : (1 - x * y) ^ r = 0 := by rw [hz, mul_pow, hpr, zero_mul]
    have hgeom : (x * y) * (∑ i ∈ Finset.range r, (1 - x * y) ^ i) = 1 := by
      have h1 : (∑ i ∈ Finset.range r, (1 - x * y) ^ i) * (1 - (1 - x * y)) = 1 - (1 - x * y) ^ r :=
        geom_sum_mul_neg (1 - x * y) r
      rw [hnilp, sub_zero, sub_sub_cancel, mul_comm] at h1
      exact h1
    exact isUnit_iff_exists_inv.mpr ⟨y * ∑ i ∈ Finset.range r, (1 - x * y) ^ i, by
      rw [← mul_assoc]; exact hgeom⟩
  have hnewton : ∀ (T : Subring B), T.map ρ = A_B → ∃ v : B, v ∈ T ∧ g v = 0 ∧ ρ v = α := by
    intro T hT
    obtain ⟨t0, ht0T, ht0ρ⟩ := (SetLike.ext_iff.mp hT α).mpr hαA
    have hg'_memA : 2 * α + (c1 : E_B) ∈ A_B :=
      A_B.add_mem (A_B.mul_mem (natCast_mem A_B 2) hαA) (intCast_mem A_B c1)
    obtain ⟨sE, hsEA, hsE_inv⟩ := hAfld _ hg'_memA hg'_ne
    obtain ⟨s0, hs0T, hs0ρ⟩ := (SetLike.ext_iff.mp hT sE).mpr hsEA
    have hstep : ∀ k : ℕ, ∃ t s : B, t ∈ T ∧ s ∈ T ∧
        (p : B) ^ (k + 1) ∣ g t ∧ (p : B) ∣ 1 - s * g' t ∧ ρ t = α := by
      intro k
      induction k with
      | zero =>
        refine ⟨t0, s0, ht0T, hs0T, ?_, ?_, ht0ρ⟩
        · rw [pow_one]
          exact (hker _).mp (by
            simp only [g, map_add, map_pow, map_mul, map_intCast, ht0ρ]; exact hg_α)
        · exact (hker _).mp (by
            simp only [g', map_sub, map_one, map_mul, map_add, map_ofNat, map_intCast, hs0ρ, ht0ρ]
            rw [mul_comm, hsE_inv, sub_self])
      | succ k ih =>
        obtain ⟨t, s, htT, hsT, hgt, hsg, htρ⟩ := ih
        let t' : B := t - s * g t
        have ht'T : t' ∈ T := T.sub_mem htT (T.mul_mem hsT (T.add_mem (T.add_mem (T.pow_mem htT 2)
          (T.mul_mem (intCast_mem T c1) htT)) (intCast_mem T c0)))
        have hg_exp : g t' = g t * (1 - s * g' t) + (s * g t) ^ 2 := by simp only [g, g', t']; ring
        have hgt' : (p : B) ^ (k + 2) ∣ g t' := by
          rw [hg_exp]
          apply dvd_add
          · have hmul := mul_dvd_mul hgt hsg
            simpa [pow_succ] using hmul
          · have hsq : (p : B) ^ (k + 1) * (p : B) ^ (k + 1) ∣ g t * g t := mul_dvd_mul hgt hgt
            rw [← pow_add] at hsq
            have hle : k + 2 ≤ (k + 1) + (k + 1) := by omega
            have h1 : (p : B) ^ (k + 2) ∣ g t ^ 2 := by
              rw [sq]; exact dvd_trans (pow_dvd_pow (p : B) hle) hsq
            rw [mul_pow]
            exact dvd_mul_of_dvd_right h1 _
        have ht'ρ : ρ t' = α := by
          have hg0 : ρ (g t) = 0 := (hker _).mpr (dvd_trans (dvd_pow_self (p : B) (Nat.succ_ne_zero k)) hgt)
          simp only [t', map_sub, map_mul, hg0, mul_zero, sub_zero, htρ]
        have hsg' : (p : B) ∣ 1 - s * g' t' := by
          exact (hker _).mp (by
            have hdiff : ρ (g' t') = ρ (g' t) := by
              simp only [g', map_add, map_mul, map_ofNat, map_intCast, ht'ρ, htρ]
            have h0 : ρ (1 - s * g' t) = 0 := (hker _).mpr hsg
            rw [map_sub, map_mul, hdiff, ← map_mul, ← map_sub, h0])
        exact ⟨t', s, ht'T, hsT, hgt', hsg', ht'ρ⟩
    obtain ⟨v, _, hvT, _, hgv, _, hvρ⟩ := hstep r
    have hzero : (p : B) ^ (r + 1) = 0 := by rw [pow_succ, hpr, zero_mul]
    rw [hzero, zero_dvd_iff] at hgv
    exact ⟨v, hvT, hgv, hvρ⟩
  have hv_unique : ∀ v₁ v₂ : B, g v₁ = 0 → g v₂ = 0 → ρ v₁ = α → ρ v₂ = α → v₁ = v₂ := by
    intro v₁ v₂ hg1 hg2 hρ1 hρ2
    have hfac : (v₁ - v₂) * (v₁ + v₂ + (c1 : B)) = 0 := by
      have : g v₁ - g v₂ = (v₁ - v₂) * (v₁ + v₂ + (c1 : B)) := by simp only [g]; ring
      rw [← this, hg1, hg2, sub_self]
    have hu : IsUnit (v₁ + v₂ + (c1 : B)) := by
      apply hunit_B
      · simp only [map_add, map_intCast, hρ1, hρ2]
        rw [show α + α + (c1 : E_B) = 2 * α + (c1 : E_B) by ring]
        exact A_B.add_mem (A_B.mul_mem (natCast_mem A_B 2) hαA) (intCast_mem A_B c1)
      · simp only [map_add, map_intCast, hρ1, hρ2]
        rw [show α + α + (c1 : E_B) = 2 * α + (c1 : E_B) by ring]
        exact hg'_ne
    rcases hu with ⟨w, hw⟩
    have h0 := congrArg (· * ((w⁻¹ : Bˣ) : B)) hfac
    rw [zero_mul, mul_assoc, ← hw, Units.mul_inv, mul_one] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨v₀, _, hgv₀, hv₀ρ⟩ := hnewton T_ref hT_ref
  refine ⟨v₀, c1, c0, hgv₀, by rw [hv₀ρ]; exact hαA, by rw [hv₀ρ]; exact hαnotbot, ?_⟩
  intro T hT
  obtain ⟨v, hvT, hgv, hvρ⟩ := hnewton T hT
  have heq : v₀ = v := hv_unique v₀ v hgv₀ hgv hv₀ρ hvρ
  rwa [heq]

/-- Block Lemma 3 (`(d, k) = (2, 2)`): for any rank-4 free `ZMod (p^r)`-algebra `B` (`r ≥ 1`)
and subfield `A_B ⊆ E_B` of `ZMod p`-dimension 2, the number of subrings of `B` of index `p ^ s`
with mod-`p` image `A_B` is at most `1` if `2 ≤ s`, `Even s`, `s ≤ 2 * r`, and `0` otherwise. -/
private lemma block_rank4_card {B E_B : Type*} [CommRing B] [CommRing E_B] [Fintype B] [Fintype E_B]
    {p r : ℕ} [Fact p.Prime] (_hr : 1 ≤ r) (hpr : (p : B) ^ r = 0)
    (hcardB : Fintype.card B = (p ^ r) ^ 4)
    [Algebra (ZMod p) E_B] (hdimE : Module.finrank (ZMod p) E_B = 4)
    (ρ : B →+* E_B) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : B, ρ x = 0 ↔ (p : B) ∣ x)
    (A_B : Subring E_B)
    (hdimA : Module.finrank (ZMod p) (subringToZModSubmodule (p := p) A_B) = 2)
    (hAfld : ∀ x ∈ A_B, x ≠ 0 → ∃ y ∈ A_B, x * y = 1) (s : ℕ) :
    Fintype.card {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = A_B} ≤
      if 2 ≤ s ∧ Even s ∧ s ≤ 2 * r then 1 else 0 := by
  by_cases hne_fib : Nonempty {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = A_B}
  swap
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne_fib)]
    exact Nat.zero_le _
  obtain ⟨T_ref⟩ := hne_fib
  obtain ⟨v₀, c1, c0, hgv₀, hv₀A, hv₀notbot, hv₀_mem⟩ :=
    block_rank4_exists_v0 hpr hdimE ρ hsurj hker A_B hdimA hAfld T_ref.1 T_ref.2.2
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  letI : Algebra (ZMod (p ^ r)) B := (zmodRingHomOfNatCastZero (p ^ r) (by exact_mod_cast hpr)).toAlgebra
  have h1ne : (1 : E_B) ≠ 0 := by
    intro h0
    have : Subsingleton E_B := subsingleton_of_zero_eq_one h0.symm
    have := Module.finrank_zero_of_subsingleton (R := ZMod p) (M := E_B)
    omega
  haveI : Nontrivial E_B := ⟨⟨1, 0, h1ne⟩⟩
  have hcardA : Fintype.card A_B = p ^ 2 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := subringToZModSubmodule (p := p) A_B)
    rw [ZMod.card, hdimA] at hc
    exact (Fintype.card_congr (Equiv.refl _)).trans hc
  set α : E_B := ρ v₀
  -- Define the canonical subring `B₀ = {a • 1 + b • v₀ | a, b : ZMod (p^r)} ⊆ B`!
  let φ0 : (ZMod (p ^ r) × ZMod (p ^ r)) →+ B :=
    { toFun := fun ab => ab.1 • (1 : B) + ab.2 • v₀
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul]; abel }
  have hv₀_sq : v₀ * v₀ = (-(c0 : ZMod (p ^ r))) • (1 : B) + (-(c1 : ZMod (p ^ r))) • v₀ := by
    have h1 : v₀ ^ 2 = -(c0 : B) + -(c1 : B) * v₀ := by
      calc v₀ ^ 2 = (v₀ ^ 2 + (c1 : B) * v₀ + (c0 : B)) - (c0 : B) - (c1 : B) * v₀ := by ring
        _ = 0 - (c0 : B) - (c1 : B) * v₀ := by rw [hgv₀]
        _ = -(c0 : B) + -(c1 : B) * v₀ := by ring
    rw [← sq, h1]
    simp only [Algebra.smul_def, map_neg, map_intCast, mul_one]
  let B₀ : Subring B :=
    { carrier := Set.range φ0
      one_mem' := ⟨(1, 0), by simp [φ0]⟩
      zero_mem' := ⟨(0, 0), by simp [φ0]⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add φ0 x y⟩
      neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, map_neg φ0 x⟩
      mul_mem' := by
        rintro _ _ ⟨⟨a1, b1⟩, rfl⟩ ⟨⟨a2, b2⟩, rfl⟩
        refine ⟨(a1 * a2 - b1 * b2 * (c0 : ZMod (p ^ r)),
                 a1 * b2 + b1 * a2 - b1 * b2 * (c1 : ZMod (p ^ r))), ?_⟩
        change (a1 * a2 - b1 * b2 * (c0 : ZMod (p ^ r))) • (1 : B) +
          (a1 * b2 + b1 * a2 - b1 * b2 * (c1 : ZMod (p ^ r))) • v₀ =
          (a1 • (1 : B) + b1 • v₀) * (a2 • (1 : B) + b2 • v₀)
        have hv₀_sq' : v₀ * v₀ = -(c0 : B) + -(c1 : B) * v₀ := by
          simpa [Algebra.smul_def, map_neg, map_intCast, mul_one] using hv₀_sq
        simp only [Algebra.smul_def, map_sub, map_add, map_mul, map_intCast, mul_one]
        calc algebraMap (ZMod (p ^ r)) B a1 * algebraMap (ZMod (p ^ r)) B a2 -
              algebraMap (ZMod (p ^ r)) B b1 * algebraMap (ZMod (p ^ r)) B b2 * (c0 : B) +
              (algebraMap (ZMod (p ^ r)) B a1 * algebraMap (ZMod (p ^ r)) B b2 +
               algebraMap (ZMod (p ^ r)) B b1 * algebraMap (ZMod (p ^ r)) B a2 -
               algebraMap (ZMod (p ^ r)) B b1 * algebraMap (ZMod (p ^ r)) B b2 * (c1 : B)) * v₀
            = algebraMap (ZMod (p ^ r)) B a1 * algebraMap (ZMod (p ^ r)) B a2 +
              (algebraMap (ZMod (p ^ r)) B a1 * algebraMap (ZMod (p ^ r)) B b2 +
               algebraMap (ZMod (p ^ r)) B b1 * algebraMap (ZMod (p ^ r)) B a2) * v₀ +
              (algebraMap (ZMod (p ^ r)) B b1 * algebraMap (ZMod (p ^ r)) B b2) *
                (-(c0 : B) + -(c1 : B) * v₀) := by ring
          _ = algebraMap (ZMod (p ^ r)) B a1 * algebraMap (ZMod (p ^ r)) B a2 +
              (algebraMap (ZMod (p ^ r)) B a1 * algebraMap (ZMod (p ^ r)) B b2 +
               algebraMap (ZMod (p ^ r)) B b1 * algebraMap (ZMod (p ^ r)) B a2) * v₀ +
              (algebraMap (ZMod (p ^ r)) B b1 * algebraMap (ZMod (p ^ r)) B b2) * (v₀ * v₀) := by rw [← hv₀_sq']
          _ = _ := by ring }
  have hB₀_le : ∀ T : Subring B, T.map ρ = A_B → B₀ ≤ T := by
    intro T hT
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change a • (1 : B) + b • v₀ ∈ T
    have hsm : ∀ (c : ZMod (p ^ r)) (u : B), u ∈ T → c • u ∈ T := fun c u hu => by
      rw [← ZMod.natCast_zmod_val c, Algebra.smul_def, map_natCast]
      exact T.mul_mem (natCast_mem T c.val) hu
    exact T.add_mem (hsm a 1 T.one_mem) (hsm b v₀ (hv₀_mem T hT))
  have hB₀_map : B₀.map ρ = A_B := by
    apply le_antisymm
    · rw [← T_ref.2.2]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hB₀_le T_ref.1 T_ref.2.2 hx, rfl⟩
    · have hspan : Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {α} =
          subringToZModSubmodule (p := p) A_B := by
        apply Submodule.eq_of_le_of_finrank_eq
        · refine sup_le ?_ ?_
          · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr A_B.one_mem)
          · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀A)
        · have hdisj : Disjoint (Submodule.span (ZMod p) {(1 : E_B)}) (Submodule.span (ZMod p) {α}) := by
            rw [Submodule.disjoint_def]
            intro y hy1 hy2
            rw [Submodule.mem_span_singleton] at hy1 hy2
            rcases hy1 with ⟨a1, rfl⟩; rcases hy2 with ⟨a2, ha2⟩
            by_cases h2 : a2 = 0
            · subst h2; rw [zero_smul] at ha2; exact ha2.symm
            · exfalso; apply hv₀notbot
              have hαeq : α = (a2⁻¹ * a1) • (1 : E_B) := by
                calc α = a2⁻¹ • (a2 • α) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
                  _ = a2⁻¹ • (a1 • (1 : E_B)) := by rw [ha2]
                  _ = (a2⁻¹ * a1) • (1 : E_B) := by rw [smul_smul]
              change α ∈ (⊥ : Subring E_B)
              rw [hαeq, Algebra.smul_def, mul_one, ← ZMod.natCast_zmod_val (a2⁻¹ * a1), map_natCast]
              exact natCast_mem (⊥ : Subring E_B) _
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq
            (Submodule.span (ZMod p) {(1 : E_B)}) (Submodule.span (ZMod p) {α})
          rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton h1ne,
            finrank_span_singleton (fun h0 => hv₀notbot (by change α ∈ _; rw [h0]; exact Subring.zero_mem ⊥))] at h1
          rw [hdimA]; exact h1
      intro y hy
      have hym : y ∈ Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {α} := by
        rw [hspan]; exact hy
      rcases Submodule.mem_sup.mp hym with ⟨_, h1, _, h2, rfl⟩
      rcases Submodule.mem_span_singleton.mp h1 with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp h2 with ⟨b, rfl⟩
      refine ⟨(a.val : ZMod (p ^ r)) • (1 : B) + (b.val : ZMod (p ^ r)) • v₀,
        ⟨((a.val : ZMod (p ^ r)), (b.val : ZMod (p ^ r))), rfl⟩, ?_⟩
      have hsm : ∀ (n : ℕ) (u : B), ρ ((n : ZMod (p ^ r)) • u) = (n : ZMod p) • ρ u := by
        intro n u; rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast, map_natCast]
      rw [map_add, hsm, hsm, map_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  -- Pick `ω ∈ B` with `ρ ω ∉ A_B`, so `B ≃+ B₀ × B₀` via `(x, y) ↦ x + y * ω`!
  have hex_ω : ∃ ω : B, ρ ω ∉ A_B := by
    by_contra hnone; push Not at hnone
    have htop : subringToZModSubmodule (p := p) A_B = ⊤ := by
      ext y; simp only [Submodule.mem_top, iff_true]
      obtain ⟨x, rfl⟩ := hsurj y; exact hnone x
    have := hdimA
    rw [htop, finrank_top, hdimE] at this; omega
  obtain ⟨ω, hω⟩ := hex_ω
  have hisfA : IsField A_B :=
    { exists_pair_ne := ⟨1, 0, fun h => h1ne (congrArg Subtype.val h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx => by
        obtain ⟨y, hyA, hxy⟩ := hAfld x.1 x.2 (fun h => hx (Subtype.ext h))
        exact ⟨⟨y, hyA⟩, Subtype.ext hxy⟩ }
  let FA := {x : E_B // x ∈ A_B}
  letI : Field FA := hisfA.toField
  let ψ : (B₀ × B₀) →+ B :=
    { toFun := fun xy => xy.1.1 + xy.2.1 * ω
      map_zero' := by simp
      map_add' := fun x y => by
        change (x.1.1 + y.1.1) + (x.2.1 + y.2.1) * ω = (x.1.1 + x.2.1 * ω) + (y.1.1 + y.2.1 * ω)
        ring }
  have hψ_surj : Function.Surjective ψ := by
    have htop : ψ.range = ⊤ := by
      apply addSubgroup_eq_top_of_mod_p hpr
      intro x
      letI : Algebra FA E_B := A_B.subtype.toAlgebra
      have hdim_FA_E : Module.finrank FA E_B = 2 := by
        have hcE : Fintype.card E_B = p ^ 4 := by
          have := Module.card_eq_pow_finrank (K := ZMod p) (V := E_B)
          rwa [ZMod.card, hdimE] at this
        have hcFA : Fintype.card FA = p ^ 2 := (Fintype.card_congr (Equiv.refl _)).trans hcardA
        have hc := Module.card_eq_pow_finrank (K := FA) (V := E_B)
        rw [hcE, hcFA, ← pow_mul] at hc
        have hmul := (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hc
        omega
      have hspan_E : Submodule.span FA {(1 : E_B)} ⊔ Submodule.span FA {ρ ω} = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hdisj : Disjoint (Submodule.span FA {(1 : E_B)}) (Submodule.span FA {ρ ω}) := by
          rw [Submodule.disjoint_def]
          intro y hy1 hy2
          rw [Submodule.mem_span_singleton] at hy1 hy2
          rcases hy1 with ⟨a1, rfl⟩; rcases hy2 with ⟨a2, ha2⟩
          by_cases h2 : a2 = 0
          · subst h2
            have ha2' : (0 : E_B) * ρ ω = a1 • (1 : E_B) := ha2
            rw [zero_mul] at ha2'
            exact ha2'.symm
          · exfalso; apply hω
            have hρω : ρ ω = (a2⁻¹ * a1) • (1 : E_B) := by
              calc ρ ω = a2⁻¹ • (a2 • ρ ω) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
                _ = a2⁻¹ • (a1 • (1 : E_B)) := by rw [ha2]
                _ = (a2⁻¹ * a1) • (1 : E_B) := by rw [smul_smul]
            rw [hρω]; change (a2⁻¹ * a1).1 * 1 ∈ A_B; rw [mul_one]; exact (a2⁻¹ * a1).2
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span FA {(1 : E_B)}) (Submodule.span FA {ρ ω})
        rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton h1ne,
          finrank_span_singleton (fun h0 => hω (by rw [h0]; exact A_B.zero_mem))] at h1
        rw [hdim_FA_E]; exact h1
      have hmem : ρ x ∈ Submodule.span FA {(1 : E_B)} ⊔ Submodule.span FA {ρ ω} := by
        rw [hspan_E]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨_, h1, _, h2, hsum⟩
      rcases Submodule.mem_span_singleton.mp h1 with ⟨a1, rfl⟩
      rcases Submodule.mem_span_singleton.mp h2 with ⟨a2, rfl⟩
      obtain ⟨b1, hb1, hb1ρ⟩ := (SetLike.ext_iff.mp hB₀_map a1.1).mpr a1.2
      obtain ⟨b2, hb2, hb2ρ⟩ := (SetLike.ext_iff.mp hB₀_map a2.1).mpr a2.2
      have hρψ : ρ (ψ (⟨b1, hb1⟩, ⟨b2, hb2⟩)) = ρ x := by
        change ρ (b1 + b2 * ω) = ρ x
        rw [map_add, map_mul, hb1ρ, hb2ρ]
        have hsum' : a1.1 * 1 + a2.1 * ρ ω = ρ x := hsum
        rwa [mul_one] at hsum'
      rcases (hker (x - ψ (⟨b1, hb1⟩, ⟨b2, hb2⟩))).mp (by rw [map_sub, hρψ, sub_self]) with ⟨y, hy⟩
      exact ⟨ψ (⟨b1, hb1⟩, ⟨b2, hb2⟩), ⟨_, rfl⟩, y, by rw [← hy]; abel⟩
    intro x
    have hx : x ∈ ψ.range := by rw [htop]; trivial
    exact hx
  have hcardB₀_le : Fintype.card B₀ ≤ (p ^ r) ^ 2 := by
    have hsurj0 : Function.Surjective (fun ab : ZMod (p ^ r) × ZMod (p ^ r) =>
        (⟨φ0 ab, ⟨ab, rfl⟩⟩ : B₀)) := by
      rintro ⟨_, ab, rfl⟩; exact ⟨ab, rfl⟩
    have hle := Fintype.card_le_of_surjective _ hsurj0
    rwa [Fintype.card_prod, ZMod.card, ← sq] at hle
  have hcardB₀_ge : (p ^ r) ^ 2 ≤ Fintype.card B₀ := by
    have hle := Fintype.card_le_of_surjective ψ hψ_surj
    rw [hcardB, Fintype.card_prod] at hle
    have hsq : ((p ^ r) ^ 2) ^ 2 = (p ^ r) ^ 4 := by ring
    nlinarith
  have hcardB₀ : Fintype.card B₀ = (p ^ r) ^ 2 := le_antisymm hcardB₀_le hcardB₀_ge
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ_surj, by
      rw [Fintype.card_prod, hcardB₀, hcardB]; ring⟩
  let eB : (B₀ × B₀) ≃+ B := AddEquiv.ofBijective ψ hψ_bij
  -- Every `b ∈ B₀` with `ρ b ≠ 0` is a unit in `B₀`!
  have hunit_B₀ : ∀ b : B₀, ρ b.1 ≠ 0 → IsUnit b := by
    intro b hb0
    have hbA : ρ b.1 ∈ A_B := (SetLike.ext_iff.mp hB₀_map (ρ b.1)).mp ⟨b.1, b.2, rfl⟩
    obtain ⟨cE, hcEA, hbcE⟩ := hAfld (ρ b.1) hbA hb0
    obtain ⟨c, hcB₀, hcρ⟩ := (SetLike.ext_iff.mp hB₀_map cE).mpr hcEA
    have hdvd : (p : B) ∣ 1 - b.1 * c := (hker _).mp (by rw [map_sub, map_one, map_mul, hcρ, hbcE, sub_self])
    rcases hdvd with ⟨z, hz⟩
    let bc : B₀ := b * ⟨c, hcB₀⟩
    have hnilp : (1 - bc) ^ r = 0 := by
      apply Subtype.ext
      have hval : ((1 - bc) ^ r).1 = (1 - b.1 * c) ^ r := by simp [bc]
      rw [hval, hz, mul_pow, hpr, zero_mul]; rfl
    have hgeom : bc * (∑ i ∈ Finset.range r, (1 - bc) ^ i) = 1 := by
      have h1 : (∑ i ∈ Finset.range r, (1 - bc) ^ i) * (1 - (1 - bc)) = 1 - (1 - bc) ^ r :=
        geom_sum_mul_neg (1 - bc) r
      rw [hnilp, sub_zero, sub_sub_cancel, mul_comm] at h1
      exact h1
    exact isUnit_iff_exists_inv.mpr ⟨⟨c, hcB₀⟩ * ∑ i ∈ Finset.range r, (1 - bc) ^ i, by
      rw [← mul_assoc]; exact hgeom⟩
  have hφ0_bij : Function.Bijective (fun ab : ZMod (p ^ r) × ZMod (p ^ r) => (⟨φ0 ab, ⟨ab, rfl⟩⟩ : B₀)) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨by rintro ⟨_, ab, rfl⟩; exact ⟨ab, rfl⟩, ?_⟩
    rw [Fintype.card_prod, ZMod.card, hcardB₀, sq]
  have hB₀_ker : ∀ b : B₀, ρ b.1 = 0 ↔ (p : B₀) ∣ b := by
    intro b
    constructor
    · intro hb0
      obtain ⟨⟨a, c⟩, hab⟩ := hφ0_bij.2 b
      have hbval : b.1 = a • (1 : B) + c • v₀ := (congrArg Subtype.val hab).symm
      have hlin : (a.val : ZMod p) • (1 : E_B) + (c.val : ZMod p) • α = 0 := by
        have hsm : ∀ (n : ℕ) (u : B), ρ ((n : ZMod (p ^ r)) • u) = (n : ZMod p) • ρ u := by
          intro n u; rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast, map_natCast]
        have h1 := hb0
        rw [hbval, map_add, ← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val c, hsm, hsm, map_one] at h1
        exact h1
      have hc0 : (c.val : ZMod p) = 0 := by
        by_contra hne
        apply hv₀notbot
        have hαeq : α = (-(c.val : ZMod p)⁻¹ * (a.val : ZMod p)) • (1 : E_B) := by
          have h1 : (c.val : ZMod p) • α = -((a.val : ZMod p) • (1 : E_B)) := eq_neg_of_add_eq_zero_right hlin
          calc α = (c.val : ZMod p)⁻¹ • ((c.val : ZMod p) • α) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (c.val : ZMod p)⁻¹ • (-((a.val : ZMod p) • (1 : E_B))) := by rw [h1]
            _ = (-(c.val : ZMod p)⁻¹ * (a.val : ZMod p)) • (1 : E_B) := by
                rw [smul_neg, smul_smul, neg_mul, neg_smul]
        change α ∈ (⊥ : Subring E_B)
        rw [hαeq, Algebra.smul_def, mul_one, ← ZMod.natCast_zmod_val (-(c.val : ZMod p)⁻¹ * (a.val : ZMod p)), map_natCast]
        exact natCast_mem (⊥ : Subring E_B) _
      have ha0 : (a.val : ZMod p) = 0 := by
        rw [hc0, zero_smul, add_zero, Algebra.smul_def, mul_one] at hlin
        exact (algebraMap (ZMod p) E_B).injective (by simpa using hlin)
      rcases (ZMod.natCast_eq_zero_iff a.val p).mp ha0 with ⟨qa, hqa⟩
      rcases (ZMod.natCast_eq_zero_iff c.val p).mp hc0 with ⟨qc, hqc⟩
      refine ⟨⟨φ0 ((qa : ZMod (p ^ r)), (qc : ZMod (p ^ r))), ⟨_, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change b.1 = (p : B) * ((qa : ZMod (p ^ r)) • (1 : B) + (qc : ZMod (p ^ r)) • v₀)
      rw [hbval, mul_add]
      have hpa : (p : B) * ((qa : ZMod (p ^ r)) • (1 : B)) = a • (1 : B) := by
        rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap (ZMod (p ^ r)) B),
          ← map_mul, ← Nat.cast_mul, ← hqa, ZMod.natCast_zmod_val]
      have hpc : (p : B) * ((qc : ZMod (p ^ r)) • v₀) = c • v₀ := by
        rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap (ZMod (p ^ r)) B),
          ← map_mul, ← Nat.cast_mul, ← hqc, ZMod.natCast_zmod_val]
      rw [hpa, hpc]
    · rintro ⟨w, hw⟩
      have : b.1 = (p : B) * w.1 := by simpa using congrArg Subtype.val hw
      exact (hker b.1).mpr ⟨w.1, this⟩
  -- Every ideal `I` of `B₀` equals `Ideal.span {(p ^ k : B₀)}` for some `k ≤ r`, of index `p ^ (2 * k)`!
  have hideal_class : ∀ I : Ideal B₀, ∃ k : ℕ, k ≤ r ∧ I = Ideal.span {((p : B₀) ^ k)} ∧
      I.toAddSubgroup.index = p ^ (2 * k) := by
    intro I
    have hfactor : ∀ (m : ℕ) (x : B₀), x ≠ 0 → (p : B₀) ^ m ∣ x →
        ∃ k : ℕ, m ≤ k ∧ k < r ∧ ∃ u : B₀, IsUnit u ∧ x = (p : B₀) ^ k * u := by
      intro m
      suffices ∀ d : ℕ, ∀ m : ℕ, r - m = d → ∀ x : B₀, x ≠ 0 → (p : B₀) ^ m ∣ x →
          ∃ k : ℕ, m ≤ k ∧ k < r ∧ ∃ u : B₀, IsUnit u ∧ x = (p : B₀) ^ k * u by
        intro x hx hm; exact this (r - m) m rfl x hx hm
      intro d
      induction d with
      | zero =>
        intro m hm x hx hdiv
        rcases hdiv with ⟨y, hy⟩
        have hrm : r ≤ m := by omega
        have hp0 : (p : B₀) ^ m = 0 := by
          apply Subtype.ext
          have h1 : ((p : B₀) ^ m).1 = (p : B) ^ m := by simp
          rw [h1, ← Nat.add_sub_of_le hrm, pow_add, hpr, zero_mul]; rfl
        rw [hp0, zero_mul] at hy; exact (hx hy).elim
      | succ d ih =>
        intro m hm x hx hdiv
        rcases hdiv with ⟨y, hy⟩
        by_cases hy0 : ρ y.1 = 0
        · rcases (hB₀_ker y).mp hy0 with ⟨z, rfl⟩
          have hdvd1 : (p : B₀) ^ (m + 1) ∣ x := ⟨z, by rw [hy, pow_succ]; ring⟩
          obtain ⟨k, hk1, hk2, u, hu, hxu⟩ := ih (m + 1) (by omega) x hx hdvd1
          exact ⟨k, by omega, hk2, u, hu, hxu⟩
        · exact ⟨m, le_rfl, by omega, y, hunit_B₀ y hy0, hy⟩
    have hspan_idx : ∀ k : ℕ, k ≤ r → (Ideal.span {((p : B₀) ^ k)}).toAddSubgroup.index = p ^ (2 * k) := by
      intro k hk
      let L := AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r))
      have hL_idx : L.index = p ^ k := (zmod_pow_addSubgroup_unique hk L).mpr rfl
      have hmem_span : ∀ ab : ZMod (p ^ r) × ZMod (p ^ r),
          (⟨φ0 ab, ⟨ab, rfl⟩⟩ : B₀) ∈ Ideal.span {((p : B₀) ^ k)} ↔ ab.1 ∈ L ∧ ab.2 ∈ L := by
        intro ⟨a, b⟩
        rw [Ideal.mem_span_singleton]
        constructor
        · rintro ⟨w, hw⟩
          obtain ⟨⟨wa, wb⟩, hwa⟩ := hφ0_bij.2 w
          have h1 : (⟨φ0 (a, b), ⟨(a, b), rfl⟩⟩ : B₀) =
              ⟨φ0 (((p ^ k : ℕ) : ZMod (p ^ r)) * wa, ((p ^ k : ℕ) : ZMod (p ^ r)) * wb), ⟨_, rfl⟩⟩ := by
            rw [hw, ← hwa]
            apply Subtype.ext
            change (p : B) ^ k * (wa • (1 : B) + wb • v₀) =
              (((p ^ k : ℕ) : ZMod (p ^ r)) * wa) • (1 : B) +
              (((p ^ k : ℕ) : ZMod (p ^ r)) * wb) • v₀
            simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, Nat.cast_pow, mul_add]
            ring
          have hpair := hφ0_bij.1 h1
          have ha : a = ((p ^ k : ℕ) : ZMod (p ^ r)) * wa := congrArg Prod.fst hpair
          have hb : b = ((p ^ k : ℕ) : ZMod (p ^ r)) * wb := congrArg Prod.snd hpair
          refine ⟨?_, ?_⟩
          · rw [ha, AddSubgroup.mem_zmultiples_iff]
            exact ⟨(wa.val : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]⟩
          · rw [hb, AddSubgroup.mem_zmultiples_iff]
            exact ⟨(wb.val : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]⟩
        · rintro ⟨ha, hb⟩
          rw [AddSubgroup.mem_zmultiples_iff] at ha hb
          rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩
          refine ⟨⟨φ0 ((ka : ZMod (p ^ r)), (kb : ZMod (p ^ r))), ⟨_, rfl⟩⟩, ?_⟩
          apply Subtype.ext
          change (ka • ((p ^ k : ℕ) : ZMod (p ^ r))) • (1 : B) +
            (kb • ((p ^ k : ℕ) : ZMod (p ^ r))) • v₀ =
            (p : B) ^ k * ((ka : ZMod (p ^ r)) • (1 : B) + (kb : ZMod (p ^ r)) • v₀)
          simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, map_intCast, eq_intCast,
            Nat.cast_pow, mul_add]
          ring
      let eB₀ : (ZMod (p ^ r) × ZMod (p ^ r)) ≃+ B₀ :=
        AddEquiv.ofBijective
          ({ toFun := fun ab => ⟨φ0 ab, ⟨ab, rfl⟩⟩
             map_zero' := Subtype.ext (map_zero φ0)
             map_add' := fun x y => Subtype.ext (map_add φ0 x y) } : (ZMod (p ^ r) × ZMod (p ^ r)) →+ B₀) hφ0_bij
      have hcomap : (Ideal.span {((p : B₀) ^ k)}).toAddSubgroup.comap eB₀.toAddMonoidHom = L.prod L := by
        ext ⟨a, b⟩; exact hmem_span (a, b)
      have hidx_eq : (Ideal.span {((p : B₀) ^ k)}).toAddSubgroup.index = (L.prod L).index := by
        rw [← hcomap]
        exact (AddSubgroup.index_comap_of_surjective _ eB₀.surjective).symm
      rw [hidx_eq]
      have hprod_idx : (L.prod L).index = L.index * L.index := by
        have h1 := AddSubgroup.index_mul_card (L.prod L)
        have h2 := AddSubgroup.index_mul_card L
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2
        have hcardP : Fintype.card (L.prod L) = Fintype.card L * Fintype.card L := by
          let eP : L.prod L ≃ L × L :=
            { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
              invFun := fun xy => ⟨(xy.1.1, xy.2.1), ⟨xy.1.2, xy.2.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr eP, Fintype.card_prod]
        rw [hcardP, Fintype.card_prod, ← h2] at h1
        have hmul : (L.prod L).index * (Fintype.card L * Fintype.card L) =
            (L.index * L.index) * (Fintype.card L * Fintype.card L) := by
          calc _ = (L.index * Fintype.card L) * (L.index * Fintype.card L) := h1
            _ = (L.index * L.index) * (Fintype.card L * Fintype.card L) := by ring
        have hpos : 0 < Fintype.card L * Fintype.card L :=
          mul_pos (Fintype.card_pos_iff.mpr ⟨⟨0, L.zero_mem⟩⟩) (Fintype.card_pos_iff.mpr ⟨⟨0, L.zero_mem⟩⟩)
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      rw [hprod_idx, hL_idx, ← pow_add, two_mul]
    have hex_k : ∃ k : ℕ, k ≤ r ∧ (p : B₀) ^ k ∈ I := by
      refine ⟨r, le_rfl, ?_⟩
      have hpr0 : (p : B₀) ^ r = 0 := Subtype.ext (by change (p : B) ^ r = 0; exact hpr)
      rw [hpr0]; exact I.zero_mem
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hI_eq : I = Ideal.span {((p : B₀) ^ k)} := by
      apply le_antisymm
      · intro x hx
        by_cases hx0 : x = 0
        · rw [hx0]; exact Submodule.zero_mem _
        · obtain ⟨m, _, hmr, u, hu, hxu⟩ := hfactor 0 x hx0 (by simp)
          have hpm_mem : (p : B₀) ^ m ∈ I := by
            rcases hu with ⟨w, hw⟩
            have : (p : B₀) ^ m = x * ((w⁻¹ : B₀ˣ) : B₀) := by rw [hxu, mul_assoc, ← hw, Units.mul_inv, mul_one]
            rw [this]; exact I.mul_mem_right _ hx
          have hkm : k ≤ m := Nat.find_min' hex_k ⟨le_of_lt hmr, hpm_mem⟩
          rw [Ideal.mem_span_singleton, hxu]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (p : B₀) hkm) u
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk_spec.2)
    exact ⟨k, hk_spec.1, hI_eq, hI_eq ▸ hspan_idx k hk_spec.1⟩
  let IofT (T : Subring B) (hT : T.map ρ = A_B) : Ideal B₀ :=
    { carrier := {b : B₀ | b.1 * ω ∈ T}
      add_mem' := fun {b1 b2} h1 h2 => by
        change (b1.1 + b2.1) * ω ∈ T; rw [add_mul]; exact T.add_mem h1 h2
      zero_mem' := by change 0 * ω ∈ T; rw [zero_mul]; exact T.zero_mem
      smul_mem' := fun c {b} hb => by
        change (c.1 * b.1) * ω ∈ T; rw [mul_assoc]
        exact T.mul_mem (hB₀_le T hT c.2) hb }
  have hT_iff : ∀ (T : Subring B) (hT : T.map ρ = A_B) (x y : B₀),
      eB (x, y) ∈ T ↔ y ∈ IofT T hT := by
    intro T hT x y
    change x.1 + y.1 * ω ∈ T ↔ y.1 * ω ∈ T
    constructor
    · intro h; simpa using T.sub_mem h (hB₀_le T hT x.2)
    · intro h; exact T.add_mem (hB₀_le T hT x.2) h
  have hT_idx : ∀ (T : Subring B) (hT : T.map ρ = A_B),
      T.toAddSubgroup.index = (IofT T hT).toAddSubgroup.index := by
    intro T hT
    let q : (B ⧸ T.toAddSubgroup) ≃ (B₀ ⧸ (IofT T hT).toAddSubgroup) :=
      { toFun := QuotientAddGroup.lift T.toAddSubgroup
          ((QuotientAddGroup.mk' (IofT T hT).toAddSubgroup).comp ((AddMonoidHom.snd B₀ B₀).comp eB.symm.toAddMonoidHom))
          (fun x hx => by
            change QuotientAddGroup.mk (eB.symm x).2 = (0 : B₀ ⧸ (IofT T hT).toAddSubgroup)
            rw [QuotientAddGroup.eq_zero_iff]
            have hx' : eB (eB.symm x) ∈ T := by simpa using hx
            exact (hT_iff T hT (eB.symm x).1 (eB.symm x).2).mp hx')
        invFun := QuotientAddGroup.lift (IofT T hT).toAddSubgroup
          ((QuotientAddGroup.mk' T.toAddSubgroup).comp (eB.toAddMonoidHom.comp (AddMonoidHom.inr B₀ B₀)))
          (fun y hy => by
            change QuotientAddGroup.mk (eB (0, y)) = (0 : B ⧸ T.toAddSubgroup)
            rw [QuotientAddGroup.eq_zero_iff]
            exact (hT_iff T hT 0 y).mpr hy)
        left_inv := fun qx => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective T.toAddSubgroup qx
          change QuotientAddGroup.mk (eB (0, (eB.symm x).2)) = QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq]
          have h3 : -(eB (0, (eB.symm x).2)) + eB (eB.symm x) = (eB.symm x).1.1 := by
            change -((0 : B) + (eB.symm x).2.1 * ω) + ((eB.symm x).1.1 + (eB.symm x).2.1 * ω) = _
            rw [zero_add]; abel
          rw [eB.apply_symm_apply] at h3
          change -(eB (0, (eB.symm x).2)) + x ∈ T
          rw [h3]; exact hB₀_le T hT (eB.symm x).1.2
        right_inv := fun qy => by
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (IofT T hT).toAddSubgroup qy
          change QuotientAddGroup.mk (eB.symm (eB (0, y))).2 = QuotientAddGroup.mk y
          rw [eB.symm_apply_apply] }
    rw [AddSubgroup.index, AddSubgroup.index]
    exact Nat.card_congr q
  have hT_k : ∀ T : {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = A_B},
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ s = 2 * k ∧ IofT T.1 T.2.2 = Ideal.span {((p : B₀) ^ k)} := by
    intro T
    obtain ⟨k, hkr, hIeq, hIidx⟩ := hideal_class (IofT T.1 T.2.2)
    have hs_eq : s = 2 * k := by
      have h1 : p ^ s = p ^ (2 * k) := by rw [← T.2.1, hT_idx T.1 T.2.2, hIidx]
      exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) h1
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hIeq
      have h1mem : (1 : B₀) ∈ IofT T.1 T.2.2 := by rw [hIeq]; exact Ideal.subset_span (Set.mem_singleton _)
      have hωT : ω ∈ T.1 := by simpa [IofT] using h1mem
      exact hω ((SetLike.ext_iff.mp T.2.2 (ρ ω)).mp ⟨ω, hωT, rfl⟩)
    exact ⟨k, hk1, hkr, hs_eq, hIeq⟩
  split_ifs with hscond
  · have hsub : Subsingleton {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = A_B} := by
      refine ⟨fun T₁ T₂ => Subtype.ext ?_⟩
      obtain ⟨k1, _, _, hs1, hI1⟩ := hT_k T₁
      obtain ⟨k2, _, _, hs2, hI2⟩ := hT_k T₂
      have hk12 : k1 = k2 := by omega
      subst hk12
      ext x
      have hx : x = eB (eB.symm x) := (eB.apply_symm_apply x).symm
      rw [hx, hT_iff T₁.1 T₁.2.2, hT_iff T₂.1 T₂.2.2, hI1, hI2]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  · exfalso
    obtain ⟨k, hk1, hkr, hs_eq, _⟩ := hT_k T_ref
    exact hscond ⟨by omega, ⟨k, by omega⟩, by omega⟩

/-- Divisibility in `ZMod (p ^ r)` by `p ^ k` (`k ≤ r`): `((p ^ k : ℕ) : ZMod (p ^ r)) ∣ x ↔ p ^ k ∣ x.val`. -/
private lemma zmod_pow_dvd_iff {p r k : ℕ} [Fact p.Prime] (hkr : k ≤ r) (x : ZMod (p ^ r)) :
    ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ x ↔ p ^ k ∣ x.val := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  constructor
  · rintro ⟨y, hy⟩
    have hval : x.val = (p ^ k * y.val) % p ^ r := by
      have h1 : x = ((p ^ k * y.val : ℕ) : ZMod (p ^ r)) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hy]
      rw [h1, ZMod.val_natCast]
    rw [hval]
    have hd1 : p ^ k ∣ p ^ k * y.val := dvd_mul_right _ _
    have hd2 : p ^ k ∣ p ^ r := pow_dvd_pow p hkr
    exact (Nat.dvd_mod_iff hd2).mpr hd1
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ r)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]

/-- The subgroup of `(ZMod (p ^ r))²` of level `a` (`1 ≤ a ≤ r`) and index `p ^ (a + b)` (`a ≤ b ≤ r`)
corresponding to a chart point `z : Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1))`. -/
private def rank3ChartSubgroup (p r a b : ℕ)
    (z : Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1))) :
    AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)) :=
  match z with
  | Sum.inl y =>
      { carrier := {u | ((p ^ a : ℕ) : ZMod (p ^ r)) ∣ u.1 ∧
                        ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ (u.2 - (y.val : ZMod (p ^ r)) * u.1)}
        zero_mem' := ⟨dvd_zero _, by simp⟩
        add_mem' := fun {u v} hu hv =>
          ⟨dvd_add hu.1 hv.1, by
            have h := dvd_add hu.2 hv.2
            rwa [show (u.2 - (y.val : ZMod (p ^ r)) * u.1) + (v.2 - (y.val : ZMod (p ^ r)) * v.1) =
              (u.2 + v.2) - (y.val : ZMod (p ^ r)) * (u.1 + v.1) by ring] at h⟩
        neg_mem' := fun {u} hu =>
          ⟨dvd_neg.mpr hu.1, by
            have h := dvd_neg.mpr hu.2
            rwa [show -(u.2 - (y.val : ZMod (p ^ r)) * u.1) =
              (-u.2) - (y.val : ZMod (p ^ r)) * (-u.1) by ring] at h⟩ }
  | Sum.inr x =>
      { carrier := {u | ((p ^ a : ℕ) : ZMod (p ^ r)) ∣ u.2 ∧
                        ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ (u.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * u.2)}
        zero_mem' := ⟨dvd_zero _, by simp⟩
        add_mem' := fun {u v} hu hv =>
          ⟨dvd_add hu.1 hv.1, by
            have h := dvd_add hu.2 hv.2
            rwa [show (u.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * u.2) +
                (v.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * v.2) =
              (u.1 + v.1) - ((p * x.val : ℕ) : ZMod (p ^ r)) * (u.2 + v.2) by ring] at h⟩
        neg_mem' := fun {u} hu =>
          ⟨dvd_neg.mpr hu.1, by
            have h := dvd_neg.mpr hu.2
            rwa [show -(u.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * u.2) =
              (-u.1) - ((p * x.val : ℕ) : ZMod (p ^ r)) * (-u.2) by ring] at h⟩ }

/-- Predicate for a subgroup `L ≤ (ZMod (p ^ r))²` having exact `p`-level `a` (`1 ≤ a ≤ r`). -/
private def hasLevel2 (p r a : ℕ) (L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r))) : Prop :=
  (∀ u ∈ L, ((p ^ a : ℕ) : ZMod (p ^ r)) ∣ u.1 ∧ ((p ^ a : ℕ) : ZMod (p ^ r)) ∣ u.2) ∧
  (a < r → ∃ u ∈ L, ¬(((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) ∣ u.1 ∧ ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) ∣ u.2))

/-- Helper for Block Lemma 4: basic properties of level-`a` subgroups of `(ZMod (p ^ r))²`:
1. Every `L` of level `a` and index `p ^ s` has `2 * a ≤ s ≤ r + a`, and setting `b = s - a`, `p ^ b • ⊤ ≤ L`.
2. For `a < b ≤ r`, `rank3ChartSubgroup p r a b` gives an INJECTIVE parameterization of all level-`a`
   subgroups of index `p ^ (a + b)`! -/
private lemma rank3_level_bounds {p r a s : ℕ} [Fact p.Prime] (ha1 : 1 ≤ a) (har : a ≤ r)
    (L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)))
    (hidx : L.index = p ^ s) (hlev : hasLevel2 p r a L) :
    2 * a ≤ s ∧ s ≤ r + a ∧
    ∀ u : ZMod (p ^ r) × ZMod (p ^ r),
      ((p ^ (s - a) : ℕ) : ZMod (p ^ r)) ∣ u.1 →
      ((p ^ (s - a) : ℕ) : ZMod (p ^ r)) ∣ u.2 → u ∈ L := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  let Ma : AddSubgroup (ZMod (p ^ r)) := AddSubgroup.zmultiples ((p ^ a : ℕ) : ZMod (p ^ r))
  have hMa_idx : Ma.index = p ^ a := (zmod_pow_addSubgroup_unique har Ma).mpr rfl
  have hMa_mem : ∀ x : ZMod (p ^ r), x ∈ Ma ↔ ((p ^ a : ℕ) : ZMod (p ^ r)) ∣ x := by
    intro x
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨(k : ZMod (p ^ r)), by rw [zsmul_eq_mul, mul_comm]⟩
    · rintro ⟨y, rfl⟩; exact ⟨(y.val : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]⟩
  have hL_le : L ≤ Ma.prod Ma := by
    intro u hu
    exact ⟨(hMa_mem u.1).mpr (hlev.1 u hu).1, (hMa_mem u.2).mpr (hlev.1 u hu).2⟩
  have hprod_idx : (Ma.prod Ma).index = p ^ (2 * a) := by
    have h1 := AddSubgroup.index_mul_card (Ma.prod Ma)
    have h2 := AddSubgroup.index_mul_card Ma
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2
    have hcardP : Fintype.card (Ma.prod Ma) = Fintype.card Ma * Fintype.card Ma := by
      let eP : Ma.prod Ma ≃ Ma × Ma :=
        { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          invFun := fun xy => ⟨(xy.1.1, xy.2.1), ⟨xy.1.2, xy.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eP, Fintype.card_prod]
    rw [hcardP, Fintype.card_prod, ← h2] at h1
    have hpos : 0 < Fintype.card Ma * Fintype.card Ma :=
      mul_pos (Fintype.card_pos_iff.mpr ⟨⟨0, Ma.zero_mem⟩⟩) (Fintype.card_pos_iff.mpr ⟨⟨0, Ma.zero_mem⟩⟩)
    have hmul : (Ma.prod Ma).index * (Fintype.card Ma * Fintype.card Ma) =
        (Ma.index * Ma.index) * (Fintype.card Ma * Fintype.card Ma) := by
      calc _ = (Ma.index * Fintype.card Ma) * (Ma.index * Fintype.card Ma) := h1
        _ = (Ma.index * Ma.index) * (Fintype.card Ma * Fintype.card Ma) := by ring
    have heq := Nat.eq_of_mul_eq_mul_right hpos hmul
    rw [heq, hMa_idx, ← pow_add, two_mul]
  have h2a_le : 2 * a ≤ s := by
    have hdvd : (Ma.prod Ma).index ∣ L.index := AddSubgroup.index_dvd_of_le hL_le
    rw [hprod_idx, hidx] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdvd
  have hs_le : s ≤ r + a := by
    by_cases hlt : a < r
    · obtain ⟨u, huL, hunot⟩ := hlev.2 hlt
      -- `u` has additive order at least `p ^ (r - a)` in `L`!
      have hcardL_ge : p ^ (r - a) ≤ Fintype.card L := by
        -- Show `k : Fin (p ^ (r - a)) ↦ k.val • u` is injective into `L`!
        let f : Fin (p ^ (r - a)) → L := fun k => ⟨k.val • u, L.nsmul_mem huL k.val⟩
        have hf_inj : Function.Injective f := by
          intro k1 k2 h
          have heq : k1.val • u = k2.val • u := congrArg Subtype.val h
          -- Suppose wlog `k1.val ≤ k2.val`, let `d = k2.val - k1.val < p ^ (r - a)`.
          have hd_zero : ∀ d : ℕ, d < p ^ (r - a) → d • u = 0 → d = 0 := by
            intro d hd hdu
            by_contra hd0
            have h1 : (d : ZMod (p ^ r)) * u.1 = 0 := by
              have := congrArg Prod.fst hdu; simpa [nsmul_eq_mul] using this
            have h2 : (d : ZMod (p ^ r)) * u.2 = 0 := by
              have := congrArg Prod.snd hdu; simpa [nsmul_eq_mul] using this
            have hv1 : p ^ a ∣ u.1.val := (zmod_pow_dvd_iff har u.1).mp (hlev.1 u huL).1
            have hv2 : p ^ a ∣ u.2.val := (zmod_pow_dvd_iff har u.2).mp (hlev.1 u huL).2
            rcases hv1 with ⟨q1, hq1⟩; rcases hv2 with ⟨q2, hq2⟩
            -- At least one of `q1, q2` is not divisible by `p` (else `p^(a+1)` divides both!).
            have hnot_both : ¬(p ∣ q1 ∧ p ∣ q2) := by
              rintro ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
              apply hunot
              refine ⟨(zmod_pow_dvd_iff (by omega) u.1).mpr ⟨t1, ?_⟩,
                      (zmod_pow_dvd_iff (by omega) u.2).mpr ⟨t2, ?_⟩⟩
              · rw [hq1, ht1, pow_succ]; ring
              · rw [hq2, ht2, pow_succ]; ring
            have hcheck : ∀ q : ℕ, (d : ZMod (p ^ r)) * ((p ^ a * q : ℕ) : ZMod (p ^ r)) = 0 →
                ¬(p ∣ q) → False := by
              intro q hmul hndvd
              rw [← Nat.cast_mul] at hmul
              have hdvd_r : p ^ r ∣ d * (p ^ a * q) := (ZMod.natCast_eq_zero_iff _ _).mp hmul
              have hrew : d * (p ^ a * q) = p ^ a * (d * q) := by ring
              rw [hrew, show p ^ r = p ^ a * p ^ (r - a) by rw [← pow_add, Nat.add_sub_of_le har]] at hdvd_r
              have hdvd_ra : p ^ (r - a) ∣ d * q :=
                Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos a) hdvd_r
              have hcop : Nat.Coprime (p ^ (r - a)) q :=
                ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).pow_left (r - a)
              have hdvd_d : p ^ (r - a) ∣ d := hcop.dvd_of_dvd_mul_right hdvd_ra
              exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd_d) (not_le.mpr hd)
            have hmul1 : (d : ZMod (p ^ r)) * ((p ^ a * q1 : ℕ) : ZMod (p ^ r)) = 0 := by
              rwa [← hq1, ZMod.natCast_zmod_val]
            have hmul2 : (d : ZMod (p ^ r)) * ((p ^ a * q2 : ℕ) : ZMod (p ^ r)) = 0 := by
              rwa [← hq2, ZMod.natCast_zmod_val]
            by_cases hq1p : p ∣ q1
            · exact hcheck q2 hmul2 (fun hq2p => hnot_both ⟨hq1p, hq2p⟩)
            · exact hcheck q1 hmul1 hq1p
          apply Fin.ext
          rcases le_total k1.val k2.val with hle | hle
          · have hsub : (k2.val - k1.val) • u = 0 := by
              have h1 : (k2.val - k1.val) • u + k1.val • u = k2.val • u := by
                rw [← add_nsmul, Nat.sub_add_cancel hle]
              rw [← heq] at h1
              exact add_right_cancel (b := k1.val • u) (by simpa using h1)
            have h0 := hd_zero (k2.val - k1.val) (by omega) hsub
            omega
          · have hsub : (k1.val - k2.val) • u = 0 := by
              have h1 : (k1.val - k2.val) • u + k2.val • u = k1.val • u := by
                rw [← add_nsmul, Nat.sub_add_cancel hle]
              rw [heq] at h1
              exact add_right_cancel (b := k2.val • u) (by simpa using h1)
            have h0 := hd_zero (k1.val - k2.val) (by omega) hsub
            omega
        have := Fintype.card_le_of_injective f hf_inj
        rwa [Fintype.card_fin] at this
      have hlag := AddSubgroup.index_mul_card L
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, hidx] at hlag
      have hpow_le : p ^ s * p ^ (r - a) ≤ p ^ r * p ^ r := by
        calc p ^ s * p ^ (r - a) ≤ p ^ s * Fintype.card L := Nat.mul_le_mul_left _ hcardL_ge
          _ = p ^ r * p ^ r := hlag
      rw [← pow_add, ← pow_add] at hpow_le
      have hexp := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hpow_le
      omega
    · have har_eq : a = r := by omega
      subst har_eq
      have hLbot : L = ⊥ := by
        ext u
        simp only [AddSubgroup.mem_bot]
        constructor
        · intro hu
          have h1 := (hlev.1 u hu).1
          have h2 := (hlev.1 u hu).2
          rw [ZMod.natCast_self, zero_dvd_iff] at h1 h2
          exact Prod.ext h1 h2
        · rintro rfl; exact L.zero_mem
      have hlag := AddSubgroup.index_mul_card L
      have hbot1 : Nat.card (⊥ : AddSubgroup (ZMod (p ^ a) × ZMod (p ^ a))) = 1 := Nat.card_unique
      rw [hidx, hLbot, hbot1, mul_one, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
        ← pow_add] at hlag
      have hs_eq := (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hlag
      omega
  refine ⟨h2a_le, hs_le, ?_⟩
  -- Show `p ^ (s - a) • ⊤ ≤ L` by Lagrange on `(Ma.prod Ma) ⧸ L` (of order `p ^ (s - 2 * a)`)!
  intro u hu1 hu2
  have hba : s - a ≤ r := by omega
  have h1 : p ^ (s - a) ∣ u.1.val := (zmod_pow_dvd_iff hba u.1).mp hu1
  have h2 : p ^ (s - a) ∣ u.2.val := (zmod_pow_dvd_iff hba u.2).mp hu2
  rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
  -- Write `u = p ^ (s - 2 * a) • v` with `v ∈ Ma.prod Ma`!
  let v : ZMod (p ^ r) × ZMod (p ^ r) :=
    (((p ^ a * q1 : ℕ) : ZMod (p ^ r)), ((p ^ a * q2 : ℕ) : ZMod (p ^ r)))
  have hv_mem : v ∈ Ma.prod Ma := by
    refine ⟨(hMa_mem _).mpr ⟨(q1 : ZMod (p ^ r)), by change ((p ^ a * q1 : ℕ) : ZMod (p ^ r)) = _; rw [Nat.cast_mul]⟩,
            (hMa_mem _).mpr ⟨(q2 : ZMod (p ^ r)), by change ((p ^ a * q2 : ℕ) : ZMod (p ^ r)) = _; rw [Nat.cast_mul]⟩⟩
  have hu_eq : u = p ^ (s - 2 * a) • v := by
    apply Prod.ext
    · change u.1 = p ^ (s - 2 * a) • ((p ^ a * q1 : ℕ) : ZMod (p ^ r))
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add,
        show s - 2 * a + a = s - a by omega, ← hq1, ZMod.natCast_zmod_val]
    · change u.2 = p ^ (s - 2 * a) • ((p ^ a * q2 : ℕ) : ZMod (p ^ r))
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add,
        show s - 2 * a + a = s - a by omega, ← hq2, ZMod.natCast_zmod_val]
  -- Order of the quotient `(Ma.prod Ma) ⧸ L.addSubgroupOf (Ma.prod Ma)` is `p ^ (s - 2 * a)`!
  have hrel : (L.addSubgroupOf (Ma.prod Ma)).index = p ^ (s - 2 * a) := by
    have hmul := AddSubgroup.relIndex_mul_index hL_le
    rw [hprod_idx, hidx] at hmul
    have hpos : 0 < p ^ (2 * a) := pow_pos (Fact.out : p.Prime).pos _
    have hpow : p ^ (s - 2 * a) * p ^ (2 * a) = p ^ s := by
      rw [← pow_add, Nat.sub_add_cancel h2a_le]
    rw [AddSubgroup.relIndex] at hmul
    exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hpow.symm)
  have hord : ((L.addSubgroupOf (Ma.prod Ma)).index) • (⟨v, hv_mem⟩ : Ma.prod Ma) ∈ L.addSubgroupOf (Ma.prod Ma) := by
    have hq0 : (L.addSubgroupOf (Ma.prod Ma)).index •
        (QuotientAddGroup.mk (⟨v, hv_mem⟩ : Ma.prod Ma) : (Ma.prod Ma) ⧸ L.addSubgroupOf (Ma.prod Ma)) = 0 := by
      rw [AddSubgroup.index, Nat.card_eq_fintype_card]
      exact card_nsmul_eq_zero
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq0
    exact hq0
  rw [hrel] at hord
  change p ^ (s - 2 * a) • v ∈ L at hord
  rwa [hu_eq]

/-- Helper for Block Lemma 4: for `1 ≤ a < b ≤ r`, `rank3ChartSubgroup p r a b` is a bijection from
`Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1))` onto `{L // L.index = p ^ (a + b) ∧ hasLevel2 p r a L}`! -/
private lemma rank3_chart_bijective {p r a b : ℕ} [Fact p.Prime] (ha1 : 1 ≤ a) (hab : a < b) (hbr : b ≤ r) :
    (∀ z, (rank3ChartSubgroup p r a b z).index = p ^ (a + b) ∧
          hasLevel2 p r a (rank3ChartSubgroup p r a b z)) ∧
    Function.Injective (rank3ChartSubgroup p r a b) ∧
    (∀ L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)),
      L.index = p ^ (a + b) → hasLevel2 p r a L → ∃ z, rank3ChartSubgroup p r a b z = L) := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  have har : a ≤ r := le_of_lt (lt_of_lt_of_le hab hbr)
  have haltr : a < r := lt_of_lt_of_le hab hbr
  let Ma : AddSubgroup (ZMod (p ^ r)) := AddSubgroup.zmultiples ((p ^ a : ℕ) : ZMod (p ^ r))
  let Mb : AddSubgroup (ZMod (p ^ r)) := AddSubgroup.zmultiples ((p ^ b : ℕ) : ZMod (p ^ r))
  have hMa_idx : Ma.index = p ^ a := (zmod_pow_addSubgroup_unique har Ma).mpr rfl
  have hMb_idx : Mb.index = p ^ b := (zmod_pow_addSubgroup_unique hbr Mb).mpr rfl
  have hM_mem : ∀ (k : ℕ) (x : ZMod (p ^ r)),
      x ∈ AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r)) ↔ ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ x := by
    intro k x
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨(m : ZMod (p ^ r)), by rw [zsmul_eq_mul, mul_comm]⟩
    · rintro ⟨y, rfl⟩; exact ⟨(y.val : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]⟩
  have hprod_ab : (Ma.prod Mb).index = p ^ (a + b) := by
    have h1 := AddSubgroup.index_mul_card (Ma.prod Mb)
    have h2 := AddSubgroup.index_mul_card Ma
    have h3 := AddSubgroup.index_mul_card Mb
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2 h3
    have hcardP : Fintype.card (Ma.prod Mb) = Fintype.card Ma * Fintype.card Mb := by
      let eP : Ma.prod Mb ≃ Ma × Mb :=
        { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          invFun := fun xy => ⟨(xy.1.1, xy.2.1), ⟨xy.1.2, xy.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eP, Fintype.card_prod]
    rw [hcardP, Fintype.card_prod] at h1
    have hpos : 0 < Fintype.card Ma * Fintype.card Mb :=
      mul_pos (Fintype.card_pos_iff.mpr ⟨⟨0, Ma.zero_mem⟩⟩) (Fintype.card_pos_iff.mpr ⟨⟨0, Mb.zero_mem⟩⟩)
    have hmul : (Ma.prod Mb).index * (Fintype.card Ma * Fintype.card Mb) =
        (Ma.index * Mb.index) * (Fintype.card Ma * Fintype.card Mb) := by
      calc (Ma.prod Mb).index * (Fintype.card Ma * Fintype.card Mb)
          = Fintype.card (ZMod (p ^ r)) * Fintype.card (ZMod (p ^ r)) := h1
        _ = (Ma.index * Fintype.card Ma) * (Mb.index * Fintype.card Mb) := congrArg₂ (· * ·) h2.symm h3.symm
        _ = (Ma.index * Mb.index) * (Fintype.card Ma * Fintype.card Mb) := by ring
    rw [Nat.eq_of_mul_eq_mul_right hpos hmul, hMa_idx, hMb_idx, ← pow_add]
  -- Part 1: every `rank3ChartSubgroup p r a b z` has index `p ^ (a + b)` and level `a`!
  have hpart1 : ∀ z, (rank3ChartSubgroup p r a b z).index = p ^ (a + b) ∧
      hasLevel2 p r a (rank3ChartSubgroup p r a b z) := by
    intro z
    cases z with
    | inl y =>
      -- Shear automorphism `e(u₁, u₂) = (u₁, u₂ - y * u₁)` sends `rank3ChartSubgroup (inl y)` to `Ma.prod Mb`!
      let sh : (ZMod (p ^ r) × ZMod (p ^ r)) ≃+ (ZMod (p ^ r) × ZMod (p ^ r)) :=
        { toFun := fun u => (u.1, u.2 - (y.val : ZMod (p ^ r)) * u.1)
          invFun := fun v => (v.1, v.2 + (y.val : ZMod (p ^ r)) * v.1)
          left_inv := fun ⟨u1, u2⟩ => Prod.ext rfl (by ring)
          right_inv := fun ⟨v1, v2⟩ => Prod.ext rfl (by ring)
          map_add' := fun u v => by
            change (u.1 + v.1, (u.2 + v.2) - (y.val : ZMod (p ^ r)) * (u.1 + v.1)) =
              (u.1 + v.1, (u.2 - (y.val : ZMod (p ^ r)) * u.1) + (v.2 - (y.val : ZMod (p ^ r)) * v.1))
            exact Prod.ext rfl (by ring) }
      have hcomap : (Ma.prod Mb).comap sh.toAddMonoidHom = rank3ChartSubgroup p r a b (Sum.inl y) := by
        ext u; exact and_congr (hM_mem a u.1) (hM_mem b _)
      have hidx_z : (rank3ChartSubgroup p r a b (Sum.inl y)).index = p ^ (a + b) := by
        rw [← hcomap, AddSubgroup.index_comap_of_surjective _ sh.surjective, hprod_ab]
      refine ⟨hidx_z, ?_, ?_⟩
      · intro u ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have h2' : ((p ^ a : ℕ) : ZMod (p ^ r)) ∣ u.2 - (y.val : ZMod (p ^ r)) * u.1 :=
          dvd_trans (by
            refine ⟨((p ^ (b - a) : ℕ) : ZMod (p ^ r)), ?_⟩
            rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hab)]) h2
        have hadd := dvd_add h2' (dvd_mul_of_dvd_right h1 (y.val : ZMod (p ^ r)))
        rwa [sub_add_cancel] at hadd
      · intro _
        let u0 : ZMod (p ^ r) × ZMod (p ^ r) :=
          (((p ^ a : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r)))
        refine ⟨u0, ⟨dvd_refl _, by rw [mul_comm (y.val : ZMod (p ^ r)), sub_self]; exact dvd_zero _⟩, ?_⟩
        rintro ⟨h1, _⟩
        have hv := (zmod_pow_dvd_iff (by omega) u0.1).mp h1
        have hu1val : u0.1.val = p ^ a := ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt haltr)
        rw [hu1val] at hv
        have hle := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos a) hv
        have hlt := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self a)
        exact absurd hle (not_le.mpr hlt)
    | inr x =>
      let sh : (ZMod (p ^ r) × ZMod (p ^ r)) ≃+ (ZMod (p ^ r) × ZMod (p ^ r)) :=
        { toFun := fun u => (u.2, u.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * u.2)
          invFun := fun v => (v.2 + ((p * x.val : ℕ) : ZMod (p ^ r)) * v.1, v.1)
          left_inv := fun ⟨u1, u2⟩ => Prod.ext (by ring) rfl
          right_inv := fun ⟨v1, v2⟩ => Prod.ext rfl (by ring)
          map_add' := fun u v => by
            change (u.2 + v.2, (u.1 + v.1) - ((p * x.val : ℕ) : ZMod (p ^ r)) * (u.2 + v.2)) =
              (u.2 + v.2, (u.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * u.2) +
                (v.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * v.2))
            exact Prod.ext rfl (by ring) }
      have hcomap : (Ma.prod Mb).comap sh.toAddMonoidHom = rank3ChartSubgroup p r a b (Sum.inr x) := by
        ext u; exact and_congr (hM_mem a u.2) (hM_mem b _)
      have hidx_z : (rank3ChartSubgroup p r a b (Sum.inr x)).index = p ^ (a + b) := by
        rw [← hcomap, AddSubgroup.index_comap_of_surjective _ sh.surjective, hprod_ab]
      refine ⟨hidx_z, ?_, ?_⟩
      · intro u ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        have h2' : ((p ^ a : ℕ) : ZMod (p ^ r)) ∣ u.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * u.2 :=
          dvd_trans (by
            refine ⟨((p ^ (b - a) : ℕ) : ZMod (p ^ r)), ?_⟩
            rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hab)]) h2
        have hadd := dvd_add h2' (dvd_mul_of_dvd_right h1 ((p * x.val : ℕ) : ZMod (p ^ r)))
        rwa [sub_add_cancel] at hadd
      · intro _
        let u0 : ZMod (p ^ r) × ZMod (p ^ r) :=
          (((p ^ a : ℕ) : ZMod (p ^ r)) * ((p * x.val : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)))
        refine ⟨u0, ⟨dvd_refl _, by rw [mul_comm _ ((p ^ a : ℕ) : ZMod (p ^ r)), sub_self]; exact dvd_zero _⟩, ?_⟩
        rintro ⟨_, h2⟩
        have hv := (zmod_pow_dvd_iff (by omega) u0.2).mp h2
        have hu2val : u0.2.val = p ^ a := ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt haltr)
        rw [hu2val] at hv
        have hle := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos a) hv
        have hlt := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self a)
        exact absurd hle (not_le.mpr hlt)
  -- Part 2: `rank3ChartSubgroup p r a b` is INJECTIVE!
  have hpart2 : Function.Injective (rank3ChartSubgroup p r a b) := by
    intro z1 z2 hz
    cases z1 with
    | inl y1 =>
      cases z2 with
      | inl y2 =>
        apply congrArg Sum.inl; apply Fin.ext
        let u0 : ZMod (p ^ r) × ZMod (p ^ r) :=
          (((p ^ a : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)) * (y1.val : ZMod (p ^ r)))
        have hu0 : u0 ∈ rank3ChartSubgroup p r a b (Sum.inl y1) :=
          ⟨dvd_refl _, by rw [mul_comm (y1.val : ZMod (p ^ r)), sub_self]; exact dvd_zero _⟩
        rw [hz] at hu0
        have hdiff : ((p ^ b : ℕ) : ZMod (p ^ r)) ∣
            ((p ^ a : ℕ) : ZMod (p ^ r)) * ((y1.val : ZMod (p ^ r)) - (y2.val : ZMod (p ^ r))) := by
          have h := hu0.2
          rwa [show u0.2 - (y2.val : ZMod (p ^ r)) * u0.1 =
            ((p ^ a : ℕ) : ZMod (p ^ r)) * ((y1.val : ZMod (p ^ r)) - (y2.val : ZMod (p ^ r))) by
              simp only [u0]; ring] at h
        -- Show `p ^ (b - a) ∣ |y1.val - y2.val|`, hence `y1.val = y2.val`!
        have hba_eq : ∀ n1 n2 : ℕ, n1 < p ^ (b - a) → n2 < p ^ (b - a) → n2 ≤ n1 →
            ((p ^ b : ℕ) : ZMod (p ^ r)) ∣
              ((p ^ a : ℕ) : ZMod (p ^ r)) * ((n1 : ZMod (p ^ r)) - (n2 : ZMod (p ^ r))) → n1 = n2 := by
          intro n1 n2 hn1 hn2 hle hd
          have hrew : ((p ^ a : ℕ) : ZMod (p ^ r)) * ((n1 : ZMod (p ^ r)) - (n2 : ZMod (p ^ r))) =
              ((p ^ a * (n1 - n2) : ℕ) : ZMod (p ^ r)) := by
            rw [Nat.cast_mul, Nat.cast_sub hle]
          rw [hrew] at hd
          have hlt_r : p ^ a * (n1 - n2) < p ^ r := by
            calc p ^ a * (n1 - n2) < p ^ a * p ^ (b - a) :=
                  Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (Fact.out : p.Prime).pos a)
              _ = p ^ b := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
              _ ≤ p ^ r := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hbr
          have hv := (zmod_pow_dvd_iff hbr _).mp hd
          rw [ZMod.val_natCast_of_lt hlt_r,
            show p ^ b = p ^ a * p ^ (b - a) by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]] at hv
          have hd2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos a) hv
          by_contra hne
          have hle2 := Nat.le_of_dvd (by omega) hd2
          omega
        rcases le_total y2.val y1.val with hle | hle
        · exact hba_eq y1.val y2.val y1.isLt y2.isLt hle hdiff
        · exact (hba_eq y2.val y1.val y2.isLt y1.isLt hle (by
            have := dvd_neg.mpr hdiff
            rwa [show -(((p ^ a : ℕ) : ZMod (p ^ r)) * ((y1.val : ZMod (p ^ r)) - (y2.val : ZMod (p ^ r)))) =
              ((p ^ a : ℕ) : ZMod (p ^ r)) * ((y2.val : ZMod (p ^ r)) - (y1.val : ZMod (p ^ r))) by ring] at this)).symm
      | inr x2 =>
        exfalso
        let u0 : ZMod (p ^ r) × ZMod (p ^ r) :=
          (((p ^ a : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)) * (y1.val : ZMod (p ^ r)))
        have hu0 : u0 ∈ rank3ChartSubgroup p r a b (Sum.inl y1) :=
          ⟨dvd_refl _, by rw [mul_comm (y1.val : ZMod (p ^ r)), sub_self]; exact dvd_zero _⟩
        rw [hz] at hu0
        -- In `inr x2`, `p ^ (a + 1)` divides `u0.1` since `p ^ b ∣ u0.1 - p * x2 * u0.2` and `p ^ a ∣ u0.2`!
        have hpa1_b : ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) ∣ ((p ^ b : ℕ) : ZMod (p ^ r)) := by
          refine ⟨((p ^ (b - (a + 1)) : ℕ) : ZMod (p ^ r)), ?_⟩
          rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
        have h1 : ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) ∣
            u0.1 - ((p * x2.val : ℕ) : ZMod (p ^ r)) * u0.2 := dvd_trans hpa1_b hu0.2
        have h2 : ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) ∣ ((p * x2.val : ℕ) : ZMod (p ^ r)) * u0.2 := by
          rcases hu0.1 with ⟨q, hq⟩
          refine ⟨(x2.val : ZMod (p ^ r)) * q, ?_⟩
          rw [hq, Nat.cast_mul, pow_succ, Nat.cast_mul]; ring
        have hsum := dvd_add h1 h2
        rw [sub_add_cancel] at hsum
        have hv := (zmod_pow_dvd_iff (by omega) u0.1).mp hsum
        have hu1val : u0.1.val = p ^ a := ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt haltr)
        rw [hu1val] at hv
        have hle := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos a) hv
        have hlt := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self a)
        exact absurd hle (not_le.mpr hlt)
    | inr x1 =>
      cases z2 with
      | inl y2 =>
        exfalso
        let u0 : ZMod (p ^ r) × ZMod (p ^ r) :=
          (((p ^ a : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)) * (y2.val : ZMod (p ^ r)))
        have hu0 : u0 ∈ rank3ChartSubgroup p r a b (Sum.inl y2) :=
          ⟨dvd_refl _, by rw [mul_comm (y2.val : ZMod (p ^ r)), sub_self]; exact dvd_zero _⟩
        rw [← hz] at hu0
        have hpa1_b : ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) ∣ ((p ^ b : ℕ) : ZMod (p ^ r)) := by
          refine ⟨((p ^ (b - (a + 1)) : ℕ) : ZMod (p ^ r)), ?_⟩
          rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
        have h1 := dvd_trans hpa1_b hu0.2
        have h2 : ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) ∣ ((p * x1.val : ℕ) : ZMod (p ^ r)) * u0.2 := by
          rcases hu0.1 with ⟨q, hq⟩
          refine ⟨(x1.val : ZMod (p ^ r)) * q, ?_⟩
          rw [hq, Nat.cast_mul, pow_succ, Nat.cast_mul]; ring
        have hsum := dvd_add h1 h2
        rw [sub_add_cancel] at hsum
        have hv := (zmod_pow_dvd_iff (by omega) u0.1).mp hsum
        have hu1val : u0.1.val = p ^ a := ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt haltr)
        rw [hu1val] at hv
        have hle := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos a) hv
        have hlt := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self a)
        exact absurd hle (not_le.mpr hlt)
      | inr x2 =>
        apply congrArg Sum.inr; apply Fin.ext
        let u0 : ZMod (p ^ r) × ZMod (p ^ r) :=
          (((p ^ a : ℕ) : ZMod (p ^ r)) * ((p * x1.val : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)))
        have hu0 : u0 ∈ rank3ChartSubgroup p r a b (Sum.inr x1) :=
          ⟨dvd_refl _, by rw [mul_comm _ ((p ^ a : ℕ) : ZMod (p ^ r)), sub_self]; exact dvd_zero _⟩
        rw [hz] at hu0
        have hdiff : ((p ^ b : ℕ) : ZMod (p ^ r)) ∣
            ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) * ((x1.val : ZMod (p ^ r)) - (x2.val : ZMod (p ^ r))) := by
          have h := hu0.2
          rwa [show u0.1 - ((p * x2.val : ℕ) : ZMod (p ^ r)) * u0.2 =
            ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) * ((x1.val : ZMod (p ^ r)) - (x2.val : ZMod (p ^ r))) by
              simp only [u0, pow_succ, Nat.cast_mul]; ring] at h
        have hba_eq : ∀ n1 n2 : ℕ, n1 < p ^ (b - a - 1) → n2 < p ^ (b - a - 1) → n2 ≤ n1 →
            ((p ^ b : ℕ) : ZMod (p ^ r)) ∣
              ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) * ((n1 : ZMod (p ^ r)) - (n2 : ZMod (p ^ r))) → n1 = n2 := by
          intro n1 n2 hn1 hn2 hle hd
          have hrew : ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) * ((n1 : ZMod (p ^ r)) - (n2 : ZMod (p ^ r))) =
              ((p ^ (a + 1) * (n1 - n2) : ℕ) : ZMod (p ^ r)) := by
            rw [Nat.cast_mul, Nat.cast_sub hle]
          rw [hrew] at hd
          have hlt_r : p ^ (a + 1) * (n1 - n2) < p ^ r := by
            calc p ^ (a + 1) * (n1 - n2) < p ^ (a + 1) * p ^ (b - a - 1) :=
                  Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (Fact.out : p.Prime).pos _)
              _ = p ^ b := by rw [← pow_add, show a + 1 + (b - a - 1) = b by omega]
              _ ≤ p ^ r := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hbr
          have hv := (zmod_pow_dvd_iff hbr _).mp hd
          rw [ZMod.val_natCast_of_lt hlt_r,
            show p ^ b = p ^ (a + 1) * p ^ (b - a - 1) by rw [← pow_add, show a + 1 + (b - a - 1) = b by omega]] at hv
          have hd2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos _) hv
          by_contra hne
          have hle2 := Nat.le_of_dvd (by omega) hd2
          omega
        rcases le_total x2.val x1.val with hle | hle
        · exact hba_eq x1.val x2.val x1.isLt x2.isLt hle hdiff
        · exact (hba_eq x2.val x1.val x2.isLt x1.isLt hle (by
            have := dvd_neg.mpr hdiff
            rwa [show -(((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) * ((x1.val : ZMod (p ^ r)) - (x2.val : ZMod (p ^ r)))) =
              ((p ^ (a + 1) : ℕ) : ZMod (p ^ r)) * ((x2.val : ZMod (p ^ r)) - (x1.val : ZMod (p ^ r))) by ring] at this)).symm
  -- Part 3: Surjectivity onto `{L // L.index = p ^ (a + b) ∧ hasLevel2 p r a L}`!
  have hpart3 : ∀ L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)),
      L.index = p ^ (a + b) → hasLevel2 p r a L → ∃ z, rank3ChartSubgroup p r a b z = L := by
    intro L hidx hlev
    have hbounds := rank3_level_bounds ha1 har L hidx hlev
    have hpb_le : ∀ u : ZMod (p ^ r) × ZMod (p ^ r),
        ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ u.1 → ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ u.2 → u ∈ L := by
      simpa [Nat.add_sub_cancel_left] using hbounds.2.2
    obtain ⟨u, huL, hunot⟩ := hlev.2 haltr
    rcases (zmod_pow_dvd_iff har u.1).mp (hlev.1 u huL).1 with ⟨q1, hq1⟩
    rcases (zmod_pow_dvd_iff har u.2).mp (hlev.1 u huL).2 with ⟨q2, hq2⟩
    have hu1_eq : u.1 = ((p ^ a : ℕ) : ZMod (p ^ r)) * (q1 : ZMod (p ^ r)) := by
      rw [← ZMod.natCast_zmod_val u.1, hq1, Nat.cast_mul]
    have hu2_eq : u.2 = ((p ^ a : ℕ) : ZMod (p ^ r)) * (q2 : ZMod (p ^ r)) := by
      rw [← ZMod.natCast_zmod_val u.2, hq2, Nat.cast_mul]
    -- Helper: if `C ≤ L` and `C.index = L.index`, then `C = L`!
    have heq_of_le_idx : ∀ C : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)),
        C ≤ L → C.index = L.index → C = L := by
      intro C hCL hCI
      have hcard : Fintype.card C = Fintype.card L := by
        have h1 := AddSubgroup.index_mul_card C
        have h2 := AddSubgroup.index_mul_card L
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2
        rw [hCI] at h1
        have hpos : 0 < L.index := by rw [hidx]; exact pow_pos (Fact.out : p.Prime).pos _
        exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
      have hfin : Finset.univ.filter (· ∈ C) = Finset.univ.filter (· ∈ L) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hCL hx.2⟩
        · rw [← Fintype.card_subtype, ← Fintype.card_subtype, hcard]
      ext x
      have hx := Finset.ext_iff.mp hfin x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    -- Helper: `c • u ∈ L` for any `c : ZMod (p^r)` (via `c.val • u`)!
    have hzsmul_L : ∀ (c : ZMod (p ^ r)) (v : ZMod (p ^ r) × ZMod (p ^ r)),
        v ∈ L → (c * v.1, c * v.2) ∈ L := by
      intro c v hv
      have h := L.nsmul_mem hv c.val
      have heq : c.val • v = (c * v.1, c * v.2) := by
        apply Prod.ext <;> simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
      rwa [← heq]
    by_cases hq1p : ¬(p ∣ q1)
    · -- Case 1: `p ∤ q1`, so `(q1 : ZMod (p^r))` is a unit! Set `y := ((q1⁻¹ * q2).val % p^(b - a))`.
      have hunit : IsUnit (q1 : ZMod (p ^ r)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hq1p).pow_left r).symm
      rcases hunit with ⟨w, hw⟩
      let y0 : ZMod (p ^ r) := ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (q2 : ZMod (p ^ r))
      let y : Fin (p ^ (b - a)) := ⟨y0.val % p ^ (b - a), Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)⟩
      refine ⟨Sum.inl y, heq_of_le_idx _ ?_ ((hpart1 (Sum.inl y)).1.trans hidx.symm)⟩
      -- Show `rank3ChartSubgroup (inl y) ≤ L`: every `v` in `chart(inl y)` is `t • ((w⁻¹) • u) + p^b • ... ∈ L`!
      intro v ⟨hv1, hv2⟩
      rcases hv1 with ⟨t, ht⟩
      have hu_norm : (((p ^ a : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)) * y0) ∈ L := by
        have h := hzsmul_L ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) u huL
        have h1 : ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * u.1 = ((p ^ a : ℕ) : ZMod (p ^ r)) := by
          rw [hu1_eq, ← hw]; calc ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (((p ^ a : ℕ) : ZMod (p ^ r)) * (w : ZMod (p ^ r)))
              = ((p ^ a : ℕ) : ZMod (p ^ r)) * (((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (w : ZMod (p ^ r))) := by ring
            _ = ((p ^ a : ℕ) : ZMod (p ^ r)) * 1 := by rw [Units.inv_mul]
            _ = _ := mul_one _
        have h2 : ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * u.2 = ((p ^ a : ℕ) : ZMod (p ^ r)) * y0 := by
          rw [hu2_eq]; simp only [y0]; ring
        rwa [h1, h2] at h
      have htv : (v.1, v.1 * y0) ∈ L := by
        have h := hzsmul_L t _ hu_norm
        rwa [show (t * ((p ^ a : ℕ) : ZMod (p ^ r)), t * (((p ^ a : ℕ) : ZMod (p ^ r)) * y0)) =
          (v.1, v.1 * y0) by rw [ht]; exact Prod.ext (mul_comm _ _) (by ring)] at h
      have hdiff_L : v - (v.1, v.1 * y0) ∈ L := by
        apply hpb_le
        · change ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ v.1 - v.1; rw [sub_self]; exact dvd_zero _
        · change ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ v.2 - v.1 * y0
          have hy_diff : ((p ^ (b - a) : ℕ) : ZMod (p ^ r)) ∣ (y.val : ZMod (p ^ r)) - y0 := by
            have hdiv : y0.val = p ^ (b - a) * (y0.val / p ^ (b - a)) + y.val :=
              (Nat.div_add_mod y0.val (p ^ (b - a))).symm
            refine ⟨-((y0.val / p ^ (b - a) : ℕ) : ZMod (p ^ r)), ?_⟩
            have hcast : y0 = ((p ^ (b - a) : ℕ) : ZMod (p ^ r)) * ((y0.val / p ^ (b - a) : ℕ) : ZMod (p ^ r)) + (y.val : ZMod (p ^ r)) := by
              symm; rw [← Nat.cast_mul, ← Nat.cast_add, ← hdiv, ZMod.natCast_zmod_val]
            conv_lhs => rw [hcast]
            ring
          have hmul_d : ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ v.1 * ((y.val : ZMod (p ^ r)) - y0) := by
            rcases hy_diff with ⟨z, hz⟩
            refine ⟨t * z, ?_⟩
            rw [ht, hz]
            have hpow : ((p ^ a : ℕ) : ZMod (p ^ r)) * ((p ^ (b - a) : ℕ) : ZMod (p ^ r)) =
                ((p ^ b : ℕ) : ZMod (p ^ r)) := by
              rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
            calc ((p ^ a : ℕ) : ZMod (p ^ r)) * t * (((p ^ (b - a) : ℕ) : ZMod (p ^ r)) * z)
                = (((p ^ a : ℕ) : ZMod (p ^ r)) * ((p ^ (b - a) : ℕ) : ZMod (p ^ r))) * (t * z) := by ring
              _ = ((p ^ b : ℕ) : ZMod (p ^ r)) * (t * z) := by rw [hpow]
          have hsum := dvd_add hv2 hmul_d
          rwa [show (v.2 - (y.val : ZMod (p ^ r)) * v.1) + v.1 * ((y.val : ZMod (p ^ r)) - y0) =
            v.2 - v.1 * y0 by ring] at hsum
      have := L.add_mem hdiff_L htv
      rwa [sub_add_cancel] at this
    · -- Case 2: `p ∣ q1`, so `p ∤ q2`! Write `q1 = p * q1'`, `(q2 : ZMod (p^r))` is a unit!
      push Not at hq1p
      rcases hq1p with ⟨q1', hq1'⟩
      have hq2p : ¬(p ∣ q2) := by
        rintro ⟨q2', hq2'⟩
        apply hunot
        refine ⟨(zmod_pow_dvd_iff (by omega) u.1).mpr ⟨q1', ?_⟩,
                (zmod_pow_dvd_iff (by omega) u.2).mpr ⟨q2', ?_⟩⟩
        · rw [hq1, hq1', pow_succ]; ring
        · rw [hq2, hq2', pow_succ]; ring
      have hunit : IsUnit (q2 : ZMod (p ^ r)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hq2p).pow_left r).symm
      rcases hunit with ⟨w, hw⟩
      let x0 : ZMod (p ^ r) := ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (q1' : ZMod (p ^ r))
      let x : Fin (p ^ (b - a - 1)) := ⟨x0.val % p ^ (b - a - 1), Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)⟩
      refine ⟨Sum.inr x, heq_of_le_idx _ ?_ ((hpart1 (Sum.inr x)).1.trans hidx.symm)⟩
      intro v ⟨hv2, hv1⟩
      rcases hv2 with ⟨t, ht⟩
      have hu_norm : (((p ^ a : ℕ) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) * x0), ((p ^ a : ℕ) : ZMod (p ^ r))) ∈ L := by
        have h := hzsmul_L ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) u huL
        have h1 : ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * u.1 =
            ((p ^ a : ℕ) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) * x0) := by
          rw [hu1_eq, hq1', Nat.cast_mul]; simp only [x0]; ring
        have h2 : ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * u.2 = ((p ^ a : ℕ) : ZMod (p ^ r)) := by
          rw [hu2_eq, ← hw]
          calc ((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (((p ^ a : ℕ) : ZMod (p ^ r)) * (w : ZMod (p ^ r)))
              = ((p ^ a : ℕ) : ZMod (p ^ r)) * (((w⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (w : ZMod (p ^ r))) := by ring
            _ = ((p ^ a : ℕ) : ZMod (p ^ r)) * 1 := by rw [Units.inv_mul]
            _ = _ := mul_one _
        rwa [h1, h2] at h
      have htv : (v.2 * ((p : ZMod (p ^ r)) * x0), v.2) ∈ L := by
        have h := hzsmul_L t _ hu_norm
        rwa [show (t * (((p ^ a : ℕ) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) * x0)),
                   t * ((p ^ a : ℕ) : ZMod (p ^ r))) =
          (v.2 * ((p : ZMod (p ^ r)) * x0), v.2) by rw [ht]; exact Prod.ext (by ring) (mul_comm _ _)] at h
      have hdiff_L : v - (v.2 * ((p : ZMod (p ^ r)) * x0), v.2) ∈ L := by
        apply hpb_le
        · change ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ v.1 - v.2 * ((p : ZMod (p ^ r)) * x0)
          have hx_diff : ((p ^ (b - a - 1) : ℕ) : ZMod (p ^ r)) ∣ (x.val : ZMod (p ^ r)) - x0 := by
            have hdiv : x0.val = p ^ (b - a - 1) * (x0.val / p ^ (b - a - 1)) + x.val :=
              (Nat.div_add_mod x0.val (p ^ (b - a - 1))).symm
            refine ⟨-((x0.val / p ^ (b - a - 1) : ℕ) : ZMod (p ^ r)), ?_⟩
            have hcast : x0 = ((p ^ (b - a - 1) : ℕ) : ZMod (p ^ r)) * ((x0.val / p ^ (b - a - 1) : ℕ) : ZMod (p ^ r)) + (x.val : ZMod (p ^ r)) := by
              symm; rw [← Nat.cast_mul, ← Nat.cast_add, ← hdiv, ZMod.natCast_zmod_val]
            conv_lhs => rw [hcast]
            ring
          have hmul_d : ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ v.2 * ((p : ZMod (p ^ r)) * ((x.val : ZMod (p ^ r)) - x0)) := by
            rcases hx_diff with ⟨z, hz⟩
            refine ⟨t * z, ?_⟩
            rw [ht, hz]
            have hpow : ((p ^ a : ℕ) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) * ((p ^ (b - a - 1) : ℕ) : ZMod (p ^ r)) =
                ((p ^ b : ℕ) : ZMod (p ^ r)) := by
              rw [← Nat.cast_mul, ← pow_succ, ← Nat.cast_mul, ← pow_add, show a + 1 + (b - a - 1) = b by omega]
            calc ((p ^ a : ℕ) : ZMod (p ^ r)) * t * ((p : ZMod (p ^ r)) * (((p ^ (b - a - 1) : ℕ) : ZMod (p ^ r)) * z))
                = (((p ^ a : ℕ) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) * ((p ^ (b - a - 1) : ℕ) : ZMod (p ^ r))) * (t * z) := by ring
              _ = ((p ^ b : ℕ) : ZMod (p ^ r)) * (t * z) := by rw [hpow]
          have hsum := dvd_add hv1 hmul_d
          rwa [show (v.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * v.2) +
              v.2 * ((p : ZMod (p ^ r)) * ((x.val : ZMod (p ^ r)) - x0)) =
            v.1 - v.2 * ((p : ZMod (p ^ r)) * x0) by rw [Nat.cast_mul]; ring] at hsum
        · change ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ v.2 - v.2; rw [sub_self]; exact dvd_zero _
      have := L.add_mem hdiff_L htv
      rwa [sub_add_cancel] at this
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Helper for Block Lemma 4: in a rank-3 free `ZMod (p ^ m)`-algebra `B_m` (`m ≥ 1`) with `E_B`
reduced of dim 3 over `ZMod p`, there are at most `3` subrings `S ≤ B_m` of cardinality `p ^ (2 * m)`
whose mod-`p` image has `ZMod p`-dimension `2`! -/
private lemma rank3_mod_pm_subrings_le_three {Bm E_B : Type*} [CommRing Bm] [CommRing E_B]
    [Fintype Bm] [Fintype E_B] {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hpm : (p : Bm) ^ m = 0)
    (hcardBm : Fintype.card Bm = (p ^ m) ^ 3)
    [Algebra (ZMod p) E_B] (hdimE : Module.finrank (ZMod p) E_B = 3) (hred : IsReduced E_B)
    (ρm : Bm →+* E_B) (hsurj : Function.Surjective ρm)
    (hker : ∀ x : Bm, ρm x = 0 ↔ (p : Bm) ∣ x)
    (hfree : ∀ (k : ℕ) (x : Bm), k < m → (p : Bm) ^ k * x = 0 → ρm x = 0) :
    Fintype.card {S : Subring Bm // Fintype.card S = p ^ (2 * m) ∧
      Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (S.map ρm)) = 2} ≤ 3 := by
  letI : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  letI : Algebra (ZMod (p ^ m)) Bm := (zmodRingHomOfNatCastZero (p ^ m) (by exact_mod_cast hpm)).toAlgebra
  -- Step 1: Decompose `E_B` via `reduced_decomp_idempotents` into `k` fields with `∑ f_i = 3`, so `k ≤ 3`!
  obtain ⟨k, eE, hne0, hidem, horth, hsum1, hfld⟩ := reduced_decomp_idempotents (F := ZMod p) (A := E_B)
  have h1ne : (1 : E_B) ≠ 0 := by
    intro h0
    have : Subsingleton E_B := subsingleton_of_zero_eq_one h0.symm
    have := Module.finrank_zero_of_subsingleton (R := ZMod p) (M := E_B)
    omega
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    have h0 : ∑ i : Fin 0, eE i = 0 := Finset.sum_empty
    rw [h0] at hsum1
    exact h1ne hsum1.symm
  -- Show `k ≤ 3` by `Fintype.card E_B = ∏ i, Fintype.card (Corner E_B (eE i))` with each `≥ p`!
  have hcardE : Fintype.card E_B = p ^ 3 := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := E_B)
    rwa [ZMod.card, hdimE] at this
  have hdecompE : E_B ≃ Π i : Fin k, Corner E_B (eE i) :=
    { toFun := fun x i => ⟨eE i * x, by rw [← mul_assoc, ← sq, hidem i]⟩
      invFun := fun f => ∑ i : Fin k, (f i).1
      left_inv := fun x => by
        change ∑ i : Fin k, eE i * x = x
        rw [← Finset.sum_mul, hsum1, one_mul]
      right_inv := fun f => by
        funext i; apply Subtype.ext
        change eE i * (∑ j : Fin k, (f j).1) = (f i).1
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · exact (f i).2
        · intro j _ hji
          rw [← (f j).2, ← mul_assoc, horth i j hji.symm, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim }
  have hk_le3 : k ≤ 3 := by
    have hprod_ge : p ^ k ≤ Fintype.card E_B := by
      rw [Fintype.card_congr hdecompE, Fintype.card_pi]
      calc p ^ k = ∏ _i : Fin k, p := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin k, Fintype.card (Corner E_B (eE i)) := by
          apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          intro i _
          letI : CommRing (Corner E_B (eE i)) := cornerCommRing (hidem i)
          letI : Algebra (ZMod p) (Corner E_B (eE i)) := cornerAlgebra (R := ZMod p) (hidem i)
          have h1ne_i : (1 : Corner E_B (eE i)) ≠ 0 := fun h => hne0 i (congrArg Subtype.val h)
          have hpos_dim : 1 ≤ Module.finrank (ZMod p) (Corner E_B (eE i)) := by
            by_contra h0
            have hd0 : Module.finrank (ZMod p) (Corner E_B (eE i)) = 0 := by omega
            have hc1 := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner E_B (eE i))
            rw [hd0, pow_zero] at hc1
            have hsub := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc1)
            exact h1ne_i (Subsingleton.elim _ _)
          have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Corner E_B (eE i))
          rw [ZMod.card] at hc
          rw [hc]
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ Module.finrank (ZMod p) (Corner E_B (eE i)) :=
              Nat.pow_le_pow_right (Fact.out : p.Prime).pos hpos_dim
    rw [hcardE] at hprod_ge
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hprod_ge
  -- Every idempotent `e₀ ∈ E_B` is `∑_{i ∈ I} eE i` for `I = Finset.univ.filter (fun i => eE i * e₀ ≠ 0)`!
  have hidem_form : ∀ e₀ : E_B, e₀ * e₀ = e₀ →
      ∃ I : Finset (Fin k), e₀ = ∑ i ∈ I, eE i := by
    intro e₀ he₀
    refine ⟨Finset.univ.filter (fun i => eE i * e₀ ≠ 0), ?_⟩
    have hmul_eq : ∀ i : Fin k, eE i * e₀ = if eE i * e₀ ≠ 0 then eE i else 0 := by
      intro i
      by_cases h0 : eE i * e₀ = 0
      · simp [h0]
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
        have he_sq : (eE i * e₀) * (eE i * e₀) = eE i * e₀ := by
          calc (eE i * e₀) * (eE i * e₀) = (eE i ^ 2) * (e₀ * e₀) := by ring
            _ = eE i * e₀ := by rw [hidem i, he₀]
        have hcorner : eE i * (eE i * e₀) = eE i * e₀ := by rw [← mul_assoc, ← sq, hidem i]
        obtain ⟨y, hyc, hyinv⟩ := hfld i (eE i * e₀) hcorner h0
        calc eE i * e₀ = eE i * (eE i * e₀) := hcorner.symm
          _ = (eE i * e₀) * eE i := mul_comm _ _
          _ = (eE i * e₀) * ((eE i * e₀) * y) := by rw [hyinv]
          _ = ((eE i * e₀) * (eE i * e₀)) * y := by rw [← mul_assoc]
          _ = (eE i * e₀) * y := by rw [he_sq]
          _ = eE i := hyinv
    calc e₀ = 1 * e₀ := (one_mul e₀).symm
      _ = (∑ i : Fin k, eE i) * e₀ := by rw [hsum1]
      _ = ∑ i : Fin k, eE i * e₀ := Finset.sum_mul _ _ _
      _ = ∑ i : Fin k, (if eE i * e₀ ≠ 0 then eE i else 0) := Finset.sum_congr rfl (fun i _ => hmul_eq i)
      _ = ∑ i ∈ Finset.univ.filter (fun i => eE i * e₀ ≠ 0), eE i := by rw [Finset.sum_filter]
  -- Step 2: For ANY valid `S : Subring Bm`, `S.map ρm` has a nontrivial idempotent `e₀ = ∑_{i ∈ I} eE i`
  -- with `0 ∈ I`, `I ≠ univ`, lifting uniquely to `e' ∈ S` with `S = {a • 1 + b • e'}`!
  let GoodSubsets := {I : Finset (Fin k) // ⟨0, hk_pos⟩ ∈ I ∧ I ≠ Finset.univ}
  have hgood_card : Fintype.card GoodSubsets ≤ 3 := by
    let eSub : GoodSubsets → Finset {i : Fin k // i ≠ ⟨0, hk_pos⟩} :=
      fun I => Finset.univ.filter (fun i => i.1 ∈ I.1)
    have heSub_inj : Function.Injective eSub := by
      intro I1 I2 h
      apply Subtype.ext; ext i
      by_cases hi : i = ⟨0, hk_pos⟩
      · subst hi; exact iff_of_true I1.2.1 I2.2.1
      · have := Finset.ext_iff.mp h ⟨i, hi⟩
        simpa [eSub] using this
    have hnot_univ : ∀ I : GoodSubsets, eSub I ≠ Finset.univ := by
      intro I h
      apply I.2.2; ext i; simp only [Finset.mem_univ, iff_true]
      by_cases hi : i = ⟨0, hk_pos⟩
      · subst hi; exact I.2.1
      · have := Finset.ext_iff.mp h ⟨i, hi⟩
        simpa [eSub] using this
    have hlt_pow : Fintype.card GoodSubsets < 2 ^ (k - 1) := by
      have hcard_other : Fintype.card {i : Fin k // i ≠ ⟨0, hk_pos⟩} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hcard_finset : Fintype.card (Finset {i : Fin k // i ≠ ⟨0, hk_pos⟩}) = 2 ^ (k - 1) := by
        rw [Fintype.card_finset, hcard_other]
      have hsub_fin : (Finset.univ.image eSub) ⊂ (Finset.univ : Finset (Finset {i : Fin k // i ≠ ⟨0, hk_pos⟩})) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun h => ?_⟩
        have huniv_mem : (Finset.univ : Finset {i : Fin k // i ≠ ⟨0, hk_pos⟩}) ∈ Finset.univ.image eSub := by
          rw [h]; exact Finset.mem_univ _
        rcases Finset.mem_image.mp huniv_mem with ⟨I, _, hI⟩
        exact hnot_univ I hI
      have hlt := Finset.card_lt_card hsub_fin
      rw [Finset.card_image_of_injective _ heSub_inj, Finset.card_univ, Finset.card_univ, hcard_finset] at hlt
      exact hlt
    have hpow_le : 2 ^ (k - 1) ≤ 4 := by
      calc 2 ^ (k - 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 4 := by norm_num
    omega
  -- Map each valid `S` to an `I : GoodSubsets` and prove INJECTIVITY!
  have hex_I : ∀ S : {S : Subring Bm // Fintype.card S = p ^ (2 * m) ∧
      Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (S.map ρm)) = 2},
      ∃ I : GoodSubsets, ∃ e' : Bm, e' ∈ S.1 ∧ e' * e' = e' ∧ ρm e' = ∑ i ∈ I.1, eE i ∧
        ∀ x : Bm, x ∈ S.1 ↔ ∃ a b : ZMod (p ^ m), x = a • (1 : Bm) + b • e' := by
    intro S
    let A := S.1.map ρm
    -- `A` is a 2-dim reduced `ZMod p`-algebra; cannot be a field since `2 ∤ 3`!
    letI : Algebra (ZMod p) A :=
      { smul := fun c x => ⟨c • x.1, by
          rw [← ZMod.natCast_zmod_val c, Algebra.smul_def, map_natCast]
          exact A.mul_mem (natCast_mem A c.val) x.2⟩
        algebraMap :=
          { toFun := fun c => ⟨algebraMap (ZMod p) E_B c, by
              rw [← ZMod.natCast_zmod_val c, map_natCast]; exact natCast_mem A c.val⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun x y => Subtype.ext (map_mul _ x y)
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun x y => Subtype.ext (map_add _ x y) }
        commutes' := fun _ _ => mul_comm _ _
        smul_def' := fun c x => Subtype.ext (Algebra.smul_def c x.1) }
    have hredA : IsReduced A := ⟨fun x ⟨n, hn⟩ => by
      apply Subtype.ext
      have h1 : x.1 ^ n = 0 := by
        have hv : ∀ t : ℕ, (x ^ t).1 = x.1 ^ t := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ, pow_succ]; change (x ^ t).1 * x.1 = _; rw [iht]
        rw [← hv n, hn]; rfl
      exact hred.eq_zero x.1 ⟨n, h1⟩⟩
    obtain ⟨kA, eA, hne0A, hidemA, horthA, hsum1A, hfldA⟩ := reduced_decomp_idempotents (F := ZMod p) (A := A)
    have hcardA : Fintype.card A = p ^ 2 := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := subringToZModSubmodule (p := p) A)
      rw [ZMod.card, S.2.2] at hc
      exact (Fintype.card_congr (Equiv.refl _)).trans hc
    have hkA_ge2 : 2 ≤ kA := by
      by_contra hlt2
      have hkA_ne0 : kA ≠ 0 := by
        intro h0; subst h0
        have hsum0 : ∑ i : Fin 0, eA i = 0 := Finset.sum_empty
        rw [hsum0] at hsum1A
        exact h1ne (congrArg Subtype.val hsum1A.symm)
      have hkA1 : kA = 1 := by omega
      subst hkA1
      have he0_one : eA ⟨0, by omega⟩ = 1 := by
        have h1 : ∑ i : Fin 1, eA i = eA ⟨0, by omega⟩ := Fin.sum_univ_one _
        exact h1.symm.trans hsum1A
      -- Then `A` is a field of cardinality `p ^ 2`, contradicting `|E_B| = p ^ 3`!
      have hisfA : IsField A :=
        { exists_pair_ne := ⟨1, 0, fun h => h1ne (congrArg Subtype.val h)⟩
          mul_comm := mul_comm
          mul_inv_cancel := fun {x} hx => by
            obtain ⟨y, _, hyinv⟩ := hfldA ⟨0, by omega⟩ x (by rw [he0_one, one_mul]) hx
            exact ⟨y, by rwa [he0_one] at hyinv⟩ }
      let FA := {x : E_B // x ∈ A}
      letI : Field FA := hisfA.toField
      letI : Algebra FA E_B := A.subtype.toAlgebra
      have hcFA : Fintype.card FA = p ^ 2 := (Fintype.card_congr (Equiv.refl _)).trans hcardA
      have hcE_FA := Module.card_eq_pow_finrank (K := FA) (V := E_B)
      rw [hcardE, hcFA, ← pow_mul] at hcE_FA
      have h3 := (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hcE_FA
      omega
    -- Take `e₀ := (eA 0).1 ∈ A ⊆ E_B`; it is a nontrivial idempotent!
    let e0_raw : E_B := (eA ⟨0, by omega⟩).1
    have he0_idem : e0_raw * e0_raw = e0_raw := by
      have hsq := congrArg Subtype.val (hidemA ⟨0, by omega⟩)
      simpa [sq, e0_raw] using hsq
    have he0_ne0 : e0_raw ≠ 0 := fun h => hne0A ⟨0, by omega⟩ (Subtype.ext h)
    have he0_ne1 : e0_raw ≠ 1 := by
      intro h1
      have he1_zero : eA ⟨1, by omega⟩ = 0 := by
        have h01 := horthA ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have hval : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
        rw [show eA ⟨0, by omega⟩ = 1 from Subtype.ext h1, one_mul] at h01
        exact h01
      exact hne0A ⟨1, by omega⟩ he1_zero
    obtain ⟨I0, hI0⟩ := hidem_form e0_raw he0_idem
    -- Pick `I = I0` if `0 ∈ I0`, else `I = I0ᶜ` (corresponding to `1 - e0_raw ∈ A`)!
    let I_fin : Finset (Fin k) := if ⟨0, hk_pos⟩ ∈ I0 then I0 else I0ᶜ
    have hI_mem0 : ⟨0, hk_pos⟩ ∈ I_fin := by
      dsimp only [I_fin]; split_ifs with h
      · exact h
      · exact Finset.mem_compl.mpr h
    have hI_ne_univ : I_fin ≠ Finset.univ := by
      dsimp only [I_fin]; split_ifs with h
      · intro hu; apply he0_ne1; rw [hI0, hu, hsum1]
      · intro hu
        have hI0_empty : I0 = ∅ := by
          ext i; simp only [Finset.notMem_empty, iff_false]
          have : i ∈ I0ᶜ := by rw [hu]; exact Finset.mem_univ i
          exact Finset.mem_compl.mp this
        apply he0_ne0; rw [hI0, hI0_empty, Finset.sum_empty]
    let e0 : E_B := ∑ i ∈ I_fin, eE i
    have he0_in_A : e0 ∈ A := by
      dsimp only [e0, I_fin]; split_ifs with h
      · rw [← hI0]; exact (eA ⟨0, by omega⟩).2
      · have hcompl : ∑ i ∈ I0ᶜ, eE i = 1 - e0_raw := by
          have hadd := Finset.sum_add_sum_compl I0 eE
          rw [hsum1, ← hI0] at hadd
          exact eq_sub_of_add_eq' hadd
        rw [hcompl]; exact A.sub_mem A.one_mem (eA ⟨0, by omega⟩).2
    have he0_ne0' : e0 ≠ 0 := by
      intro h0
      have hmul := congrArg (· * eE ⟨0, hk_pos⟩) h0
      rw [zero_mul] at hmul
      dsimp only [e0] at hmul
      rw [Finset.sum_mul, Finset.sum_eq_single ⟨0, hk_pos⟩] at hmul
      · rw [← sq, hidem _] at hmul; exact hne0 ⟨0, hk_pos⟩ hmul
      · intro j _ hne; exact horth j _ hne
      · intro hn; exact (hn hI_mem0).elim
    have he0_ne1' : e0 ≠ 1 := by
      intro h1
      have hex_out : ∃ j : Fin k, j ∉ I_fin := by
        by_contra hall; push Not at hall
        apply hI_ne_univ; ext j; exact iff_of_true (hall j) (Finset.mem_univ j)
      obtain ⟨j, hj⟩ := hex_out
      have hmul := congrArg (· * eE j) h1
      rw [one_mul] at hmul
      dsimp only [e0] at hmul
      rw [Finset.sum_mul, Finset.sum_eq_zero] at hmul
      · exact hne0 j hmul.symm
      · intro i hi; exact horth i j (fun hij => hj (hij ▸ hi))
    -- Lift `e0 ∈ A = S.map ρm` into `S` using `idempotent_lift_in_subring`!
    obtain ⟨x0, hx0S, hx0ρ⟩ := he0_in_A
    have hx0_idem : (p : Bm) ∣ x0 ^ 2 - x0 := (hker _).mp (by
      rw [map_sub, map_pow, hx0ρ, sq]
      have : e0 * e0 = e0 := by
        dsimp only [e0]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [← sq]; exact hidem i
        · intro j _ hji; exact horth i j hji.symm
        · intro hn; exact (hn hi).elim
      rw [this, sub_self])
    obtain ⟨e', he'S, he'idem, he'cong⟩ := idempotent_lift_in_subring p m hpm S.1 hx0S hx0_idem
    have he'ρ : ρm e' = e0 := by
      have h0 : ρm (e' - x0) = 0 := (hker _).mpr he'cong
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, hx0ρ]
    -- Show `φ : (a, b) ↦ a • 1 + b • e'` is injective into `S`, hence bijective onto `S` (both size `p^(2m)`)!
    let φ : (ZMod (p ^ m) × ZMod (p ^ m)) → S.1 := fun ab =>
      ⟨ab.1 • (1 : Bm) + ab.2 • e', by
        have hsm : ∀ (c : ZMod (p ^ m)) (u : Bm), u ∈ S.1 → c • u ∈ S.1 := fun c u hu => by
          rw [← ZMod.natCast_zmod_val c, Algebra.smul_def, map_natCast]
          exact S.1.mul_mem (natCast_mem S.1 c.val) hu
        exact S.1.add_mem (hsm ab.1 1 S.1.one_mem) (hsm ab.2 e' he'S)⟩
    have hsm_zero : ∀ (c : ZMod (p ^ m)) (u : Bm), ρm u ≠ 0 → c • u = 0 → c = 0 := by
      intro c u hu0 hcu
      by_contra hc0
      have hcval_pos : 0 < c.val := Nat.pos_of_ne_zero (fun h => hc0 (by rw [← ZMod.natCast_zmod_val c, h, Nat.cast_zero]))
      have hcval_lt : c.val < p ^ m := c.val_lt
      -- Factor `c.val = p ^ k * q` with `¬ p ∣ q` and `k < m`!
      let k := padicValNat p c.val
      have hk_dvd : p ^ k ∣ c.val := pow_padicValNat_dvd
      rcases hk_dvd with ⟨q, hq⟩
      have hqp : ¬(p ∣ q) := by
        intro hdiv
        have h1 : p ^ (k + 1) ∣ c.val := by
          rcases hdiv with ⟨t, ht⟩
          exact ⟨t, by rw [hq, ht, pow_succ]; ring⟩
        have hle := (padicValNat_dvd_iff_le (Nat.ne_of_gt hcval_pos)).mp h1
        omega
      have hk_lt : k < m := by
        by_contra hge
        have hpm_dvd : p ^ m ∣ c.val := dvd_trans (pow_dvd_pow p (by omega)) ⟨q, hq⟩
        exact absurd (Nat.le_of_dvd hcval_pos hpm_dvd) (not_le.mpr hcval_lt)
      have hunit : IsUnit (q : ZMod (p ^ m)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hqp).pow_left m).symm
      rcases hunit with ⟨w, hw⟩
      have hpk_u : (p : Bm) ^ k * u = 0 := by
        have h1 : (((p ^ k : ℕ) : ZMod (p ^ m)) * (q : ZMod (p ^ m))) • u = 0 := by
          rwa [← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
        have h2 := congrArg (((w⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) • ·) h1
        rw [smul_zero, smul_smul, ← hw] at h2
        have h3 : ((w⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (((p ^ k : ℕ) : ZMod (p ^ m)) * (w : ZMod (p ^ m))) =
            ((p ^ k : ℕ) : ZMod (p ^ m)) := by
          calc _ = ((p ^ k : ℕ) : ZMod (p ^ m)) * (((w⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (w : ZMod (p ^ m))) := by ring
            _ = ((p ^ k : ℕ) : ZMod (p ^ m)) * 1 := by rw [Units.inv_mul]
            _ = _ := mul_one _
        rw [h3, Algebra.smul_def, map_natCast, Nat.cast_pow] at h2
        exact h2
      exact hu0 (hfree k u hk_lt hpk_u)
    have hφ_inj : Function.Injective φ := by
      intro ab1 ab2 h
      have hsub : (ab1.1 - ab2.1) • (1 : Bm) + (ab1.2 - ab2.2) • e' = 0 := by
        have hv := congrArg Subtype.val h
        change ab1.1 • (1 : Bm) + ab1.2 • e' = ab2.1 • (1 : Bm) + ab2.2 • e' at hv
        rw [sub_smul, sub_smul]
        calc ab1.1 • (1 : Bm) - ab2.1 • (1 : Bm) + (ab1.2 • e' - ab2.2 • e')
            = (ab1.1 • (1 : Bm) + ab1.2 • e') - (ab2.1 • (1 : Bm) + ab2.2 • e') := by abel
          _ = 0 := sub_eq_zero.mpr hv
      have h1 : (ab1.1 - ab2.1) • (1 - e') = 0 := by
        have hm1 := congrArg (· * (1 - e')) hsub
        rw [zero_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc] at hm1
        have he0' : e' * (1 - e') = 0 := by rw [mul_sub, mul_one, ← sq, he'idem, sub_self]
        rwa [he0', smul_zero, add_zero] at hm1
      have ha_eq : ab1.1 = ab2.1 := sub_eq_zero.mp (hsm_zero _ (1 - e') (by
        rw [map_sub, map_one, he'ρ]; exact sub_ne_zero.mpr he0_ne1'.symm) h1)
      rw [ha_eq, sub_self, zero_smul, zero_add] at hsub
      have hb_eq : ab1.2 = ab2.2 := sub_eq_zero.mp (hsm_zero _ e' (by rw [he'ρ]; exact he0_ne0') hsub)
      exact Prod.ext ha_eq hb_eq
    have hφ_bij : Function.Bijective φ := by
      refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
      rw [Fintype.card_prod, ZMod.card, S.2.1, ← pow_add, two_mul]
    refine ⟨⟨I_fin, hI_mem0, hI_ne_univ⟩, e', he'S, by rwa [← sq], he'ρ, fun x => ?_⟩
    constructor
    · intro hxS
      obtain ⟨⟨a, b⟩, hab⟩ := hφ_bij.2 ⟨x, hxS⟩
      exact ⟨a, b, (congrArg Subtype.val hab).symm⟩
    · rintro ⟨a, b, rfl⟩
      exact (φ (a, b)).2
  -- Define `f : ValidSubring → GoodSubsets` via `Classical.choose` and show `f` is INJECTIVE (using `idempotent_unique`)!
  let f : {S : Subring Bm // Fintype.card S = p ^ (2 * m) ∧
      Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (S.map ρm)) = 2} → GoodSubsets :=
    fun S => (hex_I S).choose
  have hf_inj : Function.Injective f := by
    intro S1 S2 hf
    obtain ⟨e1, _, he1_idem, he1_ρ, he1_char⟩ := (hex_I S1).choose_spec
    obtain ⟨e2, _, he2_idem, he2_ρ, he2_char⟩ := (hex_I S2).choose_spec
    have hcong : (p : Bm) ∣ e1 - e2 := (hker _).mp (by
      have hsum_eq : ∑ i ∈ (f S1).1, eE i = ∑ i ∈ (f S2).1, eE i :=
        congrArg (fun I : GoodSubsets => ∑ i ∈ I.1, eE i) hf
      rw [map_sub, he1_ρ, he2_ρ, hsum_eq, sub_self])
    have he12 : e1 = e2 := idempotent_unique p m hpm (by rwa [sq]) (by rwa [sq]) hcong
    apply Subtype.ext; ext x
    rw [he1_char, he2_char, he12]
  exact le_trans (Fintype.card_le_of_injective f hf_inj) hgood_card

/-- Helper for Block Lemma 4: cancellation of `p ^ k` in divisibility modulo `p ^ r`:
if `k + m ≤ r` and `((p ^ (k + m) : ℕ) : ZMod (p ^ r)) ∣ ((p ^ k : ℕ) : ZMod (p ^ r)) * x`,
then `((p ^ m : ℕ) : ZMod (p ^ r)) ∣ x`. -/
private lemma zmod_pow_dvd_cancel_left {p r k m : ℕ} [Fact p.Prime] (hkm : k + m ≤ r)
    (x : ZMod (p ^ r))
    (h : ((p ^ (k + m) : ℕ) : ZMod (p ^ r)) ∣ ((p ^ k : ℕ) : ZMod (p ^ r)) * x) :
    ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ x := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  rw [zmod_pow_dvd_iff (by omega : m ≤ r)]
  have h1 := (zmod_pow_dvd_iff hkm _).mp h
  have hval : (((p ^ k : ℕ) : ZMod (p ^ r)) * x).val = (p ^ k * x.val) % p ^ r := by
    have heq : ((p ^ k : ℕ) : ZMod (p ^ r)) * x = ((p ^ k * x.val : ℕ) : ZMod (p ^ r)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast]
  rw [hval] at h1
  have hdvd_r : p ^ (k + m) ∣ p ^ r := pow_dvd_pow p hkm
  have h2 : p ^ (k + m) ∣ p ^ k * x.val := (Nat.dvd_mod_iff hdvd_r).mp h1
  rw [pow_add] at h2
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos k) h2

/-- Helper for Block Lemma 4: for `2 * a < b ≤ r`, the number of multiplicatively closed chart points
`z : Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1))` in a reduced rank-3 algebra `B` is at most `3 * p ^ a`. -/
private lemma rank3_gt2a_upper {B E_B : Type*} [CommRing B] [CommRing E_B] [Fintype B] [Fintype E_B]
    {p r a b : ℕ} [Fact p.Prime] (ha1 : 1 ≤ a) (h2ab : 2 * a < b) (hbr : b ≤ r)
    (hpr : (p : B) ^ r = 0)
    [Algebra (ZMod p) E_B] (hdimE : Module.finrank (ZMod p) E_B = 3) (hred : IsReduced E_B)
    (ρ : B →+* E_B) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : B, ρ x = 0 ↔ (p : B) ∣ x)
    (e1 e2 : B)
    (eB : (ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r))) ≃+ B)
    (heB : ∀ c x y : ZMod (p ^ r),
      eB (c, (x, y)) = (c.val : B) + (x.val : B) * e1 + (y.val : B) * e2) :
    Fintype.card {z : Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1)) //
      ∀ u v : ZMod (p ^ r) × ZMod (p ^ r),
        u ∈ rank3ChartSubgroup p r a b z → v ∈ rank3ChartSubgroup p r a b z →
        (eB.symm (eB (0, u) * eB (0, v))).2 ∈ rank3ChartSubgroup p r a b z} ≤ 3 * p ^ a := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  letI : Algebra (ZMod (p ^ r)) B := (zmodRingHomOfNatCastZero (p ^ r) (by exact_mod_cast hpr)).toAlgebra
  have heB_smul : ∀ c x y : ZMod (p ^ r), eB (c, (x, y)) = c • (1 : B) + x • e1 + y • e2 := by
    intro c x y
    rw [heB c x y]
    conv_rhs => rw [← ZMod.natCast_zmod_val c, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
    simp only [Algebra.smul_def, map_natCast, mul_one]
  have hsmul_eB : ∀ (t c x y : ZMod (p ^ r)), t • eB (c, (x, y)) = eB (t * c, (t * x, t * y)) := by
    intro t c x y
    rw [heB_smul, heB_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  set m := b - 2 * a
  have hm1 : 1 ≤ m := by omega
  have hmr : m ≤ r := by omega
  letI : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  -- Form `Bm := B ⧸ Ideal.span {((p : B) ^ m)}`!
  let Im : Ideal B := Ideal.span {((p : B) ^ m)}
  let Bm := B ⧸ Im
  let πm : B →+* Bm := Ideal.Quotient.mk Im
  have hπm_surj : Function.Surjective πm := Ideal.Quotient.mk_surjective
  have hpm : (p : Bm) ^ m = 0 := by
    rw [← map_natCast πm, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  letI : Algebra (ZMod (p ^ m)) Bm := (zmodRingHomOfNatCastZero (p ^ m) (by exact_mod_cast hpm)).toAlgebra
  -- Characterization of membership in `Im`: `eB (c, (x, y)) ∈ Im ↔ p^m ∣ c ∧ p^m ∣ x ∧ p^m ∣ y`!
  have hIm_iff : ∀ c x y : ZMod (p ^ r),
      eB (c, (x, y)) ∈ Im ↔
        ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ c ∧
        ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ x ∧
        ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ y := by
    intro c x y
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, hw⟩
      set u := eB.symm w
      have hw' : w = eB u := (eB.apply_symm_apply w).symm
      have hmul : (p : B) ^ m * w = eB (((p ^ m : ℕ) : ZMod (p ^ r)) * u.1,
          (((p ^ m : ℕ) : ZMod (p ^ r)) * u.2.1, ((p ^ m : ℕ) : ZMod (p ^ r)) * u.2.2)) := by
        rw [hw', ← hsmul_eB, Algebra.smul_def, map_natCast, Nat.cast_pow]
      rw [hmul] at hw
      have hpair := eB.injective hw
      exact ⟨⟨u.1, congrArg Prod.fst hpair⟩,
             ⟨u.2.1, congrArg (fun q => q.2.1) hpair⟩,
             ⟨u.2.2, congrArg (fun q => q.2.2) hpair⟩⟩
    · rintro ⟨⟨qc, hqc⟩, ⟨qx, hqx⟩, ⟨qy, hqy⟩⟩
      refine ⟨eB (qc, (qx, qy)), ?_⟩
      rw [hqc, hqx, hqy, ← hsmul_eB, Algebra.smul_def, map_natCast, Nat.cast_pow]
  -- Induced additive equivalence `eBm : (ZMod (p^m) × (ZMod (p^m) × ZMod (p^m))) ≃+ Bm`!
  let cast_rm : ZMod (p ^ r) →+* ZMod (p ^ m) := ZMod.castHom (pow_dvd_pow p hmr) (ZMod (p ^ m))
  let ψm : (ZMod (p ^ m) × (ZMod (p ^ m) × ZMod (p ^ m))) →+ Bm :=
    { toFun := fun t => t.1 • (1 : Bm) + t.2.1 • πm e1 + t.2.2 • πm e2
      map_zero' := by simp
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  have hψm_pi : ∀ c x y : ZMod (p ^ r),
      πm (eB (c, (x, y))) = ψm (cast_rm c, (cast_rm x, cast_rm y)) := by
    intro c x y
    rw [heB c x y, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast]
    change (c.val : Bm) + (x.val : Bm) * πm e1 + (y.val : Bm) * πm e2 =
      cast_rm c • (1 : Bm) + cast_rm x • πm e1 + cast_rm y • πm e2
    have hsm : ∀ (z : ZMod (p ^ r)) (u : Bm), cast_rm z • u = (z.val : Bm) * u := by
      intro z u
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast, Algebra.smul_def, map_natCast]
    rw [hsm c 1, mul_one, hsm x (πm e1), hsm y (πm e2)]
  have hψm_bij : Function.Bijective ψm := by
    constructor
    · intro u v huv
      -- Lift `u - v` to `ZMod (p^r)` via `.val`!
      let du : ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r)) :=
        (((u.1 - v.1).val : ZMod (p ^ r)), (((u.2.1 - v.2.1).val : ZMod (p ^ r)), ((u.2.2 - v.2.2).val : ZMod (p ^ r))))
      have hcast_id : ∀ z : ZMod (p ^ m), cast_rm (z.val : ZMod (p ^ r)) = z := fun z => by
        rw [map_natCast, ZMod.natCast_zmod_val]
      have hπ0 : πm (eB du) = 0 := by
        rw [hψm_pi, hcast_id, hcast_id, hcast_id]
        have hsub : ψm (u - v) = 0 := by rw [map_sub, huv, sub_self]
        exact hsub
      have hmem : eB du ∈ Im := Ideal.Quotient.eq_zero_iff_mem.mp hπ0
      obtain ⟨h1, h2, h3⟩ := (hIm_iff _ _ _).mp hmem
      have hzero_m : ∀ z : ZMod (p ^ m), ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ (z.val : ZMod (p ^ r)) → z = 0 := by
        intro z hz
        have hlt : z.val < p ^ r := lt_of_lt_of_le z.val_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hmr)
        have hdvd := (zmod_pow_dvd_iff hmr _).mp hz
        rw [ZMod.val_natCast_of_lt hlt] at hdvd
        have hval0 : z.val = 0 := by
          by_contra hne
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
          have hlt2 := z.val_lt
          omega
        rw [← ZMod.natCast_zmod_val z, hval0, Nat.cast_zero]
      exact Prod.ext (sub_eq_zero.mp (hzero_m _ h1))
        (Prod.ext (sub_eq_zero.mp (hzero_m _ h2)) (sub_eq_zero.mp (hzero_m _ h3)))
    · intro w
      obtain ⟨b, rfl⟩ := hπm_surj w
      set t := eB.symm b
      refine ⟨(cast_rm t.1, (cast_rm t.2.1, cast_rm t.2.2)), ?_⟩
      rw [← hψm_pi, eB.apply_symm_apply]
  let eBm : (ZMod (p ^ m) × (ZMod (p ^ m) × ZMod (p ^ m))) ≃+ Bm := AddEquiv.ofBijective ψm hψm_bij
  have hcardBm : Fintype.card Bm = (p ^ m) ^ 3 := by
    rw [← Fintype.card_congr eBm.toEquiv, Fintype.card_prod, Fintype.card_prod, ZMod.card]; ring
  -- Induced surjection `ρm : Bm →+* E_B`!
  let ρm : Bm →+* E_B := Ideal.Quotient.lift Im ρ (fun x hx => by
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨w, rfl⟩
    exact (hker _).mpr (dvd_mul_of_dvd_left (dvd_pow_self (p : B) (by omega)) w))
  have hρm_surj : Function.Surjective ρm := fun y => by
    obtain ⟨b, rfl⟩ := hsurj y
    exact ⟨πm b, rfl⟩
  have hρm_ker : ∀ x : Bm, ρm x = 0 ↔ (p : Bm) ∣ x := by
    intro x
    obtain ⟨b, rfl⟩ := hπm_surj x
    change ρ b = 0 ↔ (p : Bm) ∣ πm b
    rw [hker b]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨πm w, by rw [map_mul, map_natCast]⟩
    · rintro ⟨w, hw⟩
      obtain ⟨w0, rfl⟩ := hπm_surj w
      have hsub : πm (b - (p : B) * w0) = 0 := by rw [map_sub, map_mul, map_natCast, hw, sub_self]
      have hmem : b - (p : B) * w0 ∈ Im := Ideal.Quotient.eq_zero_iff_mem.mp hsub
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨q, hq⟩
      have hd1 : (p : B) ∣ b - (p : B) * w0 := by
        rw [hq]; exact dvd_mul_of_dvd_left (dvd_pow_self (p : B) (by omega)) q
      have hsum := dvd_add hd1 (dvd_mul_right (p : B) w0)
      rwa [sub_add_cancel] at hsum
  have hfree : ∀ (k : ℕ) (x : Bm), k < m → (p : Bm) ^ k * x = 0 → ρm x = 0 := by
    intro k x hkm hpkx
    set t := eBm.symm x
    have hx' : x = eBm t := (eBm.apply_symm_apply x).symm
    have hsm : (p : Bm) ^ k * x = eBm (((p ^ k : ℕ) : ZMod (p ^ m)) * t.1,
        (((p ^ k : ℕ) : ZMod (p ^ m)) * t.2.1, ((p ^ k : ℕ) : ZMod (p ^ m)) * t.2.2)) := by
      have hsm_eBm : ∀ (c : ZMod (p ^ m)) (u : ZMod (p ^ m) × (ZMod (p ^ m) × ZMod (p ^ m))),
          c • eBm u = eBm (c * u.1, (c * u.2.1, c * u.2.2)) := fun c u => by
        change c • (u.1 • (1 : Bm) + u.2.1 • πm e1 + u.2.2 • πm e2) =
          (c * u.1) • (1 : Bm) + (c * u.2.1) • πm e1 + (c * u.2.2) • πm e2
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      rw [hx', ← hsm_eBm, Algebra.smul_def, map_natCast, Nat.cast_pow]
    rw [hsm, ← map_zero eBm] at hpkx
    have h0 := eBm.injective hpkx
    have hp_dvd_m : ∀ z : ZMod (p ^ m), ((p ^ k : ℕ) : ZMod (p ^ m)) * z = 0 → (p : ZMod (p ^ m)) ∣ z := by
      intro z hz
      have h1 : (p : ZMod (p ^ m)) = ((p ^ 1 : ℕ) : ZMod (p ^ m)) := by simp
      rw [h1, zmod_pow_dvd_iff hm1, pow_one]
      have hz' : ((p ^ k * z.val : ℕ) : ZMod (p ^ m)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hz
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz'
      have hpm_eq : p ^ m = p ^ k * p ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm)]
      have hdvd' : p ^ k * p ^ (m - k) ∣ p ^ k * z.val := hpm_eq ▸ hdvd
      have hdvd2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos k) hdvd'
      exact dvd_trans (dvd_pow_self p (by omega)) hdvd2
    have hd1 : (p : ZMod (p ^ m)) ∣ t.1 := hp_dvd_m t.1 (congrArg Prod.fst h0)
    have hd2 : (p : ZMod (p ^ m)) ∣ t.2.1 := hp_dvd_m t.2.1 (congrArg (fun q => q.2.1) h0)
    have hd3 : (p : ZMod (p ^ m)) ∣ t.2.2 := hp_dvd_m t.2.2 (congrArg (fun q => q.2.2) h0)
    rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩; rcases hd3 with ⟨q3, hq3⟩
    apply (hρm_ker x).mpr
    refine ⟨eBm (q1, (q2, q3)), ?_⟩
    have ht : t = (t.1, (t.2.1, t.2.2)) := rfl
    rw [hx', ht, hq1, hq2, hq3]
    change ((p : ZMod (p ^ m)) * q1) • (1 : Bm) + ((p : ZMod (p ^ m)) * q2) • πm e1 +
      ((p : ZMod (p ^ m)) * q3) • πm e2 = (p : Bm) * (q1 • (1 : Bm) + q2 • πm e1 + q3 • πm e2)
    simp only [Algebra.smul_def, map_mul, map_natCast, mul_add]
    ring
  -- Now apply `rank3_mod_pm_subrings_le_three` to `Bm`!
  let ValidS := {S : Subring Bm // Fintype.card S = p ^ (2 * m) ∧
    Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (S.map ρm)) = 2}
  have hS_le3 : Fintype.card ValidS ≤ 3 :=
    rank3_mod_pm_subrings_le_three hm1 hpm hcardBm hdimE hred ρm hρm_surj hρm_ker hfree
  -- Map each valid `z` to `(S(z), q(z)) : ValidS × Fin (p ^ a)` and prove INJECTIVITY!
  let wOfZ (z : Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1))) : B :=
    match z with
    | Sum.inl y => eB (0, (1, (y.val : ZMod (p ^ r))))
    | Sum.inr x => eB (0, (((p * x.val : ℕ) : ZMod (p ^ r)), 1))
  let qOfZ (z : Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1))) : Fin (p ^ a) :=
    match z with
    | Sum.inl y => ⟨y.val / p ^ m, by
        have hlt : y.val < p ^ (m + a) := lt_of_lt_of_eq y.isLt (by rw [show b - a = m + a by omega])
        rw [pow_add] at hlt
        exact Nat.div_lt_of_lt_mul hlt⟩
    | Sum.inr x => ⟨x.val / p ^ (m - 1), by
        have hlt : x.val < p ^ ((m - 1) + a) := lt_of_lt_of_eq x.isLt (by rw [show b - a - 1 = (m - 1) + a by omega])
        rw [pow_add] at hlt
        exact Nat.div_lt_of_lt_mul hlt⟩
  have hmkS : ∀ z : {z : Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1)) //
      ∀ u v : ZMod (p ^ r) × ZMod (p ^ r),
        u ∈ rank3ChartSubgroup p r a b z → v ∈ rank3ChartSubgroup p r a b z →
        (eB.symm (eB (0, u) * eB (0, v))).2 ∈ rank3ChartSubgroup p r a b z},
      ∃ S : ValidS, ∀ t : Bm, t ∈ S.1 ↔ ∃ c d : ZMod (p ^ m), t = c • (1 : Bm) + d • πm (wOfZ z.1) := by
    intro ⟨z, hz⟩
    -- Show `πm (wOfZ z) * πm (wOfZ z) = c0 • 1 + d0 • πm (wOfZ z)` in `Bm`!
    have hw_sq : ∃ c0 d0 : ZMod (p ^ m), πm (wOfZ z) * πm (wOfZ z) = c0 • (1 : Bm) + d0 • πm (wOfZ z) := by
      set q := eB.symm (wOfZ z * wOfZ z)
      have hq : wOfZ z * wOfZ z = eB q := (eB.apply_symm_apply _).symm
      cases z with
      | inl y =>
        let u0 : ZMod (p ^ r) × ZMod (p ^ r) :=
          (((p ^ a : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r)))
        have hu0 : u0 ∈ rank3ChartSubgroup p r a b (Sum.inl y) :=
          ⟨dvd_refl _, by rw [mul_comm (y.val : ZMod (p ^ r)), sub_self]; exact dvd_zero _⟩
        have hpa_w : eB (0, u0) = ((p ^ a : ℕ) : ZMod (p ^ r)) • wOfZ (Sum.inl y) := by
          dsimp only [wOfZ, u0]; rw [hsmul_eB, mul_zero, mul_one]
        have hsq_mem := hz u0 u0 hu0 hu0
        have hmul_eq : eB (0, u0) * eB (0, u0) =
            eB (((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.1,
                (((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.2.1,
                 ((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.2.2)) := by
          rw [hpa_w, smul_mul_smul_comm, hq, hsmul_eB, ← Nat.cast_mul, ← pow_add, ← two_mul]
        rw [hmul_eq, eB.symm_apply_apply] at hsq_mem
        have hdvd_b : ((p ^ (2 * a + m) : ℕ) : ZMod (p ^ r)) ∣
            ((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * (q.2.2 - (y.val : ZMod (p ^ r)) * q.2.1) := by
          have h := hsq_mem.2
          have hb_eq : ((p ^ (2 * a + m) : ℕ) : ZMod (p ^ r)) = ((p ^ b : ℕ) : ZMod (p ^ r)) := by
            rw [show 2 * a + m = b by omega]
          rw [hb_eq]
          rwa [show ((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.2.2 -
              (y.val : ZMod (p ^ r)) * (((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.2.1) =
            ((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * (q.2.2 - (y.val : ZMod (p ^ r)) * q.2.1) by ring] at h
        have hdvd_m : ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ q.2.2 - (y.val : ZMod (p ^ r)) * q.2.1 :=
          zmod_pow_dvd_cancel_left (by omega) _ hdvd_b
        have hcast_eq : cast_rm q.2.2 = cast_rm (y.val : ZMod (p ^ r)) * cast_rm q.2.1 := by
          have h0 : cast_rm (q.2.2 - (y.val : ZMod (p ^ r)) * q.2.1) = 0 := by
            rcases hdvd_m with ⟨t, ht⟩
            rw [ht, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
          rw [map_sub, map_mul, sub_eq_zero] at h0
          exact h0
        refine ⟨cast_rm q.1, cast_rm q.2.1, ?_⟩
        rw [← map_mul, hq, hψm_pi, hcast_eq]
        dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
        change cast_rm q.1 • (1 : Bm) + cast_rm q.2.1 • πm e1 +
          (cast_rm (y.val : ZMod (p ^ r)) * cast_rm q.2.1) • πm e2 =
          cast_rm q.1 • (1 : Bm) +
            cast_rm q.2.1 • ((0 : ZMod (p ^ m)) • (1 : Bm) + (1 : ZMod (p ^ m)) • πm e1 +
              cast_rm (y.val : ZMod (p ^ r)) • πm e2)
        rw [zero_smul, zero_add, one_smul, smul_add, smul_smul, mul_comm (cast_rm q.2.1), add_assoc]
      | inr x =>
        let u0 : ZMod (p ^ r) × ZMod (p ^ r) :=
          (((p ^ a : ℕ) : ZMod (p ^ r)) * ((p * x.val : ℕ) : ZMod (p ^ r)), ((p ^ a : ℕ) : ZMod (p ^ r)))
        have hu0 : u0 ∈ rank3ChartSubgroup p r a b (Sum.inr x) :=
          ⟨dvd_refl _, by rw [mul_comm _ ((p ^ a : ℕ) : ZMod (p ^ r)), sub_self]; exact dvd_zero _⟩
        have hpa_w : eB (0, u0) = ((p ^ a : ℕ) : ZMod (p ^ r)) • wOfZ (Sum.inr x) := by
          dsimp only [wOfZ, u0]; rw [hsmul_eB, mul_zero, mul_one]
        have hsq_mem := hz u0 u0 hu0 hu0
        have hmul_eq : eB (0, u0) * eB (0, u0) =
            eB (((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.1,
                (((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.2.1,
                 ((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.2.2)) := by
          rw [hpa_w, smul_mul_smul_comm, hq, hsmul_eB, ← Nat.cast_mul, ← pow_add, ← two_mul]
        rw [hmul_eq, eB.symm_apply_apply] at hsq_mem
        have hdvd_b : ((p ^ (2 * a + m) : ℕ) : ZMod (p ^ r)) ∣
            ((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * (q.2.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * q.2.2) := by
          have h := hsq_mem.2
          have hb_eq : ((p ^ (2 * a + m) : ℕ) : ZMod (p ^ r)) = ((p ^ b : ℕ) : ZMod (p ^ r)) := by
            rw [show 2 * a + m = b by omega]
          rw [hb_eq]
          rwa [show ((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.2.1 -
              ((p * x.val : ℕ) : ZMod (p ^ r)) * (((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * q.2.2) =
            ((p ^ (2 * a) : ℕ) : ZMod (p ^ r)) * (q.2.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * q.2.2) by ring] at h
        have hdvd_m : ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ q.2.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * q.2.2 :=
          zmod_pow_dvd_cancel_left (by omega) _ hdvd_b
        have hcast_eq : cast_rm q.2.1 = cast_rm ((p * x.val : ℕ) : ZMod (p ^ r)) * cast_rm q.2.2 := by
          have h0 : cast_rm (q.2.1 - ((p * x.val : ℕ) : ZMod (p ^ r)) * q.2.2) = 0 := by
            rcases hdvd_m with ⟨t, ht⟩
            rw [ht, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
          rw [map_sub, map_mul, sub_eq_zero] at h0
          exact h0
        refine ⟨cast_rm q.1, cast_rm q.2.2, ?_⟩
        rw [← map_mul, hq, hψm_pi, hcast_eq]
        dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
        change cast_rm q.1 • (1 : Bm) + (cast_rm ((p * x.val : ℕ) : ZMod (p ^ r)) * cast_rm q.2.2) • πm e1 +
          cast_rm q.2.2 • πm e2 =
          cast_rm q.1 • (1 : Bm) +
            cast_rm q.2.2 • ((0 : ZMod (p ^ m)) • (1 : Bm) +
              cast_rm ((p * x.val : ℕ) : ZMod (p ^ r)) • πm e1 + (1 : ZMod (p ^ m)) • πm e2)
        rw [zero_smul, zero_add, one_smul, smul_add, smul_smul, mul_comm (cast_rm q.2.2), add_assoc]
    obtain ⟨c0, d0, hsq⟩ := hw_sq
    let S : Subring Bm :=
      { carrier := {t | ∃ c d : ZMod (p ^ m), t = c • (1 : Bm) + d • πm (wOfZ z)}
        one_mem' := ⟨1, 0, by simp⟩
        zero_mem' := ⟨0, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨c1, d1, rfl⟩ ⟨c2, d2, rfl⟩
          exact ⟨c1 + c2, d1 + d2, by rw [add_smul, add_smul]; abel⟩
        neg_mem' := by
          rintro _ ⟨c, d, rfl⟩
          exact ⟨-c, -d, by rw [neg_smul, neg_smul]; abel⟩
        mul_mem' := by
          rintro _ _ ⟨c1, d1, rfl⟩ ⟨c2, d2, rfl⟩
          refine ⟨c1 * c2 + d1 * d2 * c0, c1 * d2 + d1 * c2 + d1 * d2 * d0, ?_⟩
          have hsq' : πm (wOfZ z) * πm (wOfZ z) =
              algebraMap (ZMod (p ^ m)) Bm c0 + algebraMap (ZMod (p ^ m)) Bm d0 * πm (wOfZ z) := by
            simpa [Algebra.smul_def] using hsq
          simp only [Algebra.smul_def, map_add, map_mul, mul_one]
          calc (algebraMap (ZMod (p ^ m)) Bm c1 + algebraMap (ZMod (p ^ m)) Bm d1 * πm (wOfZ z)) *
                (algebraMap (ZMod (p ^ m)) Bm c2 + algebraMap (ZMod (p ^ m)) Bm d2 * πm (wOfZ z))
              = algebraMap (ZMod (p ^ m)) Bm c1 * algebraMap (ZMod (p ^ m)) Bm c2 +
                (algebraMap (ZMod (p ^ m)) Bm c1 * algebraMap (ZMod (p ^ m)) Bm d2 +
                 algebraMap (ZMod (p ^ m)) Bm d1 * algebraMap (ZMod (p ^ m)) Bm c2) * πm (wOfZ z) +
                (algebraMap (ZMod (p ^ m)) Bm d1 * algebraMap (ZMod (p ^ m)) Bm d2) *
                  (πm (wOfZ z) * πm (wOfZ z)) := by ring
            _ = algebraMap (ZMod (p ^ m)) Bm c1 * algebraMap (ZMod (p ^ m)) Bm c2 +
                (algebraMap (ZMod (p ^ m)) Bm c1 * algebraMap (ZMod (p ^ m)) Bm d2 +
                 algebraMap (ZMod (p ^ m)) Bm d1 * algebraMap (ZMod (p ^ m)) Bm c2) * πm (wOfZ z) +
                (algebraMap (ZMod (p ^ m)) Bm d1 * algebraMap (ZMod (p ^ m)) Bm d2) *
                  (algebraMap (ZMod (p ^ m)) Bm c0 + algebraMap (ZMod (p ^ m)) Bm d0 * πm (wOfZ z)) := by rw [hsq']
            _ = _ := by ring }
    -- Compute `Fintype.card S = p ^ (2 * m)` via bijection `(c, d) ↦ c • 1 + d • πm (wOfZ z)`!
    have hcd_bij : Function.Bijective (fun cd : ZMod (p ^ m) × ZMod (p ^ m) =>
        (⟨cd.1 • (1 : Bm) + cd.2 • πm (wOfZ z), ⟨cd.1, cd.2, rfl⟩⟩ : S)) := by
      constructor
      · intro cd1 cd2 h
        have hv := congrArg Subtype.val h
        change cd1.1 • (1 : Bm) + cd1.2 • πm (wOfZ z) = cd2.1 • (1 : Bm) + cd2.2 • πm (wOfZ z) at hv
        cases z with
        | inl y =>
          have h1 : ∀ c d : ZMod (p ^ m), c • (1 : Bm) + d • πm (wOfZ (Sum.inl y)) =
              eBm (c, (d, d * cast_rm (y.val : ZMod (p ^ r)))) := fun c d => by
            dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
            change c • (1 : Bm) + d • ((0 : ZMod (p ^ m)) • (1 : Bm) + (1 : ZMod (p ^ m)) • πm e1 +
              cast_rm (y.val : ZMod (p ^ r)) • πm e2) =
              c • (1 : Bm) + d • πm e1 + (d * cast_rm (y.val : ZMod (p ^ r))) • πm e2
            rw [zero_smul, zero_add, one_smul, smul_add, smul_smul, add_assoc]
          rw [h1, h1] at hv
          have hp := eBm.injective hv
          exact Prod.ext (congrArg (fun q : ZMod (p ^ m) × (ZMod (p ^ m) × ZMod (p ^ m)) => q.1) hp)
            (congrArg (fun q : ZMod (p ^ m) × (ZMod (p ^ m) × ZMod (p ^ m)) => q.2.1) hp)
        | inr x =>
          have h1 : ∀ c d : ZMod (p ^ m), c • (1 : Bm) + d • πm (wOfZ (Sum.inr x)) =
              eBm (c, (d * cast_rm ((p * x.val : ℕ) : ZMod (p ^ r)), d)) := fun c d => by
            dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
            change c • (1 : Bm) + d • ((0 : ZMod (p ^ m)) • (1 : Bm) +
              cast_rm ((p * x.val : ℕ) : ZMod (p ^ r)) • πm e1 + (1 : ZMod (p ^ m)) • πm e2) =
              c • (1 : Bm) + (d * cast_rm ((p * x.val : ℕ) : ZMod (p ^ r))) • πm e1 + d • πm e2
            rw [zero_smul, zero_add, one_smul, smul_add, smul_smul, add_assoc]
          rw [h1, h1] at hv
          have hp := eBm.injective hv
          exact Prod.ext (congrArg (fun q : ZMod (p ^ m) × (ZMod (p ^ m) × ZMod (p ^ m)) => q.1) hp)
            (congrArg (fun q : ZMod (p ^ m) × (ZMod (p ^ m) × ZMod (p ^ m)) => q.2.2) hp)
      · rintro ⟨_, c, d, rfl⟩; exact ⟨(c, d), rfl⟩
    have hcardS : Fintype.card S = p ^ (2 * m) := by
      rw [← Fintype.card_congr (Equiv.ofBijective _ hcd_bij), Fintype.card_prod, ZMod.card, ← pow_add, two_mul]
    -- Compute `dim (S.map ρm) = 2`: spanned by `1` and `ρm (πm (wOfZ z)) = ρ (wOfZ z)`, which is ∉ F_p · 1!
    have h1ne : (1 : E_B) ≠ 0 := by
      intro h0
      have : Subsingleton E_B := subsingleton_of_zero_eq_one h0.symm
      have := Module.finrank_zero_of_subsingleton (R := ZMod p) (M := E_B)
      omega
    have hρw_not_bot : ρm (πm (wOfZ z)) ∉ (⊥ : Subring E_B) := by
      intro hbot
      rw [Subring.mem_bot] at hbot
      rcases hbot with ⟨k, hk⟩
      have hker0 : ρm (πm (wOfZ z) - (k : Bm)) = 0 := by rw [map_sub, map_intCast, hk, sub_self]
      rcases (hρm_ker _).mp hker0 with ⟨u, hu⟩
      set tu := eBm.symm u
      have hu' : (p : Bm) * u = eBm ((p : ZMod (p ^ m)) * tu.1,
          ((p : ZMod (p ^ m)) * tu.2.1, (p : ZMod (p ^ m)) * tu.2.2)) := by
        have h1 := (eBm.apply_symm_apply u).symm
        conv_lhs => rw [h1]
        change (p : Bm) * (tu.1 • (1 : Bm) + tu.2.1 • πm e1 + tu.2.2 • πm e2) =
          ((p : ZMod (p ^ m)) * tu.1) • (1 : Bm) + ((p : ZMod (p ^ m)) * tu.2.1) • πm e1 +
          ((p : ZMod (p ^ m)) * tu.2.2) • πm e2
        simp only [Algebra.smul_def, map_mul, map_natCast, mul_add]
        ring
      have h1_not_p : ¬((p : ZMod (p ^ m)) ∣ (1 : ZMod (p ^ m))) := by
        intro hdiv
        have hv := (zmod_pow_dvd_iff (k := 1) hm1 (1 : ZMod (p ^ m))).mp (by simpa using hdiv)
        have h1val : (1 : ZMod (p ^ m)).val = 1 :=
          ZMod.val_one_eq_one_mod (p ^ m) ▸ Nat.mod_eq_of_lt (lt_of_lt_of_le (Fact.out : p.Prime).one_lt
            (by calc p = p ^ 1 := (pow_one p).symm
                  _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm1))
        rw [pow_one, h1val] at hv
        exact (Fact.out : p.Prime).not_dvd_one hv
      cases z with
      | inl y =>
        have hlhs : πm (wOfZ (Sum.inl y)) - (k : Bm) =
            eBm (-(k : ZMod (p ^ m)), (1, cast_rm (y.val : ZMod (p ^ r)))) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
          change ((0 : ZMod (p ^ m)) • (1 : Bm) + (1 : ZMod (p ^ m)) • πm e1 +
            cast_rm (y.val : ZMod (p ^ r)) • πm e2) - (k : Bm) =
            (-(k : ZMod (p ^ m))) • (1 : Bm) + (1 : ZMod (p ^ m)) • πm e1 +
            cast_rm (y.val : ZMod (p ^ r)) • πm e2
          simp only [zero_smul, zero_add, neg_smul, one_smul]
          have hk_smul : (k : ZMod (p ^ m)) • (1 : Bm) = (k : Bm) := by rw [Algebra.smul_def, map_intCast, mul_one]
          rw [hk_smul]; abel
        rw [hlhs, hu'] at hu
        have hp := eBm.injective hu
        exact h1_not_p ⟨tu.2.1, congrArg (fun q => q.2.1) hp⟩
      | inr x =>
        have hlhs : πm (wOfZ (Sum.inr x)) - (k : Bm) =
            eBm (-(k : ZMod (p ^ m)), (cast_rm ((p * x.val : ℕ) : ZMod (p ^ r)), 1)) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
          change ((0 : ZMod (p ^ m)) • (1 : Bm) + cast_rm ((p * x.val : ℕ) : ZMod (p ^ r)) • πm e1 +
            (1 : ZMod (p ^ m)) • πm e2) - (k : Bm) =
            (-(k : ZMod (p ^ m))) • (1 : Bm) + cast_rm ((p * x.val : ℕ) : ZMod (p ^ r)) • πm e1 +
            (1 : ZMod (p ^ m)) • πm e2
          simp only [zero_smul, zero_add, neg_smul, one_smul]
          have hk_smul : (k : ZMod (p ^ m)) • (1 : Bm) = (k : Bm) := by rw [Algebra.smul_def, map_intCast, mul_one]
          rw [hk_smul]; abel
        rw [hlhs, hu'] at hu
        have hp := eBm.injective hu
        exact h1_not_p ⟨tu.2.2, congrArg (fun q => q.2.2) hp⟩
    have hdimS : Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (S.map ρm)) = 2 := by
      have heq_sub : subringToZModSubmodule (p := p) (S.map ρm) =
          Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {ρm (πm (wOfZ z))} := by
        apply le_antisymm
        · rintro _ ⟨t, ⟨c, d, rfl⟩, rfl⟩
          rw [map_add]
          have hsm : ∀ (a : ZMod (p ^ m)) (u : Bm), ρm (a • u) = (a.val : ZMod p) • ρm u := fun a u => by
            conv_lhs => rw [← ZMod.natCast_zmod_val a]
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast, map_natCast]
          rw [hsm, hsm, map_one]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        · refine sup_le ?_ ?_
          · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (S.map ρm).one_mem)
          · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨πm (wOfZ z), ⟨0, 1, by simp⟩, rfl⟩)
      rw [heq_sub]
      have hdisj : Disjoint (Submodule.span (ZMod p) {(1 : E_B)})
          (Submodule.span (ZMod p) {ρm (πm (wOfZ z))}) := by
        rw [Submodule.disjoint_def]
        intro y hy1 hy2
        rw [Submodule.mem_span_singleton] at hy1 hy2
        rcases hy1 with ⟨a1, rfl⟩; rcases hy2 with ⟨a2, ha2⟩
        by_cases h2 : a2 = 0
        · subst h2; rw [zero_smul] at ha2; exact ha2.symm
        · exfalso; apply hρw_not_bot
          have hw_eq : ρm (πm (wOfZ z)) = (a2⁻¹ * a1) • (1 : E_B) := by
            calc ρm (πm (wOfZ z)) = a2⁻¹ • (a2 • ρm (πm (wOfZ z))) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
              _ = a2⁻¹ • (a1 • (1 : E_B)) := by rw [ha2]
              _ = (a2⁻¹ * a1) • (1 : E_B) := by rw [smul_smul]
          rw [hw_eq, Algebra.smul_def, mul_one, ← ZMod.natCast_zmod_val (a2⁻¹ * a1), map_natCast]
          exact natCast_mem (⊥ : Subring E_B) _
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod p) {(1 : E_B)}) (Submodule.span (ZMod p) {ρm (πm (wOfZ z))})
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton h1ne,
        finrank_span_singleton (fun h0 => hρw_not_bot (by rw [h0]; exact Subring.zero_mem ⊥))] at h1
      exact h1
    exact ⟨⟨S, hcardS, hdimS⟩, fun _ => Iff.rfl⟩
  -- Define `emb : ValidZ → ValidS × Fin (p ^ a)` and prove INJECTIVITY!
  let emb : {z : Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1)) //
      ∀ u v : ZMod (p ^ r) × ZMod (p ^ r),
        u ∈ rank3ChartSubgroup p r a b z → v ∈ rank3ChartSubgroup p r a b z →
        (eB.symm (eB (0, u) * eB (0, v))).2 ∈ rank3ChartSubgroup p r a b z} →
      ValidS × Fin (p ^ a) :=
    fun z => ((hmkS z).choose, qOfZ z.1)
  have hemb_inj : Function.Injective emb := by
    intro z1 z2 h
    have hS_eq : (hmkS z1).choose = (hmkS z2).choose := congrArg Prod.fst h
    have hq_eq : qOfZ z1.1 = qOfZ z2.1 := congrArg Prod.snd h
    have hmem12 : πm (wOfZ z1.1) ∈ (hmkS z2).choose.1 := by
      rw [← hS_eq, (hmkS z1).choose_spec]
      exact ⟨0, 1, by simp⟩
    obtain ⟨c, d, hcd⟩ := ((hmkS z2).choose_spec _).mp hmem12
    apply Subtype.ext
    rcases z1 with ⟨z1, _⟩; rcases z2 with ⟨z2, _⟩
    cases z1 with
    | inl y1 =>
      cases z2 with
      | inl y2 =>
        apply congrArg Sum.inl; apply Fin.ext
        have hlhs : πm (wOfZ (Sum.inl y1)) = eBm (0, (1, cast_rm (y1.val : ZMod (p ^ r)))) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]; rfl
        have hrhs : c • (1 : Bm) + d • πm (wOfZ (Sum.inl y2)) =
            eBm (c, (d, d * cast_rm (y2.val : ZMod (p ^ r)))) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
          change c • (1 : Bm) + d • ((0 : ZMod (p ^ m)) • (1 : Bm) + (1 : ZMod (p ^ m)) • πm e1 +
            cast_rm (y2.val : ZMod (p ^ r)) • πm e2) =
            c • (1 : Bm) + d • πm e1 + (d * cast_rm (y2.val : ZMod (p ^ r))) • πm e2
          rw [zero_smul, zero_add, one_smul, smul_add, smul_smul, add_assoc]
        rw [hlhs, hrhs] at hcd
        have hp := eBm.injective hcd
        have hd1 : (1 : ZMod (p ^ m)) = d := congrArg (fun q => q.2.1) hp
        have hy_cast : cast_rm (y1.val : ZMod (p ^ r)) = cast_rm (y2.val : ZMod (p ^ r)) := by
          have h2 := congrArg (fun q => q.2.2) hp
          rwa [← hd1, one_mul] at h2
        rw [map_natCast, map_natCast] at hy_cast
        have hmod : y1.val % p ^ m = y2.val % p ^ m := by
          have := congrArg ZMod.val hy_cast
          rwa [ZMod.val_natCast, ZMod.val_natCast] at this
        have hdiv : y1.val / p ^ m = y2.val / p ^ m := congrArg Fin.val hq_eq
        calc y1.val = p ^ m * (y1.val / p ^ m) + y1.val % p ^ m := (Nat.div_add_mod y1.val (p ^ m)).symm
          _ = p ^ m * (y2.val / p ^ m) + y2.val % p ^ m := by rw [hdiv, hmod]
          _ = y2.val := Nat.div_add_mod y2.val (p ^ m)
      | inr x2 =>
        exfalso
        have hlhs : πm (wOfZ (Sum.inl y1)) = eBm (0, (1, cast_rm (y1.val : ZMod (p ^ r)))) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]; rfl
        have hrhs : c • (1 : Bm) + d • πm (wOfZ (Sum.inr x2)) =
            eBm (c, (d * cast_rm ((p * x2.val : ℕ) : ZMod (p ^ r)), d)) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
          change c • (1 : Bm) + d • ((0 : ZMod (p ^ m)) • (1 : Bm) +
            cast_rm ((p * x2.val : ℕ) : ZMod (p ^ r)) • πm e1 + (1 : ZMod (p ^ m)) • πm e2) =
            c • (1 : Bm) + (d * cast_rm ((p * x2.val : ℕ) : ZMod (p ^ r))) • πm e1 + d • πm e2
          rw [zero_smul, zero_add, one_smul, smul_add, smul_smul, add_assoc]
        rw [hlhs, hrhs] at hcd
        have hp := eBm.injective hcd
        have h1eq : (1 : ZMod (p ^ m)) = d * cast_rm ((p * x2.val : ℕ) : ZMod (p ^ r)) :=
          congrArg (fun q => q.2.1) hp
        rw [map_natCast, Nat.cast_mul] at h1eq
        have hdiv : (p : ZMod (p ^ m)) ∣ (1 : ZMod (p ^ m)) :=
          ⟨d * (x2.val : ZMod (p ^ m)), by rw [h1eq]; ring⟩
        have hv := (zmod_pow_dvd_iff (k := 1) hm1 (1 : ZMod (p ^ m))).mp (by simpa using hdiv)
        have h1val : (1 : ZMod (p ^ m)).val = 1 :=
          ZMod.val_one_eq_one_mod (p ^ m) ▸ Nat.mod_eq_of_lt (lt_of_lt_of_le (Fact.out : p.Prime).one_lt
            (by calc p = p ^ 1 := (pow_one p).symm
                  _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm1))
        rw [pow_one, h1val] at hv
        exact (Fact.out : p.Prime).not_dvd_one hv
    | inr x1 =>
      cases z2 with
      | inl y2 =>
        exfalso
        have hlhs : πm (wOfZ (Sum.inr x1)) = eBm (0, (cast_rm ((p * x1.val : ℕ) : ZMod (p ^ r)), 1)) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]; rfl
        have hrhs : c • (1 : Bm) + d • πm (wOfZ (Sum.inl y2)) =
            eBm (c, (d, d * cast_rm (y2.val : ZMod (p ^ r)))) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
          change c • (1 : Bm) + d • ((0 : ZMod (p ^ m)) • (1 : Bm) + (1 : ZMod (p ^ m)) • πm e1 +
            cast_rm (y2.val : ZMod (p ^ r)) • πm e2) =
            c • (1 : Bm) + d • πm e1 + (d * cast_rm (y2.val : ZMod (p ^ r))) • πm e2
          rw [zero_smul, zero_add, one_smul, smul_add, smul_smul, add_assoc]
        rw [hlhs, hrhs] at hcd
        have hp := eBm.injective hcd
        have hd_eq : cast_rm ((p * x1.val : ℕ) : ZMod (p ^ r)) = d := congrArg (fun q => q.2.1) hp
        have h1_eq : (1 : ZMod (p ^ m)) = d * cast_rm (y2.val : ZMod (p ^ r)) := congrArg (fun q => q.2.2) hp
        rw [← hd_eq, map_natCast, Nat.cast_mul] at h1_eq
        have hdiv : (p : ZMod (p ^ m)) ∣ (1 : ZMod (p ^ m)) :=
          ⟨(x1.val : ZMod (p ^ m)) * cast_rm (y2.val : ZMod (p ^ r)), by rw [h1_eq]; ring⟩
        have hv := (zmod_pow_dvd_iff (k := 1) hm1 (1 : ZMod (p ^ m))).mp (by simpa using hdiv)
        have h1val : (1 : ZMod (p ^ m)).val = 1 :=
          ZMod.val_one_eq_one_mod (p ^ m) ▸ Nat.mod_eq_of_lt (lt_of_lt_of_le (Fact.out : p.Prime).one_lt
            (by calc p = p ^ 1 := (pow_one p).symm
                  _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm1))
        rw [pow_one, h1val] at hv
        exact (Fact.out : p.Prime).not_dvd_one hv
      | inr x2 =>
        apply congrArg Sum.inr; apply Fin.ext
        have hlhs : πm (wOfZ (Sum.inr x1)) = eBm (0, (cast_rm ((p * x1.val : ℕ) : ZMod (p ^ r)), 1)) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]; rfl
        have hrhs : c • (1 : Bm) + d • πm (wOfZ (Sum.inr x2)) =
            eBm (c, (d * cast_rm ((p * x2.val : ℕ) : ZMod (p ^ r)), d)) := by
          dsimp only [wOfZ]; rw [hψm_pi, map_zero, map_one]
          change c • (1 : Bm) + d • ((0 : ZMod (p ^ m)) • (1 : Bm) +
            cast_rm ((p * x2.val : ℕ) : ZMod (p ^ r)) • πm e1 + (1 : ZMod (p ^ m)) • πm e2) =
            c • (1 : Bm) + (d * cast_rm ((p * x2.val : ℕ) : ZMod (p ^ r))) • πm e1 + d • πm e2
          rw [zero_smul, zero_add, one_smul, smul_add, smul_smul, add_assoc]
        rw [hlhs, hrhs] at hcd
        have hp := eBm.injective hcd
        have hd1 : (1 : ZMod (p ^ m)) = d := congrArg (fun q => q.2.2) hp
        have hx_cast : ((p * x1.val : ℕ) : ZMod (p ^ m)) = ((p * x2.val : ℕ) : ZMod (p ^ m)) := by
          have h2 := congrArg (fun q => q.2.1) hp
          rw [← hd1, one_mul, map_natCast, map_natCast] at h2
          exact h2
        have hmod : x1.val % p ^ (m - 1) = x2.val % p ^ (m - 1) := by
          have hsub_eq : ∀ n1 n2 : ℕ, n2 ≤ n1 → ((p * n1 : ℕ) : ZMod (p ^ m)) = ((p * n2 : ℕ) : ZMod (p ^ m)) →
              n1 % p ^ (m - 1) = n2 % p ^ (m - 1) := by
            intro n1 n2 hle heq
            have h0 : ((p * (n1 - n2) : ℕ) : ZMod (p ^ m)) = 0 := by
              rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left p hle), heq, sub_self]
            have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
            rw [show p ^ m = p * p ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm1]] at hdvd
            have hdvd2 := Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos hdvd
            rcases hdvd2 with ⟨t, ht⟩
            have hn1 : n1 = n2 + p ^ (m - 1) * t := by omega
            rw [hn1, Nat.add_mul_mod_self_left]
          rcases le_total x2.val x1.val with hle | hle
          · exact hsub_eq x1.val x2.val hle hx_cast
          · exact (hsub_eq x2.val x1.val hle hx_cast.symm).symm
        have hdiv : x1.val / p ^ (m - 1) = x2.val / p ^ (m - 1) := congrArg Fin.val hq_eq
        calc x1.val = p ^ (m - 1) * (x1.val / p ^ (m - 1)) + x1.val % p ^ (m - 1) :=
              (Nat.div_add_mod x1.val (p ^ (m - 1))).symm
          _ = p ^ (m - 1) * (x2.val / p ^ (m - 1)) + x2.val % p ^ (m - 1) := by rw [hdiv, hmod]
          _ = x2.val := Nat.div_add_mod x2.val (p ^ (m - 1))
  have hle := Fintype.card_le_of_injective emb hemb_inj
  rw [Fintype.card_prod, Fintype.card_fin] at hle
  exact le_trans hle (Nat.mul_le_mul_right _ hS_le3)

/-- Helper for Block Lemma 4: the canonical basis equivalence `(ZMod (p^r) × (ZMod (p^r))²) ≃+ (Fin 3 → ZMod (p^r))`. -/
private def rank3SplitEquiv (p r : ℕ) :
    (ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r))) ≃+ (Fin 3 → ZMod (p ^ r)) where
  toFun t := ![t.1, t.1 + t.2.1, t.1 + t.2.2]
  invFun f := (f 0, (f 1 - f 0, f 2 - f 0))
  left_inv t := Prod.ext rfl (Prod.ext (by simp) (by simp))
  right_inv f := by
    funext i
    fin_cases i <;> simp
  map_add' t1 t2 := by
    funext i
    fin_cases i <;> simp [add_assoc, add_left_comm]

/-- Helper for Block Lemma 4: for any `1 ≤ a`, `2 * a < b ≤ r`, the split ring `Fin 3 → ZMod (p ^ r)`
has at least `3 * p ^ a` subrings of index `p ^ (a + b)` with mod-`p` image `⊥` and level `a`! -/
private lemma rank3_split_gt2a_lower {p r a b : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (ha1 : 1 ≤ a) (h2ab : 2 * a < b) (hbr : b ≤ r) :
    let ρ3 : (Fin 3 → ZMod (p ^ r)) →+* (Fin 3 → ZMod p) :=
      Pi.ringHom fun i : Fin 3 =>
        (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ i)
    let LofTS (T : Subring (Fin 3 → ZMod (p ^ r))) : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)) :=
      { carrier := {u | rank3SplitEquiv p r (0, u) ∈ T}
        zero_mem' := by change rank3SplitEquiv p r 0 ∈ T; rw [map_zero]; exact T.zero_mem
        add_mem' := fun {u v} hu hv => by
          have : rank3SplitEquiv p r (0, u + v) = rank3SplitEquiv p r (0, u) + rank3SplitEquiv p r (0, v) := by
            rw [← map_add]; congr 1; exact Prod.ext (by simp) rfl
          change rank3SplitEquiv p r (0, u + v) ∈ T; rw [this]; exact T.add_mem hu hv
        neg_mem' := fun {u} hu => by
          have : rank3SplitEquiv p r (0, -u) = -rank3SplitEquiv p r (0, u) := by
            rw [← map_neg]; congr 1; exact Prod.ext (by simp) rfl
          change rank3SplitEquiv p r (0, -u) ∈ T; rw [this]; exact T.neg_mem hu }
    3 * p ^ a ≤ Fintype.card {T : Subring (Fin 3 → ZMod (p ^ r)) //
      T.toAddSubgroup.index = p ^ (a + b) ∧ T.map ρ3 = ⊥ ∧ hasLevel2 p r a (LofTS T)} := by
  intro ρ3 LofTS
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  set m := b - 2 * a
  have hm1 : 1 ≤ m := by omega
  have hab : a < b := by omega
  have hchart := rank3_chart_bijective (p := p) (r := r) ha1 hab hbr
  -- Build a subring `T_of_L` from any `L ≤ (ZMod (p^r))²` that is closed under coordinatewise product!
  let mkSubring (L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)))
      (hmul : ∀ u v : ZMod (p ^ r) × ZMod (p ^ r), u ∈ L → v ∈ L → (u.1 * v.1, u.2 * v.2) ∈ L) :
      Subring (Fin 3 → ZMod (p ^ r)) :=
    { carrier := {f | ((rank3SplitEquiv p r).symm f).2 ∈ L}
      one_mem' := by
        change ((1 : ZMod (p ^ r)) - 1, (1 : ZMod (p ^ r)) - 1) ∈ L
        rw [sub_self]; exact L.zero_mem
      zero_mem' := by change ((0 : ZMod (p ^ r)) - 0, (0 : ZMod (p ^ r)) - 0) ∈ L; rw [sub_self]; exact L.zero_mem
      add_mem' := fun {f g} hf hg => by
        change ((rank3SplitEquiv p r).symm (f + g)).2 ∈ L
        rw [map_add]; exact L.add_mem hf hg
      neg_mem' := fun {f} hf => by
        change ((rank3SplitEquiv p r).symm (-f)).2 ∈ L
        rw [map_neg]; exact L.neg_mem hf
      mul_mem' := fun {f g} hf hg => by
        change (f 1 * g 1 - f 0 * g 0, f 2 * g 2 - f 0 * g 0) ∈ L
        have hf' : (f 1 - f 0, f 2 - f 0) ∈ L := hf
        have hg' : (g 1 - g 0, g 2 - g 0) ∈ L := hg
        have hsm : ∀ (c : ZMod (p ^ r)) (u : ZMod (p ^ r) × ZMod (p ^ r)), u ∈ L → (c * u.1, c * u.2) ∈ L :=
          fun c u hu => by
            have h := L.nsmul_mem hu c.val
            have heq : c.val • u = (c * u.1, c * u.2) := by
              apply Prod.ext <;> simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
            rwa [← heq]
        have hprod := hmul _ _ hf' hg'
        have hsum := L.add_mem (L.add_mem (hsm (f 0) _ hg') (hsm (g 0) _ hf')) hprod
        have heq : (f 0 * (g 1 - g 0) + g 0 * (f 1 - f 0) + (f 1 - f 0) * (g 1 - g 0),
                    f 0 * (g 2 - g 0) + g 0 * (f 2 - f 0) + (f 2 - f 0) * (g 2 - g 0)) =
                   (f 1 * g 1 - f 0 * g 0, f 2 * g 2 - f 0 * g 0) :=
          Prod.ext (by ring) (by ring)
        rwa [← heq] }
  have hLof_mk : ∀ (L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r))) (hmul),
      LofTS (mkSubring L hmul) = L := by
    intro L hmul; ext u
    change ((rank3SplitEquiv p r).symm (rank3SplitEquiv p r (0, u))).2 ∈ L ↔ u ∈ L
    rw [(rank3SplitEquiv p r).symm_apply_apply]
  have hidx_mk : ∀ (L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r))) (hmul),
      (mkSubring L hmul).toAddSubgroup.index = L.index := by
    intro L hmul
    have hcomap : (mkSubring L hmul).toAddSubgroup.comap (rank3SplitEquiv p r).toAddMonoidHom =
        (⊤ : AddSubgroup (ZMod (p ^ r))).prod L := by
      ext ⟨c, u⟩
      change ((rank3SplitEquiv p r).symm (rank3SplitEquiv p r (c, u))).2 ∈ L ↔ c ∈ (⊤ : AddSubgroup _) ∧ u ∈ L
      rw [(rank3SplitEquiv p r).symm_apply_apply]
      simp
    have h1 : (mkSubring L hmul).toAddSubgroup.index = ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L).index := by
      rw [← hcomap]; exact (AddSubgroup.index_comap_of_surjective _ (rank3SplitEquiv p r).surjective).symm
    rw [h1]
    have hmul1 := AddSubgroup.index_mul_card ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L)
    have hmul2 := AddSubgroup.index_mul_card L
    have hcard_top : Fintype.card (ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r))) =
        Fintype.card (ZMod (p ^ r)) * Fintype.card (ZMod (p ^ r) × ZMod (p ^ r)) := Fintype.card_prod _ _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul1 hmul2
    rw [hcard_top] at hmul1
    have hcardP : Fintype.card ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L) =
        Fintype.card (ZMod (p ^ r)) * Fintype.card L := by
      let eP : ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L) ≃ ZMod (p ^ r) × L :=
        { toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
          invFun := fun xy => ⟨(xy.1, xy.2.1), ⟨trivial, xy.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eP, Fintype.card_prod]
    rw [hcardP, ← hmul2] at hmul1
    have hpos : 0 < Fintype.card (ZMod (p ^ r)) * Fintype.card L :=
      mul_pos (by rw [ZMod.card]; exact pow_pos (Fact.out : p.Prime).pos r)
        (Fintype.card_pos_iff.mpr ⟨⟨0, L.zero_mem⟩⟩)
    have hmul' : ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L).index *
        (Fintype.card (ZMod (p ^ r)) * Fintype.card L) =
        L.index * (Fintype.card (ZMod (p ^ r)) * Fintype.card L) := by
      calc _ = Fintype.card (ZMod (p ^ r)) * (L.index * Fintype.card L) := hmul1
        _ = L.index * (Fintype.card (ZMod (p ^ r)) * Fintype.card L) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul'
  have hmap_mk : ∀ (L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r))) (hmul),
      (∀ u ∈ L, (p : ZMod (p ^ r)) ∣ u.1 ∧ (p : ZMod (p ^ r)) ∣ u.2) →
      (mkSubring L hmul).map ρ3 = ⊥ := by
    intro L hmul hLp
    apply le_antisymm _ bot_le
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨h1, h2⟩ := hLp _ hf
    have hcast0 : ∀ x : ZMod (p ^ r), (p : ZMod (p ^ r)) ∣ x →
        ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) x = 0 := by
      rintro x ⟨t, rfl⟩; rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hρ1 : ρ3 f 1 = ρ3 f 0 := by
      change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (f 1) =
        ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (f 0)
      have h0 := hcast0 (f 1 - f 0) h1
      rw [map_sub, sub_eq_zero] at h0; exact h0
    have hρ2 : ρ3 f 2 = ρ3 f 0 := by
      change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (f 2) =
        ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (f 0)
      have h0 := hcast0 (f 2 - f 0) h2
      rw [map_sub, sub_eq_zero] at h0; exact h0
    have hconst : ρ3 f = ((ρ3 f 0).val : (Fin 3 → ZMod p)) := by
      funext i
      fin_cases i
      · simp [ZMod.natCast_zmod_val]
      · simp [hρ1, ZMod.natCast_zmod_val]
      · simp [hρ2, ZMod.natCast_zmod_val]
    rw [hconst]
    exact natCast_mem (⊥ : Subring (Fin 3 → ZMod p)) _
  -- Define the 3 explicit families `zOf : Fin 3 × Fin (p ^ a) → Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1))`!
  let zOf : Fin 3 × Fin (p ^ a) → Fin (p ^ (b - a)) ⊕ Fin (p ^ (b - a - 1)) := fun ⟨idx, q⟩ =>
    match idx with
    | ⟨0, _⟩ => Sum.inl ⟨q.val * p ^ m, by
        have hlt : q.val * p ^ m < p ^ a * p ^ m :=
          Nat.mul_lt_mul_of_pos_right q.isLt (pow_pos (Fact.out : p.Prime).pos m)
        rwa [← pow_add, show a + m = b - a by omega] at hlt⟩
    | ⟨1, _⟩ => Sum.inl ⟨1 + q.val * p ^ m, by
        have hpm2 : 2 ≤ p ^ m := by
          calc 2 ≤ p := (Fact.out : p.Prime).two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm1
        have hle : q.val + 1 ≤ p ^ a := q.isLt
        have hlt : 1 + q.val * p ^ m < (q.val + 1) * p ^ m := by
          rw [add_mul, one_mul]; omega
        have hle2 : (q.val + 1) * p ^ m ≤ p ^ a * p ^ m := Nat.mul_le_mul_right _ hle
        have hlt2 : 1 + q.val * p ^ m < p ^ a * p ^ m := lt_of_lt_of_le hlt hle2
        rwa [← pow_add, show a + m = b - a by omega] at hlt2⟩
    | ⟨2, _⟩ => Sum.inr ⟨q.val * p ^ (m - 1), by
        have hlt : q.val * p ^ (m - 1) < p ^ a * p ^ (m - 1) :=
          Nat.mul_lt_mul_of_pos_right q.isLt (pow_pos (Fact.out : p.Prime).pos (m - 1))
        rwa [← pow_add, show a + (m - 1) = b - a - 1 by omega] at hlt⟩
  have hzOf_inj : Function.Injective zOf := by
    rintro ⟨⟨i1, hi1⟩, q1⟩ ⟨⟨i2, hi2⟩, q2⟩ h
    have hpm_pos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have hpm2 : 2 ≤ p ^ m := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm1
    have hpm1_pos : 0 < p ^ (m - 1) := pow_pos (Fact.out : p.Prime).pos (m - 1)
    interval_cases i1 <;> interval_cases i2
    · have hval : q1.val * p ^ m = q2.val * p ^ m := congrArg Fin.val (Sum.inl.inj h)
      exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right hpm_pos hval))
    · exfalso
      have hval : q1.val * p ^ m = 1 + q2.val * p ^ m := congrArg Fin.val (Sum.inl.inj h)
      have hmod := congrArg (· % p ^ m) hval
      rw [Nat.mul_mod_left, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < p ^ m)] at hmod
      omega
    · exact absurd h (by simp)
    · exfalso
      have hval : 1 + q1.val * p ^ m = q2.val * p ^ m := congrArg Fin.val (Sum.inl.inj h)
      have hmod := congrArg (· % p ^ m) hval
      rw [Nat.mul_mod_left, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < p ^ m)] at hmod
      omega
    · have hval : 1 + q1.val * p ^ m = 1 + q2.val * p ^ m := congrArg Fin.val (Sum.inl.inj h)
      exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right hpm_pos (Nat.add_left_cancel hval)))
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · have hval : q1.val * p ^ (m - 1) = q2.val * p ^ (m - 1) := congrArg Fin.val (Sum.inr.inj h)
      exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right hpm1_pos hval))
  -- Every `zOf iq` gives a multiplicatively closed subgroup `rank3ChartSubgroup p r a b (zOf iq)`!
  have hclosed : ∀ iq : Fin 3 × Fin (p ^ a),
      ∀ u v : ZMod (p ^ r) × ZMod (p ^ r),
        u ∈ rank3ChartSubgroup p r a b (zOf iq) → v ∈ rank3ChartSubgroup p r a b (zOf iq) →
        (u.1 * v.1, u.2 * v.2) ∈ rank3ChartSubgroup p r a b (zOf iq) := by
    rintro ⟨⟨i, hi⟩, q⟩ u v hu hv
    interval_cases i
    · -- `inl (q * p^m)`: `y^2 - y` is divisible by `p^m`!
      refine ⟨dvd_mul_of_dvd_left hu.1 v.1, ?_⟩
      set y : ZMod (p ^ r) := ((q.val * p ^ m : ℕ) : ZMod (p ^ r))
      have hid : u.2 * v.2 - y * (u.1 * v.1) =
          (u.2 - y * u.1) * v.2 + y * u.1 * (v.2 - y * v.1) + (y * y - y) * (u.1 * v.1) := by ring
      change ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ u.2 * v.2 - y * (u.1 * v.1)
      rw [hid]
      refine dvd_add (dvd_add (dvd_mul_of_dvd_left hu.2 v.2) (dvd_mul_of_dvd_right hv.2 _)) ?_
      have hym : ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ y * y - y := by
        refine ⟨(q.val : ZMod (p ^ r)) * (y - 1), ?_⟩
        have hy' : y = ((p ^ m : ℕ) : ZMod (p ^ r)) * (q.val : ZMod (p ^ r)) := by
          simp only [y, Nat.cast_mul]; ring
        calc y * y - y = y * (y - 1) := by ring
          _ = (((p ^ m : ℕ) : ZMod (p ^ r)) * (q.val : ZMod (p ^ r))) * (y - 1) := by rw [← hy']
          _ = ((p ^ m : ℕ) : ZMod (p ^ r)) * ((q.val : ZMod (p ^ r)) * (y - 1)) := by ring
      have hmul3 := mul_dvd_mul hym (mul_dvd_mul hu.1 hv.1)
      rwa [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add, show m + (a + a) = b by omega] at hmul3
    · -- `inl (1 + q * p^m)`: `y^2 - y = y * (y - 1)` is divisible by `p^m`!
      refine ⟨dvd_mul_of_dvd_left hu.1 v.1, ?_⟩
      set y : ZMod (p ^ r) := ((1 + q.val * p ^ m : ℕ) : ZMod (p ^ r))
      have hid : u.2 * v.2 - y * (u.1 * v.1) =
          (u.2 - y * u.1) * v.2 + y * u.1 * (v.2 - y * v.1) + (y * y - y) * (u.1 * v.1) := by ring
      change ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ u.2 * v.2 - y * (u.1 * v.1)
      rw [hid]
      refine dvd_add (dvd_add (dvd_mul_of_dvd_left hu.2 v.2) (dvd_mul_of_dvd_right hv.2 _)) ?_
      have hym : ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ y * y - y := by
        refine ⟨y * (q.val : ZMod (p ^ r)), ?_⟩
        have hy1 : y - 1 = ((p ^ m : ℕ) : ZMod (p ^ r)) * (q.val : ZMod (p ^ r)) := by
          simp only [y, Nat.cast_add, Nat.cast_one, Nat.cast_mul]; ring
        calc y * y - y = y * (y - 1) := by ring
          _ = y * (((p ^ m : ℕ) : ZMod (p ^ r)) * (q.val : ZMod (p ^ r))) := by rw [hy1]
          _ = ((p ^ m : ℕ) : ZMod (p ^ r)) * (y * (q.val : ZMod (p ^ r))) := by ring
      have hmul3 := mul_dvd_mul hym (mul_dvd_mul hu.1 hv.1)
      rwa [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add, show m + (a + a) = b by omega] at hmul3
    · -- `inr (q * p^(m-1))`: `(p * x)^2 - p * x` is divisible by `p^m`!
      refine ⟨dvd_mul_of_dvd_left hu.1 v.2, ?_⟩
      set px : ZMod (p ^ r) := ((p * (q.val * p ^ (m - 1)) : ℕ) : ZMod (p ^ r))
      have hid : u.1 * v.1 - px * (u.2 * v.2) =
          (u.1 - px * u.2) * v.1 + px * u.2 * (v.1 - px * v.2) + (px * px - px) * (u.2 * v.2) := by ring
      change ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ u.1 * v.1 - px * (u.2 * v.2)
      rw [hid]
      refine dvd_add (dvd_add (dvd_mul_of_dvd_left hu.2 v.1) (dvd_mul_of_dvd_right hv.2 _)) ?_
      have hpxm : ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ px * px - px := by
        refine ⟨(q.val : ZMod (p ^ r)) * (px - 1), ?_⟩
        have hpx' : px = ((p ^ m : ℕ) : ZMod (p ^ r)) * (q.val : ZMod (p ^ r)) := by
          simp only [px]
          rw [show p * (q.val * p ^ (m - 1)) = p ^ m * q.val by
            rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm1, mul_comm], Nat.cast_mul]
        calc px * px - px = px * (px - 1) := by ring
          _ = (((p ^ m : ℕ) : ZMod (p ^ r)) * (q.val : ZMod (p ^ r))) * (px - 1) := by rw [← hpx']
          _ = ((p ^ m : ℕ) : ZMod (p ^ r)) * ((q.val : ZMod (p ^ r)) * (px - 1)) := by ring
      have hmul3 := mul_dvd_mul hpxm (mul_dvd_mul hu.1 hv.1)
      rwa [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add, show m + (a + a) = b by omega] at hmul3
  let emb : Fin 3 × Fin (p ^ a) → {T : Subring (Fin 3 → ZMod (p ^ r)) //
      T.toAddSubgroup.index = p ^ (a + b) ∧ T.map ρ3 = ⊥ ∧ hasLevel2 p r a (LofTS T)} :=
    fun iq => ⟨mkSubring (rank3ChartSubgroup p r a b (zOf iq)) (hclosed iq),
      (hidx_mk _ (hclosed iq)).trans (hchart.1 (zOf iq)).1,
      hmap_mk _ (hclosed iq) (fun u hu => by
        have h1 := ((hchart.1 (zOf iq)).2.1 u hu)
        have hpa : (p : ZMod (p ^ r)) ∣ ((p ^ a : ℕ) : ZMod (p ^ r)) := by
          rw [Nat.cast_pow]; exact dvd_pow_self _ (by omega)
        exact ⟨dvd_trans hpa h1.1, dvd_trans hpa h1.2⟩),
      by rw [hLof_mk _ (hclosed iq)]; exact (hchart.1 (zOf iq)).2⟩
  have hemb_inj : Function.Injective emb := by
    intro iq1 iq2 h
    have hT : mkSubring (rank3ChartSubgroup p r a b (zOf iq1)) (hclosed iq1) =
              mkSubring (rank3ChartSubgroup p r a b (zOf iq2)) (hclosed iq2) := congrArg Subtype.val h
    have hL : rank3ChartSubgroup p r a b (zOf iq1) = rank3ChartSubgroup p r a b (zOf iq2) := by
      rw [← hLof_mk _ (hclosed iq1), ← hLof_mk _ (hclosed iq2), hT]
    exact hzOf_inj (hchart.2.1 hL)
  have hle := Fintype.card_le_of_injective emb hemb_inj
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle

/-- Block Lemma 4 (`(d, k) = (1, 3)`): for any rank-3 free `ZMod (p ^ r)`-algebra `B` (`r ≥ 1`)
whose mod-`p` quotient `E_B` is reduced of dimension 3 over `ZMod p`, the number of subrings of `B`
of index `p ^ s` with mod-`p` image `⊥` is at most the corresponding count in `Fin 3 → ZMod (p ^ r)`. -/
private lemma block_rank3_card {B E_B : Type*} [CommRing B] [CommRing E_B] [Fintype B] [Fintype E_B]
    {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hpr : (p : B) ^ r = 0)
    (hcardB : Fintype.card B = (p ^ r) ^ 3)
    [Algebra (ZMod p) E_B] (hdimE : Module.finrank (ZMod p) E_B = 3) (hred : IsReduced E_B)
    (ρ : B →+* E_B) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : B, ρ x = 0 ↔ (p : B) ∣ x) (s : ℕ) :
    Fintype.card {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = ⊥} ≤
      Fintype.card {T : Subring (Fin 3 → ZMod (p ^ r)) //
        T.toAddSubgroup.index = p ^ s ∧
        T.map (Pi.ringHom fun i : Fin 3 =>
          (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ i)) = ⊥} := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  letI : Algebra (ZMod (p ^ r)) B := (zmodRingHomOfNatCastZero (p ^ r) (by exact_mod_cast hpr)).toAlgebra
  let ρ3 : (Fin 3 → ZMod (p ^ r)) →+* (Fin 3 → ZMod p) :=
    Pi.ringHom fun i : Fin 3 =>
      (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ i)
  -- Step 1: Extend `{1}` to a `ZMod p`-basis `{1, v1, v2}` of `E_B`, lift to `e1, e2 ∈ B`, build `eB`!
  have h1ne : (1 : E_B) ≠ 0 := by
    intro h0
    have : Subsingleton E_B := subsingleton_of_zero_eq_one h0.symm
    have := Module.finrank_zero_of_subsingleton (R := ZMod p) (M := E_B)
    omega
  have hex_v1 : ∃ v1 : E_B, v1 ∉ Submodule.span (ZMod p) {(1 : E_B)} := by
    by_contra hnone; push Not at hnone
    have htop : Submodule.span (ZMod p) {(1 : E_B)} = ⊤ := eq_top_iff.mpr (fun y _ => hnone y)
    have h1 := finrank_span_singleton (K := ZMod p) h1ne
    rw [htop, finrank_top, hdimE] at h1; omega
  obtain ⟨v1, hv1⟩ := hex_v1
  have hdim12 : Module.finrank (ZMod p)
      ↥(Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {v1}) = 2 := by
    have hdisj : Disjoint (Submodule.span (ZMod p) {(1 : E_B)}) (Submodule.span (ZMod p) {v1}) := by
      rw [Submodule.disjoint_def]
      intro y hy1 hy2
      rw [Submodule.mem_span_singleton] at hy1 hy2
      rcases hy1 with ⟨a1, rfl⟩; rcases hy2 with ⟨a2, ha2⟩
      by_cases h2 : a2 = 0
      · subst h2; rw [zero_smul] at ha2; exact ha2.symm
      · exfalso; apply hv1
        rw [Submodule.mem_span_singleton]
        refine ⟨a2⁻¹ * a1, ?_⟩
        calc (a2⁻¹ * a1) • (1 : E_B) = a2⁻¹ • (a1 • (1 : E_B)) := by rw [smul_smul]
          _ = a2⁻¹ • (a2 • v1) := by rw [ha2]
          _ = v1 := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod p) {(1 : E_B)}) (Submodule.span (ZMod p) {v1})
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton h1ne,
      finrank_span_singleton (fun h0 => hv1 (by rw [h0]; exact Submodule.zero_mem _))] at h1
    exact h1
  have hex_v2 : ∃ v2 : E_B, v2 ∉ Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {v1} := by
    by_contra hnone; push Not at hnone
    have htop : Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {v1} = ⊤ :=
      eq_top_iff.mpr (fun y _ => hnone y)
    rw [htop, finrank_top, hdimE] at hdim12; omega
  obtain ⟨v2, hv2⟩ := hex_v2
  have hspan_top : (Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {v1}) ⊔
      Submodule.span (ZMod p) {v2} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdisj : Disjoint (Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {v1})
        (Submodule.span (ZMod p) {v2}) := by
      rw [Submodule.disjoint_def]
      intro y hy1 hy2
      rw [Submodule.mem_span_singleton] at hy2
      rcases hy2 with ⟨a, ha⟩
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_smul] at ha; exact ha.symm
      · exfalso; apply hv2
        have hv2_eq : v2 = a⁻¹ • y := by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
        rw [hv2_eq]; exact Submodule.smul_mem _ _ hy1
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {v1})
      (Submodule.span (ZMod p) {v2})
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hdim12,
      finrank_span_singleton (fun h0 => hv2 (by rw [h0]; exact Submodule.zero_mem _))] at h1
    rw [hdimE]; exact h1
  obtain ⟨e1, he1⟩ := hsurj v1
  obtain ⟨e2, he2⟩ := hsurj v2
  let φ : (ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r))) →+ B :=
    { toFun := fun t => t.1 • (1 : B) + t.2.1 • e1 + t.2.2 • e2
      map_zero' := by simp
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  have hφ_surj : Function.Surjective φ := by
    have htop : φ.range = ⊤ := by
      apply addSubgroup_eq_top_of_mod_p hpr
      intro x
      have hmem : ρ x ∈ (Submodule.span (ZMod p) {(1 : E_B)} ⊔ Submodule.span (ZMod p) {v1}) ⊔
          Submodule.span (ZMod p) {v2} := by rw [hspan_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨_, h12, _, h3, hsum1⟩
      rcases Submodule.mem_sup.mp h12 with ⟨_, h1, _, h2, hsum2⟩
      rcases Submodule.mem_span_singleton.mp h1 with ⟨c, rfl⟩
      rcases Submodule.mem_span_singleton.mp h2 with ⟨a1, rfl⟩
      rcases Submodule.mem_span_singleton.mp h3 with ⟨a2, rfl⟩
      let t : ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r)) :=
        ((c.val : ZMod (p ^ r)), ((a1.val : ZMod (p ^ r)), (a2.val : ZMod (p ^ r))))
      have hρφ : ρ (φ t) = ρ x := by
        have hsm : ∀ (n : ℕ) (u : B), ρ ((n : ZMod (p ^ r)) • u) = (n : ZMod p) • ρ u := fun n u => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast, map_natCast]
        change ρ ((c.val : ZMod (p ^ r)) • (1 : B) + (a1.val : ZMod (p ^ r)) • e1 + (a2.val : ZMod (p ^ r)) • e2) = ρ x
        rw [map_add, map_add, hsm, hsm, hsm, map_one, he1, he2,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum2, hsum1]
      rcases (hker (x - φ t)).mp (by rw [map_sub, hρφ, sub_self]) with ⟨y, hy⟩
      exact ⟨φ t, ⟨t, rfl⟩, y, by rw [← hy]; abel⟩
    intro x
    have hx : x ∈ φ.range := by rw [htop]; trivial
    exact hx
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, hcardB]; ring⟩
  let eB : (ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r))) ≃+ B := AddEquiv.ofBijective φ hφ_bij
  have heB_form : ∀ c x y : ZMod (p ^ r), eB (c, (x, y)) = (c.val : B) + (x.val : B) * e1 + (y.val : B) * e2 := by
    intro c x y
    change c • (1 : B) + x • e1 + y • e2 = _
    conv_lhs => rw [← ZMod.natCast_zmod_val c, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
    simp only [Algebra.smul_def, map_natCast, mul_one]
  -- Step 2: `LofT` for `B` and `LofTS` for `Fin 3 → ZMod (p ^ r)`!
  have hone_B : ∀ (T : Subring B) (c : ZMod (p ^ r)), c • (1 : B) ∈ T := fun T c => by
    rw [← ZMod.natCast_zmod_val c, Algebra.smul_def, map_natCast, mul_one]; exact natCast_mem T c.val
  let LofT (T : Subring B) : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)) :=
    { carrier := {u | eB (0, u) ∈ T}
      zero_mem' := by change eB 0 ∈ T; rw [map_zero]; exact T.zero_mem
      add_mem' := fun {u v} hu hv => by
        have : eB (0, u + v) = eB (0, u) + eB (0, v) := by rw [← map_add]; congr 1; exact Prod.ext (by simp) rfl
        change eB (0, u + v) ∈ T; rw [this]; exact T.add_mem hu hv
      neg_mem' := fun {u} hu => by
        have : eB (0, -u) = -eB (0, u) := by rw [← map_neg]; congr 1; exact Prod.ext (by simp) rfl
        change eB (0, -u) ∈ T; rw [this]; exact T.neg_mem hu }
  have hT_iff : ∀ (T : Subring B) (c : ZMod (p ^ r)) (u : ZMod (p ^ r) × ZMod (p ^ r)),
      eB (c, u) ∈ T ↔ u ∈ LofT T := by
    intro T c u
    have heq : eB (c, u) = c • (1 : B) + eB (0, u) := by
      change c • (1 : B) + u.1 • e1 + u.2 • e2 = c • (1 : B) + ((0 : ZMod (p ^ r)) • (1 : B) + u.1 • e1 + u.2 • e2)
      rw [zero_smul, zero_add, add_assoc]
    rw [heq]
    constructor
    · intro h; simpa [LofT] using T.sub_mem h (hone_B T c)
    · intro h; exact T.add_mem (hone_B T c) h
  have hT_idx : ∀ T : Subring B, T.toAddSubgroup.index = (LofT T).index := by
    intro T
    have hcomap : T.toAddSubgroup.comap eB.toAddMonoidHom =
        (⊤ : AddSubgroup (ZMod (p ^ r))).prod (LofT T) := by
      ext ⟨c, u⟩
      exact (hT_iff T c u).trans (by simp [AddSubgroup.mem_prod])
    have h1 : T.toAddSubgroup.index = ((⊤ : AddSubgroup (ZMod (p ^ r))).prod (LofT T)).index := by
      rw [← hcomap]; exact (AddSubgroup.index_comap_of_surjective _ eB.surjective).symm
    rw [h1]
    have hmul1 := AddSubgroup.index_mul_card ((⊤ : AddSubgroup (ZMod (p ^ r))).prod (LofT T))
    have hmul2 := AddSubgroup.index_mul_card (LofT T)
    have hcard_top : Fintype.card (ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r))) =
        Fintype.card (ZMod (p ^ r)) * Fintype.card (ZMod (p ^ r) × ZMod (p ^ r)) := Fintype.card_prod _ _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul1 hmul2
    rw [hcard_top] at hmul1
    have hcardP : Fintype.card ((⊤ : AddSubgroup (ZMod (p ^ r))).prod (LofT T)) =
        Fintype.card (ZMod (p ^ r)) * Fintype.card (LofT T) := by
      let eP : ((⊤ : AddSubgroup (ZMod (p ^ r))).prod (LofT T)) ≃ ZMod (p ^ r) × LofT T :=
        { toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
          invFun := fun xy => ⟨(xy.1, xy.2.1), ⟨trivial, xy.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eP, Fintype.card_prod]
    rw [hcardP, ← hmul2] at hmul1
    have hpos : 0 < Fintype.card (ZMod (p ^ r)) * Fintype.card (LofT T) :=
      mul_pos (by rw [ZMod.card]; exact pow_pos (Fact.out : p.Prime).pos r)
        (Fintype.card_pos_iff.mpr ⟨⟨0, (LofT T).zero_mem⟩⟩)
    have hmul' : ((⊤ : AddSubgroup (ZMod (p ^ r))).prod (LofT T)).index *
        (Fintype.card (ZMod (p ^ r)) * Fintype.card (LofT T)) =
        (LofT T).index * (Fintype.card (ZMod (p ^ r)) * Fintype.card (LofT T)) := by
      calc _ = Fintype.card (ZMod (p ^ r)) * ((LofT T).index * Fintype.card (LofT T)) := hmul1
        _ = (LofT T).index * (Fintype.card (ZMod (p ^ r)) * Fintype.card (LofT T)) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul'
  have hT_bot_dvd : ∀ T : Subring B, T.map ρ = ⊥ →
      ∀ u ∈ LofT T, (p : ZMod (p ^ r)) ∣ u.1 ∧ (p : ZMod (p ^ r)) ∣ u.2 := by
    intro T hT u hu
    have hmem : ρ (eB (0, u)) ∈ (⊥ : Subring E_B) := by rw [← hT]; exact ⟨eB (0, u), hu, rfl⟩
    rw [Subring.mem_bot] at hmem
    rcases hmem with ⟨k, hk⟩
    have hlin : (u.1.val : ZMod p) • v1 + (u.2.val : ZMod p) • v2 = (k : ZMod p) • (1 : E_B) := by
      have hsm : ∀ (a : ZMod (p ^ r)) (x : B), ρ (a • x) = (a.val : ZMod p) • ρ x := fun a x => by
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast, map_natCast]
      have h1 := hk.symm
      change ρ ((0 : ZMod (p ^ r)) • (1 : B) + u.1 • e1 + u.2 • e2) = (k : E_B) at h1
      rw [zero_smul, zero_add, map_add, hsm, hsm, he1, he2] at h1
      have hk_sm : (k : ZMod p) • (1 : E_B) = (k : E_B) := by rw [Algebra.smul_def, map_intCast, mul_one]
      rw [hk_sm]; exact h1
    have hu2p : (u.2.val : ZMod p) = 0 := by
      by_contra hne
      apply hv2
      have hsub : (u.2.val : ZMod p) • v2 = (k : ZMod p) • (1 : E_B) - (u.1.val : ZMod p) • v1 :=
        eq_sub_of_add_eq' hlin
      have hv2_eq : v2 = (u.2.val : ZMod p)⁻¹ • ((k : ZMod p) • (1 : E_B) - (u.1.val : ZMod p) • v1) := by
        rw [← hsub, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [hv2_eq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
    have hu1p : (u.1.val : ZMod p) = 0 := by
      rw [hu2p, zero_smul, add_zero] at hlin
      by_contra hne
      apply hv1
      rw [Submodule.mem_span_singleton]
      refine ⟨(u.1.val : ZMod p)⁻¹ * (k : ZMod p), ?_⟩
      calc ((u.1.val : ZMod p)⁻¹ * (k : ZMod p)) • (1 : E_B)
          = (u.1.val : ZMod p)⁻¹ • ((k : ZMod p) • (1 : E_B)) := by rw [smul_smul]
        _ = (u.1.val : ZMod p)⁻¹ • ((u.1.val : ZMod p) • v1) := by rw [← hlin]
        _ = v1 := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    have h1_p : (p : ZMod (p ^ r)) = ((p ^ 1 : ℕ) : ZMod (p ^ r)) := by simp
    rw [h1_p, zmod_pow_dvd_iff hr, zmod_pow_dvd_iff hr, pow_one]
    exact ⟨(ZMod.natCast_eq_zero_iff u.1.val p).mp hu1p, (ZMod.natCast_eq_zero_iff u.2.val p).mp hu2p⟩
  let LofTS (T : Subring (Fin 3 → ZMod (p ^ r))) : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)) :=
    { carrier := {u | rank3SplitEquiv p r (0, u) ∈ T}
      zero_mem' := by change rank3SplitEquiv p r 0 ∈ T; rw [map_zero]; exact T.zero_mem
      add_mem' := fun {u v} hu hv => by
        have : rank3SplitEquiv p r (0, u + v) = rank3SplitEquiv p r (0, u) + rank3SplitEquiv p r (0, v) := by
          rw [← map_add]; congr 1; exact Prod.ext (by simp) rfl
        change rank3SplitEquiv p r (0, u + v) ∈ T; rw [this]; exact T.add_mem hu hv
      neg_mem' := fun {u} hu => by
        have : rank3SplitEquiv p r (0, -u) = -rank3SplitEquiv p r (0, u) := by
          rw [← map_neg]; congr 1; exact Prod.ext (by simp) rfl
        change rank3SplitEquiv p r (0, -u) ∈ T; rw [this]; exact T.neg_mem hu }
  -- Step 3: Every `L ≤ p • ⊤` has a unique level `a : Fin r` (`hasLevel2 p r (a.val + 1) L`)!
  have hex_uniq_level : ∀ L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r)),
      (∀ u ∈ L, (p : ZMod (p ^ r)) ∣ u.1 ∧ (p : ZMod (p ^ r)) ∣ u.2) →
      ∃! a : Fin r, hasLevel2 p r (a.val + 1) L := by
    intro L hLp
    -- Define `P k := k < r ∧ ¬ (L ≤ p^(k+1) • ⊤)` or find max `a ∈ {1, ..., r}` with `L ≤ p^a • ⊤`!
    have hex_stop : ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧
        (∀ u ∈ L, ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ u.1 ∧ ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ u.2) ∧
        (k < r → ∃ u ∈ L, ¬(((p ^ (k + 1) : ℕ) : ZMod (p ^ r)) ∣ u.1 ∧ ((p ^ (k + 1) : ℕ) : ZMod (p ^ r)) ∣ u.2)) := by
      -- Strong downward induction from `r` or `Nat.find` on `k` where `k = r ∨ ∃ u ∈ L, ¬ p^(k+1) ∣ u`!
      have hex_q : ∃ k : ℕ, 1 ≤ k ∧ (k = r ∨ ∃ u ∈ L, ¬(((p ^ (k + 1) : ℕ) : ZMod (p ^ r)) ∣ u.1 ∧
          ((p ^ (k + 1) : ℕ) : ZMod (p ^ r)) ∣ u.2)) := ⟨r, hr, Or.inl rfl⟩
      let k := Nat.find hex_q
      have hk_spec := Nat.find_spec hex_q
      have hk_le : k ≤ r := Nat.find_min' hex_q ⟨hr, Or.inl rfl⟩
      have hk_dvd : ∀ u ∈ L, ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ u.1 ∧ ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ u.2 := by
        by_cases hk1 : k = 1
        · rw [hk1]; simpa using hLp
        · have hlt : k - 1 < k := by omega
          have hnot := Nat.find_min hex_q hlt
          push Not at hnot
          have h2 := (hnot (by omega)).2
          intro u hu
          have h3 := h2 u hu
          rwa [show k - 1 + 1 = k by omega] at h3
      refine ⟨k, hk_spec.1, hk_le, hk_dvd, fun hlt => ?_⟩
      rcases hk_spec.2 with hEq | hEx
      · omega
      · exact hEx
    obtain ⟨k, hk1, hkr, hdvd, hnot⟩ := hex_stop
    refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · have hk_eq : k - 1 + 1 = k := by omega
      exact ⟨by simpa [hk_eq] using hdvd, by simpa [hk_eq] using hnot⟩
    · intro a ha
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : a.val < k - 1 := hlt
        have ha_lt : a.val + 1 < r := by omega
        obtain ⟨u, huL, hunot⟩ := ha.2 ha_lt
        have h1 := hdvd u huL
        have hd : ((p ^ (a.val + 1 + 1) : ℕ) : ZMod (p ^ r)) ∣ ((p ^ k : ℕ) : ZMod (p ^ r)) := by
          refine ⟨((p ^ (k - (a.val + 2)) : ℕ) : ZMod (p ^ r)), ?_⟩
          rw [← Nat.cast_mul, ← pow_add, show a.val + 1 + 1 + (k - (a.val + 2)) = k by omega]
        exact hunot ⟨dvd_trans hd h1.1, dvd_trans hd h1.2⟩
      · have hgt' : k - 1 < a.val := hgt
        have ha_r : a.val < r := a.isLt
        have hk_lt : k < r := by omega
        obtain ⟨u, huL, hunot⟩ := hnot hk_lt
        have h1 := ha.1 u huL
        have hd : ((p ^ (k + 1) : ℕ) : ZMod (p ^ r)) ∣ ((p ^ (a.val + 1) : ℕ) : ZMod (p ^ r)) := by
          refine ⟨((p ^ (a.val + 1 - (k + 1)) : ℕ) : ZMod (p ^ r)), ?_⟩
          rw [← Nat.cast_mul, ← pow_add, show k + 1 + (a.val + 1 - (k + 1)) = a.val + 1 by omega]
        exact hunot ⟨dvd_trans hd h1.1, dvd_trans hd h1.2⟩
  -- Partition LHS and RHS by `a : Fin r`!
  let LHS_a (a : Fin r) := {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = ⊥ ∧
    hasLevel2 p r (a.val + 1) (LofT T)}
  let RHS_a (a : Fin r) := {T : Subring (Fin 3 → ZMod (p ^ r)) // T.toAddSubgroup.index = p ^ s ∧
    T.map ρ3 = ⊥ ∧ hasLevel2 p r (a.val + 1) (LofTS T)}
  have hLHS_part : Fintype.card {T : Subring B // T.toAddSubgroup.index = p ^ s ∧ T.map ρ = ⊥} =
      ∑ a : Fin r, Fintype.card (LHS_a a) := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun T =>
          let a := (hex_uniq_level (LofT T.1) (hT_bot_dvd T.1 T.2.2)).choose
          ⟨a, ⟨T.1, T.2.1, T.2.2, (hex_uniq_level (LofT T.1) (hT_bot_dvd T.1 T.2.2)).choose_spec.1⟩⟩
        invFun := fun p => ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨a, ⟨T, h1, h2, h3⟩⟩ => by
          have ha : (hex_uniq_level (LofT T) (hT_bot_dvd T h2)).choose = a :=
            ((hex_uniq_level (LofT T) (hT_bot_dvd T h2)).choose_spec.2 a h3).symm
          apply Sigma.ext ha
          generalize (hex_uniq_level (LofT T) (hT_bot_dvd T h2)).choose_spec.1 = hch
          cases ha; rfl }
  have hRHS_part : ∑ a : Fin r, Fintype.card (RHS_a a) ≤
      Fintype.card {T : Subring (Fin 3 → ZMod (p ^ r)) // T.toAddSubgroup.index = p ^ s ∧ T.map ρ3 = ⊥} := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun x : Σ a : Fin r, RHS_a a => ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩) ?_
    rintro ⟨a1, ⟨T1, h11, h12, h13⟩⟩ ⟨a2, ⟨T2, h21, h22, h23⟩⟩ h
    have hT : T1 = T2 := congrArg Subtype.val h
    subst hT
    have hLp : ∀ u ∈ LofTS T1, (p : ZMod (p ^ r)) ∣ u.1 ∧ (p : ZMod (p ^ r)) ∣ u.2 := fun u hu => by
      have hpa : (p : ZMod (p ^ r)) ∣ ((p ^ (a1.val + 1) : ℕ) : ZMod (p ^ r)) := by
        rw [Nat.cast_pow]; exact dvd_pow_self _ (Nat.succ_ne_zero _)
      exact ⟨dvd_trans hpa (h13.1 u hu).1, dvd_trans hpa (h13.1 u hu).2⟩
    have ha12 : a1 = a2 :=
      ((hex_uniq_level (LofTS T1) hLp).choose_spec.2 a1 h13).trans
      ((hex_uniq_level (LofTS T1) hLp).choose_spec.2 a2 h23).symm
    subst ha12; rfl
  rw [hLHS_part]
  refine le_trans ?_ hRHS_part
  apply Finset.sum_le_sum
  intro a _
  set a1 := a.val + 1
  have ha1_ge : 1 ≤ a1 := Nat.succ_pos a.val
  have ha1_le : a1 ≤ r := a.isLt
  -- Check whether `2 * a1 ≤ s ∧ s ≤ r + a1`!
  by_cases hs_range : 2 * a1 ≤ s ∧ s ≤ r + a1
  swap
  · have hemp : IsEmpty (LHS_a a) := ⟨fun ⟨T, hidx, _, hlev⟩ => by
      have hb := rank3_level_bounds ha1_ge ha1_le (LofT T) (by rw [← hT_idx]; exact hidx) hlev
      exact hs_range ⟨hb.1, hb.2.1⟩⟩
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  set b := s - a1
  have hab_sum : a1 + b = s := by omega
  have hbr : b ≤ r := by omega
  by_cases h2ab : b ≤ 2 * a1
  · -- Subcase `b ≤ 2 * a1`: EVERY `L` of level `a1` and index `p^s` gives a subring in `Fin 3 → ZMod (p^r)`!
    let embLe : LHS_a a → RHS_a a := fun T =>
      let L := LofT T.1
      have hLidx : L.index = p ^ s := by rw [← hT_idx]; exact T.2.1
      have hbounds := rank3_level_bounds ha1_ge ha1_le L hLidx T.2.2.2
      have hmul : ∀ u v : ZMod (p ^ r) × ZMod (p ^ r), u ∈ L → v ∈ L → (u.1 * v.1, u.2 * v.2) ∈ L := by
        intro u v hu hv
        have hdvd_b : ((p ^ b : ℕ) : ZMod (p ^ r)) ∣ ((p ^ (2 * a1) : ℕ) : ZMod (p ^ r)) := by
          refine ⟨((p ^ (2 * a1 - b) : ℕ) : ZMod (p ^ r)), ?_⟩
          rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le h2ab]
        have h1 : ((p ^ (2 * a1) : ℕ) : ZMod (p ^ r)) ∣ u.1 * v.1 := by
          have := mul_dvd_mul (T.2.2.2.1 u hu).1 (T.2.2.2.1 v hv).1
          rwa [← Nat.cast_mul, ← pow_add, ← two_mul] at this
        have h2 : ((p ^ (2 * a1) : ℕ) : ZMod (p ^ r)) ∣ u.2 * v.2 := by
          have := mul_dvd_mul (T.2.2.2.1 u hu).2 (T.2.2.2.1 v hv).2
          rwa [← Nat.cast_mul, ← pow_add, ← two_mul] at this
        exact hbounds.2.2 _ (dvd_trans hdvd_b h1) (dvd_trans hdvd_b h2)
      let TS : Subring (Fin 3 → ZMod (p ^ r)) :=
        { carrier := {f | ((rank3SplitEquiv p r).symm f).2 ∈ L}
          one_mem' := by change ((1 : ZMod (p ^ r)) - 1, (1 : ZMod (p ^ r)) - 1) ∈ L; rw [sub_self]; exact L.zero_mem
          zero_mem' := by change ((0 : ZMod (p ^ r)) - 0, (0 : ZMod (p ^ r)) - 0) ∈ L; rw [sub_self]; exact L.zero_mem
          add_mem' := fun {f g} hf hg => by
            change ((rank3SplitEquiv p r).symm (f + g)).2 ∈ L; rw [map_add]; exact L.add_mem hf hg
          neg_mem' := fun {f} hf => by
            change ((rank3SplitEquiv p r).symm (-f)).2 ∈ L; rw [map_neg]; exact L.neg_mem hf
          mul_mem' := fun {f g} hf hg => by
            change (f 1 * g 1 - f 0 * g 0, f 2 * g 2 - f 0 * g 0) ∈ L
            have hsm : ∀ (c : ZMod (p ^ r)) (u : ZMod (p ^ r) × ZMod (p ^ r)), u ∈ L → (c * u.1, c * u.2) ∈ L :=
              fun c u hu => by
                have h := L.nsmul_mem hu c.val
                have heq : c.val • u = (c * u.1, c * u.2) := by
                  apply Prod.ext <;> simp [nsmul_eq_mul]
                rwa [← heq]
            have hsum := L.add_mem (L.add_mem (hsm (f 0) _ hg) (hsm (g 0) _ hf)) (hmul _ _ hf hg)
            have heq : (f 0 * (g 1 - g 0) + g 0 * (f 1 - f 0) + (f 1 - f 0) * (g 1 - g 0),
                        f 0 * (g 2 - g 0) + g 0 * (f 2 - f 0) + (f 2 - f 0) * (g 2 - g 0)) =
                       (f 1 * g 1 - f 0 * g 0, f 2 * g 2 - f 0 * g 0) :=
              Prod.ext (by ring) (by ring)
            rwa [← heq] }
      have hLof : LofTS TS = L := by
        ext u; change ((rank3SplitEquiv p r).symm (rank3SplitEquiv p r (0, u))).2 ∈ L ↔ u ∈ L
        rw [(rank3SplitEquiv p r).symm_apply_apply]
      have hTS_idx : TS.toAddSubgroup.index = p ^ s := by
        have hcomap : TS.toAddSubgroup.comap (rank3SplitEquiv p r).toAddMonoidHom =
            (⊤ : AddSubgroup (ZMod (p ^ r))).prod L := by
          ext ⟨c, u⟩
          change ((rank3SplitEquiv p r).symm (rank3SplitEquiv p r (c, u))).2 ∈ L ↔ c ∈ (⊤ : AddSubgroup _) ∧ u ∈ L
          rw [(rank3SplitEquiv p r).symm_apply_apply]; simp
        have h1 : TS.toAddSubgroup.index = ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L).index := by
          rw [← hcomap]; exact (AddSubgroup.index_comap_of_surjective _ (rank3SplitEquiv p r).surjective).symm
        rw [h1]
        have hmul1 := AddSubgroup.index_mul_card ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L)
        have hmul2 := AddSubgroup.index_mul_card L
        have hcard_top : Fintype.card (ZMod (p ^ r) × (ZMod (p ^ r) × ZMod (p ^ r))) =
            Fintype.card (ZMod (p ^ r)) * Fintype.card (ZMod (p ^ r) × ZMod (p ^ r)) := Fintype.card_prod _ _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul1 hmul2
        rw [hcard_top] at hmul1
        have hcardP : Fintype.card ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L) =
            Fintype.card (ZMod (p ^ r)) * Fintype.card L := by
          let eP : ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L) ≃ ZMod (p ^ r) × L :=
            { toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
              invFun := fun xy => ⟨(xy.1, xy.2.1), ⟨trivial, xy.2.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr eP, Fintype.card_prod]
        rw [hcardP, ← hmul2] at hmul1
        have hpos : 0 < Fintype.card (ZMod (p ^ r)) * Fintype.card L :=
          mul_pos (by rw [ZMod.card]; exact pow_pos (Fact.out : p.Prime).pos r)
            (Fintype.card_pos_iff.mpr ⟨⟨0, L.zero_mem⟩⟩)
        have hmul' : ((⊤ : AddSubgroup (ZMod (p ^ r))).prod L).index *
            (Fintype.card (ZMod (p ^ r)) * Fintype.card L) =
            L.index * (Fintype.card (ZMod (p ^ r)) * Fintype.card L) := by
          calc _ = Fintype.card (ZMod (p ^ r)) * (L.index * Fintype.card L) := hmul1
            _ = L.index * (Fintype.card (ZMod (p ^ r)) * Fintype.card L) := by ring
        rw [Nat.eq_of_mul_eq_mul_right hpos hmul', hLidx]
      have hTS_map : TS.map ρ3 = ⊥ := by
        apply le_antisymm _ bot_le
        rintro _ ⟨f, hf, rfl⟩
        obtain ⟨h1, h2⟩ := hT_bot_dvd T.1 T.2.2.1 _ hf
        have hcast0 : ∀ x : ZMod (p ^ r), (p : ZMod (p ^ r)) ∣ x →
            ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) x = 0 := by
          rintro x ⟨t, rfl⟩; rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
        have hρ1 : ρ3 f 1 = ρ3 f 0 := by
          change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (f 1) =
            ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (f 0)
          have h0 := hcast0 (f 1 - f 0) h1; rw [map_sub, sub_eq_zero] at h0; exact h0
        have hρ2 : ρ3 f 2 = ρ3 f 0 := by
          change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (f 2) =
            ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (f 0)
          have h0 := hcast0 (f 2 - f 0) h2; rw [map_sub, sub_eq_zero] at h0; exact h0
        have hconst : ρ3 f = ((ρ3 f 0).val : (Fin 3 → ZMod p)) := by
          funext i; fin_cases i
          · simp
          · simp [hρ1]
          · simp [hρ2]
        rw [hconst]; exact natCast_mem (⊥ : Subring (Fin 3 → ZMod p)) _
      ⟨TS, hTS_idx, hTS_map, by rw [hLof]; exact T.2.2.2⟩
    have hembLe_inj : Function.Injective embLe := by
      intro T1 T2 h
      have hL : LofT T1.1 = LofT T2.1 := by
        have hTS := congrArg Subtype.val h
        have h1 : ∀ u, u ∈ LofT T1.1 ↔ rank3SplitEquiv p r (0, u) ∈ (embLe T1).1 := fun u => by
          change u ∈ LofT T1.1 ↔ ((rank3SplitEquiv p r).symm (rank3SplitEquiv p r (0, u))).2 ∈ LofT T1.1
          rw [(rank3SplitEquiv p r).symm_apply_apply]
        have h2 : ∀ u, u ∈ LofT T2.1 ↔ rank3SplitEquiv p r (0, u) ∈ (embLe T2).1 := fun u => by
          change u ∈ LofT T2.1 ↔ ((rank3SplitEquiv p r).symm (rank3SplitEquiv p r (0, u))).2 ∈ LofT T2.1
          rw [(rank3SplitEquiv p r).symm_apply_apply]
        ext u; rw [h1, h2, hTS]
      apply Subtype.ext; ext x
      have hx : x = eB (eB.symm x) := (eB.apply_symm_apply x).symm
      rw [hx, hT_iff T1.1, hT_iff T2.1, hL]
    exact Fintype.card_le_of_injective embLe hembLe_inj
  · -- Subcase `2 * a1 < b`: `LHS_a a ≤ 3 * p ^ a1 ≤ RHS_a a`!
    have h2ab_lt : 2 * a1 < b := by omega
    have hab_lt : a1 < b := by omega
    have hchart := rank3_chart_bijective (p := p) (r := r) ha1_ge hab_lt hbr
    -- Upper bound `LHS_a a ≤ 3 * p ^ a1` via `rank3_gt2a_upper`!
    have hex_z : ∀ T : LHS_a a, ∃ z : Fin (p ^ (b - a1)) ⊕ Fin (p ^ (b - a1 - 1)),
        rank3ChartSubgroup p r a1 b z = LofT T.1 := fun T =>
      hchart.2.2 (LofT T.1) (by rw [← hT_idx, T.2.1, hab_sum]) T.2.2.2
    let embUp : LHS_a a → {z : Fin (p ^ (b - a1)) ⊕ Fin (p ^ (b - a1 - 1)) //
        ∀ u v : ZMod (p ^ r) × ZMod (p ^ r),
          u ∈ rank3ChartSubgroup p r a1 b z → v ∈ rank3ChartSubgroup p r a1 b z →
          (eB.symm (eB (0, u) * eB (0, v))).2 ∈ rank3ChartSubgroup p r a1 b z} :=
      fun T => ⟨(hex_z T).choose, fun u v hu hv => by
        rw [(hex_z T).choose_spec] at hu hv ⊢
        have hmul : eB (0, u) * eB (0, v) ∈ T.1 := T.1.mul_mem hu hv
        have hrew : eB (eB.symm (eB (0, u) * eB (0, v))) ∈ T.1 := by simpa using hmul
        exact (hT_iff T.1 _ _).mp hrew⟩
    have hembUp_inj : Function.Injective embUp := by
      intro T1 T2 h
      have hz : (hex_z T1).choose = (hex_z T2).choose := congrArg Subtype.val h
      have hL : LofT T1.1 = LofT T2.1 := by
        rw [← (hex_z T1).choose_spec, ← (hex_z T2).choose_spec, hz]
      apply Subtype.ext; ext x
      have hx : x = eB (eB.symm x) := (eB.apply_symm_apply x).symm
      rw [hx, hT_iff T1.1, hT_iff T2.1, hL]
    have hlhs_le : Fintype.card (LHS_a a) ≤ 3 * p ^ a1 :=
      le_trans (Fintype.card_le_of_injective embUp hembUp_inj)
        (rank3_gt2a_upper ha1_ge h2ab_lt hbr hpr hdimE hred ρ hsurj hker e1 e2 eB heB_form)
    have hrhs_ge : 3 * p ^ a1 ≤ Fintype.card (RHS_a a) := by
      have hlow := rank3_split_gt2a_lower (p := p) (r := r) hr ha1_ge h2ab_lt hbr
      rw [hab_sum] at hlow
      exact hlow
    exact le_trans hlhs_le hrhs_ge

/-- Splitting subrings of a finite product `Π j : Fin t, B j` when every subring in the fiber
contains the coordinate idempotents `δ j`. -/
private lemma subring_pi_split_card {t p r : ℕ} [Fact p.Prime]
    {B E_B : Fin t → Type*} [∀ j, CommRing (B j)] [∀ j, CommRing (E_B j)]
    [∀ j, Fintype (B j)] [∀ j, Fintype (E_B j)]
    (ρ : ∀ j, B j →+* E_B j) (A : ∀ j, Subring (E_B j))
    (hidem_mem : ∀ T : Subring (Π j, B j),
      T.map (Pi.ringHom fun j => (ρ j).comp (Pi.evalRingHom B j)) =
        { carrier := {f | ∀ j, f j ∈ A j}
          one_mem' := fun j => (A j).one_mem
          zero_mem' := fun j => (A j).zero_mem
          add_mem' := fun hx hy j => (A j).add_mem (hx j) (hy j)
          neg_mem' := fun hx j => (A j).neg_mem (hx j)
          mul_mem' := fun hx hy j => (A j).mul_mem (hx j) (hy j) } →
      ∀ j : Fin t, (fun i => if i = j then (1 : B i) else 0) ∈ T) :
    let ρ_pi : (Π j, B j) →+* (Π j, E_B j) := Pi.ringHom fun j => (ρ j).comp (Pi.evalRingHom B j)
    let A_pi : Subring (Π j, E_B j) :=
      { carrier := {f | ∀ j, f j ∈ A j}
        one_mem' := fun j => (A j).one_mem
        zero_mem' := fun j => (A j).zero_mem
        add_mem' := fun hx hy j => (A j).add_mem (hx j) (hy j)
        neg_mem' := fun hx j => (A j).neg_mem (hx j)
        mul_mem' := fun hx hy j => (A j).mul_mem (hx j) (hy j) }
    Fintype.card {T : Subring (Π j, B j) // T.toAddSubgroup.index = p ^ r ∧ T.map ρ_pi = A_pi} =
      ∑ s : {s : Fin t → Fin (r + 1) // ∑ j : Fin t, (s j).val = r},
        ∏ j : Fin t, Fintype.card {Tj : Subring (B j) // Tj.toAddSubgroup.index = p ^ (s.1 j).val ∧ Tj.map (ρ j) = A j} := by
  intro ρ_pi A_pi
  let mkPi (Tj : ∀ j, Subring (B j)) : Subring (Π j, B j) :=
    { carrier := {f | ∀ j, f j ∈ Tj j}
      one_mem' := fun j => (Tj j).one_mem
      zero_mem' := fun j => (Tj j).zero_mem
      add_mem' := fun hx hy j => (Tj j).add_mem (hx j) (hy j)
      neg_mem' := fun hx j => (Tj j).neg_mem (hx j)
      mul_mem' := fun hx hy j => (Tj j).mul_mem (hx j) (hy j) }
  have hmkPi_idx : ∀ Tj : ∀ j, Subring (B j),
      (mkPi Tj).toAddSubgroup.index = ∏ j : Fin t, (Tj j).toAddSubgroup.index := by
    intro Tj
    have h1 := AddSubgroup.index_mul_card (mkPi Tj).toAddSubgroup
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi] at h1
    have hcardT : Fintype.card (mkPi Tj).toAddSubgroup = ∏ j : Fin t, Fintype.card (Tj j).toAddSubgroup := by
      let eT : (mkPi Tj).toAddSubgroup ≃ Π j : Fin t, (Tj j).toAddSubgroup :=
        { toFun := fun f j => ⟨f.1 j, f.2 j⟩
          invFun := fun g => ⟨fun j => (g j).1, fun j => (g j).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eT, Fintype.card_pi]
    have hprod : ∏ j : Fin t, Fintype.card (B j) =
        (∏ j : Fin t, (Tj j).toAddSubgroup.index) * (∏ j : Fin t, Fintype.card (Tj j).toAddSubgroup) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj := AddSubgroup.index_mul_card (Tj j).toAddSubgroup
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hj
      exact hj.symm
    rw [hcardT, hprod] at h1
    have hpos : 0 < ∏ j : Fin t, Fintype.card (Tj j).toAddSubgroup :=
      Finset.prod_pos fun j _ => Fintype.card_pos_iff.mpr ⟨⟨0, (Tj j).zero_mem⟩⟩
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  have hmkPi_map : ∀ Tj : ∀ j, Subring (B j),
      (∀ j, (Tj j).map (ρ j) = A j) → (mkPi Tj).map ρ_pi = A_pi := by
    intro Tj hmap
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ j
      rw [← hmap j]; exact ⟨x j, hx j, rfl⟩
    · intro hy
      have hex : ∀ j, ∃ xj : B j, xj ∈ Tj j ∧ ρ j xj = y j := fun j =>
        (SetLike.ext_iff.mp (hmap j) (y j)).mpr (hy j)
      exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec.1, funext fun j => (hex j).choose_spec.2⟩
  have hsplit : ∀ T : Subring (Π j, B j), T.map ρ_pi = A_pi →
      T = mkPi (fun j => T.map (Pi.evalRingHom B j)) ∧
      ∀ j, (T.map (Pi.evalRingHom B j)).map (ρ j) = A j := by
    intro T hT
    have hδ := hidem_mem T hT
    have hTeq : T = mkPi (fun j => T.map (Pi.evalRingHom B j)) := by
      ext x
      constructor
      · intro hx j; exact ⟨x, hx, rfl⟩
      · intro hx
        have hxi : ∀ j, ∃ y : Π i, B i, y ∈ T ∧ y j = x j := fun j => hx j
        have hsum : x = ∑ j : Fin t, (fun i => if i = j then (1 : B i) else 0) * (hxi j).choose := by
          funext i
          rw [Finset.sum_apply, Finset.sum_eq_single i]
          · simp [(hxi i).choose_spec.2]
          · intro j _ hji; simp [hji.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hsum]
        exact T.sum_mem fun j _ => T.mul_mem (hδ j) (hxi j).choose_spec.1
    refine ⟨hTeq, fun j => ?_⟩
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (SetLike.ext_iff.mp hT (ρ_pi x)).mp ⟨x, hx, rfl⟩ j
    · intro hy
      let g : Π i, E_B i := fun i => if h : i = j then h ▸ y else 0
      have hg : g ∈ A_pi := fun i => by
        dsimp only [g]; split_ifs with h
        · subst h; exact hy
        · exact (A i).zero_mem
      obtain ⟨x, hxT, hxρ⟩ := (SetLike.ext_iff.mp hT g).mpr hg
      refine ⟨x j, ⟨x, hxT, rfl⟩, ?_⟩
      have hj := congrFun hxρ j
      change ρ j (x j) = g j at hj
      simpa [g] using hj
  -- Bijection between LHS and Sigma over `s` of Pi over `j`!
  have hcard_rhs :
      ∑ s : {s : Fin t → Fin (r + 1) // ∑ j : Fin t, (s j).val = r},
        ∏ j : Fin t, Fintype.card {Tj : Subring (B j) // Tj.toAddSubgroup.index = p ^ (s.1 j).val ∧ Tj.map (ρ j) = A j} =
      Fintype.card (Σ s : {s : Fin t → Fin (r + 1) // ∑ j : Fin t, (s j).val = r},
        Π j : Fin t, {Tj : Subring (B j) // Tj.toAddSubgroup.index = p ^ (s.1 j).val ∧ Tj.map (ρ j) = A j}) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun s _ => (Fintype.card_pi).symm
  rw [hcard_rhs]
  -- For each `T` in LHS, each factor index divides `p ^ r`, hence equals `p ^ (s j)` with `∑ s j = r`!
  have hex_s : ∀ T : {T : Subring (Π j, B j) // T.toAddSubgroup.index = p ^ r ∧ T.map ρ_pi = A_pi},
      ∃ s : {s : Fin t → Fin (r + 1) // ∑ j : Fin t, (s j).val = r},
        ∀ j, (T.1.map (Pi.evalRingHom B j)).toAddSubgroup.index = p ^ (s.1 j).val := by
    intro T
    have hsp := hsplit T.1 T.2.2
    have hprod : ∏ j : Fin t, (T.1.map (Pi.evalRingHom B j)).toAddSubgroup.index = p ^ r := by
      rw [← hmkPi_idx, ← hsp.1]; exact T.2.1
    have hpow_j : ∀ j : Fin t, ∃ k : Fin (r + 1),
        (T.1.map (Pi.evalRingHom B j)).toAddSubgroup.index = p ^ k.val := by
      intro j
      have hdvd : (T.1.map (Pi.evalRingHom B j)).toAddSubgroup.index ∣ p ^ r := by
        have h1 : (T.1.map (Pi.evalRingHom B j)).toAddSubgroup.index ∣
            ∏ i : Fin t, (T.1.map (Pi.evalRingHom B i)).toAddSubgroup.index :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        rcases h1 with ⟨c, hc⟩
        exact ⟨c, hprod.symm.trans hc⟩
      obtain ⟨k, hkr, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
      exact ⟨⟨k, Nat.lt_succ_of_le hkr⟩, hk⟩
    let s : Fin t → Fin (r + 1) := fun j => (hpow_j j).choose
    have hs_eq : ∀ j, (T.1.map (Pi.evalRingHom B j)).toAddSubgroup.index = p ^ (s j).val :=
      fun j => (hpow_j j).choose_spec
    have hsum : ∑ j : Fin t, (s j).val = r := by
      have h1 : p ^ (∑ j : Fin t, (s j).val) = p ^ r := by
        rw [← Finset.prod_pow_eq_pow_sum, ← hprod]
        exact Finset.prod_congr rfl fun j _ => (hs_eq j).symm
      exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) h1
    exact ⟨⟨s, hsum⟩, hs_eq⟩
  refine Fintype.card_congr
    { toFun := fun T =>
        let s := (hex_s T).choose
        ⟨s, fun j => ⟨T.1.map (Pi.evalRingHom B j), (hex_s T).choose_spec j, (hsplit T.1 T.2.2).2 j⟩⟩
      invFun := fun ⟨s, f⟩ =>
        ⟨mkPi (fun j => (f j).1),
          by rw [hmkPi_idx]; simp only [fun j => (f j).2.1, Finset.prod_pow_eq_pow_sum, s.2],
          hmkPi_map (fun j => (f j).1) (fun j => (f j).2.2)⟩
      left_inv := fun T => Subtype.ext (hsplit T.1 T.2.2).1.symm
      right_inv := fun ⟨s, f⟩ => by
        have hT_map_j : ∀ j, (mkPi (fun i => (f i).1)).map (Pi.evalRingHom B j) = (f j).1 := fun j => by
          ext x
          constructor
          · rintro ⟨g, hg, rfl⟩; exact hg j
          · intro hx
            refine ⟨fun i => if h : i = j then h ▸ x else 0, fun i => ?_, by simp⟩
            dsimp only
            split_ifs with h
            · subst h; exact hx
            · exact (f i).1.zero_mem
        have hs_eq : (hex_s ⟨mkPi (fun j => (f j).1),
            by rw [hmkPi_idx]; simp only [fun j => (f j).2.1, Finset.prod_pow_eq_pow_sum, s.2],
            hmkPi_map (fun j => (f j).1) (fun j => (f j).2.2)⟩).choose = s := by
          apply Subtype.ext; funext j; apply Fin.ext
          have h1 := (hex_s ⟨mkPi (fun j => (f j).1),
            by rw [hmkPi_idx]; simp only [fun j => (f j).2.1, Finset.prod_pow_eq_pow_sum, s.2],
            hmkPi_map (fun j => (f j).1) (fun j => (f j).2.2)⟩).choose_spec j
          rw [hT_map_j j, (f j).2.1] at h1
          exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) h1.symm
        apply Sigma.ext hs_eq
        have hfin : ∀ (s' : {s : Fin t → Fin (r + 1) // ∑ j : Fin t, (s j).val = r}) (hs : s' = s)
            (g : Π j, {Tj : Subring (B j) // Tj.toAddSubgroup.index = p ^ (s'.1 j).val ∧ Tj.map (ρ j) = A j}),
            (∀ j, (g j).1 = (f j).1) → HEq g f := by
          intro s' hs g hg; subst hs; exact heq_of_eq (funext fun j => Subtype.ext (hg j))
        exact hfin _ hs_eq _ hT_map_j }

/-- Helper for `fiber_twoGen_card_le`: transferring subring counts across a commuting square of ring isomorphisms. -/
private lemma subring_fiber_card_congr {R₁ R₂ E₁ E₂ : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing E₁] [CommRing E₂]
    [Fintype R₁] [Fintype R₂] [Fintype E₁] [Fintype E₂]
    (eR : R₁ ≃+* R₂) (eE : E₁ ≃+* E₂)
    (ρ₁ : R₁ →+* E₁) (ρ₂ : R₂ →+* E₂)
    (hcomm : ∀ x : R₁, ρ₂ (eR x) = eE (ρ₁ x))
    (A₁ : Subring E₁) (A₂ : Subring E₂) (hA : A₁.map eE.toRingHom = A₂) (idx : ℕ) :
    Fintype.card {T : Subring R₁ // T.toAddSubgroup.index = idx ∧ T.map ρ₁ = A₁} =
      Fintype.card {T : Subring R₂ // T.toAddSubgroup.index = idx ∧ T.map ρ₂ = A₂} := by
  have hmap_comm : ∀ T : Subring R₁, (T.map eR.toRingHom).map ρ₂ = (T.map ρ₁).map eE.toRingHom := by
    intro T; ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨ρ₁ x, ⟨x, hx, rfl⟩, (hcomm x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨eR x, ⟨x, hx, rfl⟩, hcomm x⟩
  have hmap_symm : ∀ T : Subring R₂, (T.map eR.symm.toRingHom).map ρ₁ = (T.map ρ₂).map eE.symm.toRingHom := by
    intro T; ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨ρ₂ x, ⟨x, hx, rfl⟩, ?_⟩
      apply eE.injective
      change eE (eE.symm (ρ₂ x)) = eE (ρ₁ (eR.symm x))
      rw [eE.apply_symm_apply, ← hcomm, eR.apply_symm_apply]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨eR.symm x, ⟨x, hx, rfl⟩, ?_⟩
      apply eE.injective
      change eE (ρ₁ (eR.symm x)) = eE (eE.symm (ρ₂ x))
      rw [eE.apply_symm_apply, ← hcomm, eR.apply_symm_apply]
  refine Fintype.card_congr
    { toFun := fun T => ⟨T.1.map eR.toRingHom,
        by change (T.1.toAddSubgroup.map (eR.toAddEquiv : R₁ →+ R₂)).index = idx
           rw [AddSubgroup.index_map_equiv]; exact T.2.1,
        by rw [hmap_comm, T.2.2, hA]⟩
      invFun := fun T => ⟨T.1.map eR.symm.toRingHom,
        by change (T.1.toAddSubgroup.map (eR.symm.toAddEquiv : R₂ →+ R₁)).index = idx
           rw [AddSubgroup.index_map_equiv]; exact T.2.1,
        by rw [hmap_symm, T.2.2, ← hA]; ext y; simp⟩
      left_inv := fun T => Subtype.ext (by ext x; simp)
      right_inv := fun T => Subtype.ext (by ext x; simp) }

/-- Complete 2-generated (`codim A ≤ 2`) fiber inequality for any `r ≥ 1` and `A : Subring E`. -/
private lemma fiber_twoGen_card_le {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {R E : Type*} [CommRing R] [CommRing E] [Fintype R] [Fintype E]
    (hpr : (p : R) ^ r = 0)
    [Algebra (ZMod p) E] [IsReduced E]
    (D : ReducedDecomp (p := p) E)
    (hcardR : Fintype.card R = (p ^ r) ^ Fintype.card D.Idx)
    (ρ : R →+* E) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : R, ρ x = 0 ↔ (p : R) ∣ x)
    (A : Subring E)
    (hcodim : ∑ j : Fin (D.subringDecomp A).t, (D.subringDecomp A).d j * ((D.subringDecomp A).k j - 1) ≤ 2) :
    let S := D.subringDecomp A
    let ρ_s : (D.Idx → ZMod (p ^ r)) →+* (D.Idx → ZMod p) :=
      Pi.ringHom fun i : D.Idx =>
        (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ i)
    Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ T.map ρ = A} ≤
      Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) // T.toAddSubgroup.index = p ^ r ∧ T.map ρ_s = S.phiA} := by
  intro S ρ_s
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  letI : Algebra (ZMod (p ^ r)) R := (zmodRingHomOfNatCastZero (p ^ r) (by exact_mod_cast hpr)).toAlgebra
  -- Step 1: Lift the orthogonal idempotents `(S.a j).1` of `A` from `E` to `R`!
  have ha_sq : ∀ j : Fin S.t, (S.a j).1 ^ 2 = (S.a j).1 := fun j => by
    have := congrArg Subtype.val (S.hasq j); simpa [sq] using this
  have ha_orth : ∀ j₁ j₂ : Fin S.t, j₁ ≠ j₂ → (S.a j₁).1 * (S.a j₂).1 = 0 := fun j₁ j₂ h => by
    have := congrArg Subtype.val (S.haorth j₁ j₂ h); simpa using this
  have ha_sum : ∑ j : Fin S.t, (S.a j).1 = 1 := by
    have := congrArg Subtype.val S.hasum; simpa using this
  obtain ⟨eR, heR_ρ, heR_sq, heR_orth, heR_sum⟩ :=
    lift_orth_idempotents hpr ρ hsurj hker (fun j => (S.a j).1) ha_sq ha_orth ha_sum
  letI : ∀ j : Fin S.t, CommRing (Corner R (eR j)) := fun j => cornerCommRing (heR_sq j)
  letI : ∀ j : Fin S.t, CommRing (Corner E (S.a j).1) := fun j => cornerCommRing (ha_sq j)
  letI : ∀ j : Fin S.t, Algebra (ZMod p) (Corner E (S.a j).1) := fun j => cornerAlgebra (R := ZMod p) (ha_sq j)
  let ρ_j (j : Fin S.t) : Corner R (eR j) →+* Corner E (S.a j).1 :=
    { toFun := fun x => ⟨ρ x.1, by rw [← heR_ρ j, ← map_mul, x.2]⟩
      map_one' := Subtype.ext (heR_ρ j)
      map_mul' := fun x y => Subtype.ext (map_mul ρ x.1 y.1)
      map_zero' := Subtype.ext (map_zero ρ)
      map_add' := fun x y => Subtype.ext (map_add ρ x.1 y.1) }
  let A_j (j : Fin S.t) : Subring (Corner E (S.a j).1) :=
    { carrier := {x | x.1 ∈ A}
      one_mem' := (S.a j).2
      zero_mem' := A.zero_mem
      add_mem' := fun hx hy => A.add_mem hx hy
      neg_mem' := fun hx => A.neg_mem hx
      mul_mem' := fun hx hy => A.mul_mem hx hy }
  let eSplitR : R ≃+* Π j : Fin S.t, Corner R (eR j) :=
    { toFun := fun x j => ⟨eR j * x, by rw [← mul_assoc, ← sq, heR_sq j]⟩
      invFun := fun f => ∑ j : Fin S.t, (f j).1
      left_inv := fun x => by change ∑ j, eR j * x = x; rw [← Finset.sum_mul, heR_sum, one_mul]
      right_inv := fun f => by
        funext j; apply Subtype.ext; change eR j * ∑ k, (f k).1 = (f j).1
        rw [Finset.mul_sum, Finset.sum_eq_single j]
        · exact (f j).2
        · intro k _ hkj; rw [← (f k).2, ← mul_assoc, heR_orth j k hkj.symm, zero_mul]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      map_mul' := fun x y => by
        funext j; apply Subtype.ext; change eR j * (x * y) = (eR j * x) * (eR j * y)
        calc eR j * (x * y) = (eR j ^ 2) * (x * y) := by rw [heR_sq j]
          _ = (eR j * x) * (eR j * y) := by ring
      map_add' := fun x y => by funext j; exact Subtype.ext (mul_add _ _ _) }
  let eSplitE : E ≃+* Π j : Fin S.t, Corner E (S.a j).1 :=
    { toFun := fun x j => ⟨(S.a j).1 * x, by rw [← mul_assoc, ← sq, ha_sq j]⟩
      invFun := fun f => ∑ j : Fin S.t, (f j).1
      left_inv := fun x => by change ∑ j, (S.a j).1 * x = x; rw [← Finset.sum_mul, ha_sum, one_mul]
      right_inv := fun f => by
        funext j; apply Subtype.ext; change (S.a j).1 * ∑ k, (f k).1 = (f j).1
        rw [Finset.mul_sum, Finset.sum_eq_single j]
        · exact (f j).2
        · intro k _ hkj; rw [← (f k).2, ← mul_assoc, ha_orth j k hkj.symm, zero_mul]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      map_mul' := fun x y => by
        funext j; apply Subtype.ext; change (S.a j).1 * (x * y) = ((S.a j).1 * x) * ((S.a j).1 * y)
        calc (S.a j).1 * (x * y) = ((S.a j).1 ^ 2) * (x * y) := by rw [ha_sq j]
          _ = ((S.a j).1 * x) * ((S.a j).1 * y) := by ring
      map_add' := fun x y => by funext j; exact Subtype.ext (mul_add _ _ _) }
  -- Step 2: Determine exact cardinalities `Fintype.card (Corner R (eR j)) = (p ^ r) ^ (S.d j * S.k j)`!
  have hsurj_j : ∀ j, Function.Surjective (ρ_j j) := fun j ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨⟨eR j * x, by rw [← mul_assoc, ← sq, heR_sq j]⟩, Subtype.ext ?_⟩
    change ρ (eR j * x) = ρ x; rw [map_mul, heR_ρ j, hy]
  have hker_j : ∀ j (x : Corner R (eR j)), ρ_j j x = 0 ↔ (p : Corner R (eR j)) ∣ x := by
    intro j x
    constructor
    · intro h0
      have hx0 : ρ x.1 = 0 := congrArg Subtype.val h0
      rcases (hker x.1).mp hx0 with ⟨w, hw⟩
      refine ⟨⟨eR j * w, by rw [← mul_assoc, ← sq, heR_sq j]⟩, Subtype.ext ?_⟩
      change x.1 = ((p : R) * eR j) * (eR j * w)
      calc x.1 = eR j * x.1 := x.2.symm
        _ = eR j * ((p : R) * w) := by rw [hw]
        _ = (eR j ^ 2) * ((p : R) * w) := by rw [heR_sq j]
        _ = ((p : R) * eR j) * (eR j * w) := by ring
    · rintro ⟨w, hw⟩
      apply Subtype.ext
      have hx : x.1 = ((p : R) * eR j) * w.1 := congrArg Subtype.val hw
      change ρ x.1 = 0
      exact (hker x.1).mpr ⟨eR j * w.1, by rw [hx]; ring⟩
  have hpr_j : ∀ j, (p : Corner R (eR j)) ^ r = 0 := fun j => by
    apply Subtype.ext
    have hval : ∀ k : ℕ, ((p : Corner R (eR j)) ^ k).1 = (p : R) ^ k * eR j := by
      intro k; induction k with
      | zero => simp; rfl
      | succ k ihk =>
        rw [pow_succ, pow_succ]
        change ((p : Corner R (eR j)) ^ k).1 * ((p : R) * eR j) = _
        rw [ihk]
        calc (p : R) ^ k * eR j * ((p : R) * eR j) = (p : R) ^ k * (p : R) * (eR j ^ 2) := by ring
          _ = (p : R) ^ k * (p : R) * eR j := by rw [heR_sq j]
    rw [hval r, hpr, zero_mul]; rfl
  have hcard_j : ∀ j : Fin S.t, Fintype.card (Corner R (eR j)) = (p ^ r) ^ (S.d j * S.k j) := by
    have hle_j : ∀ j : Fin S.t, Fintype.card (Corner R (eR j)) ≤ (p ^ r) ^ (S.d j * S.k j) := by
      intro j
      letI : Algebra (ZMod (p ^ r)) (Corner R (eR j)) :=
        (zmodRingHomOfNatCastZero (p ^ r) (by exact_mod_cast hpr_j j)).toAlgebra
      let bE := Module.finBasis (ZMod p) (Corner E (S.a j).1)
      let liftB : Fin (Module.finrank (ZMod p) (Corner E (S.a j).1)) → Corner R (eR j) :=
        fun u => (hsurj_j j (bE u)).choose
      let ψ : (Fin (Module.finrank (ZMod p) (Corner E (S.a j).1)) → ZMod (p ^ r)) →+ Corner R (eR j) :=
        { toFun := fun c => ∑ u, c u • liftB u
          map_zero' := by simp
          map_add' := fun c1 c2 => by simp [add_smul, Finset.sum_add_distrib] }
      have hψ_surj : Function.Surjective ψ := by
        have htop : ψ.range = ⊤ := by
          apply addSubgroup_eq_top_of_mod_p (hpr_j j)
          intro x
          let c : Fin (Module.finrank (ZMod p) (Corner E (S.a j).1)) → ZMod (p ^ r) :=
            fun u => ((bE.repr (ρ_j j x) u).val : ZMod (p ^ r))
          have hρψ : ρ_j j (ψ c) = ρ_j j x := by
            have hsm : ∀ (n : ℕ) (w : Corner R (eR j)), ρ_j j ((n : ZMod (p ^ r)) • w) = (n : ZMod p) • ρ_j j w := by
              intro n w
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast, map_natCast]
            change ρ_j j (∑ u, ((bE.repr (ρ_j j x) u).val : ZMod (p ^ r)) • liftB u) = ρ_j j x
            rw [map_sum]
            conv_rhs => rw [← bE.sum_repr (ρ_j j x)]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hsm, (hsurj_j j (bE u)).choose_spec, ZMod.natCast_zmod_val]
          rcases (hker_j j (x - ψ c)).mp (by rw [map_sub, hρψ, sub_self]) with ⟨y, hy⟩
          exact ⟨ψ c, ⟨c, rfl⟩, y, by rw [← hy]; abel⟩
        intro x
        have hx : x ∈ ψ.range := by rw [htop]; trivial
        exact hx
      have hle := Fintype.card_le_of_surjective ψ hψ_surj
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, S.finrank_cornerE j] at hle
      exact hle
    have hsum_dk : ∑ j : Fin S.t, S.d j * S.k j = Fintype.card D.Idx := by
      rw [Fintype.card_congr S.idxEquiv, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.card_sigma]
      simp [S.card_blockClass]
    have hprod_eq : ∏ j : Fin S.t, Fintype.card (Corner R (eR j)) = ∏ j : Fin S.t, (p ^ r) ^ (S.d j * S.k j) := by
      rw [← Fintype.card_pi, ← Fintype.card_congr eSplitR.toEquiv, hcardR, Finset.prod_pow_eq_pow_sum, hsum_dk]
    intro j
    by_contra hne
    have hlt : Fintype.card (Corner R (eR j)) < (p ^ r) ^ (S.d j * S.k j) := lt_of_le_of_ne (hle_j j) hne
    have hprod_lt : ∏ i : Fin S.t, Fintype.card (Corner R (eR i)) < ∏ i : Fin S.t, (p ^ r) ^ (S.d i * S.k i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest_le : ∏ i ∈ Finset.univ.erase j, Fintype.card (Corner R (eR i)) ≤
          ∏ i ∈ Finset.univ.erase j, (p ^ r) ^ (S.d i * S.k i) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hle_j i)
      have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase j, (p ^ r) ^ (S.d i * S.k i) :=
        Finset.prod_pos fun i _ => pow_pos (pow_pos (Fact.out : p.Prime).pos r) _
      calc Fintype.card (Corner R (eR j)) * ∏ i ∈ Finset.univ.erase j, Fintype.card (Corner R (eR i))
          ≤ Fintype.card (Corner R (eR j)) * ∏ i ∈ Finset.univ.erase j, (p ^ r) ^ (S.d i * S.k i) :=
            Nat.mul_le_mul_left _ hrest_le
        _ < (p ^ r) ^ (S.d j * S.k j) * ∏ i ∈ Finset.univ.erase j, (p ^ r) ^ (S.d i * S.k i) :=
            Nat.mul_lt_mul_of_pos_right hlt hrest_pos
    exact absurd hprod_eq (ne_of_lt hprod_lt)
  -- Step 3: Split BOTH LHS and RHS via `subring_pi_split_card`!
  let BlockIdx (j : Fin S.t) := Σ u : Fin (S.d j), S.BlockClass j u
  let ρs_j (j : Fin S.t) : (BlockIdx j → ZMod (p ^ r)) →+* (BlockIdx j → ZMod p) :=
    Pi.ringHom fun x => (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ x)
  let As_j (j : Fin S.t) : Subring (BlockIdx j → ZMod p) :=
    { carrier := {f | ∀ u (c1 c2 : S.BlockClass j u), f ⟨u, c1⟩ = f ⟨u, c2⟩}
      one_mem' := fun _ _ _ => rfl
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun hx hy u c1 c2 => congrArg₂ (· + ·) (hx u c1 c2) (hy u c1 c2)
      neg_mem' := fun hx u c1 c2 => congrArg Neg.neg (hx u c1 c2)
      mul_mem' := fun hx hy u c1 c2 => congrArg₂ (· * ·) (hx u c1 c2) (hy u c1 c2) }
  let eSplitRs : (D.Idx → ZMod (p ^ r)) ≃+* Π j : Fin S.t, (BlockIdx j → ZMod (p ^ r)) :=
    { toFun := fun f j x => f (S.idxEquiv.symm ⟨j, x⟩)
      invFun := fun g i => g (S.idxEquiv i).1 (S.idxEquiv i).2
      left_inv := fun f => by funext i; simp
      right_inv := fun g => by
        funext j x
        change g (S.idxEquiv (S.idxEquiv.symm ⟨j, x⟩)).1 (S.idxEquiv (S.idxEquiv.symm ⟨j, x⟩)).2 = g j x
        rw [S.idxEquiv.apply_symm_apply]
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eSplitEs : (D.Idx → ZMod p) ≃+* Π j : Fin S.t, (BlockIdx j → ZMod p) :=
    { toFun := fun f j x => f (S.idxEquiv.symm ⟨j, x⟩)
      invFun := fun g i => g (S.idxEquiv i).1 (S.idxEquiv i).2
      left_inv := fun f => by funext i; simp
      right_inv := fun g => by
        funext j x
        change g (S.idxEquiv (S.idxEquiv.symm ⟨j, x⟩)).1 (S.idxEquiv (S.idxEquiv.symm ⟨j, x⟩)).2 = g j x
        rw [S.idxEquiv.apply_symm_apply]
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hA_map : A.map eSplitE.toRingHom =
      { carrier := {f | ∀ j, f j ∈ A_j j}
        one_mem' := fun j => (A_j j).one_mem
        zero_mem' := fun j => (A_j j).zero_mem
        add_mem' := fun hx hy j => (A_j j).add_mem (hx j) (hy j)
        neg_mem' := fun hx j => (A_j j).neg_mem (hx j)
        mul_mem' := fun hx hy j => (A_j j).mul_mem (hx j) (hy j) } := by
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩ j; exact A.mul_mem (S.a j).2 hx
    · intro hf
      refine ⟨∑ j, (f j).1, A.sum_mem (fun j _ => hf j), ?_⟩
      exact eSplitE.right_inv f
  have hAs_map : S.phiA.map eSplitEs.toRingHom =
      { carrier := {f | ∀ j, f j ∈ As_j j}
        one_mem' := fun j => (As_j j).one_mem
        zero_mem' := fun j => (As_j j).zero_mem
        add_mem' := fun hx hy j => (As_j j).add_mem (hx j) (hy j)
        neg_mem' := fun hx j => (As_j j).neg_mem (hx j)
        mul_mem' := fun hx hy j => (As_j j).mul_mem (hx j) (hy j) } := by
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩ j u c1 c2
      apply (S.hphiA_def x).mp hx
      rw [S.hrel_def]
      refine ⟨c1.2.1.trans c2.2.1.symm, ?_⟩
      change (c1.1.2.val + S.s c1.1.1) % S.d (S.blockOf c1.1.1) =
        (c2.1.2.val + S.s c2.1.1) % S.d (S.blockOf c1.1.1)
      rw [c1.2.1]
      exact c1.2.2.trans c2.2.2.symm
    · intro hf
      refine ⟨eSplitEs.symm f, ?_, eSplitEs.apply_symm_apply f⟩
      change (fun i => f (S.idxEquiv i).1 (S.idxEquiv i).2) ∈ S.phiA
      rw [S.hphiA_def]
      intro x y hxy
      rcases (S.hrel_def x y).mp hxy with ⟨h1, h2⟩
      change f (S.idxEquiv x).1 (S.idxEquiv x).2 = f (S.idxEquiv y).1 (S.idxEquiv y).2
      set j := S.blockOf x.1
      set u : Fin (S.d j) := ⟨(x.2.val + S.s x.1) % S.d j, Nat.mod_lt _ (S.hd_pos j)⟩
      have hidx_x : S.idxEquiv x = ⟨j, ⟨u, ⟨x, rfl, rfl⟩⟩⟩ :=
        S.idxEquiv.apply_symm_apply ⟨j, ⟨u, ⟨x, rfl, rfl⟩⟩⟩
      have hidx_y : S.idxEquiv y = ⟨j, ⟨u, ⟨y, h1.symm, h2.symm⟩⟩⟩ :=
        S.idxEquiv.apply_symm_apply ⟨j, ⟨u, ⟨y, h1.symm, h2.symm⟩⟩⟩
      rw [hidx_x, hidx_y]
      exact hf j u ⟨x, rfl, rfl⟩ ⟨y, h1.symm, h2.symm⟩
  have hLHS_congr := subring_fiber_card_congr eSplitR eSplitE ρ
    (Pi.ringHom fun j => (ρ_j j).comp (Pi.evalRingHom _ j))
    (fun x => by funext j; apply Subtype.ext; change ρ (eR j * x) = (S.a j).1 * ρ x; rw [map_mul, heR_ρ j])
    A _ hA_map (p ^ r)
  have hRHS_congr := subring_fiber_card_congr eSplitRs eSplitEs ρ_s
    (Pi.ringHom fun j => (ρs_j j).comp (Pi.evalRingHom _ j))
    (fun _ => rfl) S.phiA _ hAs_map (p ^ r)
  rw [hLHS_congr, hRHS_congr]
  have hidem_L : ∀ T : Subring (Π j : Fin S.t, Corner R (eR j)),
      T.map (Pi.ringHom fun j => (ρ_j j).comp (Pi.evalRingHom _ j)) =
        { carrier := {f | ∀ j, f j ∈ A_j j}
          one_mem' := fun j => (A_j j).one_mem
          zero_mem' := fun j => (A_j j).zero_mem
          add_mem' := fun hx hy j => (A_j j).add_mem (hx j) (hy j)
          neg_mem' := fun hx j => (A_j j).neg_mem (hx j)
          mul_mem' := fun hx hy j => (A_j j).mul_mem (hx j) (hy j) } →
      ∀ j : Fin S.t, (fun i => if i = j then (1 : Corner R (eR i)) else 0) ∈ T := by
    intro T hT j
    have hpr_pi : (p : Π i : Fin S.t, Corner R (eR i)) ^ r = 0 := by
      funext i; simp only [Pi.pow_apply, Pi.natCast_apply, Pi.zero_apply]; exact hpr_j i
    have hker_pi : ∀ x : Π i : Fin S.t, Corner R (eR i),
        Pi.ringHom (fun i => (ρ_j i).comp (Pi.evalRingHom _ i)) x = 0 ↔ (p : Π i, Corner R (eR i)) ∣ x := by
      intro x
      constructor
      · intro h0
        have hi : ∀ i, (p : Corner R (eR i)) ∣ x i := fun i => (hker_j i (x i)).mp (congrFun h0 i)
        exact ⟨fun i => (hi i).choose, funext fun i => (hi i).choose_spec⟩
      · rintro ⟨w, hw⟩; funext i; exact (hker_j i (x i)).mpr ⟨w i, congrFun hw i⟩
    let δ : Π i : Fin S.t, Corner R (eR i) := fun i => if i = j then 1 else 0
    have hδ_sq : δ ^ 2 = δ := by
      funext i; rw [Pi.pow_apply]; dsimp only [δ]; split_ifs <;> simp
    let ρ_piL : (Π i : Fin S.t, Corner R (eR i)) →+* (Π i : Fin S.t, Corner E (S.a i).1) :=
      Pi.ringHom fun i => (ρ_j i).comp (Pi.evalRingHom _ i)
    have hδ_mem : ρ_piL δ ∈ T.map ρ_piL := by
      rw [hT]; intro i
      change ρ_j i (if i = j then 1 else 0) ∈ A_j i
      split_ifs
      · rw [map_one]; exact (A_j i).one_mem
      · rw [map_zero]; exact (A_j i).zero_mem
    exact idempotent_mem_of_map_mem hpr_pi ρ_piL hker_pi T hδ_sq hδ_mem
  have hidem_R : ∀ T : Subring (Π j : Fin S.t, (BlockIdx j → ZMod (p ^ r))),
      T.map (Pi.ringHom fun j => (ρs_j j).comp (Pi.evalRingHom _ j)) =
        { carrier := {f | ∀ j, f j ∈ As_j j}
          one_mem' := fun j => (As_j j).one_mem
          zero_mem' := fun j => (As_j j).zero_mem
          add_mem' := fun hx hy j => (As_j j).add_mem (hx j) (hy j)
          neg_mem' := fun hx j => (As_j j).neg_mem (hx j)
          mul_mem' := fun hx hy j => (As_j j).mul_mem (hx j) (hy j) } →
      ∀ j : Fin S.t, (fun i => if i = j then (1 : BlockIdx i → ZMod (p ^ r)) else 0) ∈ T := by
    intro T hT j
    have hpr_pi : (p : Π i : Fin S.t, (BlockIdx i → ZMod (p ^ r))) ^ r = 0 := by
      funext i x; simp only [Pi.pow_apply, Pi.natCast_apply, Pi.zero_apply]
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hker_pi : ∀ x : Π i : Fin S.t, (BlockIdx i → ZMod (p ^ r)),
        Pi.ringHom (fun i => (ρs_j i).comp (Pi.evalRingHom _ i)) x = 0 ↔
          (p : Π i, (BlockIdx i → ZMod (p ^ r))) ∣ x := by
      intro x
      constructor
      · intro h0
        have hi : ∀ i u, (p : ZMod (p ^ r)) ∣ x i u := fun i u => by
          have h1 : ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (x i u) = 0 :=
            congrFun (congrFun h0 i) u
          rw [← ZMod.natCast_zmod_val (x i u), map_natCast] at h1
          have hp_dvd : p ∣ (x i u).val := (ZMod.natCast_eq_zero_iff _ _).mp h1
          have h1_p : (p : ZMod (p ^ r)) = ((p ^ 1 : ℕ) : ZMod (p ^ r)) := by simp
          rw [h1_p, zmod_pow_dvd_iff hr, pow_one]; exact hp_dvd
        exact ⟨fun i u => (hi i u).choose, funext fun i => funext fun u => (hi i u).choose_spec⟩
      · rintro ⟨w, hw⟩; funext i u
        have h1 : x i u = (p : ZMod (p ^ r)) * w i u := congrFun (congrFun hw i) u
        change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (x i u) = 0
        rw [h1, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    let δ : Π i : Fin S.t, (BlockIdx i → ZMod (p ^ r)) := fun i => if i = j then 1 else 0
    have hδ_sq : δ ^ 2 = δ := by
      funext i; rw [Pi.pow_apply]; dsimp only [δ]; split_ifs <;> simp
    let ρ_piR : (Π i : Fin S.t, (BlockIdx i → ZMod (p ^ r))) →+* (Π i : Fin S.t, (BlockIdx i → ZMod p)) :=
      Pi.ringHom fun i => (ρs_j i).comp (Pi.evalRingHom _ i)
    have hδ_mem : ρ_piR δ ∈ T.map ρ_piR := by
      rw [hT]; intro i
      change ρs_j i (if i = j then 1 else 0) ∈ As_j i
      split_ifs
      · rw [map_one]; exact (As_j i).one_mem
      · rw [map_zero]; exact (As_j i).zero_mem
    exact idempotent_mem_of_map_mem hpr_pi ρ_piR hker_pi T hδ_sq hδ_mem
  rw [subring_pi_split_card ρ_j A_j hidem_L, subring_pi_split_card ρs_j As_j hidem_R]
  -- Step 4: Block-by-block comparison!
  apply Finset.sum_le_sum
  intro s _
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j _
  have hterm_le : S.d j * (S.k j - 1) ≤ 2 :=
    le_trans (Finset.single_le_sum (f := fun i => S.d i * (S.k i - 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hcodim
  have hd_pos := S.hd_pos j
  have hk_pos := S.k_pos j
  have hcases : S.k j = 1 ∨ (S.d j = 1 ∧ S.k j = 2) ∨ (S.d j = 2 ∧ S.k j = 2) ∨ (S.d j = 1 ∧ S.k j = 3) := by
    by_cases hk1 : S.k j = 1
    · exact Or.inl hk1
    · have hk2 : 1 ≤ S.k j - 1 := by omega
      have hd_le2 : S.d j ≤ 2 := by nlinarith
      have hkm1_le2 : S.k j - 1 ≤ 2 := by nlinarith
      have hk_le3 : S.k j ≤ 3 := by omega
      interval_cases S.d j <;> interval_cases S.k j <;> omega
  have hdim_Aj : Module.finrank (ZMod p) (subringToZModSubmodule (p := p) (A_j j)) = S.d j := by
    letI : Algebra (ZMod p) A := subringZModAlgebra (p := p) A
    letI : CommRing (Corner A (S.a j)) := cornerCommRing (S.hasq j)
    letI : Algebra (ZMod p) (Corner A (S.a j)) := cornerAlgebra (R := ZMod p) (S.hasq j)
    let eA : subringToZModSubmodule (p := p) (A_j j) ≃ₗ[ZMod p] Corner A (S.a j) :=
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, Subtype.ext x.1.2⟩
        invFun := fun y => ⟨⟨y.1.1, congrArg Subtype.val y.2⟩, y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          apply Subtype.ext; apply Subtype.ext
          change (c • x.1).1 = ((c • (⟨⟨x.1.1, x.2⟩, Subtype.ext x.1.2⟩ : Corner A (S.a j))).1).1
          rw [Algebra.smul_def, Algebra.smul_def]
          conv_lhs => rw [← ZMod.natCast_zmod_val c]
          conv_rhs => rw [← ZMod.natCast_zmod_val c]
          rw [map_natCast, map_natCast]
          change ((c.val : E) * (S.a j).1) * x.1.1 = ((c.val : E) * (S.a j).1) * x.1.1
          rfl }
    rw [eA.finrank_eq, S.hd_eq j]
  have hcard_Bj : Fintype.card (BlockIdx j) = S.d j * S.k j := by
    rw [Fintype.card_sigma]; simp [S.card_blockClass]
  have hsurj_sj : Function.Surjective (ρs_j j) := fun y =>
    ⟨fun x => ((y x).val : ZMod (p ^ r)), funext fun x => by
      change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) ((y x).val : ZMod (p ^ r)) = y x
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hker_sj : ∀ x : BlockIdx j → ZMod (p ^ r), ρs_j j x = 0 ↔ (p : BlockIdx j → ZMod (p ^ r)) ∣ x := by
    intro x
    constructor
    · intro h0
      have hi : ∀ u, (p : ZMod (p ^ r)) ∣ x u := fun u => by
        have h1 : ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (x u) = 0 := congrFun h0 u
        rw [← ZMod.natCast_zmod_val (x u), map_natCast] at h1
        have h1_p : (p : ZMod (p ^ r)) = ((p ^ 1 : ℕ) : ZMod (p ^ r)) := by simp
        rw [h1_p, zmod_pow_dvd_iff hr, pow_one]; exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      exact ⟨fun u => (hi u).choose, funext fun u => (hi u).choose_spec⟩
    · rintro ⟨w, hw⟩; funext u
      change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (x u) = 0
      rw [congrFun hw u, Pi.mul_apply, Pi.natCast_apply, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hpr_sj : (p : BlockIdx j → ZMod (p ^ r)) ^ r = 0 := by
    funext u; simp only [Pi.pow_apply, Pi.natCast_apply, Pi.zero_apply]; rw [← Nat.cast_pow, ZMod.natCast_self]
  rcases hcases with hk1 | ⟨hd1, hk2⟩ | ⟨hd2, hk2⟩ | ⟨hd1, hk3⟩
  · -- Case 1: `S.k j = 1` (`codim = 0`)
    have hAj_top : A_j j = ⊤ := by
      have hsub : subringToZModSubmodule (p := p) (A_j j) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [hdim_Aj, S.finrank_cornerE j, hk1, mul_one]
      ext x; exact (SetLike.ext_iff.mp hsub x).trans (by simp)
    have hAsj_top : As_j j = ⊤ := by
      ext f; simp only [Subring.mem_top, iff_true]
      intro u c1 c2
      have hc1 : Fintype.card (S.BlockClass j u) = 1 := by rw [S.card_blockClass, hk1]
      have hsub := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc1)
      rw [Subsingleton.elim c1 c2]
    rw [hAj_top, hAsj_top, block_codim0_card (hpr_j j) (ρ_j j) (hsurj_j j) (hker_j j),
      block_codim0_card hpr_sj (ρs_j j) hsurj_sj hker_sj]
  · -- Case 2: `S.d j = 1 ∧ S.k j = 2` (`codim = 1`)
    have h1ne_j : (1 : Corner E (S.a j).1) ≠ 0 := fun h => by
      have h0 : (S.a j).1 = 0 := congrArg Subtype.val h
      exact S.hane j (Subtype.ext h0)
    have hAj_bot : A_j j = ⊥ := by
      have hsub : subringToZModSubmodule (p := p) (⊥ : Subring (Corner E (S.a j).1)) =
          subringToZModSubmodule (p := p) (A_j j) := by
        apply Submodule.eq_of_le_of_finrank_eq
        · intro x hx; exact (bot_le : (⊥ : Subring _) ≤ A_j j) hx
        · have hbot_span : subringToZModSubmodule (p := p) (⊥ : Subring (Corner E (S.a j).1)) =
              Submodule.span (ZMod p) {(1 : Corner E (S.a j).1)} := by
            ext x; constructor
            · intro hx; change x ∈ (⊥ : Subring _) at hx; rw [Subring.mem_bot] at hx
              rcases hx with ⟨z, rfl⟩; rw [Submodule.mem_span_singleton]
              exact ⟨(z : ZMod p), by rw [Algebra.smul_def, map_intCast, mul_one]⟩
            · intro hx; rw [Submodule.mem_span_singleton] at hx; rcases hx with ⟨c, rfl⟩
              change c • (1 : Corner E (S.a j).1) ∈ (⊥ : Subring _)
              rw [← ZMod.natCast_zmod_val c, Algebra.smul_def, map_natCast, mul_one]
              exact natCast_mem (⊥ : Subring _) _
          rw [hbot_span, finrank_span_singleton h1ne_j, hdim_Aj, hd1]
      ext x; exact (SetLike.ext_iff.mp hsub x).symm
    have hAsj_bot : As_j j = ⊥ := by
      apply le_antisymm _ bot_le
      intro f hf
      have hne : Nonempty (BlockIdx j) := Fintype.card_pos_iff.mp (by rw [hcard_Bj, hd1, hk2]; omega)
      let x0 := Classical.arbitrary (BlockIdx j)
      haveI : Subsingleton (Fin (S.d j)) := by rw [hd1]; infer_instance
      have hconst : f = ((f x0).val : (BlockIdx j → ZMod p)) := by
        funext x
        have hu : x.1 = x0.1 := Subsingleton.elim x.1 x0.1
        have hfx : f x = f x0 := by
          rcases x with ⟨u1, c1⟩; rcases x0 with ⟨u2, c2⟩
          dsimp only at hu; subst hu; exact hf u1 c1 c2
        simp [hfx]
      rw [hconst]; exact natCast_mem (⊥ : Subring _) _
    rw [hAj_bot, hAsj_bot,
      block_rank2_card hr (hpr_j j) (by rw [hcard_j j, hd1, hk2]) (by rw [S.finrank_cornerE j, hd1, hk2])
        (ρ_j j) (hsurj_j j) (hker_j j),
      block_rank2_card hr hpr_sj (by rw [Fintype.card_fun, ZMod.card, hcard_Bj, hd1, hk2])
        (by rw [Module.finrank_pi_fintype]; simp [hcard_Bj, hd1, hk2]) (ρs_j j) hsurj_sj hker_sj]
  · -- Case 3: `S.d j = 2 ∧ S.k j = 2` (`codim = 2`)
    have hAfld : ∀ x ∈ A_j j, x ≠ 0 → ∃ y ∈ A_j j, x * y = 1 := by
      intro x hx hx0
      have hx_a : S.a j * ⟨x.1, hx⟩ = ⟨x.1, hx⟩ := Subtype.ext x.2
      have hx_ne : (⟨x.1, hx⟩ : A) ≠ 0 := fun h => by
        have h0 : x.1 = 0 := congrArg Subtype.val h
        exact hx0 (Subtype.ext h0)
      obtain ⟨y, hy1, hy2⟩ := S.hafld j ⟨x.1, hx⟩ hx_a hx_ne
      have hy_corner : (S.a j).1 * y.1 = y.1 := congrArg Subtype.val hy1
      have hxy_val : x.1 * y.1 = (S.a j).1 := congrArg Subtype.val hy2
      exact ⟨⟨y.1, hy_corner⟩, y.2, Subtype.ext hxy_val⟩
    have hlhs_le := block_rank4_card hr (hpr_j j) (by rw [hcard_j j, hd2, hk2])
      (by rw [S.finrank_cornerE j, hd2, hk2]) (ρ_j j) (hsurj_j j) (hker_j j)
      (A_j j) (by rw [hdim_Aj, hd2]) hAfld (s.1 j).val
    refine le_trans hlhs_le ?_
    split_ifs with hcond
    · -- Show `1 ≤ RHS` by constructing `T0` as the product over `u : Fin (S.d j)` of index-`p^(s_j/2)` subrings!
      rcases hcond with ⟨hs2, ⟨h, hh⟩, hsr2⟩
      have hh1 : 1 ≤ h := by omega
      have hhr : h ≤ r := by omega
      have hex_u : ∀ u : Fin (S.d j),
          ∃ Tu : Subring (S.BlockClass j u → ZMod (p ^ r)),
            Tu.toAddSubgroup.index = p ^ h ∧
            Tu.map (Pi.ringHom fun c => (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ c)) = ⊥ := by
        intro u
        let ρu : (S.BlockClass j u → ZMod (p ^ r)) →+* (S.BlockClass j u → ZMod p) :=
          Pi.ringHom fun c => (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ c)
        have hpr_u : (p : S.BlockClass j u → ZMod (p ^ r)) ^ r = 0 := by
          funext c; simp only [Pi.pow_apply, Pi.natCast_apply, Pi.zero_apply]; rw [← Nat.cast_pow, ZMod.natCast_self]
        have hsurj_u : Function.Surjective ρu := fun y =>
          ⟨fun c => ((y c).val : ZMod (p ^ r)), funext fun c => by
            change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) ((y c).val : ZMod (p ^ r)) = y c
            rw [map_natCast, ZMod.natCast_zmod_val]⟩
        have hker_u : ∀ x : S.BlockClass j u → ZMod (p ^ r), ρu x = 0 ↔ (p : S.BlockClass j u → ZMod (p ^ r)) ∣ x := by
          intro x; constructor
          · intro h0
            have hc : ∀ c, (p : ZMod (p ^ r)) ∣ x c := fun c => by
              have h1 : ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (x c) = 0 := congrFun h0 c
              rw [← ZMod.natCast_zmod_val (x c), map_natCast] at h1
              have h1_p : (p : ZMod (p ^ r)) = ((p ^ 1 : ℕ) : ZMod (p ^ r)) := by simp
              rw [h1_p, zmod_pow_dvd_iff hr, pow_one]; exact (ZMod.natCast_eq_zero_iff _ _).mp h1
            exact ⟨fun c => (hc c).choose, funext fun c => (hc c).choose_spec⟩
          · rintro ⟨w, hw⟩; funext c
            change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (x c) = 0
            rw [congrFun hw c, Pi.mul_apply, Pi.natCast_apply, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
        have hcard1 := block_rank2_card hr hpr_u
          (by rw [Fintype.card_fun, ZMod.card, S.card_blockClass, hk2])
          (by rw [Module.finrank_pi_fintype]; simp [S.card_blockClass, hk2])
          ρu hsurj_u hker_u h
        rw [if_pos ⟨hh1, hhr⟩] at hcard1
        obtain ⟨⟨Tu, h1, h2⟩⟩ := Fintype.card_pos_iff.mp (by rw [hcard1]; exact Nat.zero_lt_one)
        exact ⟨Tu, h1, h2⟩
      let T0 : Subring (BlockIdx j → ZMod (p ^ r)) :=
        { carrier := {f | ∀ u : Fin (S.d j), (fun c => f ⟨u, c⟩) ∈ (hex_u u).choose}
          one_mem' := fun u => (hex_u u).choose.one_mem
          zero_mem' := fun u => (hex_u u).choose.zero_mem
          add_mem' := fun hx hy u => (hex_u u).choose.add_mem (hx u) (hy u)
          neg_mem' := fun hx u => (hex_u u).choose.neg_mem (hx u)
          mul_mem' := fun hx hy u => (hex_u u).choose.mul_mem (hx u) (hy u) }
      have hT0_idx : T0.toAddSubgroup.index = p ^ (s.1 j).val := by
        have h1 := AddSubgroup.index_mul_card T0.toAddSubgroup
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
        let eT : T0.toAddSubgroup ≃ Π u : Fin (S.d j), (hex_u u).choose.toAddSubgroup :=
          { toFun := fun f u => ⟨fun c => f.1 ⟨u, c⟩, f.2 u⟩
            invFun := fun g => ⟨fun x => (g x.1).1 x.2, fun u => (g u).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eB : (BlockIdx j → ZMod (p ^ r)) ≃ Π u : Fin (S.d j), (S.BlockClass j u → ZMod (p ^ r)) :=
          { toFun := fun f u c => f ⟨u, c⟩
            invFun := fun g x => g x.1 x.2
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr eT, Fintype.card_congr eB, Fintype.card_pi, Fintype.card_pi] at h1
        have hprod : ∏ u : Fin (S.d j), Fintype.card (S.BlockClass j u → ZMod (p ^ r)) =
            p ^ (s.1 j).val * ∏ u : Fin (S.d j), Fintype.card (hex_u u).choose.toAddSubgroup := by
          have hmul_u : ∏ u : Fin (S.d j), Fintype.card (S.BlockClass j u → ZMod (p ^ r)) =
              (∏ u : Fin (S.d j), (hex_u u).choose.toAddSubgroup.index) *
              (∏ u : Fin (S.d j), Fintype.card (hex_u u).choose.toAddSubgroup) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun u _ => ?_
            have hu := AddSubgroup.index_mul_card (hex_u u).choose.toAddSubgroup
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hu
            exact hu.symm
          rw [hmul_u]
          congr 1
          have hpow : ∏ u : Fin (S.d j), (hex_u u).choose.toAddSubgroup.index = ∏ _u : Fin (S.d j), p ^ h :=
            Finset.prod_congr rfl fun u _ => (hex_u u).choose_spec.1
          rw [hpow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hd2, ← pow_mul, show h * 2 = (s.1 j).val by omega]
        rw [hprod] at h1
        have hpos : 0 < ∏ u : Fin (S.d j), Fintype.card (hex_u u).choose.toAddSubgroup :=
          Finset.prod_pos fun u _ => Fintype.card_pos_iff.mpr ⟨⟨0, (hex_u u).choose.zero_mem⟩⟩
        exact Nat.eq_of_mul_eq_mul_right hpos h1
      have hT0_map : T0.map (ρs_j j) = As_j j := by
        ext y
        constructor
        · rintro ⟨f, hf, rfl⟩ u c1 c2
          have hmem : (fun c => ρs_j j f ⟨u, c⟩) ∈ (⊥ : Subring (S.BlockClass j u → ZMod p)) := by
            rw [← (hex_u u).choose_spec.2]
            exact ⟨fun c => f ⟨u, c⟩, hf u, rfl⟩
          rw [Subring.mem_bot] at hmem
          rcases hmem with ⟨k, hk⟩
          have h1 := congrFun hk c1; have h2 := congrFun hk c2
          exact h1.symm.trans h2
        · intro hy
          have hex_f : ∀ u : Fin (S.d j), ∃ fu : S.BlockClass j u → ZMod (p ^ r),
              fu ∈ (hex_u u).choose ∧
              (fun c => ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (fu c)) = (fun c => y ⟨u, c⟩) := by
            intro u
            have hne_u : Nonempty (S.BlockClass j u) := Fintype.card_pos_iff.mp (by rw [S.card_blockClass, hk2]; omega)
            let c0 := Classical.arbitrary (S.BlockClass j u)
            have hbot : (fun c : S.BlockClass j u => y ⟨u, c⟩) ∈ (⊥ : Subring (S.BlockClass j u → ZMod p)) := by
              have hconst : (fun c : S.BlockClass j u => y ⟨u, c⟩) = ((y ⟨u, c0⟩).val : (S.BlockClass j u → ZMod p)) := by
                funext c; simp [hy u c c0]
              rw [hconst]; exact natCast_mem (⊥ : Subring _) _
            rw [← (hex_u u).choose_spec.2] at hbot
            exact hbot
          refine ⟨fun x => (hex_f x.1).choose x.2, fun u => (hex_f u).choose_spec.1, funext fun x => ?_⟩
          exact congrFun (hex_f x.1).choose_spec.2 x.2
      exact Fintype.card_pos_iff.mpr ⟨⟨T0, hT0_idx, hT0_map⟩⟩
    · exact Nat.zero_le _
  · -- Case 4: `S.d j = 1 ∧ S.k j = 3` (`codim = 2`)
    have h1ne_j : (1 : Corner E (S.a j).1) ≠ 0 := fun h => by
      have h0 : (S.a j).1 = 0 := congrArg Subtype.val h
      exact S.hane j (Subtype.ext h0)
    have hAj_bot : A_j j = ⊥ := by
      have hsub : subringToZModSubmodule (p := p) (⊥ : Subring (Corner E (S.a j).1)) =
          subringToZModSubmodule (p := p) (A_j j) := by
        apply Submodule.eq_of_le_of_finrank_eq
        · intro x hx; exact (bot_le : (⊥ : Subring _) ≤ A_j j) hx
        · have hbot_span : subringToZModSubmodule (p := p) (⊥ : Subring (Corner E (S.a j).1)) =
              Submodule.span (ZMod p) {(1 : Corner E (S.a j).1)} := by
            ext x; constructor
            · intro hx; change x ∈ (⊥ : Subring _) at hx; rw [Subring.mem_bot] at hx
              rcases hx with ⟨z, rfl⟩; rw [Submodule.mem_span_singleton]
              exact ⟨(z : ZMod p), by rw [Algebra.smul_def, map_intCast, mul_one]⟩
            · intro hx; rw [Submodule.mem_span_singleton] at hx; rcases hx with ⟨c, rfl⟩
              change c • (1 : Corner E (S.a j).1) ∈ (⊥ : Subring _)
              rw [← ZMod.natCast_zmod_val c, Algebra.smul_def, map_natCast, mul_one]
              exact natCast_mem (⊥ : Subring _) _
          rw [hbot_span, finrank_span_singleton h1ne_j, hdim_Aj, hd1]
      ext x; exact (SetLike.ext_iff.mp hsub x).symm
    have hAsj_bot : As_j j = ⊥ := by
      apply le_antisymm _ bot_le
      intro f hf
      have hne : Nonempty (BlockIdx j) := Fintype.card_pos_iff.mp (by rw [hcard_Bj, hd1, hk3]; omega)
      let x0 := Classical.arbitrary (BlockIdx j)
      haveI : Subsingleton (Fin (S.d j)) := by rw [hd1]; infer_instance
      have hconst : f = ((f x0).val : (BlockIdx j → ZMod p)) := by
        funext x
        have hu : x.1 = x0.1 := Subsingleton.elim x.1 x0.1
        have hfx : f x = f x0 := by
          rcases x with ⟨u1, c1⟩; rcases x0 with ⟨u2, c2⟩
          dsimp only at hu; subst hu; exact hf u1 c1 c2
        simp [hfx]
      rw [hconst]; exact natCast_mem (⊥ : Subring _) _
    have hred_j : IsReduced (Corner E (S.a j).1) := ⟨fun x ⟨n, hn⟩ => by
      apply Subtype.ext
      cases n with
      | zero =>
        have he0 : (S.a j).1 = 0 := congrArg Subtype.val hn
        exact (S.hane j (Subtype.ext he0)).elim
      | succ n =>
        have hpow : ∀ k : ℕ, 0 < k → (x ^ k).1 = x.1 ^ k := by
          intro k hk; induction k with
          | zero => omega
          | succ k ihk =>
            cases k with
            | zero => rw [pow_one, pow_one]
            | succ k =>
              rw [pow_succ x (k + 1), pow_succ x.1 (k + 1)]
              exact congrArg (· * x.1) (ihk (Nat.succ_pos k))
        have h1 : x.1 ^ (n + 1) = 0 := by rw [← hpow (n + 1) (Nat.succ_pos n), hn]; rfl
        exact IsReduced.eq_zero x.1 ⟨n + 1, h1⟩⟩
    rw [hAj_bot, hAsj_bot]
    have hlhs_le := block_rank3_card hr (hpr_j j) (by rw [hcard_j j, hd1, hk3])
      (by rw [S.finrank_cornerE j, hd1, hk3]) hred_j (ρ_j j) (hsurj_j j) (hker_j j) (s.1 j).val
    let e3 : BlockIdx j ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [hcard_Bj, hd1, hk3])
    let eR3 : (BlockIdx j → ZMod (p ^ r)) ≃+* (Fin 3 → ZMod (p ^ r)) :=
      { toFun := fun f i => f (e3.symm i)
        invFun := fun g x => g (e3 x)
        left_inv := fun f => by funext x; simp
        right_inv := fun g => by funext i; simp
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    let eE3 : (BlockIdx j → ZMod p) ≃+* (Fin 3 → ZMod p) :=
      { toFun := fun f i => f (e3.symm i)
        invFun := fun g x => g (e3 x)
        left_inv := fun f => by funext x; simp
        right_inv := fun g => by funext i; simp
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    have hbot_map : (⊥ : Subring (BlockIdx j → ZMod p)).map eE3.toRingHom = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x, hx, rfl⟩
      change x ∈ (⊥ : Subring (BlockIdx j → ZMod p)) at hx
      rw [Subring.mem_bot] at hx; rcases hx with ⟨z, rfl⟩
      rw [map_intCast]; exact intCast_mem (⊥ : Subring _) z
    let ρ3 : (Fin 3 → ZMod (p ^ r)) →+* (Fin 3 → ZMod p) :=
      Pi.ringHom fun i : Fin 3 =>
        (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ i)
    rw [subring_fiber_card_congr eR3 eE3 (ρs_j j) ρ3 (fun _ => rfl) ⊥ ⊥ hbot_map (p ^ (s.1 j).val)]
    exact hlhs_le

end TwoGenBlocks

section MainAssembly

/-- Main finite-ring comparison for `r ≥ 1`: combining `fiber_twoGen_card_le` (`codim ≤ 2`)
and `fiber_p2_card_le` (`codim ≥ 3`). -/
private lemma main_finite_card_le {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {R R₂ E : Type} [CommRing R] [CommRing R₂] [CommRing E]
    [Fintype R] [Fintype R₂] [Fintype E]
    (hpr : (p : R) ^ r = 0)
    [Algebra (ZMod p) E] [IsReduced E]
    (D : ReducedDecomp (p := p) E)
    (hcardR : Fintype.card R = (p ^ r) ^ Fintype.card D.Idx)
    (ρ : R →+* E) (hsurj : Function.Surjective ρ)
    (hker : ∀ x : R, ρ x = 0 ↔ (p : R) ∣ x)
    (hr2_data : 2 ≤ r →
      Fintype.card R₂ = (p ^ 2) ^ Fintype.card D.Idx ∧
      (p : R₂) ^ 2 = 0 ∧
      ∃ (π₂ : R →+* R₂) (ρ₂ : R₂ →+* E),
        Function.Surjective π₂ ∧
        (∀ x : R, π₂ x = 0 ↔ ∃ y : R, x = p ^ 2 • y) ∧
        ρ₂.comp π₂ = ρ ∧
        Function.Surjective ρ₂ ∧
        (∀ x : R₂, ρ₂ x = 0 ↔ (p : R₂) ∣ x)) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
    Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T} ≤
      Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T} := by
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  let ρ_s : (D.Idx → ZMod (p ^ r)) →+* (D.Idx → ZMod p) :=
    Pi.ringHom fun i => (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)).comp (Pi.evalRingHom _ i)
  have hρs_surj : Function.Surjective ρ_s := fun y =>
    ⟨fun i => ((y i).val : ZMod (p ^ r)), funext fun i => by
      change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) ((y i).val : ZMod (p ^ r)) = y i
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hρs_ker : ∀ x : D.Idx → ZMod (p ^ r), ρ_s x = 0 ↔ (p : D.Idx → ZMod (p ^ r)) ∣ x := by
    intro x; constructor
    · intro h0
      have hi : ∀ i, (p : ZMod (p ^ r)) ∣ x i := fun i => by
        have h1 : ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (x i) = 0 := congrFun h0 i
        rw [← ZMod.natCast_zmod_val (x i), map_natCast] at h1
        have h1_p : (p : ZMod (p ^ r)) = ((p ^ 1 : ℕ) : ZMod (p ^ r)) := by simp
        rw [h1_p, zmod_pow_dvd_iff hr, pow_one]; exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      exact ⟨fun i => (hi i).choose, funext fun i => (hi i).choose_spec⟩
    · rintro ⟨w, hw⟩; funext i
      change ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) (x i) = 0
      rw [congrFun hw i, Pi.mul_apply, Pi.natCast_apply, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hprs : (p : D.Idx → ZMod (p ^ r)) ^ r = 0 := by
    funext i; simp only [Pi.pow_apply, Pi.natCast_apply, Pi.zero_apply]; rw [← Nat.cast_pow, ZMod.natCast_self]
  -- Partition LHS by `A = T.map ρ` and RHS by `A' = T.map ρ_s`!
  have hLHS : Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T} =
      ∑ A : Subring E, Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ = A} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun T => ⟨T.1.map ρ, ⟨T.1, T.2.1, T.2.2, rfl⟩⟩
        invFun := fun x => ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨A, ⟨T, h1, h2, h3⟩⟩ => by cases h3; rfl }
  have hRHS : Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T} =
      ∑ A' : Subring (D.Idx → ZMod p),
        Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ_s = A'} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun T => ⟨T.1.map ρ_s, ⟨T.1, T.2.1, T.2.2, rfl⟩⟩
        invFun := fun x => ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨A', ⟨T, h1, h2, h3⟩⟩ => by cases h3; rfl }
  rw [hLHS, hRHS]
  have hsum_inj : ∑ A : Subring E,
      Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) //
        T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ_s = (D.subringDecomp A).phiA} ≤
      ∑ A' : Subring (D.Idx → ZMod p),
        Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) //
          T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ_s = A'} := by
    rw [← Finset.sum_image (f := fun A' => Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) //
        T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ_s = A'})
      (g := fun A : Subring E => (D.subringDecomp A).phiA) (fun _ _ _ _ h => D.phiA_injective h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  refine le_trans ?_ hsum_inj
  apply Finset.sum_le_sum
  intro A _
  set S := D.subringDecomp A
  have hdimE : Module.finrank (ZMod p) E = Fintype.card D.Idx := by
    rw [← D.sum_f_eq_finrank, Fintype.card_sigma]; simp
  have hdimEs : Module.finrank (ZMod p) (D.Idx → ZMod p) = Fintype.card D.Idx := by
    rw [Module.finrank_pi_fintype]; simp
  have hsum_dk : ∑ j : Fin S.t, S.d j * S.k j = Fintype.card D.Idx := by
    rw [Fintype.card_congr S.idxEquiv, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.card_sigma]; simp [S.card_blockClass]
  have hcodim_eq : Fintype.card D.Idx - ∑ j : Fin S.t, S.d j = ∑ j : Fin S.t, S.d j * (S.k j - 1) := by
    have h1 : ∑ j : Fin S.t, S.d j + ∑ j : Fin S.t, S.d j * (S.k j - 1) = Fintype.card D.Idx := by
      rw [← Finset.sum_add_distrib, ← hsum_dk]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hk1 := S.k_pos j
      have : S.d j + S.d j * (S.k j - 1) = S.d j * (1 + (S.k j - 1)) := by ring
      rw [this, Nat.add_sub_of_le hk1]
    omega
  have hcodimL : Module.finrank (ZMod p) E - Module.finrank (ZMod p) (subringToZModSubmodule (p := p) A) =
      ∑ j : Fin S.t, S.d j * (S.k j - 1) := by rw [hdimE, S.finrank_A_eq, hcodim_eq]
  have hcodimR : Module.finrank (ZMod p) (D.Idx → ZMod p) -
      Module.finrank (ZMod p) (subringToZModSubmodule (p := p) S.phiA) =
      ∑ j : Fin S.t, S.d j * (S.k j - 1) := by rw [hdimEs, S.finrank_phiA_eq, hcodim_eq]
  by_cases hcod : ∑ j : Fin S.t, S.d j * (S.k j - 1) ≤ 2
  · -- Case `codim ≤ 2`: `H1Prop` holds automatically on both fibers!
    have hL_drop : Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ = A} =
        Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ T.map ρ = A} :=
      Fintype.card_congr
        { toFun := fun T => ⟨T.1, T.2.1, T.2.2.2⟩
          invFun := fun T => ⟨T.1, T.2.1, Or.inr ((twoGen_iff_codim_le_two hpr ρ hsurj hker T.1).mpr
            (by rw [T.2.2, hcodimL]; exact hcod)), T.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hR_drop : Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) //
          T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ_s = S.phiA} =
        Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) // T.toAddSubgroup.index = p ^ r ∧ T.map ρ_s = S.phiA} :=
      Fintype.card_congr
        { toFun := fun T => ⟨T.1, T.2.1, T.2.2.2⟩
          invFun := fun T => ⟨T.1, T.2.1, Or.inr ((twoGen_iff_codim_le_two hprs ρ_s hρs_surj hρs_ker T.1).mpr
            (by rw [T.2.2, hcodimR]; exact hcod)), T.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hL_drop, hR_drop]
    exact fiber_twoGen_card_le hr hpr D hcardR ρ hsurj hker A hcod
  · -- Case `codim ≥ 3`: `H1Prop p T ↔ ∀ x, p^2 • x ∈ T`!
    have hL_p2 : Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ = A} =
        Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ T.map ρ = A ∧ ∀ x : R, p ^ 2 • x ∈ T} :=
      Fintype.card_congr
        { toFun := fun T => ⟨T.1, T.2.1, T.2.2.2, T.2.2.1.elim id fun h2g =>
            absurd ((twoGen_iff_codim_le_two hpr ρ hsurj hker T.1).mp h2g) (by rw [T.2.2.2, hcodimL]; exact hcod)⟩
          invFun := fun T => ⟨T.1, T.2.1, Or.inl T.2.2.2, T.2.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hR_p2 : Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) //
          T.toAddSubgroup.index = p ^ r ∧ H1Prop p T ∧ T.map ρ_s = S.phiA} =
        Fintype.card {T : Subring (D.Idx → ZMod (p ^ r)) //
          T.toAddSubgroup.index = p ^ r ∧ T.map ρ_s = S.phiA ∧ ∀ x : D.Idx → ZMod (p ^ r), p ^ 2 • x ∈ T} :=
      Fintype.card_congr
        { toFun := fun T => ⟨T.1, T.2.1, T.2.2.2, T.2.2.1.elim id fun h2g =>
            absurd ((twoGen_iff_codim_le_two hprs ρ_s hρs_surj hρs_ker T.1).mp h2g) (by rw [T.2.2.2, hcodimR]; exact hcod)⟩
          invFun := fun T => ⟨T.1, T.2.1, Or.inl T.2.2.2, T.2.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hL_p2, hR_p2]
    by_cases hr2 : 2 ≤ r
    · obtain ⟨hcardR₂, hp2, π₂, ρ₂, hπ₂_surj, hπ₂_ker, hρ_comp, hρ₂_surj, hρ₂_ker⟩ := hr2_data hr2
      exact fiber_p2_card_le D hr2 hcardR₂ hp2 π₂ hπ₂_surj hπ₂_ker ρ ρ₂ hρ_comp hρ₂_surj hρ₂_ker A
    · -- `r = 1`: LHS is empty since `|E / A| = p ^ (codim A) ≥ p ^ 3 > p ^ 1 = |R / T|`!
      have hr1 : r = 1 := by omega
      have hemp : IsEmpty {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ T.map ρ = A ∧ ∀ x : R, p ^ 2 • x ∈ T} := by
        refine ⟨fun ⟨T, hidx, hmap, _⟩ => ?_⟩
        -- Surjection `R ⧸ T.toAddSubgroup → E ⧸ A.toAddSubgroup`!
        let q : (R ⧸ T.toAddSubgroup) → (E ⧸ A.toAddSubgroup) :=
          QuotientAddGroup.lift T.toAddSubgroup ((QuotientAddGroup.mk' A.toAddSubgroup).comp ρ.toAddMonoidHom)
            (fun x hx => by
              change QuotientAddGroup.mk (ρ x) = (0 : E ⧸ A.toAddSubgroup)
              rw [QuotientAddGroup.eq_zero_iff, ← hmap]; exact ⟨x, hx, rfl⟩)
        have hq_surj : Function.Surjective q := fun y => by
          obtain ⟨e, rfl⟩ := QuotientAddGroup.mk'_surjective A.toAddSubgroup y
          obtain ⟨x, rfl⟩ := hsurj e
          exact ⟨QuotientAddGroup.mk x, rfl⟩
        have hle := Fintype.card_le_of_surjective q hq_surj
        have hcardQ_L : Fintype.card (R ⧸ T.toAddSubgroup) = p ^ r := by
          rw [← Nat.card_eq_fintype_card]; exact hidx
        have hcardQ_R : Fintype.card (E ⧸ A.toAddSubgroup) = p ^ (∑ j : Fin S.t, S.d j * (S.k j - 1)) := by
          have h1 := AddSubgroup.index_mul_card A.toAddSubgroup
          rw [AddSubgroup.index, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
          have hcE : Fintype.card E = p ^ Module.finrank (ZMod p) E := by
            have := Module.card_eq_pow_finrank (K := ZMod p) (V := E); rwa [ZMod.card] at this
          have hcA : Fintype.card A.toAddSubgroup = p ^ Module.finrank (ZMod p) (subringToZModSubmodule (p := p) A) := by
            have h0 : Fintype.card A.toAddSubgroup = Fintype.card (subringToZModSubmodule (p := p) A) :=
              Fintype.card_congr (Equiv.refl _)
            have := Module.card_eq_pow_finrank (K := ZMod p) (V := subringToZModSubmodule (p := p) A)
            rw [h0, this, ZMod.card]
          rw [hcE, hcA] at h1
          have hdim_le : Module.finrank (ZMod p) (subringToZModSubmodule (p := p) A) ≤ Module.finrank (ZMod p) E :=
            Submodule.finrank_le _
          have hpow : p ^ (∑ j : Fin S.t, S.d j * (S.k j - 1)) *
              p ^ Module.finrank (ZMod p) (subringToZModSubmodule (p := p) A) = p ^ Module.finrank (ZMod p) E := by
            rw [← pow_add, ← hcodimL, Nat.sub_add_cancel hdim_le]
          exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _) (h1.trans hpow.symm)
        rw [hcardQ_L, hcardQ_R] at hle
        have hexp := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle
        omega
      rw [Fintype.card_eq_zero]; exact Nat.zero_le _

/-- Quotient of a free `ℤ`-module ring by `(q)` has kernel `{q • y}`. -/
private lemma quotSpan_mk_ker_iff {O : Type*} [CommRing O] (q : ℕ) (x : O) :
    Ideal.Quotient.mk (Ideal.span {(q : O)}) x = 0 ↔ ∃ y : O, x = q • y := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, by rw [nsmul_eq_mul]⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, by rw [nsmul_eq_mul]⟩

/-- Transporting finite `H1Prop` subring counts across a ring isomorphism. -/
private lemma card_H1_congr {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Fintype R₁] [Fintype R₂]
    (e : R₁ ≃+* R₂) (p idx : ℕ) :
    Fintype.card {T : Subring R₁ // T.toAddSubgroup.index = idx ∧ H1Prop p T} =
      Fintype.card {T : Subring R₂ // T.toAddSubgroup.index = idx ∧ H1Prop p T} := by
  have hH1 : ∀ T : Subring R₁, H1Prop p (T.map e.toRingHom) ↔ H1Prop p T := by
    intro T; constructor
    · rintro (hp2 | ⟨g, h, hgh⟩)
      · left; intro x
        rcases hp2 (e x) with ⟨y, hy, hyx⟩
        have heq : e y = e (p ^ 2 • x) := by rw [map_nsmul]; exact hyx
        rwa [e.injective heq] at hy
      · right; refine ⟨e.symm g, e.symm h, fun x => ?_⟩
        obtain ⟨k, l, ⟨y, hy, hyx⟩⟩ := hgh (e x)
        refine ⟨k, l, ?_⟩
        have heq : e y = e (x - k • e.symm g - l • e.symm h) := by
          rw [map_sub, map_sub, map_zsmul, map_zsmul, e.apply_symm_apply, e.apply_symm_apply]
          exact hyx
        rwa [e.injective heq] at hy
    · rintro (hp2 | ⟨g, h, hgh⟩)
      · left; intro x
        refine ⟨p ^ 2 • e.symm x, hp2 (e.symm x), ?_⟩
        change e (p ^ 2 • e.symm x) = p ^ 2 • x
        rw [map_nsmul, e.apply_symm_apply]
      · right; refine ⟨e g, e h, fun x => ?_⟩
        obtain ⟨k, l, hkl⟩ := hgh (e.symm x)
        refine ⟨k, l, ⟨e.symm x - k • g - l • h, hkl, ?_⟩⟩
        change e (e.symm x - k • g - l • h) = x - k • e g - l • e h
        rw [map_sub, map_sub, map_zsmul, map_zsmul, e.apply_symm_apply]
  exact Fintype.card_congr
    { toFun := fun T => ⟨T.1.map e.toRingHom,
        by change (T.1.toAddSubgroup.map (e.toAddEquiv : R₁ →+ R₂)).index = idx
           rw [AddSubgroup.index_map_equiv]; exact T.2.1,
        (hH1 T.1).mpr T.2.2⟩
      invFun := fun T => ⟨T.1.map e.symm.toRingHom,
        by change (T.1.toAddSubgroup.map (e.symm.toAddEquiv : R₂ →+ R₁)).index = idx
           rw [AddSubgroup.index_map_equiv]; exact T.2.1,
        by have h := (hH1 (T.1.map e.symm.toRingHom)).mp
           have heq : (T.1.map e.symm.toRingHom).map e.toRingHom = T.1 := by ext x; simp
           rw [heq] at h; exact h T.2.2⟩
      left_inv := fun T => Subtype.ext (by ext x; simp)
      right_inv := fun T => Subtype.ext (by ext x; simp) }

private theorem mo_130089_R1_H1 : OMA.R_mo_130089_R1.H1 := by
  intro K _ _ p r hp hndvd
  haveI : Fact p.Prime := ⟨hp⟩
  set O := NumberField.RingOfIntegers K
  set n := Module.finrank ℚ K
  by_cases hr0 : r = 0
  · subst hr0
    simp only [pow_zero]
    change {S : Subring O | S.toAddSubgroup.index = 1 ∧ H1Prop p S}.encard ≤
      {S : Subring (Fin n → ℤ) | S.toAddSubgroup.index = 1 ∧ H1Prop p S}.encard
    rw [encard_subring_index_one, encard_subring_index_one]
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  -- Integral basis `b : Fin n → O` with `¬ p ∣ discr b`!
  let b0 := NumberField.RingOfIntegers.basis K
  have hcard_b0 : Fintype.card (Module.Free.ChooseBasisIndex ℤ O) = n := by
    rw [← Module.finrank_eq_card_basis b0, NumberField.RingOfIntegers.rank K]
  let b : Module.Basis (Fin n) ℤ O := b0.reindex (Fintype.equivFinOfCardEq hcard_b0)
  have hdiscr : ¬ ((p : ℤ) ∣ Algebra.discr ℤ b) := by
    rwa [NumberField.discr_eq_discr K b]
  -- Finite quotients `R = O / (p^r)`, `R₂ = O / (p^2)`, `E = O / (p)`!
  let R := O ⧸ Ideal.span {((p ^ r : ℕ) : O)}
  let R₂ := O ⧸ Ideal.span {((p ^ 2 : ℕ) : O)}
  let E := O ⧸ Ideal.span {(p : O)}
  letI : Fintype R := Fintype.ofEquiv (Fin n → ZMod (p ^ r)) (quotSpanBasisEquiv b (p ^ r)).symm.toEquiv
  letI : Fintype R₂ := Fintype.ofEquiv (Fin n → ZMod (p ^ 2)) (quotSpanBasisEquiv b (p ^ 2)).symm.toEquiv
  letI : Fintype E := Fintype.ofEquiv (Fin n → ZMod p) (quotSpanBasisEquiv b p).symm.toEquiv
  letI : Algebra (ZMod p) E := quotSpanZModAlgebra p
  haveI : IsReduced E := quotSpan_isReduced_of_not_dvd_discr b hdiscr
  -- Reduce both sides to finite rings via `encard_subring_eq_of_surj`!
  have hL_enc : {S : Subring O | S.toAddSubgroup.index = p ^ r ∧ H1Prop p S}.encard =
      {T : Subring R | T.toAddSubgroup.index = p ^ r ∧ H1Prop p T}.encard :=
    encard_subring_eq_of_surj p (p ^ r) (pow_pos hp.pos r)
      (Ideal.Quotient.mk (Ideal.span {((p ^ r : ℕ) : O)})) Ideal.Quotient.mk_surjective
      (quotSpan_mk_ker_iff (p ^ r))
  let π_split : (Fin n → ℤ) →+* (Fin n → ZMod (p ^ r)) :=
    Pi.ringHom fun i => (Int.castRingHom (ZMod (p ^ r))).comp (Pi.evalRingHom _ i)
  have hπs_surj : Function.Surjective π_split := fun v =>
    ⟨fun i => ((v i).val : ℤ), funext fun i => by
      change (Int.castRingHom (ZMod (p ^ r))) ((v i).val : ℤ) = v i
      rw [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have hπs_ker : ∀ x : Fin n → ℤ, π_split x = 0 ↔ ∃ y : Fin n → ℤ, x = p ^ r • y := by
    intro x; constructor
    · intro h0
      have hi : ∀ i : Fin n, ((p ^ r : ℕ) : ℤ) ∣ x i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (p ^ r)).mp (congrFun h0 i)
      exact ⟨fun i => (hi i).choose, funext fun i => by
        change x i = (p ^ r : ℕ) • (hi i).choose; rw [nsmul_eq_mul]; exact (hi i).choose_spec⟩
    · rintro ⟨y, rfl⟩; funext i
      change ((p ^ r • y i : ℤ) : ZMod (p ^ r)) = 0
      rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hR_enc : {S : Subring (Fin n → ℤ) | S.toAddSubgroup.index = p ^ r ∧ H1Prop p S}.encard =
      {T : Subring (Fin n → ZMod (p ^ r)) | T.toAddSubgroup.index = p ^ r ∧ H1Prop p T}.encard :=
    encard_subring_eq_of_surj p (p ^ r) (pow_pos hp.pos r) π_split hπs_surj hπs_ker
  change {S : Subring O | S.toAddSubgroup.index = p ^ r ∧ H1Prop p S}.encard ≤
    {S : Subring (Fin n → ℤ) | S.toAddSubgroup.index = p ^ r ∧ H1Prop p S}.encard
  rw [hL_enc, hR_enc]
  let setL : Set (Subring R) := {T | T.toAddSubgroup.index = p ^ r ∧ H1Prop p T}
  let setR : Set (Subring (Fin n → ZMod (p ^ r))) := {T | T.toAddSubgroup.index = p ^ r ∧ H1Prop p T}
  change setL.encard ≤ setR.encard
  rw [Set.encard_eq_coe_toFinset_card setL, Set.encard_eq_coe_toFinset_card setR]
  norm_cast
  have htofinL : setL.toFinset.card = Fintype.card {T : Subring R // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, (Set.mem_toFinset (s := setL)).mp x.2⟩
        invFun := fun x => ⟨x.1, (Set.mem_toFinset (s := setL)).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have htofinR : setR.toFinset.card =
      Fintype.card {T : Subring (Fin n → ZMod (p ^ r)) // T.toAddSubgroup.index = p ^ r ∧ H1Prop p T} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, (Set.mem_toFinset (s := setR)).mp x.2⟩
        invFun := fun x => ⟨x.1, (Set.mem_toFinset (s := setR)).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [htofinL, htofinR]
  -- Decompose `E` via `reduced_decomp_idempotents`!
  obtain ⟨m, eE, hne, hsq, horth, hsum, hfld⟩ := reduced_decomp_idempotents (F := ZMod p) (A := E)
  let D : ReducedDecomp (p := p) E := ⟨m, eE, hne, hsq, horth, hsum, hfld⟩
  have hcardE_n : Fintype.card E = p ^ n := by
    rw [Fintype.card_congr (quotSpanBasisEquiv b p).toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hdimE_n : Module.finrank (ZMod p) E = n := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := E)
    rw [hcardE_n, ZMod.card] at hc
    exact (Nat.pow_right_injective hp.one_lt) hc.symm
  have hcardIdx : Fintype.card D.Idx = n := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; rw [D.sum_f_eq_finrank, hdimE_n]
  -- Transport `Fin n → ZMod (p ^ r)` to `D.Idx → ZMod (p ^ r)`!
  let eIdx : (D.Idx → ZMod (p ^ r)) ≃+* (Fin n → ZMod (p ^ r)) :=
    { toFun := fun f i => f ((Fintype.equivFinOfCardEq hcardIdx).symm i)
      invFun := fun g x => g (Fintype.equivFinOfCardEq hcardIdx x)
      left_inv := fun f => by funext x; simp
      right_inv := fun g => by funext i; simp
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  rw [← card_H1_congr eIdx p (p ^ r)]
  -- Supply `ρ : R →+* E` and `r ≥ 2` quotient `π₂ : R →+* R₂`, `ρ₂ : R₂ →+* E` to `main_finite_card_le`!
  have hpr : (p : R) ^ r = 0 := by
    change Ideal.Quotient.mk (Ideal.span {((p ^ r : ℕ) : O)}) ((p : O) ^ r) = 0
    rw [← Nat.cast_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hcardR : Fintype.card R = (p ^ r) ^ Fintype.card D.Idx := by
    rw [Fintype.card_congr (quotSpanBasisEquiv b (p ^ r)).toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin, hcardIdx]
  let ρ : R →+* E := Ideal.Quotient.lift (Ideal.span {((p ^ r : ℕ) : O)})
    (Ideal.Quotient.mk (Ideal.span {(p : O)})) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx; rcases hx with ⟨y, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_pow]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : O) hr0) y)
  have hρ_surj : Function.Surjective ρ := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have hρ_ker : ∀ x : R, ρ x = 0 ↔ (p : R) ∣ x := by
    intro x; obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {(p : O)}) x0 = 0 ↔ (p : R) ∣ Ideal.Quotient.mk _ x0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨Ideal.Quotient.mk _ y, by rw [map_mul, map_natCast]⟩
    · rintro ⟨y, hy⟩; obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : Ideal.Quotient.mk (Ideal.span {((p ^ r : ℕ) : O)}) (x0 - (p : O) * y0) = 0 := by
        rw [map_sub, map_mul, map_natCast, hy, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_pow] at hsub
      rcases hsub with ⟨z, hz⟩
      have hd1 : (p : O) ∣ x0 - (p : O) * y0 := by rw [hz]; exact dvd_mul_of_dvd_left (dvd_pow_self (p : O) hr0) z
      have hsum := dvd_add hd1 (dvd_mul_right (p : O) y0)
      rwa [sub_add_cancel] at hsum
  refine main_finite_card_le (R := R) (R₂ := R₂) (E := E) hr hpr D hcardR ρ hρ_surj hρ_ker fun hr2 => ?_
  have hcardR₂ : Fintype.card R₂ = (p ^ 2) ^ Fintype.card D.Idx := by
    rw [Fintype.card_congr (quotSpanBasisEquiv b (p ^ 2)).toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin, hcardIdx]
  have hp2 : (p : R₂) ^ 2 = 0 := by
    change Ideal.Quotient.mk (Ideal.span {((p ^ 2 : ℕ) : O)}) ((p : O) ^ 2) = 0
    rw [← Nat.cast_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let π₂ : R →+* R₂ := Ideal.Quotient.lift (Ideal.span {((p ^ r : ℕ) : O)})
    (Ideal.Quotient.mk (Ideal.span {((p ^ 2 : ℕ) : O)})) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx; rcases hx with ⟨y, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_pow, Nat.cast_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : O) hr2) y)
  let ρ₂ : R₂ →+* E := Ideal.Quotient.lift (Ideal.span {((p ^ 2 : ℕ) : O)})
    (Ideal.Quotient.mk (Ideal.span {(p : O)})) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx; rcases hx with ⟨y, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_pow]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : O) (by decide)) y)
  refine ⟨hcardR₂, hp2, π₂, ρ₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ x0, rfl⟩
  · intro x; obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {((p ^ 2 : ℕ) : O)}) x0 = 0 ↔ ∃ y : R, Ideal.Quotient.mk _ x0 = p ^ 2 • y
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y0, rfl⟩; exact ⟨Ideal.Quotient.mk _ y0, by rw [← map_nsmul, nsmul_eq_mul]⟩
    · rintro ⟨y, hy⟩; obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : Ideal.Quotient.mk (Ideal.span {((p ^ r : ℕ) : O)}) (x0 - ((p ^ 2 : ℕ) : O) * y0) = 0 := by
        rw [map_sub, map_mul, map_natCast, hy, nsmul_eq_mul, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_pow] at hsub
      rcases hsub with ⟨z, hz⟩
      have hd1 : ((p ^ 2 : ℕ) : O) ∣ x0 - ((p ^ 2 : ℕ) : O) * y0 := by
        rw [hz, Nat.cast_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow (p : O) hr2) z
      have hsum := dvd_add hd1 (dvd_mul_right ((p ^ 2 : ℕ) : O) y0)
      rwa [sub_add_cancel] at hsum
  · apply RingHom.ext; intro x; obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  · intro y; obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ x0, rfl⟩
  · intro x; obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {(p : O)}) x0 = 0 ↔ (p : R₂) ∣ Ideal.Quotient.mk _ x0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨Ideal.Quotient.mk _ y, by rw [map_mul, map_natCast]⟩
    · rintro ⟨y, hy⟩; obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : Ideal.Quotient.mk (Ideal.span {((p ^ 2 : ℕ) : O)}) (x0 - (p : O) * y0) = 0 := by
        rw [map_sub, map_mul, map_natCast, hy, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_pow] at hsub
      rcases hsub with ⟨z, hz⟩
      have hd1 : (p : O) ∣ x0 - (p : O) * y0 := by rw [hz]; exact dvd_mul_of_dvd_left (dvd_pow_self (p : O) (by decide)) z
      have hsum := dvd_add hd1 (dvd_mul_right (p : O) y0)
      rwa [sub_add_cancel] at hsum

end MainAssembly

end Mo130089H1

theorem OMA.solution : OMA.R_mo_130089_R1.H1 := Mo130089H1.mo_130089_R1_H1

