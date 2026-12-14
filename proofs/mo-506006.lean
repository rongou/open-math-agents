import OMAStatements.S_mo_506006
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure

/-
Crux (Ngô, Proposition 2.4.2).
For every prime p, every perfect field k of characteristic p, every smooth
proper X over S = Spec W₂(k), every commutative group object structure on
X₀ = X ×ₛ Spec k with geometrically connected structure morphism, and every
section e of X over S reducing to the identity of X₀, there exists an S-map
d : X ×ₛ X → X which reduces to (x,y) ↦ x − y.
The obstruction lies in H¹(X₀ ×ₖ X₀, O) ⊗ₖ Lie(X₀) ⊗ₖ ker(W₂(k) → k).
Restriction to the horizontal axis gives the first Künneth component.
Restriction to the diagonal gives the sum of the two components. Both
restrictions vanish because the identity and the constant map lift.
-/

open AlgebraicGeometry CategoryTheory Limits
open OMA.S_mo_506006 (IsAbelianScheme wittResidue)

universe u

namespace OMA

private theorem wittResidue_surjective (p : ℕ) [Fact p.Prime]
    (k : Type u) [CommRing k] : Function.Surjective (wittResidue p k) := by
  intro a
  exact ⟨TruncatedWittVector.mk p (fun _ => a), rfl⟩

private theorem wittResidue_mul_eq_zero (p : ℕ) [Fact p.Prime]
    (k : Type u) [CommRing k] [CharP k p]
    {x y : TruncatedWittVector p 2 k} (hx : wittResidue p k x = 0)
    (hy : wittResidue p k y = 0) : x * y = 0 := by
  let a : WittVector p k := WittVector.mk' (fun _ => x.coeff 1)
  let b : WittVector p k := WittVector.mk' (fun _ => y.coeff 1)
  let q : WittVector p k →+* TruncatedWittVector p 2 k := WittVector.truncate 2
  have lift (z : TruncatedWittVector p 2 k) (hz : wittResidue p k z = 0) :
      q (WittVector.verschiebung (WittVector.mk' (fun _ => z.coeff 1))) = z := by
    apply TruncatedWittVector.ext
    intro i
    fin_cases i
    · change z.coeff 0 = 0 at hz
      rw [WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
      exact hz.symm
    · rfl
  rw [← show q (WittVector.verschiebung a) = x from lift x hx,
      ← show q (WittVector.verschiebung b) = y from lift y hy, ← map_mul]
  have h :
      WittVector.verschiebung a * WittVector.verschiebung b =
        (WittVector.verschiebung^[2])
          (WittVector.frobenius a * WittVector.frobenius b) := by
    simpa only [Function.iterate_one] using WittVector.iterate_verschiebung_mul a b 1 1
  rw [h]
  apply TruncatedWittVector.ext
  intro i
  rw [TruncatedWittVector.coeff_zero]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ i.isLt

private theorem wittResidue_ker_sq (p : ℕ) [Fact p.Prime]
    (k : Type u) [CommRing k] [CharP k p] :
    RingHom.ker (wittResidue p k) ^ 2 = ⊥ := by
  rw [← le_bot_iff, pow_two, Ideal.mul_le]
  intro x hx y hy
  exact Ideal.mem_bot.mpr (wittResidue_mul_eq_zero p k hx hy)

private theorem wittResidue_ker_span (p : ℕ) [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] [PerfectField k] :
    RingHom.ker (wittResidue p k) =
      Ideal.span ({(p : TruncatedWittVector p 2 k)} : Set _) := by
  have coeff_mul (x : TruncatedWittVector p 2 k) :
      (x * p).coeff 0 = 0 ∧ (x * p).coeff 1 = (x.coeff 0) ^ p := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) 2 k x
    rw [← map_natCast (WittVector.truncate 2) p, ← map_mul]
    exact ⟨WittVector.mul_charP_coeff_zero a, WittVector.mul_charP_coeff_succ a 0⟩
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := surjective_frobenius k p (x.coeff 1)
    let b : TruncatedWittVector p 2 k := TruncatedWittVector.mk p (fun _ => a)
    refine ⟨b, ?_⟩
    apply TruncatedWittVector.ext
    intro i
    fin_cases i
    · exact (coeff_mul b).1.trans hx.symm
    · exact (coeff_mul b).2.trans ha
  · rintro ⟨a, rfl⟩
    exact (coeff_mul a).1

private theorem witt_mul_exact (p : ℕ) [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] [PerfectField k] :
    Function.Exact
      (LinearMap.lsmul (TruncatedWittVector p 2 k) (TruncatedWittVector p 2 k) p)
      (LinearMap.lsmul (TruncatedWittVector p 2 k) (TruncatedWittVector p 2 k) p) := by
  intro x
  change (p : TruncatedWittVector p 2 k) * x = 0 ↔
    ∃ y : TruncatedWittVector p 2 k, (p : TruncatedWittVector p 2 k) * y = x
  have hann : (p : TruncatedWittVector p 2 k) * x = 0 ↔ wittResidue p k x = 0 := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) 2 k x
    rw [mul_comm, ← map_natCast (WittVector.truncate 2) p, ← map_mul]
    constructor
    · intro h
      have h₁ := congrArg (fun b : TruncatedWittVector p 2 k => b.coeff 1) h
      rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at h₁
      change (a * ↑p).coeff (0 + 1) = 0 at h₁
      rw [WittVector.mul_charP_coeff_succ a 0] at h₁
      exact eq_zero_of_pow_eq_zero h₁
    · intro h
      apply TruncatedWittVector.ext
      intro i
      rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
      fin_cases i
      · exact WittVector.mul_charP_coeff_zero a
      · change a.coeff 0 = 0 at h
        rw [WittVector.mul_charP_coeff_succ a 0, h, zero_pow (Fact.out : p.Prime).ne_zero]
  rw [hann, ← RingHom.mem_ker, wittResidue_ker_span, Ideal.mem_span_singleton]
  exact exists_congr (fun _ => eq_comm)

private theorem flat_smul_exact {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Flat R M] (c : R)
    (h : Function.Exact (LinearMap.lsmul R R c) (LinearMap.lsmul R R c)) :
    Function.Exact (LinearMap.lsmul R M c) (LinearMap.lsmul R M c) := by
  let f := LinearMap.lsmul R R c
  let g := LinearMap.lsmul R M c
  let e := TensorProduct.lid R M
  have comm (x : TensorProduct R R M) : e (f.rTensor M x) = g (e x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r m =>
      simp only [LinearMap.rTensor_tmul]
      change (c * r) • m = c • r • m
      rw [mul_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have ht : Function.Exact (f.rTensor M) (f.rTensor M) := Module.Flat.rTensor_exact M h
  intro m
  constructor
  · intro hm
    have hz : f.rTensor M (e.symm m) = 0 := by
      apply e.injective
      simpa only [comm, e.apply_symm_apply, map_zero] using hm
    obtain ⟨x, hx⟩ := (ht _).mp hz
    refine ⟨e x, ?_⟩
    rw [← comm, hx, e.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    have hz := (ht (f.rTensor M (e.symm x))).mpr ⟨e.symm x, rfl⟩
    simpa only [comm, e.apply_symm_apply, map_zero] using congrArg e hz

private abbrev residueIdeal (B : Type u) [CommRing B] (n : ℕ) : Ideal B :=
  Ideal.span ({(n : B)} : Set B)

private abbrev residueRing (B : Type u) [CommRing B] (n : ℕ) :=
  B ⧸ residueIdeal B n

private abbrev reduce {B : Type u} [CommRing B] (n : ℕ) : B →+* residueRing B n :=
  Ideal.Quotient.mk _

private def residueMap {B C : Type u} [CommRing B] [CommRing C] (n : ℕ)
    (v : B →+* C) : residueRing B n →+* residueRing C n :=
  Ideal.quotientMap (residueIdeal C n) v
    (by
      rw [residueIdeal, Ideal.span_singleton_le_iff_mem]
      change v (n : B) ∈ residueIdeal C n
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _)

private theorem residueMap_reduce {B C : Type u} [CommRing B] [CommRing C] (n : ℕ)
    (v : B →+* C) (b : B) : residueMap n v (reduce n b) = reduce n (v b) :=
  rfl

private def dualNumberMap {B C : Type u} [CommRing B] [CommRing C] (v : B →+* C) :
    DualNumber B →+* DualNumber C where
  toFun x := (v x.fst, v x.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero v) (map_zero v)
  map_one' := TrivSqZeroExt.ext (map_one v) (map_zero v)
  map_add' x y := TrivSqZeroExt.ext (map_add v x.fst y.fst) (map_add v x.snd y.snd)
  map_mul' x y := TrivSqZeroExt.ext (map_mul v x.fst y.fst)
    (by
      change v (_ * _ + _ * _) = _
      simp only [map_add, map_mul]
      rfl)

private def residueMul {B : Type u} [CommRing B] (n : ℕ) (h : (n : B) ^ 2 = 0) :
    residueRing B n →ₗ[B] B :=
  (residueIdeal B n).liftQ (LinearMap.lsmul B B n) (by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    change (n : B) * (a * n) = 0
    rw [mul_left_comm, ← pow_two, h, mul_zero])

private theorem residueMul_reduce {B : Type u} [CommRing B] (n : ℕ)
    (h : (n : B) ^ 2 = 0) (x : B) : residueMul n h (reduce n x) = n * x :=
  rfl

private theorem residueMul_natural {B C : Type u} [CommRing B] [CommRing C] {n : ℕ}
    (hB : (n : B) ^ 2 = 0) (hC : (n : C) ^ 2 = 0) (v : B →+* C)
    (x : residueRing B n) :
    residueMul n hC (residueMap n v x) = v (residueMul n hB x) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [residueMap_reduce, residueMul_reduce, residueMul_reduce, map_mul, map_natCast]

private theorem residueMul_injective {B : Type u} [CommRing B] {n : ℕ}
    (h : (n : B) ^ 2 = 0)
    (he : Function.Exact (LinearMap.lsmul B B n) (LinearMap.lsmul B B n)) :
    Function.Injective (residueMul n h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (n : B) * x = 0 at ha
  obtain ⟨y, hy⟩ := (he x).mp ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton'.mpr ⟨y, (mul_comm y (n : B)).trans hy⟩

private theorem residueMul_range {B : Type u} [CommRing B] {n : ℕ}
    (h : (n : B) ^ 2 = 0) (x : B) :
    (∃ a, residueMul n h a = x) ↔ x ∈ residueIdeal B n := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.mem_span_singleton'.mpr ⟨b, mul_comm _ _⟩
  · intro hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨reduce n b, mul_comm _ _⟩

private theorem residueMul_mul {B : Type u} [CommRing B] {n : ℕ}
    (h : (n : B) ^ 2 = 0) (x : B) (a : residueRing B n) :
    residueMul n h (reduce n x * a) = x * residueMul n h a := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, residueMul_reduce, residueMul_reduce, mul_left_comm]

private theorem residueMul_mul_eq_zero {B : Type u} [CommRing B] {n : ℕ}
    (h : (n : B) ^ 2 = 0) (a b : residueRing B n) :
    residueMul n h a * residueMul n h b = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [residueMul_reduce, residueMul_reduce]
  calc
    ((n : B) * x) * (n * y) = (n : B) ^ 2 * (x * y) := by ring
    _ = 0 := by rw [h, zero_mul]

-- The difference of maps with the same reduction is encoded as a map into dual numbers.
private theorem ring_lift_difference {D B : Type u} [CommRing D] [CommRing B]
    {n : ℕ} (h : (n : B) ^ 2 = 0)
    (he : Function.Exact (LinearMap.lsmul B B n) (LinearMap.lsmul B B n))
    (f g : D →+* B) (hfg : (reduce n).comp f = (reduce n).comp g) :
    ∃! d : residueRing D n →+* DualNumber (residueRing B n),
      ∀ x : D, (d (reduce n x)).fst = reduce n (g x) ∧
        residueMul n h (d (reduce n x)).snd = f x - g x := by
  classical
  have ha (x : D) : ∃ a, residueMul n h a = f x - g x := by
    apply (residueMul_range h _).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hx : reduce n (f x) = reduce n (g x) := DFunLike.congr_fun hfg x
    change reduce n (f x - g x) = 0
    rw [map_sub, hx, sub_self]
  choose a ha using ha
  have hi := residueMul_injective h he
  have hzero : a 0 = 0 := hi (by rw [ha, map_zero, map_zero, sub_self, map_zero])
  have hone : a 1 = 0 := hi (by rw [ha, map_one, map_one, sub_self, map_zero])
  have hadd (x y : D) : a (x + y) = a x + a y := hi (by
    rw [ha]
    simp only [map_add, ha]
    abel)
  have hmul (x y : D) :
      a (x * y) = reduce n (g x) * a y + a x * reduce n (g y) := hi (by
    rw [ha, map_add, residueMul_mul, mul_comm (a x), residueMul_mul, ha, ha, map_mul, map_mul]
    have hz := residueMul_mul_eq_zero h (a x) (a y)
    rw [ha, ha] at hz
    linear_combination hz)
  let b : D →+* DualNumber (residueRing B n) :=
    { toFun := fun x => (reduce n (g x), a x)
      map_zero' := TrivSqZeroExt.ext (by simp) hzero
      map_one' := TrivSqZeroExt.ext (by simp) hone
      map_add' := fun x y => TrivSqZeroExt.ext
        (show reduce n (g (x + y)) = _ + _ from map_add ((reduce n).comp g) x y) (hadd x y)
      map_mul' := fun x y => TrivSqZeroExt.ext
        (show reduce n (g (x * y)) = _ * _ from map_mul ((reduce n).comp g) x y) (hmul x y) }
  have hn : b (n : D) = 0 := by
    rw [map_natCast b, ← map_natCast (TrivSqZeroExt.inlHom (residueRing B n) (residueRing B n))]
    change TrivSqZeroExt.inl (reduce n (n : B)) = 0
    rw [show reduce n (n : B) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    rfl
  let d := Ideal.Quotient.lift (residueIdeal D n) b (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, hn, mul_zero])
  refine ⟨d, fun x => ⟨rfl, ha x⟩, ?_⟩
  intro d' hd'
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact TrivSqZeroExt.ext (hd' y).1 (hi ((hd' y).2.trans (ha y).symm))

private theorem ring_lift_difference_natural {D D' B C : Type u}
    [CommRing D] [CommRing D'] [CommRing B] [CommRing C] {n : ℕ}
    (hB : (n : B) ^ 2 = 0) (hC : (n : C) ^ 2 = 0)
    (heC : Function.Exact (LinearMap.lsmul C C n) (LinearMap.lsmul C C n))
    (u : D' →+* D) (v : B →+* C) (f g : D →+* B)
    (d : residueRing D n →+* DualNumber (residueRing B n))
    (d' : residueRing D' n →+* DualNumber (residueRing C n))
    (hd : ∀ x : D, (d (reduce n x)).fst = reduce n (g x) ∧
      residueMul n hB (d (reduce n x)).snd = f x - g x)
    (hd' : ∀ x : D', (d' (reduce n x)).fst = reduce n (v (g (u x))) ∧
      residueMul n hC (d' (reduce n x)).snd = v (f (u x)) - v (g (u x))) :
    d' = (dualNumberMap (residueMap n v)).comp (d.comp (residueMap n u)) := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  change d' (reduce n x) = dualNumberMap (residueMap n v) (d (residueMap n u (reduce n x)))
  rw [residueMap_reduce]
  apply TrivSqZeroExt.ext
  · change (d' (reduce n x)).fst = residueMap n v (d (reduce n (u x))).fst
    rw [(hd' x).1, (hd (u x)).1, residueMap_reduce]
  · apply residueMul_injective hC heC
    change _ = residueMul n hC (residueMap n v (d (reduce n (u x))).snd)
    rw [(hd' x).2, residueMul_natural hB, (hd (u x)).2, map_sub]

private theorem ring_lift_difference_cocycle {D B : Type u} [CommRing D] [CommRing B]
    {n : ℕ} (h : (n : B) ^ 2 = 0)
    (he : Function.Exact (LinearMap.lsmul B B n) (LinearMap.lsmul B B n))
    (f g l : D →+* B) (d e a : residueRing D n →+* DualNumber (residueRing B n))
    (hd : ∀ x : D, residueMul n h (d (reduce n x)).snd = f x - g x)
    (he' : ∀ x : D, residueMul n h (e (reduce n x)).snd = g x - l x)
    (ha : ∀ x : D, residueMul n h (a (reduce n x)).snd = f x - l x)
    (z : residueRing D n) : (d z).snd + (e z).snd = (a z).snd := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply residueMul_injective h he
  rw [map_add, hd, he', ha, sub_add_sub_cancel]

private theorem ring_lift_correction {D B : Type u} [CommRing D] [CommRing B]
    {n : ℕ} (h : (n : B) ^ 2 = 0) (f : D →+* B)
    (d : residueRing D n →+* DualNumber (residueRing B n))
    (hd : ∀ x : D, (d (reduce n x)).fst = reduce n (f x)) :
    ∃! g : D →+* B, ∀ x : D, g x = f x + residueMul n h (d (reduce n x)).snd := by
  let a (x : D) := (d (reduce n x)).snd
  have ha (x : D) : (d (reduce n x)).snd = a x := rfl
  have hadd (x y : D) : a (x + y) = a x + a y := by
    simp only [a, map_add, TrivSqZeroExt.snd_add]
  have hmul (x y : D) :
      a (x * y) = reduce n (f x) * a y + a x * reduce n (f y) := by
    simp only [a, map_mul, DualNumber.snd_mul, hd]
  have hzero : a 0 = 0 := by simp [a]
  have hone : a 1 = 0 := by simp [a]
  let m := residueMul n h
  let g : D →+* B :=
    { toFun := fun x => f x + m (a x)
      map_zero' := by simp [hzero]
      map_one' := by simp [hone]
      map_add' := fun x y => by
        rw [hadd, map_add, map_add]
        abel
      map_mul' := fun x y => by
        rw [hmul, map_add, mul_comm (a x), residueMul_mul, residueMul_mul, map_mul]
        have hz : m (a x) * m (a y) = 0 := residueMul_mul_eq_zero h _ _
        linear_combination -hz }
  refine ⟨g, fun _ => rfl, ?_⟩
  intro g' hg'
  apply RingHom.ext
  intro x
  exact hg' x

private theorem witt_flat_mul_exact (p : ℕ) [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] [PerfectField k]
    (B : Type u) [CommRing B] [Algebra (TruncatedWittVector p 2 k) B]
    [Module.Flat (TruncatedWittVector p 2 k) B] :
    Function.Exact (LinearMap.lsmul B B p) (LinearMap.lsmul B B p) := by
  let R := TruncatedWittVector p 2 k
  have h := flat_smul_exact (M := B) (p : R) (witt_mul_exact p k)
  have he (x : B) : (LinearMap.lsmul R B (p : R)) x = (LinearMap.lsmul B B p) x := by
    change (p : R) • x = (p : B) * x
    rw [Algebra.smul_def, map_natCast]
  intro x
  simpa only [Set.mem_range, he] using h x

private theorem spec_surjective_of_square_zero {R T : CommRingCat.{u}} (r : R ⟶ T)
    (hs : Function.Surjective r) (hn : RingHom.ker r.hom ^ 2 = ⊥) :
    Surjective (Spec.map r) := by
  constructor
  rw [← Set.range_eq_univ]
  change Set.range (PrimeSpectrum.comap r.hom) = Set.univ
  rw [range_comap_of_surjective _ _ hs, PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  apply mem_nilradical.mpr
  refine ⟨2, Ideal.mem_bot.mp ?_⟩
  rw [← hn, pow_two, pow_two]
  exact Ideal.mul_mem_mul hx hx

private theorem field_point_factors {R T : CommRingCat.{u}} (r : R ⟶ T)
    (hs : Function.Surjective r) (hn : RingHom.ker r.hom ^ 2 = ⊥)
    {K : Type u} [Field K] (y : Spec (.of K) ⟶ Spec R) :
    ∃ y₀ : Spec (.of K) ⟶ Spec T, y₀ ≫ Spec.map r = y := by
  let f := (Spec.preimage y).hom
  have h : RingHom.ker r.hom ≤ RingHom.ker f := by
    intro x hx
    apply RingHom.mem_ker.mpr
    have hx₂ : x ^ 2 = 0 := by
      apply Ideal.mem_bot.mp
      rw [← hn, pow_two, pow_two]
      exact Ideal.mul_mem_mul hx hx
    apply isNilpotent_iff_eq_zero.mp
    exact ⟨2, by rw [← map_pow, hx₂, map_zero]⟩
  let g := RingHom.liftOfSurjective r.hom hs ⟨f, h⟩
  refine ⟨Spec.map (CommRingCat.ofHom g), ?_⟩
  rw [← Spec.map_comp, ← Spec.map_preimage y]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.liftOfSurjective_comp r.hom hs ⟨f, h⟩

private theorem proper_of_surjective_closed_base_change
    {X S T : Scheme.{u}} (f : X ⟶ S) (i : T ⟶ S)
    [LocallyOfFiniteType f] [Surjective i] [IsClosedImmersion i]
    [IsProper (pullback.snd f i)] : IsProper f := by
  let q := pullback.fst f i
  let f₀ := pullback.snd f i
  have : Surjective q := inferInstanceAs (Surjective (pullback.fst f i))
  have : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (pullback.fst f i))
  have : IsProper f₀ := ‹IsProper (pullback.snd f i)›
  have : IsProper (f₀ ≫ i) := inferInstance
  have h : f₀ ≫ i = q ≫ f := (pullback.condition (f := f) (g := i)).symm
  have : IsProper (q ≫ f) := h ▸ inferInstanceAs (IsProper (f₀ ≫ i))
  have : UniversallyClosed f := .of_comp_surjective q f
  let δ := pullback.map (q ≫ f) (q ≫ f) f f q q (𝟙 S)
    (Category.comp_id _) (Category.comp_id _)
  have : MorphismProperty.IsStableUnderComposition (@IsClosedImmersion.{u}) :=
    ⟨fun a b ha hb => by
      have : IsClosedImmersion a := ha
      have : IsClosedImmersion b := hb
      exact IsClosedImmersion.comp a b⟩
  have : IsClosedImmersion δ :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion.{u}) ‹IsClosedImmersion q›
      ‹IsClosedImmersion q› rfl rfl
  have hd : q ≫ pullback.diagonal f = pullback.diagonal (q ≫ f) ≫ δ :=
    pullback.comp_diagonal q f
  have : UniversallyClosed (q ≫ pullback.diagonal f) := hd.symm ▸
    inferInstanceAs (UniversallyClosed (pullback.diagonal (q ≫ f) ≫ δ))
  have : UniversallyClosed (pullback.diagonal f) := .of_comp_surjective q _
  have : IsClosedImmersion (pullback.diagonal f) :=
    .of_isPreimmersion _ (pullback.diagonal f).isClosedMap.isClosed_range
  have : IsSeparated f := { isClosedImmersion_diagonal := inferInstance }
  exact {}

private theorem connected_of_field_points_factor {X S T : Scheme.{u}}
    (f : X ⟶ S) (i : T ⟶ S) [GeometricallyConnected (pullback.snd f i)]
    (hfactor : ∀ (K : Type u) [Field K] (y : Spec (.of K) ⟶ S),
      ∃ y₀ : Spec (.of K) ⟶ T, y₀ ≫ i = y) :
    GeometricallyConnected f := by
  constructor
  intro K _ y Z l r h
  obtain ⟨y₀, rfl⟩ := hfactor K y
  let l₀ : Z ⟶ pullback f i := pullback.lift l (r ≫ y₀) (by simpa using h.w)
  have h' : IsPullback r (l₀ ≫ pullback.fst f i) (y₀ ≫ i) f := by
    rw [show l₀ ≫ pullback.fst f i = l from pullback.lift_fst _ _ _]
    exact h.flip
  have h₀ : IsPullback l₀ r (pullback.snd f i) y₀ := by
    have hp : l₀ ≫ pullback.snd f i = r ≫ y₀ :=
      pullback.lift_snd (f := f) (g := i) _ _ _
    exact (IsPullback.of_bot h' hp.symm (IsPullback.of_hasPullback f i).flip).flip
  exact GeometricallyConnected.geometrically_connectedSpace _ _ _ h₀

private theorem affine_smooth_lift {R B C D : CommRingCat.{u}}
    (a : R ⟶ D) (t : R ⟶ B) (r : B ⟶ C) (g : D ⟶ C)
    (ha : a.hom.Smooth) (hr : Function.Surjective r)
    (hn : IsNilpotent (RingHom.ker r.hom)) (h : a ≫ g = t ≫ r) :
    ∃ l : D ⟶ B, a ≫ l = t ∧ l ≫ r = g := by
  let : Algebra R D := a.hom.toAlgebra
  let : Algebra R B := t.hom.toAlgebra
  let : Algebra R C := (t ≫ r).hom.toAlgebra
  have : Algebra.Smooth R D := ha
  let g' : D →ₐ[R] C :=
    { toRingHom := g.hom
      commutes' := fun x => congrArg (fun f : R ⟶ C => f.hom x) h }
  let r' : B →ₐ[R] C :=
    { toRingHom := r.hom
      commutes' := fun _ => rfl }
  let l := Algebra.FormallySmooth.liftOfSurjective g' r' hr hn
  have hl := Algebra.FormallySmooth.comp_liftOfSurjective g' r' hr hn
  refine ⟨CommRingCat.ofHom l.toRingHom, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    exact RingHom.ext l.commutes
  · apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom hl

private theorem quotient_isPushout {R T B : CommRingCat.{u}}
    (r : R ⟶ T) (t : R ⟶ B) (hr : Function.Surjective r)
    {J : Ideal B} (hJ : J = (RingHom.ker r.hom).map t.hom) :
    ∃ t₀ : T ⟶ CommRingCat.of (B ⧸ J),
      IsPushout t r (CommRingCat.ofHom (Ideal.Quotient.mk J)) t₀ := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker r.hom ≤ RingHom.ker (t ≫ q).hom := by
    intro x hx
    apply RingHom.mem_ker.mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ▸ Ideal.mem_map_of_mem t.hom hx)
  let t₀ := CommRingCat.ofHom (r.hom.liftOfSurjective hr ⟨(t ≫ q).hom, hker⟩)
  have hw : t ≫ q = r ≫ t₀ := by
    apply CommRingCat.hom_ext
    exact (r.hom.liftOfSurjective_comp hr ⟨(t ≫ q).hom, hker⟩).symm
  refine ⟨t₀, ⟨⟨hw⟩, ⟨?_⟩⟩⟩
  apply PushoutCocone.isColimitAux'
  intro c
  have hc : J ≤ RingHom.ker c.inl.hom := by
    rw [hJ, Ideal.map_le_iff_le_comap]
    intro x hx
    change c.inl (t x) = 0
    have he := congrArg (fun f : R ⟶ c.pt => f x) c.condition
    change c.inl (t x) = c.inr (r x) at he
    rw [he, RingHom.mem_ker.mp hx]
    exact map_zero c.inr.hom
  let l := CommRingCat.ofHom (Ideal.Quotient.lift J c.inl.hom fun x hx =>
    RingHom.mem_ker.mp (hc hx))
  have hl : q ≫ l = c.inl := by
    ext x
    rfl
  refine ⟨l, hl, ?_, ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := hr y
    have he := congrArg (fun f : R ⟶ _ => f x) hw
    change q (t x) = t₀ (r x) at he
    change l (t₀ (r x)) = c.inr (r x)
    rw [← he]
    have hcomp : t ≫ q ≫ l = r ≫ c.inr := by rw [hl, c.condition]
    exact congrArg (fun f : R ⟶ c.pt => f x) hcomp
  · intro m hm _
    ext y
    obtain ⟨x, rfl⟩ := hq y
    exact (congrArg (fun f : B ⟶ c.pt => f x) hm).trans
      (congrArg (fun f : B ⟶ c.pt => f x) hl).symm

-- The affine special fiber is cut out by the extended base ideal.
private theorem affine_residue_pushout {R T B : CommRingCat.{u}}
    (r : R ⟶ T) (t : R ⟶ B) (hr : Function.Surjective r)
    (hn : RingHom.ker r.hom ^ 2 = ⊥) :
    ∃ (C : CommRingCat.{u}) (q : B ⟶ C) (t₀ : T ⟶ C),
      IsPushout t r q t₀ ∧ Function.Surjective q ∧ RingHom.ker q.hom ^ 2 = ⊥ := by
  obtain ⟨t₀, h⟩ := quotient_isPushout r t hr rfl
  refine ⟨_, _, t₀, h, Ideal.Quotient.mk_surjective, ?_⟩
  change RingHom.ker (Ideal.Quotient.mk _) ^ 2 = ⊥
  rw [Ideal.mk_ker, ← Ideal.map_pow, hn, Ideal.map_bot]

private theorem wittResidue_isPushout (p : ℕ) [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] [PerfectField k]
    {B : CommRingCat.{u}} (t : CommRingCat.of (TruncatedWittVector p 2 k) ⟶ B) :
    ∃ t₀ : CommRingCat.of k ⟶ CommRingCat.of (residueRing B p),
      IsPushout t (CommRingCat.ofHom (wittResidue p k))
        (CommRingCat.ofHom (reduce p)) t₀ := by
  apply quotient_isPushout _ t (wittResidue_surjective p k)
  change residueIdeal B p = (RingHom.ker (wittResidue p k)).map t.hom
  rw [wittResidue_ker_span, Ideal.map_span, Set.image_singleton, map_natCast]

private def dualIn {B : Type u} [CommRing B] : B →+* DualNumber B :=
  TrivSqZeroExt.inlHom B B

private def dualOut {B : Type u} [CommRing B] : DualNumber B →+* B :=
  (TrivSqZeroExt.fstHom B B B).toRingHom

private theorem dualNumber_ringHom_ext {B C : Type u} [CommRing B] [CommRing C]
    (f g : DualNumber B →+* C)
    (h : f.comp dualIn = g.comp dualIn)
    (he : f (DualNumber.eps : DualNumber B) = g (DualNumber.eps : DualNumber B)) :
    f = g := by
  apply RingHom.ext
  intro x
  have hx (a : B) : f (dualIn a) = g (dualIn a) := DFunLike.congr_fun h a
  have hrepr : x = dualIn x.fst + dualIn x.snd * DualNumber.eps := by
    apply TrivSqZeroExt.ext
    · change x.fst = x.fst + x.snd * 0
      rw [mul_zero, add_zero]
    · change x.snd = 0 + (x.snd * 1 + 0 * 0)
      rw [mul_one, zero_mul, add_zero, zero_add]
  rw [hrepr, map_add, map_add, map_mul, map_mul, hx, hx, he]

private theorem dualNumber_isPushout {K B : CommRingCat.{u}} (a : K ⟶ B) :
    IsPushout a (CommRingCat.ofHom (dualIn (B := K)))
      (CommRingCat.ofHom (dualIn (B := B))) (CommRingCat.ofHom (dualNumberMap a.hom)) := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact TrivSqZeroExt.ext rfl (map_zero a.hom).symm
  apply PushoutCocone.isColimitAux'
  intro c
  let z : c.pt := c.inr (DualNumber.eps : DualNumber K)
  have hz : z * z = 0 := by
    change c.inr.hom _ * c.inr.hom _ = 0
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  let f := c.inl.hom
  let d : DualNumber B →+* c.pt :=
    { toFun := fun x => f x.fst + f x.snd * z
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun x y => by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
        ring
      map_mul' := fun x y => by
        simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, map_mul, map_add]
        linear_combination -(f x.snd * f y.snd) * hz }
  let l := CommRingCat.ofHom d
  have hl : CommRingCat.ofHom dualIn ≫ l = c.inl := by
    ext x
    change f x + f 0 * z = f x
    simp
  have hx : dualNumberMap a.hom (DualNumber.eps : DualNumber K) =
      (DualNumber.eps : DualNumber B) := by
    apply TrivSqZeroExt.ext
    · exact map_zero a.hom
    · exact map_one a.hom
  have hy : d (DualNumber.eps : DualNumber B) = z := by
    change f 0 + f 1 * z = z
    simp
  refine ⟨l, hl, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply dualNumber_ringHom_ext
    · have hf : a ≫ CommRingCat.ofHom dualIn ≫ l = CommRingCat.ofHom dualIn ≫ c.inr := by
        rw [hl, c.condition]
      apply RingHom.ext
      intro x
      have hh := congrArg (fun v : K ⟶ c.pt => v x) hf
      change d (dualIn (a x)) = c.inr (dualIn x) at hh
      change d (dualNumberMap a.hom (dualIn x)) = c.inr (dualIn x)
      rw [← hh]
      congr 1
      exact TrivSqZeroExt.ext rfl (map_zero a.hom)
    · change d (dualNumberMap a.hom _) = z
      rw [hx, hy]
  · intro m hm hm'
    apply CommRingCat.hom_ext
    apply dualNumber_ringHom_ext
    · exact congrArg CommRingCat.Hom.hom (hm.trans hl.symm)
    · have he := congrArg (fun v : CommRingCat.of (DualNumber K) ⟶ c.pt =>
        v (DualNumber.eps : DualNumber K)) hm'
      change m (dualNumberMap a.hom _) = z at he
      exact (show m (DualNumber.eps : DualNumber B) = z by simpa only [hx] using he).trans hy.symm

private noncomputable abbrev wittBase (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] :=
  CommRingCat.of (TruncatedWittVector p 2 k)

private abbrev wittQuot (p : ℕ) (B : CommRingCat.{u}) :=
  CommRingCat.of (residueRing B p)

private abbrev wittReduce (p : ℕ) (B : CommRingCat.{u}) : B ⟶ wittQuot p B :=
  CommRingCat.ofHom (reduce p)

private noncomputable abbrev wittResidueHom (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] :
    wittBase p k ⟶ CommRingCat.of k :=
  CommRingCat.ofHom (wittResidue p k)

private noncomputable def wittQuotStructure {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    CommRingCat.of k ⟶ wittQuot p B :=
  (wittResidue_isPushout p k t).choose

private theorem wittQuot_isPushout {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    IsPushout t (wittResidueHom p k) (wittReduce p B) (wittQuotStructure t) :=
  (wittResidue_isPushout p k t).choose_spec

private theorem wittQuotStructure_natural {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B C : CommRingCat.{u}} {t : wittBase p k ⟶ B} {v : wittBase p k ⟶ C}
    (f : B ⟶ C) (hf : t ≫ f = v) :
    wittQuotStructure t ≫ CommRingCat.ofHom (residueMap p f.hom) = wittQuotStructure v := by
  ext x
  obtain ⟨y, rfl⟩ := wittResidue_surjective p k x
  have ht := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (wittQuot_isPushout t).w) y
  have hv := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (wittQuot_isPushout v).w) y
  change reduce p (t y) = wittQuotStructure t (wittResidue p k y) at ht
  change reduce p (v y) = wittQuotStructure v (wittResidue p k y) at hv
  change residueMap p f.hom (wittQuotStructure t (wittResidue p k y)) =
    wittQuotStructure v (wittResidue p k y)
  rw [← ht, ← hv, residueMap_reduce]
  exact congrArg (reduce p) (congrArg (fun g : wittBase p k ⟶ C => g y) hf)

private theorem witt_natCast_sq {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    (p : B) ^ 2 = 0 := by
  have h : (p : TruncatedWittVector p 2 k) ^ 2 = 0 := by
    rw [pow_two]
    exact (witt_mul_exact p k ((p : TruncatedWittVector p 2 k))).mpr
      ⟨1, show (p : TruncatedWittVector p 2 k) * 1 = _ from mul_one _⟩
  have h' := congrArg t.hom h
  simpa only [map_pow, map_natCast, map_zero] using h'

private theorem affine_witt_mul_exact {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) [Flat (Spec.map t)] :
    Function.Exact (LinearMap.lsmul B B p) (LinearMap.lsmul B B p) := by
  let : Algebra (TruncatedWittVector p 2 k) B := t.hom.toAlgebra
  have hflat : t.hom.Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).mp inferInstance
  let : Module.Flat (TruncatedWittVector p 2 k) B := hflat
  exact witt_flat_mul_exact p k B

private theorem wittDual_difference {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B D : CommRingCat.{u}} (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D)
    [Flat (Spec.map t)] (f g : D ⟶ B) (hf : a ≫ f = t) (hg : a ≫ g = t)
    (hfg : f ≫ wittReduce p B = g ≫ wittReduce p B) :
    ∃ d : wittQuot p D ⟶ CommRingCat.of (DualNumber (wittQuot p B)),
      wittQuotStructure a ≫ d = wittQuotStructure t ≫ CommRingCat.ofHom dualIn ∧
      ∀ x : D, (d (reduce p x)).fst = reduce p (g x) ∧
        residueMul p (witt_natCast_sq t) (d (reduce p x)).snd = f x - g x := by
  obtain ⟨d, hd, _⟩ := ring_lift_difference (witt_natCast_sq t) (affine_witt_mul_exact t)
    f.hom g.hom (congrArg CommRingCat.Hom.hom hfg)
  refine ⟨CommRingCat.ofHom d, ?_, hd⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := wittResidue_surjective p k x
  have ha : wittQuotStructure a (wittResidue p k y) = reduce p (a y) :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (wittQuot_isPushout a).w) y).symm
  have ht : wittQuotStructure t (wittResidue p k y) = reduce p (t y) :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (wittQuot_isPushout t).w) y).symm
  have hfy := congrArg (fun v : wittBase p k ⟶ B => v y) hf
  have hgy := congrArg (fun v : wittBase p k ⟶ B => v y) hg
  change f (a y) = t y at hfy
  change g (a y) = t y at hgy
  change d (wittQuotStructure a (wittResidue p k y)) =
    dualIn (wittQuotStructure t (wittResidue p k y))
  rw [ha, ht]
  apply TrivSqZeroExt.ext
  · exact (hd (a y)).1.trans (congrArg (reduce p) hgy)
  · change (d (reduce p (a y))).snd = 0
    apply residueMul_injective (witt_natCast_sq t) (affine_witt_mul_exact t)
    rw [(hd (a y)).2, hfy, hgy, sub_self, map_zero]

private theorem wittQuot_isPullback {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    IsPullback (Spec.map (wittReduce p B)) (Spec.map (wittQuotStructure t))
      (Spec.map t) (Spec.map (wittResidueHom p k)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (wittQuot_isPushout t)

private abbrev dualBase (K : CommRingCat.{u}) :=
  CommRingCat.of (DualNumber K)

private abbrev dualBaseIn (K : CommRingCat.{u}) : K ⟶ dualBase K :=
  CommRingCat.ofHom dualIn

private abbrev dualBaseOut (K : CommRingCat.{u}) : dualBase K ⟶ K :=
  CommRingCat.ofHom dualOut

private noncomputable abbrev wittDualBase (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] :
    wittBase p k ⟶ dualBase (CommRingCat.of k) :=
  wittResidueHom p k ≫ dualBaseIn (.of k)

private abbrev dualCatMap {B C : CommRingCat.{u}} (f : B ⟶ C) : dualBase B ⟶ dualBase C :=
  CommRingCat.ofHom (dualNumberMap f.hom)

private abbrev residueCatMap (p : ℕ) {B C : CommRingCat.{u}}
    (f : B ⟶ C) : wittQuot p B ⟶ wittQuot p C :=
  CommRingCat.ofHom (residueMap p f.hom)

private theorem commute_dualCatMap {B C : CommRingCat.{u}} (f : B ⟶ C) :
    f ≫ dualBaseIn C = dualBaseIn B ≫ dualCatMap f :=
  (dualNumber_isPushout f).w

private theorem commute_residueCatMap (p : ℕ) {B C : CommRingCat.{u}} (f : B ⟶ C) :
    f ≫ wittReduce p C = wittReduce p B ≫ residueCatMap p f :=
  rfl

private theorem dualCatMap_comp {B C D : CommRingCat.{u}} (f : B ⟶ C) (g : C ⟶ D) :
    dualCatMap (f ≫ g) = dualCatMap f ≫ dualCatMap g :=
  rfl

private theorem wittDual_isPullback {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    IsPullback (Spec.map (wittReduce p B ≫ dualBaseIn (wittQuot p B)))
      (Spec.map (dualCatMap (wittQuotStructure t))) (Spec.map t)
      (Spec.map (wittDualBase p k)) := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (dualNumber_isPushout (wittQuotStructure t))
  simpa only [← Spec.map_comp] using h.paste_horiz (wittQuot_isPullback t)

private noncomputable def map_fiber {U Y S S₀ : Scheme.{u}} {t : Y ⟶ S} {v : U ⟶ S}
    (i : S₀ ⟶ S) (j : U ⟶ Y) (h : j ≫ t = v) :
    pullback v i ⟶ pullback t i :=
  pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _)
    (by rw [Category.assoc, h, pullback.condition])

private theorem map_fiber_fst {U Y S S₀ : Scheme.{u}} {t : Y ⟶ S} {v : U ⟶ S}
    (i : S₀ ⟶ S) (j : U ⟶ Y) (h : j ≫ t = v) :
    map_fiber i j h ≫ pullback.fst t i = pullback.fst v i ≫ j :=
  pullback.lift_fst _ _ _

private theorem map_fiber_snd {U Y S S₀ : Scheme.{u}} {t : Y ⟶ S} {v : U ⟶ S}
    (i : S₀ ⟶ S) (j : U ⟶ Y) (h : j ≫ t = v) :
    map_fiber i j h ≫ pullback.snd t i = pullback.snd v i :=
  pullback.lift_snd _ _ _

private theorem wittQuot_affine_natural {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B C : CommRingCat.{u}} {t : wittBase p k ⟶ B} {v : wittBase p k ⟶ C}
    (f : B ⟶ C) (hf : t ≫ f = v) :
    (wittQuot_isPullback v).isoPullback.hom ≫
        map_fiber (Spec.map (wittResidueHom p k)) (Spec.map f) (by rw [← Spec.map_comp, hf]) =
      Spec.map (residueCatMap p f) ≫ (wittQuot_isPullback t).isoPullback.hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, map_fiber_fst, IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_fst, ← Spec.map_comp, commute_residueCatMap]
  · simp only [Category.assoc, map_fiber_snd, IsPullback.isoPullback_hom_snd,
      ← Spec.map_comp, wittQuotStructure_natural f hf]

private theorem wittDual_affine_natural {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B C : CommRingCat.{u}} {t : wittBase p k ⟶ B} {v : wittBase p k ⟶ C}
    (f : B ⟶ C) (hf : t ≫ f = v) :
    (wittDual_isPullback v).isoPullback.hom ≫
        map_fiber (Spec.map (wittDualBase p k)) (Spec.map f) (by rw [← Spec.map_comp, hf]) =
      Spec.map (dualCatMap (residueCatMap p f)) ≫ (wittDual_isPullback t).isoPullback.hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, map_fiber_fst, IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_fst, ← Spec.map_comp]
    congr 1
    rw [← Category.assoc, commute_residueCatMap, Category.assoc, commute_dualCatMap]
  · simp only [Category.assoc, map_fiber_snd, IsPullback.isoPullback_hom_snd,
      ← Spec.map_comp, ← dualCatMap_comp, wittQuotStructure_natural f hf]

private theorem wittDual_difference_natural {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B C D E : CommRingCat.{u}} (t : wittBase p k ⟶ B) (v : wittBase p k ⟶ C)
    [Flat (Spec.map v)] (f g : D ⟶ B) (a : E ⟶ D) (b : B ⟶ C)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B))
    (d' : wittQuot p E ⟶ dualBase (wittQuot p C))
    (hd : ∀ x : D, (d (reduce p x)).fst = reduce p (g x) ∧
      residueMul p (witt_natCast_sq t) (d (reduce p x)).snd = f x - g x)
    (hd' : ∀ x : E, (d' (reduce p x)).fst = reduce p (b (g (a x))) ∧
      residueMul p (witt_natCast_sq v) (d' (reduce p x)).snd = b (f (a x)) - b (g (a x))) :
    d' = residueCatMap p a ≫ d ≫ dualCatMap (residueCatMap p b) := by
  apply CommRingCat.hom_ext
  exact ring_lift_difference_natural (witt_natCast_sq t) (witt_natCast_sq v)
    (affine_witt_mul_exact v) a.hom b.hom f.hom g.hom d.hom d'.hom hd hd'

private noncomputable def map_fiber_base {Y S T T' : Scheme.{u}}
    (t : Y ⟶ S) {i : T ⟶ S} {i' : T' ⟶ S} (b : T' ⟶ T) (hb : b ≫ i = i') :
    pullback t i' ⟶ pullback t i :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b)
    (by rw [Category.assoc, hb, pullback.condition])

private theorem map_fiber_base_fst {Y S T T' : Scheme.{u}}
    (t : Y ⟶ S) {i : T ⟶ S} {i' : T' ⟶ S} (b : T' ⟶ T) (hb : b ≫ i = i') :
    map_fiber_base t b hb ≫ pullback.fst t i = pullback.fst t i' :=
  pullback.lift_fst _ _ _

private theorem map_fiber_base_snd {Y S T T' : Scheme.{u}}
    (t : Y ⟶ S) {i : T ⟶ S} {i' : T' ⟶ S} (b : T' ⟶ T) (hb : b ≫ i = i') :
    map_fiber_base t b hb ≫ pullback.snd t i = pullback.snd t i' ≫ b :=
  pullback.lift_snd _ _ _

private theorem map_fiber_base_isPullback {Y S T T' : Scheme.{u}}
    (t : Y ⟶ S) {i : T ⟶ S} {i' : T' ⟶ S} (b : T' ⟶ T) (hb : b ≫ i = i') :
    IsPullback (map_fiber_base t b hb) (pullback.snd t i') (pullback.snd t i) b := by
  apply IsPullback.of_right _ (map_fiber_base_snd t b hb) (IsPullback.of_hasPullback t i)
  rw [map_fiber_base_fst, hb]
  exact IsPullback.of_hasPullback t i'

private theorem map_fiber_isPullback {Y Z S T : Scheme.{u}}
    {t : Y ⟶ S} {z : Z ⟶ S} (b : Z ⟶ Y) (hb : b ≫ t = z) (i : T ⟶ S) :
    IsPullback (map_fiber i b hb) (pullback.fst z i) (pullback.fst t i) b := by
  apply IsPullback.of_right _ (map_fiber_fst i b hb) (IsPullback.of_hasPullback t i).flip
  rw [map_fiber_snd, hb]
  exact (IsPullback.of_hasPullback z i).flip

private theorem map_fiber_base_natural {Y Z S T T' : Scheme.{u}}
    {t : Y ⟶ S} {z : Z ⟶ S} {i : T ⟶ S} {i' : T' ⟶ S}
    (b : T' ⟶ T) (hb : b ≫ i = i') (f : Z ⟶ Y) (hf : f ≫ t = z) :
    map_fiber i' f hf ≫ map_fiber_base t b hb =
      map_fiber_base z b hb ≫ map_fiber i f hf := by
  apply pullback.hom_ext
  · simp only [Category.assoc, map_fiber_base_fst, map_fiber_fst]
    rw [← Category.assoc, map_fiber_base_fst]
  · simp only [Category.assoc, map_fiber_base_snd, map_fiber_snd]
    rw [← Category.assoc, map_fiber_snd]

private theorem dualBase_split (K : CommRingCat.{u}) :
    dualBaseIn K ≫ dualBaseOut K = 𝟙 K := rfl

private theorem dualBaseOut_surjective (K : CommRingCat.{u}) :
    Function.Surjective (dualBaseOut K) :=
  fun x => ⟨dualIn x, rfl⟩

private theorem dualBaseOut_ker_sq (K : CommRingCat.{u}) :
    RingHom.ker (dualBaseOut K).hom ^ 2 = ⊥ :=
  TrivSqZeroExt.kerIdeal_sq K K

private noncomputable abbrev wittFiber {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] {Y : Scheme.{u}} (t : Y ⟶ Spec (wittBase p k)) :=
  pullback t (Spec.map (wittResidueHom p k))

private noncomputable abbrev wittDualFiber {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] {Y : Scheme.{u}} (t : Y ⟶ Spec (wittBase p k)) :=
  pullback t (Spec.map (wittDualBase p k))

private noncomputable def wittDualProjection {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] {Y : Scheme.{u}} (t : Y ⟶ Spec (wittBase p k)) :
    wittDualFiber t ⟶ wittFiber t :=
  map_fiber_base t (Spec.map (dualBaseIn (.of k))) (by rw [← Spec.map_comp])

private noncomputable def wittDualZero {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] {Y : Scheme.{u}} (t : Y ⟶ Spec (wittBase p k)) :
    wittFiber t ⟶ wittDualFiber t :=
  map_fiber_base t (Spec.map (dualBaseOut (.of k))) (by
    rw [← Spec.map_comp]
    change Spec.map ((wittResidueHom p k ≫ dualBaseIn (.of k)) ≫ dualBaseOut (.of k)) = _
    rw [Category.assoc, dualBase_split, Category.comp_id])

private theorem wittDualZero_surjective {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] {Y : Scheme.{u}} (t : Y ⟶ Spec (wittBase p k)) :
    Surjective (wittDualZero t) := by
  have hi : Surjective (Spec.map (dualBaseOut (.of k))) :=
    spec_surjective_of_square_zero _ (dualBaseOut_surjective _) (dualBaseOut_ker_sq _)
  change Surjective (map_fiber_base t (Spec.map (dualBaseOut (.of k))) _)
  exact MorphismProperty.of_isPullback (map_fiber_base_isPullback t _ _).flip hi

private theorem wittDualZero_comp_projection {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] {Y : Scheme.{u}} (t : Y ⟶ Spec (wittBase p k)) :
    wittDualZero t ≫ wittDualProjection t = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [wittDualZero, wittDualProjection, Category.assoc, map_fiber_base_fst,
      Category.id_comp]
  · simp only [wittDualZero, wittDualProjection, Category.assoc, map_fiber_base_snd,
      Category.id_comp]
    rw [← Category.assoc, map_fiber_base_snd, Category.assoc,
      ← Spec.map_comp, dualBase_split, Spec.map_id, Category.comp_id]

private theorem wittDualProjection_affine {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k] {B : CommRingCat.{u}}
    (t : wittBase p k ⟶ B) :
    (wittDual_isPullback t).isoPullback.hom ≫ wittDualProjection (Spec.map t) =
      Spec.map (dualBaseIn (wittQuot p B)) ≫ (wittQuot_isPullback t).isoPullback.hom := by
  apply pullback.hom_ext
  · simp only [wittDualProjection, Category.assoc, map_fiber_base_fst,
      IsPullback.isoPullback_hom_fst, ← Spec.map_comp]
  · simp only [wittDualProjection, Category.assoc, map_fiber_base_snd,
      IsPullback.isoPullback_hom_snd, ← Spec.map_comp, commute_dualCatMap]
    rw [← Category.assoc, IsPullback.isoPullback_hom_snd, ← Spec.map_comp]

private theorem commute_dualBaseOut {B C : CommRingCat.{u}} (f : B ⟶ C) :
    dualCatMap f ≫ dualBaseOut C = dualBaseOut B ≫ f :=
  rfl

private theorem wittDualZero_affine {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k] {B : CommRingCat.{u}}
    (t : wittBase p k ⟶ B) :
    (wittQuot_isPullback t).isoPullback.hom ≫ wittDualZero (Spec.map t) =
      Spec.map (dualBaseOut (wittQuot p B)) ≫ (wittDual_isPullback t).isoPullback.hom := by
  apply pullback.hom_ext
  · simp only [wittDualZero, Category.assoc, map_fiber_base_fst,
      IsPullback.isoPullback_hom_fst, ← Spec.map_comp, Category.assoc, dualBase_split,
      Category.comp_id]
  · simp only [wittDualZero, Category.assoc, map_fiber_base_snd,
      IsPullback.isoPullback_hom_snd, ← Spec.map_comp, commute_dualBaseOut]
    rw [← Category.assoc, IsPullback.isoPullback_hom_snd, ← Spec.map_comp]

private noncomputable def wittAffineDelta {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B D : CommRingCat.{u}} (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B)) :
    wittDualFiber (Spec.map t) ⟶ wittFiber (Spec.map a) :=
  (wittDual_isPullback t).isoPullback.inv ≫ Spec.map d ≫
    (wittQuot_isPullback a).isoPullback.hom

private theorem wittAffineDelta_over {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B D : CommRingCat.{u}} (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B))
    (hd : wittQuotStructure a ≫ d = wittQuotStructure t ≫ dualBaseIn (wittQuot p B)) :
    wittAffineDelta t a d ≫ pullback.snd (Spec.map a) (Spec.map (wittResidueHom p k)) =
      pullback.snd (Spec.map t) (Spec.map (wittDualBase p k)) ≫ Spec.map (dualBaseIn (.of k)) := by
  apply (cancel_epi (wittDual_isPullback t).isoPullback.hom).mp
  simp only [wittAffineDelta, Category.assoc, Iso.hom_inv_id_assoc,
    IsPullback.isoPullback_hom_snd, ← Spec.map_comp, hd]
  rw [← Category.assoc, IsPullback.isoPullback_hom_snd, ← Spec.map_comp, commute_dualCatMap]

private theorem wittAffineDelta_natural {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B C D E : CommRingCat.{u}} {t : wittBase p k ⟶ B} {v : wittBase p k ⟶ C}
    {a : wittBase p k ⟶ D} {a' : wittBase p k ⟶ E}
    (b : B ⟶ C) (hb : t ≫ b = v) (j : E ⟶ D) (hj : a' ≫ j = a)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B)) :
    map_fiber (Spec.map (wittDualBase p k)) (Spec.map b) (by rw [← Spec.map_comp, hb]) ≫
        wittAffineDelta t a d ≫
        map_fiber (Spec.map (wittResidueHom p k)) (Spec.map j) (by rw [← Spec.map_comp, hj]) =
      wittAffineDelta v a' (residueCatMap p j ≫ d ≫ dualCatMap (residueCatMap p b)) := by
  apply (cancel_epi (wittDual_isPullback v).isoPullback.hom).mp
  rw [← Category.assoc, wittDual_affine_natural b hb]
  simp only [wittAffineDelta, Category.assoc, Iso.hom_inv_id_assoc,
    wittQuot_affine_natural j hj]
  simp only [← Category.assoc, ← Spec.map_comp]

private theorem wittAffineDelta_zero {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B D : CommRingCat.{u}} (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D)
    (g : D ⟶ B) (hg : a ≫ g = t)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B))
    (hd : ∀ x : D, (d (reduce p x)).fst = reduce p (g x)) :
    wittDualZero (Spec.map t) ≫ wittAffineDelta t a d =
      map_fiber (Spec.map (wittResidueHom p k)) (Spec.map g) (by rw [← Spec.map_comp, hg]) := by
  have hf : d ≫ dualBaseOut _ = residueCatMap p g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hd y
  apply (cancel_epi (wittQuot_isPullback t).isoPullback.hom).mp
  rw [← Category.assoc, wittDualZero_affine, wittQuot_affine_natural g hg]
  simp only [wittAffineDelta, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← Spec.map_comp, hf]

private theorem wittAffineDelta_eq_iff {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B D : CommRingCat.{u}} (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D)
    (f g : D ⟶ B) (hg : a ≫ g = t)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B))
    (hd : ∀ x : D, (d (reduce p x)).fst = reduce p (g x) ∧
      residueMul p (witt_natCast_sq t) (d (reduce p x)).snd = f x - g x)
    [Flat (Spec.map t)] :
    wittAffineDelta t a d = wittDualProjection (Spec.map t) ≫
        map_fiber (Spec.map (wittResidueHom p k)) (Spec.map g) (by rw [← Spec.map_comp, hg]) ↔
      f = g := by
  have hk : wittAffineDelta t a (residueCatMap p g ≫ dualBaseIn _) =
      wittDualProjection (Spec.map t) ≫
        map_fiber (Spec.map (wittResidueHom p k)) (Spec.map g) (by rw [← Spec.map_comp, hg]) := by
    apply (cancel_epi (wittDual_isPullback t).isoPullback.hom).mp
    rw [← Category.assoc, wittDualProjection_affine]
    simp only [wittAffineDelta, Category.assoc, Iso.hom_inv_id_assoc,
      wittQuot_affine_natural g hg]
    rw [← Category.assoc, ← Spec.map_comp]
  rw [← hk]
  constructor
  · intro h
    have hh := congrArg (fun q => (wittDual_isPullback t).isoPullback.hom ≫ q) h
    simp only [wittAffineDelta, Iso.hom_inv_id_assoc] at hh
    have he : d = residueCatMap p g ≫ dualBaseIn _ :=
      Spec.map_injective ((cancel_mono (wittQuot_isPullback a).isoPullback.hom).mp hh)
    ext x
    apply sub_eq_zero.mp
    rw [← (hd x).2, he]
    exact map_zero _
  · rintro rfl
    have he : d = residueCatMap p f ≫ dualBaseIn _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply TrivSqZeroExt.ext
      · exact (hd y).1
      · change (d (reduce p y)).snd = 0
        apply residueMul_injective (witt_natCast_sq t) (affine_witt_mul_exact t)
        rw [(hd y).2, sub_self, map_zero]
    rw [he]

private theorem wittDual_correction {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B D : CommRingCat.{u}} (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D)
    (g : D ⟶ B) (hg : a ≫ g = t)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B))
    (ha : wittQuotStructure a ≫ d = wittQuotStructure t ≫ dualBaseIn _)
    (hd : ∀ x : D, (d (reduce p x)).fst = reduce p (g x)) :
    ∃ f : D ⟶ B, a ≫ f = t ∧ f ≫ wittReduce p B = g ≫ wittReduce p B ∧
      ∀ x : D, residueMul p (witt_natCast_sq t) (d (reduce p x)).snd = f x - g x := by
  obtain ⟨f, hf, _⟩ := ring_lift_correction (witt_natCast_sq t) g.hom d.hom hd
  refine ⟨CommRingCat.ofHom f, ?_, ?_, fun x => ?_⟩
  · ext x
    have hx : reduce p (a x) = wittQuotStructure a (wittResidue p k x) :=
      congrArg (fun m : wittBase p k ⟶ wittQuot p D => m x) (wittQuot_isPushout a).w
    have hz : (d (reduce p (a x))).snd = 0 := by
      rw [hx]
      exact congrArg TrivSqZeroExt.snd
        (congrArg (fun m : CommRingCat.of k ⟶ dualBase (wittQuot p B) =>
          m (wittResidue p k x)) ha)
    change f (a x) = t x
    rw [hf, hz, map_zero, add_zero]
    exact congrArg (fun m : wittBase p k ⟶ B => m x) hg
  · ext x
    change reduce p (f x) = reduce p (g x)
    rw [hf, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
      ((residueMul_range (witt_natCast_sq t) _).mp ⟨_, rfl⟩), add_zero]
  · change _ = f x - g x
    rw [hf, add_sub_cancel_left]

private theorem lift_affine_thickening {R B C : CommRingCat.{u}}
    (t : Spec B ⟶ Spec R) (q : B ⟶ C) (hq : Function.Surjective q)
    (hn : RingHom.ker q.hom ^ 2 = ⊥) {V : Scheme.{u}} [IsAffine V]
    (f : V ⟶ Spec R) [Smooth f] (g : Spec C ⟶ V)
    (hg : g ≫ f = Spec.map q ≫ t) :
    ∃ l : Spec B ⟶ V, l ≫ f = t ∧ Spec.map q ≫ l = g := by
  let a := Spec.preimage (V.isoSpec.inv ≫ f)
  let b := Spec.preimage t
  let g' := Spec.preimage (g ≫ V.isoSpec.hom)
  have hsm : Smooth (Spec.map a) := by
    dsimp only [a]
    rw [Spec.map_preimage]
    infer_instance
  have he : a ≫ g' = b ≫ q := by
    apply Spec.map_injective
    simpa [a, b, g'] using hg
  obtain ⟨l, hl, hl₀⟩ := affine_smooth_lift a b q g'
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hsm) hq ⟨2, hn⟩ he
  refine ⟨Spec.map l ≫ V.isoSpec.inv, ?_, ?_⟩
  · calc
      _ = Spec.map (a ≫ l) := by simp [a]
      _ = t := by simp [hl, b]
  · calc
      _ = Spec.map (l ≫ q) ≫ V.isoSpec.inv := by simp
      _ = g := by simp [hl₀, g']

private theorem lift_affine_base_change {R T B : CommRingCat.{u}}
    (r : R ⟶ T) (hr : Function.Surjective r)
    (hn : RingHom.ker r.hom ^ 2 = ⊥) (t : Spec B ⟶ Spec R)
    {V : Scheme.{u}} [IsAffine V] (f : V ⟶ Spec R) [Smooth f]
    (g : pullback t (Spec.map r) ⟶ V)
    (hg : g ≫ f = pullback.fst t (Spec.map r) ≫ t) :
    ∃ l : Spec B ⟶ V, l ≫ f = t ∧ pullback.fst t (Spec.map r) ≫ l = g := by
  obtain ⟨C, q, t₀, hp, hq, hnq⟩ := affine_residue_pushout r (Spec.preimage t) hr hn
  have hs : IsPullback (Spec.map q) (Spec.map t₀) t (Spec.map r) := by
    simpa only [Spec.map_preimage] using isPullback_SpecMap_of_isPushout _ _ _ _ hp
  let e := hs.isoPullback
  have he : e.hom ≫ pullback.fst t (Spec.map r) = Spec.map q := hs.isoPullback_hom_fst
  have hg' : (e.hom ≫ g) ≫ f = Spec.map q ≫ t := by
    simp only [Category.assoc, hg, ← Category.assoc e.hom, he]
  obtain ⟨l, hl, hl'⟩ := lift_affine_thickening t q hq hnq f (e.hom ≫ g) hg'
  refine ⟨l, hl, ?_⟩
  apply (cancel_epi e.hom).mp
  simpa only [← Category.assoc, he] using hl'

private noncomputable def restrict_fiber {U Y S S₀ : Scheme.{u}} (t : Y ⟶ S)
    (i : S₀ ⟶ S) (j : U ⟶ Y) : pullback (j ≫ t) i ⟶ pullback t i :=
  pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

-- Around every point of the source, the special-fiber map lifts.
private theorem exists_affine_local_lift {R T : CommRingCat.{u}}
    (r : R ⟶ T) (hr : Function.Surjective r)
    (hn : RingHom.ker r.hom ^ 2 = ⊥) {Y X : Scheme.{u}}
    (t : Y ⟶ Spec R) (f : X ⟶ Spec R) [Smooth f]
    (g : pullback t (Spec.map r) ⟶ X)
    (hg : g ≫ f = pullback.fst t (Spec.map r) ≫ t) (y : Y) :
    ∃ (B : CommRingCat.{u}) (j : Spec B ⟶ Y), IsOpenImmersion j ∧
      y ∈ Set.range j ∧ ∃ l : Spec B ⟶ X, l ≫ f = j ≫ t ∧
        pullback.fst (j ≫ t) (Spec.map r) ≫ l = restrict_fiber t (Spec.map r) j ≫ g := by
  let i := Spec.map r
  let π := pullback.fst t i
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective r hr
  have : Surjective i := spec_surjective_of_square_zero r hr hn
  have : IsClosedImmersion π := inferInstanceAs (IsClosedImmersion (pullback.fst t i))
  have : Surjective π := inferInstanceAs (Surjective (pullback.fst t i))
  obtain ⟨y₀, hy₀⟩ := π.surjective y
  obtain ⟨v, z, hz⟩ := X.affineCover.exists_eq (g y₀)
  let V := X.affineCover.X v
  let k : V ⟶ X := X.affineCover.f v
  have : IsAffine V := inferInstanceAs (IsAffine (X.affineCover.X v))
  have : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion (X.affineCover.f v))
  let W : Set Y := (π '' (g ⁻¹' (Set.range k)ᶜ))ᶜ
  have hW : IsOpen W := isOpen_compl_iff.mpr
    (π.isClosedEmbedding.isClosedMap _ (k.isOpenEmbedding.isOpen_range.isClosed_compl.preimage
      g.continuous))
  have hyW : y ∈ W := by
    rintro ⟨y₁, hy₁, he⟩
    have : y₁ = y₀ := π.isClosedEmbedding.injective (he.trans hy₀.symm)
    subst y₁
    exact hy₁ ⟨z, hz⟩
  obtain ⟨_, ⟨U', hU, rfl⟩, hyU, hUW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyW hW
  let U : Y.Opens := U'
  have : IsAffine U := hU
  let j : Spec Γ(U, ⊤) ⟶ Y := U.toScheme.isoSpec.inv ≫ U.ι
  let v₀ := restrict_fiber t i j
  have hv₀ : v₀ ≫ π = pullback.fst (j ≫ t) i ≫ j := pullback.lift_fst _ _ _
  have hj : Set.range j = U := by
    change Set.range (U.ι ∘ U.toScheme.isoSpec.inv) = U
    rw [Set.range_comp, U.toScheme.isoSpec.inv.surjective.range_eq,
      Set.image_univ, U.range_ι]
  have hsub : Set.range (v₀ ≫ g) ⊆ Set.range k := by
    rintro _ ⟨a, rfl⟩
    by_contra hbad
    have ha : π (v₀ a) = j (pullback.fst (j ≫ t) i a) :=
      congrArg (fun m => m a) hv₀
    have hin : π (v₀ a) ∈ W := hUW (by rw [ha, ← hj]; exact Set.mem_range_self _)
    exact hin ⟨v₀ a, hbad, rfl⟩
  let g' := IsOpenImmersion.lift k (v₀ ≫ g) hsub
  have hcomp : g' ≫ k ≫ f = pullback.fst (j ≫ t) i ≫ (j ≫ t) := by
    calc
      g' ≫ k ≫ f = (v₀ ≫ g) ≫ f := by
        rw [← Category.assoc, IsOpenImmersion.lift_fac]
      _ = (v₀ ≫ π) ≫ t := by simpa only [Category.assoc] using congrArg (v₀ ≫ ·) hg
      _ = pullback.fst (j ≫ t) i ≫ (j ≫ t) := by
        exact (congrArg (· ≫ t) hv₀).trans (Category.assoc _ _ _)
  obtain ⟨l, hl, hl₀⟩ := lift_affine_base_change r hr hn (j ≫ t) (k ≫ f) g' hcomp
  refine ⟨_, j, inferInstanceAs (IsOpenImmersion (_ ≫ _)), hj.symm ▸ hyU, l ≫ k, ?_, ?_⟩
  · simpa only [Category.assoc] using hl
  · rw [← Category.assoc, hl₀, IsOpenImmersion.lift_fac]

set_option maxHeartbeats 500000 in
private theorem exists_affine_cover_lift {R T : CommRingCat.{u}}
    (r : R ⟶ T) (hr : Function.Surjective r)
    (hn : RingHom.ker r.hom ^ 2 = ⊥) {Y X : Scheme.{u}} [CompactSpace Y]
    (t : Y ⟶ Spec R) (f : X ⟶ Spec R) [Smooth f]
    (g : pullback t (Spec.map r) ⟶ X)
    (hg : g ≫ f = pullback.fst t (Spec.map r) ≫ t) :
    ∃ (𝒰 : Scheme.OpenCover.{u} Y) (_ : Fintype 𝒰.I₀), (∀ a, IsAffine (𝒰.X a)) ∧
      ∃ l : ∀ a, 𝒰.X a ⟶ X, ∀ a, l a ≫ f = 𝒰.f a ≫ t ∧
        pullback.fst (𝒰.f a ≫ t) (Spec.map r) ≫ l a =
          restrict_fiber t (Spec.map r) (𝒰.f a) ≫ g := by
  choose B j hj hmem l hl hl₀ using exists_affine_local_lift r hr hn t f g hg
  let 𝒰 : Scheme.OpenCover.{u} Y := Scheme.Cover.mkOfCovers Y (fun y => Spec (B y)) j
    (fun y => ⟨y, hmem y⟩) hj
  refine ⟨𝒰.finiteSubcover, inferInstance, ?_, ?_⟩
  · intro a
    change IsAffine (Spec (B (𝒰.idx a.1)))
    exact inferInstanceAs (IsAffine (Spec (B _)))
  · refine ⟨fun a => l (𝒰.idx a.1), ?_⟩
    intro a
    let b : Y := 𝒰.idx a.1
    change l b ≫ f = j b ≫ t ∧ pullback.fst (j b ≫ t) (Spec.map r) ≫ l b =
      restrict_fiber t (Spec.map r) (j b) ≫ g
    exact ⟨hl b, hl₀ b⟩

private theorem glue_compatible_lifts {X Y S S₀ : Scheme.{u}}
    (i : S₀ ⟶ S) (t : Y ⟶ S) (f : X ⟶ S) (g : pullback t i ⟶ X)
    (𝒰 : Y.OpenCover) (l : ∀ a, 𝒰.X a ⟶ X)
    (hl : ∀ a, l a ≫ f = 𝒰.f a ≫ t)
    (hl₀ : ∀ a, pullback.fst (𝒰.f a ≫ t) i ≫ l a = restrict_fiber t i (𝒰.f a) ≫ g)
    (hcompat : ∀ a b, pullback.fst (𝒰.f a) (𝒰.f b) ≫ l a = pullback.snd _ _ ≫ l b) :
    ∃ L : Y ⟶ X, L ≫ f = t ∧ pullback.fst t i ≫ L = g := by
  let L := 𝒰.glueMorphisms l hcompat
  have hL (a : 𝒰.I₀) : 𝒰.f a ≫ L = l a := 𝒰.ι_glueMorphisms l hcompat a
  refine ⟨L, 𝒰.hom_ext _ _ (fun a => ?_), ?_⟩
  · rw [← Category.assoc, hL, hl]
  · let π := pullback.fst t i
    apply (𝒰.pullback₁ π).hom_ext
    intro a
    let j := 𝒰.f a
    let s₁ := pullback.fst π j
    let s₂ := pullback.snd π j
    have hs : s₁ ≫ π = s₂ ≫ j := pullback.condition
    let q : pullback π j ⟶ pullback (j ≫ t) i :=
      pullback.lift s₂ (s₁ ≫ pullback.snd t i) (by
        rw [Category.assoc, ← Category.assoc s₂, ← hs, Category.assoc,
          pullback.condition])
    have hq₁ : q ≫ pullback.fst (j ≫ t) i = s₂ := pullback.lift_fst _ _ _
    have hq₂ : q ≫ restrict_fiber t i j = s₁ := by
      apply pullback.hom_ext
      · simpa only [restrict_fiber, Category.assoc, pullback.lift_fst, ← Category.assoc q,
          hq₁] using hs.symm
      · simp only [restrict_fiber, Category.assoc, pullback.lift_snd, q]
    change s₁ ≫ π ≫ L = s₁ ≫ g
    calc
      s₁ ≫ π ≫ L = s₂ ≫ l a := by
        rw [← Category.assoc, hs, Category.assoc]
        exact congrArg (s₂ ≫ ·) (hL a)
      _ = q ≫ (pullback.fst (j ≫ t) i ≫ l a) := by
        rw [← Category.assoc, hq₁]
      _ = s₁ ≫ g := by rw [hl₀ a, ← Category.assoc, hq₂]

open scoped TensorProduct in
private theorem isReduced_smooth_algebra {K B : Type u} [Field K] [CommRing B]
    [Algebra K B] [Algebra.Smooth K B] : _root_.IsReduced B := by
  constructor
  intro x hx
  by_contra hne
  let I : Ideal B := (Submodule.span B {x}).annihilator
  have hI : I ≠ ⊤ := by
    intro h
    apply hne
    have h₁ : (1 : B) ∈ I := by rw [h]; exact Submodule.mem_top
    simpa only [one_smul] using (Submodule.mem_annihilator_span_singleton x 1).mp h₁
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  let : m.IsMaximal := hm
  obtain ⟨s, hsm, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := m)
  let P := MvPolynomial (Fin n) K
  let T := Localization.Away s
  let L := FractionRing P
  have : Algebra.Etale P T := inferInstanceAs (Algebra.Etale (MvPolynomial (Fin n) K) (Localization.Away s))
  have : Module.Flat P T := inferInstance
  have : _root_.IsReduced (L ⊗[P] T) := Algebra.FormallyUnramified.isReduced_of_field L _
  have : _root_.IsReduced T :=
    isReduced_of_injective (Algebra.TensorProduct.includeRight (R := P) (A := L) (B := T))
      (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective P L))
  have hz : algebraMap B T x = 0 := (hx.map (algebraMap B T)).eq_zero
  obtain ⟨N, hN⟩ := IsLocalization.Away.exists_of_eq s (hz.trans (map_zero _).symm)
  apply hsm
  exact hm.isPrime.mem_of_pow_mem N (hIm ((Submodule.mem_annihilator_span_singleton x (s ^ N)).mpr
    (by simpa only [smul_eq_mul, mul_zero] using hN)))

private theorem isReduced_smooth_over_field {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [Smooth f] : AlgebraicGeometry.IsReduced Y := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover Y Y.affineCover).mpr
  intro a
  let U := Y.affineCover.X a
  let g := U.isoSpec.inv ≫ Y.affineCover.f a ≫ f
  have : Smooth g := inferInstanceAs (Smooth (U.isoSpec.inv ≫ Y.affineCover.f a ≫ f))
  let b := Spec.preimage g
  have hb : b.hom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    (by rw [Spec.map_preimage]; exact ‹Smooth g›)
  let : Algebra K Γ(U, ⊤) := b.hom.toAlgebra
  have : Algebra.Smooth K Γ(U, ⊤) := (RingHom.smooth_algebraMap (R := K)).mp hb
  have : _root_.IsReduced Γ(U, ⊤) := isReduced_smooth_algebra (K := K)
  exact isReduced_of_isAffine_isReduced (X := U)

private theorem proper_field_global_sections {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProper f] [PreconnectedSpace Y] [AlgebraicGeometry.IsReduced Y]
    (e : Spec (.of K) ⟶ Y) (he : e ≫ f = 𝟙 _) :
    Function.Bijective ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom := by
  let F := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  let E := e.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom
  have hFE : F ≫ E = 𝟙 _ := by
    dsimp only [F, E]
    rw [Category.assoc, ← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, he]
    simp
  have hEF : Function.LeftInverse E.hom F.hom :=
    fun z => congrArg (fun q : CommRingCat.of K ⟶ CommRingCat.of K => q z) hFE
  have hi : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  let : Algebra K Γ(Y, ⊤) := F.hom.toAlgebra
  have : Algebra.IsIntegral K Γ(Y, ⊤) := algebraMap_isIntegral_iff.mp hi
  have : CompactSpace Y := (quasiCompact_iff_compactSpace f).mp inferInstance
  refine ⟨hEF.injective, ?_⟩
  intro x
  let T := Algebra.adjoin K ({x} : Set Γ(Y, ⊤))
  let v : CommRingCat.of T ⟶ Γ(Y, ⊤) := CommRingCat.ofHom T.val.toRingHom
  let g := Y.toSpecΓ ≫ Spec.map v
  have : IsDominant g := by
    apply isDominant_of_of_appTop_injective
    change Function.Injective ((Spec.map v).appTop ≫ Y.toSpecΓ.appTop)
    rw [Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]
    exact Subtype.val_injective.comp (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
  have : Module.Finite K T := Algebra.finite_adjoin_simple_of_isIntegral
    (Algebra.IsIntegral.isIntegral x)
  have : IsArtinianRing T := IsArtinianRing.of_finite K T
  have : PreconnectedSpace (PrimeSpectrum T) := g.denseRange.preconnectedSpace g.continuous
  have : Subsingleton (PrimeSpectrum T) := subsingleton_of_preconnected_totallyDisconnected
  let Ev : T →+* K := E.hom.comp T.val.toRingHom
  have : Nontrivial T := Ev.domain_nontrivial
  have : _root_.IsReduced T := isReduced_of_injective T.val Subtype.val_injective
  let : Field T := (PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp inferInstance).toField
  let x' : T := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hx' : algebraMap K T (E x) = x' := by
    apply Ev.injective
    exact hEF (E x)
  exact ⟨E x, congrArg (fun y : T => (y : Γ(Y, ⊤))) hx'⟩

private theorem smooth_proper_section_appTop_injective {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [Smooth f] [IsProper f] [GeometricallyConnected f]
    (e : Spec (.of K) ⟶ Y) (he : e ≫ f = 𝟙 _) : Function.Injective e.appTop := by
  have : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : AlgebraicGeometry.IsReduced Y := isReduced_smooth_over_field f
  have h := proper_field_global_sections f e he
  have hsurj : Function.Surjective f.appTop := by
    intro y
    obtain ⟨x, hx⟩ := h.surjective y
    exact ⟨(Scheme.ΓSpecIso (.of K)).inv x, hx⟩
  have hs : f.appTop ≫ e.appTop = 𝟙 _ := by rw [← Scheme.Hom.comp_appTop, he]; simp
  have hle : Function.LeftInverse e.appTop f.appTop :=
    fun x => congrArg (fun ψ : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of K), ⊤) => ψ x) hs
  intro a b hab
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  rw [hle, hle] at hab
  rw [hab]

-- Under flat affine base change the structure map still induces an
-- epimorphism on global sections.
private theorem proper_field_baseChange_appTop_epi {K : Type u} [Field K]
    {Y T : Scheme.{u}} [IsAffine T] (f : Y ⟶ Spec (.of K))
    [Smooth f] [IsProper f] [GeometricallyConnected f]
    (e : Spec (.of K) ⟶ Y) (he : e ≫ f = 𝟙 _)
    (b : T ⟶ Spec (.of K)) [Flat b] :
    Epi (pullback.snd f b).appTop := by
  have : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : AlgebraicGeometry.IsReduced Y := isReduced_smooth_over_field f
  have : CompactSpace Y := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : QuasiSeparatedSpace Y := (quasiSeparated_iff_quasiSeparatedSpace f).mp inferInstance
  have h := proper_field_global_sections f e he
  have hs : Function.Surjective f.appTop := by
    intro y
    obtain ⟨x, hx⟩ := h.surjective y
    exact ⟨(Scheme.ΓSpecIso (.of K)).inv x, hx⟩
  let : Epi f.appTop := ConcreteCategory.epi_of_surjective _ hs
  let hp := IsPullback.of_hasPullback f b
  have hT : (⊤ : T.Opens) ≤ b ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) := by simp
  have hY : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) := by simp
  have hP : (⊤ : (pullback f b).Opens) =
      pullback.fst f b ⁻¹ᵁ (⊤ : Y.Opens) ⊓ pullback.snd f b ⁻¹ᵁ (⊤ : T.Opens) := by simp
  have hi := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right hp hT hY hP
    (isAffineOpen_top _) (isAffineOpen_top _) isCompact_univ isQuasiSeparated_univ
  have hp' : IsPushout f.appTop b.appTop (pullback.fst f b).appTop
      (pullback.snd f b).appTop := by
    have eq {M N : Scheme.{u}} (m : M ⟶ N) (h : (⊤ : M.Opens) ≤ m ⁻¹ᵁ ⊤) :
        m.appLE ⊤ ⊤ h = m.appTop := Scheme.Hom.appLE_eq_app m (U := ⊤)
    simpa only [eq] using (isIso_pushoutSection_iff hp hT hY hP).mp hi
  exact hp'.epi_inr_of_epi

private theorem affine_range_rigidity {Y T X V : Scheme.{u}}
    (b : Y ⟶ T) [Epi b.appTop] (q : T ⟶ Y) (hq : q ≫ b = 𝟙 T)
    (v : V ⟶ X) [IsOpenImmersion v] [IsAffine V]
    (g h : Y ⟶ X) (hg : Set.range g ⊆ Set.range v) (hh : Set.range h ⊆ Set.range v)
    (he : q ≫ g = q ≫ h) : g = h := by
  let g' := IsOpenImmersion.lift v g hg
  let h' := IsOpenImmersion.lift v h hh
  have hge : g' ≫ v = g := IsOpenImmersion.lift_fac _ _ _
  have hhe : h' ≫ v = h := IsOpenImmersion.lift_fac _ _ _
  have hp : q ≫ g' = q ≫ h' := by
    apply (cancel_mono v).mp
    simpa only [Category.assoc, hge, hhe] using he
  have hs : b.appTop ≫ q.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hq]
    simp
  have hg'h' : g' = h' := by
    apply ext_of_isAffine
    have hsplit : q.appTop ≫ b.appTop = 𝟙 _ := by
      apply (cancel_epi b.appTop).mp
      rw [← Category.assoc, hs, Category.id_comp, Category.comp_id]
    have hh := congrArg (fun m : T ⟶ V => m.appTop ≫ b.appTop) hp
    simpa only [Scheme.Hom.comp_appTop, Category.assoc, hsplit, Category.comp_id] using hh
  exact hge.symm.trans ((congrArg (· ≫ v) hg'h').trans hhe)

private theorem map_fiber_comp {U V Y S S₀ : Scheme.{u}}
    {t : Y ⟶ S} {v : V ⟶ S} {u₀ : U ⟶ S}
    (i : S₀ ⟶ S) (g : U ⟶ V) (f : V ⟶ Y)
    (hg : g ≫ v = u₀) (hf : f ≫ t = v) :
    map_fiber i g hg ≫ map_fiber i f hf =
      map_fiber i (g ≫ f) (by rw [Category.assoc, hf, hg]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, map_fiber_fst]
    rw [← Category.assoc, map_fiber_fst, Category.assoc]
  · simp only [Category.assoc, map_fiber_snd]

private theorem map_fiber_id {Y S S₀ : Scheme.{u}} (t : Y ⟶ S) (i : S₀ ⟶ S) :
    map_fiber (t := t) i (𝟙 Y) (Category.id_comp t) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [map_fiber_fst, Category.id_comp, Category.comp_id]
  · simp only [map_fiber_snd, Category.id_comp]

private theorem wittAffine_reduction_eq {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B D : CommRingCat.{u}} (t : wittBase p k ⟶ B)
    (f g : D ⟶ B) :
    pullback.fst (Spec.map t) (Spec.map (wittResidueHom p k)) ≫ Spec.map f =
      pullback.fst (Spec.map t) (Spec.map (wittResidueHom p k)) ≫ Spec.map g ↔
    f ≫ wittReduce p B = g ≫ wittReduce p B := by
  rw [← cancel_epi (wittQuot_isPullback t).isoPullback.hom]
  simp only [← Category.assoc, IsPullback.isoPullback_hom_fst, ← Spec.map_comp]
  exact ⟨fun h => Spec.map_injective h, congrArg Spec.map⟩

private theorem map_fiber_isOpenImmersion {U Y S T : Scheme.{u}}
    {u₀ : U ⟶ S} {t : Y ⟶ S} (i : T ⟶ S)
    (f : U ⟶ Y) (hf : f ≫ t = u₀) [IsOpenImmersion f] :
    IsOpenImmersion (map_fiber i f hf) := by
  exact MorphismProperty.of_isPullback (map_fiber_isPullback f hf i).flip inferInstance

private noncomputable abbrev fiber_openCover {Y S T : Scheme.{u}} (t : Y ⟶ S)
    (i : T ⟶ S) (𝒰 : Y.OpenCover) : (pullback t i).OpenCover :=
  Scheme.Cover.copy (P := @IsOpenImmersion) (𝒰.pullback₁ (pullback.fst t i))
    𝒰.I₀ (fun a => pullback (𝒰.f a ≫ t) i)
    (fun a => map_fiber i (𝒰.f a) rfl) (Equiv.refl _)
    (fun a => (map_fiber_isPullback (𝒰.f a) rfl i).isoPullback)
    (fun a => (map_fiber_isPullback (𝒰.f a) rfl i).isoPullback_hom_fst.symm)

private theorem split_thickening_pointed_ext {K : Type u} [Field K]
    {Y Z T X : Scheme.{u}} [IsAffine T] (f : Y ⟶ Spec (.of K))
    [Smooth f] [IsProper f] [GeometricallyConnected f]
    (b : T ⟶ Spec (.of K)) [Flat b] (s : Z ⟶ T) (π : Z ⟶ Y)
    (hp : IsPullback π s f b)
    (q : Spec (.of K) ⟶ Y) (hq : q ≫ f = 𝟙 _)
    (q' : T ⟶ Z) (hq' : q' ≫ s = 𝟙 _)
    (j : Y ⟶ Z) [Surjective j] (g h : Z ⟶ X)
    (a : Spec (.of K) ⟶ X) (hg : j ≫ g = f ≫ a) (hh : j ≫ h = f ≫ a)
    (he : q' ≫ g = q' ≫ h) : g = h := by
  have : Epi (pullback.snd f b).appTop := proper_field_baseChange_appTop_epi f q hq b
  have hs : s.appTop = (pullback.snd f b).appTop ≫ hp.isoPullback.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, hp.isoPullback_hom_snd]
  have : IsIso hp.isoPullback.hom.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map hp.isoPullback.hom.op))
  have : Epi s.appTop := hs ▸ inferInstance
  let x := a (IsLocalRing.closedPoint K)
  let 𝒰 := X.affineCover
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  have hr (l : Z ⟶ X) (hl : j ≫ l = f ≫ a) : Set.range l ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (show Function.Surjective j from ‹Surjective j›.1) z
    have hval : l (j w) = a (f w) := by
      exact congrArg (fun m : Y ⟶ X => m w) hl
    rw [hval, Subsingleton.elim (f w) (IsLocalRing.closedPoint K)]
    exact ⟨y, hy⟩
  exact affine_range_rigidity s q' hq' (𝒰.f i) g h (hr g hg) (hr h hh) he

open MonoidalCategory CartesianMonoidalCategory in
open scoped MonObj in
private theorem group_split_thickening_pointed_ext {K : Type u} [Field K]
    {Y Z T : Scheme.{u}} [IsAffine T] (f : Y ⟶ Spec (.of K))
    [Smooth f] [IsProper f] [GeometricallyConnected f]
    (b : T ⟶ Spec (.of K)) [Flat b] (s : Z ⟶ T) (π : Z ⟶ Y)
    (hp : IsPullback π s f b)
    (q : Spec (.of K) ⟶ Y) (hq : q ≫ f = 𝟙 _)
    (q' : T ⟶ Z) (hq' : q' ≫ s = 𝟙 _)
    (j : Y ⟶ Z) [Surjective j] (hj : j ≫ s ≫ b = f)
    (A : Over (Spec (.of K))) [GrpObj A] (g h : Over.mk (s ≫ b) ⟶ A)
    (hred : j ≫ g.left = j ≫ h.left) (he : q' ≫ g.left = q' ≫ h.left) :
    g = h := by
  let j₀ : Over.mk f ⟶ Over.mk (s ≫ b) := Over.homMk j hj
  let q₀ : Over.mk b ⟶ Over.mk (s ≫ b) :=
    Over.homMk q' (by
      change q' ≫ s ≫ b = b
      rw [← Category.assoc, hq', Category.id_comp])
  have hone {W : Scheme.{u}} (w : W ⟶ Spec (.of K)) :
      (1 : Over.mk w ⟶ A).left = w ≫ (η[A]).left := by
    change (toUnit (Over.mk w) ≫ η[A]).left = _
    rw [Over.comp_left]
    rfl
  have hred' : j₀ ≫ (g / h) = 1 := by
    rw [GrpObj.comp_div, show j₀ ≫ g = j₀ ≫ h from Over.OverMorphism.ext hred,
      div_self']
  have he' : q₀ ≫ (g / h) = 1 := by
    rw [GrpObj.comp_div, show q₀ ≫ g = q₀ ≫ h from Over.OverMorphism.ext he,
      div_self']
  have hv := congrArg (fun m : Over.mk f ⟶ A => m.left) hred'
  have hqv := congrArg (fun m : Over.mk b ⟶ A => m.left) he'
  have hzero : j ≫ (1 : Over.mk (s ≫ b) ⟶ A).left = f ≫ (η[A]).left := by
    rw [hone, ← Category.assoc, hj]
  have htriv : g / h = 1 := by
    apply Over.OverMorphism.ext
    exact split_thickening_pointed_ext f b s π hp q hq q' hq' j _ _ (η[A]).left
      (hv.trans (hone f)) hzero
      (hqv.trans (by simp only [hone, ← Category.assoc, hq', Category.id_comp]))
  exact div_eq_one.mp htriv

private theorem witt_fiber_pointwise_eq {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] {Y X : Scheme.{u}}
    (t : Y ⟶ Spec (wittBase p k)) (g h : Y ⟶ X)
    (he : pullback.fst t (Spec.map (wittResidueHom p k)) ≫ g =
      pullback.fst t (Spec.map (wittResidueHom p k)) ≫ h) (y : Y) : g y = h y := by
  let i := Spec.map (wittResidueHom p k)
  have : Surjective i := spec_surjective_of_square_zero _
    (wittResidue_surjective p k) (wittResidue_ker_sq p k)
  obtain ⟨z, rfl⟩ := (pullback.fst t i).surjective y
  exact congrArg (fun m : wittFiber t ⟶ X => m z) he

private theorem affine_chart_range {Y X : Scheme.{u}} (g h : Y ⟶ X)
    (hgh : ∀ y : Y, g y = h y) (y : Y) :
    ∃ (B D : CommRingCat.{u}) (j : Spec B ⟶ Y) (v : Spec D ⟶ X),
      IsOpenImmersion j ∧ IsOpenImmersion v ∧ y ∈ Set.range j ∧
      Set.range (j ≫ g) ⊆ Set.range v ∧ Set.range (j ≫ h) ⊆ Set.range v := by
  obtain ⟨a, z, hz⟩ := X.affineCover.exists_eq (g y)
  let V := X.affineCover.X a
  let v := V.isoSpec.inv ≫ X.affineCover.f a
  have hv : g y ∈ Set.range v := ⟨V.isoSpec.hom z, by simpa [v] using hz⟩
  let W := g ⁻¹' Set.range v
  have hW : IsOpen W := v.isOpenEmbedding.isOpen_range.preimage g.continuous
  obtain ⟨_, ⟨U', hU, rfl⟩, hy, hUW⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hv hW
  let U : Y.Opens := U'
  let : IsAffine U := hU
  let j := U.toScheme.isoSpec.inv ≫ U.ι
  have hj : Set.range j = U := by
    change Set.range (U.ι ∘ U.toScheme.isoSpec.inv) = U
    rw [Set.range_comp, U.toScheme.isoSpec.inv.surjective.range_eq, Set.image_univ, U.range_ι]
  refine ⟨_, _, j, v, inferInstance, inferInstance, hj.symm ▸ hy, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact hUW (hj ▸ Set.mem_range_self w)
  · rintro _ ⟨w, rfl⟩
    change h (j w) ∈ Set.range v
    rw [← hgh]
    exact hUW (hj ▸ Set.mem_range_self w)

private theorem wittAffine_compare {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k]
    {B D : CommRingCat.{u}} (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D)
    (f g : D ⟶ B) (hf : a ≫ f = t) (hg : a ≫ g = t)
    (hfg : pullback.fst (Spec.map t) (Spec.map (wittResidueHom p k)) ≫ Spec.map f =
      pullback.fst (Spec.map t) (Spec.map (wittResidueHom p k)) ≫ Spec.map g)
    [Flat (Spec.map t)] :
    ∃ d : wittQuot p D ⟶ dualBase (wittQuot p B),
      (∀ x : D, (d (reduce p x)).fst = reduce p (g x) ∧
        residueMul p (witt_natCast_sq t) (d (reduce p x)).snd = f x - g x) ∧
      wittAffineDelta t a d ≫ pullback.snd (Spec.map a) (Spec.map (wittResidueHom p k)) =
        pullback.snd (Spec.map t) (Spec.map (wittDualBase p k)) ≫ Spec.map (dualBaseIn (.of k)) ∧
      wittDualZero (Spec.map t) ≫ wittAffineDelta t a d =
        map_fiber (Spec.map (wittResidueHom p k)) (Spec.map g) (by rw [← Spec.map_comp, hg]) := by
  obtain ⟨d, ha, hd⟩ := wittDual_difference t a f g hf hg ((wittAffine_reduction_eq t f g).mp hfg)
  exact ⟨d, hd, wittAffineDelta_over t a d ha, wittAffineDelta_zero t a g hg d (fun x => (hd x).1)⟩


section WittComparison

variable {p : ℕ} [Fact p.Prime]
variable {k : Type u} [Field k] [CharP k p] [PerfectField k]

private noncomputable abbrev wittSpec (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] :=
  Spec (wittBase p k)

private noncomputable abbrev wittClosed (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] :=
  Spec.map (wittResidueHom p k)

private noncomputable abbrev wittDualClosed (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] :=
  Spec.map (wittDualBase p k)

private noncomputable abbrev wittFiberMap {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t) :=
  map_fiber (wittClosed p k) f hf

private noncomputable abbrev wittDualMap {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t) :=
  map_fiber (wittDualClosed p k) f hf

private theorem wittDualMap_zero {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t) :
    wittDualMap f hf ≫ wittDualProjection s = wittDualProjection t ≫ wittFiberMap f hf :=
  map_fiber_base_natural _ _ f hf

private theorem wittZero_natural {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t) :
    wittFiberMap f hf ≫ wittDualZero s = wittDualZero t ≫ wittDualMap f hf :=
  map_fiber_base_natural _ _ f hf

private theorem wittFiberMap_congr {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} {f g : Y ⟶ Z}
    (hf : f ≫ s = t) (hg : g ≫ s = t) (e : f = g) :
    wittFiberMap f hf = wittFiberMap g hg := by
  subst g
  rfl

private theorem spec_preimage_comp {B C D : CommRingCat.{u}} (f : Spec B ⟶ Spec C)
    (g : Spec C ⟶ Spec D) : Spec.preimage (f ≫ g) = Spec.preimage g ≫ Spec.preimage f := by
  apply Spec.map_injective
  simp [Spec.map_comp]

private structure WittAffineChart {B : CommRingCat.{u}} {X : Scheme.{u}}
    (t : wittBase p k ⟶ B) (s : X ⟶ wittSpec p k) (g₁ g₂ : Spec B ⟶ X) where
  D : CommRingCat.{u}
  v : Spec D ⟶ X
  openImm : IsOpenImmersion v
  f₁ : D ⟶ B
  f₂ : D ⟶ B
  fac₁ : Spec.map f₁ ≫ v = g₁
  fac₂ : Spec.map f₂ ≫ v = g₂
  over₁ : Spec.map f₁ ≫ v ≫ s = Spec.map t
  over₂ : Spec.map f₂ ≫ v ≫ s = Spec.map t


private noncomputable def WittAffineChart.ofRange {B : CommRingCat.{u}} {X : Scheme.{u}}
    {t : wittBase p k ⟶ B} {s : X ⟶ wittSpec p k} {g h : Spec B ⟶ X}
    (hg : g ≫ s = Spec.map t) (hh : h ≫ s = Spec.map t)
    {D : CommRingCat.{u}} (v : Spec D ⟶ X) [IsOpenImmersion v]
    (h₁ : Set.range g ⊆ Set.range v) (h₂ : Set.range h ⊆ Set.range v) :
    WittAffineChart t s g h := by
  let g' := IsOpenImmersion.lift v g h₁
  let h' := IsOpenImmersion.lift v h h₂
  refine ⟨D, v, inferInstance, Spec.preimage g', Spec.preimage h', ?_, ?_, ?_, ?_⟩
  · simp [g']
  · simp [h']
  · simpa only [Spec.map_preimage, ← Category.assoc, g', IsOpenImmersion.lift_fac] using hg
  · simpa only [Spec.map_preimage, ← Category.assoc, h', IsOpenImmersion.lift_fac] using hh

variable {B C : CommRingCat.{u}} {X : Scheme.{u}}
variable {t : wittBase p k ⟶ B} {t' : wittBase p k ⟶ C}
variable {s : X ⟶ wittSpec p k} {g h : Spec B ⟶ X}

private noncomputable abbrev WittAffineChart.a (c : WittAffineChart t s g h) :=
  Spec.preimage (c.v ≫ s)

private theorem WittAffineChart.a₁ (c : WittAffineChart t s g h) : c.a ≫ c.f₁ = t := by
  apply Spec.map_injective
  simpa only [Spec.map_comp, Spec.map_preimage, WittAffineChart.a] using c.over₁

private theorem WittAffineChart.a₂ (c : WittAffineChart t s g h) : c.a ≫ c.f₂ = t := by
  apply Spec.map_injective
  simpa only [Spec.map_comp, Spec.map_preimage, WittAffineChart.a] using c.over₂

private theorem WittAffineChart.reduction (c : WittAffineChart t s g h)
    (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :
    pullback.fst (Spec.map t) (wittClosed p k) ≫ Spec.map c.f₁ =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ Spec.map c.f₂ := by
  letI := c.openImm
  apply (cancel_mono c.v).mp
  simpa only [Category.assoc, c.fac₁, c.fac₂] using hr

private theorem WittAffineChart.exists_ringDelta (c : WittAffineChart t s g h)
    [Flat (Spec.map t)] (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :
    ∃ d : wittQuot p c.D ⟶ dualBase (wittQuot p B),
      (∀ x : c.D, (d (reduce p x)).fst = reduce p (c.f₂ x) ∧
        residueMul p (witt_natCast_sq t) (d (reduce p x)).snd = c.f₁ x - c.f₂ x) ∧
      wittQuotStructure c.a ≫ d = wittQuotStructure t ≫ dualBaseIn (wittQuot p B) :=
  (by
    obtain ⟨d, ha, hd⟩ := wittDual_difference t c.a c.f₁ c.f₂ c.a₁ c.a₂
      ((wittAffine_reduction_eq t c.f₁ c.f₂).mp (c.reduction hr))
    exact ⟨d, hd, ha⟩)

private noncomputable def WittAffineChart.ringDelta (c : WittAffineChart t s g h)
    [Flat (Spec.map t)] (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :=
  (c.exists_ringDelta hr).choose

private theorem WittAffineChart.ringDelta_apply (c : WittAffineChart t s g h)
    [Flat (Spec.map t)] (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) (x : c.D) :
    ((c.ringDelta hr) (reduce p x)).fst = reduce p (c.f₂ x) ∧
      residueMul p (witt_natCast_sq t) ((c.ringDelta hr) (reduce p x)).snd =
        c.f₁ x - c.f₂ x :=
  (c.exists_ringDelta hr).choose_spec.1 x

private noncomputable def WittAffineChart.delta (c : WittAffineChart t s g h)
    [Flat (Spec.map t)] (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :
    wittDualFiber (Spec.map t) ⟶ wittFiber s :=
  wittAffineDelta t c.a (c.ringDelta hr) ≫ wittFiberMap c.v (Spec.map_preimage _).symm

private theorem WittAffineChart.delta_over (c : WittAffineChart t s g h)
    [Flat (Spec.map t)] (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :
    c.delta hr ≫ pullback.snd s (wittClosed p k) =
      pullback.snd (Spec.map t) (wittDualClosed p k) ≫ Spec.map (dualBaseIn (.of k)) := by
  rw [WittAffineChart.delta, Category.assoc, map_fiber_snd]
  exact wittAffineDelta_over t c.a _ (c.exists_ringDelta hr).choose_spec.2

private theorem WittAffineChart.delta_zero (c : WittAffineChart t s g h)
    [Flat (Spec.map t)] (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) (hh : h ≫ s = Spec.map t) :
    wittDualZero (Spec.map t) ≫ c.delta hr = wittFiberMap h hh := by
  rw [WittAffineChart.delta, ← Category.assoc,
    wittAffineDelta_zero t c.a c.f₂ c.a₂ _ (fun x => (c.ringDelta_apply hr x).1),
    map_fiber_comp]
  exact wittFiberMap_congr _ _ c.fac₂

private theorem WittAffineChart.delta_eq_iff (c : WittAffineChart t s g h)
    [Flat (Spec.map t)] (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) (hh : h ≫ s = Spec.map t) :
    c.delta hr = wittDualProjection (Spec.map t) ≫ wittFiberMap h hh ↔ g = h := by
  letI := c.openImm
  have he : wittFiberMap h hh =
      wittFiberMap (Spec.map c.f₂) (by rw [← Spec.map_comp, c.a₂]) ≫
        wittFiberMap c.v (Spec.map_preimage _).symm := by
    rw [map_fiber_comp]
    exact wittFiberMap_congr _ _ c.fac₂.symm
  have hem : Mono (wittFiberMap (t := Spec.map c.a) c.v (Spec.map_preimage _).symm) := by
    letI : IsOpenImmersion (wittFiberMap (t := Spec.map c.a) c.v (Spec.map_preimage _).symm) :=
      map_fiber_isOpenImmersion (wittClosed p k) c.v _
    infer_instance
  rw [he, WittAffineChart.delta, ← Category.assoc, cancel_mono,
    wittAffineDelta_eq_iff t c.a _ _ c.a₂ _ (c.ringDelta_apply hr)]
  constructor
  · intro e
    exact c.fac₁.symm.trans ((congrArg (fun f => Spec.map f ≫ c.v) e).trans c.fac₂)
  · intro e
    apply Spec.map_injective
    exact (cancel_mono c.v).mp (c.fac₁.trans (e.trans c.fac₂.symm))


private theorem affine_open_pullback {Y U V : Scheme.{u}} [Y.IsSeparated]
    [IsAffine U] [IsAffine V] (i : U ⟶ Y) (j : V ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] : IsAffine (pullback i j) := by
  let a := pullback.fst i j ≫ i
  have h : a.opensRange = i.opensRange ⊓ j.opensRange :=
    TopologicalSpace.Opens.ext (IsOpenImmersion.range_pullback_to_base_of_left _ _)
  letI : IsAffine a.opensRange :=
    h.symm ▸ (isAffineOpen_opensRange i).inf (isAffineOpen_opensRange j)
  exact IsAffine.of_isIso a.isoOpensRange.hom

private noncomputable def WittAffineChart.restrict (c : WittAffineChart t s g h)
    (b : B ⟶ C) (hb : t ≫ b = t') :
    WittAffineChart t' s (Spec.map b ≫ g) (Spec.map b ≫ h) where
  D := c.D
  v := c.v
  openImm := c.openImm
  f₁ := c.f₁ ≫ b
  f₂ := c.f₂ ≫ b
  fac₁ := by rw [Spec.map_comp, Category.assoc, c.fac₁]
  fac₂ := by rw [Spec.map_comp, Category.assoc, c.fac₂]
  over₁ := by rw [Spec.map_comp, Category.assoc, c.over₁, ← Spec.map_comp, hb]
  over₂ := by rw [Spec.map_comp, Category.assoc, c.over₂, ← Spec.map_comp, hb]

private theorem WittAffineChart.delta_restrict (c : WittAffineChart t s g h)
    (b : B ⟶ C) (hb : t ≫ b = t') [Flat (Spec.map t)] [Flat (Spec.map t')]
    (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h)
    (hr' : pullback.fst (Spec.map t') (wittClosed p k) ≫ (Spec.map b ≫ g) =
      pullback.fst (Spec.map t') (wittClosed p k) ≫ (Spec.map b ≫ h)) :
    (c.restrict b hb).delta hr' =
      wittDualMap (Spec.map b) (by rw [← Spec.map_comp, hb]) ≫ c.delta hr := by
  let c' := c.restrict b hb
  have hd : c'.ringDelta hr' = residueCatMap p (𝟙 c.D) ≫ c.ringDelta hr ≫
      dualCatMap (residueCatMap p b) := by
    apply wittDual_difference_natural t t' c.f₁ c.f₂ (𝟙 _) b
    · exact c.ringDelta_apply hr
    · intro x
      exact c'.ringDelta_apply hr' x
  have H := wittAffineDelta_natural b hb (𝟙 c.D) (Category.comp_id c.a) (c.ringDelta hr)
  simp only [WittAffineChart.delta, ← Category.assoc]
  congr 1
  change wittAffineDelta t' c.a (c'.ringDelta hr') = _
  rw [hd, ← H]
  simp only [Spec.map_id, map_fiber_id, Category.comp_id]

private theorem WittAffineChart.delta_of_factor {g' h' : Spec B ⟶ X}
    (c : WittAffineChart t s g h) (c' : WittAffineChart t s g' h')
    (e₁ : g = g') (e₂ : h = h') (j : Spec c'.D ⟶ Spec c.D)
    (hj : j ≫ c.v = c'.v) [Flat (Spec.map t)]
    (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h)
    (hr' : pullback.fst (Spec.map t) (wittClosed p k) ≫ g' =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h') :
    c.delta hr = c'.delta hr' := by
  letI := c.openImm
  let a := Spec.preimage j
  have ha : c.a ≫ a = c'.a := by
    apply Spec.map_injective
    simp only [Spec.map_comp, a, WittAffineChart.a, Spec.map_preimage]
    rw [← Category.assoc, hj]
  have ha₁ : a ≫ c'.f₁ = c.f₁ := by
    apply Spec.map_injective
    apply (cancel_mono c.v).mp
    simp only [Spec.map_comp, a, Spec.map_preimage, Category.assoc, hj, c.fac₁, c'.fac₁, e₁]
  have ha₂ : a ≫ c'.f₂ = c.f₂ := by
    apply Spec.map_injective
    apply (cancel_mono c.v).mp
    simp only [Spec.map_comp, a, Spec.map_preimage, Category.assoc, hj, c.fac₂, c'.fac₂, e₂]
  have hd : c.ringDelta hr = residueCatMap p a ≫ c'.ringDelta hr' ≫
      dualCatMap (residueCatMap p (𝟙 B)) := by
    apply wittDual_difference_natural t t c'.f₁ c'.f₂ a (𝟙 _)
    · exact c'.ringDelta_apply hr'
    · intro x
      simpa only [← ha₁, ← ha₂, CommRingCat.comp_apply, CommRingCat.id_apply] using
        c.ringDelta_apply hr x
  have H := wittAffineDelta_natural (𝟙 B) (Category.comp_id t) a ha (c'.ringDelta hr')
  rw [WittAffineChart.delta, WittAffineChart.delta, hd, ← H]
  simp only [Spec.map_id, map_fiber_id, Category.id_comp, Category.assoc, a,
    Spec.map_preimage, map_fiber_comp, hj]

private theorem WittAffineChart.delta_unique [X.IsSeparated]
    (c₁ c₂ : WittAffineChart t s g h) [Flat (Spec.map t)]
    (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :
    c₁.delta hr = c₂.delta hr := by
  letI := c₁.openImm
  letI := c₂.openImm
  let P := pullback c₁.v c₂.v
  letI : IsAffine P := affine_open_pullback c₁.v c₂.v
  let j₁ := P.isoSpec.inv ≫ pullback.fst c₁.v c₂.v
  let j₂ := P.isoSpec.inv ≫ pullback.snd c₁.v c₂.v
  have hj : j₁ ≫ c₁.v = j₂ ≫ c₂.v := by
    simp only [j₁, j₂, Category.assoc, pullback.condition]
  have range (l : Spec B ⟶ X) (l₁ : Spec B ⟶ Spec c₁.D)
      (l₂ : Spec B ⟶ Spec c₂.D) (h₁ : l₁ ≫ c₁.v = l) (h₂ : l₂ ≫ c₂.v = l) :
      Set.range l ⊆ Set.range (j₁ ≫ c₁.v) := by
    let m := pullback.lift l₁ l₂ (h₁.trans h₂.symm) ≫ P.isoSpec.hom
    have hm : m ≫ (j₁ ≫ c₁.v) = l := by
      simp only [m, j₁, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst_assoc, h₁]
    rintro _ ⟨x, rfl⟩
    exact ⟨m x, congrArg (fun f : Spec B ⟶ X => f x) hm⟩
  let c := WittAffineChart.ofRange
    (by rw [← c₁.fac₁, Category.assoc, c₁.over₁])
    (by rw [← c₁.fac₂, Category.assoc, c₁.over₂]) (j₁ ≫ c₁.v)
    (range g _ _ c₁.fac₁ c₂.fac₁) (range h _ _ c₁.fac₂ c₂.fac₂)
  exact (c₁.delta_of_factor c rfl rfl j₁ rfl hr hr).trans
    (c₂.delta_of_factor c rfl rfl j₂ hj.symm hr hr).symm

private theorem WittAffineChart.delta_congr {g' h' : Spec B ⟶ X} [X.IsSeparated]
    (c : WittAffineChart t s g h) (c' : WittAffineChart t s g' h') (eg : g = g') (eh : h = h')
    [Flat (Spec.map t)] (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h)
    (hr' : pullback.fst (Spec.map t) (wittClosed p k) ≫ g' =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h') : c.delta hr = c'.delta hr' := by
  subst g' h'
  exact c.delta_unique c' hr


private theorem affine_pullback_over {Y U V : Scheme.{u}}
    [IsAffine U] [IsAffine V] (i : U ⟶ Y) (j : V ⟶ Y)
    (t : Y ⟶ wittSpec p k) [IsSeparated t] : IsAffine (pullback i j) :=
  have : IsAffineHom (pullback.mapDesc i j t) := inferInstance
  isAffine_of_isAffineHom (pullback.mapDesc i j t)

private theorem wittRed_precomp {Y Z X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (j : Z ⟶ Y) (hj : j ≫ t = s)
    (g h : Y ⟶ X) (hr : pullback.fst t (wittClosed p k) ≫ g =
      pullback.fst t (wittClosed p k) ≫ h) :
    pullback.fst s (wittClosed p k) ≫ (j ≫ g) =
      pullback.fst s (wittClosed p k) ≫ (j ≫ h) := by
  simpa only [← Category.assoc, map_fiber_fst] using
    congrArg (wittFiberMap j hj ≫ ·) hr

private noncomputable def WittAffineChart.restrictMap
    (c : WittAffineChart t s g h) (b : Spec C ⟶ Spec B)
    (hb : b ≫ Spec.map t = Spec.map t') :
    WittAffineChart t' s (b ≫ g) (b ≫ h) := by
  have he : Spec.map (Spec.preimage b) = b := Spec.map_preimage b
  have ht : t ≫ Spec.preimage b = t' := Spec.map_injective (by rw [Spec.map_comp, he, hb])
  exact he ▸ c.restrict (Spec.preimage b) ht

private theorem WittAffineChart.delta_precomp [X.IsSeparated]
    (c : WittAffineChart t s g h) (b : Spec C ⟶ Spec B) (hb : b ≫ Spec.map t = Spec.map t')
    [Flat (Spec.map t)] [Flat (Spec.map t')]
    (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h)
    (c' : WittAffineChart t' s (b ≫ g) (b ≫ h)) :
    c'.delta (wittRed_precomp b hb g h hr) = wittDualMap b hb ≫ c.delta hr := by
  obtain ⟨b', rfl⟩ : ∃ b', Spec.map b' = b := ⟨Spec.preimage b, Spec.map_preimage b⟩
  have ha : t ≫ b' = t' := Spec.map_injective (by simpa only [Spec.map_comp] using hb)
  exact (c'.delta_unique (c.restrict b' ha) _).trans (c.delta_restrict b' ha hr _)

private theorem wittDualMap_comp {Y Z W : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} {v : W ⟶ wittSpec p k}
    (a : Y ⟶ Z) (b : Z ⟶ W) (ha : a ≫ s = t) (hb : b ≫ v = s) :
    wittDualMap a ha ≫ wittDualMap b hb =
      wittDualMap (a ≫ b) (by rw [Category.assoc, hb, ha]) :=
  map_fiber_comp _ a b ha hb

private theorem wittDualMap_congr {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} {f g : Y ⟶ Z}
    (hf : f ≫ s = t) (hg : g ≫ s = t) (e : f = g) :
    wittDualMap f hf = wittDualMap g hg := by
  subst g
  rfl

private theorem wittDualMap_isPullback {P U V Y : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {u₀ : U ⟶ wittSpec p k}
    {v₀ : V ⟶ wittSpec p k} {w : P ⟶ wittSpec p k}
    {a : U ⟶ Y} {b : V ⟶ Y} {j : P ⟶ U} {l : P ⟶ V}
    (ha : a ≫ t = u₀) (hb : b ≫ t = v₀) (hj : j ≫ u₀ = w) (hl : l ≫ v₀ = w)
    (h : IsPullback j l a b) :
    IsPullback (wittDualMap j hj) (wittDualMap l hl) (wittDualMap a ha) (wittDualMap b hb) := by
  let i := wittDualClosed p k
  have h' := (map_fiber_isPullback l hl i).flip.paste_horiz h
  rw [← map_fiber_fst i j hj, ← map_fiber_fst i b hb] at h'
  apply IsPullback.of_right h' _ (map_fiber_isPullback a ha i).flip
  rw [wittDualMap_comp, wittDualMap_comp]
  exact wittDualMap_congr _ _ h.w

set_option maxHeartbeats 800000 in
private theorem exists_wittDelta {Y X : Scheme.{u}}
    (t : Y ⟶ wittSpec p k) (s : X ⟶ wittSpec p k)
    [Flat t] [IsSeparated t] [X.IsSeparated]
    (g h : Y ⟶ X) (hg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    ∃ δ : wittDualFiber t ⟶ wittFiber s,
      (∀ (B : CommRingCat.{u}) (b₀ : wittBase p k ⟶ B) (j : Spec B ⟶ Y)
        (hj : j ≫ t = Spec.map b₀) [Flat (Spec.map b₀)]
        (c : WittAffineChart b₀ s (j ≫ g) (j ≫ h)),
        wittDualMap j hj ≫ δ = c.delta (wittRed_precomp j hj g h hr)) ∧
      δ ≫ pullback.snd s (wittClosed p k) =
        pullback.snd t (wittDualClosed p k) ≫ Spec.map (dualBaseIn (.of k)) ∧
      wittDualZero t ≫ δ = wittFiberMap h hh ∧
      (δ = wittDualProjection t ≫ wittFiberMap h hh ↔ g = h) := by
  classical
  choose R D a v ha hv hmem hv₁ hv₂ using
    affine_chart_range g h (witt_fiber_pointwise_eq t g h hr)
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => Spec (R y)) a
    (fun y => ⟨y, hmem y⟩) ha
  let tₐ (y : Y) := Spec.preimage (a y ≫ t)
  have htₐ (y : Y) : a y ≫ t = Spec.map (tₐ y) := (Spec.map_preimage _).symm
  letI flatₐ (y : Y) : Flat (Spec.map (tₐ y)) := by
    rw [← htₐ]
    have := ha y
    infer_instance
  let cₐ (y : Y) : WittAffineChart (tₐ y) s (a y ≫ g) (a y ≫ h) := by
    have := hv y
    exact WittAffineChart.ofRange (by rw [Category.assoc, hg, htₐ])
      (by rw [Category.assoc, hh, htₐ]) (v y) (hv₁ y) (hv₂ y)
  let δₐ (y : Y) := (cₐ y).delta (wittRed_precomp (a y) (htₐ y) g h hr)
  let cover {T : Scheme.{u}} (i : T ⟶ wittSpec p k) :=
    Scheme.Cover.copy (P := @IsOpenImmersion) (𝒰.pullback₁ (pullback.fst t i))
      𝒰.I₀ (fun a => pullback (Spec.map (tₐ a)) i)
      (fun a => map_fiber i (𝒰.f a) (htₐ a)) (Equiv.refl _)
      (fun a => (map_fiber_isPullback (𝒰.f a) (htₐ a) i).isoPullback)
      (fun a => (map_fiber_isPullback (𝒰.f a) (htₐ a) i).isoPullback_hom_fst.symm)
  let 𝒱 := cover (wittDualClosed p k)
  have compare (B₁ B₂ : CommRingCat.{u}) (t₁ : wittBase p k ⟶ B₁)
      (t₂ : wittBase p k ⟶ B₂) (a₁ : Spec B₁ ⟶ Y) (a₂ : Spec B₂ ⟶ Y)
      (ha₁ : a₁ ≫ t = Spec.map t₁) (ha₂ : a₂ ≫ t = Spec.map t₂)
      [Flat (Spec.map t₁)] [Flat (Spec.map t₂)]
      (c₁ : WittAffineChart t₁ s (a₁ ≫ g) (a₁ ≫ h))
      (c₂ : WittAffineChart t₂ s (a₂ ≫ g) (a₂ ≫ h))
      [Flat (pullback.fst a₁ a₂)] :
      pullback.fst (wittDualMap a₁ ha₁) (wittDualMap a₂ ha₂) ≫
        c₁.delta (wittRed_precomp a₁ ha₁ g h hr) =
      pullback.snd (wittDualMap a₁ ha₁) (wittDualMap a₂ ha₂) ≫
        c₂.delta (wittRed_precomp a₂ ha₂ g h hr) := by
    let P := pullback a₁ a₂
    letI : IsAffine P := affine_pullback_over a₁ a₂ t
    let e := P.isoSpec.inv
    let j₁ := e ≫ pullback.fst a₁ a₂
    let j₂ := e ≫ pullback.snd a₁ a₂
    let t' := Spec.preimage (j₁ ≫ Spec.map t₁)
    have h₁ : j₁ ≫ Spec.map t₁ = Spec.map t' := (Spec.map_preimage _).symm
    have he : j₁ ≫ a₁ = j₂ ≫ a₂ := by simp only [j₁, j₂, Category.assoc, pullback.condition]
    have h₂ : j₂ ≫ Spec.map t₂ = Spec.map t' := by
      rw [← ha₂, ← Category.assoc, ← he, Category.assoc, ha₁, h₁]
    letI : Flat (Spec.map t') := by rw [← h₁]; dsimp only [j₁, e]; infer_instance
    have hp := wittDualMap_isPullback ha₁ ha₂ h₁ h₂
      (IsPullback.of_iso_pullback ⟨he⟩ P.isoSpec.symm rfl rfl)
    apply (cancel_epi hp.isoPullback.hom).mp
    simp only [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    let c₁' := c₁.restrictMap j₁ h₁
    let c₂' := c₂.restrictMap j₂ h₂
    rw [← c₁.delta_precomp _ _ _ c₁', ← c₂.delta_precomp _ _ _ c₂']
    have hg' : j₁ ≫ (a₁ ≫ g) = j₂ ≫ (a₂ ≫ g) := by
      simp only [← Category.assoc, he]
    have hh' : j₁ ≫ (a₁ ≫ h) = j₂ ≫ (a₂ ≫ h) := by
      simp only [← Category.assoc, he]
    exact WittAffineChart.delta_congr c₁' c₂' hg' hh' _ _
  have hcompat : ∀ y z : Y, pullback.fst (𝒱.f y) (𝒱.f z) ≫ δₐ y =
      pullback.snd (𝒱.f y) (𝒱.f z) ≫ δₐ z := by
    intro y z
    have := ha z
    exact compare _ _ _ _ _ _ (htₐ y) (htₐ z) (cₐ y) (cₐ z)
  let δ := 𝒱.glueMorphisms δₐ hcompat
  have hδ (y : Y) : wittDualMap (a y) (htₐ y) ≫ δ = δₐ y :=
    𝒱.ι_glueMorphisms δₐ hcompat y
  have htest (B : CommRingCat.{u}) (b₀ : wittBase p k ⟶ B) (j : Spec B ⟶ Y)
      (hj : j ≫ t = Spec.map b₀) [Flat (Spec.map b₀)]
      (c : WittAffineChart b₀ s (j ≫ g) (j ≫ h)) :
      wittDualMap j hj ≫ δ = c.delta (wittRed_precomp j hj g h hr) := by
    apply (𝒱.pullback₁ (wittDualMap j hj)).hom_ext
    intro y
    change ↥Y at y
    change pullback.fst (wittDualMap j hj) (wittDualMap (a y) (htₐ y)) ≫
      wittDualMap j hj ≫ δ =
        pullback.fst (wittDualMap j hj) (wittDualMap (a y) (htₐ y)) ≫
          c.delta (wittRed_precomp j hj g h hr)
    rw [← Category.assoc, pullback.condition, Category.assoc, hδ y]
    have := ha y
    exact (compare _ _ _ _ _ _ hj (htₐ y) c (cₐ y)).symm
  refine ⟨δ, htest, ?_, ?_, ?_⟩
  · apply 𝒱.hom_ext
    intro y
    change ↥Y at y
    change wittDualMap (a y) (htₐ y) ≫ δ ≫ pullback.snd s (wittClosed p k) =
      wittDualMap (a y) (htₐ y) ≫ pullback.snd t (wittDualClosed p k) ≫
        Spec.map (dualBaseIn (.of k))
    rw [← Category.assoc, hδ y, WittAffineChart.delta_over, ← Category.assoc, map_fiber_snd]
  · apply (cover (wittClosed p k)).hom_ext
    intro y
    change ↥Y at y
    change wittFiberMap (a y) (htₐ y) ≫ wittDualZero t ≫ δ =
      wittFiberMap (a y) (htₐ y) ≫ wittFiberMap h hh
    rw [← Category.assoc, wittZero_natural, Category.assoc, hδ y,
      WittAffineChart.delta_zero, map_fiber_comp]
  · constructor
    · intro hd
      apply 𝒰.hom_ext
      intro y
      change ↥Y at y
      change a y ≫ g = a y ≫ h
      have hh' : (a y ≫ h) ≫ s = Spec.map (tₐ y) := by rw [Category.assoc, hh, htₐ y]
      apply ((cₐ y).delta_eq_iff (wittRed_precomp (a y) (htₐ y) g h hr) hh').mp
      change δₐ y = _
      rw [← hδ y, hd, ← Category.assoc, wittDualMap_zero, Category.assoc, map_fiber_comp]
    · intro he
      apply 𝒱.hom_ext
      intro y
      change ↥Y at y
      change wittDualMap (a y) (htₐ y) ≫ δ =
        wittDualMap (a y) (htₐ y) ≫ (wittDualProjection t ≫ wittFiberMap h hh)
      rw [hδ y, ← Category.assoc, wittDualMap_zero, Category.assoc, map_fiber_comp]
      exact ((cₐ y).delta_eq_iff _ (by rw [Category.assoc, hh, htₐ y])).mpr
        (congrArg (a y ≫ ·) he)


private theorem wittAffineDelta_over_inv {D : CommRingCat.{u}}
    (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B))
    (h : wittAffineDelta t a d ≫ pullback.snd (Spec.map a) (wittClosed p k) =
      pullback.snd (Spec.map t) (wittDualClosed p k) ≫ Spec.map (dualBaseIn (.of k))) :
    wittQuotStructure a ≫ d = wittQuotStructure t ≫ dualBaseIn (wittQuot p B) := by
  apply Spec.map_injective
  have H := congrArg ((wittDual_isPullback t).isoPullback.hom ≫ ·) h
  simp only [wittAffineDelta, Category.assoc, Iso.hom_inv_id_assoc,
    IsPullback.isoPullback_hom_snd, ← Spec.map_comp] at H
  rw [← Category.assoc, IsPullback.isoPullback_hom_snd, ← Spec.map_comp,
    ← commute_dualCatMap] at H
  exact H

private theorem wittAffineDelta_zero_inv {D : CommRingCat.{u}}
    (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D) (g : D ⟶ B) (hg : a ≫ g = t)
    (d : wittQuot p D ⟶ dualBase (wittQuot p B))
    (h : wittDualZero (Spec.map t) ≫ wittAffineDelta t a d =
      wittFiberMap (Spec.map g) (by rw [← Spec.map_comp, hg])) :
    d ≫ dualBaseOut (wittQuot p B) = residueCatMap p g := by
  apply Spec.map_injective
  have H := congrArg ((wittQuot_isPullback t).isoPullback.hom ≫ ·) h
  rw [← Category.assoc, wittDualZero_affine, wittQuot_affine_natural g hg] at H
  apply (cancel_mono (wittQuot_isPullback a).isoPullback.hom).mp
  simp only [wittAffineDelta, Category.assoc, Iso.hom_inv_id_assoc] at H
  simpa only [← Category.assoc, ← Spec.map_comp] using H

private theorem wittAffineDelta_surjective {D : CommRingCat.{u}}
    (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D) :
    Function.Surjective (wittAffineDelta t a) := by
  intro δ
  let d := Spec.preimage ((wittDual_isPullback t).isoPullback.hom ≫ δ ≫
    (wittQuot_isPullback a).isoPullback.inv)
  refine ⟨d, ?_⟩
  simp only [wittAffineDelta, d, Spec.map_preimage, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem wittRingDelta_unique {D : CommRingCat.{u}} (t : wittBase p k ⟶ B)
    [Flat (Spec.map t)] (d e : wittQuot p D ⟶ dualBase (wittQuot p B))
    (h : ∀ x : D,
      (d (reduce p x)).fst = (e (reduce p x)).fst ∧
        residueMul p (witt_natCast_sq t) (d (reduce p x)).snd =
          residueMul p (witt_natCast_sq t) (e (reduce p x)).snd) : d = e := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact TrivSqZeroExt.ext (h y).1
    (residueMul_injective (witt_natCast_sq t) (affine_witt_mul_exact t) (h y).2)

private theorem WittAffineChart.correct (c : WittAffineChart t s g h)
    [Flat (Spec.map t)]
    (δ : wittDualFiber (Spec.map t) ⟶ wittFiber s)
    (hδ : δ ≫ pullback.snd s (wittClosed p k) =
      pullback.snd (Spec.map t) (wittDualClosed p k) ≫ Spec.map (dualBaseIn (.of k)))
    (hh : h ≫ s = Spec.map t)
    (hδ₀ : wittDualZero (Spec.map t) ≫ δ = wittFiberMap h hh) :
    ∃ (f : Spec B ⟶ X) (_hf : f ≫ s = Spec.map t)
      (hf₀ : pullback.fst (Spec.map t) (wittClosed p k) ≫ f =
        pullback.fst (Spec.map t) (wittClosed p k) ≫ h)
      (c' : WittAffineChart t s f h), c'.delta hf₀ = δ := by
  letI := c.openImm
  letI := wittDualZero_surjective (Spec.map t)
  have hv : c.v ≫ s = Spec.map c.a := (Spec.map_preimage _).symm
  let v₀ := wittFiberMap c.v hv
  letI : IsOpenImmersion v₀ := map_fiber_isOpenImmersion (wittClosed p k) c.v hv
  have hf₂ : Spec.map c.f₂ ≫ Spec.map c.a = Spec.map t := by rw [← Spec.map_comp, c.a₂]
  have hv₀ : wittFiberMap (Spec.map c.f₂) hf₂ ≫ v₀ = wittFiberMap h hh := by
    change wittFiberMap (Spec.map c.f₂) hf₂ ≫ wittFiberMap c.v hv = _
    rw [map_fiber_comp]
    exact wittFiberMap_congr _ _ c.fac₂
  have hr : Set.range δ ⊆ Set.range v₀ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (wittDualZero (Spec.map t)).surjective x
    refine ⟨wittFiberMap (Spec.map c.f₂) hf₂ y, ?_⟩
    exact congrArg (fun m : wittFiber (Spec.map t) ⟶ wittFiber s => m y)
      (hv₀.trans hδ₀.symm)
  let Δ := IsOpenImmersion.lift v₀ δ hr
  have hΔ : Δ ≫ v₀ = δ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨d, hd⟩ := wittAffineDelta_surjective t c.a Δ
  have hdδ : wittAffineDelta t c.a d ≫ v₀ = δ := (congrArg (· ≫ v₀) hd).trans hΔ
  have hda : wittQuotStructure c.a ≫ d = wittQuotStructure t ≫ dualBaseIn (wittQuot p B) := by
    apply wittAffineDelta_over_inv
    have hv_snd : v₀ ≫ pullback.snd s (wittClosed p k) =
        pullback.snd (Spec.map c.a) (wittClosed p k) := map_fiber_snd _ _ _
    rw [← hv_snd, ← Category.assoc, hdδ]
    exact hδ
  have hd₀ : d ≫ dualBaseOut (wittQuot p B) = residueCatMap p c.f₂ := by
    apply wittAffineDelta_zero_inv t c.a c.f₂ c.a₂
    apply (cancel_mono v₀).mp
    rw [Category.assoc, hdδ, hv₀, hδ₀]
  have hd₁ (x : c.D) : (d (reduce p x)).fst = reduce p (c.f₂ x) :=
    congrArg (fun m : wittQuot p c.D ⟶ wittQuot p B => m (reduce p x)) hd₀
  obtain ⟨f, hf, hf₀, hdiff⟩ := wittDual_correction t c.a c.f₂ c.a₂ d hda hd₁
  have f_over : Spec.map f ≫ c.v ≫ s = Spec.map t := by
    rw [hv, ← Spec.map_comp, hf]
  have f_red : pullback.fst (Spec.map t) (wittClosed p k) ≫ Spec.map f =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ Spec.map c.f₂ :=
    (wittAffine_reduction_eq t f c.f₂).mpr hf₀
  let c' : WittAffineChart t s (Spec.map f ≫ c.v) h :=
    ⟨c.D, c.v, c.openImm, f, c.f₂, rfl, c.fac₂, f_over, c.over₂⟩
  have f_red' : pullback.fst (Spec.map t) (wittClosed p k) ≫ (Spec.map f ≫ c.v) =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h := by
    simpa only [Category.assoc, c.fac₂] using congrArg (· ≫ c.v) f_red
  refine ⟨_, (Category.assoc _ _ _).trans f_over, f_red', c', ?_⟩
  have he : c'.ringDelta f_red' = d := by
    apply wittRingDelta_unique t
    intro x
    exact ⟨((c'.ringDelta_apply f_red' x).1).trans (hd₁ x).symm,
      ((c'.ringDelta_apply f_red' x).2).trans (hdiff x).symm⟩
  change wittAffineDelta t c.a (c'.ringDelta f_red') ≫ v₀ = δ
  rw [he, hdδ]

private theorem witt_pointed_rigidity (X : Over (wittSpec p k))
    [IsProper X.hom]
    (A : Over (Spec (.of k))) [GrpObj A]
    (j : (Over.pullback (wittClosed p k)).obj X ≅ A)
    (Y : Over (wittSpec p k)) [Smooth Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    (q : MonoidalCategory.tensorUnit (C := Over (wittSpec p k)) ⟶ Y) (g h : Y ⟶ X)
    (hr : (Over.pullback (wittClosed p k)).map g = (Over.pullback (wittClosed p k)).map h)
    (hq : q ≫ g = q ≫ h) : g = h := by
  let i := wittClosed p k
  let i' := wittDualClosed p k
  let b := Spec.map (dualBaseIn (.of k))
  have hb : b ≫ i = i' := by rw [← Spec.map_comp]
  let f := pullback.snd Y.hom i
  let f' := pullback.snd Y.hom i'
  let t₀ := Spec.map (𝟙 (wittBase p k))
  have hq₀ : q.left ≫ Y.hom = t₀ := by simpa only [t₀, Spec.map_id, Over.tensorUnit_hom] using Over.w q
  have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  have hred : pullback.fst Y.hom i ≫ g.left = pullback.fst Y.hom i ≫ h.left := by
    have eq (a : Y ⟶ X) : ((Over.pullback i).map a).left ≫ pullback.fst X.hom i =
        pullback.fst Y.hom i ≫ a.left := pullback.lift_fst _ _ _
    rw [← eq g, ← eq h, hr]
  obtain ⟨δ, hδtest, hδover, hδred, hδeq⟩ :=
    exists_wittDelta Y.hom X.hom g.left h.left (Over.w g) (Over.w h) hred
  have hqr : q.left ≫ g.left = q.left ≫ h.left :=
    congrArg (fun a : _ ⟶ X => a.left) hq
  have : Surjective i := spec_surjective_of_square_zero _ (wittResidue_surjective p k)
    (wittResidue_ker_sq p k)
  have hs : Subsingleton (wittSpec p k) := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := i.surjective a
    obtain ⟨y, rfl⟩ := i.surjective b
    exact congrArg i (Subsingleton.elim x y)⟩
  let y := i (IsLocalRing.closedPoint k)
  obtain ⟨a, z, hz⟩ := X.left.affineCover.exists_eq ((q.left ≫ h.left) y)
  let V := X.left.affineCover.X a
  let v := V.isoSpec.inv ≫ X.left.affineCover.f a
  have hv : Set.range (q.left ≫ h.left) ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    exact ⟨V.isoSpec.hom z, by simpa [v, Subsingleton.elim (α := ↥(wittSpec p k)) x y] using hz⟩
  have : Flat t₀ := by rw [show t₀ = 𝟙 _ from Spec.map_id _]; infer_instance
  let c := WittAffineChart.ofRange (by rw [Category.assoc, Over.w, hq₀])
    (by rw [Category.assoc, Over.w, hq₀]) v (hqr.symm ▸ hv) hv
  have hδq : wittDualMap q.left hq₀ ≫ δ =
      wittDualMap q.left hq₀ ≫ wittDualProjection Y.hom ≫ wittFiberMap h.left (Over.w h) := by
    rw [hδtest _ _ _ hq₀ c,
      (c.delta_eq_iff _ (by rw [Category.assoc, Over.w, hq₀])).mpr hqr,
      ← Category.assoc _ (wittDualProjection Y.hom), wittDualMap_zero]
    exact ((Category.assoc _ _ _).trans (congrArg (wittDualProjection t₀ ≫ ·)
      (map_fiber_comp i q.left h.left hq₀ (Over.w h)))).symm
  let e₀ : Spec (.of k) ⟶ wittFiber Y.hom := pullback.lift (i ≫ q.left) (𝟙 _) (by
    rw [Category.assoc, Over.w q, Over.tensorUnit_hom, Category.comp_id, Category.id_comp])
  let e₁ : Spec (dualBase (.of k)) ⟶ wittDualFiber t₀ := pullback.lift i' (𝟙 _) (by
    rw [show t₀ = 𝟙 _ from Spec.map_id _, Category.comp_id, Category.id_comp])
  let e' := e₁ ≫ wittDualMap q.left hq₀
  have he₀ : e₀ ≫ f = 𝟙 _ := pullback.lift_snd _ _ _
  have he' : e' ≫ f' = 𝟙 _ := by
    change e₁ ≫ wittDualMap q.left hq₀ ≫ pullback.snd Y.hom (wittDualClosed p k) = 𝟙 _
    rw [map_fiber_snd]
    exact pullback.lift_snd _ _ _
  have hp : IsPullback (wittDualProjection Y.hom) f' f b :=
    map_fiber_base_isPullback Y.hom b hb
  have hf' : f' ≫ b = wittDualProjection Y.hom ≫ f := hp.w.symm
  let z₀ := wittDualZero Y.hom
  have hz : Surjective z₀ := wittDualZero_surjective Y.hom
  have hz' : z₀ ≫ f' ≫ b = f := by
    rw [hf', ← Category.assoc, wittDualZero_comp_projection, Category.id_comp]
  let α : Over.mk (f' ≫ b) ⟶ A := Over.homMk (δ ≫ j.hom.left) (by
    rw [Category.assoc, Over.w j.hom]
    exact hδover)
  let β : Over.mk (f' ≫ b) ⟶ A :=
    Over.homMk (wittDualProjection Y.hom ≫ wittFiberMap h.left (Over.w h) ≫ j.hom.left) (by
      rw [Category.assoc, Category.assoc, Over.w j.hom]
      change wittDualProjection Y.hom ≫ wittFiberMap h.left (Over.w h) ≫
        pullback.snd X.hom (wittClosed p k) = f' ≫ b
      rw [map_fiber_snd, hf'])
  have hαβ : α = β := by
    apply group_split_thickening_pointed_ext f b f' (wittDualProjection Y.hom) hp
      e₀ he₀ e' he' z₀ hz' A
    · change z₀ ≫ δ ≫ j.hom.left = z₀ ≫ wittDualProjection Y.hom ≫ _
      rw [← Category.assoc, hδred, ← Category.assoc, wittDualZero_comp_projection,
        Category.id_comp]
    · change e' ≫ δ ≫ j.hom.left = e' ≫ wittDualProjection Y.hom ≫ _
      simpa only [e', Category.assoc] using congrArg (fun m => e₁ ≫ m ≫ j.hom.left) hδq
  have hδ : δ = wittDualProjection Y.hom ≫ wittFiberMap h.left (Over.w h) := by
    have : IsIso j.hom.left := inferInstanceAs (IsIso ((Over.forget _).map j.hom))
    apply (cancel_mono j.hom.left).mp
    exact congrArg (fun a : Over.mk (f' ≫ b) ⟶ A => a.left) hαβ
  exact Over.OverMorphism.ext (hδeq.mp hδ)

private def sqZeroMap {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    [Module Rᵐᵒᵖ N] [IsCentralScalar R N] (f : M →ₗ[R] N) :
    TrivSqZeroExt R M →+* TrivSqZeroExt R N :=
  (TrivSqZeroExt.map f).toRingHom.copy (fun x => ⟨x.fst, f x.snd⟩) (by
    funext x
    exact TrivSqZeroExt.ext (TrivSqZeroExt.fst_map f x).symm (TrivSqZeroExt.snd_map f x).symm)

private abbrev doubleDual (B : CommRingCat.{u}) :=
  CommRingCat.of (TrivSqZeroExt B (B × B))

private abbrev doubleDualFst (B : CommRingCat.{u}) : doubleDual B ⟶ dualBase B :=
  CommRingCat.ofHom (sqZeroMap (LinearMap.fst B B B))

private abbrev doubleDualSnd (B : CommRingCat.{u}) : doubleDual B ⟶ dualBase B :=
  CommRingCat.ofHom (sqZeroMap (LinearMap.snd B B B))

private abbrev doubleDualAdd (B : CommRingCat.{u}) : doubleDual B ⟶ dualBase B :=
  CommRingCat.ofHom (sqZeroMap (LinearMap.fst B B B + LinearMap.snd B B B))

private abbrev doubleDualInl (B : CommRingCat.{u}) : dualBase B ⟶ doubleDual B :=
  CommRingCat.ofHom (sqZeroMap (LinearMap.inl B B B))

private abbrev doubleDualInr (B : CommRingCat.{u}) : dualBase B ⟶ doubleDual B :=
  CommRingCat.ofHom (sqZeroMap (LinearMap.inr B B B))

private abbrev doubleDualIn (B : CommRingCat.{u}) : B ⟶ doubleDual B :=
  dualBaseIn B ≫ doubleDualInl B

private theorem doubleDual_hom_ext {D B : CommRingCat.{u}} {g h : D ⟶ doubleDual B}
    (h₁ : g ≫ doubleDualFst B = h ≫ doubleDualFst B)
    (h₂ : g ≫ doubleDualSnd B = h ≫ doubleDualSnd B) : g = h := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  have h₁' := congrArg (fun m : D ⟶ dualBase B => m x) h₁
  have h₂' := congrArg (fun m : D ⟶ dualBase B => m x) h₂
  have eq₁ : (g x).fst = (h x).fst := congrArg (fun a : DualNumber B => a.fst) h₁'
  have eq₂ : (g x).snd.1 = (h x).snd.1 := congrArg (fun a : DualNumber B => a.snd) h₁'
  have H := congrArg (fun a : DualNumber B => a.snd) h₂'
  have eq₃ : (g x).snd.2 = (h x).snd.2 := H
  exact TrivSqZeroExt.ext eq₁ (Prod.ext eq₂ eq₃)

private def doubleDualPair {D B : CommRingCat.{u}} (g h : D ⟶ dualBase B)
    (e : ∀ x : D, (g x).fst = (h x).fst) : D ⟶ doubleDual B :=
  CommRingCat.ofHom
    { toFun := fun x => ⟨(g x).fst, (g x).snd, (h x).snd⟩
      map_zero' := by rw [map_zero, map_zero]; rfl
      map_one' := by rw [map_one, map_one]; rfl
      map_add' := by intros; simp only [map_add]; rfl
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · change (g (x * y)).fst = (g x).fst * (g y).fst
          rw [map_mul, TrivSqZeroExt.fst_mul]
        · apply Prod.ext
          · change (g (x * y)).snd = (g x).fst * (g y).snd + (g x).snd * (g y).fst
            rw [map_mul]
            rfl
          · change (h (x * y)).snd = (g x).fst * (h y).snd + (h x).snd * (g y).fst
            rw [e x, e y, map_mul]
            rfl }

private theorem doubleDualPair_fst {D B : CommRingCat.{u}} (g h : D ⟶ dualBase B)
    (e : ∀ x : D, (g x).fst = (h x).fst) :
    doubleDualPair g h e ≫ doubleDualFst B = g := by
  ext x <;> rfl

private theorem doubleDualPair_snd {D B : CommRingCat.{u}} (g h : D ⟶ dualBase B)
    (e : ∀ x : D, (g x).fst = (h x).fst) :
    doubleDualPair g h e ≫ doubleDualSnd B = h := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext (e x) rfl

private theorem doubleDualPair_add {D B : CommRingCat.{u}} (f g h : D ⟶ dualBase B)
    (e : ∀ x : D, (f x).fst = (g x).fst) (e' : ∀ x : D, (f x).fst = (h x).fst)
    (esum : ∀ x : D, (f x).snd + (g x).snd = (h x).snd) :
    doubleDualPair f g e ≫ doubleDualAdd B = h := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext (e' x) (esum x)

private theorem doubleDual_fst_surjSpec (B : CommRingCat.{u}) :
    Surjective (Spec.map (doubleDualFst B)) := by
  apply spec_surjective_of_square_zero
  · intro x
    exact ⟨⟨x.fst, x.snd, 0⟩, TrivSqZeroExt.ext rfl rfl⟩
  · rw [← le_bot_iff, pow_two, Ideal.mul_le]
    intro x hx y hy
    change x * y = 0
    have hx' : x.fst = 0 := congrArg TrivSqZeroExt.fst
      (show doubleDualFst B x = 0 from hx)
    have hy' : y.fst = 0 := congrArg TrivSqZeroExt.fst
      (show doubleDualFst B y = 0 from hy)
    exact TrivSqZeroExt.ext (by simp [hx']) (by simp [hx', hy'])

private theorem doubleDual_ext_on_affine {B D : CommRingCat.{u}} {A : Scheme.{u}}
    (v : Spec D ⟶ A) [IsOpenImmersion v] (g h : Spec (doubleDual B) ⟶ A)
    (hg : Set.range g ⊆ Set.range v)
    (h₁ : Spec.map (doubleDualFst B) ≫ g = Spec.map (doubleDualFst B) ≫ h)
    (h₂ : Spec.map (doubleDualSnd B) ≫ g = Spec.map (doubleDualSnd B) ≫ h) :
    g = h := by
  letI := doubleDual_fst_surjSpec B
  have hh : Set.range h ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (Spec.map (doubleDualFst B)).surjective x
    rw [← Scheme.Hom.comp_apply, ← h₁, Scheme.Hom.comp_apply]
    exact hg (Set.mem_range_self _)
  let g' := IsOpenImmersion.lift v g hg
  let h' := IsOpenImmersion.lift v h hh
  have he : Spec.preimage g' = Spec.preimage h' := by
    apply doubleDual_hom_ext
    · apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
      apply (cancel_mono v).mp
      simpa only [Category.assoc, g', h', IsOpenImmersion.lift_fac] using h₁
    · apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
      apply (cancel_mono v).mp
      simpa only [Category.assoc, g', h', IsOpenImmersion.lift_fac] using h₂
  have H := congrArg (fun m => Spec.map m ≫ v) he
  simpa only [Spec.map_preimage, g', h', IsOpenImmersion.lift_fac] using H

open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

private noncomputable abbrev overSpec {K B : CommRingCat.{u}} (a : K ⟶ B) :
    Over (Spec K) := Over.mk (Spec.map a)

private noncomputable def overSpecMap {K B C : CommRingCat.{u}}
    {a : K ⟶ B} {b : K ⟶ C} (f : B ⟶ C) (hf : a ≫ f = b) :
    overSpec b ⟶ overSpec a :=
  Over.homMk (Spec.map f) (by
    change Spec.map f ≫ Spec.map a = Spec.map b
    rw [← Spec.map_comp, hf])

private theorem overSpecMap_comp_left {K B C D : CommRingCat.{u}}
    {a : K ⟶ B} {b : K ⟶ C} {c : K ⟶ D}
    (f : B ⟶ C) (g : C ⟶ D) (hf : a ≫ f = b) (hgg : b ≫ g = c) :
    (overSpecMap g hgg ≫ overSpecMap f hf).left = Spec.map (f ≫ g) :=
  (Spec.map_comp f g).symm

private theorem inl_fst (B : CommRingCat.{u}) :
    doubleDualInl B ≫ doubleDualFst B = 𝟙 _ := rfl

private theorem inr_snd (B : CommRingCat.{u}) :
    doubleDualInr B ≫ doubleDualSnd B = 𝟙 _ := rfl

private theorem inl_snd (B : CommRingCat.{u}) :
    doubleDualInl B ≫ doubleDualSnd B = dualBaseOut B ≫ dualBaseIn B := rfl

private theorem inr_fst (B : CommRingCat.{u}) :
    doubleDualInr B ≫ doubleDualFst B = dualBaseOut B ≫ dualBaseIn B := rfl

private theorem inl_add (B : CommRingCat.{u}) :
    doubleDualInl B ≫ doubleDualAdd B = 𝟙 _ := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext rfl (add_zero x.snd)

private theorem inr_add (B : CommRingCat.{u}) :
    doubleDualInr B ≫ doubleDualAdd B = 𝟙 _ := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext rfl (zero_add x.snd)

private noncomputable abbrev dualZeroMap {K B : CommRingCat.{u}} (a : K ⟶ B) :
    overSpec a ⟶ overSpec (a ≫ dualBaseIn B) :=
  overSpecMap (dualBaseOut B) (by rw [Category.assoc, dualBase_split, Category.comp_id])

private noncomputable abbrev doubleDualFirstMap {K B : CommRingCat.{u}} (a : K ⟶ B) :
    overSpec (a ≫ dualBaseIn B) ⟶ overSpec (a ≫ doubleDualIn B) :=
  overSpecMap (doubleDualFst B) (by rw [Category.assoc, doubleDualIn,
    Category.assoc, inl_fst, Category.comp_id])

private noncomputable abbrev doubleDualSecondMap {K B : CommRingCat.{u}} (a : K ⟶ B) :
    overSpec (a ≫ dualBaseIn B) ⟶ overSpec (a ≫ doubleDualIn B) :=
  overSpecMap (doubleDualSnd B) (by rw [Category.assoc, doubleDualIn, Category.assoc,
    inl_snd, ← Category.assoc (dualBaseIn B), dualBase_split, Category.id_comp])

private noncomputable abbrev doubleDualSumMap {K B : CommRingCat.{u}} (a : K ⟶ B) :
    overSpec (a ≫ dualBaseIn B) ⟶ overSpec (a ≫ doubleDualIn B) :=
  overSpecMap (doubleDualAdd B) (by rw [Category.assoc, doubleDualIn,
    Category.assoc, inl_add, Category.comp_id])

private theorem doubleDual_group_add {K B : CommRingCat.{u}} (a : K ⟶ B)
    (A : Over (Spec K)) [GrpObj A]
    {D : CommRingCat.{u}} (v : Spec D ⟶ A.left) [IsOpenImmersion v]
    (hv : Set.range (η[A]).left ⊆ Set.range v)
    (q : overSpec (a ≫ doubleDualIn B) ⟶ A)
    (g h : overSpec (a ≫ dualBaseIn B) ⟶ A)
    (hg₀ : dualZeroMap a ≫ g = 1) (hh₀ : dualZeroMap a ≫ h = 1)
    (h₁ : doubleDualFirstMap a ≫ q = g) (h₂ : doubleDualSecondMap a ≫ q = h) :
    doubleDualSumMap a ≫ q = g * h := by
  let P := overSpec (a ≫ doubleDualIn B)
  let Q := overSpec (a ≫ dualBaseIn B)
  let l : P ⟶ Q := overSpecMap (doubleDualInl B) (Category.assoc _ _ _)
  let r : P ⟶ Q := overSpecMap (doubleDualInr B) (by
    rw [Category.assoc, doubleDualIn]
    rfl)
  let f₁ := doubleDualFirstMap a
  let f₂ := doubleDualSecondMap a
  let s := doubleDualSumMap a
  let z := dualZeroMap a
  let π : Q ⟶ overSpec a := overSpecMap (dualBaseIn B) rfl
  have h₁l : f₁ ≫ l = 𝟙 Q := by
    apply Over.OverMorphism.ext
    rw [overSpecMap_comp_left, inl_fst, Spec.map_id]
    rfl
  have h₂r : f₂ ≫ r = 𝟙 Q := by
    apply Over.OverMorphism.ext
    rw [overSpecMap_comp_left, inr_snd, Spec.map_id]
    rfl
  have h₁r : f₁ ≫ r = π ≫ z := by
    apply Over.OverMorphism.ext
    rw [overSpecMap_comp_left, overSpecMap_comp_left, inr_fst]
  have h₂l : f₂ ≫ l = π ≫ z := by
    apply Over.OverMorphism.ext
    rw [overSpecMap_comp_left, overSpecMap_comp_left, inl_snd]
  have hsl : s ≫ l = 𝟙 Q := by
    apply Over.OverMorphism.ext
    rw [overSpecMap_comp_left, inl_add, Spec.map_id]
    rfl
  have hsr : s ≫ r = 𝟙 Q := by
    apply Over.OverMorphism.ext
    rw [overSpecMap_comp_left, inr_add, Spec.map_id]
    rfl
  have H₁ : f₁ ≫ q = f₁ ≫ ((l ≫ g) * (r ≫ h)) := by
    rw [show f₁ ≫ q = g from h₁, MonObj.comp_mul, ← Category.assoc, h₁l, Category.id_comp,
      ← Category.assoc, h₁r, Category.assoc, show z ≫ h = 1 from hh₀, MonObj.comp_one, mul_one]
  have H₂ : f₂ ≫ q = f₂ ≫ ((l ≫ g) * (r ≫ h)) := by
    rw [show f₂ ≫ q = h from h₂, MonObj.comp_mul, ← Category.assoc, h₂l, Category.assoc,
      show z ≫ g = 1 from hg₀, MonObj.comp_one, one_mul,
      ← Category.assoc, h₂r, Category.id_comp]
  have hrange : Set.range q.left ⊆ Set.range v := by
    letI := doubleDual_fst_surjSpec B
    have hz : Surjective (Spec.map (dualBaseOut B)) :=
      spec_surjective_of_square_zero _ (dualBaseOut_surjective _) (dualBaseOut_ker_sq _)
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (Spec.map (doubleDualFst B)).surjective x
    obtain ⟨w, rfl⟩ := (Spec.map (dualBaseOut B)).surjective y
    have hw := congrArg (fun m : overSpec a ⟶ A => m.left w)
      (show z ≫ f₁ ≫ q = 1 by rw [show f₁ ≫ q = g from h₁]; exact hg₀)
    change q.left (Spec.map (doubleDualFst B) (Spec.map (dualBaseOut B) w)) = _ at hw
    rw [hw]
    exact hv ⟨(overSpec a).hom w, rfl⟩
  have he : q = (l ≫ g) * (r ≫ h) := by
    apply Over.OverMorphism.ext
    exact doubleDual_ext_on_affine v _ _ hrange
      (congrArg (fun m : Q ⟶ A => m.left) H₁)
      (congrArg (fun m : Q ⟶ A => m.left) H₂)
  change s ≫ q = _
  rw [he, MonObj.comp_mul, ← Category.assoc s l g, ← Category.assoc s r h, hsl, hsr,
    Category.id_comp, Category.id_comp]

private theorem overSpecMap_comp {K B C D : CommRingCat.{u}}
    {a : K ⟶ B} {b : K ⟶ C} {c : K ⟶ D}
    (f : B ⟶ C) (g : C ⟶ D) (hf : a ≫ f = b) (hgg : b ≫ g = c) :
    overSpecMap g hgg ≫ overSpecMap f hf =
      overSpecMap (f ≫ g) (by rw [← Category.assoc, hf, hgg]) :=
  Over.OverMorphism.ext (overSpecMap_comp_left f g hf hgg)

private theorem overSpecMap_comp_eq {K B C D : CommRingCat.{u}}
    {a : K ⟶ B} {b : K ⟶ C} {c : K ⟶ D}
    (f : B ⟶ C) (g : C ⟶ D) (h : B ⟶ D)
    (hf : a ≫ f = b) (hgg : b ≫ g = c) (hh : a ≫ h = c) (he : f ≫ g = h) :
    overSpecMap g hgg ≫ overSpecMap f hf = overSpecMap h hh :=
  Over.OverMorphism.ext ((overSpecMap_comp_left f g hf hgg).trans (congrArg Spec.map he))

private theorem dualBaseIn_doubleDual {K B : CommRingCat.{u}} (a : K ⟶ B)
    (f : doubleDual B ⟶ dualBase B) (hf : doubleDualIn B ≫ f = dualBaseIn B) :
    overSpecMap f (show (a ≫ doubleDualIn B) ≫ f = a ≫ dualBaseIn B by
      rw [Category.assoc, hf]) ≫ overSpecMap (doubleDualIn B) rfl =
      overSpecMap (dualBaseIn B) rfl :=
  overSpecMap_comp_eq _ _ _ _ _ _ hf

private theorem doubleDualIn_fst (B : CommRingCat.{u}) :
    doubleDualIn B ≫ doubleDualFst B = dualBaseIn B := by
  rw [doubleDualIn, Category.assoc, inl_fst, Category.comp_id]

private theorem doubleDualIn_snd (B : CommRingCat.{u}) :
    doubleDualIn B ≫ doubleDualSnd B = dualBaseIn B := by
  rw [doubleDualIn, Category.assoc, inl_snd, ← Category.assoc (dualBaseIn B), dualBase_split,
    Category.id_comp]

private theorem doubleDualIn_add (B : CommRingCat.{u}) :
    doubleDualIn B ≫ doubleDualAdd B = dualBaseIn B := by
  rw [doubleDualIn, Category.assoc, inl_add, Category.comp_id]

private noncomputable def translatedPoint {K B D : CommRingCat.{u}}
    {a : K ⟶ B} {b : K ⟶ D} {A : Over (Spec K)} [GrpObj A]
    (v : overSpec b ⟶ A) (c : overSpec a ⟶ A)
    (d : D ⟶ dualBase B) (hd : b ≫ d = a ≫ dualBaseIn B) :
    overSpec (a ≫ dualBaseIn B) ⟶ A :=
  (overSpecMap d hd ≫ v) / (overSpecMap (dualBaseIn B) rfl ≫ c)

private theorem translatedPoint_zero {K B D : CommRingCat.{u}}
    {a : K ⟶ B} {b : K ⟶ D} {A : Over (Spec K)} [GrpObj A]
    (v : overSpec b ⟶ A) (c : D ⟶ B) (hc : b ≫ c = a)
    (d : D ⟶ dualBase B) (hd : b ≫ d = a ≫ dualBaseIn B)
    (h : d ≫ dualBaseOut B = c) :
    dualZeroMap a ≫ translatedPoint v (overSpecMap c hc ≫ v) d hd = 1 := by
  rw [translatedPoint, GrpObj.comp_div]
  simp only [← Category.assoc]
  rw [show dualZeroMap a ≫ overSpecMap d hd = overSpecMap c hc from
      overSpecMap_comp_eq _ _ _ _ _ _ h,
    show dualZeroMap a ≫ overSpecMap (dualBaseIn B) rfl = 𝟙 (overSpec a) from
      Over.OverMorphism.ext (by rw [overSpecMap_comp_left, dualBase_split, Spec.map_id]; rfl),
    Category.id_comp, div_self']

private theorem translatedPoint_add {K B C D : CommRingCat.{u}}
    {a : K ⟶ B} {b : K ⟶ D} {A : Over (Spec K)} [GrpObj A]
    (v : overSpec b ⟶ A)
    {w : Spec C ⟶ A.left} [IsOpenImmersion w]
    (hw : Set.range (η[A]).left ⊆ Set.range w)
    (c : D ⟶ B) (hc : b ≫ c = a)
    (d₁ d₂ d₃ : D ⟶ dualBase B)
    (h₁ : b ≫ d₁ = a ≫ dualBaseIn B) (h₂ : b ≫ d₂ = a ≫ dualBaseIn B)
    (h₃ : b ≫ d₃ = a ≫ dualBaseIn B)
    (h₁₀ : d₁ ≫ dualBaseOut B = c) (h₂₀ : d₂ ≫ dualBaseOut B = c)
    (h₃₀ : d₃ ≫ dualBaseOut B = c)
    (hsum : ∀ x : D, (d₁ x).snd + (d₂ x).snd = (d₃ x).snd) :
    translatedPoint v (overSpecMap c hc ≫ v) d₁ h₁ *
      translatedPoint v (overSpecMap c hc ≫ v) d₂ h₂ =
      translatedPoint v (overSpecMap c hc ≫ v) d₃ h₃ := by
  have eqOut (f : D ⟶ dualBase B) (e : f ≫ dualBaseOut B = c) (x : D) :
      (f x).fst = c x := congrArg (fun m : D ⟶ B => m x) e
  have ef (x : D) : (d₁ x).fst = (d₂ x).fst :=
    (eqOut _ h₁₀ x).trans (eqOut _ h₂₀ x).symm
  let d := doubleDualPair d₁ d₂ ef
  have df : d ≫ doubleDualFst B = d₁ := doubleDualPair_fst _ _ _
  have ds : d ≫ doubleDualSnd B = d₂ := doubleDualPair_snd _ _ _
  have da : d ≫ doubleDualAdd B = d₃ :=
    doubleDualPair_add _ _ _ _ (fun x => (eqOut _ h₁₀ x).trans (eqOut _ h₃₀ x).symm) hsum
  have hd : b ≫ d = a ≫ doubleDualIn B := by
    apply doubleDual_hom_ext
    · rw [Category.assoc, Category.assoc, df, h₁, doubleDualIn_fst]
    · rw [Category.assoc, Category.assoc, ds, h₂, doubleDualIn_snd]
  let c₀ := overSpecMap c hc ≫ v
  let q := (overSpecMap d hd ≫ v) / (overSpecMap (doubleDualIn B) rfl ≫ c₀)
  have restrict (f : doubleDual B ⟶ dualBase B) (hf : doubleDualIn B ≫ f = dualBaseIn B)
      (di : D ⟶ dualBase B) (hi : b ≫ di = a ≫ dualBaseIn B) (ei : d ≫ f = di) :
      overSpecMap f (by rw [Category.assoc, hf]) ≫ q = translatedPoint v c₀ di hi := by
    let fm : overSpec (a ≫ dualBaseIn B) ⟶ overSpec (a ≫ doubleDualIn B) :=
      overSpecMap f (by rw [Category.assoc, hf])
    change fm ≫ q = _
    dsimp only [q, translatedPoint]
    rw [GrpObj.comp_div, ← Category.assoc fm, ← Category.assoc fm]
    have e₁ : fm ≫ overSpecMap d hd = overSpecMap di hi :=
      overSpecMap_comp_eq d f di hd _ hi ei
    have e₂ : fm ≫ overSpecMap (doubleDualIn B) rfl = overSpecMap (dualBaseIn B) rfl :=
      dualBaseIn_doubleDual a f hf
    rw [e₁, e₂]
  exact ((doubleDual_group_add a A w hw q _ _
    (translatedPoint_zero v c hc d₁ h₁ h₁₀) (translatedPoint_zero v c hc d₂ h₂ h₂₀)
    (restrict _ (doubleDualIn_fst B) _ h₁ df)
    (restrict _ (doubleDualIn_snd B) _ h₂ ds)).symm).trans
    (restrict _ (doubleDualIn_add B) _ h₃ da)

private noncomputable abbrev wittSpecialOver {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) :=
  Over.mk (pullback.snd t (wittClosed p k))

private noncomputable abbrev wittDualOver {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) :=
  Over.mk (pullback.snd t (wittDualClosed p k) ≫ Spec.map (dualBaseIn (.of k)))

private noncomputable def wittSpecialOverMap {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t) :
    wittSpecialOver t ⟶ wittSpecialOver s :=
  Over.homMk (wittFiberMap f hf) (map_fiber_snd _ _ _)

private noncomputable def wittDualOverMap {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t) :
    wittDualOver t ⟶ wittDualOver s :=
  Over.homMk (wittDualMap f hf) (by
    change wittDualMap f hf ≫ _ ≫ _ = _
    rw [← Category.assoc, map_fiber_snd]
    rfl)

private noncomputable def wittDualOverProjection {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) :
    wittDualOver t ⟶ wittSpecialOver t :=
  Over.homMk (wittDualProjection t) (map_fiber_base_snd _ _ _)

private noncomputable def wittDualOverZero {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) :
    wittSpecialOver t ⟶ wittDualOver t :=
  Over.homMk (wittDualZero t) (by
    change wittDualZero t ≫ _ ≫ _ = _
    rw [← Category.assoc, wittDualZero, map_fiber_base_snd, Category.assoc, ← Spec.map_comp,
      dualBase_split, Spec.map_id, Category.comp_id]
    rfl)

private theorem wittDualOverZero_projection {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) :
    wittDualOverZero t ≫ wittDualOverProjection t = 𝟙 _ :=
  Over.OverMorphism.ext (wittDualZero_comp_projection t)

private theorem wittDualOverMap_projection {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t) :
    wittDualOverMap f hf ≫ wittDualOverProjection s =
      wittDualOverProjection t ≫ wittSpecialOverMap f hf :=
  Over.OverMorphism.ext (wittDualMap_zero f hf)

private theorem wittSpecialOverMap_comp {Y Z W : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} {r : W ⟶ wittSpec p k}
    (f : Y ⟶ Z) (g : Z ⟶ W) (hf : f ≫ s = t) (hgg : g ≫ r = s) :
    wittSpecialOverMap f hf ≫ wittSpecialOverMap g hgg =
      wittSpecialOverMap (f ≫ g) (by rw [Category.assoc, hgg, hf]) :=
  Over.OverMorphism.ext (map_fiber_comp _ f g hf hgg)

private theorem wittSpecialOverMap_eq {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} {f g : Y ⟶ Z}
    (hf : f ≫ s = t) (hgg : g ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ f = pullback.fst t (wittClosed p k) ≫ g) :
    wittSpecialOverMap f hf = wittSpecialOverMap g hgg := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simpa only [wittSpecialOverMap, Over.homMk_left, map_fiber_fst] using hr
  · simp only [wittSpecialOverMap, Over.homMk_left, map_fiber_snd]

private noncomputable def wittSpecialAffineIn {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    overSpec (wittQuotStructure t) ⟶ wittSpecialOver (Spec.map t) :=
  Over.homMk (wittQuot_isPullback t).isoPullback.hom (IsPullback.isoPullback_hom_snd _)

private noncomputable def wittDualAffineIn {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    overSpec (wittQuotStructure t ≫ dualBaseIn (wittQuot p B)) ⟶ wittDualOver (Spec.map t) :=
  Over.homMk (wittDual_isPullback t).isoPullback.hom (by
    change (wittDual_isPullback t).isoPullback.hom ≫ _ ≫ _ = Spec.map _
    rw [← Category.assoc, IsPullback.isoPullback_hom_snd, ← Spec.map_comp, commute_dualCatMap])

private theorem wittDualAffineIn_projection {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    wittDualAffineIn t ≫ wittDualOverProjection (Spec.map t) =
      overSpecMap (dualBaseIn (wittQuot p B)) rfl ≫ wittSpecialAffineIn t :=
  Over.OverMorphism.ext (wittDualProjection_affine t)

private theorem wittDualAffineIn_zero {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    wittSpecialAffineIn t ≫ wittDualOverZero (Spec.map t) =
      dualZeroMap (wittQuotStructure t) ≫ wittDualAffineIn t :=
  Over.OverMorphism.ext (wittDualZero_affine t)

private theorem wittSpecialAffineIn_map {B D : CommRingCat.{u}}
    (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D) (f : D ⟶ B) (hf : a ≫ f = t) :
    wittSpecialAffineIn t ≫ wittSpecialOverMap (Spec.map f) (by rw [← Spec.map_comp, hf]) =
      overSpecMap (residueCatMap p f) (wittQuotStructure_natural f hf) ≫ wittSpecialAffineIn a :=
  Over.OverMorphism.ext (wittQuot_affine_natural f hf)

private noncomputable def wittGlobalDelta {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    wittDualOver t ⟶ wittSpecialOver s :=
  let E := exists_wittDelta t s g h hgg hh hr
  Over.homMk E.choose E.choose_spec.2.1

private theorem wittGlobalDelta_on_chart {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h)
    {B : CommRingCat.{u}} (a : wittBase p k ⟶ B) [Flat (Spec.map a)]
    (v : Spec B ⟶ Y) (hv : v ≫ t = Spec.map a)
    (c : WittAffineChart a s (v ≫ g) (v ≫ h)) :
    wittDualMap v hv ≫ (wittGlobalDelta g h hgg hh hr).left =
      c.delta (wittRed_precomp v hv g h hr) :=
  (exists_wittDelta t s g h hgg hh hr).choose_spec.1 _ _ _ hv c

private theorem wittGlobalDelta_zero {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    wittDualOverZero t ≫ wittGlobalDelta g h hgg hh hr = wittSpecialOverMap h hh :=
  Over.OverMorphism.ext (exists_wittDelta t s g h hgg hh hr).choose_spec.2.2.1

private theorem wittGlobalDelta_eq {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    wittGlobalDelta g h hgg hh hr = wittDualOverProjection t ≫ wittSpecialOverMap h hh ↔
      g = h :=
  ⟨fun e => (exists_wittDelta t s g h hgg hh hr).choose_spec.2.2.2.mp
    (congrArg (fun m : wittDualOver t ⟶ wittSpecialOver s => m.left) e),
   fun e => Over.OverMorphism.ext
     ((exists_wittDelta t s g h hgg hh hr).choose_spec.2.2.2.mpr e)⟩

private noncomputable def wittObstruction {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    wittDualOver t ⟶ A :=
  (wittGlobalDelta g h hgg hh hr ≫ j) /
    (wittDualOverProjection t ≫ wittSpecialOverMap h hh ≫ j)

private theorem wittObstruction_zero {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    wittDualOverZero t ≫ wittObstruction j g h hgg hh hr = 1 := by
  rw [wittObstruction, GrpObj.comp_div, ← Category.assoc, wittGlobalDelta_zero,
    ← Category.assoc, wittDualOverZero_projection, Category.id_comp, div_self']

private theorem wittObstruction_eq {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A) [Mono j]
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    wittObstruction j g h hgg hh hr = 1 ↔ g = h := by
  rw [wittObstruction, div_eq_one, ← Category.assoc, cancel_mono, wittGlobalDelta_eq]

private theorem WittAffineChart.ringDelta_zero
    {X : Scheme.{u}} {s : X ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B} [Flat (Spec.map t)]
    {g h : Spec B ⟶ X} (c : WittAffineChart t s g h)
    (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :
    c.ringDelta hr ≫ dualBaseOut (wittQuot p B) = residueCatMap p c.f₂ := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (c.ringDelta_apply hr y).1

private theorem WittAffineChart.ringDelta_over
    {X : Scheme.{u}} {s : X ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B} [Flat (Spec.map t)]
    {g h : Spec B ⟶ X} (c : WittAffineChart t s g h)
    (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :
    wittQuotStructure c.a ≫ c.ringDelta hr = wittQuotStructure t ≫ dualBaseIn (wittQuot p B) :=
  (c.exists_ringDelta hr).choose_spec.2

private theorem wittObstruction_on_chart {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h)
    {B : CommRingCat.{u}} (a : wittBase p k ⟶ B) [Flat (Spec.map a)]
    (v : Spec B ⟶ Y) (hv : v ≫ t = Spec.map a)
    (c : WittAffineChart a s (v ≫ g) (v ≫ h)) :
    let e := wittRed_precomp v hv g h hr
    let c₀ := residueCatMap p c.f₂
    let hc₀ := wittQuotStructure_natural c.f₂ c.a₂
    let v₀ := wittSpecialAffineIn c.a ≫
      wittSpecialOverMap c.v (Spec.map_preimage _).symm ≫ j
    wittDualAffineIn a ≫ wittDualOverMap v hv ≫ wittObstruction j g h hgg hh hr =
      translatedPoint v₀ (overSpecMap c₀ hc₀ ≫ v₀) (c.ringDelta e)
        (c.ringDelta_over e) := by
  intro e c₀ hc₀ v₀
  have hδ : wittDualAffineIn a ≫ wittDualOverMap v hv ≫ wittGlobalDelta g h hgg hh hr ≫ j =
      overSpecMap (c.ringDelta e) (c.ringDelta_over e) ≫ v₀ := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Category.assoc, wittDualOverMap, Over.homMk_left, v₀]
    rw [← Category.assoc (wittDualMap v hv),
      wittGlobalDelta_on_chart g h hgg hh hr a v hv c]
    simp only [WittAffineChart.delta, wittAffineDelta, Category.assoc, wittDualAffineIn,
      wittSpecialAffineIn, wittSpecialOverMap, overSpecMap, Over.homMk_left, Iso.hom_inv_id_assoc]
  have hβ : wittSpecialAffineIn a ≫ wittSpecialOverMap v hv ≫ wittSpecialOverMap h hh ≫ j =
      overSpecMap c₀ hc₀ ≫ v₀ := by
    have hu₀ : Spec.map c.f₂ ≫ Spec.map c.a = Spec.map a := by rw [← Spec.map_comp, c.a₂]
    have hq₀ : c.v ≫ s = Spec.map c.a := (Spec.map_preimage _).symm
    let u := wittSpecialOverMap (Spec.map c.f₂) hu₀
    let q := wittSpecialOverMap c.v hq₀
    have hq : u ≫ q = wittSpecialOverMap v hv ≫ wittSpecialOverMap h hh := by
      apply Over.OverMorphism.ext
      exact (map_fiber_comp _ (Spec.map c.f₂) c.v hu₀ hq₀).trans
        ((wittFiberMap_congr _ _ c.fac₂).trans (map_fiber_comp _ v h hv hh).symm)
    have hu : wittSpecialAffineIn a ≫ u = overSpecMap c₀ hc₀ ≫ wittSpecialAffineIn c.a :=
      wittSpecialAffineIn_map a c.a c.f₂ c.a₂
    calc
      _ = (wittSpecialAffineIn a ≫ u) ≫ q ≫ j := by
        rw [Category.assoc, ← Category.assoc u q j, hq, Category.assoc]
      _ = _ := by rw [hu]; simp only [v₀, q, Category.assoc]
  change _ = (overSpecMap (c.ringDelta e) _ ≫ v₀) /
    (overSpecMap (dualBaseIn (wittQuot p B)) rfl ≫ (overSpecMap c₀ hc₀ ≫ v₀))
  rw [← Category.assoc (wittDualAffineIn a), wittObstruction, GrpObj.comp_div]
  apply congrArg₂ (· / ·)
  · simpa only [Category.assoc] using hδ
  · rw [Category.assoc, ← Category.assoc (wittDualOverMap v hv), wittDualOverMap_projection]
    simp only [Category.assoc]
    rw [← Category.assoc (wittDualAffineIn a) (wittDualOverProjection (Spec.map a)),
      wittDualAffineIn_projection]
    simpa only [Category.assoc] using
      congrArg (overSpecMap (dualBaseIn (wittQuot p B)) rfl ≫ ·) hβ

private theorem residueCatMap_eq {B D : CommRingCat.{u}} (p : ℕ) (f g : D ⟶ B)
    (e : f ≫ wittReduce p B = g ≫ wittReduce p B) :
    residueCatMap p f = residueCatMap p g := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change residueMap p f.hom (reduce p y) = residueMap p g.hom (reduce p y)
  rw [residueMap_reduce, residueMap_reduce]
  exact congrArg (fun m : D ⟶ wittQuot p B => m y) e

private theorem wittDualOver_hom_ext {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {A : Over (Spec (.of k))} (g h : wittDualOver t ⟶ A)
    (B : Y → CommRingCat.{u}) (v : ∀ y, Spec (B y) ⟶ Y)
    (hv : ∀ y, IsOpenImmersion (v y)) (hv' : ∀ y, y ∈ Set.range (v y))
    (a : ∀ y, wittBase p k ⟶ B y) (ha : ∀ y, v y ≫ t = Spec.map (a y))
    (e : ∀ y, wittDualAffineIn (a y) ≫ wittDualOverMap (v y) (ha y) ≫ g =
      wittDualAffineIn (a y) ≫ wittDualOverMap (v y) (ha y) ≫ h) :
    g = h := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => Spec (B y)) v
    (fun y => ⟨y, hv' y⟩) hv
  let i := wittDualClosed p k
  let 𝒱 := Scheme.Cover.copy (P := @IsOpenImmersion) (𝒰.pullback₁ (pullback.fst t i))
    𝒰.I₀ (fun y => pullback (Spec.map (a y)) i)
    (fun y => map_fiber i (v y) (ha y)) (Equiv.refl _)
    (fun y => (map_fiber_isPullback (v y) (ha y) i).isoPullback)
    (fun y => (map_fiber_isPullback (v y) (ha y) i).isoPullback_hom_fst.symm)
  apply Over.OverMorphism.ext
  apply 𝒱.hom_ext
  intro y
  change ↥Y at y
  apply (cancel_epi (wittDual_isPullback (a y)).isoPullback.hom).mp
  exact congrArg (fun m => Over.Hom.left m) (e y)

private theorem wittObstruction_add_on_chart {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    {C : CommRingCat.{u}} (w : Spec C ⟶ A.left) [IsOpenImmersion w]
    (hw : Set.range (η[A]).left ⊆ Set.range w)
    (g₁ g₂ g₃ : Y ⟶ X) (h₁ : g₁ ≫ s = t) (h₂ : g₂ ≫ s = t) (h₃ : g₃ ≫ s = t)
    (r₁₂ : pullback.fst t (wittClosed p k) ≫ g₁ = pullback.fst t (wittClosed p k) ≫ g₂)
    (r₂₃ : pullback.fst t (wittClosed p k) ≫ g₂ = pullback.fst t (wittClosed p k) ≫ g₃)
    {B D : CommRingCat.{u}} (a : wittBase p k ⟶ B) [Flat (Spec.map a)]
    (v : Spec B ⟶ Y) (hv : v ≫ t = Spec.map a)
    (q : Spec D ⟶ X) [IsOpenImmersion q]
    (f₁ f₂ f₃ : D ⟶ B)
    (e₁ : Spec.map f₁ ≫ q = v ≫ g₁) (e₂ : Spec.map f₂ ≫ q = v ≫ g₂)
    (e₃ : Spec.map f₃ ≫ q = v ≫ g₃) :
    wittDualAffineIn a ≫ wittDualOverMap v hv ≫
      (wittObstruction j g₁ g₂ h₁ h₂ r₁₂ * wittObstruction j g₂ g₃ h₂ h₃ r₂₃) =
    wittDualAffineIn a ≫ wittDualOverMap v hv ≫
      wittObstruction j g₁ g₃ h₁ h₃ (r₁₂.trans r₂₃) := by
  let chart {g h : Y ⟶ X} {f f' : D ⟶ B}
      (hgg : g ≫ s = t) (hh : h ≫ s = t)
      (e : Spec.map f ≫ q = v ≫ g) (e' : Spec.map f' ≫ q = v ≫ h) :
      WittAffineChart a s (v ≫ g) (v ≫ h) :=
    ⟨D, q, inferInstance, f, f', e, e',
      by rw [← Category.assoc, e, Category.assoc, hgg, hv],
      by rw [← Category.assoc, e', Category.assoc, hh, hv]⟩
  let c₁₂ := chart h₁ h₂ e₁ e₂
  let c₂₃ := chart h₂ h₃ e₂ e₃
  let c₁₃ := chart h₁ h₃ e₁ e₃
  let l₁₂ := wittRed_precomp v hv g₁ g₂ r₁₂
  let l₂₃ := wittRed_precomp v hv g₂ g₃ r₂₃
  let l₁₃ := wittRed_precomp v hv g₁ g₃ (r₁₂.trans r₂₃)
  have hred : residueCatMap p f₂ = residueCatMap p f₃ :=
    residueCatMap_eq p f₂ f₃ ((wittAffine_reduction_eq a f₂ f₃).mp (c₂₃.reduction l₂₃))
  let q₀ := wittSpecialAffineIn c₂₃.a ≫
    wittSpecialOverMap q (Spec.map_preimage _).symm ≫ j
  have hbase : overSpecMap (residueCatMap p f₂) (wittQuotStructure_natural f₂ c₁₂.a₂) ≫ q₀ =
      overSpecMap (residueCatMap p f₃) (wittQuotStructure_natural f₃ c₂₃.a₂) ≫ q₀ := by
    apply Over.OverMorphism.ext
    exact congrArg (fun m => Spec.map m ≫ q₀.left) hred
  have H := translatedPoint_add q₀ hw (residueCatMap p f₃)
    (wittQuotStructure_natural f₃ c₂₃.a₂)
    (c₁₂.ringDelta l₁₂) (c₂₃.ringDelta l₂₃) (c₁₃.ringDelta l₁₃)
    (c₁₂.ringDelta_over l₁₂) (c₂₃.ringDelta_over l₂₃) (c₁₃.ringDelta_over l₁₃)
    ((c₁₂.ringDelta_zero l₁₂).trans hred) (c₂₃.ringDelta_zero l₂₃) (c₁₃.ringDelta_zero l₁₃)
    (by
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply residueMul_injective (witt_natCast_sq a) (affine_witt_mul_exact a)
      rw [map_add, (c₁₂.ringDelta_apply l₁₂ y).2, (c₂₃.ringDelta_apply l₂₃ y).2,
        (c₁₃.ringDelta_apply l₁₃ y).2]
      change f₁ y - f₂ y + (f₂ y - f₃ y) = f₁ y - f₃ y
      abel)
  rw [MonObj.comp_mul, MonObj.comp_mul, wittObstruction_on_chart j _ _ _ _ _ a v hv c₁₂,
    wittObstruction_on_chart j _ _ _ _ _ a v hv c₂₃,
    wittObstruction_on_chart j _ _ _ _ _ a v hv c₁₃]
  change translatedPoint q₀
      (overSpecMap (residueCatMap p f₂) (wittQuotStructure_natural f₂ c₁₂.a₂) ≫ q₀)
        (c₁₂.ringDelta l₁₂) _ *
    translatedPoint q₀
      (overSpecMap (residueCatMap p f₃) (wittQuotStructure_natural f₃ c₂₃.a₂) ≫ q₀)
        (c₂₃.ringDelta l₂₃) _ = _
  rw [hbase]
  exact H

set_option maxHeartbeats 500000 in
private theorem wittObstruction_add {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    (g₁ g₂ g₃ : Y ⟶ X) (h₁ : g₁ ≫ s = t) (h₂ : g₂ ≫ s = t) (h₃ : g₃ ≫ s = t)
    (r₁₂ : pullback.fst t (wittClosed p k) ≫ g₁ = pullback.fst t (wittClosed p k) ≫ g₂)
    (r₂₃ : pullback.fst t (wittClosed p k) ≫ g₂ = pullback.fst t (wittClosed p k) ≫ g₃) :
    wittObstruction j g₁ g₂ h₁ h₂ r₁₂ * wittObstruction j g₂ g₃ h₂ h₃ r₂₃ =
      wittObstruction j g₁ g₃ h₁ h₃ (r₁₂.trans r₂₃) := by
  obtain ⟨c, x, hx⟩ := A.left.affineCover.exists_eq ((η[A]).left (IsLocalRing.closedPoint k))
  let V := A.left.affineCover.X c
  let w := V.isoSpec.inv ≫ A.left.affineCover.f c
  have hw : Set.range (η[A]).left ⊆ Set.range w := by
    rintro _ ⟨y, rfl⟩
    change ↥(Spec (.of k)) at y
    rw [Subsingleton.elim y (IsLocalRing.closedPoint k)]
    exact ⟨V.isoSpec.hom x, by simpa [w] using hx⟩
  choose B D v q hv hq hmem hq₁ hq₂ using
    affine_chart_range g₁ g₂ (witt_fiber_pointwise_eq t g₁ g₂ r₁₂)
  let a (y : Y) := Spec.preimage (v y ≫ t)
  have ha (y : Y) : v y ≫ t = Spec.map (a y) := (Spec.map_preimage _).symm
  apply wittDualOver_hom_ext _ _ B v hv hmem a ha
  intro y
  have : IsOpenImmersion (v y) := hv y
  have : IsOpenImmersion (q y) := hq y
  have : Flat (Spec.map (a y)) := by rw [← ha]; infer_instance
  have hq₃ : Set.range (v y ≫ g₃) ⊆ Set.range (q y) := by
    rintro _ ⟨z, rfl⟩
    change g₃ (v y z) ∈ Set.range (q y)
    rw [← witt_fiber_pointwise_eq t g₂ g₃ r₂₃]
    exact hq₂ y (Set.mem_range_self z)
  let f₁ := Spec.preimage (IsOpenImmersion.lift (q y) (v y ≫ g₁) (hq₁ y))
  let f₂ := Spec.preimage (IsOpenImmersion.lift (q y) (v y ≫ g₂) (hq₂ y))
  let f₃ := Spec.preimage (IsOpenImmersion.lift (q y) (v y ≫ g₃) hq₃)
  exact wittObstruction_add_on_chart j w hw _ _ _ h₁ h₂ h₃ r₁₂ r₂₃ (a y) (v y) (ha y)
    (q y) f₁ f₂ f₃ (by simp [f₁]) (by simp [f₂]) (by simp [f₃])

private theorem wittDualOverMap_comp {W Y Z : Scheme.{u}}
    {t : W ⟶ wittSpec p k} {s : Y ⟶ wittSpec p k} {r : Z ⟶ wittSpec p k}
    (a : W ⟶ Y) (b : Y ⟶ Z) (ha : a ≫ s = t) (hb : b ≫ r = s) :
    wittDualOverMap a ha ≫ wittDualOverMap b hb =
      wittDualOverMap (a ≫ b) (by rw [Category.assoc, hb, ha]) :=
  Over.OverMorphism.ext (wittDualMap_comp a b ha hb)

private theorem wittDualOverMap_id {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) :
    wittDualOverMap (𝟙 Y) (Category.id_comp t) = 𝟙 (wittDualOver t) :=
  Over.OverMorphism.ext (map_fiber_id t (wittDualClosed p k))

private theorem wittDualOverMap_congr {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} {f g : Y ⟶ Z}
    (hf : f ≫ s = t) (hgg : g ≫ s = t) (e : f = g) :
    wittDualOverMap f hf = wittDualOverMap g hgg := by
  subst g
  rfl

private theorem wittGlobalDelta_precomp {Y Z X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {v : Z ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [Flat v] [IsSeparated t] [IsSeparated v] [X.IsSeparated]
    (f : Z ⟶ Y) (hf : f ≫ t = v)
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    wittDualOverMap f hf ≫ wittGlobalDelta g h hgg hh hr =
      wittGlobalDelta (f ≫ g) (f ≫ h)
        (by rw [Category.assoc, hgg, hf]) (by rw [Category.assoc, hh, hf])
        (wittRed_precomp f hf g h hr) := by
  have hred := wittRed_precomp f hf g h hr
  choose B D a b ha hb hai h₁ h₂ using
    affine_chart_range (f ≫ g) (f ≫ h) (witt_fiber_pointwise_eq v _ _ hred)
  let c (y : Z) := Spec.preimage (a y ≫ v)
  have hc (y : Z) : a y ≫ v = Spec.map (c y) := (Spec.map_preimage _).symm
  apply wittDualOver_hom_ext _ _ B a ha hai c hc
  intro y
  have : IsOpenImmersion (a y) := ha y
  have : IsOpenImmersion (b y) := hb y
  have : Flat (Spec.map (c y)) := by rw [← hc]; infer_instance
  have hca : (a y ≫ f) ≫ t = Spec.map (c y) := by rw [Category.assoc, hf, hc]
  let s₁ := WittAffineChart.ofRange (by rw [Category.assoc, Category.assoc, hgg, hf, hc])
    (by rw [Category.assoc, Category.assoc, hh, hf, hc]) (b y) (h₁ y) (h₂ y)
  let s₂ := WittAffineChart.ofRange (by rw [Category.assoc, hgg, hca])
    (by rw [Category.assoc, hh, hca]) (b y)
    (by rw [Category.assoc]; exact h₁ y) (by rw [Category.assoc]; exact h₂ y)
  rw [← Category.assoc (wittDualOverMap (a y) (hc y)), wittDualOverMap_comp]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, wittDualOverMap, Over.homMk_left]
  rw [wittGlobalDelta_on_chart g h hgg hh hr (c y) (a y ≫ f) hca s₂,
    wittGlobalDelta_on_chart (f ≫ g) (f ≫ h) _ _ hred (c y) (a y) (hc y) s₁]
  exact congrArg ((wittDualAffineIn (c y)).left ≫ ·)
    (s₂.delta_congr s₁ (Category.assoc _ _ _) (Category.assoc _ _ _) _ _)

private theorem wittObstruction_precomp {Y Z X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {v : Z ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [Flat v] [IsSeparated t] [IsSeparated v] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    (f : Z ⟶ Y) (hf : f ≫ t = v)
    (g h : Y ⟶ X) (hgg : g ≫ s = t) (hh : h ≫ s = t)
    (hr : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h) :
    wittDualOverMap f hf ≫ wittObstruction j g h hgg hh hr =
      wittObstruction j (f ≫ g) (f ≫ h)
        (by rw [Category.assoc, hgg, hf]) (by rw [Category.assoc, hh, hf])
        (wittRed_precomp f hf g h hr) := by
  dsimp only [wittObstruction]
  rw [GrpObj.comp_div]
  apply congrArg₂ (· / ·)
  · rw [← Category.assoc (wittDualOverMap f hf) (wittGlobalDelta _ _ _ _ _),
      wittGlobalDelta_precomp]
  · rw [← Category.assoc (wittDualOverMap f hf) (wittDualOverProjection t),
      wittDualOverMap_projection]
    simp only [Category.assoc]
    rw [← Category.assoc (wittSpecialOverMap f hf) (wittSpecialOverMap h hh),
      wittSpecialOverMap_comp]

private theorem wittObstruction_congr {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    {g h g' h' : Y ⟶ X} (eg : g = g') (eh : h = h')
    (hgg : g ≫ s = t) (hh : h ≫ s = t) (hg' : g' ≫ s = t) (hh' : h' ≫ s = t)
    (r : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h)
    (r' : pullback.fst t (wittClosed p k) ≫ g' = pullback.fst t (wittClosed p k) ≫ h') :
    wittObstruction j g h hgg hh r = wittObstruction j g' h' hg' hh' r' := by
  subst g'
  subst h'
  rfl

private theorem wittObstruction_cancel {Y X : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : X ⟶ wittSpec p k}
    [Flat t] [IsSeparated t] [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A) [Mono j]
    (g₁ g₂ h : Y ⟶ X) (h₁ : g₁ ≫ s = t) (h₂ : g₂ ≫ s = t) (hh : h ≫ s = t)
    (r₁ : pullback.fst t (wittClosed p k) ≫ g₁ = pullback.fst t (wittClosed p k) ≫ h)
    (r₂ : pullback.fst t (wittClosed p k) ≫ g₂ = pullback.fst t (wittClosed p k) ≫ h)
    (he : wittObstruction j g₁ h h₁ hh r₁ = wittObstruction j g₂ h h₂ hh r₂) : g₁ = g₂ := by
  apply (wittObstruction_eq j g₁ g₂ h₁ h₂ (r₁.trans r₂.symm)).mp
  have H := wittObstruction_add j g₁ g₂ h h₁ h₂ hh (r₁.trans r₂.symm) r₂
  exact mul_right_cancel (H.trans (he.trans (one_mul _).symm))

private theorem wittGlobalDelta_eq_chart
    {X : Scheme.{u}} {s : X ⟶ wittSpec p k} [X.IsSeparated]
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B} [Flat (Spec.map t)] [IsSeparated (Spec.map t)]
    {g h : Spec B ⟶ X} (c : WittAffineChart t s g h)
    (hgg : g ≫ s = Spec.map t) (hh : h ≫ s = Spec.map t)
    (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
      pullback.fst (Spec.map t) (wittClosed p k) ≫ h) :
    (wittGlobalDelta g h hgg hh hr).left = c.delta hr := by
  let c' : WittAffineChart t s (𝟙 (Spec B) ≫ g) (𝟙 (Spec B) ≫ h) :=
    ⟨c.D, c.v, c.openImm, c.f₁, c.f₂,
      c.fac₁.trans (Category.id_comp g).symm, c.fac₂.trans (Category.id_comp h).symm,
      c.over₁, c.over₂⟩
  have H := wittGlobalDelta_on_chart g h hgg hh hr t (𝟙 (Spec B)) (Category.id_comp _) c'
  rw [show wittDualMap (𝟙 (Spec B)) (Category.id_comp (Spec.map t)) = 𝟙 _ from
    map_fiber_id (Spec.map t) (wittDualClosed p k), Category.id_comp] at H
  exact H.trans (c'.delta_congr c (Category.id_comp _) (Category.id_comp _) _ _)

private theorem wittObstruction_correct_on_chart
    {X : Scheme.{u}} {s : X ⟶ wittSpec p k} [X.IsSeparated]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ≅ A)
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B}
    [Flat (Spec.map t)] [IsSeparated (Spec.map t)]
    {h : Spec B ⟶ X} (hh : h ≫ s = Spec.map t)
    (c : WittAffineChart t s h h)
    (a : wittDualOver (Spec.map t) ⟶ A)
    (ha : wittDualOverZero (Spec.map t) ≫ a = 1) :
    ∃ (g : Spec B ⟶ X) (hgg : g ≫ s = Spec.map t)
      (hr : pullback.fst (Spec.map t) (wittClosed p k) ≫ g =
        pullback.fst (Spec.map t) (wittClosed p k) ≫ h),
      wittObstruction j.hom g h hgg hh hr = a := by
  let b := wittDualOverProjection (Spec.map t) ≫ wittSpecialOverMap h hh ≫ j.hom
  let δ := (a * b) ≫ j.inv
  have hb : wittDualOverZero (Spec.map t) ≫ b = wittSpecialOverMap h hh ≫ j.hom := by
    change wittDualOverZero (Spec.map t) ≫
      wittDualOverProjection (Spec.map t) ≫ wittSpecialOverMap h hh ≫ j.hom = _
    rw [← Category.assoc (wittDualOverZero (Spec.map t)) (wittDualOverProjection (Spec.map t)),
      wittDualOverZero_projection, Category.id_comp]
  have hδ₀ : wittDualOverZero (Spec.map t) ≫ δ = wittSpecialOverMap h hh := by
    dsimp only [δ]
    rw [← Category.assoc (wittDualOverZero (Spec.map t)), MonObj.comp_mul, ha, one_mul,
      hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨g, hgg, hr, c', e⟩ := c.correct δ.left (Over.w δ) hh
    (congrArg (fun m => Over.Hom.left m) hδ₀)
  refine ⟨g, hgg, hr, ?_⟩
  have he : wittGlobalDelta g h hgg hh hr = δ :=
    Over.OverMorphism.ext ((wittGlobalDelta_eq_chart c' hgg hh hr).trans e)
  change (wittGlobalDelta g h hgg hh hr ≫ j.hom) / b = a
  rw [he]
  dsimp only [δ]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, mul_div_cancel_right]

private theorem wittDualOverZero_natural {Y Z : Scheme.{u}}
    {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t) :
    wittDualOverZero t ≫ wittDualOverMap f hf =
      wittSpecialOverMap f hf ≫ wittDualOverZero s :=
  Over.OverMorphism.ext (wittZero_natural f hf).symm

private theorem wittObstruction_equalized_on_overlap {X Y U V : Scheme.{u}}
    {s : X ⟶ wittSpec p k} {t : Y ⟶ wittSpec p k}
    {tU : U ⟶ wittSpec p k} {tV : V ⟶ wittSpec p k}
    [X.IsSeparated] [Flat tU] [Flat tV] [IsSeparated tU] [IsSeparated tV]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ≅ A)
    (u : U ⟶ Y) (v : V ⟶ Y) [IsOpenImmersion u] [IsOpenImmersion v]
    (hu : u ≫ t = tU) (hv : v ≫ t = tV)
    (h : Y ⟶ X) (hh : h ≫ s = t)
    (gU : U ⟶ X) (gV : V ⟶ X) (hgU : gU ≫ s = tU) (hgV : gV ≫ s = tV)
    (rU : pullback.fst tU (wittClosed p k) ≫ gU =
      pullback.fst tU (wittClosed p k) ≫ (u ≫ h))
    (rV : pullback.fst tV (wittClosed p k) ≫ gV =
      pullback.fst tV (wittClosed p k) ≫ (v ≫ h))
    (a : wittDualOver t ⟶ A)
    (eU : wittObstruction j.hom gU (u ≫ h) hgU
      (by rw [Category.assoc, hh, hu]) rU = wittDualOverMap u hu ≫ a)
    (eV : wittObstruction j.hom gV (v ≫ h) hgV
      (by rw [Category.assoc, hh, hv]) rV = wittDualOverMap v hv ≫ a) :
    pullback.fst u v ≫ gU = pullback.snd u v ≫ gV := by
  let f := pullback.fst u v
  let g := pullback.snd u v
  let tP := f ≫ tU
  have hf : f ≫ tU = tP := rfl
  have hw : f ≫ u = g ≫ v := pullback.condition
  have hg : g ≫ tV = tP := by rw [← hv, ← Category.assoc, ← hw, Category.assoc, hu, hf]
  have : Flat tP := inferInstanceAs (Flat (f ≫ tU))
  have : IsSeparated tP := inferInstanceAs (IsSeparated (f ≫ tU))
  have hu' : (u ≫ h) ≫ s = tU := by rw [Category.assoc, hh, hu]
  have hv' : (v ≫ h) ≫ s = tV := by rw [Category.assoc, hh, hv]
  have hhh : f ≫ (u ≫ h) = g ≫ (v ≫ h) := by rw [← Category.assoc, hw, Category.assoc]
  have rrU := wittRed_precomp f hf gU (u ≫ h) rU
  have rrV := wittRed_precomp g hg gV (v ≫ h) rV
  have rrV' : pullback.fst tP (wittClosed p k) ≫ (g ≫ gV) =
      pullback.fst tP (wittClosed p k) ≫ (f ≫ (u ≫ h)) :=
    rrV.trans (congrArg _ hhh.symm)
  have pU : (f ≫ gU) ≫ s = tP := by rw [Category.assoc, hgU, hf]
  have pV : (g ≫ gV) ≫ s = tP := by rw [Category.assoc, hgV, hg]
  have phU : (f ≫ (u ≫ h)) ≫ s = tP := by rw [Category.assoc, hu', hf]
  have phV : (g ≫ (v ≫ h)) ≫ s = tP := by rw [Category.assoc, hv', hg]
  apply wittObstruction_cancel j.hom _ _ _ pU pV phU rrU rrV'
  calc
    _ = (wittDualOverMap f hf ≫ wittDualOverMap u hu) ≫ a := by
      rw [Category.assoc, ← eU]
      exact (wittObstruction_precomp j.hom f hf gU (u ≫ h) hgU hu' rU).symm
    _ = (wittDualOverMap g hg ≫ wittDualOverMap v hv) ≫ a := by
      rw [wittDualOverMap_comp, wittDualOverMap_comp]
      exact congrArg (· ≫ a) (wittDualOverMap_congr _ _ hw)
    _ = wittObstruction j.hom (g ≫ gV) (g ≫ (v ≫ h)) pV phV rrV := by
      rw [Category.assoc, ← eV]
      exact wittObstruction_precomp j.hom g hg gV (v ≫ h) hgV hv' rV
    _ = _ := wittObstruction_congr j.hom rfl hhh.symm pV phV pV phU rrV rrV'

private theorem wittObstruction_correct {X Y : Scheme.{u}}
    {s : X ⟶ wittSpec p k} {t : Y ⟶ wittSpec p k}
    [X.IsSeparated] [Flat t] [IsSeparated t]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ≅ A)
    (h : Y ⟶ X) (hh : h ≫ s = t) (a : wittDualOver t ⟶ A)
    (ha : wittDualOverZero t ≫ a = 1) :
    ∃ (g : Y ⟶ X) (hg : g ≫ s = t)
      (r : pullback.fst t (wittClosed p k) ≫ g = pullback.fst t (wittClosed p k) ≫ h),
      wittObstruction j.hom g h hg hh r = a := by
  choose B D v w hv hw hcover hrange _ using affine_chart_range h h (fun _ => rfl)
  let b (y : Y) := Spec.preimage (v y ≫ t)
  have hb (y : Y) : v y ≫ t = Spec.map (b y) := (Spec.map_preimage _).symm
  letI (y : Y) : IsOpenImmersion (v y) := hv y
  letI (y : Y) : IsOpenImmersion (w y) := hw y
  letI (y : Y) : Flat (Spec.map (b y)) := by rw [← hb]; infer_instance
  letI (y : Y) : IsSeparated (Spec.map (b y)) := by rw [← hb]; infer_instance
  have h₁ (y : Y) : (v y ≫ h) ≫ s = Spec.map (b y) := by rw [Category.assoc, hh, hb]
  have H (y : Y) := wittObstruction_correct_on_chart j (h₁ y)
    (WittAffineChart.ofRange (h₁ y) (h₁ y) (w y) (hrange y) (hrange y))
    (wittDualOverMap (v y) (hb y) ≫ a) (by
      rw [← Category.assoc, wittDualOverZero_natural, Category.assoc, ha, MonObj.comp_one])
  choose g hg rg eg using H
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => Spec (B y)) v
    (fun y => ⟨y, hcover y⟩) hv
  have hcompat (y z : 𝒰.I₀) :
      pullback.fst (𝒰.f y) (𝒰.f z) ≫ g y = pullback.snd _ _ ≫ g z := by
    change ↥Y at y z
    exact wittObstruction_equalized_on_overlap j (v y) (v z) (hb y) (hb z)
      h hh (g y) (g z) (hg y) (hg z) (rg y) (rg z) a (eg y) (eg z)
  let G := 𝒰.glueMorphisms g hcompat
  have hG (y : Y) : v y ≫ G = g y := 𝒰.ι_glueMorphisms g hcompat y
  have hGs : G ≫ s = t := 𝒰.hom_ext _ _ (fun y => by
    change ↥Y at y
    change v y ≫ G ≫ s = v y ≫ t
    rw [← Category.assoc, hG, hg, hb])
  have hGr : pullback.fst t (wittClosed p k) ≫ G =
      pullback.fst t (wittClosed p k) ≫ h := by
    apply (fiber_openCover t (wittClosed p k) 𝒰).hom_ext
    intro y
    change ↥Y at y
    let q := map_fiber (t := t) (v := v y ≫ t) (wittClosed p k) (v y) rfl
    change q ≫ pullback.fst t (wittClosed p k) ≫ G =
      q ≫ pullback.fst t (wittClosed p k) ≫ h
    have hq : q ≫ pullback.fst t (wittClosed p k) =
        pullback.fst (v y ≫ t) (wittClosed p k) ≫ v y := map_fiber_fst _ _ _
    rw [← Category.assoc q _ G, ← Category.assoc q _ h, hq, Category.assoc, hG y,
      Category.assoc]
    have E (t' : Spec (B y) ⟶ wittSpec p k) (eq : v y ≫ t = t')
        (E' : pullback.fst t' (wittClosed p k) ≫ g y =
          pullback.fst t' (wittClosed p k) ≫ (v y ≫ h)) :
        pullback.fst (v y ≫ t) (wittClosed p k) ≫ g y =
          pullback.fst (v y ≫ t) (wittClosed p k) ≫ (v y ≫ h) := by
      subst t'
      exact E'
    exact E _ (hb y) (rg y)
  refine ⟨G, hGs, hGr, ?_⟩
  apply wittDualOver_hom_ext _ _ B v hv hcover b hb
  intro y
  rw [wittObstruction_precomp j.hom (v y) (hb y) G h hGs hh hGr]
  exact congrArg (wittDualAffineIn (b y) ≫ ·)
    ((wittObstruction_congr j.hom (hG y) rfl _ _ _ _ _ _).trans (eg y))

private structure IdentityAffineChart {K : CommRingCat.{u}}
    (A : Over (Spec K)) [GrpObj A] where
  D : CommRingCat.{u}
  a : K ⟶ D
  v : overSpec a ⟶ A
  isOpen : IsOpenImmersion v.left
  e : D ⟶ K
  section_eq : a ≫ e = 𝟙 K
  identity_eq : overSpecMap e section_eq ≫ v = 1

private theorem IdentityAffineChart.exists_chart {K : CommRingCat.{u}}
    (A : Over (Spec K)) [GrpObj A] [Unique (PrimeSpectrum K)] :
    Nonempty (IdentityAffineChart A) := by
  obtain ⟨i, x, hx⟩ := A.left.affineCover.exists_eq ((η[A]).left (default : PrimeSpectrum K))
  let V := A.left.affineCover.X i
  let j := V.isoSpec.inv ≫ A.left.affineCover.f i
  let a := Spec.preimage (j ≫ A.hom)
  have hj : j ≫ A.hom = Spec.map a := (Spec.map_preimage _).symm
  let v : overSpec a ⟶ A := Over.homMk j hj
  have hr : Set.range (η[A]).left ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    change PrimeSpectrum K at z
    rw [Subsingleton.elim z default]
    exact ⟨V.isoSpec.hom x, by simpa [j] using hx⟩
  let q := IsOpenImmersion.lift j (η[A]).left hr
  have hq : q ≫ j = (η[A]).left := IsOpenImmersion.lift_fac _ _ _
  let e := Spec.preimage q
  have he : a ≫ e = 𝟙 K := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← hj, ← Category.assoc, hq, Over.w, Spec.map_id]
    rfl
  refine ⟨⟨_, a, v, inferInstanceAs (IsOpenImmersion j), e, he, ?_⟩⟩
  apply Over.OverMorphism.ext
  change Spec.map e ≫ j = Spec.map (𝟙 K) ≫ (η[A]).left
  rw [Spec.map_preimage, Spec.map_id, Category.id_comp, hq]

private theorem IdentityAffineChart.range_identity {K : CommRingCat.{u}}
    {A : Over (Spec K)} [GrpObj A] (c : IdentityAffineChart A) :
    Set.range (η[A]).left ⊆ Set.range c.v.left := by
  rintro _ ⟨x, rfl⟩
  refine ⟨Spec.map c.e x, ?_⟩
  exact congrArg (fun m : overSpec (𝟙 K) ⟶ A => m.left x) c.identity_eq

private theorem IdentityAffineChart.base_identity {K B : CommRingCat.{u}}
    {A : Over (Spec K)} [GrpObj A] (c : IdentityAffineChart A) (b : K ⟶ B) :
    overSpecMap (c.e ≫ b) (by rw [← Category.assoc, c.section_eq, Category.id_comp]) ≫ c.v =
      (1 : overSpec b ⟶ A) := by
  let f : overSpec b ⟶ overSpec (𝟙 K) := Over.homMk (Spec.map b)
    (by change Spec.map b ≫ Spec.map (𝟙 K) = Spec.map b; rw [Spec.map_id, Category.comp_id])
  have hf : f ≫ overSpecMap c.e c.section_eq =
      overSpecMap (c.e ≫ b) (by rw [← Category.assoc, c.section_eq, Category.id_comp]) := by
    apply Over.OverMorphism.ext
    exact (Spec.map_comp c.e b).symm
  change _ = (1 : overSpec b ⟶ A)
  rw [← hf, Category.assoc]
  rw [c.identity_eq, MonObj.comp_one]

private structure TangentCoefficients {K D B : CommRingCat.{u}}
    (a : K ⟶ D) (e : D ⟶ K) (b : K ⟶ B) where
  toFun : D → B
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y, toFun (x * y) = b (e x) * toFun y + b (e y) * toFun x
  map_base' : ∀ x : K, toFun (a x) = 0

private def TangentCoefficients.asRing {K D B : CommRingCat.{u}}
    {a : K ⟶ D} {e : D ⟶ K} {b : K ⟶ B} (v : TangentCoefficients a e b) :
    D ⟶ dualBase B :=
  CommRingCat.ofHom
    { toFun x := ⟨b (e x), v.toFun x⟩
      map_zero' := by
        apply TrivSqZeroExt.ext
        · change b (e 0) = 0
          simp
        · change v.toFun 0 = 0
          simpa only [map_zero] using v.map_base' 0
      map_one' := by
        apply TrivSqZeroExt.ext
        · change b (e 1) = 1
          simp
        · change v.toFun 1 = 0
          simpa only [map_one] using v.map_base' 1
      map_add' x y := by
        apply TrivSqZeroExt.ext
        · change b (e (x + y)) = b (e x) + b (e y)
          simp
        · exact v.map_add' x y
      map_mul' x y := by
        apply TrivSqZeroExt.ext
        · change b (e (x * y)) = b (e x) * b (e y)
          simp
        · change v.toFun (x * y) = b (e x) * v.toFun y + v.toFun x * b (e y)
          rw [v.map_mul', mul_comm (v.toFun x)] }

private theorem TangentCoefficients.asRing_over {K D B : CommRingCat.{u}}
    {a : K ⟶ D} {e : D ⟶ K} {b : K ⟶ B} (he : a ≫ e = 𝟙 K)
    (v : TangentCoefficients a e b) : a ≫ v.asRing = b ≫ dualBaseIn B := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext (congrArg b (congrArg (fun f : K ⟶ K => f x) he)) (v.map_base' x)

private def TangentCoefficients.ofRing {K D B : CommRingCat.{u}}
    {a : K ⟶ D} {e : D ⟶ K} {b : K ⟶ B} (f : D ⟶ dualBase B)
    (hf : a ≫ f = b ≫ dualBaseIn B) (h₀ : f ≫ dualBaseOut B = e ≫ b) :
    TangentCoefficients a e b where
  toFun x := (f x).snd
  map_add' x y := congrArg TrivSqZeroExt.snd (map_add f.hom x y)
  map_mul' x y := by
    have h (x : D) : (f x).fst = b (e x) := congrArg (fun f : D ⟶ B => f x) h₀
    change (f.hom (x * y)).snd = _
    rw [map_mul, TrivSqZeroExt.snd_mul, h, h]
    simp [smul_eq_mul, mul_comm, add_comm]
  map_base' x := congrArg (fun g : K ⟶ dualBase B => (g x).snd) hf

private theorem TangentCoefficients.asRing_ofRing {K D B : CommRingCat.{u}}
    {a : K ⟶ D} {e : D ⟶ K} {b : K ⟶ B} (f : D ⟶ dualBase B)
    (hf : a ≫ f = b ≫ dualBaseIn B) (h₀ : f ≫ dualBaseOut B = e ≫ b) :
    (TangentCoefficients.ofRing f hf h₀).asRing = f := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext (congrArg (fun g : D ⟶ B => g x) h₀).symm rfl

private noncomputable def IdentityAffineChart.point {K B : CommRingCat.{u}}
    {A : Over (Spec K)} [GrpObj A] (c : IdentityAffineChart A) {b : K ⟶ B}
    (d : TangentCoefficients c.a c.e b) : overSpec (b ≫ dualBaseIn B) ⟶ A :=
  overSpecMap d.asRing (d.asRing_over c.section_eq) ≫ c.v

private theorem IdentityAffineChart.point_zero {K B : CommRingCat.{u}}
    {A : Over (Spec K)} [GrpObj A] (c : IdentityAffineChart A) {b : K ⟶ B}
    (d : TangentCoefficients c.a c.e b) : dualZeroMap b ≫ c.point d = 1 := by
  rw [IdentityAffineChart.point, ← Category.assoc]
  have h : dualZeroMap b ≫ overSpecMap d.asRing (d.asRing_over c.section_eq) =
      overSpecMap (c.e ≫ b) (by rw [← Category.assoc, c.section_eq, Category.id_comp]) :=
    overSpecMap_comp_eq _ _ _ _ _ _ rfl
  rw [h, c.base_identity]

private theorem IdentityAffineChart.point_injective {K B : CommRingCat.{u}}
    {A : Over (Spec K)} [GrpObj A] (c : IdentityAffineChart A) {b : K ⟶ B} :
    Function.Injective (c.point (b := b)) := by
  intro d d' e
  have : IsOpenImmersion c.v.left := c.isOpen
  have h := congrArg (fun m : overSpec (b ≫ dualBaseIn B) ⟶ A => m.left) e
  change Spec.map d.asRing ≫ c.v.left = Spec.map d'.asRing ≫ c.v.left at h
  have he := Spec.map_injective ((cancel_mono c.v.left).mp h)
  have hh : d.toFun = d'.toFun := funext fun x =>
    congrArg (fun f : c.D ⟶ dualBase B => (f x).snd) he
  cases d
  cases d'
  cases hh
  rfl

private theorem IdentityAffineChart.point_surjective {K B : CommRingCat.{u}}
    {A : Over (Spec K)} [GrpObj A] (c : IdentityAffineChart A) {b : K ⟶ B}
    (q : overSpec (b ≫ dualBaseIn B) ⟶ A) (hq : dualZeroMap b ≫ q = 1) :
    ∃ d : TangentCoefficients c.a c.e b, c.point d = q := by
  have : IsOpenImmersion c.v.left := c.isOpen
  have : Surjective (Spec.map (dualBaseOut B)) :=
    spec_surjective_of_square_zero _ (dualBaseOut_surjective _) (dualBaseOut_ker_sq _)
  have hn : Set.range q.left ⊆ Set.range c.v.left := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (Spec.map (dualBaseOut B)).surjective x
    have e := congrArg (fun m : overSpec b ⟶ A => m.left y) hq
    change q.left (Spec.map (dualBaseOut B) y) = _ at e
    rw [e]
    exact c.range_identity ⟨Spec.map b y, rfl⟩
  let l := IsOpenImmersion.lift c.v.left q.left hn
  let f := Spec.preimage l
  have he : Spec.map f ≫ c.v.left = q.left := by
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have hf : c.a ≫ f = b ≫ dualBaseIn B := by
    apply Spec.map_injective
    have hv : c.v.left ≫ A.hom = Spec.map c.a := Over.w c.v
    rw [Spec.map_comp, ← hv, ← Category.assoc, he]
    exact Over.w q
  have eq : overSpecMap f hf ≫ c.v = q := Over.OverMorphism.ext he
  have h₀ : f ≫ dualBaseOut B = c.e ≫ b := by
    have h := hq
    rw [← eq, ← Category.assoc, ← c.base_identity b] at h
    have h' := congrArg (fun m : overSpec b ⟶ A => m.left) h
    change (Spec.map (dualBaseOut B) ≫ Spec.map f) ≫ c.v.left =
      Spec.map (c.e ≫ b) ≫ c.v.left at h'
    apply Spec.map_injective
    rw [Spec.map_comp]
    exact (cancel_mono c.v.left).mp h'
  refine ⟨TangentCoefficients.ofRing f hf h₀, ?_⟩
  apply Over.OverMorphism.ext
  change Spec.map (TangentCoefficients.ofRing f hf h₀).asRing ≫ c.v.left = q.left
  rw [TangentCoefficients.asRing_ofRing, he]

private theorem IdentityAffineChart.point_add {K B : CommRingCat.{u}}
    {A : Over (Spec K)} [GrpObj A] (c : IdentityAffineChart A) {b : K ⟶ B}
    (d₁ d₂ d₃ : TangentCoefficients c.a c.e b)
    (h : ∀ x, d₁.toFun x + d₂.toFun x = d₃.toFun x) :
    c.point d₁ * c.point d₂ = c.point d₃ := by
  have : IsOpenImmersion c.v.left := c.isOpen
  have hc : c.a ≫ (c.e ≫ b) = b := by
    rw [← Category.assoc, c.section_eq, Category.id_comp]
  have H := translatedPoint_add c.v c.range_identity (c.e ≫ b) hc
    d₁.asRing d₂.asRing d₃.asRing (d₁.asRing_over c.section_eq)
    (d₂.asRing_over c.section_eq) (d₃.asRing_over c.section_eq) rfl rfl rfl h
  simpa only [translatedPoint, c.base_identity b, MonObj.comp_one, div_one,
    IdentityAffineChart.point] using H

private def TangentCoefficients.map {K D B C : CommRingCat.{u}}
    {a : K ⟶ D} {e : D ⟶ K} {b : K ⟶ B} {c : K ⟶ C}
    (f : B ⟶ C) (hf : b ≫ f = c) (d : TangentCoefficients a e b) :
    TangentCoefficients a e c where
  toFun x := f (d.toFun x)
  map_add' x y := by rw [d.map_add', map_add]
  map_mul' x y := by
    have h (z : K) : f (b z) = c z := congrArg (fun m : K ⟶ C => m z) hf
    rw [d.map_mul', map_add, map_mul, map_mul, h, h]
  map_base' x := by rw [d.map_base', map_zero]

private theorem IdentityAffineChart.point_map {K B C : CommRingCat.{u}}
    {A : Over (Spec K)} [GrpObj A] (c : IdentityAffineChart A)
    {b : K ⟶ B} {a : K ⟶ C} (f : B ⟶ C) (hf : b ≫ f = a)
    (d : TangentCoefficients c.a c.e b) :
    overSpecMap (dualCatMap f) (by rw [Category.assoc, ← commute_dualCatMap, ← Category.assoc, hf]) ≫
      c.point d = c.point (d.map f hf) := by
  rw [IdentityAffineChart.point, IdentityAffineChart.point, ← Category.assoc]
  apply congrArg (· ≫ c.v)
  apply overSpecMap_comp_eq
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext (congrArg (fun m : K ⟶ C => m (c.e x)) hf) rfl

private abbrev algebraCatMap (K B : Type u) [CommRing K] [CommRing B] [Algebra K B] :
    CommRingCat.of K ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap K B)

private def TangentCoefficients.linearMap {K B C : Type u}
    [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    {D : CommRingCat.{u}} {a : CommRingCat.of K ⟶ D} {e : D ⟶ CommRingCat.of K}
    (L : B →ₗ[K] C) (d : TangentCoefficients a e (algebraCatMap K B)) :
    TangentCoefficients a e (algebraCatMap K C) where
  toFun x := L (d.toFun x)
  map_add' x y := by rw [d.map_add', map_add]
  map_mul' x y := by
    change L (d.toFun (x * y)) = algebraMap K C (e x) * L (d.toFun y) +
      algebraMap K C (e y) * L (d.toFun x)
    rw [d.map_mul', map_add]
    change L (algebraMap K B (e x) * d.toFun y) + L (algebraMap K B (e y) * d.toFun x) = _
    simp only [← Algebra.smul_def, map_smul]
  map_base' x := by rw [d.map_base', map_zero]

private theorem TangentCoefficients.linearLift {K B C : Type u}
    [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    {D : CommRingCat.{u}} {a : CommRingCat.of K ⟶ D} {e : D ⟶ CommRingCat.of K}
    (L : C →ₗ[K] B) (d : TangentCoefficients a e (algebraCatMap K B))
    (hd : ∀ x, d.toFun x ∈ LinearMap.range L) :
    ∃ c : TangentCoefficients a e (algebraCatMap K C), ∀ x, L (c.toFun x) = d.toFun x := by
  obtain ⟨P, hP⟩ := L.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨J, hJ⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  refine ⟨d.linearMap (J.comp P), ?_⟩
  intro x
  let y : L.range := ⟨d.toFun x, hd x⟩
  have eP : P (d.toFun x) = y := LinearMap.congr_fun hP y
  have eJ : L.rangeRestrict (J y) = y := LinearMap.congr_fun hJ y
  change L (J (P (d.toFun x))) = d.toFun x
  rw [eP]
  exact congrArg Subtype.val eJ

private def TangentCoefficients.prod {K B C : Type u}
    [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    {D : CommRingCat.{u}} {a : CommRingCat.of K ⟶ D} {e : D ⟶ CommRingCat.of K}
    (d : TangentCoefficients a e (algebraCatMap K B))
    (c : TangentCoefficients a e (algebraCatMap K C)) :
    TangentCoefficients a e (algebraCatMap K (B × C)) where
  toFun x := (d.toFun x, c.toFun x)
  map_add' x y := Prod.ext (d.map_add' x y) (c.map_add' x y)
  map_mul' x y := Prod.ext (d.map_mul' x y) (c.map_mul' x y)
  map_base' x := Prod.ext (d.map_base' x) (c.map_base' x)

private theorem wittDualAffineIn_isIso {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    IsIso (wittDualAffineIn t) := by
  haveI : IsIso ((Over.forget _).map (wittDualAffineIn t)) :=
    inferInstanceAs (IsIso (wittDual_isPullback t).isoPullback.hom)
  exact isIso_of_reflects_iso (wittDualAffineIn t) (Over.forget _)

private theorem wittSpecialAffineIn_isIso {B : CommRingCat.{u}} (t : wittBase p k ⟶ B) :
    IsIso (wittSpecialAffineIn t) := by
  haveI : IsIso ((Over.forget _).map (wittSpecialAffineIn t)) :=
    inferInstanceAs (IsIso (wittQuot_isPullback t).isoPullback.hom)
  exact isIso_of_reflects_iso (wittSpecialAffineIn t) (Over.forget _)

private theorem wittDualAffineIn_map {B D : CommRingCat.{u}}
    (t : wittBase p k ⟶ B) (a : wittBase p k ⟶ D) (f : D ⟶ B) (hf : a ≫ f = t) :
    wittDualAffineIn t ≫ wittDualOverMap (Spec.map f) (by rw [← Spec.map_comp, hf]) =
      overSpecMap (dualCatMap (residueCatMap p f))
        (by rw [Category.assoc, ← commute_dualCatMap, ← Category.assoc,
          wittQuotStructure_natural f hf]) ≫ wittDualAffineIn a :=
  Over.OverMorphism.ext (wittDual_affine_natural f hf)

private noncomputable def IdentityAffineChart.wittPoint
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B}
    (d : TangentCoefficients c.a c.e (wittQuotStructure t)) : wittDualOver (Spec.map t) ⟶ A :=
  letI := wittDualAffineIn_isIso t
  inv (wittDualAffineIn t) ≫ c.point d

private theorem IdentityAffineChart.wittPoint_pullback
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B}
    (d : TangentCoefficients c.a c.e (wittQuotStructure t)) :
    wittDualAffineIn t ≫ c.wittPoint d = c.point d := by
  letI := wittDualAffineIn_isIso t
  exact IsIso.hom_inv_id_assoc _ _

private theorem IdentityAffineChart.wittPoint_zero
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B}
    (d : TangentCoefficients c.a c.e (wittQuotStructure t)) :
    wittDualOverZero (Spec.map t) ≫ c.wittPoint d = 1 := by
  letI := wittSpecialAffineIn_isIso t
  apply (cancel_epi (wittSpecialAffineIn t)).mp
  rw [← Category.assoc, wittDualAffineIn_zero, Category.assoc, c.wittPoint_pullback,
    c.point_zero, MonObj.comp_one]

private theorem IdentityAffineChart.wittPoint_surjective
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B}
    (q : wittDualOver (Spec.map t) ⟶ A) (h : wittDualOverZero (Spec.map t) ≫ q = 1) :
    ∃ d : TangentCoefficients c.a c.e (wittQuotStructure t), c.wittPoint d = q := by
  letI := wittDualAffineIn_isIso t
  obtain ⟨d, hd⟩ := c.point_surjective (wittDualAffineIn t ≫ q) (by
    rw [← Category.assoc, ← wittDualAffineIn_zero, Category.assoc, h, MonObj.comp_one])
  exact ⟨d, (cancel_epi (wittDualAffineIn t)).mp ((c.wittPoint_pullback d).trans hd)⟩

private theorem IdentityAffineChart.wittPoint_add
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {B : CommRingCat.{u}} {t : wittBase p k ⟶ B}
    (x y z : TangentCoefficients c.a c.e (wittQuotStructure t))
    (h : ∀ u, x.toFun u + y.toFun u = z.toFun u) :
    c.wittPoint x * c.wittPoint y = c.wittPoint z := by
  letI := wittDualAffineIn_isIso t
  apply (cancel_epi (wittDualAffineIn t)).mp
  rw [MonObj.comp_mul, c.wittPoint_pullback, c.wittPoint_pullback, c.wittPoint_pullback]
  exact c.point_add x y z h

private theorem IdentityAffineChart.wittPoint_map
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {B D : CommRingCat.{u}} {t : wittBase p k ⟶ B} {a : wittBase p k ⟶ D}
    (f : D ⟶ B) (hf : a ≫ f = t) (d : TangentCoefficients c.a c.e (wittQuotStructure a)) :
    wittDualOverMap (Spec.map f) (by rw [← Spec.map_comp, hf]) ≫ c.wittPoint d =
      c.wittPoint (d.map (residueCatMap p f) (wittQuotStructure_natural f hf)) := by
  letI := wittDualAffineIn_isIso t
  apply (cancel_epi (wittDualAffineIn t)).mp
  rw [← Category.assoc, wittDualAffineIn_map t a f hf, Category.assoc,
    c.wittPoint_pullback, c.wittPoint_pullback]
  exact c.point_map _ _ d

private theorem wittObstruction_corrected_eq {X Y : Scheme.{u}}
    {s : X ⟶ wittSpec p k} {t : Y ⟶ wittSpec p k}
    [X.IsSeparated] [Flat t] [IsSeparated t]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ≅ A)
    (g₁ g₂ l₁ l₂ : Y ⟶ X) (hg₁ : g₁ ≫ s = t) (hg₂ : g₂ ≫ s = t)
    (hl₁ : l₁ ≫ s = t) (hl₂ : l₂ ≫ s = t)
    (r₁ : pullback.fst t (wittClosed p k) ≫ g₁ = pullback.fst t (wittClosed p k) ≫ l₁)
    (r₂ : pullback.fst t (wittClosed p k) ≫ g₂ = pullback.fst t (wittClosed p k) ≫ l₂)
    (r₁₂ : pullback.fst t (wittClosed p k) ≫ l₁ = pullback.fst t (wittClosed p k) ≫ l₂)
    (hr : wittObstruction j.hom g₁ l₁ hg₁ hl₁ r₁ * wittObstruction j.hom l₁ l₂ hl₁ hl₂ r₁₂ =
      wittObstruction j.hom g₂ l₂ hg₂ hl₂ r₂) : g₁ = g₂ := by
  apply wittObstruction_cancel j.hom g₁ g₂ l₂ hg₁ hg₂ hl₂ (r₁.trans r₁₂) r₂
  exact (wittObstruction_add j.hom g₁ l₁ l₂ hg₁ hl₁ hl₂ r₁ r₁₂).symm.trans hr

set_option maxHeartbeats 900000 in
private theorem glue_of_wittObstruction {X Y : Scheme.{u}}
    {s : X ⟶ wittSpec p k} (t : Y ⟶ wittSpec p k)
    [X.IsSeparated] [Flat t] [IsSeparated t]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ≅ A)
    (g₀ : pullback t (wittClosed p k) ⟶ X) (𝒰 : Y.OpenCover)
    (l : ∀ a, 𝒰.X a ⟶ X) (hl : ∀ a, l a ≫ s = 𝒰.f a ≫ t)
    (r : ∀ a, pullback.fst (𝒰.f a ≫ t) (wittClosed p k) ≫ l a =
      map_fiber (wittClosed p k) (𝒰.f a) rfl ≫ g₀)
    (a : ∀ i, wittDualOver (𝒰.f i ≫ t) ⟶ A)
    (ha : ∀ i, wittDualOverZero (𝒰.f i ≫ t) ≫ a i = 1)
    (hc : ∀ i j', let f := pullback.fst (𝒰.f i) (𝒰.f j')
      let g := pullback.snd (𝒰.f i) (𝒰.f j')
      let b := f ≫ (𝒰.f i ≫ t)
      let h : g ≫ (𝒰.f j' ≫ t) = b := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]
      letI : Flat b := inferInstanceAs (Flat (f ≫ 𝒰.f i ≫ t))
      letI : IsSeparated b := inferInstanceAs (IsSeparated (f ≫ 𝒰.f i ≫ t))
      ∃ e : pullback.fst b (wittClosed p k) ≫ (f ≫ l i) =
          pullback.fst b (wittClosed p k) ≫ (g ≫ l j'),
        (wittDualOverMap f rfl ≫ a i) *
          wittObstruction j.hom (f ≫ l i) (g ≫ l j')
            (by rw [Category.assoc, hl]) (by rw [Category.assoc, hl, h]) e =
        wittDualOverMap g h ≫ a j') :
    ∃ L : Y ⟶ X, L ≫ s = t ∧ pullback.fst t (wittClosed p k) ≫ L = g₀ := by
  have H (i : 𝒰.I₀) := wittObstruction_correct j (l i) (hl i) (a i) (ha i)
  choose l' hl' r' c using H
  apply glue_compatible_lifts (wittClosed p k) t s g₀ 𝒰 l' hl'
  · intro i
    exact (r' i).trans (r i)
  · intro i j'
    let f := pullback.fst (𝒰.f i) (𝒰.f j')
    let g := pullback.snd (𝒰.f i) (𝒰.f j')
    let b := f ≫ (𝒰.f i ≫ t)
    have hf : f ≫ (𝒰.f i ≫ t) = b := rfl
    have hg : g ≫ (𝒰.f j' ≫ t) = b := by
      rw [← Category.assoc, ← pullback.condition, Category.assoc]
    have : Flat b := inferInstanceAs (Flat (f ≫ 𝒰.f i ≫ t))
    have : IsSeparated b := inferInstanceAs (IsSeparated (f ≫ 𝒰.f i ≫ t))
    obtain ⟨e, h⟩ := hc i j'
    change f ≫ l' i = g ≫ l' j'
    apply wittObstruction_corrected_eq j _ _ _ _
      (by rw [Category.assoc, hl', hf]) (by rw [Category.assoc, hl', hg])
      (by rw [Category.assoc, hl, hf]) (by rw [Category.assoc, hl, hg])
      (wittRed_precomp f hf _ _ (r' i)) (wittRed_precomp g hg _ _ (r' j')) e
    have h₁ := wittObstruction_precomp j.hom f hf _ _ (hl' i) (hl i) (r' i)
    have h₂ := wittObstruction_precomp j.hom g hg _ _ (hl' j') (hl j') (r' j')
    rw [c] at h₁ h₂
    rw [← h₁, ← h₂]
    exact h

end WittComparison

private theorem exists_principal_cover_lift {R T : CommRingCat.{u}}
    (r : R ⟶ T) (hr : Function.Surjective r) (hn : RingHom.ker r.hom ^ 2 = ⊥)
    {Y X : Scheme.{u}} [IsAffine Y]
    (t : Y ⟶ Spec R) (f : X ⟶ Spec R) [Smooth f]
    (g : pullback t (Spec.map r) ⟶ X)
    (hg : g ≫ f = pullback.fst t (Spec.map r) ≫ t) :
    ∃ (F : Finset Γ(Y, ⊤)), Ideal.span (F : Set Γ(Y, ⊤)) = ⊤ ∧
      ∀ b ∈ F, let v := (Y.basicOpen b).ι
        ∃ l : (Y.basicOpen b).toScheme ⟶ X, l ≫ f = v ≫ t ∧
          pullback.fst (v ≫ t) (Spec.map r) ≫ l =
            restrict_fiber t (Spec.map r) v ≫ g := by
  classical
  let i := Spec.map r
  let good : Set Γ(Y, ⊤) := { b | let v := (Y.basicOpen b).ι
    ∃ l : (Y.basicOpen b).toScheme ⟶ X, l ≫ f = v ≫ t ∧
      pullback.fst (v ≫ t) i ≫ l = restrict_fiber t i v ≫ g }
  have hc (y : Y) : ∃ b : good, y ∈ Y.basicOpen (b : Γ(Y, ⊤)) := by
    obtain ⟨B, j, hj, hy, l, hl, hl₀⟩ := exists_affine_local_lift r hr hn t f g hg y
    have : IsOpenImmersion j := hj
    obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, hsub⟩ :=
      (isBasis_basicOpen Y).exists_subset_of_mem_open hy j.isOpenEmbedding.isOpen_range
    let v := (Y.basicOpen b).ι
    have hv : Set.range v ⊆ Set.range j := by
      rw [(Y.basicOpen b).range_ι]
      exact hsub
    let w := IsOpenImmersion.lift j v hv
    have hw : w ≫ j = v := IsOpenImmersion.lift_fac _ _ _
    refine ⟨⟨b, w ≫ l, by rw [Category.assoc, hl, ← Category.assoc, hw], ?_⟩, hb⟩
    have hh : w ≫ (j ≫ t) = v ≫ t := by rw [← Category.assoc, hw]
    let W := map_fiber i w hh
    have hw' : W ≫ restrict_fiber t i j = restrict_fiber t i v := by
      change W ≫ map_fiber i j rfl = map_fiber i v rfl
      apply pullback.hom_ext
      · rw [Category.assoc, map_fiber_fst, map_fiber_fst, ← Category.assoc W,
          show W ≫ pullback.fst (j ≫ t) i = pullback.fst (v ≫ t) i ≫ w from
          map_fiber_fst i w hh, Category.assoc, hw]
      · simp only [Category.assoc, map_fiber_snd, W]
    calc
      pullback.fst (v ≫ t) i ≫ w ≫ l = W ≫ pullback.fst (j ≫ t) i ≫ l := by
        rw [← Category.assoc, ← Category.assoc, map_fiber_fst i w hh]
      _ = restrict_fiber t i v ≫ g := by rw [hl₀, ← Category.assoc, hw']
  have H : Ideal.span good = ⊤ :=
    ((isAffineOpen_top Y).iSup_basicOpen_eq_self_iff).mp <| top_unique <| by
      intro y _
      obtain ⟨b, hb⟩ := hc y
      exact (le_iSup (fun b : good => Y.basicOpen (b : Γ(Y, ⊤))) b) hb
  obtain ⟨F, hF, hF'⟩ := (Ideal.span_eq_top_iff_finite good).mp H
  exact ⟨F, hF', fun b hb => hF hb⟩


private abbrev sectionRes (Y : Scheme.{u}) {U V : Y.Opens} (h : V ≤ U) :
    Γ(Y, U) →+* Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom

private theorem sectionRes_sectionRes (Y : Scheme.{u}) {U V W : Y.Opens}
    (h : W ≤ V) (k : V ≤ U) (x : Γ(Y, U)) :
    sectionRes Y h (sectionRes Y k x) = sectionRes Y (h.trans k) x := by
  change (Y.presheaf.map (homOfLE h).op) ((Y.presheaf.map (homOfLE k).op) x) =
    (Y.presheaf.map (homOfLE (h.trans k)).op) x
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private theorem sectionRes_clear_denominator (Y : Scheme.{u}) {U V : Y.Opens}
    (hU : IsAffineOpen U) (f : Γ(Y, U)) (h : V ≤ U) (hV : V = Y.basicOpen f)
    (x : Γ(Y, V)) :
    ∃ (n : ℕ) (y : Γ(Y, U)),
      sectionRes Y h y = (sectionRes Y h f) ^ n * x := by
  subst V
  exact exists_eq_pow_mul_of_isAffineOpen Y U hU f x

private theorem sectionRes_kill (Y : Scheme.{u}) {U V : Y.Opens}
    (hU : IsAffineOpen U) (f x : Γ(Y, U)) (h : V ≤ U) (hV : V = Y.basicOpen f)
    (hx : sectionRes Y h x = 0) :
    ∃ n : ℕ, f ^ n * x = 0 := by
  subst V
  exact exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen Y hU x f hx

set_option maxHeartbeats 900000 in
private theorem affine_principal_cocycle_exact (Y : Scheme.{u}) [IsAffine Y]
    {ι : Type u} [Fintype ι] (f : ι → Γ(Y, ⊤)) (hf : Ideal.span (Set.range f) = ⊤) :
    let U (i : ι) := Y.basicOpen (f i)
    ∀ (c : ∀ i j, Γ(Y, U i ⊓ U j)),
      (∀ (i j k : ι) (V : Y.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k),
        sectionRes Y (le_inf hi hj) (c i j) + sectionRes Y (le_inf hj hk) (c j k) =
          sectionRes Y (le_inf hi hk) (c i k)) →
      ∃ b : ∀ j, Γ(Y, U j), ∀ j k,
        sectionRes Y (inf_le_right : U j ⊓ U k ≤ U k) (b k) -
          sectionRes Y (inf_le_left : U j ⊓ U k ≤ U j) (b j) = c j k := by
  classical
  intro U c hc
  let f' (i : ι) (V : Y.Opens) := sectionRes Y (le_top : V ≤ ⊤) (f i)
  have hbasic (i : ι) (V : Y.Opens) : V ⊓ U i = Y.basicOpen (f' i V) :=
    (Y.basicOpen_res (f i) (homOfLE (le_top : V ≤ ⊤)).op).symm
  have hcommBasic (i : ι) (V : Y.Opens) : U i ⊓ V = Y.basicOpen (f' i V) :=
    (inf_comm _ _).trans (hbasic i V)
  have hU (i : ι) : IsAffineOpen (U i) := (isAffineOpen_top Y).basicOpen (f i)
  have hV (j k : ι) : IsAffineOpen (U j ⊓ U k) := by
    rw [hbasic k]
    exact (hU j).basicOpen _
  have hres (i : ι) {V W : Y.Opens} (h : W ≤ V) :
      sectionRes Y h (f' i V) = f' i W := sectionRes_sectionRes Y h le_top _
  choose n a ha using fun i j =>
    sectionRes_clear_denominator Y (hU j) (f' i (U j))
      (inf_le_right : U i ⊓ U j ≤ U j) (hcommBasic i (U j)) (c i j)
  let N := Finset.univ.sup (fun ij : ι × ι => n ij.1 ij.2)
  have hn (i j : ι) : n i j ≤ N :=
    Finset.le_sup (f := fun ij : ι × ι => n ij.1 ij.2) (Finset.mem_univ (i, j))
  let a' (i j : ι) := f' i (U j) ^ (N - n i j) * a i j
  have ha' (i j : ι) :
      sectionRes Y inf_le_right (a' i j) = f' i (U i ⊓ U j) ^ N * c i j := by
    change sectionRes Y inf_le_right (_ * _) = _
    simp only [map_mul, map_pow, ha, hres, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn i j)]
  let D (i j k : ι) : Γ(Y, U j ⊓ U k) :=
    sectionRes Y (inf_le_right : U j ⊓ U k ≤ U k) (a' i k) -
      sectionRes Y (inf_le_left : U j ⊓ U k ≤ U j) (a' i j) - f' i (U j ⊓ U k) ^ N * c j k
  have hD (i j k : ι) :
      sectionRes Y (inf_le_left : (U j ⊓ U k) ⊓ U i ≤ U j ⊓ U k) (D i j k) = 0 := by
    let V := (U j ⊓ U k) ⊓ U i
    have hi : V ≤ U i := inf_le_right
    have hj : V ≤ U j := inf_le_left.trans inf_le_left
    have hk : V ≤ U k := inf_le_left.trans inf_le_right
    change sectionRes Y (inf_le_left : V ≤ U j ⊓ U k) (D i j k) = 0
    simp only [D, map_sub, map_mul, map_pow, sectionRes_sectionRes, hres]
    change sectionRes Y hk (a' i k) - sectionRes Y hj (a' i j) -
      f' i V ^ N * sectionRes Y (le_inf hj hk) (c j k) = 0
    rw [← sectionRes_sectionRes Y (le_inf hi hk) inf_le_right,
      ← sectionRes_sectionRes Y (le_inf hi hj) inf_le_right, ha', ha',
      map_mul, map_mul, map_pow, map_pow, hres, hres, ← mul_sub]
    rw [← hc i j k V hi hj hk, add_sub_cancel_left, sub_self]
  choose m hm using fun i j k => sectionRes_kill Y (hV j k) (f' i (U j ⊓ U k))
    (D i j k) inf_le_left (hbasic i (U j ⊓ U k)) (hD i j k)
  let M := Finset.univ.sup (fun ijk : ι × ι × ι => m ijk.1 ijk.2.1 ijk.2.2)
  have hM (i j k : ι) : m i j k ≤ M :=
    Finset.le_sup (f := fun ijk : ι × ι × ι => m ijk.1 ijk.2.1 ijk.2.2)
      (Finset.mem_univ (i, j, k))
  have hkill (i j k : ι) : f' i (U j ⊓ U k) ^ M * D i j k = 0 := by
    have h := congrArg (fun z => f' i (U j ⊓ U k) ^ (M - m i j k) * z) (hm i j k)
    simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hM i j k), mul_zero] using h
  let b' (i j : ι) := f' i (U j) ^ M * a' i j
  have hb' (i j k : ι) :
      sectionRes Y (inf_le_right : U j ⊓ U k ≤ U k) (b' i k) -
        sectionRes Y (inf_le_left : U j ⊓ U k ≤ U j) (b' i j) =
        f' i (U j ⊓ U k) ^ (M + N) * c j k := by
    have hh := hkill i j k
    simp only [b', map_mul, map_pow, hres, D, mul_sub, pow_add, mul_assoc] at hh ⊢
    exact sub_eq_zero.mp hh
  have hs : Ideal.span (Set.range (fun i => f i ^ (M + N))) = ⊤ := by
    rw [Set.range_comp' (fun x : Γ(Y, ⊤) => x ^ (M + N)) f]
    exact Ideal.span_pow_eq_top _ hf _
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hs)
  refine ⟨fun j => ∑ i, sectionRes Y (le_top : U j ≤ ⊤) (r i) * b' i j, ?_⟩
  intro j k
  simp only [map_sum, map_mul, sectionRes_sectionRes, ← Finset.sum_sub_distrib,
    ← mul_sub, hb', ← mul_assoc, ← Finset.sum_mul]
  have hs₁ := congrArg (sectionRes Y (le_top : U j ⊓ U k ≤ ⊤)) hr
  simp only [map_sum, map_mul, map_pow, map_one] at hs₁
  rw [show (∑ i, sectionRes Y le_top (r i) * f' i (U j ⊓ U k) ^ (M + N)) = 1 from hs₁, one_mul]

private theorem lift_smooth_field_point {R : CommRingCat.{u}} {k : Type u} [Field k]
    (r : R ⟶ CommRingCat.of k) (hr : Function.Surjective r)
    (hn : IsNilpotent (RingHom.ker r.hom)) {X : Scheme.{u}}
    (f : X ⟶ Spec R) [Smooth f] (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map r) :
    ∃ x : Spec R ⟶ X, x ≫ f = 𝟙 _ ∧ Spec.map r ≫ x = x₀ := by
  obtain ⟨i, y, hy⟩ := X.affineCover.exists_eq (x₀ default)
  let U := X.affineCover.X i
  let j : U ⟶ X := X.affineCover.f i
  let h : Set.range x₀ ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default]
    exact ⟨y, hy⟩
  let x₀' := IsOpenImmersion.lift j x₀ h
  let a := Spec.preimage (U.isoSpec.inv ≫ j ≫ f)
  let g := Spec.preimage (x₀' ≫ U.isoSpec.hom)
  have hsm : Smooth (Spec.map a) := by
    dsimp only [a]
    rw [Spec.map_preimage]
    infer_instance
  have hcomp : a ≫ g = (𝟙 R) ≫ r := by
    apply Spec.map_injective
    simp [a, g, hx₀, x₀']
  obtain ⟨l, hl, hl₀⟩ := affine_smooth_lift a (𝟙 R) r g
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hsm) hr hn hcomp
  refine ⟨Spec.map l ≫ U.isoSpec.inv ≫ j, ?_, ?_⟩
  · calc
      _ = Spec.map (a ≫ l) := by simp [a]
      _ = 𝟙 _ := by simp [hl]
  · calc
      _ = Spec.map (l ≫ r) ≫ U.isoSpec.inv ≫ j := by simp
      _ = x₀ := by simp [hl₀, g, x₀']

end OMA

open scoped TensorProduct

private theorem split_augmented_differential {K V U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (d : V →ₗ[K] U) (a : V →ₗ[K] K) (i : K →ₗ[K] V)
    (hi : a.comp i = LinearMap.id) (hd : LinearMap.ker d = LinearMap.range i) :
    ∃ s : U →ₗ[K] V, s.comp d + i.comp a = LinearMap.id := by
  have hai (t : K) : a (i t) = t := DFunLike.congr_fun hi t
  let m := d.prod a
  have hm : LinearMap.ker m = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hx₀ : m x = 0 := LinearMap.mem_ker.mp hx
    have hx₁ : d x = 0 := congrArg Prod.fst hx₀
    have hx₂ : a x = 0 := congrArg Prod.snd hx₀
    have hx₃ : x ∈ LinearMap.range i := hd ▸ LinearMap.mem_ker.mpr hx₁
    obtain ⟨t, rfl⟩ := hx₃
    rw [hai] at hx₂
    rw [hx₂, map_zero]
    exact zero_mem _
  obtain ⟨q, hq⟩ := m.exists_leftInverse_of_injective hm
  have hq' (x : V) : q (d x, a x) = x := DFunLike.congr_fun hq x
  have hqi (t : K) : q (0, t) = i t := by
    have hdi : d (i t) = 0 := LinearMap.mem_ker.mp (hd.symm ▸ LinearMap.mem_range_self i t)
    simpa only [hdi, hai] using hq' (i t)
  refine ⟨q.comp (LinearMap.inl K U K), ?_⟩
  ext x
  change q (d x, 0) + i (a x) = x
  rw [← hqi, ← map_add]
  simpa only [Prod.mk_add_mk, zero_add, add_zero] using hq' x

-- The two components of a product-cover cochain come from one cochain in
-- degree zero when their augmentations vanish and their differentials agree.
private theorem tensor_cocycle_exact {K V U W Z : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (dV : V →ₗ[K] U) (dW : W →ₗ[K] Z)
    (aV : V →ₗ[K] K) (aW : W →ₗ[K] K)
    (iV : K →ₗ[K] V) (iW : K →ₗ[K] W)
    (sV : U →ₗ[K] V) (sW : Z →ₗ[K] W)
    (hV : sV.comp dV + iV.comp aV = LinearMap.id)
    (hW : sW.comp dW + iW.comp aW = LinearMap.id)
    (x : U ⊗[K] W) (y : V ⊗[K] Z)
    (h : TensorProduct.map LinearMap.id dW x = TensorProduct.map dV LinearMap.id y)
    (hx : TensorProduct.map LinearMap.id aW x = 0)
    (hy : TensorProduct.map aV LinearMap.id y = 0) :
    ∃ c : V ⊗[K] W,
      TensorProduct.map dV LinearMap.id c = x ∧ TensorProduct.map LinearMap.id dW c = y := by
  let c := TensorProduct.map sV LinearMap.id x
  have hy₀ : TensorProduct.map (iV.comp aV) LinearMap.id y = 0 := by
    simpa only [TensorProduct.map_map, LinearMap.id_comp, map_zero] using
      congrArg (TensorProduct.map iV (LinearMap.id : Z →ₗ[K] Z)) hy
  have hy₁ : TensorProduct.map (sV.comp dV) LinearMap.id y = y := by
    simpa only [TensorProduct.map_add_left, LinearMap.add_apply, hy₀, add_zero,
      TensorProduct.map_id, LinearMap.id_apply] using
      congrArg (fun m => TensorProduct.map m (LinearMap.id : Z →ₗ[K] Z) y) hV
  have hc₂ : TensorProduct.map LinearMap.id dW c = y := calc
    _ = TensorProduct.map sV LinearMap.id (TensorProduct.map LinearMap.id dW x) := by
      simp only [c, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    _ = y := by rw [h, TensorProduct.map_map, LinearMap.id_comp, hy₁]
  have hc₀ : TensorProduct.map LinearMap.id aW c = 0 := by
    simpa only [c, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, map_zero] using
      congrArg (TensorProduct.map sV (LinearMap.id : K →ₗ[K] K)) hx
  let z := x - TensorProduct.map dV LinearMap.id c
  have hz₁ : TensorProduct.map LinearMap.id dW z = 0 := by
    dsimp only [z]
    rw [map_sub, h, ← hc₂]
    simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, sub_self]
  have hz₂ : TensorProduct.map LinearMap.id aW z = 0 := by
    dsimp only [z]
    have h₀ := congrArg (TensorProduct.map dV (LinearMap.id : K →ₗ[K] K)) hc₀
    simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, map_zero] at h₀
    simp only [map_sub, hx, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, h₀,
      sub_zero]
  have h₁ : TensorProduct.map LinearMap.id (sW.comp dW) z = 0 := by
    simpa only [TensorProduct.map_map, LinearMap.id_comp, map_zero] using
      congrArg (TensorProduct.map (LinearMap.id : U →ₗ[K] U) sW) hz₁
  have h₂ : TensorProduct.map LinearMap.id (iW.comp aW) z = 0 := by
    simpa only [TensorProduct.map_map, LinearMap.id_comp, map_zero] using
      congrArg (TensorProduct.map (LinearMap.id : U →ₗ[K] U) iW) hz₂
  have hz : z = 0 := by
    symm
    simpa only [TensorProduct.map_add_right, LinearMap.add_apply, h₁, h₂, zero_add,
      TensorProduct.map_id, LinearMap.id_apply] using
      congrArg (fun m => TensorProduct.map (LinearMap.id : U →ₗ[K] U) m z) hW
  exact ⟨c, (sub_eq_zero.mp hz).symm, hc₂⟩

-- Split a compatible pair into its two augmented components and a coboundary.
private theorem tensor_cocycle_decompose {K V U W Z : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (dV : V →ₗ[K] U) (dW : W →ₗ[K] Z)
    (aV : V →ₗ[K] K) (aW : W →ₗ[K] K)
    (iV : K →ₗ[K] V) (iW : K →ₗ[K] W)
    (hiV : aV.comp iV = LinearMap.id) (hiW : aW.comp iW = LinearMap.id)
    (hkV : LinearMap.ker dV = LinearMap.range iV) (hkW : LinearMap.ker dW = LinearMap.range iW)
    (x : U ⊗[K] W) (y : V ⊗[K] Z)
    (h : TensorProduct.map LinearMap.id dW x = TensorProduct.map dV LinearMap.id y) :
    ∃ c : V ⊗[K] W,
      x = TensorProduct.map dV LinearMap.id c +
        TensorProduct.map LinearMap.id (iW.comp aW) x ∧
      y = TensorProduct.map LinearMap.id dW c +
        TensorProduct.map (iV.comp aV) LinearMap.id y := by
  obtain ⟨sV, hsV⟩ := split_augmented_differential dV aV iV hiV hkV
  obtain ⟨sW, hsW⟩ := split_augmented_differential dW aW iW hiW hkW
  have hdV : dV.comp iV = 0 := by
    apply LinearMap.ext
    intro t
    change dV (iV t) = 0
    exact LinearMap.mem_ker.mp (hkV.symm ▸ LinearMap.mem_range_self iV t)
  have hdW : dW.comp iW = 0 := by
    apply LinearMap.ext
    intro t
    change dW (iW t) = 0
    exact LinearMap.mem_ker.mp (hkW.symm ▸ LinearMap.mem_range_self iW t)
  let x' := x - TensorProduct.map LinearMap.id (iW.comp aW) x
  let y' := y - TensorProduct.map (iV.comp aV) LinearMap.id y
  have h' : TensorProduct.map LinearMap.id dW x' = TensorProduct.map dV LinearMap.id y' := by
    simp only [x', y', map_sub, TensorProduct.map_map, LinearMap.comp_id,
      ← LinearMap.comp_assoc, hdV, hdW, LinearMap.zero_comp,
      TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply, sub_zero, h]
  have hx' : TensorProduct.map LinearMap.id aW x' = 0 := by
    simp only [x', map_sub, TensorProduct.map_map, LinearMap.id_comp,
      ← LinearMap.comp_assoc, hiW, sub_self]
  have hy' : TensorProduct.map aV LinearMap.id y' = 0 := by
    simp only [y', map_sub, TensorProduct.map_map, LinearMap.id_comp,
      ← LinearMap.comp_assoc, hiV, sub_self]
  obtain ⟨c, hc₁, hc₂⟩ := tensor_cocycle_exact dV dW aV aW iV iW sV sW hsV hsW x' y' h' hx' hy'
  exact ⟨c, sub_eq_iff_eq_add.mp hc₁.symm, sub_eq_iff_eq_add.mp hc₂.symm⟩

open scoped TensorProduct in
-- The two restrictions of the product cocycle suffice, with the diagonal
-- correction using multiplication on the degree-zero cochain.
private theorem tensor_cocycle_axis_diagonal {K V U : Type*} [Field K]
    [CommRing V] [Algebra K V] [CommRing U] [Algebra K U]
    (r s : V →ₐ[K] U) (a : V →ₐ[K] K)
    (x : U ⊗[K] V) (y : V ⊗[K] U) :
    let d := r.toLinearMap - s.toLinearMap
    let ax := (TensorProduct.rid K U).toLinearMap.comp
      (TensorProduct.map LinearMap.id a.toLinearMap)
    let r₁ := Algebra.TensorProduct.productMap (AlgHom.id K U) s
    let r₂ := Algebra.TensorProduct.productMap r (AlgHom.id K U)
    LinearMap.ker d = LinearMap.range (Algebra.linearMap K V) →
    TensorProduct.map LinearMap.id d x = TensorProduct.map d LinearMap.id y →
    (∃ v, ax x = d v) →
    (∃ v, r₁ x + r₂ y = d v) →
    ∃ c : V ⊗[K] V,
      TensorProduct.map d LinearMap.id c = x ∧ TensorProduct.map LinearMap.id d c = y := by
  intro d ax r₁ r₂ hk hc ⟨v, hv⟩ ⟨w, hw⟩
  let ay := (TensorProduct.lid K U).toLinearMap.comp
    (TensorProduct.map a.toLinearMap LinearMap.id)
  let i := Algebra.linearMap K V
  have hi : a.toLinearMap.comp i = LinearMap.id :=
    LinearMap.ext fun z => a.commutes z
  have hd₁ : d 1 = 0 := by simp [d]
  let m := Algebra.TensorProduct.productMap (AlgHom.id K V) (AlgHom.id K V)
  have hdiag (z : V ⊗[K] V) :
      r₁ (TensorProduct.map d LinearMap.id z) + r₂ (TensorProduct.map LinearMap.id d z) =
        d (m z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp [d, r₁, r₂, m, TensorProduct.map_tmul]
      ring
    | add u v hu hv =>
      simp only [map_add] at *
      rw [← hu, ← hv]
      abel
  have hx₁ (z : U ⊗[K] V) :
      TensorProduct.map LinearMap.id (i.comp a.toLinearMap) z = ax z ⊗ₜ[K] (1 : V) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [ax, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        TensorProduct.rid_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, i,
        Algebra.linearMap_apply]
      calc
        u ⊗ₜ[K] algebraMap K V (a v) = u ⊗ₜ[K] (a v • (1 : V)) := by
          rw [Algebra.smul_def, mul_one]
        _ = _ := TensorProduct.tmul_smul (a v) u (1 : V)
    | add u v hu hv => simp only [map_add, hu, hv, TensorProduct.add_tmul]
  have hy₁ (z : V ⊗[K] U) :
      TensorProduct.map (i.comp a.toLinearMap) LinearMap.id z = (1 : V) ⊗ₜ[K] ay z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [ay, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        TensorProduct.lid_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, i,
        Algebra.linearMap_apply]
      calc
        algebraMap K V (a u) ⊗ₜ[K] v = (a u • (1 : V)) ⊗ₜ[K] v := by
          rw [Algebra.smul_def, mul_one]
        _ = _ := TensorProduct.smul_tmul (a u) (1 : V) v
    | add u v hu hv => simp only [map_add, hu, hv, TensorProduct.tmul_add]
  obtain ⟨c, hx, hy⟩ := tensor_cocycle_decompose d d a.toLinearMap a.toLinearMap i i
    hi hi hk hk x y hc
  rw [hx₁] at hx
  rw [hy₁] at hy
  have hs : d (m c) + ax x + ay y = d w := by
    calc
      d (m c) + ax x + ay y = r₁
          (TensorProduct.map d LinearMap.id c + ax x ⊗ₜ[K] (1 : V)) +
          r₂ (TensorProduct.map LinearMap.id d c + (1 : V) ⊗ₜ[K] ay y) := by
        rw [← hdiag]
        simp only [map_add, r₁, r₂, Algebra.TensorProduct.productMap_apply_tmul,
          AlgHom.id_apply, map_one, mul_one, one_mul]
        abel
      _ = d w := by rw [← hx, ← hy, hw]
  let z := w - m c - v
  have hz : ay y = d z := by
    simp only [z, map_sub, ← hv, ← hs]
    abel
  refine ⟨c + v ⊗ₜ[K] (1 : V) + (1 : V) ⊗ₜ[K] z, ?_, ?_⟩
  · simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, hd₁,
      TensorProduct.zero_tmul, add_zero]
    exact (hx.trans (by rw [hv])).symm
  · simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, hd₁,
      TensorProduct.tmul_zero, add_zero]
    exact (hy.trans (by rw [hz])).symm

open MonoidalCategory CartesianMonoidalCategory
namespace OMA

private theorem tangent_tensor_cocycle_axis_diagonal {K V U : Type u} [Field K]
    [CommRing V] [Algebra K V] [CommRing U] [Algebra K U]
    {D : CommRingCat.{u}} {f : CommRingCat.of K ⟶ D} {e : D ⟶ CommRingCat.of K}
    (r s : V →ₐ[K] U) (a : V →ₐ[K] K)
    (x : TangentCoefficients f e (algebraCatMap K (U ⊗[K] V)))
    (y : TangentCoefficients f e (algebraCatMap K (V ⊗[K] U))) :
    let d := r.toLinearMap - s.toLinearMap
    let ax := (TensorProduct.rid K U).toLinearMap.comp
      (TensorProduct.map LinearMap.id a.toLinearMap)
    let r₁ := Algebra.TensorProduct.productMap (AlgHom.id K U) s
    let r₂ := Algebra.TensorProduct.productMap r (AlgHom.id K U)
    LinearMap.ker d = LinearMap.range (Algebra.linearMap K V) →
    (∀ z, TensorProduct.map LinearMap.id d (x.toFun z) =
      TensorProduct.map d LinearMap.id (y.toFun z)) →
    (∀ z, ∃ v, ax (x.toFun z) = d v) →
    (∀ z, ∃ v, r₁ (x.toFun z) + r₂ (y.toFun z) = d v) →
    ∃ c : TangentCoefficients f e (algebraCatMap K (V ⊗[K] V)), ∀ z,
      TensorProduct.map d LinearMap.id (c.toFun z) = x.toFun z ∧
        TensorProduct.map LinearMap.id d (c.toFun z) = y.toFun z := by
  intro d ax r₁ r₂ hk hc hx hy
  let L := (TensorProduct.map d (LinearMap.id (R := K) (M := V))).prod
    (TensorProduct.map (LinearMap.id (R := K) (M := V)) d)
  have H (z : D) : (x.prod y).toFun z ∈ LinearMap.range L := by
    obtain ⟨c, h₁, h₂⟩ :=
      tensor_cocycle_axis_diagonal r s a (x.toFun z) (y.toFun z) hk (hc z) (hx z) (hy z)
    exact ⟨c, Prod.ext h₁ h₂⟩
  obtain ⟨c, h⟩ := TangentCoefficients.linearLift L (x.prod y) H
  exact ⟨c, fun z => ⟨congrArg Prod.fst (h z), congrArg Prod.snd (h z)⟩⟩

end OMA

open scoped MonObj

private theorem group_difference_recenter
    {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {X : C} {A : D} [GrpObj A]
    (j : F.obj X ≅ A) (e : 𝟙_ C ⟶ X) (d : X ⊗ X ⟶ X)
    (hd : Functor.LaxMonoidal.μ F X X ≫ F.map d ≫ j.hom =
      (fst _ _ ≫ j.hom) / (snd _ _ ≫ j.hom))
    (hrigid : ∀ g h : X ⟶ X, F.map g = F.map h → e ≫ g = e ≫ h → g = h) :
    ∃ e' : 𝟙_ C ⟶ X, Functor.LaxMonoidal.ε F ≫ F.map e' ≫ j.hom = η[A] ∧
      lift e' e' ≫ d = e' := by
  let e' := lift e e ≫ d
  let Δ := lift (𝟙 X) (𝟙 X) ≫ d
  have red_d {Y : C} (a b : Y ⟶ X) :
      F.map (lift a b ≫ d) ≫ j.hom = (F.map a ≫ j.hom) / (F.map b ≫ j.hom) := by
    have H := congrArg (lift (F.map a) (F.map b) ≫ ·) hd
    simpa only [Functor.map_comp, Category.assoc, Functor.Monoidal.lift_μ_assoc,
      GrpObj.comp_div, lift_fst_assoc, lift_snd_assoc] using H
  have he' : Functor.LaxMonoidal.ε F ≫ F.map e' ≫ j.hom = η[A] := by
    rw [show F.map e' ≫ j.hom = 1 from (red_d e e).trans (div_self' _)]
    simp only [MonObj.one_eq_one, MonObj.comp_one]
  have hΔ : Δ = toUnit X ≫ e' := by
    apply hrigid
    · apply (cancel_mono j.hom).mp
      rw [show F.map Δ ≫ j.hom = 1 from (red_d (𝟙 X) (𝟙 X)).trans (div_self' _)]
      rw [Functor.map_comp, Category.assoc, ← Functor.Monoidal.toUnit_ε, Category.assoc,
        he']
      rfl
    · simp [Δ, e', comp_lift_assoc]
  refine ⟨e', he', ?_⟩
  calc
    lift e' e' ≫ d = e' ≫ Δ := by simp [Δ, comp_lift_assoc]
    _ = e' := by simp [hΔ]

private theorem group_of_difference
    {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Monoidal] {X : C} {A : D} [GrpObj A] [IsCommMonObj A]
    (j : F.obj X ≅ A) (e : 𝟙_ C ⟶ X) (d : X ⊗ X ⟶ X)
    (he : Functor.LaxMonoidal.ε F ≫ F.map e ≫ j.hom = η[A])
    (hd : Functor.LaxMonoidal.μ F X X ≫ F.map d ≫ j.hom =
      (fst _ _ ≫ j.hom) / (snd _ _ ≫ j.hom))
    (hdₑ : lift e e ≫ d = e)
    (h₁ : ∀ g h : X ⟶ X, F.map g = F.map h → e ≫ g = e ≫ h → g = h)
    (h₂ : ∀ g h : X ⊗ X ⟶ X,
      F.map g = F.map h → lift e e ≫ g = lift e e ≫ h → g = h)
    (h₃ : ∀ g h : (X ⊗ X) ⊗ X ⟶ X,
      F.map g = F.map h → lift (lift e e) e ≫ g = lift (lift e e) e ≫ h → g = h) :
    ∃ G : GrpObj X, letI := G; IsCommMonObj X := by
  let red {Y : C} (a : Y ⟶ X) := F.map a ≫ j.hom
  let z (Y : C) := toUnit Y ≫ e
  let n := lift (z X) (𝟙 X) ≫ d
  let m := lift (fst X X) (snd X X ≫ n) ≫ d
  have red_z {Y : C} : red (z Y) = 1 := by
    dsimp only [red, z]
    rw [Functor.map_comp, Category.assoc, ← Functor.Monoidal.toUnit_ε,
      Category.assoc, he, MonObj.one_eq_one, MonObj.comp_one]
  have red_d {Y : C} (a b : Y ⟶ X) : red (lift a b ≫ d) = red a / red b := by
    have H := congrArg (lift (F.map a) (F.map b) ≫ ·) hd
    simpa only [red, Functor.map_comp, Category.assoc, Functor.Monoidal.lift_μ_assoc,
      GrpObj.comp_div, lift_fst_assoc, lift_snd_assoc] using H
  have red_n {Y : C} (a : Y ⟶ X) : red (a ≫ n) = (red a)⁻¹ := by
    rw [show a ≫ n = lift (z Y) a ≫ d by simp [n, z, comp_lift_assoc], red_d, red_z, one_div]
  have red_m {Y : C} (a : Y ⟶ X ⊗ X) :
      red (a ≫ m) = red (a ≫ fst _ _) * red (a ≫ snd _ _) := by
    dsimp only [m]
    rw [comp_lift_assoc, ← Category.assoc a (snd X X) n, red_d, red_n, div_inv_eq_mul]
  have red_m' : red m = red (fst X X) * red (snd X X) := by
    simpa only [Category.id_comp] using red_m (𝟙 (X ⊗ X))
  have en : e ≫ n = e := by
    simpa [n, z, comp_lift_assoc] using hdₑ
  have em : lift e e ≫ m = e := by
    simpa [m, en, comp_lift_assoc] using hdₑ
  have em' {Y : C} (q : 𝟙_ C ⟶ Y) (a : Y ⟶ X ⊗ X)
      (h : q ≫ a = lift e e) : q ≫ a ≫ m = e := by
    rwa [← Category.assoc, h]
  have eq₁ {g h : X ⟶ X} (hr : red g = red h) (hp : e ≫ g = e ≫ h) : g = h :=
    h₁ g h ((cancel_mono j.hom).mp hr) hp
  have eq₂ {g h : X ⊗ X ⟶ X} (hr : red g = red h)
      (hp : lift e e ≫ g = lift e e ≫ h) : g = h :=
    h₂ g h ((cancel_mono j.hom).mp hr) hp
  have eq₃ {g h : (X ⊗ X) ⊗ X ⟶ X} (hr : red g = red h)
      (hp : lift (lift e e) e ≫ g = lift (lift e e) e ≫ h) : g = h :=
    h₃ g h ((cancel_mono j.hom).mp hr) hp
  let G : GrpObj X :=
    { one := e
      mul := m
      inv := n
      one_mul := by
        rw [← cancel_epi (λ_ X).inv, Iso.inv_hom_id, ← Category.assoc]
        have H : (λ_ X).inv ≫ e ▷ X = lift (z X) (𝟙 X) := by ext <;> simp [z]
        rw [H]
        apply eq₁
        · simp [red_m, red_z]
        · simpa [z, comp_lift_assoc] using em
      mul_one := by
        rw [← cancel_epi (ρ_ X).inv, Iso.inv_hom_id, ← Category.assoc]
        have H : (ρ_ X).inv ≫ X ◁ e = lift (𝟙 X) (z X) := by ext <;> simp [z]
        rw [H]
        apply eq₁
        · simp [red_m, red_z]
        · simpa [z, comp_lift_assoc] using em
      mul_assoc := by
        apply eq₃
        · rw [← Category.assoc (α_ X X X).hom]
          rw [red_m (m ▷ X), red_m ((α_ X X X).hom ≫ (X ◁ m))]
          simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd,
            whiskerLeft_fst, whiskerLeft_snd, associator_hom_fst]
          rw [← Category.assoc (α_ X X X).hom (snd _ _) m, red_m, red_m]
          simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd, mul_assoc]
        · have H : lift (lift e e) e ≫ (m ▷ X) = lift e e := by simp [em]
          have H' : lift (lift e e) e ≫ (α_ X X X).hom ≫ (X ◁ m) = lift e e := by
            simp [lift_lift_associator_hom_assoc, em]
          exact (em' _ _ H).trans (by rw [← Category.assoc (α_ X X X).hom]; exact (em' _ _ H').symm)
      left_inv := by
        apply eq₁
        · change red (lift n (𝟙 X) ≫ m) = red (z X)
          have h : red n = (red (𝟙 X))⁻¹ := by
            simpa only [Category.id_comp] using red_n (𝟙 X)
          simp only [red_m, red_z, lift_fst, lift_snd, h, inv_mul_cancel]
        · simpa [z, en, comp_lift_assoc] using em
      right_inv := by
        apply eq₁
        · change red (lift (𝟙 X) n ≫ m) = red (z X)
          have h : red n = (red (𝟙 X))⁻¹ := by
            simpa only [Category.id_comp] using red_n (𝟙 X)
          simp only [red_m, red_z, lift_fst, lift_snd, h, mul_inv_cancel]
        · simpa [z, en, comp_lift_assoc] using em }
  refine ⟨G, ?_⟩
  constructor
  change (β_ X X).hom ≫ m = m
  apply eq₂
  · simpa only [red_m, red_m', braiding_hom_fst, braiding_hom_snd] using
      (mul_comm (red (snd X X)) (red (fst X X)))
  · exact em' _ _ (by ext <;> simp) |>.trans em.symm

namespace OMA
variable {p : ℕ} [Fact p.Prime]
variable {k : Type u} [Field k] [CharP k p] [PerfectField k]

noncomputable def fiberCoordinates {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k)
    [IsAffine (wittFiber t)] :
    let b := (Scheme.ΓSpecIso (.of k)).inv ≫ (wittSpecialOver t).hom.appTop
    overSpec b ≅ wittSpecialOver t := by
  intro b
  refine Over.isoMk (wittFiber t).isoSpec.symm ?_
  change (wittFiber t).isoSpec.inv ≫ _ = Spec.map b
  apply (Iso.inv_comp_eq _).2
  change _ = (wittFiber t).toSpecΓ ≫ Spec.map b
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem dualFiberSquare {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) :
    IsPullback (wittDualProjection t) (pullback.snd t (wittDualClosed p k))
      (pullback.snd t (wittClosed p k)) (Spec.map (dualBaseIn (.of k))) :=
  map_fiber_base_isPullback t _ _

noncomputable def dualCoordinatesIso {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) :
    overSpec (b ≫ dualBaseIn B) ≅ wittDualOver t := by
  let h := isPullback_SpecMap_of_isPushout _ _ _ _ (dualNumber_isPushout b)
  let q := (dualFiberSquare t).isoPullback
  let e : Spec B ≅ wittFiber t :=
    ⟨v.hom.left, v.inv.left,
      congrArg (fun m : overSpec b ⟶ overSpec b => m.left) v.hom_inv_id,
      congrArg (fun m : wittSpecialOver t ⟶ wittSpecialOver t => m.left) v.inv_hom_id⟩
  haveI : IsIso e.hom := e.isIso_hom
  let m := pullback.map (Spec.map b) (Spec.map (dualBaseIn (.of k)))
    (pullback.snd t (wittClosed p k)) (Spec.map (dualBaseIn (.of k))) e.hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id]; exact (Over.w v.hom).symm) (by simp)
  haveI : IsIso m := by dsimp [m]; infer_instance
  let i := h.isoPullback ≪≫ asIso m ≪≫ q.symm
  refine Over.isoMk i ?_
  change (h.isoPullback.hom ≫ m ≫ q.inv) ≫ _ ≫ _ = _
  simp only [Category.assoc, q, IsPullback.isoPullback_inv_snd_assoc, m, pullback.lift_snd_assoc,
    Category.id_comp, IsPullback.isoPullback_hom_snd_assoc, ← Spec.map_comp]
  change Spec.map (dualBaseIn (.of k) ≫ dualCatMap b) = Spec.map (b ≫ dualBaseIn B)
  rw [commute_dualCatMap]

theorem dualCoordinates_projection {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) :
    (dualCoordinatesIso v).hom.left ≫ wittDualProjection t =
      Spec.map (dualBaseIn B) ≫ v.hom.left := by
  simp only [dualCoordinatesIso, Over.isoMk_hom_left, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Category.assoc, IsPullback.isoPullback_inv_fst, pullback.map, pullback.lift_fst,
    IsPullback.isoPullback_hom_fst_assoc]

theorem dualCoordinates_snd {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) :
    (dualCoordinatesIso v).hom.left ≫ pullback.snd t (wittDualClosed p k) =
      Spec.map (dualCatMap b) := by
  simp only [dualCoordinatesIso, Over.isoMk_hom_left, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Category.assoc, IsPullback.isoPullback_inv_snd, pullback.map, pullback.lift_snd,
    Category.comp_id, IsPullback.isoPullback_hom_snd]

theorem dualCoordinates_fst {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) :
    (dualCoordinatesIso v).hom.left ≫ pullback.fst t (wittDualClosed p k) =
      Spec.map (dualBaseIn B) ≫ v.hom.left ≫ pullback.fst t (wittClosed p k) := by
  rw [← map_fiber_base_fst t (Spec.map (dualBaseIn (.of k)))
    (by rw [← Spec.map_comp] : _ ≫ wittClosed p k = wittDualClosed p k),
    ← Category.assoc]
  change ((dualCoordinatesIso v).hom.left ≫ wittDualProjection t) ≫ _ = _
  rw [dualCoordinates_projection, Category.assoc]

theorem dualCoordinates_zero {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) :
    dualZeroMap b ≫ (dualCoordinatesIso v).hom = v.hom ≫ wittDualOverZero t := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc, dualCoordinates_fst,
      wittDualOverZero, wittDualZero, Over.homMk_left, map_fiber_base_fst, dualZeroMap,
      overSpecMap, ← Spec.map_comp_assoc, dualBase_split, Spec.map_id, Category.id_comp]
  · simp only [Over.comp_left, Category.assoc, dualCoordinates_snd,
      wittDualOverZero, wittDualZero, Over.homMk_left, map_fiber_base_snd, dualZeroMap,
      overSpecMap]
    rw [← Spec.map_comp, commute_dualBaseOut, Spec.map_comp, ← Category.assoc,
      show v.hom.left ≫ pullback.snd t (wittClosed p k) = Spec.map b from Over.w v.hom]

theorem dualCoordinates_natural {Y Z : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {s : Z ⟶ wittSpec p k} (f : Y ⟶ Z) (hf : f ≫ s = t)
    {B C : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B} {a : CommRingCat.of k ⟶ C}
    (v : overSpec b ≅ wittSpecialOver t) (w : overSpec a ≅ wittSpecialOver s)
    (m : C ⟶ B) (hm : a ≫ m = b)
    (h : v.hom ≫ wittSpecialOverMap f hf = overSpecMap m hm ≫ w.hom) :
    (dualCoordinatesIso v).hom ≫ wittDualOverMap f hf =
      overSpecMap (dualCatMap m)
        (by rw [Category.assoc, ← commute_dualCatMap, ← Category.assoc, hm]) ≫
      (dualCoordinatesIso w).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have H := congrArg (fun q : overSpec b ⟶ wittSpecialOver s =>
        q.left ≫ pullback.fst s (wittClosed p k)) h
    simp only [Over.comp_left, Category.assoc, wittSpecialOverMap, Over.homMk_left,
      map_fiber_fst, overSpecMap] at H
    simp only [Over.comp_left, Category.assoc, wittDualOverMap, Over.homMk_left,
      map_fiber_fst, ← Category.assoc (dualCoordinatesIso v).hom.left, dualCoordinates_fst,
      Category.assoc, H, overSpecMap]
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    exact congrArg (fun q => Spec.map q ≫ w.hom.left ≫ pullback.fst s _) (commute_dualCatMap m)
  · simp only [Over.comp_left, Category.assoc, wittDualOverMap, Over.homMk_left,
      map_fiber_snd, dualCoordinates_snd, overSpecMap, ← Spec.map_comp, ← dualCatMap_comp, hm]

noncomputable def IdentityAffineChart.coordPoint
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) (x : TangentCoefficients c.a c.e b) :
    wittDualOver t ⟶ A :=
  (dualCoordinatesIso v).inv ≫ c.point x

theorem IdentityAffineChart.coordPoint_comp
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) (x : TangentCoefficients c.a c.e b) :
    (dualCoordinatesIso v).hom ≫ c.coordPoint v x = c.point x :=
  Iso.hom_inv_id_assoc _ _

theorem IdentityAffineChart.coordPoint_surjective
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) (q : wittDualOver t ⟶ A)
    (hq : wittDualOverZero t ≫ q = 1) :
    ∃ x, c.coordPoint v x = q := by
  obtain ⟨x, hx⟩ := c.point_surjective ((dualCoordinatesIso v).hom ≫ q) (by
    rw [← Category.assoc, dualCoordinates_zero, Category.assoc, hq, MonObj.comp_one])
  exact ⟨x, (cancel_epi (dualCoordinatesIso v).hom).mp ((c.coordPoint_comp v x).trans hx)⟩

theorem IdentityAffineChart.coordPoint_injective
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) : Function.Injective (c.coordPoint v) := by
  intro x y h
  apply c.point_injective
  rw [← c.coordPoint_comp v x, ← c.coordPoint_comp v y, h]

theorem IdentityAffineChart.coordPoint_zero
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) (x : TangentCoefficients c.a c.e b) :
    wittDualOverZero t ≫ c.coordPoint v x = 1 := by
  apply (cancel_epi v.hom).mp
  rw [← Category.assoc, ← dualCoordinates_zero, Category.assoc, c.coordPoint_comp,
    c.point_zero, MonObj.comp_one]

theorem IdentityAffineChart.coordPoint_add
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {Y : Scheme.{u}} {t : Y ⟶ wittSpec p k}
    {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver t) (x y z : TangentCoefficients c.a c.e b)
    (h : ∀ q, x.toFun q + y.toFun q = z.toFun q) :
    c.coordPoint v x * c.coordPoint v y = c.coordPoint v z := by
  apply (cancel_epi (dualCoordinatesIso v).hom).mp
  rw [MonObj.comp_mul, c.coordPoint_comp, c.coordPoint_comp, c.coordPoint_comp]
  exact c.point_add x y z h

theorem IdentityAffineChart.coordPoint_map
    {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {Y Z : Scheme.{u}} {t : Y ⟶ wittSpec p k} {s : Z ⟶ wittSpec p k}
    (f : Y ⟶ Z) (hf : f ≫ s = t)
    {B C : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B} {a : CommRingCat.of k ⟶ C}
    (v : overSpec b ≅ wittSpecialOver t) (w : overSpec a ≅ wittSpecialOver s)
    (m : C ⟶ B) (hm : a ≫ m = b)
    (h : v.hom ≫ wittSpecialOverMap f hf = overSpecMap m hm ≫ w.hom)
    (x : TangentCoefficients c.a c.e a) :
    wittDualOverMap f hf ≫ c.coordPoint w x = c.coordPoint v (x.map m hm) := by
  apply (cancel_epi (dualCoordinatesIso v).hom).mp
  rw [← Category.assoc, dualCoordinates_natural f hf _ _ m hm h, Category.assoc,
    c.coordPoint_comp, c.coordPoint_comp]
  exact c.point_map m hm x

theorem TangentCoefficients.ext' {K D B : CommRingCat.{u}}
    {a : K ⟶ D} {e : D ⟶ K} {b : K ⟶ B} {x y : TangentCoefficients a e b}
    (h : ∀ z, x.toFun z = y.toFun z) : x = y := by
  cases x
  cases y
  dsimp at h
  congr
  exact funext h

end OMA


namespace OMA

open TopologicalSpace
variable {p : ℕ} [Fact p.Prime]
variable {k : Type u} [Field k] [CharP k p] [PerfectField k]

noncomputable abbrev fiberOpens {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) (U : Y.Opens) :
    (wittFiber t).Opens := pullback.fst t (wittClosed p k) ⁻¹ᵁ U

theorem fiberOpenSquare {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) (U : Y.Opens) :
    IsPullback (pullback.fst (U.ι ≫ t) (wittClosed p k))
      (wittFiberMap U.ι rfl) U.ι (pullback.fst t (wittClosed p k)) :=
  (map_fiber_isPullback (t := t) U.ι rfl (wittClosed p k)).flip

noncomputable def fiberOpenIso {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) (U : Y.Opens) :
    (fiberOpens t U).toScheme ≅ wittFiber (U.ι ≫ t) :=
  (isPullback_morphismRestrict (pullback.fst t (wittClosed p k)) U).isoPullback ≪≫
    (fiberOpenSquare t U).isoPullback.symm

theorem fiberOpenIso_hom_ι {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) (U : Y.Opens) :
    (fiberOpenIso t U).hom ≫ wittFiberMap U.ι rfl = (fiberOpens t U).ι := by
  simp only [fiberOpenIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]

noncomputable abbrev fiberOpenBase {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) (U : Y.Opens) :
    CommRingCat.of k ⟶ Γ(wittFiber t, fiberOpens t U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫
    (wittSpecialOver t).hom.appTop ≫
    (wittFiber t).presheaf.map (homOfLE le_top).op

theorem fiberOpenBase_res {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) {U V : Y.Opens} (h : V ≤ U) :
    fiberOpenBase t U ≫ (wittFiber t).presheaf.map
      (homOfLE ((pullback.fst t (wittClosed p k)).preimage_mono h)).op =
      fiberOpenBase t V := by
  simp only [fiberOpenBase, Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]

noncomputable def fiberOpenCoordinates {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k) (U : Y.Opens)
    (hU : IsAffineOpen (fiberOpens t U)) :
    overSpec (fiberOpenBase t U) ≅ wittSpecialOver (U.ι ≫ t) := by
  let v := hU.isoSpec.symm ≪≫ fiberOpenIso t U
  refine Over.isoMk v ?_
  change (hU.isoSpec.inv ≫ (fiberOpenIso t U).hom) ≫
      pullback.snd (U.ι ≫ t) (wittClosed p k) = Spec.map (fiberOpenBase t U)
  rw [Category.assoc, ← map_fiber_snd (wittClosed p k) U.ι rfl,
    ← Category.assoc (fiberOpenIso t U).hom, fiberOpenIso_hom_ι]
  apply (Iso.inv_comp_eq hU.isoSpec).2
  change (fiberOpens t U).ι ≫ (wittSpecialOver t).hom =
    (fiberOpens t U).toSpecΓ ≫ Spec.map (fiberOpenBase t U)
  simp only [fiberOpenBase, Spec.map_comp, Category.assoc,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end OMA


namespace OMA
variable {p : ℕ} [Fact p.Prime]
variable {k : Type u} [Field k] [CharP k p] [PerfectField k]

theorem flat_affine_atlas_with_section {S Y : Scheme.{u}} [CompactSpace Y]
    (q : S ⟶ Y) [Unique S] :
    ∃ (U : Scheme.{u}) (a : U ⟶ Y) (b : S ⟶ U),
      IsAffine U ∧ Flat a ∧ Surjective a ∧ b ≫ a = q := by
  let 𝒰 := Y.affineCover.finiteSubcover
  let a : ∐ 𝒰.X ⟶ Y := Sigma.desc 𝒰.f
  obtain ⟨i, x, hx⟩ := 𝒰.exists_eq (q default)
  have hi : Set.range q ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default]
    exact ⟨x, hx⟩
  let v := IsOpenImmersion.lift (𝒰.f i) q hi
  have h (i : 𝒰.I₀) : Sigma.ι 𝒰.X i ≫ a = 𝒰.f i := Sigma.ι_desc _ _
  refine ⟨_, a, v ≫ Sigma.ι 𝒰.X i, inferInstance, ?_, ⟨?_⟩, ?_⟩
  · haveI : ∀ i, Flat (𝒰.f i) := fun i => inferInstance
    exact inferInstanceAs (Flat (Sigma.desc 𝒰.f))
  · intro y
    obtain ⟨i, x, rfl⟩ := 𝒰.exists_eq y
    exact ⟨Sigma.ι 𝒰.X i x, by rw [← Scheme.Hom.comp_apply, h]⟩
  · rw [Category.assoc, h]
    exact IsOpenImmersion.lift_fac _ _ _

theorem witt_lift_desc {X Y U : Scheme.{u}}
    {s : X ⟶ wittSpec p k} {t : Y ⟶ wittSpec p k}
    (a : U ⟶ Y) [Flat a] [Surjective a] [QuasiCompact a]
    (g : wittFiber t ⟶ X) (l : U ⟶ X) (hl : l ≫ s = a ≫ t)
    (hr : pullback.fst (a ≫ t) (wittClosed p k) ≫ l = wittFiberMap a rfl ≫ g)
    (hc : pullback.fst a a ≫ l = pullback.snd a a ≫ l) :
    ∃ L : Y ⟶ X, L ≫ s = t ∧ pullback.fst t (wittClosed p k) ≫ L = g := by
  have h {Z : Scheme.{u}} (f f' : Z ⟶ U) (e : f ≫ a = f' ≫ a) :
      f ≫ l = f' ≫ l := by
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
      congrArg (pullback.lift f f' e ≫ ·) hc
  let L := EffectiveEpi.desc a l h
  have hL : a ≫ L = l := EffectiveEpi.fac a l h
  refine ⟨L, (cancel_epi a).mp (by rw [← Category.assoc, hL, hl]), ?_⟩
  let a₀ := wittFiberMap (s := t) a rfl
  have hpb : IsPullback a₀ (pullback.fst (a ≫ t) (wittClosed p k))
      (pullback.fst t (wittClosed p k)) a := map_fiber_isPullback _ _ _
  haveI : Flat a₀ := MorphismProperty.of_isPullback hpb.flip inferInstance
  haveI : Surjective a₀ := MorphismProperty.of_isPullback hpb.flip inferInstance
  haveI : QuasiCompact a₀ := MorphismProperty.of_isPullback hpb.flip inferInstance
  apply (cancel_epi a₀).mp
  rw [← Category.assoc, hpb.w, Category.assoc, hL]
  exact hr

theorem wittAtlas_epi {Y U : Scheme.{u}} (t : Y ⟶ wittSpec p k)
    (a : U ⟶ Y) [Flat a] [Surjective a] [QuasiCompact a] :
    EffectiveEpi (wittFiberMap (s := t) a rfl) := by
  let a₀ := wittFiberMap (s := t) a rfl
  have hpb : IsPullback a₀ (pullback.fst (a ≫ t) (wittClosed p k))
      (pullback.fst t (wittClosed p k)) a := map_fiber_isPullback _ _ _
  haveI : Flat a₀ := MorphismProperty.of_isPullback hpb.flip inferInstance
  haveI : Surjective a₀ := MorphismProperty.of_isPullback hpb.flip inferInstance
  haveI : QuasiCompact a₀ := MorphismProperty.of_isPullback hpb.flip inferInstance
  exact inferInstanceAs (EffectiveEpi a₀)

end OMA


namespace OMA

open TopologicalSpace
theorem affine_principal_cocycle_exact_on (Y : Scheme.{u}) [IsAffine Y]
    {I : Type u} [Fintype I] (f : I → Γ(Y, ⊤)) (hf : Ideal.span (Set.range f) = ⊤)
    (U : I → Y.Opens) (hU : ∀ i, Y.basicOpen (f i) = U i) :
    ∀ (c : ∀ i j, Γ(Y, U i ⊓ U j)),
      (∀ (i j k : I),
        let V := (U j ⊓ U k) ⊓ U i
        let hi : V ≤ U i := inf_le_right
        let hj : V ≤ U j := inf_le_left.trans inf_le_left
        let hk : V ≤ U k := inf_le_left.trans inf_le_right
        sectionRes Y (le_inf hi hj) (c i j) + sectionRes Y (le_inf hj hk) (c j k) =
          sectionRes Y (le_inf hi hk) (c i k)) →
      ∃ b : ∀ j, Γ(Y, U j), ∀ j k,
        sectionRes Y (inf_le_right : U j ⊓ U k ≤ U k) (b k) -
          sectionRes Y (inf_le_left : U j ⊓ U k ≤ U j) (b j) = c j k := by
  classical
  have hU' : U = fun i => Y.basicOpen (f i) := funext (fun i => (hU i).symm)
  subst U
  let U (i : I) := Y.basicOpen (f i)
  intro c hc
  let f' (i : I) (V : Y.Opens) := sectionRes Y (le_top : V ≤ ⊤) (f i)
  have hbasic (i : I) (V : Y.Opens) : V ⊓ U i = Y.basicOpen (f' i V) :=
    (Y.basicOpen_res (f i) (homOfLE (le_top : V ≤ ⊤)).op).symm
  have hcommBasic (i : I) (V : Y.Opens) : U i ⊓ V = Y.basicOpen (f' i V) :=
    (inf_comm _ _).trans (hbasic i V)
  have hU (i : I) : IsAffineOpen (U i) := (isAffineOpen_top Y).basicOpen (f i)
  have hV (j k : I) : IsAffineOpen (U j ⊓ U k) := by
    rw [hbasic k]
    exact (hU j).basicOpen _
  have hres (i : I) {V W : Y.Opens} (h : W ≤ V) :
      sectionRes Y h (f' i V) = f' i W := sectionRes_sectionRes Y h le_top _
  choose n a ha using fun i j =>
    sectionRes_clear_denominator Y (hU j) (f' i (U j))
      (inf_le_right : U i ⊓ U j ≤ U j) (hcommBasic i (U j)) (c i j)
  let N := Finset.univ.sup (fun ij : I × I => n ij.1 ij.2)
  have hn (i j : I) : n i j ≤ N :=
    Finset.le_sup (f := fun ij : I × I => n ij.1 ij.2) (Finset.mem_univ (i, j))
  let a' (i j : I) := f' i (U j) ^ (N - n i j) * a i j
  have ha' (i j : I) :
      sectionRes Y inf_le_right (a' i j) = f' i (U i ⊓ U j) ^ N * c i j := by
    change sectionRes Y inf_le_right (_ * _) = _
    simp only [map_mul, map_pow, ha, hres, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn i j)]
  let D (i j k : I) : Γ(Y, U j ⊓ U k) :=
    sectionRes Y (inf_le_right : U j ⊓ U k ≤ U k) (a' i k) -
      sectionRes Y (inf_le_left : U j ⊓ U k ≤ U j) (a' i j) - f' i (U j ⊓ U k) ^ N * c j k
  have hD (i j k : I) :
      sectionRes Y (inf_le_left : (U j ⊓ U k) ⊓ U i ≤ U j ⊓ U k) (D i j k) = 0 := by
    let V := (U j ⊓ U k) ⊓ U i
    have hi : V ≤ U i := inf_le_right
    have hj : V ≤ U j := inf_le_left.trans inf_le_left
    have hk : V ≤ U k := inf_le_left.trans inf_le_right
    change sectionRes Y (inf_le_left : V ≤ U j ⊓ U k) (D i j k) = 0
    simp only [D, map_sub, map_mul, map_pow, sectionRes_sectionRes, hres]
    change sectionRes Y hk (a' i k) - sectionRes Y hj (a' i j) -
      f' i V ^ N * sectionRes Y (le_inf hj hk) (c j k) = 0
    rw [← sectionRes_sectionRes Y (le_inf hi hk) inf_le_right,
      ← sectionRes_sectionRes Y (le_inf hi hj) inf_le_right, ha', ha',
      map_mul, map_mul, map_pow, map_pow, hres, hres, ← mul_sub]
    rw [← hc i j k, add_sub_cancel_left, sub_self]
  choose m hm using fun i j k => sectionRes_kill Y (hV j k) (f' i (U j ⊓ U k))
    (D i j k) inf_le_left (hbasic i (U j ⊓ U k)) (hD i j k)
  let M := Finset.univ.sup (fun ijk : I × I × I => m ijk.1 ijk.2.1 ijk.2.2)
  have hM (i j k : I) : m i j k ≤ M :=
    Finset.le_sup (f := fun ijk : I × I × I => m ijk.1 ijk.2.1 ijk.2.2)
      (Finset.mem_univ (i, j, k))
  have hkill (i j k : I) : f' i (U j ⊓ U k) ^ M * D i j k = 0 := by
    have h := congrArg (fun z => f' i (U j ⊓ U k) ^ (M - m i j k) * z) (hm i j k)
    simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hM i j k), mul_zero] using h
  let b' (i j : I) := f' i (U j) ^ M * a' i j
  have hb' (i j k : I) :
      sectionRes Y (inf_le_right : U j ⊓ U k ≤ U k) (b' i k) -
        sectionRes Y (inf_le_left : U j ⊓ U k ≤ U j) (b' i j) =
        f' i (U j ⊓ U k) ^ (M + N) * c j k := by
    have hh := hkill i j k
    simp only [b', map_mul, map_pow, hres, D, mul_sub, pow_add, mul_assoc] at hh ⊢
    exact sub_eq_zero.mp hh
  have hs : Ideal.span (Set.range (fun i => f i ^ (M + N))) = ⊤ := by
    rw [Set.range_comp' (fun x : Γ(Y, ⊤) => x ^ (M + N)) f]
    exact Ideal.span_pow_eq_top _ hf _
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hs)
  refine ⟨fun j => ∑ i, sectionRes Y (le_top : U j ≤ ⊤) (r i) * b' i j, ?_⟩
  intro j k
  simp only [map_sum, map_mul, sectionRes_sectionRes, ← Finset.sum_sub_distrib,
    ← mul_sub, hb', ← mul_assoc, ← Finset.sum_mul]
  have hs₁ := congrArg (sectionRes Y (le_top : U j ⊓ U k ≤ ⊤)) hr
  simp only [map_sum, map_mul, map_pow, map_one] at hs₁
  rw [show (∑ i, sectionRes Y le_top (r i) * f' i (U j ⊓ U k) ^ (M + N)) = 1 from hs₁, one_mul]

end OMA


open scoped TensorProduct

namespace OMA
open TopologicalSpace
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k]

theorem fiberOpenCoordinates_natural {Y : Scheme.{u}} (t : Y ⟶ wittSpec p k)
    {U V : Y.Opens} (hU : IsAffineOpen (fiberOpens t U)) (hV : IsAffineOpen (fiberOpens t V))
    (h : V ≤ U) :
    (fiberOpenCoordinates t V hV).hom ≫
      wittSpecialOverMap (Y.homOfLE h) (by simp) =
    overSpecMap _ (fiberOpenBase_res t h) ≫ (fiberOpenCoordinates t U hU).hom := by
  apply Over.OverMorphism.ext
  haveI : IsOpenImmersion (wittFiberMap U.ι (s := t) rfl) := map_fiber_isOpenImmersion _ _ _
  apply (cancel_mono (wittFiberMap U.ι (s := t) rfl)).mp
  change ((hV.isoSpec.inv ≫ (fiberOpenIso t V).hom) ≫ _) ≫ _ =
    (Spec.map _ ≫ hU.isoSpec.inv ≫ (fiberOpenIso t U).hom) ≫ _
  simp only [Category.assoc, fiberOpenIso_hom_ι]
  have hh : Y.homOfLE h ≫ U.ι = V.ι := Scheme.homOfLE_ι _ _
  have hm : wittFiberMap (Y.homOfLE h) (by simp) ≫ wittFiberMap (s := t) U.ι rfl =
      wittFiberMap V.ι rfl := by
    rw [map_fiber_comp]
    exact wittFiberMap_congr _ _ hh
  change hV.isoSpec.inv ≫ (fiberOpenIso t V).hom ≫
    wittFiberMap (Y.homOfLE h) (by simp) ≫ wittFiberMap (s := t) U.ι rfl = _
  rw [hm, fiberOpenIso_hom_ι]
  let e := (pullback.fst t (wittClosed p k)).preimage_mono h
  rw [← Scheme.homOfLE_ι _ e, ← Category.assoc hV.isoSpec.inv,
    ← Category.assoc (Spec.map _) hU.isoSpec.inv]
  apply congrArg (· ≫ (fiberOpens t U).ι)
  apply (cancel_mono hU.isoSpec.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (Iso.inv_comp_eq hV.isoSpec).2
  rw [hV.isoSpec_hom, hU.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map]

end OMA


namespace OMA
open TopologicalSpace
variable {p : ℕ} [Fact p.Prime]
variable {k : Type u} [Field k] [CharP k p] [PerfectField k]
variable {X Y : Scheme.{u}} {s : X ⟶ wittSpec p k} {t : Y ⟶ wittSpec p k}
variable {g₀ : wittFiber t ⟶ X}

structure OpenWittLift (g₀ : wittFiber t ⟶ X) (s : X ⟶ wittSpec p k) (U : Y.Opens) where
  hom : U.toScheme ⟶ X
  base_eq : hom ≫ s = U.ι ≫ t
  red : pullback.fst (U.ι ≫ t) (wittClosed p k) ≫ hom = wittFiberMap U.ι rfl ≫ g₀

noncomputable def OpenWittLift.res {U V : Y.Opens} (h : V ≤ U) (l : OpenWittLift g₀ s U) :
    OpenWittLift g₀ s V where
  hom := Y.homOfLE h ≫ l.hom
  base_eq := by rw [Category.assoc, l.base_eq, ← Category.assoc, Scheme.homOfLE_ι]
  red := by
    have h' : Y.homOfLE h ≫ (U.ι ≫ t) = V.ι ≫ t := by simp
    rw [← Category.assoc, ← map_fiber_fst (wittClosed p k) (Y.homOfLE h) h',
      Category.assoc, l.red, ← Category.assoc, map_fiber_comp]
    exact congrArg (· ≫ g₀) (wittFiberMap_congr _ _ (Scheme.homOfLE_ι _ _))

noncomputable def OpenWittLift.diff [X.IsSeparated] [Flat t] [IsSeparated t]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    {U : Y.Opens} (l m : OpenWittLift g₀ s U) : wittDualOver (U.ι ≫ t) ⟶ A :=
  wittObstruction j l.hom m.hom l.base_eq m.base_eq (l.red.trans m.red.symm)

theorem OpenWittLift.diff_zero [X.IsSeparated] [Flat t] [IsSeparated t]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    {U : Y.Opens} (l m : OpenWittLift g₀ s U) :
    wittDualOverZero (U.ι ≫ t) ≫ l.diff j m = 1 :=
  wittObstruction_zero _ _ _ _ _ _

theorem OpenWittLift.diff_add [X.IsSeparated] [Flat t] [IsSeparated t]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    {U : Y.Opens} (l m n : OpenWittLift g₀ s U) :
    l.diff j m * m.diff j n = l.diff j n :=
  wittObstruction_add _ _ _ _ _ _ _ _ _

theorem OpenWittLift.res_res {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V)
    (l : OpenWittLift g₀ s U) :
    (l.res h).res h' = l.res (h'.trans h) := by
  cases l
  simp only [res, ← Category.assoc, Scheme.homOfLE_homOfLE]

theorem OpenWittLift.diff_res [X.IsSeparated] [Flat t] [IsSeparated t]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ⟶ A)
    {U V : Y.Opens} (h : V ≤ U) (l m : OpenWittLift g₀ s U) :
    wittDualOverMap (Y.homOfLE h) (by simp) ≫ l.diff j m = (l.res h).diff j (m.res h) :=
  wittObstruction_precomp _ _ _ _ _ _ _ _

theorem OpenWittLift.correct [X.IsSeparated] [Flat t] [IsSeparated t]
    {A : Over (Spec (.of k))} [GrpObj A] (j : wittSpecialOver s ≅ A)
    {U : Y.Opens} (l : OpenWittLift g₀ s U) (a : wittDualOver (U.ι ≫ t) ⟶ A)
    (ha : wittDualOverZero (U.ι ≫ t) ≫ a = 1) :
    ∃ L : OpenWittLift g₀ s U, L.diff j.hom l = a := by
  obtain ⟨u, hu, hr, eq⟩ := wittObstruction_correct j l.hom l.base_eq a ha
  exact ⟨⟨u, hu, hr.trans l.red⟩, eq⟩

theorem OpenWittLift.glue {I : Type u} (U : I → Y.Opens) (hU : iSup U = ⊤)
    (l : ∀ i, OpenWittLift g₀ s (U i))
    (h : ∀ i j, ((l i).res (inf_le_left : U i ⊓ U j ≤ U i)).hom =
      ((l j).res inf_le_right).hom) :
    ∃ L : Y ⟶ X, L ≫ s = t ∧ pullback.fst t (wittClosed p k) ≫ L = g₀ := by
  let 𝒰 := Y.openCoverOfIsOpenCover U hU
  apply glue_compatible_lifts (wittClosed p k) t s g₀ 𝒰 (fun i => (l i).hom)
    (fun i => (l i).base_eq) (fun i => (l i).red)
  intro i j
  let e := (isPullback_opens_inf (U i) (U j)).isoPullback
  apply (cancel_epi e.hom).mp
  change e.hom ≫ pullback.fst (U i).ι (U j).ι ≫ (l i).hom =
    e.hom ≫ pullback.snd (U i).ι (U j).ι ≫ (l j).hom
  dsimp only [e]
  rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
  exact h i j

set_option maxHeartbeats 2400000 in
theorem affine_witt_lift {A : Over (Spec (.of k))} [GrpObj A]
    (j : wittSpecialOver s ≅ A) [X.IsSeparated] [Smooth s]
    [IsAffine Y] [Flat t] [IsSeparated t]
    (g₀ : wittFiber t ⟶ X) (hg : g₀ ≫ s = pullback.fst t (wittClosed p k) ≫ t) :
    ∃ L : Y ⟶ X, L ≫ s = t ∧ pullback.fst t (wittClosed p k) ≫ L = g₀ := by
  classical
  obtain ⟨F, hF, hlocal⟩ := exists_principal_cover_lift (wittResidueHom p k)
    (wittResidue_surjective p k) (wittResidue_ker_sq p k) t s g₀ hg
  obtain ⟨c⟩ := IdentityAffineChart.exists_chart A
  let I := ↥F
  let U (i : I) := Y.basicOpen (i : Γ(Y, ⊤))
  choose l hl hred using fun i : I => hlocal i i.property
  let L (i : I) : OpenWittLift g₀ s (U i) := ⟨l i, hl i, hred i⟩
  have hcover : iSup U = ⊤ := (isAffineOpen_top Y).iSup_basicOpen_eq_self_iff.mpr hF
  let Z := wittFiber t
  let f := pullback.fst t (wittClosed p k)
  let q (i : I) := f.appTop (i : Γ(Y, ⊤))
  have hq (i : I) : Z.basicOpen (q i) = fiberOpens t (U i) :=
    (f.preimage_basicOpen_top (i : Γ(Y, ⊤))).symm
  have hspan : Ideal.span (Set.range q) = ⊤ := by
    rw [← (isAffineOpen_top Z).iSup_basicOpen_eq_self_iff]
    simp only [iSup_range', hq, fiberOpens, ← Scheme.Hom.preimage_iSup, hcover,
      Scheme.Hom.preimage_top]
  let V (i j : I) := U i ⊓ U j
  have ha (i : I) : IsAffineOpen (fiberOpens t (U i)) := by
    rw [← hq]
    exact (isAffineOpen_top Z).basicOpen _
  have hb (i j : I) : IsAffineOpen (fiberOpens t (V i j)) := by
    change IsAffineOpen (f ⁻¹ᵁ (U i ⊓ U j))
    rw [Scheme.Hom.preimage_inf]
    exact (ha i).inf (ha j)
  let ob (i j' : I) : wittDualOver ((V i j').ι ≫ t) ⟶ A :=
    ((L i).res inf_le_left).diff j.hom ((L j').res inf_le_right)
  choose d hd using fun i j' : I => c.coordPoint_surjective (fiberOpenCoordinates t (V i j') (hb i j'))
    (ob i j') (OpenWittLift.diff_zero _ _ _)
  have hco (i j' k' : I) (W : Y.Opens)
      (hi : W ≤ U i) (hj : W ≤ U j') (hk : W ≤ U k')
      (hW : IsAffineOpen (fiberOpens t W)) (z : c.D) :
      sectionRes Z (f.preimage_mono (le_inf hi hj)) ((d i j').toFun z) +
        sectionRes Z (f.preimage_mono (le_inf hj hk)) ((d j' k').toFun z) =
      sectionRes Z (f.preimage_mono (le_inf hi hk)) ((d i k').toFun z) := by
    let v := fiberOpenCoordinates t W hW
    have hmap (a b : I) (h₁ : W ≤ U a) (h₂ : W ≤ U b) :
        c.coordPoint v ((d a b).map _ (fiberOpenBase_res t (le_inf h₁ h₂))) =
          ((L a).res h₁).diff j.hom ((L b).res h₂) := by
      let h : W ≤ V a b := le_inf h₁ h₂
      have hf : Y.homOfLE h ≫ ((V a b).ι ≫ t) = W.ι ≫ t := by
        rw [← Category.assoc, Scheme.homOfLE_ι]
      rw [← c.coordPoint_map (Y.homOfLE h) hf _ _ _
          (fiberOpenBase_res t h) (fiberOpenCoordinates_natural t (hb a b) hW h) (d a b), hd]
      simp only [ob, OpenWittLift.diff_res, OpenWittLift.res_res]
    let x := (d i j').map _ (fiberOpenBase_res t (le_inf hi hj))
    let y := (d j' k').map _ (fiberOpenBase_res t (le_inf hj hk))
    let w := (d i k').map _ (fiberOpenBase_res t (le_inf hi hk))
    let xy : TangentCoefficients c.a c.e (fiberOpenBase t W) :=
      ⟨fun q => x.toFun q + y.toFun q, by intros; simp only [x.map_add', y.map_add']; abel,
        by intros; simp only [x.map_mul', y.map_mul', mul_add]; abel,
        by intro; simp [x.map_base', y.map_base']⟩
    have e : xy = w := c.coordPoint_injective v (by
      rw [← c.coordPoint_add v x y xy (fun _ => rfl)]
      exact (congrArg₂ (· * ·) (hmap i j' hi hj) (hmap j' k' hj hk)).trans
        ((OpenWittLift.diff_add _ _ _ _).trans (hmap i k' hi hk).symm))
    exact congrArg (fun v => v.toFun z) e
  have hsolve (z : c.D) :
      ∃ b : ∀ i, Γ(Z, fiberOpens t (U i)), ∀ i j',
        sectionRes Z (f.preimage_mono (inf_le_right : V i j' ≤ U j')) (b j') -
        sectionRes Z (f.preimage_mono (inf_le_left : V i j' ≤ U i)) (b i) =
          (d i j').toFun z := by
    apply affine_principal_cocycle_exact_on Z q hspan (fun i => fiberOpens t (U i)) hq
    intro i j' k'
    exact hco i j' k' ((U j' ⊓ U k') ⊓ U i) inf_le_right
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
      ((hb j' k').inf (ha i)) z
  letI (W : Y.Opens) : Algebra k Γ(Z, fiberOpens t W) := (fiberOpenBase t W).hom.toAlgebra
  let res {W W' : Y.Opens} (h : W' ≤ W) :
      Γ(Z, fiberOpens t W) →ₗ[k] Γ(Z, fiberOpens t W') :=
    (show Γ(Z, fiberOpens t W) →ₐ[k] Γ(Z, fiberOpens t W') from
      { toRingHom := sectionRes Z (f.preimage_mono h)
        commutes' := fun x => congrArg (fun m : CommRingCat.of k ⟶ _ => m x)
          (fiberOpenBase_res t h) }).toLinearMap
  let C := ∀ i : I, Γ(Z, fiberOpens t (U i))
  let B := ∀ ij : I × I, Γ(Z, fiberOpens t (V ij.1 ij.2))
  let delta : C →ₗ[k] B := LinearMap.pi fun ij =>
    (res (inf_le_right : V ij.1 ij.2 ≤ U ij.2)).comp (LinearMap.proj ij.2) -
    (res (inf_le_left : V ij.1 ij.2 ≤ U ij.1)).comp (LinearMap.proj ij.1)
  let D : TangentCoefficients c.a c.e (algebraCatMap k B) :=
    ⟨fun z ij => (d ij.1 ij.2).toFun z, fun x y => funext fun ij => (d ij.1 ij.2).map_add' x y,
      fun x y => funext fun ij => (d ij.1 ij.2).map_mul' x y,
      fun x => funext fun ij => (d ij.1 ij.2).map_base' x⟩
  have hD (z : c.D) : D.toFun z ∈ LinearMap.range delta := by
    obtain ⟨b, h⟩ := hsolve z
    exact ⟨b, funext fun ij => h ij.1 ij.2⟩
  obtain ⟨b, h⟩ := TangentCoefficients.linearLift delta D hD
  let c' (i : I) : TangentCoefficients c.a c.e (fiberOpenBase t (U i)) :=
    ⟨fun z => b.toFun z i,
      fun x y => congrFun (b.map_add' x y) i,
      fun x y => congrFun (b.map_mul' x y) i,
      fun x => congrFun (b.map_base' x) i⟩
  let vc (i : I) := fiberOpenCoordinates t (U i) (ha i)
  let ov (i j' : I) := fiberOpenCoordinates t (V i j') (hb i j')
  choose L' hL' using fun i => (L i).correct j (c.coordPoint (vc i) (c' i))
    (c.coordPoint_zero (vc i) (c' i))
  apply OpenWittLift.glue U hcover L'
  intro i j'
  let h₁ : V i j' ≤ U i := inf_le_left
  let h₂ : V i j' ≤ U j' := inf_le_right
  have e₁ : ((L' i).res h₁).diff j.hom ((L i).res h₁) =
      c.coordPoint (ov i j') ((c' i).map _ (fiberOpenBase_res t h₁)) := by
    rw [← OpenWittLift.diff_res, hL', c.coordPoint_map _ _ _ _ _ _
      (fiberOpenCoordinates_natural t _ _ h₁)]
  have e₂ : ((L' j').res h₂).diff j.hom ((L j').res h₂) =
      c.coordPoint (ov i j') ((c' j').map _ (fiberOpenBase_res t h₂)) := by
    rw [← OpenWittLift.diff_res, hL', c.coordPoint_map _ _ _ _ _ _
      (fiberOpenCoordinates_natural t _ _ h₂)]
  apply wittObstruction_corrected_eq j _ _ _ _ _ _ _ _
    (((L' i).res h₁).red.trans ((L i).res h₁).red.symm)
    (((L' j').res h₂).red.trans ((L j').res h₂).red.symm)
    (((L i).res h₁).red.trans ((L j').res h₂).red.symm)
  change ((L' i).res h₁).diff j.hom ((L i).res h₁) * ob i j' =
    ((L' j').res h₂).diff j.hom ((L j').res h₂)
  rw [e₁, e₂, ← hd]
  apply c.coordPoint_add
  intro z
  have hz := congrFun (h z) (i, j')
  change _ - _ = (d i j').toFun z at hz
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hz).symm

end OMA


namespace OMA

theorem appTop_desc_of_effectiveEpi {Y U P : Scheme.{u}} (a : U ⟶ Y) [EffectiveEpi a]
    (f g : P ⟶ U) (h : IsPullback f g a a) (x : Γ(U, ⊤))
    (hx : f.appTop x = g.appTop x) :
    ∃ z : Γ(Y, ⊤), a.appTop z = x := by
  let M := CommRingCat.of (Polynomial (ULift.{u} ℤ))
  let i : ULift.{u} ℤ →+* Γ(U, ⊤) := (Int.castRingHom _).comp ULift.ringEquiv.toRingHom
  let E : M ⟶ Γ(U, ⊤) := CommRingCat.ofHom (Polynomial.eval₂RingHom i x)
  let l := U.toSpecΓ ≫ Spec.map E
  have H : f ≫ l = g ≫ l := by
    simp only [l, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro n
      change f.appTop (Polynomial.eval₂ i x (Polynomial.C n)) =
        g.appTop (Polynomial.eval₂ i x (Polynomial.C n))
      rw [Polynomial.eval₂_C]
      change (Scheme.Hom.appTop f).hom (n.down : ℤ) = (Scheme.Hom.appTop g).hom (n.down : ℤ)
      simp
    · simpa [E, CommRingCat.comp_apply] using hx
  let eq {Z : Scheme.{u}} (m n : Z ⟶ U) (hm : m ≫ a = n ≫ a) : m ≫ l = n ≫ l := by
    simpa only [IsPullback.lift_fst_assoc, IsPullback.lift_snd_assoc] using
      congrArg (h.lift m n hm ≫ ·) H
  let L := EffectiveEpi.desc a l eq
  have hL : a ≫ L = l := EffectiveEpi.fac _ _ _
  refine ⟨((Scheme.ΓSpecIso M).inv ≫ L.appTop) Polynomial.X, ?_⟩
  have HH : (Scheme.ΓSpecIso M).inv ≫ l.appTop = E := by
    simp only [l, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc]
    rw [Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hL' := congrArg (fun q : U ⟶ Spec M => ((Scheme.ΓSpecIso M).inv ≫ q.appTop) Polynomial.X) hL
  rw [HH, Scheme.Hom.comp_appTop, ← Category.assoc] at hL'
  change _ = Polynomial.eval₂ i x Polynomial.X at hL'
  rw [Polynomial.eval₂_X] at hL'
  exact hL' 

end OMA


namespace OMA
variable {p : ℕ} [Fact p.Prime]
variable {k : Type u} [Field k] [CharP k p] [PerfectField k]

abbrev tensorInLeft (k B C : Type u) [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] : CommRingCat.of B ⟶ CommRingCat.of (B ⊗[k] C) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom

abbrev tensorInRight (k B C : Type u) [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] : CommRingCat.of C ⟶ CommRingCat.of (B ⊗[k] C) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom

theorem tensorInLeft_base (k B C : Type u) [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] :
    algebraCatMap k B ≫ tensorInLeft k B C = algebraCatMap k (B ⊗[k] C) := by
  ext x
  exact Algebra.TensorProduct.includeLeft.commutes x

noncomputable def overSpecTensor (k B C : Type u) [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] :
    overSpec (algebraCatMap k (B ⊗[k] C)) ≅
      overSpec (algebraCatMap k B) ⊗ overSpec (algebraCatMap k C) := by
  let h := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k B C)
  refine Over.isoMk h.isoPullback ?_
  change h.isoPullback.hom ≫ pullback.fst _ _ ≫ Spec.map (algebraCatMap k B) =
    Spec.map (algebraCatMap k (B ⊗[k] C))
  rw [IsPullback.isoPullback_hom_fst_assoc, ← Spec.map_comp, tensorInLeft_base]

theorem overSpecTensor_fst (k B C : Type u) [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] :
    ((overSpecTensor k B C).hom ≫ fst _ _).left = Spec.map (tensorInLeft k B C) :=
  IsPullback.isoPullback_hom_fst _

theorem overSpecTensor_snd (k B C : Type u) [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] :
    ((overSpecTensor k B C).hom ≫ snd _ _).left = Spec.map (tensorInRight k B C) :=
  IsPullback.isoPullback_hom_snd _

noncomputable abbrev fiberFunctor (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    [PerfectField k] :=
  Over.pullback (wittClosed p k)

noncomputable def fiberTensorCoordinates {Y Z : Over (wittSpec p k)}
    {B C : Type u} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (v : overSpec (algebraCatMap k B) ≅ wittSpecialOver Y.hom)
    (w : overSpec (algebraCatMap k C) ≅ wittSpecialOver Z.hom) :
    overSpec (algebraCatMap k (B ⊗[k] C)) ≅ wittSpecialOver (Y ⊗ Z).hom :=
  overSpecTensor k B C ≪≫ (v ⊗ᵢ w) ≪≫ asIso (Functor.LaxMonoidal.μ (fiberFunctor p k) Y Z)

theorem overSpecTensor_natural {k B C B' C' : Type u} [CommRing k]
    [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
    [Algebra k B] [Algebra k C] [Algebra k B'] [Algebra k C']
    (r : B' →ₐ[k] B) (s : C' →ₐ[k] C)
    (hr : algebraCatMap k B' ≫ CommRingCat.ofHom r.toRingHom = algebraCatMap k B)
    (hs : algebraCatMap k C' ≫ CommRingCat.ofHom s.toRingHom = algebraCatMap k C) :
    (overSpecTensor k B C).hom ≫
      (overSpecMap _ hr ⊗ₘ overSpecMap _ hs) =
    overSpecMap (CommRingCat.ofHom (Algebra.TensorProduct.map r s).toRingHom)
      (by ext x; exact (Algebra.TensorProduct.map r s).commutes x) ≫
      (overSpecTensor k B' C').hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, ← Category.assoc, Category.assoc (overSpecMap _ _)]
    have E := congrArg (fun m : CommRingCat.of B' ⟶ CommRingCat.of (B ⊗[k] C) => Spec.map m)
      (show CommRingCat.ofHom r.toRingHom ≫ tensorInLeft k B C =
        tensorInLeft k B' C' ≫ CommRingCat.ofHom (Algebra.TensorProduct.map r s).toRingHom by
        ext x
        simp [tensorInLeft, Algebra.TensorProduct.includeLeftRingHom])
    rw [Spec.map_comp, Spec.map_comp] at E
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, overSpecMap, Over.homMk_left]
    have h1 := overSpecTensor_fst k B C
    have h2 := overSpecTensor_fst k B' C'
    simp only [Over.comp_left] at h1 h2
    rw [h1, h2]
    exact E
  · rw [Category.assoc, tensorHom_snd, ← Category.assoc, Category.assoc (overSpecMap _ _)]
    have E := congrArg (fun m : CommRingCat.of C' ⟶ CommRingCat.of (B ⊗[k] C) => Spec.map m)
      (show CommRingCat.ofHom s.toRingHom ≫ tensorInRight k B C =
        tensorInRight k B' C' ≫ CommRingCat.ofHom (Algebra.TensorProduct.map r s).toRingHom by
        ext x
        simp [tensorInRight])
    rw [Spec.map_comp, Spec.map_comp] at E
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, overSpecMap, Over.homMk_left]
    have h1 := overSpecTensor_snd k B C
    have h2 := overSpecTensor_snd k B' C'
    simp only [Over.comp_left] at h1 h2
    rw [h1, h2]
    exact E

theorem fiberTensorCoordinates_natural {Y Z Y' Z' : Over (wittSpec p k)}
    {B C B' C' : Type u} [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
    [Algebra k B] [Algebra k C] [Algebra k B'] [Algebra k C']
    (v : overSpec (algebraCatMap k B) ≅ wittSpecialOver Y.hom)
    (w : overSpec (algebraCatMap k C) ≅ wittSpecialOver Z.hom)
    (v' : overSpec (algebraCatMap k B') ≅ wittSpecialOver Y'.hom)
    (w' : overSpec (algebraCatMap k C') ≅ wittSpecialOver Z'.hom)
    (f : Y ⟶ Y') (g : Z ⟶ Z') (r : B' →ₐ[k] B) (s : C' →ₐ[k] C)
    (hr : algebraCatMap k B' ≫ CommRingCat.ofHom r.toRingHom = algebraCatMap k B)
    (hs : algebraCatMap k C' ≫ CommRingCat.ofHom s.toRingHom = algebraCatMap k C)
    (hf : v.hom ≫ (fiberFunctor p k).map f = overSpecMap _ hr ≫ v'.hom)
    (hg : w.hom ≫ (fiberFunctor p k).map g = overSpecMap _ hs ≫ w'.hom) :
    (fiberTensorCoordinates v w).hom ≫ (fiberFunctor p k).map (f ⊗ₘ g) =
      overSpecMap (CommRingCat.ofHom (Algebra.TensorProduct.map r s).toRingHom)
        (by ext x; exact (Algebra.TensorProduct.map r s).commutes x) ≫
      (fiberTensorCoordinates v' w').hom := by
  simp only [fiberTensorCoordinates, Iso.trans_hom, asIso_hom, tensorIso_hom, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural, ← Category.assoc (v.hom ⊗ₘ w.hom), tensorHom_comp_tensorHom,
    hf, hg, ← tensorHom_comp_tensorHom]
  simpa only [Category.assoc] using
    congrArg (fun m => m ≫ (v'.hom ⊗ₘ w'.hom) ≫ Functor.LaxMonoidal.μ (fiberFunctor p k) Y' Z')
      (overSpecTensor_natural r s hr hs)

end OMA


namespace OMA

noncomputable def sectionAlgebra {k : Type u} [Field k] {Y : Scheme.{u}}
    (t : Y ⟶ Spec (.of k)) : Algebra k Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom.toAlgebra

noncomputable def sectionAlgHom {k : Type u} [Field k] {Y U : Scheme.{u}}
    {t : Y ⟶ Spec (.of k)} {s : U ⟶ Spec (.of k)}
    (f : U ⟶ Y) (hf : f ≫ t = s) :
    letI := sectionAlgebra t
    letI := sectionAlgebra s
    Γ(Y, ⊤) →ₐ[k] Γ(U, ⊤) := by
  letI := sectionAlgebra t
  letI := sectionAlgebra s
  refine (show Γ(Y, ⊤) →ₐ[k] Γ(U, ⊤) from
    { toRingHom := f.appTop.hom, commutes' := ?_ })
  intro x
  change f.appTop.hom (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom x) =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom x
  rw [← hf, Scheme.Hom.comp_appTop, ← Category.assoc]

  rfl

end OMA


namespace OMA

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k]

theorem algCat_comm {K B C : Type u} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (m : B →ₐ[K] C) :
    algebraCatMap K B ≫ CommRingCat.ofHom m.toRingHom = algebraCatMap K C :=
  CommRingCat.hom_ext (RingHom.ext m.commutes)

noncomputable abbrev overAlgMap {K B C : Type u} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (m : B →ₐ[K] C) :
    overSpec (algebraCatMap K C) ⟶ overSpec (algebraCatMap K B) :=
  overSpecMap _ (algCat_comm m)

noncomputable abbrev TangentCoefficients.mapAlg {K B C : Type u}
    [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    {D : CommRingCat.{u}} {f : CommRingCat.of K ⟶ D} {e : D ⟶ CommRingCat.of K}
    (x : TangentCoefficients f e (algebraCatMap K B)) (m : B →ₐ[K] C) :
    TangentCoefficients f e (algebraCatMap K C) :=
  x.map _ (algCat_comm m)

theorem fiberFunctor_map_eq {X Y : Over (wittSpec p k)} (f : X ⟶ Y) :
    (fiberFunctor p k).map f = wittSpecialOverMap f.left (Over.w f) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;> simp [fiberFunctor, wittSpecialOverMap, map_fiber_fst, map_fiber_snd, pullback.lift_fst, pullback.lift_snd]

noncomputable def sectionCoordinates {K : Type u} [Field K]
    {Y : Scheme.{u}} [IsAffine Y] (t : Y ⟶ Spec (.of K)) :
    letI := sectionAlgebra t
    overSpec (algebraCatMap K Γ(Y, ⊤)) ≅ Over.mk t := by
  letI := sectionAlgebra t
  refine Over.isoMk Y.isoSpec.symm ?_
  apply (Iso.inv_comp_eq Y.isoSpec).2
  change t = Y.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ t.appTop)
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

theorem sectionCoordinates_natural {K : Type u} [Field K]
    {Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
    {t : Y ⟶ Spec (.of K)} {s : Z ⟶ Spec (.of K)} (f : Y ⟶ Z) (h : f ≫ s = t) :
    letI := sectionAlgebra t
    letI := sectionAlgebra s
    (sectionCoordinates t).hom ≫ Over.homMk (V := Over.mk s) (U := Over.mk t) f h =
      overAlgMap (sectionAlgHom f h) ≫ (sectionCoordinates s).hom := by
  apply Over.OverMorphism.ext
  change Y.isoSpec.inv ≫ f = Spec.map f.appTop ≫ Z.isoSpec.inv
  apply (cancel_mono Z.isoSpec.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (Iso.inv_comp_eq Y.isoSpec).2
  exact Scheme.toSpecΓ_naturality f

theorem overSpecTensor_lift {K B C E : Type u} [Field K]
    [CommRing B] [CommRing C] [CommRing E]
    [Algebra K B] [Algebra K C] [Algebra K E] (r : B →ₐ[K] E) (s : C →ₐ[K] E) :
    overAlgMap (Algebra.TensorProduct.productMap r s) ≫ (overSpecTensor K B C).hom =
      lift (overAlgMap r) (overAlgMap s) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    apply Over.OverMorphism.ext
    rw [Over.comp_left, overSpecTensor_fst]
    change Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap r s).toRingHom) ≫
      Spec.map (tensorInLeft K B C) = Spec.map (CommRingCat.ofHom r.toRingHom)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    simp [tensorInLeft, Algebra.TensorProduct.includeLeftRingHom]
  · rw [Category.assoc, lift_snd]
    apply Over.OverMorphism.ext
    rw [Over.comp_left, overSpecTensor_snd]
    change Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap r s).toRingHom) ≫
      Spec.map (tensorInRight K B C) = Spec.map (CommRingCat.ofHom s.toRingHom)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    simp [tensorInRight]

theorem fiberTensorCoordinates_lift {Y Z W : Over (wittSpec p k)}
    {B C E : Type u} [CommRing B] [CommRing C] [CommRing E]
    [Algebra k B] [Algebra k C] [Algebra k E]
    (v : overSpec (algebraCatMap k B) ≅ wittSpecialOver Y.hom)
    (w : overSpec (algebraCatMap k C) ≅ wittSpecialOver Z.hom)
    (e : overSpec (algebraCatMap k E) ≅ wittSpecialOver W.hom)
    (f : W ⟶ Y) (g : W ⟶ Z) (r : B →ₐ[k] E) (s : C →ₐ[k] E)
    (hf : e.hom ≫ (fiberFunctor p k).map f = overAlgMap r ≫ v.hom)
    (hg : e.hom ≫ (fiberFunctor p k).map g = overAlgMap s ≫ w.hom) :
    e.hom ≫ (fiberFunctor p k).map (lift f g) =
      overAlgMap (Algebra.TensorProduct.productMap r s) ≫ (fiberTensorCoordinates v w).hom := by
  rw [← Functor.Monoidal.lift_μ, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
  simp only [fiberTensorCoordinates, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [← Category.assoc (overAlgMap _), overSpecTensor_lift, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · change lift (e.hom ≫ (fiberFunctor p k).map f) (e.hom ≫ (fiberFunctor p k).map g) ≫
      fst _ _ = (lift (overAlgMap r) (overAlgMap s) ≫ (v.hom ⊗ₘ w.hom)) ≫
      fst (wittSpecialOver Y.hom) (wittSpecialOver Z.hom)
    rw [lift_fst, Category.assoc, tensorHom_fst, lift_fst_assoc]
    exact hf
  · change lift (e.hom ≫ (fiberFunctor p k).map f) (e.hom ≫ (fiberFunctor p k).map g) ≫
      snd _ _ = (lift (overAlgMap r) (overAlgMap s) ≫ (v.hom ⊗ₘ w.hom)) ≫
      snd (wittSpecialOver Y.hom) (wittSpecialOver Z.hom)
    rw [lift_snd, Category.assoc, tensorHom_snd, lift_snd_assoc]
    exact hg

section Difference

variable {S X Y Z : Over (wittSpec p k)}
variable {A : Over (Spec (.of k))} [GrpObj A] [X.left.IsSeparated]
variable [Flat Y.hom] [IsSeparated Y.hom] [Flat Z.hom] [IsSeparated Z.hom]

theorem wittRed_of_map_eq {g h : Y ⟶ X}
    (r : (fiberFunctor p k).map g = (fiberFunctor p k).map h) :
    pullback.fst Y.hom (wittClosed p k) ≫ g.left =
      pullback.fst Y.hom (wittClosed p k) ≫ h.left := by
  rw [fiberFunctor_map_eq, fiberFunctor_map_eq] at r
  simpa only [wittSpecialOverMap, Over.homMk_left, map_fiber_fst] using
    congrArg (fun m => Over.Hom.left m ≫ pullback.fst X.hom (wittClosed p k)) r

noncomputable abbrev liftDiff (j : (fiberFunctor p k).obj X ≅ A) (g h : Y ⟶ X)
    (r : (fiberFunctor p k).map g = (fiberFunctor p k).map h) :
    wittDualOver Y.hom ⟶ A :=
  wittObstruction j.hom g.left h.left (Over.w g) (Over.w h) (wittRed_of_map_eq r)

theorem liftDiff_zero (j : (fiberFunctor p k).obj X ≅ A) (g h : Y ⟶ X) (r) :
    wittDualOverZero Y.hom ≫ liftDiff j g h r = 1 :=
  wittObstruction_zero _ _ _ _ _ _

theorem liftDiff_eq (j : (fiberFunctor p k).obj X ≅ A) (g h : Y ⟶ X) (r) :
    liftDiff j g h r = 1 ↔ g = h := by
  rw [wittObstruction_eq]
  exact ⟨Over.OverMorphism.ext, congrArg Over.Hom.left⟩

theorem liftDiff_add (j : (fiberFunctor p k).obj X ≅ A) (g h l : Y ⟶ X) (r₁ r₂) :
    liftDiff j g h r₁ * liftDiff j h l r₂ = liftDiff j g l (r₁.trans r₂) :=
  wittObstruction_add _ _ _ _ _ _ _ _ _

theorem liftDiff_map (j : (fiberFunctor p k).obj X ≅ A) (f : Z ⟶ Y) (g h : Y ⟶ X) (r) :
    wittDualOverMap f.left (Over.w f) ≫ liftDiff j g h r =
      liftDiff j (f ≫ g) (f ≫ h) (by simp only [Functor.map_comp, r]) :=
  wittObstruction_precomp _ _ _ _ _ _ _ _

theorem liftDiff_correct (j : (fiberFunctor p k).obj X ≅ A) (l : Y ⟶ X)
    (t : wittDualOver Y.hom ⟶ A) (ht : wittDualOverZero Y.hom ≫ t = 1) :
    ∃ (l' : Y ⟶ X) (r : (fiberFunctor p k).map l' = (fiberFunctor p k).map l),
      liftDiff j l' l r = t := by
  obtain ⟨g, hg, hr, he⟩ := wittObstruction_correct j l.left (Over.w l) t ht
  let l' : Y ⟶ X := Over.homMk g hg
  refine ⟨l', ?_, he⟩
  rw [fiberFunctor_map_eq, fiberFunctor_map_eq]
  exact wittSpecialOverMap_eq _ _ hr

theorem liftDiff_corrected (j : (fiberFunctor p k).obj X ≅ A)
    (g₁ g₂ l₁ l₂ : Y ⟶ X) (r₁ r₂ r₁₂)
    (h : liftDiff j g₁ l₁ r₁ * liftDiff j l₁ l₂ r₁₂ = liftDiff j g₂ l₂ r₂) :
    g₁ = g₂ :=
  Over.OverMorphism.ext (wittObstruction_corrected_eq j _ _ _ _ _ _ _ _ _ _ _ h)

theorem liftDiff_coord (j : (fiberFunctor p k).obj X ≅ A) (c : IdentityAffineChart A)
    {B C : Type u} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (v : overSpec (algebraCatMap k B) ≅ wittSpecialOver Y.hom)
    (w : overSpec (algebraCatMap k C) ≅ wittSpecialOver Z.hom) (m : B →ₐ[k] C)
    (f : Z ⟶ Y) (hf : w.hom ≫ (fiberFunctor p k).map f = overAlgMap m ≫ v.hom)
    (g h : Y ⟶ X) (r) (x : TangentCoefficients c.a c.e (algebraCatMap k B))
    (hx : c.coordPoint v x = liftDiff j g h r) :
    c.coordPoint w (x.mapAlg m) =
      liftDiff j (f ≫ g) (f ≫ h) (by simp only [Functor.map_comp, r]) := by
  rw [fiberFunctor_map_eq] at hf
  rw [← c.coordPoint_map f.left (Over.w f) w v _ (algCat_comm m) hf, hx, liftDiff_map]

end Difference

end OMA


namespace OMA

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k]

local instance wittProductFlat (U V : Over (wittSpec p k)) [Flat U.hom] [Flat V.hom] :
    Flat (U ⊗ V).hom :=
  inferInstanceAs (Flat (pullback.fst U.hom V.hom ≫ U.hom))

local instance wittProductSeparated (U V : Over (wittSpec p k))
    [IsSeparated U.hom] [IsSeparated V.hom] : IsSeparated (U ⊗ V).hom :=
  inferInstanceAs (IsSeparated (pullback.fst U.hom V.hom ≫ U.hom))

theorem liftDiff_congr {X Y : Over (wittSpec p k)}
    {A : Over (Spec (.of k))} [GrpObj A] [X.left.IsSeparated]
    [Flat Y.hom] [IsSeparated Y.hom] (j : (fiberFunctor p k).obj X ≅ A)
    {g h g' h' : Y ⟶ X} (eg : g = g') (eh : h = h') (r r') :
    liftDiff j g h r = liftDiff j g' h' r' := by
  subst g'
  subst h'
  rfl

def TangentCoefficients.add {K B D : CommRingCat.{u}} {a : K ⟶ D} {e : D ⟶ K}
    {b : K ⟶ B} (x y : TangentCoefficients a e b) : TangentCoefficients a e b :=
  ⟨fun q => x.toFun q + y.toFun q,
    fun v w => by simp only [x.map_add', y.map_add']; abel,
    fun v w => by simp only [x.map_mul', y.map_mul', mul_add]; abel,
    fun v => by simp only [x.map_base', y.map_base', add_zero]⟩

theorem coords_sum_eq {A : Over (Spec (.of k))} [GrpObj A] (c : IdentityAffineChart A)
    {Y : Over (wittSpec p k)} {B : CommRingCat.{u}} {b : CommRingCat.of k ⟶ B}
    (v : overSpec b ≅ wittSpecialOver Y.hom)
    (x y z w : TangentCoefficients c.a c.e b)
    (h : c.coordPoint v x * c.coordPoint v y = c.coordPoint v z * c.coordPoint v w)
    (t : c.D) : x.toFun t + y.toFun t = z.toFun t + w.toFun t := by
  have E := c.coordPoint_injective v
    ((c.coordPoint_add v x y (x.add y) (fun _ => rfl)).symm.trans
      (h.trans (c.coordPoint_add v z w (z.add w) (fun _ => rfl))))
  exact congrArg (fun m => m.toFun t) E

theorem overAlgMap_id (K B : Type u) [CommRing K] [CommRing B] [Algebra K B] :
    overAlgMap (AlgHom.id K B) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  exact Spec.map_id _

theorem fiberTensorCoordinates_map {Y Z Y' Z' : Over (wittSpec p k)}
    {B C B' C' : Type u} [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
    [Algebra k B] [Algebra k C] [Algebra k B'] [Algebra k C']
    (v : overSpec (algebraCatMap k B) ≅ wittSpecialOver Y.hom)
    (w : overSpec (algebraCatMap k C) ≅ wittSpecialOver Z.hom)
    (v' : overSpec (algebraCatMap k B') ≅ wittSpecialOver Y'.hom)
    (w' : overSpec (algebraCatMap k C') ≅ wittSpecialOver Z'.hom)
    (f : Y ⟶ Y') (g : Z ⟶ Z') (r : B' →ₐ[k] B) (s : C' →ₐ[k] C)
    (hf : v.hom ≫ (fiberFunctor p k).map f = overAlgMap r ≫ v'.hom)
    (hg : w.hom ≫ (fiberFunctor p k).map g = overAlgMap s ≫ w'.hom) :
    (fiberTensorCoordinates v w).hom ≫ (fiberFunctor p k).map (f ⊗ₘ g) =
      overAlgMap (Algebra.TensorProduct.map r s) ≫ (fiberTensorCoordinates v' w').hom :=
  fiberTensorCoordinates_natural v w v' w' f g r s (algCat_comm r) (algCat_comm s) hf hg

theorem map_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {W Y X : C} (f : W ⟶ Y) {g h : Y ⟶ X} (e : F.map g = F.map h) :
    F.map (f ≫ g) = F.map (f ≫ h) := by simp only [Functor.map_comp, e]

theorem liftDiff_triangle {X Y : Over (wittSpec p k)}
    {A : Over (Spec (.of k))} [GrpObj A] [X.left.IsSeparated]
    [Flat Y.hom] [IsSeparated Y.hom] (j : (fiberFunctor p k).obj X ≅ A)
    (g h v w : Y ⟶ X) (r₁ r₂ r₃ r₄) :
    liftDiff j g h r₁ * liftDiff j h w r₂ = liftDiff j g v r₃ * liftDiff j v w r₄ :=
  (liftDiff_add j g h w r₁ r₂).trans (liftDiff_add j g v w r₃ r₄).symm

theorem liftDiff_comparison {X Y : Over (wittSpec p k)}
    {A : Over (Spec (.of k))} [GrpObj A] [X.left.IsSeparated]
    [Flat Y.hom] [IsSeparated Y.hom] (j : (fiberFunctor p k).obj X ≅ A)
    (g h v w : Y ⟶ X) (r₁ r₂ r₃) (e : v = w) :
    liftDiff j g h r₁ * liftDiff j h w r₂ = liftDiff j g v r₃ := by
  subst w
  exact liftDiff_add j g h v r₁ r₂

theorem over_lift_tensor {S : Scheme.{u}} {P Q U V : Over S}
    (x : P ⟶ U) (y : Q ⟶ V) :
    x ⊗ₘ y = lift (fst P Q ≫ x) (snd P Q ≫ y) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp only [tensorHom_fst, tensorHom_snd,
    lift_fst, lift_snd]

theorem tensor_map_sub_left {K M N P Q : Type u} [CommRing K]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module K M] [Module K N] [Module K P] [Module K Q]
    (f f' : M →ₗ[K] P) (g : N →ₗ[K] Q) :
    TensorProduct.map (f - f') g = TensorProduct.map f g - TensorProduct.map f' g :=
  eq_sub_iff_add_eq.mpr (by rw [← TensorProduct.map_add_left, sub_add_cancel])

theorem tensor_map_sub_right {K M N P Q : Type u} [CommRing K]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module K M] [Module K N] [Module K P] [Module K Q]
    (f : M →ₗ[K] P) (g g' : N →ₗ[K] Q) :
    TensorProduct.map f (g - g') = TensorProduct.map f g - TensorProduct.map f g' :=
  eq_sub_iff_add_eq.mpr (by rw [← TensorProduct.map_add_right, sub_add_cancel])

set_option maxHeartbeats 1300000 in
theorem product_lift_correction {X U P : Over (wittSpec p k)}
    {A : Over (Spec (.of k))} [GrpObj A] [X.left.IsSeparated]
    [Flat U.hom] [IsSeparated U.hom] [Flat P.hom] [IsSeparated P.hom]
    (j : (fiberFunctor p k).obj X ≅ A)
    (r s : P ⟶ U) (b : 𝟙_ _ ⟶ U)
    {B C : Type u} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (R S : B →ₐ[k] C) (e : B →ₐ[k] k)
    (v : overSpec (algebraCatMap k B) ≅ wittSpecialOver U.hom)
    (w : overSpec (algebraCatMap k C) ≅ wittSpecialOver P.hom)
    (hr : w.hom ≫ (fiberFunctor p k).map r = overAlgMap R ≫ v.hom)
    (hs : w.hom ≫ (fiberFunctor p k).map s = overAlgMap S ≫ v.hom)
    (he : w.hom ≫ (fiberFunctor p k).map (toUnit P ≫ b) =
      overAlgMap ((Algebra.ofId k C).comp e) ≫ v.hom)
    (hk : LinearMap.ker (R.toLinearMap - S.toLinearMap) =
      LinearMap.range (Algebra.linearMap k B))
    (l : U ⊗ U ⟶ X) (L M : U ⟶ X)
    (hH : (fiberFunctor p k).map ((r ⊗ₘ 𝟙 U) ≫ l) =
      (fiberFunctor p k).map ((s ⊗ₘ 𝟙 U) ≫ l))
    (hV : (fiberFunctor p k).map ((𝟙 U ⊗ₘ r) ≫ l) =
      (fiberFunctor p k).map ((𝟙 U ⊗ₘ s) ≫ l))
    (hA : (fiberFunctor p k).map (lift (𝟙 U) (toUnit U ≫ b) ≫ l) =
      (fiberFunctor p k).map L)
    (hD : (fiberFunctor p k).map (lift (𝟙 U) (𝟙 U) ≫ l) =
      (fiberFunctor p k).map M)
    (hL : r ≫ L = s ≫ L) (hM : r ≫ M = s ≫ M) :
    ∃ l' : U ⊗ U ⟶ X, (fiberFunctor p k).map l' = (fiberFunctor p k).map l ∧
      (r ⊗ₘ 𝟙 U) ≫ l' = (s ⊗ₘ 𝟙 U) ≫ l' ∧
      (𝟙 U ⊗ₘ r) ≫ l' = (𝟙 U ⊗ₘ s) ≫ l' := by
  classical
  let F := fiberFunctor p k
  let v₀ := fiberTensorCoordinates v v
  let vH := fiberTensorCoordinates w v
  let vV := fiberTensorCoordinates v w
  let v₂ := fiberTensorCoordinates w w
  let H₁ := r ⊗ₘ 𝟙 U
  let H₂ := s ⊗ₘ 𝟙 U
  let V₁ := 𝟙 U ⊗ₘ r
  let V₂ := 𝟙 U ⊗ₘ s
  obtain ⟨c⟩ := IdentityAffineChart.exists_chart A
  obtain ⟨x, hx⟩ := c.coordPoint_surjective vH (liftDiff j (H₁ ≫ l) (H₂ ≫ l) hH)
    (liftDiff_zero j _ _ _)
  obtain ⟨y, hy⟩ := c.coordPoint_surjective vV (liftDiff j (V₁ ≫ l) (V₂ ≫ l) hV)
    (liftDiff_zero j _ _ _)
  have hv : v.hom ≫ F.map (𝟙 U) = overAlgMap (AlgHom.id k B) ≫ v.hom := by
    exact (congrArg (v.hom ≫ ·) (F.map_id U)).trans
      ((Category.comp_id v.hom).trans ((Category.id_comp v.hom).symm.trans
        (congrArg (· ≫ v.hom) (overAlgMap_id k B).symm)))
  have hw : w.hom ≫ F.map (𝟙 P) = overAlgMap (AlgHom.id k C) ≫ w.hom := by
    exact (congrArg (w.hom ≫ ·) (F.map_id P)).trans
      ((Category.comp_id w.hom).trans ((Category.id_comp w.hom).symm.trans
        (congrArg (· ≫ w.hom) (overAlgMap_id k C).symm)))
  have hxy (z : c.D) :
      TensorProduct.map LinearMap.id (R.toLinearMap - S.toLinearMap) (x.toFun z) =
        TensorProduct.map (R.toLinearMap - S.toLinearMap) LinearMap.id (y.toFun z) := by
    have x₁ := liftDiff_coord j c vH v₂ (Algebra.TensorProduct.map (AlgHom.id k C) R)
      (𝟙 P ⊗ₘ r) (fiberTensorCoordinates_map w w w v _ _ _ _ hw hr) _ _ hH x hx
    have x₂ := liftDiff_coord j c vH v₂ (Algebra.TensorProduct.map (AlgHom.id k C) S)
      (𝟙 P ⊗ₘ s) (fiberTensorCoordinates_map w w w v _ _ _ _ hw hs) _ _ hH x hx
    have y₁ := liftDiff_coord j c vV v₂ (Algebra.TensorProduct.map R (AlgHom.id k C))
      (r ⊗ₘ 𝟙 P) (fiberTensorCoordinates_map w w v w _ _ _ _ hr hw) _ _ hV y hy
    have y₂ := liftDiff_coord j c vV v₂ (Algebra.TensorProduct.map S (AlgHom.id k C))
      (s ⊗ₘ 𝟙 P) (fiberTensorCoordinates_map w w v w _ _ _ _ hs hw) _ _ hV y hy
    have hcomm :
        c.coordPoint v₂ (x.mapAlg (Algebra.TensorProduct.map (AlgHom.id k C) R)) *
          c.coordPoint v₂ (y.mapAlg (Algebra.TensorProduct.map S (AlgHom.id k C))) =
        c.coordPoint v₂ (y.mapAlg (Algebra.TensorProduct.map R (AlgHom.id k C))) *
          c.coordPoint v₂ (x.mapAlg (Algebra.TensorProduct.map (AlgHom.id k C) S)) := by
      rw [x₁, y₂, y₁, x₂]
      let T (a b : P ⟶ U) : P ⊗ P ⟶ X := (a ⊗ₘ b) ≫ l
      have E (a b : P ⟶ U) : (𝟙 P ⊗ₘ b) ≫ ((a ⊗ₘ 𝟙 U) ≫ l) = T a b := by
        simp only [T, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      have G (a b : P ⟶ U) : (a ⊗ₘ 𝟙 P) ≫ ((𝟙 U ⊗ₘ b) ≫ l) = T a b := by
        simp only [T, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      have a₁ := map_comp_eq F (𝟙 P ⊗ₘ r) hH
      have a₂ := map_comp_eq F (𝟙 P ⊗ₘ s) hH
      have b₁ := map_comp_eq F (r ⊗ₘ 𝟙 P) hV
      have b₂ := map_comp_eq F (s ⊗ₘ 𝟙 P) hV
      have A₁ := (congrArg F.map (E r r)).symm.trans (a₁.trans (congrArg F.map (E s r)))
      have A₂ := (congrArg F.map (E r s)).symm.trans (a₂.trans (congrArg F.map (E s s)))
      have B₁ := (congrArg F.map (G r r)).symm.trans (b₁.trans (congrArg F.map (G r s)))
      have B₂ := (congrArg F.map (G s r)).symm.trans (b₂.trans (congrArg F.map (G s s)))
      exact (congrArg₂ (· * ·) (liftDiff_congr j (E r r) (E s r) a₁ A₁)
          (liftDiff_congr j (G s r) (G s s) b₂ B₂)).trans
        ((liftDiff_triangle j (T r r) (T s r) (T r s) (T s s) A₁ B₂ B₁ A₂).trans
          (congrArg₂ (· * ·) (liftDiff_congr j (G r r) (G r s) b₁ B₁)
            (liftDiff_congr j (E r s) (E s s) a₂ A₂)).symm)
    have h := coords_sum_eq c v₂ _ _ _ _ hcomm z
    have h' : (Algebra.TensorProduct.map (AlgHom.id k C) R) (x.toFun z) +
          (Algebra.TensorProduct.map S (AlgHom.id k C)) (y.toFun z) =
        (Algebra.TensorProduct.map R (AlgHom.id k C)) (y.toFun z) +
          (Algebra.TensorProduct.map (AlgHom.id k C) S) (x.toFun z) := h
    simp only [tensor_map_sub_left, tensor_map_sub_right, LinearMap.sub_apply]
    change _ - _ = _ - _
    exact (sub_eq_sub_iff_add_eq_add).2 h'
  let ax := lift (𝟙 U) (toUnit U ≫ b)
  let axP := lift (𝟙 P) (toUnit P ≫ b)
  let dg := lift (𝟙 U) (𝟙 U)
  let gA := ax ≫ l
  let gD := dg ≫ l
  obtain ⟨a, ha⟩ := c.coordPoint_surjective v (liftDiff j gA L hA) (liftDiff_zero j _ _ _)
  obtain ⟨d, hd⟩ := c.coordPoint_surjective v (liftDiff j gD M hD) (liftDiff_zero j _ _ _)
  have ha₁ := liftDiff_coord j c v w R r hr gA L hA a ha
  have ha₂ := liftDiff_coord j c v w S s hs gA L hA a ha
  have hd₁ := liftDiff_coord j c v w R r hr gD M hD d hd
  have hd₂ := liftDiff_coord j c v w S s hs gD M hD d hd
  let E := Algebra.TensorProduct.productMap (AlgHom.id k C) ((Algebra.ofId k C).comp e)
  have hAxis (z : c.D) : ∃ u : B,
      ((TensorProduct.rid k C).toLinearMap.comp
        (TensorProduct.map LinearMap.id e.toLinearMap)) (x.toFun z) =
      (R.toLinearMap - S.toLinearMap) u := by
    have hxA := liftDiff_coord j c vH w E axP
      (fiberTensorCoordinates_lift w v w _ _ _ _ hw he) _ _ hH x hx
    have er : axP ≫ (H₁ ≫ l) = r ≫ gA := by
      simp only [axP, H₁, gA, ax, ← Category.assoc, lift_map, comp_lift,
        Category.id_comp, Category.comp_id, comp_toUnit]
    have es : axP ≫ (H₂ ≫ l) = s ≫ gA := by
      simp only [axP, H₂, gA, ax, ← Category.assoc, lift_map, comp_lift,
        Category.id_comp, Category.comp_id, comp_toUnit]
    have h : c.coordPoint w (x.mapAlg E) * c.coordPoint w (a.mapAlg S) =
        c.coordPoint w (a.mapAlg R) := by
      rw [hxA, ha₁, ha₂]
      have hrel : F.map (r ≫ gA) = F.map (s ≫ gA) := by
        exact (congrArg F.map er).symm.trans ((map_comp_eq F axP hH).trans (congrArg F.map es))
      refine (congrArg₂ (· * ·) (liftDiff_congr j er es (map_comp_eq F axP hH) hrel) rfl).trans ?_
      exact liftDiff_comparison j (r ≫ gA) (s ≫ gA) (r ≫ L) (s ≫ L) _ _ _ hL
    have H' : E (x.toFun z) + S (a.toFun z) = R (a.toFun z) := by
      have hcoef := c.coordPoint_injective w
        ((c.coordPoint_add w (x.mapAlg E) (a.mapAlg S) ((x.mapAlg E).add (a.mapAlg S))
          (fun _ => rfl)).symm.trans h)
      exact congrArg (fun m => m.toFun z) hcoef
    have hE (t : C ⊗[k] B) : E t = ((TensorProduct.rid k C).toLinearMap.comp
        (TensorProduct.map LinearMap.id e.toLinearMap)) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [E, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply,
          AlgHom.comp_apply, Algebra.ofId_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
          TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
      | add t t' ht ht' => simp only [map_add, ht, ht']
    exact ⟨a.toFun z, by rw [← hE]; exact eq_sub_iff_add_eq.mpr H'⟩
  have hDiag (z : c.D) : ∃ u : B,
      Algebra.TensorProduct.productMap (AlgHom.id k C) S (x.toFun z) +
        Algebra.TensorProduct.productMap R (AlgHom.id k C) (y.toFun z) =
      (R.toLinearMap - S.toLinearMap) u := by
    let E₁ := Algebra.TensorProduct.productMap (AlgHom.id k C) S
    let E₂ := Algebra.TensorProduct.productMap R (AlgHom.id k C)
    have hxD := liftDiff_coord j c vH w E₁ (lift (𝟙 P) s)
      (fiberTensorCoordinates_lift w v w _ _ _ _ hw hs) _ _ hH x hx
    have hyD := liftDiff_coord j c vV w E₂ (lift r (𝟙 P))
      (fiberTensorCoordinates_lift v w w _ _ _ _ hr hw) _ _ hV y hy
    have eq₁ : lift (𝟙 P) s ≫ (H₁ ≫ l) = lift r s ≫ l := by
      simp only [H₁, ← Category.assoc, lift_map, Category.id_comp, Category.comp_id]
    have eq₂ : lift (𝟙 P) s ≫ (H₂ ≫ l) = s ≫ gD := by
      simp only [H₂, gD, dg, ← Category.assoc, lift_map, comp_lift,
        Category.id_comp, Category.comp_id]
    have eq₃ : lift r (𝟙 P) ≫ (V₁ ≫ l) = r ≫ gD := by
      simp only [V₁, gD, dg, ← Category.assoc, lift_map, comp_lift,
        Category.id_comp, Category.comp_id]
    have eq₄ : lift r (𝟙 P) ≫ (V₂ ≫ l) = lift r s ≫ l := by
      simp only [V₂, ← Category.assoc, lift_map, Category.id_comp, Category.comp_id]
    have h : (c.coordPoint w (y.mapAlg E₂) * c.coordPoint w (x.mapAlg E₁)) *
          c.coordPoint w (d.mapAlg S) = c.coordPoint w (d.mapAlg R) := by
      rw [hxD, hyD, hd₁, hd₂]
      have eV := map_comp_eq F (lift r (𝟙 P)) hV
      have eH := map_comp_eq F (lift (𝟙 P) s) hH
      have eV' : F.map (r ≫ gD) = F.map (lift r s ≫ l) := 
        (congrArg F.map eq₃).symm.trans (eV.trans (congrArg F.map eq₄))
      have eH' : F.map (lift r s ≫ l) = F.map (s ≫ gD) := 
        (congrArg F.map eq₁).symm.trans (eH.trans (congrArg F.map eq₂))
      have e := liftDiff_add j (r ≫ gD) (lift r s ≫ l) (s ≫ gD) eV' eH' 
      have e' : liftDiff j (lift r (𝟙 P) ≫ (V₁ ≫ l)) (lift r (𝟙 P) ≫ (V₂ ≫ l)) eV *
          liftDiff j (lift (𝟙 P) s ≫ (H₁ ≫ l)) (lift (𝟙 P) s ≫ (H₂ ≫ l)) eH =
          liftDiff j (r ≫ gD) (s ≫ gD) (eV'.trans eH') :=
        (congrArg₂ (· * ·) (liftDiff_congr j eq₃ eq₄ _ _) (liftDiff_congr j eq₁ eq₂ _ _)).trans e
      rw [e']
      exact liftDiff_comparison j (r ≫ gD) (s ≫ gD) (r ≫ M) (s ≫ M) _ _ _ hM
    let m := (y.mapAlg E₂).add (x.mapAlg E₁)
    have hm : c.coordPoint w m * c.coordPoint w (d.mapAlg S) = c.coordPoint w (d.mapAlg R) := by
      rw [← c.coordPoint_add w (y.mapAlg E₂) (x.mapAlg E₁) m (fun _ => rfl)]
      exact h
    have hcoef := c.coordPoint_injective w
      ((c.coordPoint_add w m (d.mapAlg S) (m.add (d.mapAlg S)) (fun _ => rfl)).symm.trans hm)
    have H' : E₁ (x.toFun z) + E₂ (y.toFun z) + S (d.toFun z) = R (d.toFun z) := by
      rw [add_comm (E₁ (x.toFun z)) (E₂ (y.toFun z))]
      exact congrArg (fun m => m.toFun z) hcoef
    exact ⟨d.toFun z, eq_sub_iff_add_eq.mpr H'⟩
  obtain ⟨q, hq⟩ := tangent_tensor_cocycle_axis_diagonal R S e x y hk hxy hAxis hDiag
  -- Correct by the negative of the cochain, since the first pullback minus
  -- the second is the sign convention for the obstruction.
  let q' : TangentCoefficients c.a c.e (algebraCatMap k (B ⊗[k] B)) :=
    ⟨fun z => -q.toFun z,
      fun z z' => by simp only [q.map_add', neg_add],
      fun z z' => by simp only [q.map_mul', neg_add, mul_neg],
      fun z => by simp only [q.map_base', neg_zero]⟩
  obtain ⟨l', hred, hq'⟩ := liftDiff_correct j l (c.coordPoint v₀ q') (c.coordPoint_zero v₀ q')
  refine ⟨l', hred, ?_, ?_⟩
  · have e₁ := liftDiff_coord j c v₀ vH (Algebra.TensorProduct.map R (AlgHom.id k B)) H₁
      (fiberTensorCoordinates_map w v v v _ _ _ _ hr hv) l' l hred q' hq'.symm
    have e₂ := liftDiff_coord j c v₀ vH (Algebra.TensorProduct.map S (AlgHom.id k B)) H₂
      (fiberTensorCoordinates_map w v v v _ _ _ _ hs hv) l' l hred q' hq'.symm
    apply liftDiff_corrected j _ _ _ _ (map_comp_eq F H₁ hred) (map_comp_eq F H₂ hred) hH
    rw [← e₁, ← e₂, ← hx]
    apply c.coordPoint_add
    intro z
    have hz := (hq z).1
    simp only [tensor_map_sub_left, LinearMap.sub_apply] at hz
    change (Algebra.TensorProduct.map R (AlgHom.id k B)) (q.toFun z) -
      (Algebra.TensorProduct.map S (AlgHom.id k B)) (q.toFun z) = _ at hz
    change (Algebra.TensorProduct.map R (AlgHom.id k B)) (-q.toFun z) + x.toFun z =
      (Algebra.TensorProduct.map S (AlgHom.id k B)) (-q.toFun z)
    rw [map_neg, map_neg, ← hz]
    abel
  · have e₁ := liftDiff_coord j c v₀ vV (Algebra.TensorProduct.map (AlgHom.id k B) R) V₁
      (fiberTensorCoordinates_map v w v v _ _ _ _ hv hr) l' l hred q' hq'.symm
    have e₂ := liftDiff_coord j c v₀ vV (Algebra.TensorProduct.map (AlgHom.id k B) S) V₂
      (fiberTensorCoordinates_map v w v v _ _ _ _ hv hs) l' l hred q' hq'.symm
    apply liftDiff_corrected j _ _ _ _ (map_comp_eq F V₁ hred) (map_comp_eq F V₂ hred) hV
    rw [← e₁, ← e₂, ← hy]
    apply c.coordPoint_add
    intro z
    have hz := (hq z).2
    simp only [tensor_map_sub_right, LinearMap.sub_apply] at hz
    change (Algebra.TensorProduct.map (AlgHom.id k B) R) (q.toFun z) -
      (Algebra.TensorProduct.map (AlgHom.id k B) S) (q.toFun z) = _ at hz
    change (Algebra.TensorProduct.map (AlgHom.id k B) R) (-q.toFun z) + y.toFun z =
      (Algebra.TensorProduct.map (AlgHom.id k B) S) (-q.toFun z)
    rw [map_neg, map_neg, ← hz]
    abel

end OMA


namespace OMA

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k]

theorem overTensor_property {S : Scheme.{u}} (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderBaseChange] [Q.IsStableUnderComposition]
    {U V U' V' : Over S} (f : U ⟶ U') (g : V ⟶ V') (hf : Q f.left) (hg : Q g.left) :
    Q (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]
  exact Q.pullbackMap hf hg (Over.w f).symm (Over.w g).symm

theorem witt_affine_over_lift {X Y : Over (wittSpec p k)}
    {A : Over (Spec (.of k))} [GrpObj A] [X.left.IsSeparated] [Smooth X.hom]
    [IsAffine Y.left] [Flat Y.hom] [IsSeparated Y.hom]
    (j : (fiberFunctor p k).obj X ≅ A)
    (m : (fiberFunctor p k).obj Y ⟶ (fiberFunctor p k).obj X) :
    ∃ l : Y ⟶ X, (fiberFunctor p k).map l = m := by
  let g := m.left ≫ pullback.fst X.hom (wittClosed p k)
  have hg : g ≫ X.hom = pullback.fst Y.hom (wittClosed p k) ≫ Y.hom := by
    simp only [g, Category.assoc, pullback.condition]
    rw [← Category.assoc, show m.left ≫ pullback.snd X.hom (wittClosed p k) =
      pullback.snd Y.hom (wittClosed p k) from Over.w m]
  obtain ⟨l, hl, hr⟩ := affine_witt_lift j g hg
  refine ⟨Over.homMk l hl, ?_⟩
  rw [fiberFunctor_map_eq]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simpa only [wittSpecialOverMap, Over.homMk_left, map_fiber_fst] using hr
  · exact (Over.w (wittSpecialOverMap l hl)).trans (Over.w m).symm

theorem witt_over_desc {X Y U : Over (wittSpec p k)} (a : U ⟶ Y)
    [Flat a.left] [Surjective a.left] [QuasiCompact a.left]
    (m : (fiberFunctor p k).obj Y ⟶ (fiberFunctor p k).obj X) (l : U ⟶ X)
    (hr : (fiberFunctor p k).map l = (fiberFunctor p k).map a ≫ m)
    (hc : pullback.fst a.left a.left ≫ l.left = pullback.snd _ _ ≫ l.left) :
    ∃ L : Y ⟶ X, (fiberFunctor p k).map L = m := by
  have hr' := congrArg (fun z => Over.Hom.left z ≫ pullback.fst X.hom (wittClosed p k)) hr
  rw [fiberFunctor_map_eq l, fiberFunctor_map_eq a] at hr'
  simp only [Over.comp_left, wittSpecialOverMap, Over.homMk_left, map_fiber_fst,
    Category.assoc] at hr'
  have H (t : U.left ⟶ wittSpec p k) (ht : t = a.left ≫ Y.hom)
      (h : pullback.fst t (wittClosed p k) ≫ l.left =
        wittFiberMap (s := Y.hom) (t := t) a.left ht.symm ≫
          (m.left ≫ pullback.fst X.hom (wittClosed p k))) :
      ∃ L : Y.left ⟶ X.left, L ≫ X.hom = Y.hom ∧
        pullback.fst Y.hom (wittClosed p k) ≫ L =
          m.left ≫ pullback.fst X.hom (wittClosed p k) := by
    subst t
    exact witt_lift_desc a.left _ l.left ((Over.w l).trans (Over.w a).symm) h hc
  obtain ⟨L, hL, hR⟩ := H U.hom (Over.w a).symm hr'
  refine ⟨Over.homMk L hL, ?_⟩
  rw [fiberFunctor_map_eq]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simpa only [wittSpecialOverMap, Over.homMk_left, map_fiber_fst] using hR
  · exact (Over.w (wittSpecialOverMap L hL)).trans (Over.w m).symm

noncomputable def sectionAug {K : Type u} [Field K] {U : Scheme.{u}}
    (t : U ⟶ Spec (.of K)) (b : Spec (.of K) ⟶ U) (hb : b ≫ t = 𝟙 _) :
    letI := sectionAlgebra t
    Γ(U, ⊤) →ₐ[K] K := by
  letI := sectionAlgebra t
  refine (show Γ(U, ⊤) →ₐ[K] K from
    { toRingHom := (b.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
      commutes' := ?_ })
  intro x
  have h : ((Scheme.ΓSpecIso (.of K)).inv ≫ t.appTop) ≫
      b.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc t.appTop, ← Scheme.Hom.comp_appTop, hb]
    simp
  exact congrArg (fun m : CommRingCat.of K ⟶ CommRingCat.of K => m.hom x) h

theorem fiber_section_constant {U P : Over (wittSpec p k)} (b : 𝟙_ _ ⟶ U)
    [IsAffine ((fiberFunctor p k).obj U).left] [IsAffine ((fiberFunctor p k).obj P).left] :
    let F := fiberFunctor p k
    let U₀ := F.obj U
    let P₀ := F.obj P
    letI := sectionAlgebra U₀.hom
    letI := sectionAlgebra P₀.hom
    let b₀ := Functor.LaxMonoidal.ε F ≫ F.map b
    let e := sectionAug U₀.hom b₀.left (Over.w b₀)
    (sectionCoordinates P₀.hom).hom ≫ F.map (toUnit P ≫ b) =
      overAlgMap ((Algebra.ofId k Γ(P₀.left, ⊤)).comp e) ≫ (sectionCoordinates U₀.hom).hom := by
  dsimp only
  rw [Functor.map_comp, ← Functor.Monoidal.toUnit_ε]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.toUnit_left, Category.assoc]
  let F := fiberFunctor p k
  let U₀ := F.obj U
  let P₀ := F.obj P
  let b₀ := (Functor.LaxMonoidal.ε F ≫ F.map b).left
  change P₀.left.isoSpec.inv ≫ P₀.hom ≫ b₀ =
    Spec.map ((b₀.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) ≫
      ((Scheme.ΓSpecIso (.of k)).inv ≫ P₀.hom.appTop)) ≫ U₀.left.isoSpec.inv
  rw [Spec.map_comp, ← Category.assoc]
  have eP : P₀.left.isoSpec.inv ≫ P₀.hom =
      Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ P₀.hom.appTop) :=
    Over.w (sectionCoordinates P₀.hom).hom
  rw [eP]
  simp only [Category.assoc]
  congr 1
  apply (cancel_mono U₀.left.isoSpec.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.map_comp, SpecMap_ΓSpecIso_hom]
  exact Scheme.toSpecΓ_naturality _

theorem section_equalizer_over {K : Type u} [Field K]
    {Y U P : Over (Spec (.of K))} (a : U ⟶ Y) [EffectiveEpi a.left]
    (r s : P ⟶ U) (hp : IsPullback r.left s.left a.left a.left)
    (hc : Function.Surjective ((Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appTop).hom) :
    letI := sectionAlgebra U.hom
    letI := sectionAlgebra P.hom
    LinearMap.ker ((sectionAlgHom r.left (Over.w r)).toLinearMap -
      (sectionAlgHom s.left (Over.w s)).toLinearMap) =
      LinearMap.range (Algebra.linearMap K Γ(U.left, ⊤)) := by
  letI := sectionAlgebra U.hom
  letI := sectionAlgebra P.hom
  apply SetLike.ext
  intro x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    change r.left.appTop.hom x - s.left.appTop.hom x = 0 at hx
    obtain ⟨z, hz⟩ := appTop_desc_of_effectiveEpi a.left r.left s.left hp x (sub_eq_zero.mp hx)
    obtain ⟨c, hc'⟩ := hc z
    refine ⟨c, ?_⟩
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ U.hom.appTop).hom c = x
    rw [← Over.w a, Scheme.Hom.comp_appTop, ← Category.assoc]
    change a.left.appTop.hom (((Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appTop).hom c) = x
    rw [hc']
    exact hz
  · rintro ⟨c, rfl⟩
    rw [LinearMap.sub_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      Algebra.linearMap_apply, AlgHom.commutes, AlgHom.commutes, sub_self]

theorem product_atlas_compatible {S : Scheme.{u}} {X Y U P : Over S}
    (a : U ⟶ Y) (r s : P ⟶ U) (hp : IsPullback r.left s.left a.left a.left) (l : U ⊗ U ⟶ X)
    (hH : (r ⊗ₘ 𝟙 U) ≫ l = (s ⊗ₘ 𝟙 U) ≫ l)
    (hV : (𝟙 U ⊗ₘ r) ≫ l = (𝟙 U ⊗ₘ s) ≫ l) :
    pullback.fst (a ⊗ₘ a).left (a ⊗ₘ a).left ≫ l.left =
      pullback.snd _ _ ≫ l.left := by
  let a₂ := a ⊗ₘ a
  let Z := Over.mk (pullback.fst a₂.left a₂.left ≫ (U ⊗ U).hom)
  let f : Z ⟶ U ⊗ U := Over.homMk (pullback.fst a₂.left a₂.left) rfl
  let g : Z ⟶ U ⊗ U := Over.homMk (pullback.snd a₂.left a₂.left) (by
    change pullback.snd a₂.left a₂.left ≫ (U ⊗ U).hom =
      pullback.fst a₂.left a₂.left ≫ (U ⊗ U).hom
    simp only [← Over.w a₂, ← Category.assoc, pullback.condition])
  have hf : f ≫ a₂ = g ≫ a₂ := Over.OverMorphism.ext pullback.condition
  have hx : (f ≫ fst U U) ≫ a = (g ≫ fst U U) ≫ a := by
    simpa only [Category.assoc, a₂, tensorHom_fst] using
      congrArg (· ≫ fst Y Y) hf
  have hy : (f ≫ snd U U) ≫ a = (g ≫ snd U U) ≫ a := by
    simpa only [Category.assoc, a₂, tensorHom_snd] using
      congrArg (· ≫ snd Y Y) hf
  let u : Z ⟶ P := Over.homMk (hp.lift _ _ (congrArg Over.Hom.left hx)) (by
    rw [← Over.w r, ← Category.assoc, IsPullback.lift_fst]
    exact Over.w (f ≫ fst U U))
  let v : Z ⟶ P := Over.homMk (hp.lift _ _ (congrArg Over.Hom.left hy)) (by
    rw [← Over.w r, ← Category.assoc, IsPullback.lift_fst]
    exact Over.w (f ≫ snd U U))
  have ur : u ≫ r = f ≫ fst U U := Over.OverMorphism.ext (hp.lift_fst _ _ _)
  have us : u ≫ s = g ≫ fst U U := Over.OverMorphism.ext (hp.lift_snd _ _ _)
  have vr : v ≫ r = f ≫ snd U U := Over.OverMorphism.ext (hp.lift_fst _ _ _)
  have vs : v ≫ s = g ≫ snd U U := Over.OverMorphism.ext (hp.lift_snd _ _ _)
  have h₁ : lift u (f ≫ snd U U) ≫ (r ⊗ₘ 𝟙 U) = f := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, tensorHom_fst,
      tensorHom_snd, lift_fst_assoc, ur, lift_snd, Category.comp_id]
  have h₂ : lift u (f ≫ snd U U) ≫ (s ⊗ₘ 𝟙 U) = lift (g ≫ fst U U) (f ≫ snd U U) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, tensorHom_fst,
      tensorHom_snd, lift_fst_assoc, us, lift_fst, lift_snd, lift_snd_assoc, Category.comp_id]
  have h₃ : lift (g ≫ fst U U) v ≫ (𝟙 U ⊗ₘ r) = lift (g ≫ fst U U) (f ≫ snd U U) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, tensorHom_fst,
      tensorHom_snd, lift_fst_assoc, vr, lift_fst, lift_snd, lift_snd_assoc, Category.comp_id]
  have h₄ : lift (g ≫ fst U U) v ≫ (𝟙 U ⊗ₘ s) = g := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, tensorHom_fst,
      tensorHom_snd, lift_fst_assoc, vs, lift_fst, lift_snd_assoc, Category.comp_id]
  have H := congrArg (lift u (f ≫ snd U U) ≫ ·) hH
  have V := congrArg (lift (g ≫ fst U U) v ≫ ·) hV
  rw [← Category.assoc, ← Category.assoc, h₁, h₂] at H
  rw [← Category.assoc, ← Category.assoc, h₃, h₄] at V
  exact congrArg Over.Hom.left (H.trans V)

local instance atlasProductFlat (U V : Over (wittSpec p k)) [Flat U.hom] [Flat V.hom] :
    Flat (U ⊗ V).hom :=
  inferInstanceAs (Flat (pullback.fst U.hom V.hom ≫ U.hom))

local instance atlasProductSeparated (U V : Over (wittSpec p k))
    [IsSeparated U.hom] [IsSeparated V.hom] : IsSeparated (U ⊗ V).hom :=
  inferInstanceAs (IsSeparated (pullback.fst U.hom V.hom ≫ U.hom))

set_option maxHeartbeats 3500000 in
theorem witt_lift_product {X Y : Over (wittSpec p k)}
    [X.left.IsSeparated] [Smooth X.hom] [CompactSpace Y.left] [Flat Y.hom] [IsSeparated Y.hom]
    {A : Over (Spec (.of k))} [GrpObj A] (j : (fiberFunctor p k).obj X ≅ A)
    (e : 𝟙_ _ ⟶ Y) (L M : Y ⟶ X)
    (m : (fiberFunctor p k).obj (Y ⊗ Y) ⟶ (fiberFunctor p k).obj X)
    (hA : (fiberFunctor p k).map (lift (𝟙 Y) (toUnit Y ≫ e)) ≫ m =
      (fiberFunctor p k).map L)
    (hD : (fiberFunctor p k).map (lift (𝟙 Y) (𝟙 Y)) ≫ m =
      (fiberFunctor p k).map M)
    (hc : Function.Surjective ((Scheme.ΓSpecIso (.of k)).inv ≫
      ((fiberFunctor p k).obj Y).hom.appTop).hom) :
    ∃ d : Y ⊗ Y ⟶ X, (fiberFunctor p k).map d = m := by
  classical
  let F := fiberFunctor p k
  have hi := spec_surjective_of_square_zero (wittResidueHom p k)
    (wittResidue_surjective p k) (wittResidue_ker_sq p k)
  letI : Unique (wittSpec p k) :=
    { default := wittClosed p k (IsLocalRing.closedPoint k)
      uniq := fun x => by obtain ⟨y, rfl⟩ := hi.surj x; congr 1; apply Subsingleton.elim }
  let e' : wittSpec p k ⟶ Y.left := e.left
  obtain ⟨U', a', b', hU, ha, has, he⟩ := flat_affine_atlas_with_section e'
  let U := Over.mk (a' ≫ Y.hom)
  let a : U ⟶ Y := Over.homMk a' rfl
  let b : 𝟙_ _ ⟶ U := Over.homMk b' (by
    change b' ≫ (a' ≫ Y.hom) = 𝟙 _
    rw [← Category.assoc, he]
    exact Over.w e)
  have hab : b ≫ a = e := Over.OverMorphism.ext he
  have : IsAffine U.left := hU
  have : Flat a.left := ha
  have : Surjective a.left := has
  have : Flat U.hom := inferInstanceAs (Flat (a' ≫ Y.hom))
  have : IsAffineHom U.hom := by
    change IsAffineHom (a' ≫ Y.hom)
    infer_instance
  have : IsSeparated U.hom := inferInstance
  have : QuasiCompact a.left := by
    have : IsAffineHom (a.left ≫ Y.hom) := inferInstanceAs (IsAffineHom U.hom)
    have := IsAffineHom.of_comp (f := a.left) (g := Y.hom)
    infer_instance
  let P := Over.mk (pullback.fst a.left a.left ≫ U.hom)
  let r : P ⟶ U := Over.homMk (pullback.fst a.left a.left) rfl
  let s : P ⟶ U := Over.homMk (pullback.snd a.left a.left) (by
    change pullback.snd a.left a.left ≫ (a.left ≫ Y.hom) =
      pullback.fst a.left a.left ≫ (a.left ≫ Y.hom)
    rw [← Category.assoc, ← Category.assoc, pullback.condition])
  have hpb : IsPullback r.left s.left a.left a.left := IsPullback.of_hasPullback _ _
  have hrs : r ≫ a = s ≫ a := Over.OverMorphism.ext hpb.w
  have : IsAffine P.left := affine_pullback_over a.left a.left Y.hom
  have : Flat P.hom := inferInstanceAs (Flat (pullback.fst a.left a.left ≫ U.hom))
  have : IsSeparated P.hom := inferInstance
  have : IsAffine (U ⊗ U).left := inferInstanceAs (IsAffine (pullback U.hom U.hom))
  obtain ⟨l, hl⟩ := witt_affine_over_lift j (F.map (a ⊗ₘ a) ≫ m)
  have Hc : (r ⊗ₘ 𝟙 U) ≫ (a ⊗ₘ a) = (s ⊗ₘ 𝟙 U) ≫ (a ⊗ₘ a) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hrs]
  have Vc : (𝟙 U ⊗ₘ r) ≫ (a ⊗ₘ a) = (𝟙 U ⊗ₘ s) ≫ (a ⊗ₘ a) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hrs]
  have H : F.map ((r ⊗ₘ 𝟙 U) ≫ l) = F.map ((s ⊗ₘ 𝟙 U) ≫ l) := by
    rw [Functor.map_comp, Functor.map_comp, show F.map l = _ from hl, ← Category.assoc,
      ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Hc]
  have V : F.map ((𝟙 U ⊗ₘ r) ≫ l) = F.map ((𝟙 U ⊗ₘ s) ≫ l) := by
    rw [Functor.map_comp, Functor.map_comp, show F.map l = _ from hl, ← Category.assoc,
      ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Vc]
  have ea : lift (𝟙 U) (toUnit U ≫ b) ≫ (a ⊗ₘ a) =
      a ≫ lift (𝟙 Y) (toUnit Y ≫ e) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc,
        Category.id_comp, hab, lift_fst, lift_snd, Category.comp_id, comp_toUnit_assoc]
  have ed : lift (𝟙 U) (𝟙 U) ≫ (a ⊗ₘ a) = a ≫ lift (𝟙 Y) (𝟙 Y) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc,
        Category.id_comp, Category.comp_id, lift_fst, lift_snd]
  have hA' : F.map (lift (𝟙 U) (toUnit U ≫ b) ≫ l) = F.map (a ≫ L) := by
    rw [Functor.map_comp, hl, ← Category.assoc, ← Functor.map_comp, ea, Functor.map_comp,
      Category.assoc, hA, Functor.map_comp]
  have hD' : F.map (lift (𝟙 U) (𝟙 U) ≫ l) = F.map (a ≫ M) := by
    rw [Functor.map_comp, hl, ← Category.assoc, ← Functor.map_comp, ed, Functor.map_comp,
      Category.assoc, hD, Functor.map_comp]
  let U₀ := F.obj U
  let P₀ := F.obj P
  letI := sectionAlgebra U₀.hom
  letI := sectionAlgebra P₀.hom
  let R := sectionAlgHom (F.map r).left (Over.w (F.map r))
  let S := sectionAlgHom (F.map s).left (Over.w (F.map s))
  let b₀ := Functor.LaxMonoidal.ε F ≫ F.map b
  have : IsAffine U₀.left := inferInstanceAs (IsAffine (pullback U.hom (wittClosed p k)))
  have : IsAffine P₀.left := inferInstanceAs (IsAffine (pullback P.hom (wittClosed p k)))
  let v := sectionCoordinates U₀.hom
  let w := sectionCoordinates P₀.hom
  let E := sectionAug U₀.hom b₀.left (Over.w b₀)
  have hr := sectionCoordinates_natural (F.map r).left (Over.w (F.map r))
  have hs := sectionCoordinates_natural (F.map s).left (Over.w (F.map s))
  have he₀ := fiber_section_constant b (P := P)
  have hpb₀ := (((hpb.of_map (Over.forget _) hrs).map F).map (Over.forget _))
  haveI : EffectiveEpi (F.map a).left :=
    wittAtlas_epi Y.hom a.left
  have hk := section_equalizer_over (F.map a) (F.map r) (F.map s) hpb₀ hc
  obtain ⟨l', hl', HH, HV⟩ := product_lift_correction j r s b R S E v w hr hs he₀ hk
    l (a ≫ L) (a ≫ M) H V hA' hD'
    (by simp only [← Category.assoc, hrs]) (by simp only [← Category.assoc, hrs])
  have : Flat (a ⊗ₘ a).left := overTensor_property @Flat a a ha ha
  have : Surjective (a ⊗ₘ a).left := by
    letI : MorphismProperty.IsStableUnderComposition (@Surjective.{u}) :=
      ⟨fun _ _ hf hg => ⟨hg.1.comp hf.1⟩⟩
    exact overTensor_property @Surjective a a has has
  have : QuasiCompact (a ⊗ₘ a).left := overTensor_property @QuasiCompact a a inferInstance inferInstance
  exact witt_over_desc (a ⊗ₘ a) m l' (hl'.trans hl) (product_atlas_compatible a r s hpb l' HH HV)

end OMA


theorem OMA.solution : type_of% @OMA.S_mo_506006.main := by
  intro p _ k _ _ _ A X hA hX ⟨j⟩
  obtain ⟨hAs, hAp, hAc, group, hcomm⟩ := hA
  let : GrpObj A := group
  have : IsCommMonObj A := hcomm
  let S := Spec (.of (TruncatedWittVector p 2 k))
  let r := CommRingCat.ofHom (wittResidue p k)
  let i := Spec.map r
  let F := Over.pullback i
  have hr : Function.Surjective r := wittResidue_surjective p k
  have hn : RingHom.ker r.hom ^ 2 = ⊥ := wittResidue_ker_sq p k
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective r hr
  have : Surjective i := spec_surjective_of_square_zero r hr hn
  have hj : j.hom.left ≫ A.hom = pullback.snd X.hom i := Over.w j.hom
  have : IsIso j.hom.left := inferInstanceAs (IsIso ((Over.forget _).map j.hom))
  have : IsProper (pullback.snd X.hom i) := hj ▸ inferInstanceAs (IsProper (j.hom.left ≫ A.hom))
  have : GeometricallyConnected (pullback.snd X.hom i) := by
    rw [← hj, geometricallyConnected_iff]
    exact MorphismProperty.RespectsIso.precomp (geometrically (ConnectedSpace ·)) _ _ hAc.1
  have : IsProper X.hom := proper_of_surjective_closed_base_change X.hom i
  have : GeometricallyConnected X.hom :=
    connected_of_field_points_factor X.hom i (fun _ _ y => field_point_factors r hr hn y)
  refine ⟨hX, inferInstance, inferInstance, ?_⟩
  let e₀ := η[A] ≫ j.inv
  let x₀ := e₀.left ≫ pullback.fst X.hom i
  have hx₀ : x₀ ≫ X.hom = i := by
    dsimp only [x₀]
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Over.pullback_obj_hom]
    rw [Over.w e₀, Over.tensorUnit_hom]
    exact Category.id_comp i
  obtain ⟨x, hx, hx'⟩ := lift_smooth_field_point r hr ⟨2, hn⟩ X.hom x₀ hx₀
  let e : 𝟙_ (Over S) ⟶ X := Over.homMk x hx
  have he₀ : Functor.LaxMonoidal.ε F ≫ F.map e = e₀ := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have hc : pullback.fst (𝟙 (Spec _)) i = pullback.snd (𝟙 _) i ≫ i := by
        simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 _) (g := i))
      have hh : (F.map e).left ≫ pullback.fst X.hom i = pullback.fst (𝟙 _) i ≫ x :=
        pullback.lift_fst (f := X.hom) (g := i) _ _ _
      simpa only [Over.comp_left, Category.assoc, hh, F, Over.ε_pullback_left,
        hc, IsIso.inv_hom_id_assoc, hx', x₀]
    · exact (Over.w (Functor.LaxMonoidal.ε F ≫ F.map e)).trans (Over.w e₀).symm
  have he : Functor.LaxMonoidal.ε F ≫ F.map e ≫ j.hom = η[A] := by
    rw [← Category.assoc, he₀]
    simp [e₀]
  have smoothProduct (Y Z : Over S) [Smooth Y.hom] [Smooth Z.hom] :
      Smooth (Y ⊗ Z).hom :=
    inferInstanceAs (Smooth (pullback.fst Y.hom Z.hom ≫ Y.hom))
  have properProduct (Y Z : Over S) [IsProper Y.hom] [IsProper Z.hom] :
      IsProper (Y ⊗ Z).hom :=
    inferInstanceAs (IsProper (pullback.fst Y.hom Z.hom ≫ Y.hom))
  have : Smooth (X ⊗ X).hom := smoothProduct X X
  have : IsProper (X ⊗ X).hom := properProduct X X
  have hrigid (Y : Over S) [Smooth Y.hom] [IsProper Y.hom]
      [GeometricallyConnected Y.hom] (q : 𝟙_ _ ⟶ Y) (g h : Y ⟶ X)
      (hr : F.map g = F.map h) (hq : q ≫ g = q ≫ h) : g = h :=
    witt_pointed_rigidity X A j Y q g h hr hq
  have hdifference :
      ∃ d : X ⊗ X ⟶ X,
        Functor.LaxMonoidal.μ F X X ≫ F.map d ≫ j.hom =
          (fst _ _ ≫ j.hom) / (snd _ _ ≫ j.hom) := by
    let d₀ : F.obj (X ⊗ X) ⟶ F.obj X :=
      inv (Functor.LaxMonoidal.μ F X X) ≫
        ((fst _ _ ≫ j.hom) / (snd _ _ ≫ j.hom)) ≫ j.inv
    have hd₀ : Functor.LaxMonoidal.μ F X X ≫ d₀ ≫ j.hom =
        (fst _ _ ≫ j.hom) / (snd _ _ ≫ j.hom) := by
      simp [d₀]
    have hrest (f g : X ⟶ X) : F.map (lift f g) ≫ d₀ ≫ j.hom =
        (F.map f ≫ j.hom) / (F.map g ≫ j.hom) := by
      have hh {Q W : Over (Spec (.of k))} (u v : Q ⟶ W) (t : W ⟶ A) :
          lift u v ≫ ((fst W W ≫ t) / (snd W W ≫ t)) = (u ≫ t) / (v ≫ t) := by
        simp only [GrpObj.comp_div, lift_fst_assoc, lift_snd_assoc]
      have H := congrArg (lift (F.map f) (F.map g) ≫ ·) hd₀
      have H' : F.map (lift f g) ≫ d₀ ≫ j.hom =
          lift (F.map f) (F.map g) ≫
            ((fst (F.obj X) (F.obj X) ≫ j.hom) / (snd (F.obj X) (F.obj X) ≫ j.hom)) := by
        simpa only [Category.assoc, Functor.Monoidal.lift_μ_assoc] using H
      exact H'.trans (hh (F.map f) (F.map g) j.hom)
    have heconst : F.map (toUnit X ≫ e) ≫ j.hom = 1 := by
      rw [Functor.map_comp, ← Functor.Monoidal.toUnit_ε, Category.assoc, Category.assoc, he]
      rfl
    have hA' : F.map (lift (𝟙 X) (toUnit X ≫ e)) ≫ d₀ = F.map (𝟙 X) := by
      apply (cancel_mono j.hom).mp
      rw [Category.assoc, hrest, heconst, div_one]
    have hD' : F.map (lift (𝟙 X) (𝟙 X)) ≫ d₀ = F.map (toUnit X ≫ e) := by
      apply (cancel_mono j.hom).mp
      rw [Category.assoc, hrest, heconst, div_self']
    have : Smooth (F.obj X).hom := inferInstanceAs (Smooth (pullback.snd X.hom i))
    have : IsProper (F.obj X).hom := inferInstanceAs (IsProper (pullback.snd X.hom i))
    have : GeometricallyConnected (F.obj X).hom :=
      inferInstanceAs (GeometricallyConnected (pullback.snd X.hom i))
    have : ConnectedSpace (F.obj X).left :=
      GeometricallyConnected.connectedSpace_of_subsingleton (F.obj X).hom
    have : AlgebraicGeometry.IsReduced (F.obj X).left :=
      isReduced_smooth_over_field (F.obj X).hom
    have hc := (proper_field_global_sections (F.obj X).hom
      (Functor.LaxMonoidal.ε F ≫ F.map e).left (Over.w (Functor.LaxMonoidal.ε F ≫ F.map e))).surjective
    have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).mp inferInstance
    have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
    obtain ⟨d, hd⟩ := witt_lift_product j e (𝟙 X) (toUnit X ≫ e) d₀ hA' hD' hc
    exact ⟨d, by rw [hd]; exact hd₀⟩
  obtain ⟨d, hd⟩ := hdifference
  obtain ⟨e', he', hde⟩ := group_difference_recenter F j e d hd (hrigid X e)
  have connectedProduct (Y Z : Over S) [Smooth Y.hom] [Smooth Z.hom]
      [GeometricallyConnected Y.hom] [GeometricallyConnected Z.hom] :
      GeometricallyConnected (Y ⊗ Z).hom :=
    GeometricallyConnected.comp (pullback.fst Y.hom Z.hom) Y.hom
  have : GeometricallyConnected (X ⊗ X).hom := connectedProduct X X
  have : Smooth ((X ⊗ X) ⊗ X).hom := smoothProduct (X ⊗ X) X
  have : IsProper ((X ⊗ X) ⊗ X).hom := properProduct (X ⊗ X) X
  have : GeometricallyConnected ((X ⊗ X) ⊗ X).hom := connectedProduct (X ⊗ X) X
  exact group_of_difference F j e' d he' hd hde
    (hrigid X e') (hrigid (X ⊗ X) (lift e' e'))
    (hrigid ((X ⊗ X) ⊗ X) (lift (lift e' e') e'))
