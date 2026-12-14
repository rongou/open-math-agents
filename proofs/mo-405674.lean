import OMAStatements.S_mo_405674

/-
Crux. For every pair of universe levels u and v, let k be ULift.{u} (ZMod 3)
and F be ULift.{v} (ZMod 3), with its k-algebra structure induced by the
canonical ring isomorphism. Let A = F[a,b]/(a^2,b^2) with a and b in degree
one, and let S be its degree-zero A-module via the augmentation. Then the
Yoneda ring (direct sum over n : ℕ of Ext^n_A(S,S)) is isomorphic as a ring
to the skew polynomial ring (ZMod 3)[Y][X; Y ↦ -Y]. Equivalently it has
basis Y^j X^i for all i,j : ℕ and the product of Y^j X^i and Y^l X^r is
(-1)^(i*l) Y^(j+l) X^(i+r) for all i,j,l,r : ℕ, extended ZMod 3-bilinearly.
-/

noncomputable section

namespace OMA.Mo405674

open SkewPolynomial

private abbrev PrimeField := ZMod 3
private abbrev P := Polynomial PrimeField

private def twist : P →+* P :=
  Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)

private theorem twist_X : twist Polynomial.X = -Polynomial.X := by
  simp [twist]

private theorem twist_twist (p : P) : twist (twist p) = p := by
  change (twist.comp twist) p = (RingHom.id P) p
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simp [twist]
  · simp [twist_X]

private def twistPow (n : ℕ) : P →+* P :=
    Nat.rec (RingHom.id P) (fun _ f => twist.comp f) n

private theorem twistPow_apply (n : ℕ) (p : P) :
    twistPow n p = (twist^[n]) p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

private instance twistAction : MulSemiringAction (Multiplicative ℕ) P where
  smul n p := twistPow n.toAdd p
  one_smul _ := rfl
  mul_smul m n p := by
    change twistPow (m.toAdd + n.toAdd) p = twistPow m.toAdd (twistPow n.toAdd p)
    simp [twistPow_apply, Function.iterate_add_apply]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

private abbrev R := SkewPolynomial P

private theorem skew_phi : (SkewPolynomial.φ : P →+* P) = twist := rfl

private def coeffHom (n : ℕ) : R →+ P where
  toFun p := p.coeff n
  map_zero' := coeff_zero n
  map_add' p q := coeff_add p q n

private theorem coeff_product (p q : R) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ p.support, ∑ j ∈ q.support,
      if i + j = n then p.coeff i * twistPow i (q.coeff j) else 0 := by
  rw [mul_def, sum_def]
  change coeffHom n (∑ i ∈ p.support, q.sum _) = _
  simp [map_sum, sum_def, coeffHom, coeff_monomial, skew_phi, twistPow_apply]

private theorem coeff_C_mul (a : P) (p : R) (n : ℕ) :
    (C a * p).coeff n = a * p.coeff n := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha i b q _ _ ih =>
    rw [mul_add, coeff_add, coeff_add, C_mul_monomial, ih, mul_add]
    simp only [coeff_monomial]
    split <;> simp_all

private theorem coeff_mul_C (a : P) (p : R) (n : ℕ) :
    (p * C a).coeff n = p.coeff n * twistPow n a := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha i b q _ _ ih =>
    rw [add_mul, coeff_add, coeff_add, monomial_mul_C, ih, add_mul]
    simp only [coeff_monomial]
    split <;> simp_all [skew_phi, twistPow_apply]

private def degX (p : R) : ℕ := p.support.sup id

private theorem le_degX {p : R} {n : ℕ} (h : p.coeff n ≠ 0) : n ≤ degX p :=
  Finset.le_sup (f := id) (mem_support_iff.mpr h)

private theorem coeff_degX_ne_zero {p : R} (hp : p ≠ 0) : p.coeff (degX p) ≠ 0 := by
  have h : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he => hp (support_eq_empty.mp he))
  obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup p.support h id
  have he' : degX p = n := he
  rw [he']
  exact mem_support_iff.mp hn

private theorem coeff_top_product {p q : R} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (degX p + degX q) =
      p.coeff (degX p) * twistPow (degX p) (q.coeff (degX q)) := by
  rw [coeff_product, Finset.sum_eq_single (degX p)]
  · rw [Finset.sum_eq_single (degX q)]
    · simp
    · intro j hj hj'
      have hle := le_degX (mem_support_iff.mp hj)
      rw [if_neg (by omega)]
    · exact fun h => (h (mem_support_iff.mpr (coeff_degX_ne_zero hq))).elim
  · intro i hi hi'
    have hle := le_degX (mem_support_iff.mp hi)
    apply Finset.sum_eq_zero
    intro j hj
    have hjle := le_degX (mem_support_iff.mp hj)
    rw [if_neg (by omega)]
  · exact fun h => (h (mem_support_iff.mpr (coeff_degX_ne_zero hp))).elim

private theorem twistPow_inj (n : ℕ) : Function.Injective (twistPow n) := by
  intro a b h
  apply (Function.LeftInverse.injective twist_twist).iterate n
  simpa only [twistPow_apply] using h

private theorem product_ne_zero {p q : R} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  intro h
  have hz := coeff_top_product hp hq
  rw [h, coeff_zero] at hz
  have hq' : twistPow (degX p) (q.coeff (degX q)) ≠ 0 := by
    rw [← (twistPow (degX p)).map_zero]
    exact fun he => coeff_degX_ne_zero hq (twistPow_inj _ he)
  exact mul_ne_zero (coeff_degX_ne_zero hp) hq' hz.symm

private abbrev x : R := SkewPolynomial.X
private abbrev y : R := C Polynomial.X
private abbrev s : R := y - 1
private abbrev t : R := x - 1
private abbrev u : R := x + 1
private abbrev v : R := y + 1

private theorem xy : x * y = -(y * x) := by
  change monomial 1 (1 : P) * C Polynomial.X = _
  rw [monomial_mul_C, C_mul_X_eq_monomial, skew_phi]
  simp [twist_X, Function.iterate_one]

private theorem split_row : u * s + v * t = 1 := by
  have hK : (3 : PrimeField) = 0 := by decide
  have hP : (3 : P) = 0 := by
    rw [← map_ofNat (Polynomial.C : PrimeField →+* P) (n := 3), hK, map_zero]
  have hR : (3 : R) = 0 := by
    rw [← map_ofNat (CRingHom : P →+* R) (n := 3), hP, map_zero]
  change (x + 1) * (y - 1) + (y + 1) * (x - 1) = 1
  simp only [add_mul, mul_sub, mul_one, one_mul, xy]
  have h3 : (1 : R) + 1 + 1 = 0 := by
    convert hR using 1 <;> norm_num
  calc
    (-(y * x) + y - (x + 1)) + (y * x + x - (y + 1)) =
        1 - (1 + 1 + 1) := by abel
    _ = 1 := by rw [h3, sub_zero]

private abbrev zP : P := Polynomial.X ^ 2 - 1
private abbrev z : R := C zP

private theorem twist_zP : twist zP = zP := by
  simp [twist_X]

private theorem twistPow_zP (n : ℕ) : twistPow n zP = zP := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change twist (twistPow n zP) = zP
    rw [ih, twist_zP]

private theorem z_central (p : R) : z * p = p * z := by
  ext n
  rw [coeff_C_mul, coeff_mul_C, twistPow_zP, mul_comm]

private theorem z_ne_zero : z ≠ 0 := by
  intro h
  have hp : zP = 0 := C_eq_zero.mp h
  have he := congrArg (Polynomial.eval (0 : PrimeField)) hp
  simpa using he

private theorem z_factor : z = v * s := by
  have h : zP = (Polynomial.X + 1 : P) * (Polynomial.X - 1) := by ring
  change C zP = (y + 1) * (y - 1)
  rw [h, C_mul, C_sub, C_1, map_add, C_1]

private theorem s_ne_zero : s ≠ 0 := by
  change C Polynomial.X - 1 ≠ (0 : R)
  rw [← C_1, ← C_sub]
  intro h
  have h := C_eq_zero.mp h
  have he := congrArg (Polynomial.eval (0 : PrimeField)) h
  simpa using he

private theorem t_not_multiple : ¬ ∃ a : R, a * s = t := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun p : R => p.coeff 0) ha
  change (a * (C Polynomial.X - 1)).coeff 0 = (x - 1).coeff 0 at h
  have hs : C Polynomial.X - (1 : R) = C (Polynomial.X - 1) := by rw [C_sub, C_1]
  rw [hs, coeff_mul_C, coeff_sub] at h
  change a.coeff 0 * (Polynomial.X - 1) = (x : R).coeff 0 - (1 : R).coeff 0 at h
  have he := congrArg (Polynomial.eval (1 : PrimeField)) h
  simp at he

/-- The row splits by left multiplication on the pair of coefficients in split_row. -/
private def row : R × R →ₗ[R] R where
  toFun q := q.1 * s + q.2 * t
  map_add' p q := by change (p.1 + q.1) * s + (p.2 + q.2) * t = _; simp only [add_mul]; abel
  map_smul' a p := by change (a * p.1) * s + (a * p.2) * t = a * (p.1 * s + p.2 * t); simp [mul_add, mul_assoc]

private abbrev Witness := LinearMap.ker row

private def projectToKernel : R × R →ₗ[R] Witness :=
  (LinearMap.id - (LinearMap.toSpanSingleton R (R × R) (u, v)).comp row).codRestrict
    Witness (fun p => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
      change row p - ((row p * u) * s + (row p * v) * t) = 0
      rw [mul_assoc, mul_assoc, ← mul_add, split_row, mul_one, sub_self])

private theorem projectToKernel_apply (p : Witness) : projectToKernel p = p := by
  apply Subtype.ext
  rw [projectToKernel, LinearMap.codRestrict_apply, LinearMap.sub_apply]
  change p.val - row p.val • (u, v) = p.val
  rw [show row p.val = 0 from p.property, zero_smul, sub_zero]

private theorem witnessFinite : Module.Finite R Witness :=
  .of_surjective projectToKernel fun p => ⟨p, projectToKernel_apply p⟩

private theorem witnessProjective : Module.Projective R Witness :=
  .of_split Witness.subtype projectToKernel (LinearMap.ext projectToKernel_apply)

private def witnessZ : Witness :=
  ⟨(-(t * v), z), by
    change -(t * v) * s + z * t = 0
    rw [z_central t, z_factor]
    rw [show -(t * v) * s = -((t * v) * s) from neg_mul (t * v) s, mul_assoc, neg_add_cancel]⟩

private def witnessW : Witness := projectToKernel (0, 1)

private theorem witnessW_snd : witnessW.val.2 = 1 - t * v := by
  rw [witnessW, projectToKernel, LinearMap.codRestrict_apply, LinearMap.sub_apply]
  change 1 - (0 * s + 1 * t) * v = _
  simp

private theorem witness_snd_ne_zero {p : Witness} (hp : p ≠ 0) : p.val.2 ≠ 0 := by
  intro h
  have he : p.val.1 * s + p.val.2 * t = 0 := p.property
  rw [h, zero_mul, add_zero] at he
  have h' : p.val.1 = 0 := by
    by_contra hh
    exact product_ne_zero hh s_ne_zero he
  apply hp
  exact Subtype.ext (Prod.ext h' h)

private theorem snd_not_cyclic (g : Witness) :
    ¬ ∀ p : Witness, ∃ a : R, a * g.val.2 = p.val.2 := by
  intro h
  obtain ⟨a, ha⟩ := h witnessZ
  change a * g.val.2 = z at ha
  have hprod : a * g.val.2 ≠ 0 := ha ▸ z_ne_zero
  have ha0 : a ≠ 0 := fun e => hprod (by simp [e])
  have hg0 : g.val.2 ≠ 0 := fun e => hprod (by simp [e])
  have htop := coeff_top_product ha0 hg0
  have hn : degX g.val.2 = 0 := by
    by_contra hn
    rw [ha, coeff_C_ne_zero (by omega)] at htop
    have hm : twistPow (degX a) (g.val.2.coeff (degX g.val.2)) ≠ 0 := by
      rw [← (twistPow (degX a)).map_zero]
      exact fun he => coeff_degX_ne_zero hg0 (twistPow_inj _ he)
    exact mul_ne_zero (coeff_degX_ne_zero ha0) hm htop.symm
  let c := g.val.2.coeff 0
  have hg : g.val.2 = C c := by
    apply SkewPolynomial.ext
    intro n
    by_cases hn0 : n = 0
    · subst n
      simp [c]
    · rw [coeff_C_ne_zero hn0]
      by_contra hne
      have := le_degX hne
      omega
  obtain ⟨b, hb⟩ := h witnessW
  rw [witnessW_snd, hg] at hb
  have hw : (1 - t * v : R) = C (1 + (Polynomial.X + 1 : P)) -
      monomial 1 (twist (Polynomial.X + 1)) := by
    rw [sub_mul]
    change 1 - (monomial 1 (1 : P) * (C Polynomial.X + 1) - 1 * _) = _
    have hv : C Polynomial.X + (1 : R) = C (Polynomial.X + 1) := by rw [map_add, C_1]
    rw [hv, monomial_mul_C, skew_phi, Function.iterate_one, one_mul, one_mul]
    change 1 - (monomial 1 (twist (Polynomial.X + 1)) - (C Polynomial.X + 1)) = _
    simp only [C_add, C_1]
    abel
  rw [hw] at hb
  have h0 := congrArg (fun p : R => p.coeff 0) hb
  have h1 := congrArg (fun p : R => p.coeff 1) hb
  simp only [coeff_mul_C, coeff_sub, coeff_C_zero, coeff_monomial_succ, sub_zero] at h0
  simp only [coeff_mul_C, coeff_sub, coeff_C_succ, coeff_monomial, if_pos rfl, zero_sub] at h1
  change b.coeff 0 * c = 1 + (Polynomial.X + 1) at h0
  change b.coeff 1 * twist c = -twist (Polynomial.X + 1) at h1
  have h1' := congrArg twist h1
  rw [map_mul, map_neg, twist_twist, twist_twist] at h1'
  have hc : (b.coeff 0 + twist (b.coeff 1)) * c = 1 := by
    rw [add_mul, h0, h1']; abel
  have hs : g.val.1 * s + g.val.2 * t = 0 := g.property
  have hs' : (- (C (b.coeff 0 + twist (b.coeff 1)) * g.val.1)) * s = t := by
    have he : C (b.coeff 0 + twist (b.coeff 1)) * g.val.2 = 1 := by
      rw [hg, ← C_mul, hc, C_1]
    have hsg : -(g.val.1 * s) = g.val.2 * t := by
      exact neg_eq_iff_add_eq_zero.mpr hs
    calc
      _ = C (b.coeff 0 + twist (b.coeff 1)) * (-(g.val.1 * s)) := by
        rw [neg_mul (C (b.coeff 0 + twist (b.coeff 1)) * g.val.1) s, mul_assoc,
          mul_neg (C (b.coeff 0 + twist (b.coeff 1))) (g.val.1 * s)]
      _ = t := by rw [hsg, ← mul_assoc, he, one_mul]
  exact t_not_multiple ⟨_, hs'⟩

private theorem witnessNotFree : ¬ Module.Free R Witness := by
  intro hf
  letI := hf
  let B := Module.Free.chooseBasis R Witness
  have hz : witnessZ ≠ 0 := fun h => z_ne_zero (congrArg (fun p : Witness => p.val.2) h)
  obtain ⟨i, hi⟩ : ∃ i, B.repr witnessZ i ≠ 0 := by
    by_contra! h
    apply hz
    apply B.repr.injective
    apply Finsupp.ext
    intro j
    simpa using h j
  have hsub : ∀ j, i = j := by
    intro j
    by_contra hij
    have he : (B j).val.2 • witnessZ = z • B j := by
      by_contra hh
      have hn := witness_snd_ne_zero (sub_ne_zero.mpr hh)
      apply hn
      change (B j).val.2 * z - z * (B j).val.2 = 0
      rw [z_central, sub_self]
    have h := congrArg (fun p : Witness => B.repr p i) he
    have he' : (B j).val.2 * B.repr witnessZ i = 0 := by
      simpa [Finsupp.smul_apply, Finsupp.single_eq_of_ne hij] using h
    exact product_ne_zero (witness_snd_ne_zero (B.ne_zero j)) hi he'
  apply snd_not_cyclic (B i)
  intro p
  have he : p = B.repr p i • B i := by
    apply B.repr.injective
    apply Finsupp.ext
    intro j
    obtain rfl := hsub j
    simp [Finsupp.smul_apply]
  exact ⟨B.repr p i, (congrArg (fun q : Witness => q.val.2) he).symm⟩

section InputAlgebra

open OMA.S_mo_405674
open scoped DirectSum

universe u v

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]

private abbrev D (F : Type v) := TrivSqZeroExt F F
private abbrev A (F : Type v) := TrivSqZeroExt (D F) (D F)

private instance splitRing (F : Type v) [Field F] : CommRing (A F) :=
  inferInstanceAs (CommRing (TrivSqZeroExt (D F) (D F)))

private instance splitAlgebra : Algebra K (A F) :=
  inferInstanceAs (Algebra K (TrivSqZeroExt (D F) (D F)))

private def fromCoords (r a b c : F) : (A F) := ((r, a), (b, c))
private abbrev c0 (p : (A F)) : F := p.fst.fst
private abbrev c1 (p : (A F)) : F := p.fst.snd
private abbrev c2 (p : (A F)) : F := p.snd.fst
private abbrev c3 (p : (A F)) : F := p.snd.snd

private theorem coords_ext {p q : (A F)}
    (h0 : c0 p = c0 q) (h1 : c1 p = c1 q) (h2 : c2 p = c2 q) (h3 : c3 p = c3 q) : p = q :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h0 h1) (TrivSqZeroExt.ext h2 h3)

private theorem c0_mul (p q : (A F)) : c0 (p * q) = c0 p * c0 q := rfl

private theorem c1_mul (p q : (A F)) :
    c1 (p * q) = c0 p * c1 q + c1 p * c0 q := rfl

private theorem c2_mul (p q : (A F)) :
    c2 (p * q) = c0 p * c2 q + c2 p * c0 q := rfl

private theorem c3_mul (p q : (A F)) :
    c3 (p * q) = c0 p * c3 q + c1 p * c2 q + c2 p * c1 q + c3 p * c0 q := by
  change (c0 p * c3 q + c1 p * c2 q) + (c2 p * c1 q + c3 p * c0 q) = _
  ring

private def a : (A F) := fromCoords 0 1 0 0
private def b : (A F) := fromCoords 0 0 1 0
private def ab : (A F) := fromCoords 0 0 0 1

private def coordsEquiv : (A F) ≃ₗ[K] F × F × F × F where
  toFun p := (c0 p, c1 p, c2 p, c3 p)
  invFun p := fromCoords p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv _ := coords_ext rfl rfl rfl rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem aFinite [Module.Finite K F] : Module.Finite K (A F) := .equiv coordsEquiv.symm

private theorem aLocal : IsLocalRing (A F) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro p
  simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self (c0 p)

private def grade (K : Type u) [Field K] [Algebra K F] (n : ℕ) : Submodule K (A F) where
  carrier := {p | (0 ≠ n → c0 p = 0) ∧ (1 ≠ n → c1 p = 0) ∧
                    (1 ≠ n → c2 p = 0) ∧ (2 ≠ n → c3 p = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  add_mem' := by
    rintro p q ⟨hp0, hp1, hp2, hp3⟩ ⟨hq0, hq1, hq2, hq3⟩
    exact ⟨fun h => by change c0 p + c0 q = _; simp [hp0 h, hq0 h],
           fun h => by change c1 p + c1 q = _; simp [hp1 h, hq1 h],
           fun h => by change c2 p + c2 q = _; simp [hp2 h, hq2 h],
           fun h => by change c3 p + c3 q = _; simp [hp3 h, hq3 h]⟩
  smul_mem' := by
    rintro r p ⟨hp0, hp1, hp2, hp3⟩
    exact ⟨fun h => by change r • c0 p = _; simp [hp0 h],
           fun h => by change r • c1 p = _; simp [hp1 h],
           fun h => by change r • c2 p = _; simp [hp2 h],
           fun h => by change r • c3 p = _; simp [hp3 h]⟩

private local instance gradedMonoid : SetLike.GradedMonoid (grade K (F := F)) where
  one_mem := ⟨fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul_mem := by
    rintro n m p q ⟨hp0, hp1, hp2, hp3⟩ ⟨hq0, hq1, hq2, hq3⟩
    have hterm {i j : ℕ} {r s : F} (hr : i ≠ n → r = 0) (hs : j ≠ m → s = 0)
        (h : i + j ≠ n + m) : r * s = 0 := by
      by_cases hi : i = n
      · rw [hs (by omega), mul_zero]
      · rw [hr hi, zero_mul]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact hterm hp0 hq0 h
    · rw [c1_mul, hterm hp0 hq1 h, hterm hp1 hq0 h, zero_add]
    · rw [c2_mul, hterm hp0 hq2 h, hterm hp2 hq0 h, zero_add]
    · rw [c3_mul, hterm hp0 hq3 h, hterm hp1 hq2 h, hterm hp2 hq1 h, hterm hp3 hq0 h]
      simp

private def piece (n : ℕ) (p : (A F)) : (A F) :=
  fromCoords (if 0 = n then c0 p else 0) (if 1 = n then c1 p else 0)
    (if 1 = n then c2 p else 0) (if 2 = n then c3 p else 0)

private theorem piece_mem (n : ℕ) (p : (A F)) : piece n p ∈ (grade K (F := F)) n := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    change (if _ = n then _ else 0) = 0 <;> exact if_neg h

private def component (n : ℕ) : (A F) →+ (grade K (F := F)) n where
  toFun p := ⟨piece n p, piece_mem n p⟩
  map_zero' := by
    apply Subtype.ext
    apply coords_ext <;> change (if _ = n then 0 else 0 : F) = 0 <;> split <;> rfl
  map_add' p q := by
    apply Subtype.ext
    apply coords_ext <;> change (if _ = n then _ else 0) =
      (if _ = n then _ else 0) + (if _ = n then _ else 0) <;>
      split <;> first | rfl | exact (add_zero (0 : F)).symm

private theorem component_same (n : ℕ) (p : (grade K (F := F)) n) : (component (K := K)) n p = p := by
  obtain ⟨p, hp0, hp1, hp2, hp3⟩ := p
  apply Subtype.ext
  apply coords_ext <;> change (if _ = n then _ else 0) = _ <;>
    split <;> simp_all

private theorem component_diff {m n : ℕ} (hmn : m ≠ n) (p : (grade K (F := F)) m) :
    (component (K := K)) n (p : A F) = 0 := by
  obtain ⟨p, hp0, hp1, hp2, hp3⟩ := p
  apply Subtype.ext
  apply coords_ext <;> change (if _ = n then _ else 0) = 0 <;>
    split <;> first | rfl | simp_all [Ne.symm hmn]

private def decom : (A F) →+ ⨁ n, (grade K (F := F)) n :=
  (DirectSum.of (fun n => (grade K (F := F)) n) 0).comp ((component (K := K)) 0) +
  (DirectSum.of (fun n => (grade K (F := F)) n) 1).comp ((component (K := K)) 1) +
  (DirectSum.of (fun n => (grade K (F := F)) n) 2).comp ((component (K := K)) 2)

private theorem decom_left : (DirectSum.coeAddMonoidHom (grade K (F := F))).comp (decom (K := K)) = .id (A F) := by
  ext p : 1
  change DirectSum.coeAddMonoidHom (grade K (F := F))
    (DirectSum.of (fun n => (grade K (F := F)) n) 0 ((component (K := K)) 0 p) +
     DirectSum.of (fun n => (grade K (F := F)) n) 1 ((component (K := K)) 1 p) +
     DirectSum.of (fun n => (grade K (F := F)) n) 2 ((component (K := K)) 2 p)) = p
  simp only [map_add, DirectSum.coeAddMonoidHom_of]
  apply coords_ext <;> first
    | change c0 p + 0 + 0 = c0 p; simp
    | change 0 + c1 p + 0 = c1 p; simp
    | change 0 + c2 p + 0 = c2 p; simp
    | change 0 + 0 + c3 p = c3 p; simp

private theorem decom_right : decom.comp (DirectSum.coeAddMonoidHom (grade K (F := F))) = .id _ := by
  apply DirectSum.addHom_ext
  intro n p
  change (decom (K := K)) (DirectSum.coeAddMonoidHom (grade K (F := F)) (DirectSum.of _ n p)) = DirectSum.of _ n p
  rw [DirectSum.coeAddMonoidHom_of]
  rcases n with _ | _ | _ | n
  · simp [decom, component_same, component_diff]
  · simp [decom, component_same, component_diff]
  · simp [decom, component_same, component_diff]
  · have hp : p = 0 := by
      obtain ⟨p, hp0, hp1, hp2, hp3⟩ := p
      apply Subtype.ext
      exact coords_ext (hp0 (by omega)) (hp1 (by omega)) (hp2 (by omega)) (hp3 (by omega))
    simp [hp]

private instance aGraded : GradedAlgebra (R := K) (A := A F) (grade K (F := F)) where
  toGradedMonoid := gradedMonoid
  toDecomposition := DirectSum.Decomposition.ofAddHom (grade K (F := F)) (decom (K := K)) decom_left decom_right

private def trace (e : K ≃+* F)
    (he : ∀ r : K, algebraMap K F r = e r) : (A F) →ₗ[K] K where
  toFun p := e.symm (c3 p)
  map_add' p q := by
    change e.symm (c3 p + c3 q) = _
    exact map_add e.symm _ _
  map_smul' r p := by
    change e.symm (r • c3 p) = r * e.symm (c3 p)
    rw [Algebra.smul_def, he, map_mul, RingEquiv.symm_apply_apply]

private theorem aFrobenius (e : K ≃+* F)
    (he : ∀ r : K, algebraMap K F r = e r) : IsFrobenius (k := K) (A := A F) := by
  have hC (p q : (A F)) : e (trace e he (p * q)) =
      c0 p * c3 q + c1 p * c2 q + c2 p * c1 q + c3 p * c0 q :=
    (e.apply_symm_apply _).trans (c3_mul p q)
  refine ⟨trace e he, ?_, ?_⟩
  · intro p hp
    apply coords_ext
    · change c0 p = (0 : F)
      have h := congrArg e (hp ab); rw [hC, map_zero] at h
      change c0 p * 1 + c1 p * 0 + c2 p * 0 + c3 p * 0 = 0 at h
      simpa using h
    · change c1 p = (0 : F)
      have h := congrArg e (hp b); rw [hC, map_zero] at h
      change c0 p * 0 + c1 p * 1 + c2 p * 0 + c3 p * 0 = 0 at h
      simpa using h
    · change c2 p = (0 : F)
      have h := congrArg e (hp a); rw [hC, map_zero] at h
      change c0 p * 0 + c1 p * 0 + c2 p * 1 + c3 p * 0 = 0 at h
      simpa using h
    · have h := congrArg e (hp 1)
      rw [mul_one, map_zero] at h
      exact (e.apply_symm_apply _).symm.trans h
  · intro q hq
    have hc (p : (A F)) : trace e he (q * p) = 0 := by rw [mul_comm q p]; exact hq p
    apply coords_ext
    · change c0 q = (0 : F)
      have h := congrArg e (hc ab); rw [hC, map_zero] at h
      change c0 q * 1 + c1 q * 0 + c2 q * 0 + c3 q * 0 = 0 at h
      simpa using h
    · change c1 q = (0 : F)
      have h := congrArg e (hc b); rw [hC, map_zero] at h
      change c0 q * 0 + c1 q * 1 + c2 q * 0 + c3 q * 0 = 0 at h
      simpa using h
    · change c2 q = (0 : F)
      have h := congrArg e (hc a); rw [hC, map_zero] at h
      change c0 q * 0 + c1 q * 0 + c2 q * 1 + c3 q * 0 = 0 at h
      simpa using h
    · have h := congrArg e (hc 1)
      rw [mul_one, map_zero] at h
      exact (e.apply_symm_apply _).symm.trans h

private def sign (F : Type v) [Field F] (i : ℕ) : F := (-1) ^ i

private theorem sign_succ (i : ℕ) : sign F (i + 1) = -sign F i := by
  simp [sign, pow_succ]

private theorem sign_mul_self (i : ℕ) : sign F i * sign F i = 1 := by
  simp [sign, ← mul_pow]

private abbrev Term (F : Type v) (n : ℕ) := Fin (n + 1) → (A F)

private def diff (n : ℕ) : Term F (n + 1) →ₗ[A F] Term F n where
  toFun p i := p i.succ * a + (sign F i.val • p i.castSucc) * b
  map_add' p q := by
    funext i
    change (p i.succ + q i.succ) * a + (sign F i.val • (p i.castSucc + q i.castSucc)) * b =
      (p i.succ * a + (sign F i.val • p i.castSucc) * b) +
        (q i.succ * a + (sign F i.val • q i.castSucc) * b)
    simp only [add_mul, smul_add]
    abel
  map_smul' r p := by
    funext i
    change (r * p i.succ) * a + (sign F i.val • (r * p i.castSucc)) * b =
      r * (p i.succ * a + (sign F i.val • p i.castSucc) * b)
    rw [← mul_smul_comm (sign F i.val) r, mul_assoc r, mul_assoc r, mul_add]

private theorem diff_apply (n : ℕ) (p : Term F (n + 1)) (i : Fin (n + 1)) :
    diff n p i = fromCoords 0 (c0 (p i.succ)) (sign F i.val * c0 (p i.castSucc))
        (c2 (p i.succ) + sign F i.val * c1 (p i.castSucc)) := by
  let q := p i.succ
  let r := sign F i.val • p i.castSucc
  have ha : q * a = fromCoords 0 (c0 q) 0 (c2 q) := by
    apply coords_ext
    · rw [c0_mul]; change c0 q * 0 = 0; simp
    · rw [c1_mul]; change c0 q * 1 + c1 q * 0 = c0 q; simp
    · rw [c2_mul]; change c0 q * 0 + c2 q * 0 = 0; simp
    · rw [c3_mul]; change c0 q * 0 + c1 q * 0 + c2 q * 1 + c3 q * 0 = c2 q; simp
  have hb : r * b = fromCoords 0 0 (c0 r) (c1 r) := by
    apply coords_ext
    · rw [c0_mul]; change c0 r * 0 = 0; simp
    · rw [c1_mul]; change c0 r * 0 + c1 r * 0 = 0; simp
    · rw [c2_mul]; change c0 r * 1 + c2 r * 0 = c0 r; simp
    · rw [c3_mul]; change c0 r * 0 + c1 r * 1 + c2 r * 0 + c3 r * 0 = c1 r; simp
  change q * a + r * b = _
  rw [ha, hb]
  apply coords_ext
  · exact add_zero _
  · exact add_zero _
  · exact zero_add _
  · rfl

private theorem diff_c0 (n : ℕ) (p : Term F (n + 1)) (i : Fin (n + 1)) :
    c0 (diff n p i) = 0 := by rw [diff_apply]; rfl

private theorem diff_c1 (n : ℕ) (p : Term F (n + 1)) (i : Fin (n + 1)) :
    c1 (diff n p i) = c0 (p i.succ) := by rw [diff_apply]; rfl

private theorem diff_c2 (n : ℕ) (p : Term F (n + 1)) (i : Fin (n + 1)) :
    c2 (diff n p i) = sign F i.val * c0 (p i.castSucc) := by rw [diff_apply]; rfl

private theorem diff_c3 (n : ℕ) (p : Term F (n + 1)) (i : Fin (n + 1)) :
    c3 (diff n p i) = c2 (p i.succ) + sign F i.val * c1 (p i.castSucc) := by rw [diff_apply]; rfl

private theorem diff_squared (n : ℕ) (p : Term F (n + 2)) :
    diff n (diff (n + 1) p) = 0 := by
  funext i
  apply coords_ext
  · exact diff_c0 _ _ _
  · rw [diff_c1, diff_c0]; rfl
  · rw [diff_c2, diff_c0, mul_zero]; rfl
  · rw [diff_c3, diff_c2, diff_c1]
    have hi : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    rw [hi]
    change sign F (i.val + 1) * c0 (p i.castSucc.succ) +
      sign F i.val * c0 (p i.castSucc.succ) = 0
    rw [sign_succ, neg_mul, neg_add_cancel]

/-- Construct a preimage from the constant and mixed coordinates of a cycle. -/
private theorem diff_preimage (n : ℕ) (p : Term F n)
    (h0 : ∀ i, c0 (p i) = 0)
    (h12 : ∀ i : Fin n, c2 (p i.succ) = sign F i.succ.val * c1 (p i.castSucc)) :
    ∃ q : Term F (n + 1), diff n q = p := by
  let q : Term F (n + 1) := Fin.cases (fromCoords (c2 (p 0)) 0 0 0) fun i =>
    fromCoords (c1 (p i)) 0 (c3 (p i)) 0
  refine ⟨q, ?_⟩
  funext i
  apply coords_ext
  · rw [diff_c0, h0]
  · rw [diff_c1]
    rfl
  · rw [diff_c2]
    cases i using Fin.cases with
    | zero =>
      have hi : (0 : Fin (n + 1)).castSucc = 0 := Fin.ext rfl
      rw [hi]
      change (sign F 0) * c2 (p 0) = c2 (p 0)
      simp [sign]
    | succ i =>
      have hi : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
      rw [hi, h12]
      rfl
  · rw [diff_c3]
    have h : ∀ j, c1 (q j) = 0 := by
      intro j
      cases j using Fin.cases <;> rfl
    rw [h, mul_zero, add_zero]
    rfl

private theorem diff_exact (n : ℕ) : Function.Exact (diff (F := F) (n + 1)) (diff n) := by
  intro p
  constructor
  · intro hp
    have h0 (i : Fin (n + 2)) : c0 (p i) = 0 := by
      cases i using Fin.cases with
      | zero =>
        have h := congrArg (fun q : Term F n => c2 (q 0)) hp
        rw [diff_c2] at h
        have hi : (0 : Fin (n + 1)).castSucc = 0 := Fin.ext rfl
        rw [hi] at h
        change sign F 0 * c0 (p 0) = 0 at h
        simpa [sign] using h
      | succ i =>
        have h := congrArg (fun q : Term F n => c1 (q i)) hp
        rw [diff_c1] at h
        exact h
    have h12 (i : Fin (n + 1)) :
        c2 (p i.succ) = sign F i.succ.val * c1 (p i.castSucc) := by
      have h := congrArg (fun q : Term F n => c3 (q i)) hp
      rw [diff_c3] at h
      change c2 (p i.succ) + sign F i.val * c1 (p i.castSucc) = 0 at h
      change c2 (p i.succ) = sign F (i.val + 1) * c1 (p i.castSucc)
      rw [sign_succ, neg_mul]
      exact eq_neg_of_add_eq_zero_left h
    exact diff_preimage (n + 1) p h0 h12
  · rintro ⟨q, rfl⟩
    exact diff_squared n q

private theorem projZero_component (p : (A F)) :
    GradedRing.projZeroRingHom' (grade K (F := F)) p = (component (K := K)) 0 p := by
  change (decom (K := K)) p 0 = _
  simp [decom, DirectSum.add_apply, DirectSum.of_eq_of_ne]

private def gradeZeroEquiv : (grade K (F := F)) 0 ≃+* F where
  toFun p := c0 p.val
  invFun r := ⟨fromCoords r 0 0 0, ⟨fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  left_inv p := by
    apply Subtype.ext
    obtain ⟨p, hp0, hp1, hp2, hp3⟩ := p
    exact coords_ext rfl (hp1 (by decide)).symm (hp2 (by decide)).symm (hp3 (by decide)).symm
  right_inv _ := rfl
  map_mul' p q := c0_mul p.val q.val
  map_add' _ _ := rfl

private local instance residueModule : Module (A F) (grade K (F := F) 0) :=
  OMA.S_mo_405674.degreeZeroModule (k := K) (A := A F) (grade K (F := F))

private def aug : Term F 0 →ₗ[A F] (grade K (F := F)) 0 :=
  (LinearMap.toSpanSingleton (A F) ((grade K (F := F)) 0) (1 : (grade K (F := F)) 0)).comp (LinearMap.proj 0)

private theorem aug_apply (p : Term F 0) : (aug (K := K)) p = (component (K := K)) 0 (p 0) := by
  change GradedRing.projZeroRingHom' (grade K (F := F)) (p 0) * 1 = _
  rw [mul_one, projZero_component]

private theorem aug_surjective : Function.Surjective (aug (K := K) (F := F)) := by
  intro p
  refine ⟨fun _ => (p : A F), ?_⟩
  rw [aug_apply, component_same]

private theorem aug_exact : Function.Exact (diff (F := F) 0) (aug (K := K)) := by
  intro p
  rw [aug_apply]
  constructor
  · intro h
    refine diff_preimage 0 p ?_ (fun i => i.elim0)
    intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact congrArg (fun q : (grade K (F := F)) 0 => c0 q.val) h
  · rintro ⟨q, rfl⟩
    apply gradeZeroEquiv.injective
    change c0 (diff 0 q 0) = 0
    exact diff_c0 _ _ _

private theorem aKoszul : IsKoszul (k := K) (A := A F) (grade K (F := F)) := by
  refine ⟨?_, fun n => n + 1, diff, (aug (K := K)), aug_surjective, aug_exact, diff_exact, ?_⟩
  · intro p hp
    have h : gradeZeroEquiv p ≠ 0 := fun h => hp (gradeZeroEquiv.injective (by simpa using h))
    simpa using (isUnit_iff_ne_zero.mpr h).map (gradeZeroEquiv (K := K)).symm
  · intro n i j
    rw [diff_apply]
    refine ⟨fun _ => rfl, fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ => ?_⟩
    have h1 (k : Fin (n + 2)) : c1 (Pi.single (M := fun _ : Fin (n + 2) => A F) i 1 k) = 0 := by
      by_cases hk : k = i
      · subst k; rw [Pi.single_eq_same]; rfl
      · rw [Pi.single_eq_of_ne hk]; rfl
    have h2 (k : Fin (n + 2)) : c2 (Pi.single (M := fun _ : Fin (n + 2) => A F) i 1 k) = 0 := by
      by_cases hk : k = i
      · subst k; rw [Pi.single_eq_same]; rfl
      · rw [Pi.single_eq_of_ne hk]; rfl
    change c2 (Pi.single (M := fun _ : Fin (n + 2) => A F) i 1 j.succ) + sign F j.val * c1 (Pi.single (M := fun _ : Fin (n + 2) => A F) i 1 j.castSucc) = 0
    rw [h1, h2, mul_zero, add_zero]

private def triangle : ℕ → ℕ
  | 0 => 0
  | n + 1 => triangle n + n

private theorem triangle_add (s r : ℕ) :
    triangle (s + r) = triangle s + triangle r + s * r := by
  induction r with
  | zero => simp [triangle]
  | succ r ih =>
      rw [Nat.add_succ, triangle, triangle, ih, Nat.mul_succ]
      omega

private def bidegreeIndex (s t n : ℕ) (i : Fin (n + 1)) : Fin (n + (s + t) + 1) :=
  ⟨i.val + s, by omega⟩

private def bidegreeExponent (s t n i : ℕ) :=
  s * i + t * n + triangle s + triangle t

/-- A representative of the Ext class in bidegree (s,t), acting in every resolution degree. -/
private def bidegree (s t : ℕ) (z : F) (n : ℕ) :
    Term F (n + (s + t)) →ₗ[A F] Term F n where
  toFun p i := (z * sign F (bidegreeExponent s t n i.val)) • p (bidegreeIndex s t n i)
  map_add' p q := funext fun i => smul_add _ _ _
  map_smul' r p := funext fun i => (mul_smul_comm _ r _).symm

private theorem bidegree_apply (s t : ℕ) (z : F) (n : ℕ)
    (p : Term F (n + (s + t))) (i : Fin (n + 1)) :
    bidegree s t z n p i =
      (z * sign F (bidegreeExponent s t n i.val)) • p (bidegreeIndex s t n i) := rfl

private theorem bidegree_diff (s t : ℕ) (z : F) (n : ℕ)
    (p : Term F (n + 1 + (s + t))) :
    diff n (bidegree s t z (n + 1) p) =
      sign F (s + t) • bidegree s t z n
        (diff (n + (s + t)) (fun i => p (Fin.cast (by omega) i))) := by
  funext i
  simp only [diff, LinearMap.coe_mk, AddHom.coe_mk, bidegree_apply, Pi.smul_apply,
    smul_add, ← smul_mul_assoc, smul_smul]
  have h1 : bidegreeIndex s t (n + 1) i.succ =
      Fin.cast (by omega) (bidegreeIndex s t n i).succ := Fin.ext (by simp [bidegreeIndex]; omega)
  have h2 : bidegreeIndex s t (n + 1) i.castSucc =
      Fin.cast (by omega) (bidegreeIndex s t n i).castSucc := Fin.ext rfl
  rw [h1, h2]
  apply congrArg₂ (· + ·)
  · have he : s * (i.val + 1) + t * (n + 1) + triangle s + triangle t =
        s + t + (s * i.val + t * n + triangle s + triangle t) := by ring
    simp only [bidegreeExponent, Fin.val_succ, sign]
    rw [mul_left_comm, ← pow_add, he]
  · have he : i.val + (s * i.val + t * (n + 1) + triangle s + triangle t) + (s + s) =
        s + t + (s * i.val + t * n + triangle s + triangle t) + (i.val + s) := by ring
    have hs : (-1 : F) ^ (s + s) = 1 := by
      rw [pow_add, ← mul_pow]; simp
    simp only [bidegreeExponent, bidegreeIndex, Fin.val_castSucc, sign]
    have he' : (-1 : F) ^ i.val * (z * (-1) ^
          (s * i.val + t * (n + 1) + triangle s + triangle t)) =
        z * (-1) ^ (i.val + (s * i.val + t * (n + 1) + triangle s + triangle t)) := by
      rw [mul_left_comm, ← pow_add]
    rw [he']
    have he'' : (-1 : F) ^ (s + t) * (z * (-1) ^
          (s * i.val + t * n + triangle s + triangle t) * (-1) ^ (i.val + s)) =
        z * (-1) ^ (s + t + (s * i.val + t * n + triangle s + triangle t) +
          (i.val + s)) := by
      simp only [pow_add]
      ac_rfl
    rw [he'', ← he, pow_add _ _ (s+s), hs, mul_one]

private theorem bidegree_comp (s t r l : ℕ) (z w : F) (n : ℕ)
    (p : Term F (n + (r + l) + (s + t))) :
    bidegree r l w n (bidegree s t z (n + (r + l)) p) =
      bidegree (s + r) (t + l) (sign F (t * r) * z * w) n
        (fun i => p (Fin.cast (by omega) i)) := by
  funext i
  simp only [bidegree_apply, smul_smul]
  have hi : bidegreeIndex s t (n + (r + l)) (bidegreeIndex r l n i) =
      Fin.cast (by omega) (bidegreeIndex (s + r) (t + l) n i) := Fin.ext (by
    simp [bidegreeIndex]; omega)
  rw [hi]
  congr 1
  simp only [bidegreeExponent, bidegreeIndex, triangle_add, sign]
  have he : (r * i.val + l * n + triangle r + triangle l) +
        (s * (i.val + r) + t * (n + (r + l)) + triangle s + triangle t) =
      t * r + ((s + r) * i.val + (t + l) * n +
        (triangle s + triangle r + s * r) + (triangle t + triangle l + t * l)) := by ring
  rw [show (w * (-1 : F) ^ (r * i.val + l * n + triangle r + triangle l)) *
        (z * (-1 : F) ^ (s * (i.val + r) + t * (n + (r + l)) + triangle s + triangle t)) =
      z * w * ((-1 : F) ^ (r * i.val + l * n + triangle r + triangle l) *
        (-1 : F) ^ (s * (i.val + r) + t * (n + (r + l)) + triangle s + triangle t)) by ac_rfl]
  rw [← pow_add, he, pow_add]
  ac_rfl

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

private abbrev residue (K : Type u) [Field K] [Algebra K F] : ModuleCat.{v} (A F) :=
  ModuleCat.of (A F) (grade K (F := F) 0)

private abbrev resComplex : ChainComplex (ModuleCat.{v} (A F)) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of (A F) (Term F n))
    (fun n => ModuleCat.ofHom (diff n)) (fun n => ModuleCat.hom_ext (by
      apply LinearMap.ext
      exact diff_squared n))

private theorem resComplex_d (n : ℕ) :
    (resComplex (F := F)).d (n + 1) n = ModuleCat.ofHom (diff n) :=
  ChainComplex.of_d (fun n => ModuleCat.of (A F) (Term F n))
    (fun n => ModuleCat.ofHom (diff n)) n

private theorem resComplex_exact (n : ℕ) :
    (resComplex (F := F)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  change Function.Exact (resComplex (F := F) |>.d ((n + 1) + 1) (n + 1))
    (resComplex (F := F) |>.d (n + 1) n)
  rw [resComplex_d (n + 1), resComplex_d n]
  exact diff_exact n

private def resAugmentation :
    resComplex (F := F) ⟶ (ChainComplex.single₀ _).obj (residue K (F := F)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (aug (K := K)), by
    rw [show (resComplex (F := F)).d 1 0 = ModuleCat.ofHom (diff 0) from resComplex_d 0]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    exact (aug_exact (K := K) _).2 ⟨p, rfl⟩⟩

private def augShortComplex : ShortComplex (ModuleCat.{v} (A F)) :=
  ShortComplex.mk (ModuleCat.ofHom (diff (F := F) 0)) (ModuleCat.ofHom (aug (K := K))) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    exact (aug_exact (K := K) _).2 ⟨p, rfl⟩)

private def resolution : ProjectiveResolution (residue K (F := F)) where
  complex := resComplex
  π := resAugmentation
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso (S₂ := augShortComplex (K := K) (F := F)) ?_).2 ⟨?_, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by
              change ModuleCat.ofHom (diff 0) = (resComplex (F := F)).d 1 0
              exact (resComplex_d 0).symm)
            (by
              change ModuleCat.ofHom (aug (K := K) (F := F)) =
                (resAugmentation (K := K) (F := F)).f 0
              exact (ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := resComplex (F := F)) (X := residue K (F := F)) _ _).symm)
        · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
            (aug_exact (K := K))
        · exact (ModuleCat.epi_iff_surjective _).mpr (aug_surjective (K := K))
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact resComplex_exact n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

section Transport

variable {C : Type*} [Category C] [HasShift C ℤ] {J X : C}

private def transportShifted (e : J ≅ X) {n : ℤ} (f : ShiftedHom J J n) :
    ShiftedHom X X n :=
  e.inv ≫ f ≫ e.hom⟦n⟧'

private theorem transportShifted_comp (e : J ≅ X)
    {a b c : ℤ} (h : b + a = c)
    (f : ShiftedHom J J a) (g : ShiftedHom J J b) :
    (transportShifted e f).comp (transportShifted e g) h =
      transportShifted e (f.comp g h) := by
  simp only [transportShifted, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (e.hom⟦a⟧') (e.inv⟦a⟧'), ← Functor.map_comp,
    Iso.hom_inv_id]
  rw [(shiftFunctor C a).map_id J, Category.id_comp, ← NatTrans.naturality]
  rfl

end Transport

section ExtLifts

variable {C : Type*} [Category C] [Abelian C] [HasExt C]
  [HasDerivedCategory C] {X : C} (res : ProjectiveResolution X)

private def derivedResolutionIso :
    DerivedCategory.Q.obj res.cochainComplex ≅ (DerivedCategory.singleFunctor C 0).obj X :=
  asIso (DerivedCategory.Q.map res.π') ≪≫ (DerivedCategory.singleFunctorIsoCompQ C 0).symm.app X

private def liftedExt {n : ℕ} (f : ShiftedHom res.cochainComplex res.cochainComplex (n : ℤ)) :
    Ext X X n :=
  Ext.homEquiv.symm (transportShifted (derivedResolutionIso res) (ShiftedHom.map f DerivedCategory.Q))

private theorem liftedExt_comp {a b c : ℕ} (h : a + b = c)
    (f : ShiftedHom res.cochainComplex res.cochainComplex (a : ℤ))
    (g : ShiftedHom res.cochainComplex res.cochainComplex (b : ℤ)) :
    (liftedExt res f).comp (liftedExt res g) h =
      liftedExt res (f.comp g (by omega)) := by
  apply Ext.ext
  rw [Ext.comp_hom]
  simp only [liftedExt, Ext.hom, Equiv.apply_symm_apply, ShiftedHom.map_comp]
  exact transportShifted_comp _ _ _ _

private theorem liftedExt_cocycle {n : ℕ}
    (z : Cocycle res.cochainComplex res.cochainComplex (n : ℤ)) :
    liftedExt res (Cocycle.equivHomShift.symm z) =
      res.extEquivCohomologyClass.symm (.mk (z.postcomp res.π')) := by
  apply Ext.ext
  rw [ProjectiveResolution.extEquivCohomologyClass_symm_mk_hom,
    Cocycle.equivHomShift_symm_postcomp,
    ← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl, ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp,
    liftedExt, Ext.hom, Equiv.apply_symm_apply, transportShifted, derivedResolutionIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, asIso_hom, asIso_inv,
    Category.assoc, Functor.map_comp]
  rfl

end ExtLifts

section EvaluateLift

variable {C : Type*} [Category C] [Abelian C] [HasExt C]
  [HasDerivedCategory C] {X : C} (res : ProjectiveResolution X)

private theorem liftedExt_extMk {n : ℕ}
    (z : Cocycle res.cochainComplex res.cochainComplex (n : ℤ))
    (f : res.complex.X n ⟶ X) (hf : res.complex.d (n + 1) n ≫ f = 0)
    (h : (z : Cochain _ _ (n : ℤ)).v (- (n : ℤ)) 0 (by omega) ≫
        (res.cochainComplexXIso 0 0 rfl).hom ≫
        res.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (.down ℕ) 0 X).hom =
      (res.cochainComplexXIso (- (n : ℤ)) n rfl).hom ≫ f) :
    liftedExt res (Cocycle.equivHomShift.symm z) = res.extMk f (n + 1) rfl hf := by
  rw [liftedExt_cocycle, ProjectiveResolution.extMk]
  congr 2
  apply Subtype.ext
  apply (Cochain.toSingleEquiv (p := -(n : ℤ)) (q := 0) (n := (n : ℤ)) (by omega)).injective
  rw [Cocycle.toSingleMk_coe, Cochain.toSingleEquiv_toSingleMk]
  let W := res.cochainComplex
  let zz : Cochain W W (n : ℤ) := (z : Cochain res.cochainComplex res.cochainComplex (n : ℤ))
  change (zz.comp (Cochain.ofHom res.π') (add_zero _)).v
    (- (n : ℤ)) 0 (by omega) ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom = _
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, res.π'_f_zero]
  let p := zz.v (- (n : ℤ)) 0 (by omega)
  let i := HomologicalComplex.singleObjXSelf (.up ℤ) 0 X
  let a := (res.cochainComplexXIso 0 0 rfl).hom
  let b : res.complex.X 0 ⟶ X := res.π.f 0
  change (p ≫ a ≫ b ≫ i.inv) ≫ i.hom = _
  calc
    _ = p ≫ a ≫ b := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by
      change p ≫ a ≫ b ≫ 𝟙 X = _ at h
      simpa only [Category.comp_id] using h

private theorem extMk_zero_degree_injective
    (f : res.complex.X 0 ⟶ X) (hf : res.complex.d 1 0 ≫ f = 0)
    (h : res.extMk f 1 rfl hf = 0) : f = 0 := by
  have he := congrArg (res.extEquivCohomologyClass (n := 0) (Y := X)) h
  rw [ProjectiveResolution.extEquivCohomologyClass_extMk,
    ProjectiveResolution.extEquivCohomologyClass_zero,
    CohomologyClass.mk_eq_zero_iff, Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by decide)] at he
  obtain ⟨g, hg⟩ := he
  have hz := CochainComplex.isZero_of_isStrictlyLE res.cochainComplex 0 1 (by decide)
  change res.cochainComplex.d 0 1 ≫ g = _ at hg
  have hd : res.cochainComplex.d 0 1 = 0 := hz.eq_of_tgt _ _
  rw [hd, Limits.zero_comp] at hg
  exact (cancel_epi (res.cochainComplexXIso 0 0 rfl).hom).mp (by simpa using hg.symm)

end EvaluateLift

private local instance moduleDerived : HasDerivedCategory (ModuleCat.{v} (A F)) :=
  HasDerivedCategory.standard _

private abbrev Res {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] :=
  resolution (K := K) (F := F)

private theorem diff_comp_hom {n : ℕ}
    (f : (Res (K := K) (F := F)).complex.X n ⟶ residue K (F := F)) :
    (Res (K := K) (F := F)).complex.d (n + 1) n ≫ f = 0 := by
  change (resComplex (F := F)).d (n + 1) n ≫ f = 0
  rw [resComplex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change f.hom (diff n p) = 0
  let e := LinearEquiv.piRing (A F) (grade K (F := F) 0) (Fin (n + 1)) ℕ
  let f' : Term F n →ₗ[A F] grade K (F := F) 0 := f.hom
  change f' (diff n p) = 0
  calc
    f' (diff n p) = e.symm (e f') (diff n p) :=
      DFunLike.congr_fun (e.symm_apply_apply f').symm _
    _ = 0 := ?_
  dsimp only [e]
  rw [LinearEquiv.piRing_symm_apply]
  apply Finset.sum_eq_zero
  intro i _
  change GradedRing.projZeroRingHom' (grade K (F := F)) (diff n p i) * _ = 0
  have hz : GradedRing.projZeroRingHom' (grade K (F := F)) (diff n p i) = 0 := by
    rw [projZero_component]
    apply (gradeZeroEquiv (K := K)).injective
    change c0 (diff n p i) = 0
    exact diff_c0 n p i
  rw [hz, zero_mul]

private def resExtMk {n : ℕ}
    (f : (Res (K := K) (F := F)).complex.X n ⟶ residue K (F := F)) :
    Ext.{v} (residue K (F := F)) (residue K (F := F)) n :=
  ProjectiveResolution.extMk.{v, v, v+1} Res f (n + 1) rfl (diff_comp_hom f)

private def resExtMkAdd (n : ℕ) :
    ((Res (K := K) (F := F)).complex.X n ⟶ residue K (F := F)) →+
      Ext.{v} (residue K (F := F)) (residue K (F := F)) n where
  toFun := resExtMk
  map_add' f g := (ProjectiveResolution.add_extMk.{v, v, v+1} Res f g (n + 1) rfl
    (diff_comp_hom f) (diff_comp_hom g)).symm
  map_zero' := ProjectiveResolution.extMk_zero.{v, v, v+1} Res (n + 1) rfl

set_option maxHeartbeats 1200000 in
/-- The resolution has zero differential after applying Hom into the residue module. -/
private def extByHom (n : ℕ) :
    ((Res (K := K) (F := F)).complex.X n ⟶ residue K (F := F)) ≃+
      Ext.{v} (residue K (F := F)) (residue K (F := F)) n :=
  AddEquiv.ofBijective (resExtMkAdd (K := K) (F := F) n) ⟨by
    intro f g he
    have hz := (resExtMkAdd (K := K) (F := F) n).map_sub f g
    rw [he, sub_self] at hz
    apply sub_eq_zero.mp
    cases n with
    | zero =>
      exact extMk_zero_degree_injective (C := ModuleCat.{v} (A F))
        (X := residue K (F := F)) Res (f - g) (diff_comp_hom (f - g)) hz
    | succ n =>
      obtain ⟨g, hg⟩ := (ProjectiveResolution.extMk_eq_zero_iff.{v, v, v+1} Res (f - g)
        (n + 2) rfl (diff_comp_hom (f - g)) n rfl).mp hz
      exact hg.symm.trans (diff_comp_hom g), by
    intro α
    obtain ⟨f, _, hf⟩ := ProjectiveResolution.extMk_surjective.{v, v, v+1} Res α (n + 1) rfl
    exact ⟨f, hf⟩⟩

private def extCoords (n : ℕ) :
    Ext.{v} (residue K (F := F)) (residue K (F := F)) n ≃+ (Fin (n + 1) → F) :=
  (extByHom (K := K) (F := F) n).symm.trans <|
    (ModuleCat.homAddEquiv (R := A F)).trans <|
      (LinearEquiv.piRing (A F) (grade K (F := F) 0) (Fin (n + 1)) ℕ).toAddEquiv.trans <|
        AddEquiv.piCongrRight (fun _ => (gradeZeroEquiv (K := K)).toAddEquiv)

private theorem extCoords_extMk (n : ℕ)
    (f : (Res (K := K) (F := F)).complex.X n ⟶ residue K (F := F))
    (i : Fin (n + 1)) :
    extCoords (K := K) (F := F) n (resExtMk f) i =
      gradeZeroEquiv (K := K) (f.hom (Pi.single i 1)) := by
  change extCoords (K := K) (F := F) n (extByHom (K := K) n f) i = _
  simp only [extCoords, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  change gradeZeroEquiv (K := K)
    (LinearEquiv.piRing (A F) (grade K (F := F) 0) (Fin (n + 1)) ℕ f.hom i) = _
  rfl

section ShiftProduct

variable {C : Type*} [Category C] [Preadditive C] {J L N : CochainComplex C ℤ}

private theorem shiftLift_f {a : ℤ} (z : Cocycle J L a) (p : ℤ) :
    (Cocycle.equivHomShift.symm z).f p = (z : Cochain _ _ a).v p (p + a) rfl := by
  simp only [Cocycle.equivHomShift_symm_apply, Cocycle.homOf,
    Cocycle.rightShift, Cocycle.mk_coe, Cochain.rightShift_v _ _ _ _ _ _ _ _ rfl,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, eqToIso_refl,
    Iso.refl_inv]
  exact Category.comp_id _

private theorem shiftLift_comp_v {a b c : ℤ} (h : b + a = c)
    (f : Cocycle J L a) (g : Cocycle L N b) (p m q : ℤ)
    (hpm : p + a = m) (hmq : m + b = q) :
    ((Cocycle.equivHomShift (ShiftedHom.comp (Cocycle.equivHomShift.symm f)
      (Cocycle.equivHomShift.symm g) h)) : Cochain J N c).v p q (by omega) =
      (f : Cochain J L a).v p m hpm ≫ (g : Cochain L N b).v m q hmq := by
  subst m
  simp only [Cocycle.equivHomShift_apply,
    Cocycle.rightUnshift_coe, Cocycle.ofHom_coe,
    Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p), Cochain.ofHom_v,
    ShiftedHom.comp, HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f',
    CochainComplex.shiftFunctorAdd'_inv_app_f', shiftLift_f, Category.assoc,
    CochainComplex.shiftFunctorObjXIso]
  let ff : J.X p ⟶ L.X (p + a) := (f : Cochain J L a).v p (p + a) rfl
  let gg : Cochain L N b := g
  let h₁ : p + a + b = p + c := by omega
  let h₂ : p + c = q := by omega
  change (ff ≫ gg.v (p + a) (p + a + b) rfl ≫ (N.XIsoOfEq h₁).hom) ≫
    (N.XIsoOfEq h₂).hom = ff ≫ gg.v (p + a) q hmq
  rw [Category.assoc ff, Cochain.v_comp_XIsoOfEq_hom, Cochain.v_comp_XIsoOfEq_hom]

end ShiftProduct

private theorem sign_units (n : ℕ) (a : A F) :
    (Int.negOnePow (n : ℤ)) • a = sign F n • a := by
  rw [Units.smul_def, sign, ← Int.cast_negOnePow_natCast F n]
  exact (Int.cast_smul_eq_zsmul F _ _).symm

private abbrev CoRes {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] :=
  (Res (K := K) (F := F)).cochainComplex

private def resTermIso {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    (j : ℤ) (n : ℕ) (h : -(n : ℤ) = j) :
    (CoRes (K := K) (F := F)).X j ≅ ModuleCat.of (A F) (Term F n) :=
  (Res (K := K) (F := F)).cochainComplexXIso j n h

private def termCast {m n : ℕ} (h : m = n) : Term F m →ₗ[A F] Term F n where
  toFun p i := p (Fin.cast (by omega) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem resTermIso_hom_cast (j : ℤ) (m n : ℕ) (hm : -(m : ℤ) = j)
    (hn : -(n : ℤ) = j) (h : m = n) :
    (resTermIso (K := K) j m hm).hom ≫ ModuleCat.ofHom (termCast (F := F) h) =
      (resTermIso (K := K) j n hn).hom := by
  subst n
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

private def homBidegree (s t : ℕ) (z : F) (p q : ℤ) (n : ℕ)
    (hp : -(↑(n + (s + t)) : ℤ) = p) (hq : -(n : ℤ) = q) :
    (CoRes (K := K) (F := F)).X p ⟶ (CoRes (K := K) (F := F)).X q :=
  (resTermIso (K := K) p _ hp).hom ≫ ModuleCat.ofHom (bidegree s t z n) ≫
    (resTermIso (K := K) q _ hq).inv

private def bidegreeCochain (s t : ℕ) (z : F) :
    Cochain (CoRes (K := K) (F := F)) (CoRes (K := K) (F := F)) (↑(s + t) : ℤ) :=
  Cochain.mk fun p q hpq =>
    if hq : q ≤ 0 then
      homBidegree (K := K) s t z p q (-q).toNat (by omega) (by omega)
    else 0

private theorem bidegreeCochain_v (s t : ℕ) (z : F) (p q : ℤ) (n : ℕ)
    (hp : -(↑(n + (s + t)) : ℤ) = p) (hq : -(n : ℤ) = q) :
    (bidegreeCochain (K := K) s t z).v p q (by omega) =
      homBidegree (K := K) s t z p q n hp hq := by
  have hqn : (-q).toNat = n := by omega
  have hq0 : q ≤ 0 := by omega
  simp only [bidegreeCochain, Cochain.mk_v, dif_pos hq0]
  congr

private theorem coRes_d' (n : ℕ) (p q : ℤ) (hp : -(↑(n + 1) : ℤ) = p)
    (hq : -(n : ℤ) = q) :
    (CoRes (K := K) (F := F)).d p q =
      (resTermIso (K := K) p _ hp).hom ≫ ModuleCat.ofHom (diff n) ≫
        (resTermIso (K := K) q _ hq).inv := by
  rw [ProjectiveResolution.cochainComplex_d _ _ _ (n + 1) n hp hq]
  exact congrArg _ (congrArg (fun d => d ≫ (resTermIso (K := K) q _ hq).inv) (resComplex_d n))

private theorem bidegree_diff_hom (s t : ℕ) (z : F) (n : ℕ) :
    ModuleCat.ofHom (bidegree s t z (n + 1)) ≫ ModuleCat.ofHom (diff n) =
      (Int.negOnePow (↑(s + t) : ℤ)) •
        (ModuleCat.ofHom (termCast (F := F) (m := n + 1 + (s + t))
          (n := n + (s + t) + 1) (by omega)) ≫
          ModuleCat.ofHom (diff (n + (s + t))) ≫ ModuleCat.ofHom (bidegree s t z n)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  funext i
  change diff n (bidegree s t z (n + 1) p) i =
    (Int.negOnePow (↑(s + t) : ℤ)) • bidegree s t z n
      (diff (n + (s + t)) (termCast (by omega) p)) i
  rw [sign_units]
  exact congrFun (bidegree_diff s t z n p) i

private def bidegreeCocycle (s t : ℕ) (z : F) :
    Cocycle (CoRes (K := K) (F := F)) (CoRes (K := K) (F := F)) (↑(s + t) : ℤ) :=
  Cocycle.mk (bidegreeCochain (K := K) s t z) _ rfl (by
    apply Cochain.ext
    intro p q hpq
    by_cases hq : q ≤ 0
    · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hq
      rw [δ_v _ _ rfl _ p _ hpq (-↑(n+1)) (-↑(n+(s+t))) (by omega) (by omega)]
      rw [bidegreeCochain_v s t z _ _ (n+1) (by omega) rfl,
        bidegreeCochain_v s t z _ _ n rfl rfl,
        coRes_d' n _ _ rfl rfl, coRes_d' (n+(s+t)) _ _ (by omega) rfl]
      simp only [homBidegree, Category.assoc, Iso.inv_hom_id_assoc, Cochain.zero_v]
      rw [← Category.assoc (ModuleCat.ofHom (bidegree s t z (n + 1))),
        bidegree_diff_hom]
      simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Int.negOnePow_succ, Units.val_neg, neg_smul, Category.assoc]
      rw [← Category.assoc (resTermIso (K := K) p (n + 1 + (s + t)) _).hom,
        resTermIso_hom_cast]
      exact add_neg_cancel _
    · exact (CochainComplex.isZero_of_isStrictlyLE (CoRes (K := K) (F := F)) 0 q
        (lt_of_not_ge hq)).eq_of_tgt _ _)

private theorem bidegreeCocycle_v (s t : ℕ) (z : F) (p q : ℤ) (n : ℕ)
    (hp : -(↑(n + (s + t)) : ℤ) = p) (hq : -(n : ℤ) = q) :
    ((bidegreeCocycle (K := K) s t z : Cocycle _ _ _) : Cochain _ _ (↑(s + t) : ℤ)).v p q (by omega) =
      homBidegree (K := K) s t z p q n hp hq :=
  bidegreeCochain_v s t z p q n hp hq

private theorem homBidegree_comp (s t r l : ℕ) (z w : F) (n : ℕ) (p m q : ℤ)
    (hp : -(↑(n + (r + l) + (s + t)) : ℤ) = p)
    (hm : -(↑(n + (r + l)) : ℤ) = m) (hq : -(n : ℤ) = q) :
    homBidegree (K := K) s t z p m (n + (r + l)) hp hm ≫
      homBidegree (K := K) r l w m q n hm hq =
    homBidegree (K := K) (s + r) (t + l) (sign F (t * r) * z * w)
      p q n (by omega) hq := by
  have hprod :
      ModuleCat.ofHom (bidegree s t z (n + (r + l))) ≫ ModuleCat.ofHom (bidegree r l w n) =
        ModuleCat.ofHom (termCast (F := F) (m := n + (r + l) + (s + t))
          (n := n + ((s + r) + (t + l))) (by omega)) ≫
          ModuleCat.ofHom (bidegree (s + r) (t + l) (sign F (t * r) * z * w) n) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact bidegree_comp s t r l z w n
  simp only [homBidegree, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (ModuleCat.ofHom (bidegree s t z (n + (r + l)))), hprod]
  rw [Category.assoc, ← Category.assoc (resTermIso (K := K) p _ hp).hom,
    resTermIso_hom_cast]

private def bidegreeAug (s t : ℕ) (z : F) : Term F (s + t) →ₗ[A F] grade K (F := F) 0 :=
  ((aug (K := K)).comp (bidegree s t z 0)).comp (termCast (Nat.zero_add _).symm)

private def extBidegree (s t : ℕ) (z : F) :
    Ext.{v} (residue K (F := F)) (residue K (F := F)) (s + t) :=
  resExtMk (ModuleCat.ofHom (bidegreeAug (K := K) s t z))

private theorem homBidegree_aug (s t : ℕ) (z : F) :
    homBidegree (K := K) s t z (-↑(s + t)) 0 0 (by omega) rfl ≫
      (resTermIso (K := K) 0 0 rfl).hom ≫ ModuleCat.ofHom (aug (K := K)) =
      (resTermIso (K := K) (-↑(s + t)) (s + t) rfl).hom ≫
        ModuleCat.ofHom (bidegreeAug (K := K) s t z) := by
  let i := resTermIso (K := K) (F := F) 0 0 rfl
  let j := resTermIso (K := K) (F := F) (-↑(s + t)) (0 + (s + t)) (by omega)
  let j' := resTermIso (K := K) (F := F) (-↑(s + t)) (s + t) rfl
  let b := ModuleCat.ofHom (bidegree s t z 0)
  let a := ModuleCat.ofHom (aug (K := K) (F := F))
  let c := ModuleCat.ofHom (termCast (F := F) (Nat.zero_add (s + t)).symm)
  change (j.hom ≫ b ≫ i.inv) ≫ i.hom ≫ a = j'.hom ≫ c ≫ b ≫ a
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hj : j'.hom ≫ c = j.hom :=
    resTermIso_hom_cast (K := K) (-↑(s + t)) (s + t) (0 + (s + t)) rfl
      (by omega) (Nat.zero_add _).symm
  rw [← Category.assoc j'.hom c, hj]

set_option maxHeartbeats 1200000 in
private theorem liftedExt_bidegree (s t : ℕ) (z : F) :
    liftedExt (Res (K := K) (F := F)) (Cocycle.equivHomShift.symm
      (bidegreeCocycle (K := K) s t z)) = extBidegree (K := K) s t z := by
  let res := Res (K := K) (F := F)
  let f : res.complex.X (s + t) ⟶ residue K (F := F) :=
    ModuleCat.ofHom (bidegreeAug (K := K) s t z)
  let x := bidegreeCocycle (K := K) s t z
  change liftedExt res (Cocycle.equivHomShift.symm x) = resExtMk f
  have haug : res.π.f 0 = ModuleCat.ofHom (aug (K := K)) :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  have hv : (x : Cochain _ _ (↑(s + t) : ℤ)).v (-↑(s + t)) 0 (by omega) =
      homBidegree (K := K) s t z (-↑(s + t)) 0 0 (by omega) rfl :=
    bidegreeCocycle_v s t z _ 0 0 (by omega) rfl
  refine liftedExt_extMk res x f (diff_comp_hom f) ?_
  rw [hv, haug]
  have hid : (HomologicalComplex.singleObjXSelf (.down ℕ) 0
      (residue K (F := F))).hom = 𝟙 _ := rfl
  rw [hid]
  change homBidegree (K := K) s t z (-↑(s + t)) 0 0 (by omega) rfl ≫
      (resTermIso (K := K) 0 0 rfl).hom ≫ ModuleCat.ofHom (aug (K := K)) ≫
      𝟙 (residue K (F := F)) = _
  rw [Category.comp_id]
  exact homBidegree_aug (K := K) s t z

private theorem extBidegree_comp (s t r l : ℕ) (z w : F) :
    (extBidegree (K := K) s t z).comp (extBidegree (K := K) r l w)
      (show (s + t) + (r + l) = (s + r) + (t + l) by omega) =
      extBidegree (K := K) (s + r) (t + l) (sign F (t * r) * z * w) := by
  rw [← liftedExt_bidegree, ← liftedExt_bidegree, liftedExt_comp, ← liftedExt_bidegree]
  congr 1
  apply Cocycle.equivHomShift.injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  by_cases hq : q ≤ 0
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hq
    rw [shiftLift_comp_v _ _ _ p (-↑(n + (r + l))) _ (by omega) (by omega)]
    rw [bidegreeCocycle_v s t z _ _ (n + (r + l)) (by omega) rfl,
      bidegreeCocycle_v r l w _ _ n rfl rfl, bidegreeCocycle_v (s+r) (t+l) _ _ _ n (by omega) rfl]
    exact homBidegree_comp s t r l z w n _ _ _ (by omega) rfl rfl
  · exact (CochainComplex.isZero_of_isStrictlyLE (CoRes (K := K) (F := F)) 0 q
      (lt_of_not_ge hq)).eq_of_tgt _ _

private theorem extCoords_bidegree (s t : ℕ) (z : F) (i : Fin (s + t + 1)) :
    extCoords (K := K) (F := F) (s + t) (extBidegree (K := K) s t z) i =
      if i.val = s then z * sign F (triangle s + triangle t) else 0 := by
  refine (extCoords_extMk (s + t) (ModuleCat.ofHom (bidegreeAug (K := K) s t z)) i).trans ?_
  change gradeZeroEquiv (K := K) (aug (K := K)
    (bidegree s t z 0 (termCast (Nat.zero_add _).symm (Pi.single i 1)))) = _
  rw [aug_apply]
  change c0 (bidegree s t z 0 (termCast (Nat.zero_add _).symm (Pi.single i 1)) 0) = _
  rw [bidegree_apply]
  have hExp : bidegreeExponent s t 0 (0 : Fin 1).val = triangle s + triangle t := by
    simp [bidegreeExponent]
  rw [hExp]
  let j : Fin (s + t + 1) := Fin.cast (by omega) (bidegreeIndex s t 0 0)
  change c0 ((z * sign F (triangle s + triangle t)) •
    (Pi.single (M := fun _ : Fin (s + t + 1) => A F) i (1 : A F)) j) = _
  have hj : j.val = s := by
    change 0 + s = s
    exact Nat.zero_add s
  by_cases he : i.val = s
  · have h : j = i := Fin.ext (hj.trans he.symm)
    rw [h, Pi.single_eq_same, if_pos he]
    change (z * sign F (triangle s + triangle t)) * 1 = _
    exact mul_one _
  · have h : j ≠ i := fun h => he ((congrArg Fin.val h).symm.trans hj)
    rw [Pi.single_eq_of_ne h, smul_zero, if_neg he]
    rfl

private def bidegreeByTotal : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) where
  toFun x := ⟨x.2 + x.1, ⟨x.2, by omega⟩⟩
  invFun x := (x.1 - x.2.val, x.2.val)
  left_inv x := by obtain ⟨t, s⟩ := x; simp
  right_inv x := by
    obtain ⟨n, i⟩ := x
    have h : i.val + (n - i.val) = n := Nat.add_sub_of_le (by have := i.isLt; omega)
    exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (· + 1) h)).2 rfl)

private def skewCoeffs : R ≃+ (ℕ × ℕ →₀ PrimeField) :=
  SkewMonoidAlgebra.coeffAddEquiv.trans <|
    (Finsupp.domCongr Multiplicative.toAdd).trans <|
      (Finsupp.mapRange.addEquiv ((Polynomial.toFinsuppIso PrimeField).toAddEquiv.trans
        AddMonoidAlgebra.coeffAddEquiv)).trans
        Finsupp.curryAddEquiv.symm

private theorem skewCoeffs_apply (p : R) (t s : ℕ) :
    skewCoeffs p (t, s) = (p.coeff t).coeff s := by
  rw [← Finsupp.curry_apply]
  change (Finsupp.curryAddEquiv (skewCoeffs p) t) s = _
  simp only [skewCoeffs, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rfl

private def skewMonomial (s t : ℕ) (z : PrimeField) : R :=
  SkewPolynomial.monomial t (Polynomial.monomial s z)

private theorem skewCoeffs_monomial (s t : ℕ) (z : PrimeField) :
    skewCoeffs (skewMonomial s t z) = Finsupp.single (t, s) z := by
  ext ⟨l, r⟩
  rw [skewCoeffs_apply, skewMonomial, SkewPolynomial.coeff_monomial, Finsupp.single_apply]
  by_cases ht : t = l
  · subst l
    simp [Polynomial.coeff_monomial]
  · simp [ht]

private theorem twist_monomial (r : ℕ) (w : PrimeField) :
    twist (Polynomial.monomial r w) = Polynomial.monomial r (sign PrimeField r * w) := by
  change (Polynomial.monomial r w).eval₂ Polynomial.C (-Polynomial.X) = _
  rw [Polynomial.eval₂_monomial, neg_eq_neg_one_mul (Polynomial.X : P), mul_pow,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [sign, map_mul, map_pow, map_neg, map_one]
  ac_rfl

private theorem twistPow_monomial (t r : ℕ) (w : PrimeField) :
    twistPow t (Polynomial.monomial r w) = Polynomial.monomial r (sign PrimeField (t * r) * w) := by
  induction t with
  | zero => simp [twistPow, sign]
  | succ t ih =>
    change twist (twistPow t (Polynomial.monomial r w)) = _
    rw [ih, twist_monomial, ← mul_assoc, sign, sign, ← pow_add, Nat.succ_mul, add_comm r]
    rfl

private theorem skewMonomial_mul (s t r l : ℕ) (z w : PrimeField) :
    skewMonomial s t z * skewMonomial r l w =
      skewMonomial (s + r) (t + l) (sign PrimeField (t * r) * z * w) := by
  simp only [skewMonomial, SkewPolynomial.monomial_mul_monomial, skew_phi, ← twistPow_apply,
    twistPow_monomial, Polynomial.monomial_mul_monomial]
  congr 2
  ring

private theorem skewMonomial_induction {Q : R → Prop} (p : R)
    (hz : Q 0) (hm : ∀ s t z, Q (skewMonomial s t z))
    (ha : ∀ p q, Q p → Q q → Q (p + q)) : Q p := by
  rw [← skewCoeffs.symm_apply_apply p]
  induction skewCoeffs p using Finsupp.induction with
  | zero => simpa using hz
  | single_add i z f _ _ ih =>
    obtain ⟨t, s⟩ := i
    rw [map_add, ← skewCoeffs_monomial, AddEquiv.symm_apply_apply]
    exact ha _ _ (hm s t z) ih

private def signedFieldEquiv (e : PrimeField ≃+* F) (a : ℕ) : PrimeField ≃+ F :=
  e.toAddEquiv.trans {
    toFun := fun x => sign F a * x
    invFun := fun x => sign F a * x
    left_inv := fun x => by
      change sign F a * (sign F a * x) = x
      rw [← mul_assoc, sign_mul_self, one_mul]
    right_inv := fun x => by
      change sign F a * (sign F a * x) = x
      rw [← mul_assoc, sign_mul_self, one_mul]
    map_add' := fun x y => mul_add _ _ _ }

private def finCoords (e : PrimeField ≃+* F) (n : ℕ) :
    (Π₀ _ : Fin (n + 1), PrimeField) ≃+ (Fin (n + 1) → F) :=
  ({ DFinsupp.equivFunOnFintype with map_add' := fun _ _ => rfl } :
    (Π₀ _ : Fin (n + 1), PrimeField) ≃+ (Fin (n + 1) → PrimeField)).trans
      (AddEquiv.piCongrRight fun i => signedFieldEquiv e (triangle i.val + triangle (n - i.val)))

/-- Reindex the skew coefficients by total degree and choose the signed Ext basis in each degree. -/
private def dualAddEquiv (e : PrimeField ≃+* F) :
    R ≃+ KoszulDual (grade K (F := F)) :=
  skewCoeffs.trans <| finsuppAddEquivDFinsupp.trans <|
    (DirectSum.equivCongrLeft (β := fun _ => PrimeField) bidegreeByTotal).trans <|
      DirectSum.sigmaCurryEquiv.trans <|
        DFinsupp.mapRange.addEquiv fun n => (finCoords e n).trans
          (extCoords (K := K) (F := F) n).symm

private theorem dualAddEquiv_apply (e : PrimeField ≃+* F) (p : R) (n : ℕ) (i : Fin (n + 1)) :
    extCoords (K := K) (F := F) n (dualAddEquiv (K := K) e p n) i =
      sign F (triangle i.val + triangle (n - i.val)) * e (skewCoeffs p (n - i.val, i.val)) := by
  let f : ⨁ n : ℕ, Π₀ _ : Fin (n + 1), PrimeField :=
    DirectSum.sigmaCurry (DirectSum.equivCongrLeft bidegreeByTotal
      (finsuppAddEquivDFinsupp (skewCoeffs p)))
  change extCoords (K := K) (F := F) n
    (DFinsupp.mapRange.addEquiv (fun n => (finCoords e n).trans
      (extCoords (K := K) (F := F) n).symm) f n) i = _
  rw [DFinsupp.mapRange.addEquiv_apply, DFinsupp.mapRange_apply, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply]
  change sign F (triangle i.val + triangle (n - i.val)) * e (f n i) = _
  have hf : f n i = skewCoeffs p (n - i.val, i.val) := by
    let g : ⨁ j : (Σ m : ℕ, Fin (m + 1)), PrimeField :=
      DirectSum.equivCongrLeft bidegreeByTotal (finsuppAddEquivDFinsupp (skewCoeffs p))
    calc
      f n i = g ⟨n, i⟩ :=
        DirectSum.sigmaCurry_apply (α := fun m : ℕ => Fin (m + 1))
          (δ := fun _ _ => PrimeField) g n i
      _ = skewCoeffs p (n - i.val, i.val) :=
        DirectSum.equivCongrLeft_apply (β := fun _ => PrimeField) bidegreeByTotal
          (finsuppAddEquivDFinsupp (skewCoeffs p)) ⟨n, i⟩
  rw [hf]

private theorem dualAddEquiv_monomial (e : PrimeField ≃+* F) (s t : ℕ) (z : PrimeField) :
    dualAddEquiv (K := K) e (skewMonomial s t z) =
      DirectSum.of (fun n => Ext.{v} (residue K (F := F)) (residue K (F := F)) n)
        (s + t) (extBidegree (K := K) s t (e z)) := by
  apply DFinsupp.ext
  intro n
  apply (extCoords (K := K) (F := F) n).injective
  funext i
  rw [dualAddEquiv_apply, skewCoeffs_monomial, Finsupp.single_apply]
  by_cases hn : n = s + t
  · subst n
    rw [DirectSum.of_eq_same, extCoords_bidegree]
    by_cases hi : i.val = s
    · simp [hi, mul_comm]
    · have h : (t, s) ≠ (s + t - i.val, i.val) :=
        fun h => hi (congrArg Prod.snd h).symm
      simp [hi, h]
  · rw [DirectSum.of_eq_of_ne _ _ _ hn, map_zero]
    have hi : (t, s) ≠ (n - i.val, i.val) := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have h3 := i.isLt
      change t = n - i.val at h1
      change s = i.val at h2
      omega
    simp [hi]

private theorem yoneda_of_mul (s t r l : ℕ) (z w : F) :
    let E := fun n => Ext.{v} (residue K (F := F)) (residue K (F := F)) n
    DirectSum.of E (s + t) (extBidegree (K := K) s t z) *
      DirectSum.of E (r + l) (extBidegree (K := K) r l w) =
    DirectSum.of E ((s + r) + (t + l))
      (extBidegree (K := K) (s + r) (t + l) (sign F (t * r) * z * w)) := by
  dsimp only
  rw [DirectSum.of_mul_of]
  change DirectSum.of _ ((s + t) + (r + l))
    ((extBidegree (K := K) s t z).comp (extBidegree (K := K) r l w) rfl) = _
  have h (n : ℕ) (hn : (s + t) + (r + l) = n) :
      DirectSum.of (fun n => Ext.{v} (residue K (F := F)) (residue K (F := F)) n)
        ((s + t) + (r + l))
        ((extBidegree (K := K) s t z).comp (extBidegree (K := K) r l w) rfl) =
      DirectSum.of _ n ((extBidegree (K := K) s t z).comp (extBidegree (K := K) r l w) hn) := by
    subst n
    rfl
  rw [h ((s + r) + (t + l)) (by omega), extBidegree_comp]

private theorem dualAddEquiv_mul (e : PrimeField ≃+* F) (p q : R) :
    dualAddEquiv (K := K) e (p * q) =
      dualAddEquiv (K := K) e p * dualAddEquiv (K := K) e q := by
  induction p using skewMonomial_induction with
  | hz => simp
  | ha _ _ hp hq => simp [add_mul, hp, hq]
  | hm s t z =>
    induction q using skewMonomial_induction with
    | hz => simp
    | ha _ _ hp hq => simp [mul_add, hp, hq]
    | hm r l w =>
      rw [skewMonomial_mul, dualAddEquiv_monomial, dualAddEquiv_monomial,
        dualAddEquiv_monomial, yoneda_of_mul]
      simp only [sign, map_mul, map_pow, map_neg, map_one]

private def dualRingEquiv (e : PrimeField ≃+* F) :
    R ≃+* KoszulDual (grade K (F := F)) where
  __ := dualAddEquiv (K := K) e
  map_mul' := dualAddEquiv_mul (K := K) e

end InputAlgebra

open OMA.S_mo_405674

universe u v

private def liftedFieldEquiv :
    ULift.{u} PrimeField ≃+* ULift.{v} PrimeField :=
  ULift.ringEquiv.trans ULift.ringEquiv.symm

private instance liftedFieldAlgebra :
    Algebra (ULift.{u} PrimeField) (ULift.{v} PrimeField) :=
  liftedFieldEquiv.toRingHom.toAlgebra

private instance (priority := 2000) liftedFieldModule :
    Module (ULift.{u} PrimeField) (ULift.{v} PrimeField) :=
  Algebra.toModule

private instance liftedFieldFinite :
    Module.Finite (ULift.{u} PrimeField) (ULift.{v} PrimeField) :=
  Module.Finite.of_surjective (Algebra.linearMap _ _) liftedFieldEquiv.surjective

private def skewDual :
    KoszulDual (k := ULift.{u} PrimeField) (A := A (ULift.{v} PrimeField))
      (grade (ULift.{u} PrimeField) (F := ULift.{v} PrimeField)) ≃+* R :=
  (dualRingEquiv (K := ULift.{u} PrimeField) (F := ULift.{v} PrimeField)
    ULift.ringEquiv.symm).symm

universe w

private theorem witnessContradiction {S : Type v} [Ring S] (e : S ≃+* R)
    (h : ∀ (M : Type w) [AddCommGroup M] [Module S M],
      Module.Finite S M → Module.Projective S M → Module.Free S M) : False := by
  let M := ULift.{w} Witness
  letI : Module S M := Module.compHom M e.toRingHom
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  letI : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  let E : M ≃ₛₗ[e.toRingHom] Witness :=
    { toEquiv := Equiv.ulift
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI : Module.Finite R Witness := witnessFinite
  letI : Module.Projective R Witness := witnessProjective
  have hf := Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  have hp := Module.Projective.of_equiv E.symm
  letI : Module.Free S M := h M hf hp
  exact witnessNotFree (Module.Free.of_equiv E)

end OMA.Mo405674

open OMA.Mo405674 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405674.main) := by
  intro h
  have hk := h (ULift.{_} PrimeField)
  have hA := @hk (A (ULift.{_} PrimeField)) _ _ aFinite aLocal
  have hG := hA (OMA.Mo405674.grade _)
  specialize hG (aFrobenius liftedFieldEquiv (fun _ => rfl)) aKoszul
  exact witnessContradiction skewDual hG

