import OMAStatements.S_mo_478234
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-
Crux (finite-box inflation).
For every m r d : ℕ and every ZMod 2-valued invariant homogeneous cochain f
of degree d + 1 on the additive group Fin m → ZMod (2 ^ r), if the
homogeneous differential of f is zero, then there exist s : ℕ with r ≤ s
and 1 < 2 ^ s, a ZMod 2-valued invariant homogeneous cochain b of degree d
on Fin m → ZMod (2 ^ s), and coefficients c assigning an element of ZMod 2
to each order embedding e : Fin (d + 1) ↪o Fin m. The inflation of f
along coordinate reduction from modulus 2 ^ s to modulus 2 ^ r equals
the differential of b plus the sum over all e of c e times the cochain
whose value on a tuple of vertices is the product over j : Fin (d + 1)
of the parity of coordinate e j of the successive difference at j.
-/

open scoped PowerSeries LaurentSeries
open Polynomial (X C monic_X_pow_sub_C)

private theorem powerSeries_isSquare_of_constantCoeff {K : Type*} [Field K]
    [NeZero (2 : K)] (f : PowerSeries K)
    (h : IsSquare (PowerSeries.constantCoeff f)) (h₀ : PowerSeries.constantCoeff f ≠ 0) :
    IsSquare f := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact h₀ (by simpa using hc)
  let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  let P : Polynomial (PowerSeries K) := X ^ 2 - C f
  have hI : I = RingHom.ker (PowerSeries.constantCoeff (R := K)) := by
    ext a
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  have hroot : P.eval (PowerSeries.C c) ∈ I := by
    rw [hI, RingHom.mem_ker]
    simp [P, pow_two, hc]
  have hder : IsUnit (Ideal.Quotient.mk I (P.derivative.eval (PowerSeries.C c))) := by
    have he : P.derivative.eval (PowerSeries.C c) = PowerSeries.C (2 * c) := by
      simp [P, show (2 : K) = 1 + 1 by norm_num]
    rw [he]
    exact ((isUnit_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne (2 : K)) hc₀)).map
      PowerSeries.C).map (Ideal.Quotient.mk I)
  obtain ⟨z, hz, -⟩ := HenselianRing.is_henselian P (monic_X_pow_sub_C f (by decide))
    (PowerSeries.C c) hroot hder
  exact ⟨z, by simpa [Polynomial.IsRoot, P, pow_two, sub_eq_zero, eq_comm] using hz⟩

private theorem laurent_isSquare_iff {K : Type*} [Field K] [NeZero (2 : K)]
    {x : LaurentSeries K} (hx : x ≠ 0) :
    IsSquare x ↔ Even x.order ∧ IsSquare x.leadingCoeff := by
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := left_ne_zero_of_mul hx
    rw [HahnSeries.order_mul hy hy, HahnSeries.leadingCoeff_mul]
    exact ⟨⟨y.order, rfl⟩, ⟨y.leadingCoeff, rfl⟩⟩
  · rintro ⟨⟨d, hd⟩, hl⟩
    have hc : PowerSeries.constantCoeff x.powerSeriesPart = x.leadingCoeff := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
        Nat.cast_zero, add_zero, HahnSeries.leadingCoeff_eq]
    have hn : x.leadingCoeff ≠ 0 := by simpa using hx
    obtain ⟨y, hy⟩ := powerSeries_isSquare_of_constantCoeff x.powerSeriesPart
      (hc ▸ hl) (hc ▸ hn)
    refine ⟨(HahnSeries.single d 1 : LaurentSeries K) * (y : LaurentSeries K), ?_⟩
    calc
      x = (HahnSeries.single x.order 1 : LaurentSeries K) * x.powerSeriesPart :=
        x.single_order_mul_powerSeriesPart.symm
      _ = _ := by
        rw [hd, hy, map_mul, mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul]

private theorem laurent_squareClass_decomp {K : Type*} [Field K] [NeZero (2 : K)]
    {x : LaurentSeries K} (hx : x ≠ 0) :
    ∃ (e : ℕ) (a : K) (y : LaurentSeries K), e < 2 ∧ a ≠ 0 ∧
      x = HahnSeries.single (e : ℤ) a * y ^ 2 := by
  let d := x.order / 2
  let e := (x.order % 2).toNat
  let a := x.leadingCoeff
  have he₀ : 0 ≤ x.order % 2 := Int.emod_nonneg _ (by decide)
  have he₁ : x.order % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  have heZ : (e : ℤ) = x.order % 2 := Int.toNat_of_nonneg he₀
  have he : e < 2 := by omega
  have hd : x.order = (e : ℤ) + (d + d) := by
    dsimp only [d]
    omega
  have ha : a ≠ 0 := by simpa [a] using hx
  let m : LaurentSeries K := HahnSeries.single (e : ℤ) a
  have hm : m ≠ 0 := by simpa [m] using ha
  let z := x / m
  have hz : z ≠ 0 := div_ne_zero hx hm
  have hxz : z * m = x := div_mul_cancel₀ _ hm
  have hzord : Even z.order := by
    have hh := congrArg HahnSeries.order hxz
    rw [HahnSeries.order_mul hz hm, HahnSeries.order_single ha, hd] at hh
    exact ⟨d, by omega⟩
  have hzlc : z.leadingCoeff = 1 := by
    have hh := congrArg HahnSeries.leadingCoeff hxz
    rw [HahnSeries.leadingCoeff_mul] at hh
    have hmlead : m.leadingCoeff = a := by
      simp [m, HahnSeries.leadingCoeff_eq, HahnSeries.order_single ha]
    rw [hmlead] at hh
    exact mul_right_cancel₀ ha (hh.trans (one_mul a).symm)
  obtain ⟨y, hy⟩ := (laurent_isSquare_iff hz).mpr ⟨hzord, hzlc ▸ IsSquare.one⟩
  exact ⟨e, a, y, he, ha, by rw [← hxz, hy, pow_two, mul_comm]⟩

private theorem laurent_isSquare_C_iff {K : Type*} [Field K] [NeZero (2 : K)] (a : K) :
    IsSquare (HahnSeries.C a : LaurentSeries K) ↔ IsSquare a := by
  by_cases ha : a = 0
  · simp [ha, IsSquare.zero]
  have hC : (HahnSeries.C a : LaurentSeries K) ≠ 0 := by simp [HahnSeries.C_apply, ha]
  rw [laurent_isSquare_iff hC]
  simp [HahnSeries.C_apply, HahnSeries.order_single ha, HahnSeries.leadingCoeff_eq]

namespace OMA.S_mo_478234

private noncomputable def variableAtStage (k : Type*) [Field k] (m i : ℕ) : stage k m :=
  if h : i < m then
    inclusion k (i + 1) m h (HahnSeries.single (1 : ℤ) (1 : stage k i))
  else 1

private theorem inclusion_succ {k : Type*} [Field k] {i j : ℕ} (h : i ≤ j) :
    inclusion k i (j + 1) (Nat.le_succ_of_le h) =
      (constantInclusion k j).comp (inclusion k i j h) :=
  @Nat.leRecOn_succ (fun n => stage k i →+* stage k n) i j h _
    (@extendInclusion _ _ i) (RingHom.id _)

private theorem variableAtStage_new (k : Type*) [Field k] (m : ℕ) :
    variableAtStage k (m + 1) m = HahnSeries.single (1 : ℤ) (1 : stage k m) := by
  rw [variableAtStage, dif_pos (Nat.lt_succ_self _)]
  exact DirectedSystem.map_self (f := (inclusion k · · ·)) _

private theorem variableAtStage_old (k : Type*) [Field k] {m i : ℕ} (h : i < m) :
    variableAtStage k (m + 1) i = constantInclusion k m (variableAtStage k m i) := by
  rw [variableAtStage, dif_pos (Nat.lt_succ_of_lt h), variableAtStage, dif_pos h,
    inclusion_succ (Nat.succ_le_of_lt h)]
  rfl

private theorem variableAtStage_ne_zero (k : Type*) [Field k] (m i : ℕ) :
    variableAtStage k m i ≠ 0 := by
  rw [variableAtStage]
  split
  · apply (map_ne_zero _).2
    change (HahnSeries.single (1 : ℤ) (1 : stage k i) : LaurentSeries (stage k i)) ≠ 0
    exact HahnSeries.single_ne_zero one_ne_zero
  · exact one_ne_zero

private theorem neZero_two_stage (k : Type*) [Field k] [NeZero (2 : k)] (m : ℕ) :
    NeZero (2 : stage k m) := by
  let f := inclusion k 0 m (Nat.zero_le m)
  refine ⟨?_⟩
  rw [← map_ofNat f 2]
  apply (map_ne_zero f).2
  exact NeZero.ne (2 : k)

private theorem stage_product_isSquare_iff (k : Type*) [Field k] [NeZero (2 : k)]
    (m : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < m) :
    IsSquare (∏ i ∈ s, variableAtStage k m i) ↔ s = ∅ := by
  classical
  induction m generalizing s with
  | zero =>
    have h : s = ∅ := Finset.eq_empty_iff_forall_notMem.2 (fun i hi => Nat.not_lt_zero _ (hs i hi))
    simp [h, IsSquare.one]
  | succ m ih =>
    letI := neZero_two_stage k m
    let s' := s.erase m
    let a : stage k m := ∏ i ∈ s', variableAtStage k m i
    have hs' : ∀ i ∈ s', i < m := fun i hi =>
      lt_of_le_of_ne (Nat.le_of_lt_succ (hs i (Finset.mem_of_mem_erase hi))) (Finset.ne_of_mem_erase hi)
    have ha : a ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => variableAtStage_ne_zero k m i
    have hprod : (∏ i ∈ s', variableAtStage k (m + 1) i) = constantInclusion k m a := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i hi => variableAtStage_old k (hs' i hi)
    by_cases hm : m ∈ s
    · have hmono : (∏ i ∈ s, variableAtStage k (m + 1) i) =
          (HahnSeries.single (1 : ℤ) a : LaurentSeries (stage k m)) := by
        rw [← Finset.insert_erase hm, Finset.prod_insert (Finset.notMem_erase _ _),
          variableAtStage_new, hprod]
        change HahnSeries.single (1 : ℤ) (1 : stage k m) *
          algebraMap (stage k m) (LaurentSeries (stage k m)) a = HahnSeries.single 1 a
        rw [LaurentSeries.algebraMap_apply]
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
      rw [hmono]
      change IsSquare (HahnSeries.single (1 : ℤ) a : LaurentSeries (stage k m)) ↔ s = ∅
      rw [laurent_isSquare_iff (by simp [ha]), HahnSeries.order_single ha]
      simp [Finset.ne_empty_of_mem hm]
    · have he : s' = s := Finset.erase_eq_of_notMem hm
      rw [← he, hprod]
      change IsSquare (algebraMap (stage k m) (LaurentSeries (stage k m)) a) ↔ s' = ∅
      rw [LaurentSeries.algebraMap_apply]
      rw [laurent_isSquare_C_iff, ih s' hs']

end OMA.S_mo_478234

namespace OMA.S_mo_478234

private theorem map_variableAtStage (k : Type*) [Field k] {m i : ℕ} (h : i < m) :
    DirectLimit.Ring.of (stage k) (inclusion k) m (variableAtStage k m i) =
      variableInUnion k i := by
  rw [variableAtStage, dif_pos h]
  exact DirectLimit.Ring.of_f (G := stage k) (f := inclusion k) h
    (HahnSeries.single (1 : ℤ) (1 : stage k i))

private theorem union_product_isSquare_iff (k : Type*) [Field k] [NeZero (2 : k)]
    (s : Finset ℕ) : IsSquare (∏ i ∈ s, variableInUnion k i) ↔ s = ∅ := by
  classical
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨l, z, rfl⟩ : ∃ (l : ℕ) (z : stage k l),
        DirectLimit.Ring.of (stage k) (inclusion k) l z = y := by
      induction y using DirectLimit.induction with
      | _ l z => exact ⟨l, z, rfl⟩
    let m := max l (s.sup Nat.succ)
    have hml : l ≤ m := le_max_left _ _
    have hm (i : ℕ) (hi : i ∈ s) : i < m :=
      (Finset.le_sup (f := Nat.succ) hi).trans (le_max_right _ _)
    let f := DirectLimit.Ring.of (stage k) (inclusion k) m
    have he : f (∏ i ∈ s, variableAtStage k m i) = ∏ i ∈ s, variableInUnion k i := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i hi => map_variableAtStage k (hm i hi)
    have hz : f (inclusion k l m hml z) = DirectLimit.Ring.of (stage k) (inclusion k) l z :=
      DirectLimit.Ring.of_f hml z
    apply (stage_product_isSquare_iff k m s hm).mp
    refine ⟨inclusion k l m hml z, f.injective ?_⟩
    rw [he, map_mul, hz, hy]
  · rintro rfl
    simpa only [Finset.prod_empty] using (IsSquare.one : IsSquare (1 : unionField k))

private theorem stage_squareClass_rep (k : Type*) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    (m : ℕ) (x : stage k m) (hx : x ≠ 0) :
    ∃ (s : Finset ℕ) (y : stage k m), (∀ i ∈ s, i < m) ∧
      x = (∏ i ∈ s, variableAtStage k m i) * y ^ 2 := by
  classical
  induction m with
  | zero =>
    haveI : NeZero (↑(2 : ℕ) : k) := ⟨NeZero.ne (2 : k)⟩
    change k at x
    obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq x 2
    refine ⟨∅, y, by simp, ?_⟩
    rw [Finset.prod_empty, one_mul]
    exact hy.symm
  | succ m ih =>
    letI := neZero_two_stage k m
    change LaurentSeries (stage k m) at x
    obtain ⟨e, a, y, he, ha, hy⟩ := laurent_squareClass_decomp hx
    obtain ⟨s, z, hs, hz⟩ := ih a ha
    let f := constantInclusion k m
    have hprod : (∏ i ∈ s, variableAtStage k (m + 1) i) =
        f (∏ i ∈ s, variableAtStage k m i) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i hi => variableAtStage_old k (hs i hi)
    have hf : (HahnSeries.C a : LaurentSeries (stage k m)) = f a :=
      (LaurentSeries.algebraMap_apply _ _).symm
    have hfa : f a = (∏ i ∈ s, variableAtStage k (m + 1) i) * (f z) ^ 2 := by
      rw [hz, map_mul, ← hprod, map_pow]
    let u : LaurentSeries (stage k m) := f z
    let v (t : Finset ℕ) : LaurentSeries (stage k m) :=
      ∏ i ∈ t, variableAtStage k (m + 1) i
    have hfa' : HahnSeries.C a = v s * u ^ 2 := hf.trans hfa
    let w : LaurentSeries (stage k m) := u * y
    have hold : ∀ i ∈ s, i < m + 1 := fun i hi => Nat.lt_succ_of_lt (hs i hi)
    have hsplit : e = 0 ∨ e = 1 := by omega
    rcases hsplit with rfl | rfl
    · refine ⟨s, w, hold, ?_⟩
      have he : x = v s * w ^ 2 := by
        rw [hy, Nat.cast_zero, ← HahnSeries.C_apply, hfa', show w ^ 2 = u ^ 2 * y ^ 2 from mul_pow u y 2,
          mul_assoc]
      exact he
    · refine ⟨insert m s, w, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Nat.lt_succ_self _
        · exact hold i hi
      · have hn : m ∉ s := fun hm => (Nat.lt_irrefl m) (hs m hm)
        have hs' : (HahnSeries.single 1 a : LaurentSeries (stage k m)) =
            (HahnSeries.single 1 1 : LaurentSeries (stage k m)) * HahnSeries.C a := by
          rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
        have hv : v (insert m s) = HahnSeries.single 1 1 * v s := by
          have he := Finset.prod_insert (f := variableAtStage k (m + 1)) hn
          exact he.trans (congrArg (fun z : stage k (m + 1) =>
            z * ∏ i ∈ s, variableAtStage k (m + 1) i) (variableAtStage_new k m))
        have he : x = v (insert m s) * w ^ 2 := by
          rw [hy, Nat.cast_one, hs', hfa', hv, show w ^ 2 = u ^ 2 * y ^ 2 from mul_pow u y 2]
          ring
        exact he

private theorem union_squareClass_rep (k : Type*) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    (x : unionField k) (hx : x ≠ 0) :
    ∃ (s : Finset ℕ) (y : unionField k), x = (∏ i ∈ s, variableInUnion k i) * y ^ 2 := by
  induction x using DirectLimit.induction with
  | _ m x =>
    let f := DirectLimit.Ring.of (stage k) (inclusion k) m
    change f x ≠ 0 at hx
    obtain ⟨s, y, hs, hy⟩ := stage_squareClass_rep k m x ((map_ne_zero f).1 hx)
    refine ⟨s, f y, ?_⟩
    change f x = _
    rw [hy, map_mul, map_pow, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i hi => map_variableAtStage k (hs i hi)

end OMA.S_mo_478234

open scoped Ring

private theorem finite_free_complete_span {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Free A B] [Module.Finite A B] (t : A)
    [IsAdicComplete (Ideal.span {t}) A] :
    IsAdicComplete (Ideal.span {algebraMap A B t}) B := by
  classical
  let b := Module.Free.chooseBasis A B
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex A B)
  let e := b.equivFun
  have hcoord (x y : B) (n : ℕ) :
      (x ≡ y [SMOD (Ideal.span {algebraMap A B t}) ^ n • (⊤ : Ideal B)]) ↔
      ∀ i, e x i ≡ e y i [SMOD (Ideal.span {t}) ^ n • (⊤ : Ideal A)] := by
    simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← map_pow]
    constructor
    · rintro ⟨z, hz⟩ i
      refine ⟨e z i, ?_⟩
      have h := congrArg (fun w => e w i) hz
      simpa only [map_sub, Pi.sub_apply, ← Algebra.smul_def, LinearEquiv.map_smul, Pi.smul_apply,
        smul_eq_mul] using h
    · intro h
      choose z hz using h
      refine ⟨e.symm z, e.injective ?_⟩
      ext i
      simpa only [map_sub, Pi.sub_apply, ← Algebra.smul_def, LinearEquiv.map_smul, Pi.smul_apply,
        smul_eq_mul, LinearEquiv.apply_symm_apply] using hz i
  rw [isAdicComplete_iff]
  constructor
  · refine ⟨fun x hx => e.injective ?_⟩
    ext i
    rw [map_zero, Pi.zero_apply]
    apply IsHausdorff.haus' (I := Ideal.span {t})
    intro n
    simpa only [map_zero, Pi.zero_apply] using (hcoord x 0 n).mp (hx n) i
  · refine ⟨fun f hf => ?_⟩
    have hi i : ∃ L : A, ∀ n, e (f n) i ≡ L [SMOD (Ideal.span {t}) ^ n • (⊤ : Ideal A)] :=
      IsPrecomplete.prec' (I := Ideal.span {t}) _ (fun {m n} hmn =>
        (hcoord (f m) (f n) m).mp (hf hmn) i)
    choose L hL using hi
    exact ⟨e.symm L, fun n => (hcoord (f n) (e.symm L) n).mpr (by simpa using fun i => hL i n)⟩

private theorem quotient_idempotent_trivial {B : Type*} [CommRing B] [IsDomain B]
    (J : Ideal B) [IsAdicComplete J B] (z : B ⧸ J) (hz : IsIdempotentElem z) :
    z = 0 ∨ z = 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  let P : Polynomial B := Polynomial.X ^ 2 - Polynomial.X
  have hP : P.Monic := by
    apply Polynomial.Monic.sub_of_left
    · exact Polynomial.monic_X_pow _
    · simp
  have hroot : P.eval a ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [P, Polynomial.eval_sub, pow_two, sub_eq_zero] using hz.eq
  have hder : IsUnit (Ideal.Quotient.mk J (P.derivative.eval a)) := by
    change IsUnit _
    have hder' : Ideal.Quotient.mk J (P.derivative.eval a) = 2 * Ideal.Quotient.mk J a - 1 := by
      simp [P, two_mul, add_mul]
    rw [hder']
    apply isUnit_iff_dvd_one.mpr
    refine ⟨2 * Ideal.Quotient.mk J a - 1, ?_⟩
    linear_combination -4 * hz.eq
  obtain ⟨b, hb, hab⟩ := HenselianRing.is_henselian P hP a hroot hder
  have hb' : IsIdempotentElem b := by
    exact (by simpa [Polynomial.IsRoot, P, pow_two, sub_eq_zero] using hb : b * b = b)
  have hab' : Ideal.Quotient.mk J b = Ideal.Quotient.mk J a :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hab
  rw [← hab']
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hb' with h | h
  · left
    simp [h]
  · right
    simp [h]

private theorem artinian_local_of_idempotents {R : Type*} [CommRing R] [Nontrivial R]
    [IsArtinianRing R] (h : ∀ z : R, IsIdempotentElem z → z = 0 ∨ z = 1) :
    IsLocalRing R := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : R)
  have hy' : x ^ n * (x * y) = x ^ n := by
    simpa only [smul_eq_mul, mul_one, pow_succ, mul_assoc, eq_comm] using hy
  have hpow (m : ℕ) : x ^ n * (x * y) ^ m = x ^ n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, hy']
  have he : IsIdempotentElem ((x * y) ^ n) := by
    change (x * y) ^ n * (x * y) ^ n = (x * y) ^ n
    calc
      _ = (x ^ n * (x * y) ^ n) * y ^ n := by rw [← mul_right_comm, ← mul_pow x y]
      _ = _ := by rw [hpow n, mul_pow]
  rcases h _ he with hz | ho
  · right
    exact (show IsNilpotent x from ⟨n, by simpa [hz] using (hpow n).symm⟩).isUnit_one_sub
  · left
    have h' : (x * y) ^ n * (x * y) = (x * y) ^ n := by
      calc
        _ = (x ^ n * (x * y)) * y ^ n := by rw [mul_pow x y n, mul_right_comm]
        _ = _ := by rw [hy', mul_pow]
    rw [ho, one_mul] at h'
    exact isUnit_iff_dvd_one.mpr ⟨y, h'.symm⟩

private theorem complete_domain_local_of_artinian_quotient {B : Type*} [CommRing B] [IsDomain B]
    (J : Ideal B) [IsAdicComplete J B] [IsArtinianRing (B ⧸ J)] : IsLocalRing B := by
  have hJ : J ≤ (⊥ : Ideal B).jacobson := IsAdicComplete.le_jacobson_bot J
  have hlocal : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_of_le_jacobson_bot J hJ
  obtain ⟨M, hM, hbot⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  have hJM : J ≤ M := hJ.trans (sInf_le ⟨hbot, hM⟩)
  have hnot : J ≠ ⊤ := fun hj => hM.ne_top (top_le_iff.mp (hj ▸ hJM))
  letI : Nontrivial (B ⧸ J) := (Ideal.Quotient.nontrivial_iff).mpr hnot
  letI : IsLocalRing (B ⧸ J) := artinian_local_of_idempotents (quotient_idempotent_trivial J)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro b
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (Ideal.Quotient.mk J b) with h | h
  · exact Or.inl (h.of_map (Ideal.Quotient.mk J))
  · exact Or.inr ((show IsUnit (Ideal.Quotient.mk J (1 - b)) by simpa using h).of_map _)

open scoped PowerSeries LaurentSeries

private theorem integralClosure_laurent_complete_local (K L : Type*) [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    [Algebra.IsSeparable (LaurentSeries K) L] :
    letI : Algebra (PowerSeries K) L := ((algebraMap (LaurentSeries K) L).comp
      (algebraMap (PowerSeries K) (LaurentSeries K))).toAlgebra
    let B := integralClosure (PowerSeries K) L
    IsAdicComplete (Ideal.span {algebraMap (PowerSeries K) B PowerSeries.X}) B ∧
      IsLocalRing B ∧ IsDedekindDomain B := by
  letI : Algebra (PowerSeries K) L := ((algebraMap (LaurentSeries K) L).comp
    (algebraMap (PowerSeries K) (LaurentSeries K))).toAlgebra
  letI : IsScalarTower (PowerSeries K) (LaurentSeries K) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let A := PowerSeries K
  let B := integralClosure A L
  letI : Module.Finite A B := IsIntegralClosure.finite A (LaurentSeries K) L B
  letI : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (fun x y h =>
      (IsFractionRing.injective A (LaurentSeries K)) ((algebraMap (LaurentSeries K) L).injective (by
        exact congrArg (algebraMap B L) h)))
  letI : Module.Free A B := Module.free_of_finite_type_torsion_free'
  let p : Ideal A := Ideal.span {PowerSeries.X}
  let J : Ideal B := p.map (algebraMap A B)
  have hJ : J = Ideal.span {algebraMap A B PowerSeries.X} := by
    simp [J, p, Ideal.map_span]
  haveI hcomplete : IsAdicComplete J B := hJ ▸ finite_free_complete_span PowerSeries.X
  have hp : p = RingHom.ker (PowerSeries.constantCoeff (R := K)) := by
    ext a
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  letI hpmax : p.IsMaximal := hp ▸ RingHom.ker_isMaximal_of_surjective _
    PowerSeries.constantCoeff_surj
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Algebra (A ⧸ p) (B ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (show p.map (algebraMap A B) ≤ J from le_rfl))
  letI : IsScalarTower A (A ⧸ p) (B ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite (A ⧸ p) (B ⧸ J) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ J)
  letI : IsArtinianRing (B ⧸ J) := IsArtinianRing.of_finite (A ⧸ p) (B ⧸ J)
  exact ⟨hJ ▸ hcomplete, complete_domain_local_of_artinian_quotient J,
    integralClosure.isDedekindDomain A (LaurentSeries K) L⟩

private theorem complete_of_pow_complete {B : Type*} [CommRing B] (I : Ideal B) {d : ℕ}
    (hd : 0 < d) [IsAdicComplete (I ^ d) B] : IsAdicComplete I B := by
  rw [isAdicComplete_iff]
  constructor
  · refine ⟨fun x hx => IsHausdorff.haus' (I := I ^ d) x (fun n => ?_)⟩
    simpa only [pow_mul] using hx (d * n)
  · refine ⟨fun f hf => ?_⟩
    have hf' {m n : ℕ} (hmn : m ≤ n) :
        f (d * m) ≡ f (d * n) [SMOD (I ^ d) ^ m • (⊤ : Ideal B)] := by
      simpa only [pow_mul] using hf (Nat.mul_le_mul_left d hmn)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I ^ d) (fun n => f (d * n)) hf'
    refine ⟨L, fun n => ?_⟩
    have hn : n ≤ d * n := by
      simpa only [one_mul] using Nat.mul_le_mul_right n (Nat.one_le_of_lt hd)
    refine (hf hn).trans ?_
    rw [SModEq.sub_mem]
    have h := hL n
    rw [SModEq.sub_mem, ← pow_mul] at h
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at h ⊢
    exact Ideal.pow_le_pow_right hn h

private theorem square_of_square_residue {B : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [NeZero (2 : IsLocalRing.ResidueField B)] (a : B) (ha : IsUnit a)
    (hs : IsSquare (IsLocalRing.residue B a)) : IsSquare a := by
  let J := IsLocalRing.maximalIdeal B
  obtain ⟨c, hc⟩ := hs
  obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective c
  let P : Polynomial B := Polynomial.X ^ 2 - Polynomial.C a
  have hroot : P.eval b ∈ J := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [P, pow_two, hb, hc]
  have hder : IsUnit (Ideal.Quotient.mk J (P.derivative.eval b)) := by
    have hder' : Ideal.Quotient.mk J (P.derivative.eval b) =
        (2 : IsLocalRing.ResidueField B) * c := by
      change IsLocalRing.residue B (P.derivative.eval b) = _
      simp [P, hb, two_mul, add_mul]
    rw [hder']
    change IsUnit ((2 : IsLocalRing.ResidueField B) * c)
    apply isUnit_iff_ne_zero.mpr
    apply mul_ne_zero (NeZero.ne _)
    intro hh
    exact (ha.map (IsLocalRing.residue B)).ne_zero (by simp [hc, hh])
  obtain ⟨z, hz, -⟩ := HenselianRing.is_henselian P (Polynomial.monic_X_pow_sub_C a (by decide))
    b hroot hder
  exact ⟨z, by simpa [Polynomial.IsRoot, P, pow_two, sub_eq_zero, eq_comm] using hz⟩

private theorem integralClosure_laurent_odd_ramification {K L : Type*} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Module.Finite (LaurentSeries K) L]
    [Algebra.IsSeparable (LaurentSeries K) L]
    (hodd : Odd (Module.finrank (LaurentSeries K) L)) :
    let A := PowerSeries K
    letI : Algebra A L := ((algebraMap (LaurentSeries K) L).comp
      (algebraMap A (LaurentSeries K))).toAlgebra
    let B := integralClosure A L
    ∃ (hlocal : IsLocalRing B), letI := hlocal
      ∃ e : ℕ, Odd e ∧
        (Ideal.span ({PowerSeries.X} : Set A)).map (algebraMap A B) =
          IsLocalRing.maximalIdeal B ^ e ∧
        IsAdicComplete (IsLocalRing.maximalIdeal B) B ∧ IsDiscreteValuationRing B ∧
        Odd ((Ideal.span ({PowerSeries.X} : Set A)).inertiaDeg' (IsLocalRing.maximalIdeal B)) := by
  let A := PowerSeries K
  letI : Algebra A L := ((algebraMap (LaurentSeries K) L).comp
    (algebraMap A (LaurentSeries K))).toAlgebra
  letI : IsScalarTower A (LaurentSeries K) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := integralClosure A L
  let p : Ideal A := Ideal.span {PowerSeries.X}
  let J : Ideal B := p.map (algebraMap A B)
  obtain ⟨hJcomp, hlocal, hDed⟩ := integralClosure_laurent_complete_local (K := K) (L := L)
  letI : IsLocalRing B := hlocal
  letI : IsDedekindDomain B := hDed
  have hJ : J = Ideal.span {algebraMap A B PowerSeries.X} := by simp [J, p, Ideal.map_span]
  letI hJcomp' : IsAdicComplete J B := hJ.symm ▸ hJcomp
  let P := IsLocalRing.maximalIdeal B
  have hp : p = RingHom.ker (PowerSeries.constantCoeff (R := K)) := by
    ext a
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  letI hpmax : p.IsMaximal := hp ▸ RingHom.ker_isMaximal_of_surjective _
    PowerSeries.constantCoeff_surj
  have hp0 : p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr PowerSeries.X_ne_zero
  have hJ0 : J ≠ ⊥ := by
    rw [hJ]
    apply Ideal.span_singleton_eq_bot.not.mpr
    intro h
    apply (PowerSeries.X_ne_zero (R := K))
    apply IsFractionRing.injective A (LaurentSeries K)
    apply (algebraMap (LaurentSeries K) L).injective
    have h' := congrArg (algebraMap B L) h
    change algebraMap (LaurentSeries K) L (algebraMap A (LaurentSeries K) PowerSeries.X) = _
      at h'
    simpa only [map_zero] using h'
  have hJP : J ≤ P := (IsAdicComplete.le_jacobson_bot (I := J) (R := B)).trans
    (sInf_le ⟨bot_le, IsLocalRing.maximalIdeal.isMaximal B⟩)
  have hP0 : P ≠ ⊥ := fun h => hJ0 (le_bot_iff.mp (h ▸ hJP))
  have hnfield : ¬ IsField B := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hP0
  let hT := IsDiscreteValuationRing.TFAE B hnfield
  have hall : ∀ (I : Ideal B), I ≠ ⊥ → ∃ n : ℕ, I = IsLocalRing.maximalIdeal B ^ n :=
    (hT.out 2 6).mp hDed
  obtain ⟨e, he⟩ := hall J hJ0
  have hr : p.ramificationIdx' P = e := Ideal.ramificationIdx'_spec
    (show J ≤ P ^ e from he.le) (show ¬ J ≤ P ^ (e + 1) from by
      rw [he]
      exact (Ideal.pow_succ_lt_pow hP0 e).not_ge)
  letI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (LaurentSeries K) L
  letI : Module.Finite A B := IsIntegralClosure.finite A (LaurentSeries K) L B
  have hprod := Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing B (LaurentSeries K) L hp0
  rw [show IsLocalRing.maximalIdeal B = P from rfl, hr] at hprod
  obtain ⟨heodd, hfodd⟩ := Nat.odd_mul.mp (hprod ▸ hodd)
  letI : IsAdicComplete (P ^ e) B := he ▸ hJcomp'
  exact ⟨hlocal, e, heodd, he, complete_of_pow_complete P heodd.pos, (hT.out 2 0).mp hDed, hfodd⟩

private theorem unit_squareClass_of_residue {B : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [NeZero (2 : IsLocalRing.ResidueField B)] (u v : Bˣ)
    (hs : IsSquare (IsLocalRing.residue B (u : B) / IsLocalRing.residue B (v : B))) :
    ∃ z : B, (u : B) = (v : B) * z ^ 2 := by
  let w := u / v
  let r := IsLocalRing.residue B
  have hw : r (w : B) = r (u : B) / r (v : B) := by
    change (↑(Units.map r.toMonoidHom (u / v)) : IsLocalRing.ResidueField B) = _
    rw [map_div, Units.val_div_eq_div_val]
    rfl
  obtain ⟨z, hz⟩ := square_of_square_residue (w : B) w.isUnit (hw.symm ▸ hs)
  refine ⟨z, ?_⟩
  rw [pow_two, ← hz]
  change (u : B) = ((v * w : Bˣ) : B)
  congr 1
  dsimp [w]
  rw [div_eq_mul_inv, mul_left_comm v u, mul_inv_cancel, mul_one]

private theorem uniformizer_associated_pow {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] {t π : B} (hπ : Irreducible π)
    (hP : IsLocalRing.maximalIdeal B = Ideal.span {π}) {e : ℕ}
    (he : Ideal.span {t} = IsLocalRing.maximalIdeal B ^ e) :
    ∃ v : Bˣ, t = v * π ^ e := by
  have h : Ideal.span {t} = Ideal.span {π ^ e} := by
    rw [he, hP, Ideal.span_singleton_pow]
  obtain ⟨v, hv⟩ := (Ideal.span_singleton_eq_span_singleton.mp h).symm
  exact ⟨v, hv.symm.trans (mul_comm _ _)⟩

private theorem zpow_even_eq_sq {L : Type*} [Field L] (π : L) {n : ℤ}
    (hn : Even n) : ∃ y : L, π ^ n = y ^ 2 := by
  obtain ⟨m, hm⟩ := hn
  refine ⟨π ^ m, ?_⟩
  rw [hm, ← two_mul, mul_comm 2 m, zpow_mul]
  exact zpow_natCast (π ^ m) 2

private theorem zpow_odd_eq_odd_mul_sq {L : Type*} [Field L] (π : L) (hπ : π ≠ 0)
    {n : ℤ} (hn : Odd n) {e : ℕ} (he : Odd e) :
    ∃ y : L, π ^ n = π ^ e * y ^ 2 := by
  have h : Odd (e : ℤ) := by exact_mod_cast he
  obtain ⟨y, hy⟩ := zpow_even_eq_sq π (hn.sub_odd h)
  refine ⟨y, ?_⟩
  rw [← hy, ← zpow_natCast, ← zpow_add₀ hπ]
  congr 1
  omega

universe u v

private def OddSquareDescent (K : Type u) [Field K] : Prop :=
  ∀ (E : Type v) [Field E] [Algebra K E] [Module.Finite K E],
    Odd (Module.finrank K E) → ∀ x : E, ∃ a : K, ∃ y : E, x = algebraMap K E a * y ^ 2

set_option maxHeartbeats 1800000 in
private theorem laurent_odd_square_descent_separable {K : Type u} {L : Type v} [Field K] [Field L]
    [NeZero (2 : K)] [Algebra (LaurentSeries K) L] [Module.Finite (LaurentSeries K) L]
    [Algebra.IsSeparable (LaurentSeries K) L]
    (hK : OddSquareDescent.{u,v} K) (hodd : Odd (Module.finrank (LaurentSeries K) L))
    (x : L) : ∃ a : LaurentSeries K, ∃ y : L, x = algebraMap (LaurentSeries K) L a * y ^ 2 := by
  classical
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  let A := PowerSeries K
  let f := algebraMap (LaurentSeries K) L
  letI : Algebra A L := (f.comp (algebraMap A (LaurentSeries K))).toAlgebra
  letI : IsScalarTower A (LaurentSeries K) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := integralClosure A L
  obtain ⟨hlocal, e, heodd, he, hcomp, hdvr, hfodd⟩ :=
    integralClosure_laurent_odd_ramification hodd
  letI : IsLocalRing B := hlocal
  let P := IsLocalRing.maximalIdeal B
  let p : Ideal A := Ideal.span {PowerSeries.X}
  letI : IsAdicComplete P B := hcomp
  letI : IsDiscreteValuationRing B := hdvr
  letI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (LaurentSeries K) L
  let g := algebraMap B L
  let R := B ⧸ P
  letI : Field R := Ideal.Quotient.field P
  let r : B →+* R := Ideal.Quotient.mk P
  let c : K →+* B := (algebraMap A B).comp PowerSeries.C
  letI : Algebra K R := (r.comp c).toAlgebra
  have hR : Odd (Module.finrank K R) := by
    change Odd (p.inertiaDeg' P) at hfodd
    unfold Ideal.inertiaDeg' at hfodd
    split at hfodd
    next hpP =>
      letI : Algebra (A ⧸ p) R := Ideal.Quotient.algebraQuotientOfLEComap hpP.ge
      let i : K ≃+* (A ⧸ p) := (RingEquiv.ofBijective ((Ideal.Quotient.mk p).comp PowerSeries.C) ⟨by
        intro a b hab
        have h : Ideal.Quotient.mk p (PowerSeries.C (a - b)) = 0 := by
          simpa only [RingHom.comp_apply, map_sub, sub_eq_zero] using hab
        have hd := (Ideal.Quotient.eq_zero_iff_mem).mp h
        rw [show p = Ideal.span {PowerSeries.X} from rfl, Ideal.mem_span_singleton,
          PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C, sub_eq_zero] at hd
        exact hd, by
        intro z
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        refine ⟨PowerSeries.constantCoeff z, ?_⟩
        change Ideal.Quotient.mk p (PowerSeries.C (PowerSeries.constantCoeff z)) = _
        apply sub_eq_zero.mp
        rw [← map_sub]
        apply (Ideal.Quotient.eq_zero_iff_mem).mpr
        rw [show p = Ideal.span {PowerSeries.X} from rfl, Ideal.mem_span_singleton,
          PowerSeries.X_dvd_iff]
        simp⟩)
      have h := Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl R) (by
        ext a
        rfl)
      exact h.symm ▸ hfodd
    next => exact (by simpa using hfodd : False).elim
  letI : Module.Finite K R := Module.finite_of_finrank_pos hR.pos
  letI : NeZero (2 : R) := ⟨by
    rw [← map_ofNat (algebraMap K R) 2]
    exact (map_ne_zero (algebraMap K R)).2 (NeZero.ne (2 : K))⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  let t : LaurentSeries K := HahnSeries.single 1 1
  have ht : ∃ v : Bˣ, f t = g (v : B) * g π ^ e := by
    obtain ⟨v, hv⟩ := uniformizer_associated_pow (t := algebraMap A B PowerSeries.X) hπ
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ)
      (by simpa only [Ideal.map_span, Set.image_singleton] using he)
    refine ⟨v, ?_⟩
    have hb := congrArg g hv
    change f (algebraMap A (LaurentSeries K) PowerSeries.X) = g ((v : B) * π ^ e) at hb
    have htx : algebraMap A (LaurentSeries K) PowerSeries.X = t := PowerSeries.coe_X
    rw [htx, map_mul, map_pow] at hb
    exact hb
  obtain ⟨v, hv⟩ := ht
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  change x = g (u : B) * g π ^ n at hu
  have hπ0 : g π ≠ 0 := fun h => hπ.ne_zero (IsFractionRing.injective B L (h.trans (map_zero g).symm))
  have hpow : ∃ b : ℕ, ∃ y : L, g π ^ n = (g π ^ e) ^ b * y ^ 2 := by
    rcases Int.even_or_odd n with hn | hn
    · obtain ⟨y, hy⟩ := zpow_even_eq_sq (g π) hn
      exact ⟨0, y, by simpa using hy⟩
    · obtain ⟨y, hy⟩ := zpow_odd_eq_odd_mul_sq (g π) hπ0 hn heodd
      exact ⟨1, y, by simpa using hy⟩
  obtain ⟨b, y, hy⟩ := hpow
  let w := u / v ^ b
  have huv : u = w * v ^ b := (div_mul_cancel u (v ^ b)).symm
  have hxu : x = f (t ^ b) * g (w : B) * y ^ 2 := by
    rw [hu, huv, hy, map_pow f, hv, mul_pow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    ring
  obtain ⟨a, z, hz⟩ := hK R hR (r (w : B))
  have hca : c a ≠ 0 := by
    intro h
    have hr := (w.isUnit.map r).ne_zero
    apply hr
    rw [hz]
    change r (c a) * z ^ 2 = 0
    rw [h, map_zero, zero_mul]
  let aU : Bˣ := (isUnit_iff_ne_zero.mpr (fun ha => hca (by simp [ha])) : IsUnit a).unit.map c
  have haU : (aU : B) = c a := by
    simp [aU, IsUnit.unit_spec]
  have hres : IsSquare (r (w : B) / r (aU : B)) := by
    rw [haU, hz]
    change IsSquare (r (c a) * z ^ 2 / r (c a))
    have hrc : r (c a) ≠ 0 := by rw [← haU]; exact (aU.isUnit.map r).ne_zero
    rw [mul_comm, mul_div_cancel_right₀ _ hrc]
    exact IsSquare.sq z
  letI : NeZero (2 : IsLocalRing.ResidueField B) := ⟨NeZero.ne (2 : R)⟩
  obtain ⟨s, hs⟩ := unit_squareClass_of_residue w aU hres
  have hgca : g (c a) = f (HahnSeries.C a) := by
    change f (algebraMap A (LaurentSeries K) (PowerSeries.C a)) = _
    exact congrArg f (PowerSeries.coe_C a)
  refine ⟨t ^ b * HahnSeries.C a, g s * y, ?_⟩
  rw [hxu, hs, haU, map_mul g, map_pow g, hgca, map_mul f, mul_pow]
  ac_rfl

private theorem squareClass_of_odd_pow {E : Type*} [Field E] {q : ℕ} (hq : Odd q)
    (x : E) (hx : x ≠ 0) : ∃ y : E, x = x ^ q * y ^ 2 := by
  obtain ⟨m, rfl⟩ := hq
  refine ⟨(x ^ m)⁻¹, ?_⟩
  have hm : x ^ m ≠ 0 := pow_ne_zero _ hx
  rw [pow_succ, mul_comm 2 m, pow_mul]
  field_simp

private theorem isSquare_of_isSquare_odd_pow {E : Type*} [Field E] {q : ℕ} (hq : Odd q)
    (x : E) (hs : IsSquare (x ^ q)) : IsSquare x := by
  by_cases hx : x = 0
  · exact hx ▸ IsSquare.zero
  obtain ⟨y, hy⟩ := squareClass_of_odd_pow hq x hx
  exact hy ▸ hs.mul (IsSquare.sq y)

private theorem isSquare_iff_odd_extension {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (hodd : Odd (Module.finrank F E)) (x : F) :
    IsSquare (algebraMap F E x) ↔ IsSquare x := by
  refine ⟨fun h => ?_, fun h => h.map (algebraMap F E)⟩
  apply isSquare_of_isSquare_odd_pow hodd
  simpa only [Algebra.norm_algebraMap] using h.map (Algebra.norm F : E →* F)

private theorem odd_ringExpChar (F : Type*) [Field F] [NeZero (2 : F)] :
    Odd (ringExpChar F) := by
  rcases expChar_is_prime_or_one F (ringExpChar F) with hp | h
  · have hn : ringExpChar F ≠ 2 := by
      intro he
      have he' : ExpChar F 2 := he ▸ (inferInstance : ExpChar F (ringExpChar F))
      cases he' with
      | prime hp => exact NeZero.ne (2 : F) (by exact_mod_cast CharP.cast_eq_zero F 2)
    exact hp.odd_of_ne_two hn
  · simp [h]

private theorem pureInseparable_squareClass_rep {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsPurelyInseparable F E] [NeZero (2 : F)] (x : E) :
    ∃ a : F, ∃ y : E, x = algebraMap F E a * y ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem F (ringExpChar F) x
  obtain ⟨y, hy⟩ := squareClass_of_odd_pow ((odd_ringExpChar F).pow (n := n)) x hx
  exact ⟨a, y, hy.trans (congrArg (fun v => v * y ^ 2) ha.symm)⟩

set_option maxHeartbeats 900000 in
private theorem laurent_odd_square_descent {K : Type u} [Field K] [NeZero (2 : K)]
    (hK : OddSquareDescent.{u,v} K) : OddSquareDescent.{u,v} (LaurentSeries K) := by
  intro L _ _ _ hodd x
  let F := LaurentSeries K
  let S := separableClosure F L
  haveI : NeZero (2 : F) := ⟨by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).2 (NeZero.ne (2 : K))⟩
  letI : NeZero (2 : S) := ⟨by
    rw [← map_ofNat (algebraMap F S) 2]
    exact (map_ne_zero (algebraMap F S)).2 (NeZero.ne (2 : F))⟩
  have hS : Odd (Module.finrank F S) := (Nat.odd_mul.mp
    ((Module.finrank_mul_finrank F S L).symm ▸ hodd)).1
  obtain ⟨b, z, hz⟩ := pureInseparable_squareClass_rep (F := S) x
  obtain ⟨a, y, hy⟩ := laurent_odd_square_descent_separable hK hS b
  refine ⟨a, algebraMap S L y * z, ?_⟩
  rw [hz, hy, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, mul_pow, mul_assoc]

open OMA.S_mo_478234 in
private theorem stage_odd_square_descent (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] (h2 : ∀ m, NeZero (2 : stage k m)) (m : ℕ) :
    OddSquareDescent.{u,v} (stage k m) := by
  induction m with
  | zero =>
    change OddSquareDescent.{u,v} k
    intro L _ _ _ _ x
    obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 x
    exact ⟨a, 1, by simpa using ha.symm⟩
  | succ m ih =>
    letI := h2 m
    exact laurent_odd_square_descent ih

section SquareDescentLimit

open Polynomial OMA.S_mo_478234

set_option maxHeartbeats 800000 in
private theorem odd_square_descent_of_directed {A : Type u} [Field A]
    (K : ℕ → Type u) [∀ i, Field (K i)]
    (f : ∀ i, K i →+* A) (hdir : Directed (· ≤ ·) (fun i => (f i).range))
    (hsur : ∀ a : A, ∃ i, a ∈ (f i).range)
    (hK : ∀ i, OddSquareDescent.{u,u} (K i)) : OddSquareDescent.{u,u} A := by
  intro E _ _ _ hodd x
  classical
  have hfinite (s : Finset A) : ∃ i, ∀ a ∈ s, a ∈ (f i).range := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := hsur a
      obtain ⟨l, hil, hjl⟩ := hdir i j
      refine ⟨l, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hjl hj
      · exact hil (hi b hb)
  let p := minpoly A x
  obtain ⟨i, hi⟩ := hfinite p.coeffs
  have hlifts : p ∈ Polynomial.lifts (f i) :=
    (Polynomial.lifts_iff_coeffs_subset_range (f := f i) p).2 (fun a ha => hi a ha)
  obtain ⟨q, hq⟩ := hlifts
  change q.map (f i) = p at hq
  have hxint : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  have hqmon : q.Monic := (Polynomial.monic_map_iff (f := f i)).mp (hq.symm ▸ minpoly.monic hxint)
  have hqirr : Irreducible q :=
    Polynomial.Monic.irreducible_of_irreducible_map (f i) q hqmon (hq.symm ▸ minpoly.irreducible hxint)
  letI : Fact (Irreducible q) := ⟨hqirr⟩
  let B := AdjoinRoot q
  have hB : Odd (Module.finrank (K i) B) := by
    change Odd (Module.finrank (K i) ((K i)[X] ⧸ Ideal.span {q}))
    rw [finrank_quotient_span_eq_natDegree, ← q.natDegree_map (f i), hq]
    exact hodd.of_dvd_nat (minpoly.degree_dvd hxint)
  letI : Module.Finite (K i) B := Module.finite_of_finrank_pos hB.pos
  let g := (algebraMap A E).comp (f i)
  have hg : q.eval₂ g x = 0 := by
    rw [← Polynomial.eval₂_map, hq]
    exact minpoly.aeval A x
  let j := AdjoinRoot.lift g x hg
  obtain ⟨a, y, hy⟩ := hK i B hB (AdjoinRoot.root q)
  refine ⟨f i a, j y, ?_⟩
  have he := congrArg j hy
  change j (AdjoinRoot.root q) = j (AdjoinRoot.of q a * y ^ 2) at he
  simpa only [AdjoinRoot.lift_root, AdjoinRoot.lift_of, map_mul, map_pow, RingHom.comp_apply, j, g]
    using he

private theorem directLimit_odd_square_descent_of_surjective {A : Type u} [Field A]
    (K : ℕ → Type u) [∀ i, Field (K i)]
    (f : ∀ i j, i ≤ j → K i →+* K j) [DirectedSystem K (f · · ·)]
    (g : DirectLimit K f →+* A) (hg : Function.Surjective g)
    (hK : ∀ i, OddSquareDescent.{u,u} (K i)) : OddSquareDescent.{u,u} A := by
  apply odd_square_descent_of_directed K (fun i => g.comp (DirectLimit.Ring.of K f i)) _ _ hK
  · intro i j
    refine ⟨max i j, ?_, ?_⟩
    · rintro a ⟨x, rfl⟩
      exact ⟨f i _ (le_max_left i j) x, congrArg g (DirectLimit.Ring.of_f (le_max_left i j) x)⟩
    · rintro a ⟨x, rfl⟩
      exact ⟨f j _ (le_max_right i j) x, congrArg g (DirectLimit.Ring.of_f (le_max_right i j) x)⟩
  · intro a
    obtain ⟨b, rfl⟩ := hg a
    induction b using DirectLimit.induction with
    | _ i x => exact ⟨i, x, rfl⟩

private theorem directLimit_odd_square_descent (K : ℕ → Type u) [∀ i, Field (K i)]
    (f : ∀ i j, i ≤ j → K i →+* K j) [DirectedSystem K (f · · ·)]
    (hK : ∀ i, OddSquareDescent.{u,u} (K i)) : OddSquareDescent.{u,u} (DirectLimit K f) :=
  directLimit_odd_square_descent_of_surjective K f (RingHom.id _) Function.surjective_id hK

private theorem union_odd_square_descent (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] : OddSquareDescent.{u,u} (unionField k) :=
  directLimit_odd_square_descent (stage k) (inclusion k)
    (stage_odd_square_descent k (neZero_two_stage k))

end SquareDescentLimit

open scoped BigOperators
open OMA.S_mo_478234

section Pullback

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (p : G →* H) (hp : Continuous p)

private def pullCochain (n : ℕ) : Cochain H n →ₗ[ZMod 2] Cochain G n where
  toFun f := ⟨f.val.comp ⟨fun x i => p (x i),
      continuous_pi fun i => hp.comp (continuous_apply i)⟩, by
    intro g x
    change f.val (fun i => p (g * x i)) = f.val (fun i => p (x i))
    simp only [map_mul]
    exact f.property (p g) (fun i => p (x i))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pullCochain_differential (n : ℕ) (f : Cochain H n) :
    pullCochain p hp (n + 1) (differential H n f) =
      differential G n (pullCochain p hp n f) := by
  apply Subtype.ext
  ext x
  change ((∑ i : Fin (n + 2), f.val.comp (face H n i)) (fun j => p (x j))) =
    ((∑ i : Fin (n + 2), (pullCochain p hp n f).val.comp (face G n i)) x)
  simp only [ContinuousMap.sum_apply]
  rfl

private noncomputable def pullCohomology (n : ℕ) : cohomology H n →ₗ[ZMod 2] cohomology G n := by
  let R₁ := LinearMap.range (differential H n)
  let R₂ := LinearMap.range (differential G n)
  have hR : R₁ ≤ R₂.comap (pullCochain p hp (n + 1)) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨pullCochain p hp n f, (pullCochain_differential p hp n f).symm⟩
  let Q := R₁.mapQ R₂ (pullCochain p hp (n + 1)) hR
  refine (Q.comp (cohomology H n).subtype).codRestrict _ ?_
  rintro ⟨_, f, hf, rfl⟩
  refine ⟨pullCochain p hp (n + 1) f, ?_, rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [← pullCochain_differential p hp, LinearMap.mem_ker.mp hf, map_zero]

end Pullback

private theorem kummerCharacter_mul {F : Type*} [Field F] [NeZero (2 : F)]
    (x : F) (g h : absoluteGalois F) :
    kummerCharacter F x (g * h) = kummerCharacter F x g + kummerCharacter F x h := by
  classical
  letI : NeZero (↑(2 : ℕ) : SeparableClosure F) := ⟨by
    rw [← map_natCast (algebraMap F (SeparableClosure F)) 2]
    exact (map_ne_zero (algebraMap F (SeparableClosure F))).2 (NeZero.ne (2 : F))⟩
  let r := (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) x) 2).choose
  have hr : r ^ 2 = algebraMap F (SeparableClosure F) x :=
    (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) x) 2).choose_spec
  have hsign (s : absoluteGalois F) : s r = r ∨ s r = -r := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hr, AlgEquiv.commutes]
  have heval (s : absoluteGalois F) :
      kummerCharacter F x s = if s r = r then 0 else 1 := by
    unfold kummerCharacter
    change (Set.indicator (SetLike.coe (MulAction.stabilizer (absoluteGalois F) r))ᶜ
      (fun _ => (1 : ZMod 2)) s) = _
    simp [Set.indicator, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, ite_not]
  simp only [heval, AlgEquiv.mul_apply]
  by_cases hg : g r = r
  · by_cases hh : h r = r
    · simp [hg, hh]
    · have hgh : g (h r) ≠ r := fun he => hh (g.injective (he.trans hg.symm))
      simp [hg, hh, hgh]
  · by_cases hh : h r = r
    · simp [hg, hh]
    · have hg' := (hsign g).resolve_left hg
      have hh' := (hsign h).resolve_left hh
      have hgh : g (h r) = r := by rw [hh', map_neg, hg', neg_neg]
      simp only [hg, hh, hgh, if_true, if_false]
      decide

private theorem add_self_zmod_two (a : ZMod 2) : a + a = 0 := by
  simpa [two_mul] using (show (2 : ZMod 2) * a = 0 by rw [show (2 : ZMod 2) = 0 by decide, zero_mul])

private theorem deletion_cup_zero {G : Type*} [Group G] (j : ℕ)
    (χ : Fin j → G → ZMod 2)
    (hχ : ∀ i a b, χ i (a * b) = χ i a + χ i b)
    (g : Fin (j + 2) → G) :
    ∑ i : Fin (j + 2), ∏ t : Fin j,
      χ t ((g (i.succAbove t.castSucc))⁻¹ * g (i.succAbove t.succ)) = 0 := by
  induction j with
  | zero =>
    simp only [Fin.prod_univ_zero]
    change (∑ _ : Fin 2, (1 : ZMod 2)) = 0
    rw [Fin.sum_univ_two]
    exact add_self_zmod_two 1
  | succ j ih =>
    let a := g (Fin.last j).castSucc.castSucc
    let b := g (Fin.last (j + 1)).castSucc
    let c := g (Fin.last (j + 2))
    let L := χ (Fin.last j)
    let f : (Fin (j + 1) → G) → ZMod 2 :=
      fun y => ∏ t : Fin j, χ t.castSucc ((y t.castSucc)⁻¹ * y t.succ)
    have hδ : ∑ i : Fin (j + 2),
        f (fun t => g (i.succAbove t).castSucc) = 0 :=
      ih (fun t => χ t.castSucc) (fun t => hχ t.castSucc) (fun t => g t.castSucc)
    let v := f (fun t => g t.castSucc.castSucc)
    let S := ∑ i : Fin (j + 1), f (fun t => g (i.castSucc.succAbove t).castSucc)
    have hSv : S + v = 0 := by
      rw [Fin.sum_univ_castSucc] at hδ
      simpa only [Fin.succAbove_last] using hδ
    have hS : S = v := by
      rw [← ZMod.neg_eq_self_mod_two v]
      exact eq_neg_of_add_eq_zero_left hSv
    have hprod (y : Fin (j + 2) → G) :
        (∏ t : Fin (j + 1), χ t ((y t.castSucc)⁻¹ * y t.succ)) =
          f (fun t => y t.castSucc) * L ((y (Fin.last j).castSucc)⁻¹ * y (Fin.last (j + 1))) := by
      rw [Fin.prod_univ_castSucc, Fin.succ_last]
      simp only [f, L, Fin.succ_castSucc]
    have hearly (i : Fin (j + 1)) :
        i.castSucc.castSucc.succAbove (Fin.last j).castSucc = (Fin.last (j + 1)).castSucc := by
      rw [Fin.succAbove_of_le_castSucc _ _
        (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))),
        Fin.succ_castSucc, Fin.succ_last]
    have hmid (t : Fin (j + 1)) :
        (Fin.last (j + 1)).castSucc.succAbove t.castSucc = t.castSucc.castSucc := by
      exact Fin.succAbove_of_castSucc_lt _ _
        (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last t))
    have hterm (i : Fin (j + 3)) :
        (∏ t : Fin (j + 1), χ t ((g (i.succAbove t.castSucc))⁻¹ * g (i.succAbove t.succ))) =
          f (fun t => g (i.succAbove t.castSucc)) *
          L ((g (i.succAbove (Fin.last j).castSucc))⁻¹ *
            g (i.succAbove (Fin.last (j + 1)))) :=
      hprod (fun t => g (i.succAbove t))
    simp only [hterm]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_succAbove_castSucc, hearly, Fin.succAbove_ne_last_last
      (Fin.castSucc_ne_last _), hmid, Fin.succAbove_last, ← Finset.sum_mul]
    change S * L (b⁻¹ * c) + v * L (a⁻¹ * c) + v * L (a⁻¹ * b) = 0
    rw [hS, show a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) by group, show L _ = L _ + L _ from hχ (Fin.last j) (a⁻¹ * b) (b⁻¹ * c)]
    rw [mul_add]
    calc
      _ = (v * L (b⁻¹ * c) + v * L (b⁻¹ * c)) +
          (v * L (a⁻¹ * b) + v * L (a⁻¹ * b)) := by ac_rfl
      _ = 0 := by simp only [add_self_zmod_two]

private theorem differential_symbol_zero {F : Type*} [Field F] [NeZero (2 : F)]
    (j : ℕ) (x : Fin j → F) :
    differential (absoluteGalois F) j (symbolCochain F j x) = 0 := by
  apply Subtype.ext
  ext g
  change (∑ i : Fin (j + 2), (symbolCochain F j x).val.comp (face (absoluteGalois F) j i)) g = 0
  simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply]
  exact deletion_cup_zero j (fun i => kummerCharacter F (x i))
    (fun i => kummerCharacter_mul (x i)) g

private noncomputable def symbolClass {F : Type*} [Field F] [NeZero (2 : F)]
    (n : ℕ) (x : Fin (n + 1) → F) : cohomology (absoluteGalois F) n :=
  ⟨_, ⟨symbolCochain F (n + 1) x, LinearMap.mem_ker.mpr (differential_symbol_zero _ _), rfl⟩⟩

open scoped Classical in
private theorem kummerCharacter_of_root {F : Type*} [Field F] [NeZero (2 : F)]
    {x : F} (r : SeparableClosure F) (hr : r ^ 2 = algebraMap F (SeparableClosure F) x)
    (g : absoluteGalois F) :
    kummerCharacter F x g = if g r = r then 0 else 1 := by
  classical
  letI : NeZero (↑(2 : ℕ) : SeparableClosure F) := ⟨by
    rw [← map_natCast (algebraMap F (SeparableClosure F)) 2]
    exact (map_ne_zero (algebraMap F (SeparableClosure F))).2 (NeZero.ne (2 : F))⟩
  let t := (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) x) 2).choose
  have ht : t ^ 2 = r ^ 2 :=
    (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) x) 2).choose_spec.trans hr.symm
  have heq : g t = t ↔ g r = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
    · rw [h]
    · simp [h]
  unfold kummerCharacter
  change (Set.indicator (SetLike.coe (MulAction.stabilizer (absoluteGalois F) t))ᶜ
    (fun _ => (1 : ZMod 2)) g) = _
  simp [Set.indicator, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, ite_not, heq]

private theorem kummerCharacter_eq_zero_iff {F : Type*} [Field F] [NeZero (2 : F)] (x : F) :
    (∀ g, kummerCharacter F x g = 0) ↔ IsSquare x := by
  classical
  constructor
  · intro h
    letI : NeZero (↑(2 : ℕ) : SeparableClosure F) := ⟨by
      rw [← map_natCast (algebraMap F (SeparableClosure F)) 2]
      exact (map_ne_zero (algebraMap F (SeparableClosure F))).2 (NeZero.ne (2 : F))⟩
    obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) x) 2
    have hfix : ∀ (g : absoluteGalois F), g r = r := by
      intro g
      by_contra hn
      have hg := h g
      rw [kummerCharacter_of_root r hr, if_neg hn] at hg
      exact one_ne_zero hg
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).mpr hfix
    refine ⟨y, (algebraMap F (SeparableClosure F)).injective ?_⟩
    rw [← hr, map_mul, pow_two]
  · rintro ⟨y, rfl⟩ g
    rw [kummerCharacter_of_root (algebraMap F (SeparableClosure F) y)
      (by rw [pow_two, map_mul]), AlgEquiv.commutes, if_pos rfl]

private theorem kummerCharacter_map_mul {F : Type*} [Field F] [NeZero (2 : F)]
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (g : absoluteGalois F) :
    kummerCharacter F (x * y) g = kummerCharacter F x g + kummerCharacter F y g := by
  classical
  letI : NeZero (↑(2 : ℕ) : SeparableClosure F) := ⟨by
    rw [← map_natCast (algebraMap F (SeparableClosure F)) 2]
    exact (map_ne_zero (algebraMap F (SeparableClosure F))).2 (NeZero.ne (2 : F))⟩
  obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) x) 2
  obtain ⟨s, hs⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) y) 2
  have hrs : (r * s) ^ 2 = algebraMap F (SeparableClosure F) (x * y) := by
    rw [mul_pow, hr, hs, map_mul]
  have hn : r * s ≠ 0 := by
    intro he
    apply (map_ne_zero (algebraMap F (SeparableClosure F))).mpr (mul_ne_zero hx hy)
    rw [← hrs, he, zero_pow (by decide)]
  have hneg : -(r * s) ≠ r * s := by
    intro h
    apply hn
    have hzero : (2 : SeparableClosure F) * (r * s) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hzero).resolve_left (NeZero.ne _)
  have hroot {t : SeparableClosure F} {a : F} (ht : t ^ 2 = algebraMap F (SeparableClosure F) a) :
      g t = t ∨ g t = -t := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, ht, AlgEquiv.commutes]
  rw [kummerCharacter_of_root (r * s) hrs, kummerCharacter_of_root r hr, kummerCharacter_of_root s hs]
  by_cases h₁ : g r = r <;> by_cases h₂ : g s = s
  · simp [map_mul, h₁, h₂]
  · have he : g (r * s) ≠ r * s := by
      rwa [map_mul, h₁, (hroot hs).resolve_left h₂, mul_neg]
    simp only [he, h₁, h₂, if_true, if_false, zero_add, add_zero]
  · have he : g (r * s) ≠ r * s := by
      rwa [map_mul, h₂, (hroot hr).resolve_left h₁, neg_mul]
    simp only [he, h₁, h₂, if_true, if_false, zero_add, add_zero]
  · have he : g (r * s) = r * s := by
      rw [map_mul, (hroot hr).resolve_left h₁, (hroot hs).resolve_left h₂, neg_mul_neg]
    simp only [he, h₁, h₂, if_true, if_false]
    exact (add_self_zmod_two 1).symm

private theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt := ZMod.val_lt a
  have he : a.val = 0 ∨ a.val = 1 := by omega
  rcases he with h | h
  · left
    simpa [h] using (ZMod.natCast_zmod_val a).symm
  · right
    simpa [h] using (ZMod.natCast_zmod_val a).symm

private theorem continuous_character_is_kummer {F : Type*} [Field F] [NeZero (2 : F)]
    (χ : C(absoluteGalois F, ZMod 2))
    (hχ : ∀ g h, χ (g * h) = χ g + χ h) :
    ∃ x : F, x ≠ 0 ∧ kummerCharacter F x = χ := by
  classical
  have h1 : χ 1 = 0 := by
    simpa only [one_mul, add_self_zmod_two] using hχ 1 1
  have hinv (g : absoluteGalois F) : χ g⁻¹ = χ g := by
    have h := hχ g⁻¹ g
    rw [inv_mul_cancel, h1] at h
    exact (eq_neg_of_add_eq_zero_left h.symm).trans (ZMod.neg_eq_self_mod_two _)
  by_cases hn : ∃ g, χ g ≠ 0
  · obtain ⟨g, hg⟩ := hn
    have hg1 := (zmod_two_cases (χ g)).resolve_left hg
    let H : ClosedSubgroup (absoluteGalois F) :=
      ⟨{ carrier := {s | χ s = 0}
         one_mem' := h1
         mul_mem' := fun {a b} ha hb => by
           change χ (a * b) = 0
           rw [hχ, show χ a = 0 from ha, show χ b = 0 from hb, add_zero]
         inv_mem' := fun {a} ha => (hinv a).trans ha },
       isClosed_singleton.preimage χ.continuous⟩
    let E := IntermediateField.fixedField H.toSubgroup
    have hng : g ∉ E.fixingSubgroup := by
      rw [InfiniteGalois.fixingSubgroup_fixedField H]
      exact hg
    obtain ⟨t, ht, hgt⟩ : ∃ t ∈ E, g t ≠ t := by
      by_contra! h
      exact hng ((IntermediateField.mem_fixingSubgroup_iff E g).mpr h)
    have hfix {s : absoluteGalois F} (hs : χ s = 0) : s t = t :=
      (IntermediateField.mem_fixedField_iff H.toSubgroup t).mp ht s hs
    have hmove {s : absoluteGalois F} (hs : χ s = 1) : s t = g t := by
      have hh : χ (g⁻¹ * s) = 0 := by
        rw [hχ, hinv, hg1, hs, add_self_zmod_two]
      have he := congrArg g (hfix hh)
      change g (g.symm (s t)) = g t at he
      simpa only [AlgEquiv.apply_symm_apply] using he
    let r := t - g t
    have hr0 : r ≠ 0 := sub_ne_zero.mpr (Ne.symm hgt)
    have hr (s : absoluteGalois F) :
        s r = if χ s = 0 then r else -r := by
      rcases zmod_two_cases (χ s) with hs | hs
      · have hsg : χ (s * g) = 1 := by rw [hχ, hs, hg1, zero_add]
        rw [if_pos hs, map_sub, hfix hs, ← AlgEquiv.mul_apply, hmove hsg]
      · have hsg : χ (s * g) = 0 := by rw [hχ, hs, hg1, add_self_zmod_two]
        rw [if_neg (hs.trans_ne one_ne_zero), map_sub, hmove hs, ← AlgEquiv.mul_apply, hfix hsg]
        exact (neg_sub _ _).symm
    obtain ⟨x, hx⟩ : r ^ 2 ∈ Set.range (algebraMap F (SeparableClosure F)) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro s
      rw [map_pow, hr]
      split <;> simp
    refine ⟨x, ?_, ?_⟩
    · intro he
      rw [he, map_zero] at hx
      exact pow_ne_zero 2 hr0 hx.symm
    · ext s
      rw [kummerCharacter_of_root r hx.symm, hr]
      rcases zmod_two_cases (χ s) with hs | hs
      · simp [hs]
      · have hn' : -r ≠ r := by
          intro he
          have htwo : (2 : SeparableClosure F) ≠ 0 := by
            rw [← map_ofNat (algebraMap F (SeparableClosure F)) 2]
            exact (map_ne_zero _).2 (NeZero.ne (2 : F))
          apply hr0
          exact (mul_eq_zero.mp (show (2 : SeparableClosure F) * r = 0 by
            linear_combination -he)).resolve_left htwo
        simp [hs, hn']
  · push Not at hn
    refine ⟨1, one_ne_zero, ?_⟩
    ext g
    rw [(kummerCharacter_eq_zero_iff 1).mpr IsSquare.one, hn]

private theorem differential_zero_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : differential G 0 = 0 := by
  ext f g
  change (∑ i : Fin 2, f.val (fun t => g (i.succAbove t))) = 0
  rw [Fin.sum_univ_two]
  have h : f.val (fun t => g ((0 : Fin 2).succAbove t)) =
      f.val (fun t => g ((1 : Fin 2).succAbove t)) := by
    convert f.property ((g 1) * (g 0)⁻¹) (fun _ => g 0) using 2 <;>
      ext t <;> fin_cases t <;> simp [Fin.succAbove, mul_assoc]
  rw [h]
  exact (show (2 : ZMod 2) = 0 by decide) ▸ (two_mul _).symm.trans (zero_mul _)

private def firstCharacter {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Cochain G 1 →ₗ[ZMod 2] C(G, ZMod 2) where
  toFun f := f.val.comp ⟨fun g => ![1, g], continuous_pi fun i => by
    fin_cases i
    · exact continuous_const
    · exact continuous_id⟩
  map_add' f g := by ext; rfl
  map_smul' r f := by ext; rfl

private theorem firstCharacter_eval {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (f : Cochain G 1) (g : G) :
    firstCharacter f g = f.val ![1, g] := rfl

private theorem firstCharacter_injective {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Function.Injective (firstCharacter (G := G)) := by
  intro f h he
  apply Subtype.ext
  ext a
  have ha : (fun i => (a 0)⁻¹ * a i) = ![1, (a 0)⁻¹ * a 1] := by
    funext i
    fin_cases i <;> simp
  have hf := f.property (a 0)⁻¹ a
  have hh := h.property (a 0)⁻¹ a
  rw [ha] at hf hh
  exact hf.symm.trans ((congrArg (fun t : C(G, ZMod 2) => t ((a 0)⁻¹ * a 1)) he).trans hh)

private theorem firstCharacter_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {f : Cochain G 1} (hf : differential G 1 f = 0) (a b : G) :
    firstCharacter f (a * b) = firstCharacter f a + firstCharacter f b := by
  have ha := f.property a⁻¹ ![a, a * b]
  have htr : (fun i => a⁻¹ * (![a, a * b] : Fin 2 → G) i) = ![1, b] := by
    funext i
    fin_cases i <;> simp
  rw [htr] at ha
  have hd := congrArg (fun f : Cochain G 2 => f.val ![1, a, a * b]) hf
  change (∑ i : Fin 3, f.val (fun t => (![1, a, a * b] : Fin 3 → G) (i.succAbove t))) = 0 at hd
  have h0 : (fun t => (![1, a, a * b] : Fin 3 → G) ((0 : Fin 3).succAbove t)) =
      ![a, a * b] := by funext t; fin_cases t <;> rfl
  have h1 : (fun t => (![1, a, a * b] : Fin 3 → G) ((1 : Fin 3).succAbove t)) =
      ![1, a * b] := by funext t; fin_cases t <;> rfl
  have h2 : (fun t => (![1, a, a * b] : Fin 3 → G) ((2 : Fin 3).succAbove t)) =
      ![1, a] := by funext t; fin_cases t <;> rfl
  rw [Fin.sum_univ_three, h0, h1, h2, ← ha] at hd
  rw [firstCharacter_eval, firstCharacter_eval, firstCharacter_eval]
  have he : f.val ![1, a * b] + (f.val ![1, a] + f.val ![1, b]) = 0 := by
    convert hd using 1
    ac_rfl
  exact (eq_neg_of_add_eq_zero_left he).trans (ZMod.neg_eq_self_mod_two _)

private theorem firstCharacter_symbol {F : Type*} [Field F] [NeZero (2 : F)] (x : F) :
    firstCharacter (symbolCochain F 1 (fun _ => x)) = kummerCharacter F x := by
  ext g
  rw [firstCharacter_eval]
  change (∏ i : Fin 1, kummerCharacter F x ((![1, g] i.castSucc)⁻¹ * ![1, g] i.succ)) = _
  simp

private noncomputable def firstCharacterOnCohomology
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    cohomology G 0 →ₗ[ZMod 2] C(G, ZMod 2) :=
  ((LinearMap.range (differential G 0)).liftQ firstCharacter (by
    rw [differential_zero_eq, LinearMap.range_zero]
    exact bot_le)).comp (cohomology G 0).subtype

private theorem firstCharacterOnCohomology_apply
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : Cochain G 1) (hf : differential G 1 f = 0) :
    firstCharacterOnCohomology
      (⟨_, ⟨f, LinearMap.mem_ker.mpr hf, rfl⟩⟩ : cohomology G 0) = firstCharacter f := rfl

private theorem firstCharacterOnCohomology_injective
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Function.Injective (firstCharacterOnCohomology (G := G)) := by
  rintro ⟨a, f, hf, rfl⟩ ⟨b, h, hh, rfl⟩ eq
  have he : f = h := firstCharacter_injective eq
  subst h
  rfl

private theorem kummerCharacter_finset_prod {F : Type*} [Field F] [NeZero (2 : F)]
    {ι : Type*} (s : Finset ι) (v : ι → F) (hv : ∀ i ∈ s, v i ≠ 0) :
    kummerCharacter F (∏ i ∈ s, v i) = ∑ i ∈ s, kummerCharacter F (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    ext g
    exact (kummerCharacter_eq_zero_iff 1).mpr IsSquare.one g
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    ext g
    rw [kummerCharacter_map_mul (hv i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr fun j hj => hv j (Finset.mem_insert_of_mem hj)),
      ContinuousMap.add_apply, ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))]

private theorem variableInUnion_ne_zero (k : Type*) [Field k] (i : ℕ) :
    variableInUnion k i ≠ 0 := by
  rw [← map_variableAtStage k (Nat.lt_succ_self i)]
  exact (map_ne_zero _).mpr (variableAtStage_ne_zero k _ _)

private theorem linearIndependent_of_finset_sum_zero {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (w : ℕ → V)
    (hw : ∀ s : Finset ℕ, (∑ i ∈ s, w i) = 0 → s = ∅) :
    LinearIndependent (ZMod 2) w := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  let t := s.filter (fun j => a j = 1)
  have he : (∑ j ∈ s, a j • w j) = ∑ j ∈ t, w j := by
    dsimp only [t]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod_two_cases (a j) with h | h
    · simp [h]
    · simp [h]
  have ht := hw t (he ▸ ha)
  rcases zmod_two_cases (a i) with h | h
  · exact h
  · have hin : i ∈ t := Finset.mem_filter.mpr ⟨hi, h⟩
    simp [ht] at hin

set_option maxHeartbeats 1000000 in
private theorem character_finset_rep (k : Type*) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    [NeZero (2 : unionField k)] (f : C(absoluteGalois (unionField k), ZMod 2))
    (hf : ∀ g h, f (g * h) = f g + f h) :
    ∃ s : Finset ℕ, f = kummerCharacter (unionField k) (∏ i ∈ s, variableInUnion k i) := by
  let F := unionField k
  obtain ⟨x, hx, hχ⟩ := continuous_character_is_kummer (F := F) f hf
  obtain ⟨s, y, hy⟩ := union_squareClass_rep k x hx
  have hy0 : y ≠ 0 := by rintro rfl; exact hx (by simpa using hy)
  have hp : (∏ i ∈ s, variableInUnion k i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => variableInUnion_ne_zero k i)
  refine ⟨s, hχ.symm.trans ?_⟩
  ext g
  have hs : kummerCharacter F (y ^ 2) g = 0 :=
    (kummerCharacter_eq_zero_iff (F := F) (y ^ 2)).mpr ⟨y, pow_two y⟩ g
  exact (congrArg (fun z : F => kummerCharacter F z g) hy).trans
    ((kummerCharacter_map_mul (F := F) hp (pow_ne_zero 2 hy0) g).trans
      (by rw [hs, add_zero]))

set_option maxHeartbeats 1600000 in
private theorem firstSymbol_basis (k : Type*) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    [NeZero (2 : unionField k)] :
    let v : {s : Finset ℕ // s.card = 1} → cohomology (absoluteGalois (unionField k)) 0 :=
      fun I => symbolClass 0 (fun i => variableInUnion k (I.val.orderEmbOfFin I.property i))
    LinearIndependent (ZMod 2) v ∧ ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
  classical
  let F := unionField k
  let T := {s : Finset ℕ // s.card = 1}
  let v : T → cohomology (absoluteGalois F) 0 := fun I =>
    symbolClass 0 (fun i => variableInUnion k (I.val.orderEmbOfFin I.property i))
  let e : ℕ ≃ T := Equiv.ofBijective (fun i => ⟨{i}, Finset.card_singleton _⟩) ⟨by
    intro a b h
    exact Finset.singleton_injective (congrArg Subtype.val h), by
    rintro ⟨s, hs⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
    exact ⟨a, rfl⟩⟩
  change LinearIndependent (ZMod 2) v ∧ ⊤ ≤ Submodule.span (ZMod 2) (Set.range v)
  let w : ℕ → cohomology (absoluteGalois F) 0 := v ∘ e
  let φ : cohomology (absoluteGalois F) 0 →ₗ[ZMod 2] C(absoluteGalois F, ZMod 2) :=
    firstCharacterOnCohomology
  have hφ (i : ℕ) : φ (w i) = kummerCharacter F (variableInUnion k i) := by
    have h : (fun j : Fin 1 => variableInUnion k ((e i).val.orderEmbOfFin (e i).property j)) =
        (fun _ => variableInUnion k i) := by
      funext j
      exact congrArg (variableInUnion k) (Finset.orderEmbOfFin_singleton i j)
    change φ (symbolClass 0 (fun j => variableInUnion k ((e i).val.orderEmbOfFin (e i).property j))) = _
    rw [h]
    exact firstCharacter_symbol (F := F) (variableInUnion k i)
  have wsum (s : Finset ℕ) :
      φ (∑ i ∈ s, w i) = kummerCharacter F (∏ i ∈ s, variableInUnion k i) := by
    calc
      φ (∑ i ∈ s, w i) = ∑ i ∈ s, φ (w i) := map_sum φ w s
      _ = ∑ i ∈ s, kummerCharacter F (variableInUnion k i) :=
        Finset.sum_congr rfl fun i _ => hφ i
      _ = kummerCharacter F (∏ i ∈ s, variableInUnion k i) :=
        (kummerCharacter_finset_prod (F := F) s (variableInUnion k)
          (fun i _ => variableInUnion_ne_zero k i)).symm
  constructor
  · have hve : w ∘ e.symm = v := funext fun i => congrArg v (e.apply_symm_apply i)
    rw [← hve]
    refine (linearIndependent_of_finset_sum_zero w ?_).comp _ e.symm.injective
    intro t ht
    have hz : kummerCharacter F (∏ j ∈ t, variableInUnion k j) = 0 :=
      (wsum t).symm.trans ((congrArg φ ht).trans (map_zero φ))
    have hsquare := (kummerCharacter_eq_zero_iff (F := F) _).mp (fun g =>
      congrArg (fun f : C(absoluteGalois F, ZMod 2) => f g) hz)
    exact (union_product_isSquare_iff k t).mp hsquare
  · intro u _
    have hu : ∃ f : Cochain (absoluteGalois F) 1, differential (absoluteGalois F) 1 f = 0 ∧
        φ u = firstCharacter f := by
      obtain ⟨u, f, hf, rfl⟩ := u
      exact ⟨f, LinearMap.mem_ker.mp hf, rfl⟩
    obtain ⟨f, hf, he⟩ := hu
    obtain ⟨s, hχ⟩ := character_finset_rep k (firstCharacter f) (firstCharacter_mul hf)
    have hh : φ u = φ (∑ i ∈ s, w i) := he.trans (hχ.trans (wsum s).symm)
    rw [firstCharacterOnCohomology_injective hh]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨e i, rfl⟩

section RadicalTower

private def timesTwo : ℤ →+ ℤ where
  toFun n := 2 * n
  map_zero' := mul_zero _
  map_add' := mul_add _

private theorem timesTwo_le (a b : ℤ) : timesTwo a ≤ timesTwo b ↔ a ≤ b := by
  change 2 * a ≤ 2 * b ↔ _
  omega

private theorem timesTwo_injective : Function.Injective timesTwo := by
  intro a b h
  change 2 * a = 2 * b at h
  omega

private noncomputable def doubleExponents (K : Type*) [Field K] : LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom timesTwo timesTwo_injective timesTwo_le

private def mapLaurent {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

private theorem mapLaurent_C {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : K) :
    mapLaurent f (HahnSeries.C a) = HahnSeries.C (f a) := HahnSeries.map_C a f

private theorem mapLaurent_single {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (n : ℤ) (a : K) : mapLaurent f (HahnSeries.single n a) = HahnSeries.single n (f a) :=
  HahnSeries.map_single f.toZeroHom

private theorem doubleExponents_C {K : Type*} [Field K] (a : K) :
    doubleExponents K (HahnSeries.C a) = HahnSeries.C a :=
  HahnSeries.embDomainRingHom_C

private theorem doubleExponents_single {K : Type*} [Field K] (n : ℤ) (a : K) :
    doubleExponents K (HahnSeries.single n a) = HahnSeries.single (2 * n) a :=
  HahnSeries.embDomain_single

private def coefficientSubsequence {K L : Type*} [Field K] [Field L]
    (c : L → K) (hc : c 0 = 0) (x : LaurentSeries L) (r : ℤ) : LaurentSeries K :=
  HahnSeries.ofSuppBddBelow (fun n => c (x.coeff (2 * n + r))) (by
    refine ⟨min 0 (x.order - r), ?_⟩
    intro n hn
    by_contra! h
    apply hn
    have hz : 2 * n + r < x.order := by omega
    dsimp only
    rw [HahnSeries.coeff_eq_zero_of_lt_order hz, hc])

private theorem doubleExponents_coeff_even {K : Type*} [Field K] (x : LaurentSeries K)
    (n : ℤ) : (doubleExponents K x).coeff (2 * n) = x.coeff n :=
  HahnSeries.embDomain_coeff (f := ⟨⟨timesTwo, timesTwo_injective⟩, timesTwo_le _ _⟩)

private theorem doubleExponents_coeff_odd {K : Type*} [Field K] (x : LaurentSeries K)
    (n : ℤ) : (doubleExponents K x).coeff (2 * n + 1) = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
    (f := ⟨⟨timesTwo, timesTwo_injective⟩, timesTwo_le _ _⟩)
  rintro ⟨m, hm⟩
  change 2 * m = 2 * n + 1 at hm
  omega

private theorem laurent_doubled_expansion {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι K L) (x : LaurentSeries L) :
    let D := (mapLaurent (algebraMap K L)).comp (doubleExponents K)
    let s (i : ι) (r : ℤ) := coefficientSubsequence
      (b.coord i) (map_zero (b.coord i)) x r
    x = ∑ i : ι, HahnSeries.C (b i) *
      (D (s i 0) + HahnSeries.single 1 1 * D (s i 1)) := by
  classical
  dsimp only
  ext n
  have hb (m : ℤ) := b.sum_repr (x.coeff m)
  have he : ∀ i : ι, (b.coord i) (x.coeff n) • b i = b i *
      algebraMap K L ((b.coord i) (x.coeff n)) := by
    intro i
    rw [Algebra.smul_def, mul_comm]
  simp only [HahnSeries.coeff_sum, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
    zero_sub, sub_zero, HahnSeries.coeff_add, RingHom.comp_apply]
  have hcoeff (a : LaurentSeries K) (m : ℤ) :
      (mapLaurent (algebraMap K L) (doubleExponents K a)).coeff m =
        algebraMap K L ((doubleExponents K a).coeff m) := rfl
  simp only [hcoeff]
  conv_lhs => rw [← hb n]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (b.repr (x.coeff n)) i = b.coord i (x.coeff n) from rfl, he]
  congr 1
  rcases Int.even_or_odd n with h | h
  · obtain ⟨m, hm⟩ := h
    have hn : n = 2 * m := by omega
    rw [hn, doubleExponents_coeff_even, show (2 * m - 1 : ℤ) = 2 * (m - 1) + 1 by omega,
      doubleExponents_coeff_odd, map_zero, mul_zero, add_zero]
    change algebraMap K L (b.coord i (x.coeff (2 * m))) =
      algebraMap K L (b.coord i (x.coeff (2 * m + 0)))
    rw [add_zero]
  · obtain ⟨m, hm⟩ := h
    have hn : n = 2 * m + 1 := by omega
    rw [hn, doubleExponents_coeff_odd, map_zero, zero_add, one_mul,
      show (2 * m + 1 - 1 : ℤ) = 2 * m by omega, doubleExponents_coeff_even]
    rfl

private noncomputable def doubledStage (k : Type*) [Field k] : (m : ℕ) → stage k m →+* stage k m
  | 0 => RingHom.id _
  | m + 1 => (mapLaurent (doubledStage k m)).comp (doubleExponents (stage k m))

private theorem constantInclusion_eq_C (k : Type*) [Field k] (m : ℕ) (a : stage k m) :
    constantInclusion k m a = (HahnSeries.C a : LaurentSeries (stage k m)) :=
  LaurentSeries.algebraMap_apply (stage k m) a

private theorem doubledStage_constantInclusion (k : Type*) [Field k] (m : ℕ) (a : stage k m) :
    doubledStage k (m + 1) (constantInclusion k m a) =
      constantInclusion k m (doubledStage k m a) := by
  change mapLaurent (doubledStage k m)
    (doubleExponents (stage k m) (algebraMap (stage k m) (LaurentSeries (stage k m)) a)) =
    algebraMap (stage k m) (LaurentSeries (stage k m)) (doubledStage k m a)
  simp only [LaurentSeries.algebraMap_apply, doubleExponents_C, mapLaurent_C]

private theorem doubledStage_inclusion (k : Type*) [Field k] {i j : ℕ} (h : i ≤ j)
    (a : stage k i) :
    doubledStage k j (inclusion k i j h a) = inclusion k i j h (doubledStage k i a) := by
  induction j, h using Nat.le_induction with
  | base => simp only [DirectedSystem.map_self (f := (inclusion k · · ·))]
  | succ j h ih =>
    rw [inclusion_succ h]
    simp only [RingHom.comp_apply, doubledStage_constantInclusion, ih]

private theorem doubledStage_variable (k : Type*) [Field k] (m i : ℕ) :
    doubledStage k m (variableAtStage k m i) = (variableAtStage k m i) ^ 2 := by
  induction m with
  | zero => simp [variableAtStage]
  | succ m ih =>
    by_cases hi : i < m
    · rw [variableAtStage_old k hi, doubledStage_constantInclusion, ih, map_pow]
    · by_cases he : i = m
      · subst i
        rw [variableAtStage_new]
        have he : mapLaurent (doubledStage k m)
            (doubleExponents (stage k m) (HahnSeries.single 1 1)) =
            (HahnSeries.single (1 : ℤ) (1 : stage k m) : LaurentSeries (stage k m)) ^ 2 := by
          rw [doubleExponents_single, mapLaurent_single, map_one, HahnSeries.single_pow, one_pow]
          rfl
        exact he
      · have h : ¬ i < m + 1 := by omega
        simp [variableAtStage, h]

private noncomputable def doubledUnion (k : Type*) [Field k] : unionField k →+* unionField k :=
  DirectLimit.Ring.lift (stage k) (inclusion k) (unionField k)
    (fun i => (DirectLimit.Ring.of (stage k) (inclusion k) i).comp (doubledStage k i))
    (fun i j h a => by
      dsimp only [RingHom.comp_apply]
      rw [doubledStage_inclusion k h, DirectLimit.Ring.of_f h])

private theorem doubledUnion_of (k : Type*) [Field k] (m : ℕ) (a : stage k m) :
    doubledUnion k (DirectLimit.Ring.of (stage k) (inclusion k) m a) =
      DirectLimit.Ring.of (stage k) (inclusion k) m (doubledStage k m a) :=
  DirectLimit.Ring.lift_of (f := inclusion k) (g := fun i =>
    (DirectLimit.Ring.of (stage k) (inclusion k) i).comp (doubledStage k i)) ..

private theorem doubledUnion_variable (k : Type*) [Field k] (i : ℕ) :
    doubledUnion k (variableInUnion k i) = (variableInUnion k i) ^ 2 := by
  have h : variableInUnion k i =
      DirectLimit.Ring.of (stage k) (inclusion k) (i + 1) (variableAtStage k (i + 1) i) := by
    rw [variableAtStage_new]
    rfl
  rw [h, doubledUnion_of, doubledStage_variable, map_pow]

private noncomputable def doubledStageAlgebra (k : Type*) [Field k] (m : ℕ) :
    Algebra (stage k m) (stage k m) := (doubledStage k m).toAlgebra

private theorem doubled_stage_generation (k : Type*) [Field k] (m : ℕ) :
    letI := doubledStageAlgebra k m
    (∀ T : Subfield (stage k m), (∀ x, doubledStage k m x ∈ T) →
      (∀ i < m, variableAtStage k m i ∈ T) → ∀ x, x ∈ T) ∧
    @Module.Finite (stage k m) (stage k m) _ _ Algebra.toModule := by
  induction m with
  | zero =>
    letI := doubledStageAlgebra k 0
    refine ⟨fun T h _ x => h x, ?_⟩
    change @Module.Finite k k _ _ (RingHom.id k).toAlgebra.toModule
    convert (inferInstance : Module.Finite k k) using 1
  | succ m ih =>
    letI := doubledStageAlgebra k m
    letI := doubledStageAlgebra k (m + 1)
    letI : Module (stage k m) (stage k m) := Algebra.toModule
    letI : Module (stage k (m + 1)) (stage k (m + 1)) := Algebra.toModule
    haveI : Module.Finite (stage k m) (stage k m) := ih.2
    have hgen (T : Subfield (stage k (m + 1)))
        (hT : ∀ x, doubledStage k (m + 1) x ∈ T)
        (hvar : ∀ i < m + 1, variableAtStage k (m + 1) i ∈ T)
        (x : stage k (m + 1)) : x ∈ T := by
      have hconst (a : stage k m) : constantInclusion k m a ∈ T := by
        let T' := T.comap (constantInclusion k m)
        apply ih.1 T' _ _ a
        · intro y
          change constantInclusion k m (doubledStage k m y) ∈ T
          rw [← doubledStage_constantInclusion]
          exact hT _
        · intro i hi
          change constantInclusion k m (variableAtStage k m i) ∈ T
          rw [← variableAtStage_old k hi]
          exact hvar i (Nat.lt_succ_of_lt hi)
      let b := Module.finBasis (stage k m) (stage k m)
      have hx := laurent_doubled_expansion b (x : LaurentSeries (stage k m))
      dsimp only at hx
      rw [hx]
      apply T.sum_mem
      intro i hi
      apply T.mul_mem
      · have h := hconst (b i)
        rw [constantInclusion_eq_C] at h
        exact h
      · apply T.add_mem
        · exact hT _
        · apply T.mul_mem
          · have h := hvar m (Nat.lt_succ_self m)
            rw [variableAtStage_new] at h
            exact h
          · exact hT _
    refine ⟨hgen, ?_⟩
    let S := Set.range (fun i : Fin (m + 1) => variableAtStage k (m + 1) i)
    let J := IntermediateField.adjoin (stage k (m + 1)) S
    have hJ : J = ⊤ := by
      apply top_unique
      intro x _
      exact hgen J.toSubfield J.algebraMap_mem
        (fun i hi => IntermediateField.subset_adjoin _ _ ⟨⟨i, hi⟩, rfl⟩) x
    have hS : ∀ x ∈ S, IsIntegral (stage k (m + 1)) x := by
      rintro x ⟨i, rfl⟩
      let a := variableAtStage k (m + 1) i
      refine ⟨Polynomial.X ^ 2 - Polynomial.C a,
        Polynomial.monic_X_pow_sub_C a (by decide), ?_⟩
      change Polynomial.aeval a (Polynomial.X ^ 2 - Polynomial.C a) = 0
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_eq_zero.mpr (doubledStage_variable k (m + 1) i).symm
    haveI : Module.Finite (stage k (m + 1)) J := IntermediateField.finiteDimensional_adjoin hS
    haveI : Module.Finite (stage k (m + 1))
        ↥(⊤ : IntermediateField (stage k (m + 1)) (stage k (m + 1))) := hJ ▸ inferInstanceAs
          (Module.Finite (stage k (m + 1)) J)
    let e := IntermediateField.topEquiv (F := stage k (m + 1)) (E := stage k (m + 1))
    exact Module.Finite.of_surjective e.toLinearMap e.surjective

private theorem doubled_union_generation (k : Type*) [Field k]
    (T : Subfield (unionField k)) (hT : ∀ x, doubledUnion k x ∈ T)
    (hvar : ∀ i, variableInUnion k i ∈ T) (x : unionField k) : x ∈ T := by
  induction x using DirectLimit.induction with
  | _ m x =>
    let f := DirectLimit.Ring.of (stage k) (inclusion k) m
    let T' := T.comap f
    apply (doubled_stage_generation k m).1 T' _ _ x
    · intro y
      change f (doubledStage k m y) ∈ T
      rw [← doubledUnion_of]
      exact hT _
    · intro i hi
      change f (variableAtStage k m i) ∈ T
      let z : stage k (i + 1) := HahnSeries.single 1 1
      have hz : DirectLimit.Ring.of (stage k) (inclusion k) (i + 1) z ∈ T := hvar i
      have hz' : f (inclusion k (i + 1) m (Nat.succ_le_of_lt hi) z) ∈ T :=
        (DirectLimit.Ring.of_f (f := inclusion k) (Nat.succ_le_of_lt hi) z).symm ▸ hz
      simpa only [variableAtStage, dif_pos hi] using hz'

private def endoTransition {F : Type*} [Field F] (D : F →+* F)
    (i j : ℕ) (_ : i ≤ j) : F →+* F := D ^ (j - i)

private instance endoDirectedSystem {F : Type*} [Field F] (D : F →+* F) :
    DirectedSystem (fun _ : ℕ => F) (endoTransition D · · ·) where
  map_self i x := by simp [endoTransition]
  map_map l j i hij hjl x := by
    change (D ^ (l - j)) ((D ^ (j - i)) x) = _
    change ((D ^ (l - j)) * (D ^ (j - i))) x = _
    rw [← pow_add]
    congr 2
    exact Nat.sub_add_sub_cancel hjl hij

private abbrev RadicalLimit {F : Type*} [Field F] (D : F →+* F) :=
  DirectLimit (fun _ : ℕ => F) (endoTransition D)

private noncomputable def radicalOf {F : Type*} [Field F] (D : F →+* F) (r : ℕ) :
    F →+* RadicalLimit D :=
  DirectLimit.Ring.of (fun _ : ℕ => F) (endoTransition D) r

private theorem radicalOf_succ {F : Type*} [Field F] (D : F →+* F) (r : ℕ) (x : F) :
    radicalOf D (r + 1) (D x) = radicalOf D r x := by
  have he : (endoTransition D r (r + 1) (Nat.le_succ r)) = D := by simp [endoTransition]
  simpa only [radicalOf, he] using
    (DirectLimit.Ring.of_f (f := endoTransition D) (Nat.le_succ r) x)

private theorem radicalLimit_isSquare {F : Type*} [Field F] (D : F →+* F)
    (hD : ∀ x, IsSquare (D x)) (x : RadicalLimit D) : IsSquare x := by
  induction x using DirectLimit.induction with
  | _ r x =>
    obtain ⟨y, hy⟩ := hD x
    refine ⟨radicalOf D (r + 1) y, ?_⟩
    change radicalOf D r x = _
    rw [← radicalOf_succ D r x, hy, map_mul]

private noncomputable def radicalAlgebra {F : Type*} [Field F] (D : F →+* F) :
    Algebra F (RadicalLimit D) := (radicalOf D 0).toAlgebra

private theorem radical_limit_generation {F : Type*} [Field F] (D : F →+* F)
    (v : ℕ → F)
    (hD : ∀ T : Subfield F, (∀ x, D x ∈ T) → (∀ i, v i ∈ T) → ∀ x, x ∈ T) :
    letI := radicalAlgebra D
    IntermediateField.adjoin F (Set.range (fun ri : ℕ × ℕ => radicalOf D ri.1 (v ri.2))) = ⊤ := by
  letI := radicalAlgebra D
  let J := IntermediateField.adjoin F (Set.range (fun ri : ℕ × ℕ => radicalOf D ri.1 (v ri.2)))
  have hgen (r : ℕ) (x : F) : radicalOf D r x ∈ J := by
    induction r generalizing x with
    | zero => exact J.algebraMap_mem x
    | succ r ih =>
      let T := J.toSubfield.comap (radicalOf D (r + 1))
      apply hD T _ _ x
      · intro y
        change radicalOf D (r + 1) (D y) ∈ J
        rw [radicalOf_succ]
        exact ih y
      · intro i
        exact IntermediateField.subset_adjoin _ _ ⟨(r + 1, i), rfl⟩
  apply top_unique
  intro x _
  induction x using DirectLimit.induction with
  | _ r x => exact hgen r x

private theorem radicalOf_variable_sq {F : Type*} [Field F] (D : F →+* F)
    (v : F) (hv : D v = v ^ 2) (r : ℕ) :
    (radicalOf D (r + 1) v) ^ 2 = radicalOf D r v := by
  rw [← map_pow, ← hv, radicalOf_succ]

private theorem radicalOf_variable_pow {F : Type*} [Field F] (D : F →+* F)
    (v : F) (hv : D v = v ^ 2) (r : ℕ) :
    (radicalOf D r v) ^ (2 ^ r) = radicalOf D 0 v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_mul, radicalOf_variable_sq D v hv, ih]

private theorem radical_limit_separable {F : Type*} [Field F] [NeZero (2 : F)] (D : F →+* F)
    (v : ℕ → F)
    (hD : ∀ T : Subfield F, (∀ x, D x ∈ T) → (∀ i, v i ∈ T) → ∀ x, x ∈ T)
    (hv : ∀ i, D (v i) = (v i) ^ 2) (hv0 : ∀ i, v i ≠ 0) :
    letI := radicalAlgebra D
    Algebra.IsSeparable F (RadicalLimit D) := by
  letI := radicalAlgebra D
  rw [← IntermediateField.isSeparable_top, ← radical_limit_generation D v hD,
    IntermediateField.isSeparable_adjoin_iff_isSeparable]
  rintro x ⟨⟨r, i⟩, rfl⟩
  let a := radicalOf D r (v i)
  have hn : ((2 ^ r : ℕ) : F) ≠ 0 := by
    push_cast
    exact pow_ne_zero _ (NeZero.ne (2 : F))
  refine (Polynomial.separable_X_pow_sub_C (v i) hn (hv0 i)).of_dvd (minpoly.dvd F a ?_)
  have ha : a ^ (2 ^ r) = algebraMap F (RadicalLimit D) (v i) :=
    radicalOf_variable_pow D (v i) (hv i) r
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ha, sub_self]

end RadicalTower

section OddGaloisQuotients

open Polynomial
open scoped IntermediateField

private theorem finrank_ne_two_of_isSquare {K L : Type*} [Field K] [Field L]
    [NeZero (2 : K)] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
    (hsq : ∀ x : K, IsSquare x) : Module.finrank K L ≠ 2 := by
  intro hd
  letI : Algebra.IsQuadraticExtension K L := { finrank_eq_two' := hd }
  have hp : (primitiveRoots (Module.finrank K L) K).Nonempty := by
    rw [hd]
    have hc : ringChar K ≠ 2 := by
      intro he
      exact NeZero.ne (2 : K) (by simpa [he] using CharP.cast_eq_zero K (ringChar K))
    exact ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).2 (IsPrimitiveRoot.neg_one _ hc)⟩
  obtain ⟨a, ⟨c, hc⟩, ha⟩ := exists_root_adjoin_eq_top_of_isCyclic K L hp
  rw [hd] at hc
  obtain ⟨d, hcd⟩ := hsq c
  have hpow : a ^ 2 = (algebraMap K L d) ^ 2 := by rw [← hc, hcd, map_mul, pow_two]
  have hmem : a ∈ (⊥ : IntermediateField K L) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with h | h
    · exact IntermediateField.mem_bot.mpr ⟨d, h.symm⟩
    · exact IntermediateField.mem_bot.mpr ⟨-d, by rw [map_neg, h]⟩
  have he : K⟮a⟯ = (⊥ : IntermediateField K L) :=
    le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)) bot_le
  have hf := congrArg (fun J : IntermediateField K L => Module.finrank K J) (ha.symm.trans he)
  simpa [hd, IntermediateField.finrank_top, IntermediateField.finrank_bot] using hf

private theorem odd_finrank_of_isGalois {K : Type u} {L : Type v} [Field K] [Field L]
    [NeZero (2 : K)] [Algebra K L] [Module.Finite K L] [IsGalois K L]
    (hdesc : OddSquareDescent.{u,v} K) (hsq : ∀ x : K, IsSquare x) :
    Odd (Module.finrank K L) := by
  by_contra! h
  have he : 2 ∣ Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank, ← even_iff_two_dvd]
    exact Nat.not_odd_iff_even.mp h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 Gal(L/K) := Classical.choice inferInstance
  let K' := IntermediateField.fixedField (S : Subgroup Gal(L/K))
  have hK' : Odd (Module.finrank K K') := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField,
      ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact S.not_dvd_index
  have hsq' (x : K') : IsSquare x := by
    obtain ⟨a, y, hy⟩ := hdesc K' hK' x
    obtain ⟨s, hs⟩ := hsq a
    refine ⟨algebraMap K K' s * y, ?_⟩
    rw [hy, hs, map_mul, pow_two, mul_mul_mul_comm]
  letI : NeZero (2 : K') := ⟨by
    rw [← map_ofNat (algebraMap K K') 2]
    exact (_root_.map_ne_zero _).2 (NeZero.ne (2 : K))⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp S.isPGroup'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simpa [hm] using S.dvd_card_of_dvd_card he
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hKL : Nat.card Gal(L/K') = 2 ^ (m + 1) := by
    rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_fixedField_eq_card]
    exact hm
  obtain ⟨T, hT⟩ := Sylow.exists_subgroup_card_pow_prime (G := Gal(L/K')) 2
    (n := m) ⟨2, by rw [hKL, pow_succ]⟩
  have hidx : T.index = 2 := by
    have hi := T.card_mul_index
    rw [hT, hKL, pow_succ] at hi
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hi
  let L' := IntermediateField.fixedField T
  have hL' : Module.finrank K' L' = 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField, hidx]
  exact finrank_ne_two_of_isSquare hsq' hL'

open scoped Topology

private theorem odd_card_of_continuous_aut_quotient {K : Type u} {L : Type v}
    [Field K] [Field L] [NeZero (2 : K)] [Algebra K L] [IsGalois K L]
    (hdesc : OddSquareDescent.{u,v} K) (hsq : ∀ x : K, IsSquare x)
    {Q : Type*} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (q : Gal(L/K) →* Q) (hq : Continuous q) (hqsur : Function.Surjective q) :
    Odd (Nat.card Q) := by
  let H : ClosedSubgroup Gal(L/K) :=
    ⟨q.ker, isClosed_singleton.preimage hq⟩
  let E := IntermediateField.fixedField H.toSubgroup
  have hfix : E.fixingSubgroup = q.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have ht := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp (by
    rw [hfix]
    exact ⟨hq.isOpen_preimage {1} (isOpen_discrete _), inferInstance⟩)
  haveI : Module.Finite K E := ht.1
  haveI : IsGalois K E := ht.2
  have hrange : q.range = ⊤ := MonoidHom.range_eq_top.mpr hqsur
  have he : Module.finrank K E = Nat.card Q := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix,
      Subgroup.index_ker, hrange, Subgroup.card_top]
  exact he ▸ odd_finrank_of_isGalois hdesc hsq

private theorem continuous_fixingSubgroupEquiv_symm {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsSeparable K L] (M : IntermediateField K L) :
    Continuous (IntermediateField.fixingSubgroupEquiv M).symm := by
  apply continuous_induced_rng.2
  let g : Gal(L/M) →* Gal(L/K) :=
    M.fixingSubgroup.subtype.comp (IntermediateField.fixingSubgroupEquiv M).symm.toMonoidHom
  change Continuous g
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hfin, hE⟩ := hs
  letI := hfin
  let b := Module.finBasis K E
  let B : Set L := Set.range fun i => (b i : L)
  let J := IntermediateField.adjoin M B
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨J, IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x), ?_⟩
  intro σ hσ
  apply hE
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  let y : E := ⟨x, hx⟩
  change g σ (E.val y) = E.val y
  rw [← b.sum_repr y, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  congr 1
  exact hσ (b i) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

private theorem odd_card_of_fixingSubgroup_quotient {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [NeZero (2 : M)]
    (hdesc : OddSquareDescent.{v,v} M) (hsq : ∀ x : M, IsSquare x)
    {Q : Type*} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (q : M.fixingSubgroup →* Q) (hq : Continuous q) (hqsur : Function.Surjective q) :
    Odd (Nat.card Q) :=
  odd_card_of_continuous_aut_quotient hdesc hsq
    (q.comp (IntermediateField.fixingSubgroupEquiv M).symm.toMonoidHom)
    (hq.comp (continuous_fixingSubgroupEquiv_symm M))
    (hqsur.comp (IntermediateField.fixingSubgroupEquiv M).symm.surjective)

end OddGaloisQuotients

private theorem doubledUnion_isSquare (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] (x : unionField k) : IsSquare (doubledUnion k x) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨s, y, hy⟩ := union_squareClass_rep k x hx
  refine ⟨(∏ i ∈ s, variableInUnion k i) * doubledUnion k y, ?_⟩
  have hp : doubledUnion k (∏ i ∈ s, variableInUnion k i) =
      (∏ i ∈ s, variableInUnion k i) ^ 2 := by
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => doubledUnion_variable k i)
  rw [hy, map_mul, hp, map_pow, ← mul_pow, pow_two]

private abbrev radicalExtension (k : Type*) [Field k] := RadicalLimit (doubledUnion k)

private noncomputable def radicalEmbedding (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] :
    letI := radicalAlgebra (doubledUnion k)
    radicalExtension k →ₐ[unionField k] SeparableClosure (unionField k) := by
  letI := radicalAlgebra (doubledUnion k)
  haveI : Algebra.IsSeparable (unionField k) (radicalExtension k) :=
    radical_limit_separable (doubledUnion k) (variableInUnion k)
      (doubled_union_generation k) (doubledUnion_variable k) (variableInUnion_ne_zero k)
  exact IsSepClosed.lift

private noncomputable def radicalField (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] :
    IntermediateField (unionField k) (SeparableClosure (unionField k)) := by
  letI := radicalAlgebra (doubledUnion k)
  exact (radicalEmbedding k).fieldRange

private noncomputable def radicalFieldEquiv (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] :
    radicalExtension k ≃+* radicalField k := by
  letI := radicalAlgebra (doubledUnion k)
  exact (AlgEquiv.ofInjectiveField (radicalEmbedding k)).toRingEquiv

private theorem radicalField_odd_square_descent (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] : OddSquareDescent.{u,u} (radicalField k) :=
  directLimit_odd_square_descent_of_surjective _ _ (radicalFieldEquiv k).toRingHom
    (radicalFieldEquiv k).surjective (fun _ => union_odd_square_descent k)

set_option synthInstance.maxHeartbeats 100000 in
private theorem radicalField_isSquare (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (x : radicalField k) : IsSquare x := by
  obtain ⟨y, rfl⟩ := (radicalFieldEquiv k).surjective x
  obtain ⟨z, hz⟩ := radicalLimit_isSquare (doubledUnion k) (doubledUnion_isSquare k) y
  exact ⟨radicalFieldEquiv k z, by rw [← map_mul, ← hz]⟩

private theorem radicalField_odd_fixingSubgroup_quotients (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)]
    {Q : Type*} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (q : (radicalField k).fixingSubgroup →* Q) (hq : Continuous q)
    (hqsur : Function.Surjective q) : Odd (Nat.card Q) := by
  letI : NeZero (2 : radicalField k) := ⟨by
    rw [← map_ofNat (algebraMap (unionField k) (radicalField k)) 2]
    exact (map_ne_zero _).2 (NeZero.ne (2 : unionField k))⟩
  exact odd_card_of_fixingSubgroup_quotient (radicalField k)
    (radicalField_odd_square_descent k) (radicalField_isSquare k) q hq hqsur

private noncomputable def radicalVariable (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (r i : ℕ) : SeparableClosure (unionField k) := by
  letI := radicalAlgebra (doubledUnion k)
  exact radicalEmbedding k (radicalOf (doubledUnion k) r (variableInUnion k i))

private theorem radicalVariable_sq (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (r i : ℕ) :
    radicalVariable k (r + 1) i ^ 2 = radicalVariable k r i := by
  letI := radicalAlgebra (doubledUnion k)
  unfold radicalVariable
  rw [← map_pow, radicalOf_variable_sq _ _ (doubledUnion_variable k i)]

private theorem radicalVariable_pow (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (r i : ℕ) :
    radicalVariable k r i ^ (2 ^ r) =
      algebraMap (unionField k) (SeparableClosure (unionField k)) (variableInUnion k i) := by
  letI := radicalAlgebra (doubledUnion k)
  unfold radicalVariable
  rw [← map_pow, radicalOf_variable_pow _ _ (doubledUnion_variable k i)]
  exact (radicalEmbedding k).commutes (variableInUnion k i)

private theorem radicalVariable_ne_zero (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (r i : ℕ) :
    radicalVariable k r i ≠ 0 := by
  intro h
  have he := radicalVariable_pow k r i
  rw [h, zero_pow (pow_ne_zero _ (by decide))] at he
  exact (map_ne_zero _).2 (variableInUnion_ne_zero k i) he.symm

private theorem radicalField_eq_adjoin (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] :
    radicalField k = IntermediateField.adjoin (unionField k)
      (Set.range fun ri : ℕ × ℕ => radicalVariable k ri.1 ri.2) := by
  letI := radicalAlgebra (doubledUnion k)
  have h := IntermediateField.adjoin_map (unionField k)
    (S := Set.range (fun ri : ℕ × ℕ => radicalOf (doubledUnion k) ri.1 (variableInUnion k ri.2)))
    (radicalEmbedding k)
  rw [radical_limit_generation _ _ (doubled_union_generation k)] at h
  have hr : (radicalEmbedding k) '' Set.range
      (fun ri : ℕ × ℕ => radicalOf (doubledUnion k) ri.1 (variableInUnion k ri.2)) =
      Set.range (fun ri : ℕ × ℕ => radicalVariable k ri.1 ri.2) := by
    ext z
    constructor
    · rintro ⟨_, ⟨ri, rfl⟩, rfl⟩
      exact ⟨ri, rfl⟩
    · rintro ⟨ri, rfl⟩
      exact ⟨_, ⟨ri, rfl⟩, rfl⟩
  rw [hr] at h
  simpa only [radicalField, AlgHom.fieldRange_eq_map] using h

private theorem mem_radicalField_fixingSubgroup_iff (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (g : absoluteGalois (unionField k)) :
    g ∈ (radicalField k).fixingSubgroup ↔ ∀ r i, g (radicalVariable k r i) = radicalVariable k r i := by
  rw [IntermediateField.mem_fixingSubgroup_iff, radicalField_eq_adjoin]
  constructor
  · intro h r i
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨(r, i), rfl⟩)
  · intro h x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨r, i⟩, rfl⟩ := hx
      exact h r i
    | algebraMap x => exact g.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]


open scoped Topology

section TowerAction

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {m : ℕ} [NeZero m] {a : E} {x ζ : K}
variable (ha : a ≠ 0) (hp : a ^ m = algebraMap K E x) (hζ : IsPrimitiveRoot ζ m)

private def rootRatio (g : Gal(E/K)) : rootsOfUnity m E :=
  rootsOfUnity.mkOfPowEq (g a / a) (by
    rw [div_pow, ← map_pow, hp, AlgEquiv.commutes, div_self]
    exact pow_ne_zero _ ha ∘ (hp.trans ·))

private theorem rootRatio_val (g : Gal(E/K)) :
    ((rootRatio ha hp g : Eˣ) : E) = g a / a :=
  rootsOfUnity.coe_mkOfPowEq _

private noncomputable def rootRatioHom : Gal(E/K) →* rootsOfUnity m E where
  toFun := rootRatio ha hp
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    rw [rootRatio_val]
    exact div_self ha
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change ((rootRatio ha hp (g * h) : Eˣ) : E) =
      ((rootRatio ha hp g : Eˣ) : E) * ((rootRatio ha hp h : Eˣ) : E)
    rw [rootRatio_val, rootRatio_val, rootRatio_val]
    let e := rootsOfUnityEquivOfPrimitiveRoots (algebraMap K E).injective
      ⟨ζ, (mem_primitiveRoots (NeZero.pos m)).2 hζ⟩
    have he : algebraMap K E ((e.symm (rootRatio ha hp h) : Kˣ) : K) = h a / a :=
      (rootsOfUnityEquivOfPrimitiveRoots_symm_apply _ _ _).trans (rootRatio_val ha hp h)
    have hf : g (h a / a) = h a / a := by rw [← he, AlgEquiv.commutes]
    rw [map_div₀] at hf
    change g (h a) / a = _
    rw [div_eq_iff (map_ne_zero g |>.2 ha)] at hf
    rw [hf]
    ring

private noncomputable def primitiveRootZMod (hζ : IsPrimitiveRoot ζ m) :
    Multiplicative (ZMod m) ≃* rootsOfUnity m K :=
  ((hζ.isUnit_unit' (NeZero.ne m)).zmodEquivZPowers.symm.toMultiplicativeRight).symm.trans
    (MulEquiv.subgroupCongr (hζ.isUnit_unit' (NeZero.ne m)).zpowers_eq)

private theorem primitiveRootZMod_apply_natCast (n : ℕ) :
    ((primitiveRootZMod hζ (Multiplicative.ofAdd (n : ZMod m)) : Kˣ) : K) = ζ ^ n := by
  change ((((hζ.isUnit_unit' (NeZero.ne m)).zmodEquivZPowers (n : ZMod m)).toMul :
    Kˣ) : K) = _
  rw [IsPrimitiveRoot.zmodEquivZPowers_apply_coe_nat]
  exact Units.val_pow_eq_pow_val _ n

private noncomputable def rootExponentHom : Gal(E/K) →* Multiplicative (ZMod m) :=
  (primitiveRootZMod (hζ.map_of_injective (algebraMap K E).injective)).symm.toMonoidHom.comp
    (rootRatioHom ha hp hζ)

private theorem rootExponentHom_spec (g : Gal(E/K)) (n : ℕ) :
    rootExponentHom ha hp hζ g = Multiplicative.ofAdd (n : ZMod m) ↔
      g a = (algebraMap K E ζ) ^ n * a := by
  change (primitiveRootZMod (hζ.map_of_injective (algebraMap K E).injective)).symm
    (rootRatio ha hp g) = _ ↔ _
  rw [MulEquiv.symm_apply_eq]
  constructor
  · intro he
    have h := congrArg (fun z : rootsOfUnity m E => ((z : Eˣ) : E)) he
    rw [rootRatio_val, primitiveRootZMod_apply_natCast] at h
    exact (div_eq_iff ha).mp h
  · intro he
    apply Subtype.ext
    apply Units.ext
    rw [rootRatio_val, primitiveRootZMod_apply_natCast, div_eq_iff ha]
    exact he

private theorem rootExponentHom_continuous [Algebra.IsIntegral K E] :
    Continuous (rootExponentHom ha hp hζ) := by
  letI : DiscreteTopology (Multiplicative (ZMod m)) := inferInstance
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro s hs
  rw [map_one] at hs
  rw [krullTopology_mem_nhds_one_iff]
  let J := IntermediateField.adjoin K {a}
  refine ⟨J, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a), ?_⟩
  intro g hg
  have he : g a = a := hg ⟨a, IntermediateField.mem_adjoin_simple_self K a⟩
  have hg1 : rootExponentHom ha hp hζ g = 1 := by
    simpa using (rootExponentHom_spec ha hp hζ g 0).2 (by simpa using he)
  change rootExponentHom ha hp hζ g ∈ s
  rw [hg1]
  exact mem_of_mem_nhds hs

end TowerAction

private noncomputable def coherentPrimitive (K : Type*) [Field K] [IsAlgClosed K] : ℕ → K
  | 0 => 1
  | 1 => -1
  | r + 2 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (coherentPrimitive K (r + 1)) zero_lt_two)

private theorem coherentPrimitive_sq (K : Type*) [Field K] [IsAlgClosed K] (r : ℕ) :
    coherentPrimitive K (r + 1) ^ 2 = coherentPrimitive K r := by
  cases r with
  | zero => simp [coherentPrimitive]
  | succ r => exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ zero_lt_two)

private theorem coherentPrimitive_isPrimitiveRoot (K : Type*) [Field K] [IsAlgClosed K]
    [NeZero (2 : K)] (r : ℕ) : IsPrimitiveRoot (coherentPrimitive K r) (2 ^ r) := by
  induction r with
  | zero => simp [coherentPrimitive]
  | succ r ih =>
    cases r with
    | zero =>
      have hc : ringChar K ≠ 2 := by
        intro he
        exact NeZero.ne (2 : K) (by simpa [he] using CharP.cast_eq_zero K (ringChar K))
      simpa [coherentPrimitive] using IsPrimitiveRoot.neg_one (R := K) (ringChar K) hc
    | succ r =>
      apply IsPrimitiveRoot.iff_orderOf.mpr
      apply orderOf_eq_of_pow_and_pow_div_prime
      · positivity
      · rw [pow_succ' 2, pow_mul, coherentPrimitive_sq, ih.pow_eq_one]
      · intro p hp hd
        have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
        subst p
        rw [pow_succ 2, Nat.mul_div_cancel _ (by decide : 0 < 2),
          pow_succ' 2, pow_mul, coherentPrimitive_sq]
        intro he
        have hle := Nat.le_of_dvd (by positivity : 0 < 2 ^ r) (ih.dvd_of_pow_eq_one _ he)
        rw [pow_succ] at hle
        have hp : 0 < (2 : ℕ) ^ r := by positivity
        omega

private theorem rootExponentHom_compatible {K E : Type*} [Field K] [Field E] [Algebra K E]
    (r : ℕ) {x : K} {a b : E} {ζ ξ : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hpa : a ^ (2 ^ r) = algebraMap K E x) (hpb : b ^ (2 ^ (r + 1)) = algebraMap K E x)
    (hζ : IsPrimitiveRoot ζ (2 ^ r)) (hξ : IsPrimitiveRoot ξ (2 ^ (r + 1)))
    (hab : b ^ 2 = a) (hζξ : ξ ^ 2 = ζ) (g : Gal(E/K)) :
    ZMod.cast (rootExponentHom hb hpb hξ g).toAdd =
      (rootExponentHom ha hpa hζ g).toAdd := by
  let n := (rootExponentHom hb hpb hξ g).toAdd.val
  have hgn : rootExponentHom hb hpb hξ g = Multiplicative.ofAdd (n : ZMod (2 ^ (r + 1))) :=
    congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val _).symm
  have hgb := (rootExponentHom_spec hb hpb hξ g n).mp hgn
  have hga : g a = (algebraMap K E ζ) ^ n * a := by
    calc
      g a = (g b) ^ 2 := by rw [← map_pow, hab]
      _ = (algebraMap K E ζ) ^ n * a := by
        rw [hgb, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, ← map_pow, hζξ, hab]
  have h₁ := (rootExponentHom_spec ha hpa hζ g n).mpr hga
  have hdiv : 2 ^ r ∣ 2 ^ (r + 1) := ⟨2, pow_succ _ _⟩
  rw [h₁, hgn]
  change ZMod.cast (n : ZMod (2 ^ (r + 1))) = (n : ZMod (2 ^ r))
  rw [← ZMod.castHom_apply (h := hdiv), map_natCast]


open scoped Topology

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem compatibleIntRep_dvd (z : ∀ n : ℕ, ZMod (2 ^ n))
    (hz : ∀ n, ZMod.cast (z (n + 1)) = z n) (i : ℕ) :
    (2 : ℤ) ^ i ∣ ((z (i + 1)).val : ℤ) - ((z i).val : ℤ) := by
  rw [← Nat.cast_ofNat, ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  have hdiv : 2 ^ i ∣ 2 ^ (i + 1) := ⟨2, pow_succ _ _⟩
  calc
    ((z i).val : ZMod (2 ^ i)) = z i := ZMod.natCast_zmod_val _
    _ = ZMod.cast (z (i + 1)) := (hz i).symm
    _ = ((z (i + 1)).val : ZMod (2 ^ i)) := by
      have h := congrArg (ZMod.castHom hdiv (ZMod (2 ^ i)))
        (ZMod.natCast_zmod_val (z (i + 1)))
      exact h.symm.trans (map_natCast _ _)

private noncomputable def padicOfCompatible (z : ∀ n : ℕ, ZMod (2 ^ n))
    (hz : ∀ n, ZMod.cast (z (n + 1)) = z n) : ℤ_[2] :=
  PadicInt.ofIntSeq (fun i => ((z i).val : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ 2 (compatibleIntRep_dvd z hz))

private theorem padicOfCompatible_toZModPow (z : ∀ n : ℕ, ZMod (2 ^ n))
    (hz : ∀ n, ZMod.cast (z (n + 1)) = z n) (i : ℕ) :
    PadicInt.toZModPow i (padicOfCompatible z hz) = z i := by
  unfold padicOfCompatible
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact compatibleIntRep_dvd z hz

private theorem continuous_of_continuous_toZModPow {A : Type*} [TopologicalSpace A]
    (f : A → ℤ_[2]) (hf : ∀ i, Continuous fun a => PadicInt.toZModPow i (f a)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt (p := 2) hε
  have hn' : ∀ᶠ b in nhds a, PadicInt.toZModPow n (f b) = PadicInt.toZModPow n (f a) :=
    (hf n).continuousAt ((isOpen_discrete {PadicInt.toZModPow n (f a)}).mem_nhds
      (Set.mem_singleton _))
  filter_upwards [hn'] with b hb
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, hb, sub_self]

private noncomputable def unionPrimitive (k : Type*) [Field k] [IsAlgClosed k] (r : ℕ) :
    unionField k := DirectLimit.Ring.of (stage k) (inclusion k) 0 (coherentPrimitive k r)

private theorem unionPrimitive_sq (k : Type*) [Field k] [IsAlgClosed k] (r : ℕ) :
    unionPrimitive k (r + 1) ^ 2 = unionPrimitive k r := by
  let f : k →+* unionField k := DirectLimit.Ring.of (stage k) (inclusion k) 0
  change f (coherentPrimitive k (r + 1)) ^ 2 = f (coherentPrimitive k r)
  exact (map_pow f _ _).symm.trans (congrArg f (coherentPrimitive_sq k r))

private theorem unionPrimitive_isPrimitiveRoot (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] (r : ℕ) : IsPrimitiveRoot (unionPrimitive k r) (2 ^ r) :=
  (coherentPrimitive_isPrimitiveRoot k r).map_of_injective
    (DirectLimit.Ring.of (stage k) (inclusion k) 0).injective

private noncomputable def radicalExponent (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (r i : ℕ) :
    absoluteGalois (unionField k) →* Multiplicative (ZMod (2 ^ r)) :=
  rootExponentHom (radicalVariable_ne_zero k r i) (radicalVariable_pow k r i)
    (unionPrimitive_isPrimitiveRoot k r)

private theorem radicalExponent_compatible (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (r i : ℕ) (g : absoluteGalois (unionField k)) :
    ZMod.cast (radicalExponent k (r + 1) i g).toAdd = (radicalExponent k r i g).toAdd :=
  rootExponentHom_compatible r _ _ _ _ _ _ (radicalVariable_sq k r i) (unionPrimitive_sq k r) g

private noncomputable def radicalAdicCoord (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (i : ℕ) (g : absoluteGalois (unionField k)) :
    ℤ_[2] :=
  padicOfCompatible (fun r => (radicalExponent k r i g).toAdd)
    (fun r => radicalExponent_compatible k r i g)

private theorem radicalAdicCoord_reduction (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (i r : ℕ) (g : absoluteGalois (unionField k)) :
    PadicInt.toZModPow r (radicalAdicCoord k i g) = (radicalExponent k r i g).toAdd :=
  padicOfCompatible_toZModPow _ _ r

private noncomputable def radicalAdicHom (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] :
    absoluteGalois (unionField k) →* Multiplicative (ℕ → ℤ_[2]) where
  toFun g := Multiplicative.ofAdd fun i => radicalAdicCoord k i g
  map_one' := by
    congr 1
    funext i
    exact PadicInt.ext_of_toZModPow.mp (by
      intro r
      change PadicInt.toZModPow r (radicalAdicCoord k i 1) = PadicInt.toZModPow r 0
      rw [radicalAdicCoord_reduction, map_one, map_zero]
      rfl)
  map_mul' g h := by
    congr 1
    funext i
    exact PadicInt.ext_of_toZModPow.mp (by
      intro r
      change PadicInt.toZModPow r (radicalAdicCoord k i (g * h)) =
        PadicInt.toZModPow r (radicalAdicCoord k i g + radicalAdicCoord k i h)
      rw [radicalAdicCoord_reduction, map_add, radicalAdicCoord_reduction, radicalAdicCoord_reduction,
        map_mul]
      rfl)

private theorem radicalAdicHom_continuous (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] : Continuous (radicalAdicHom k) := by
  change Continuous (fun g i => radicalAdicCoord k i g)
  apply continuous_pi
  intro i
  apply continuous_of_continuous_toZModPow
  intro r
  simp only [radicalAdicCoord_reduction]
  exact rootExponentHom_continuous _ _ _

private theorem radicalAdicHom_ker (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] :
    (radicalAdicHom k).ker = (radicalField k).fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, mem_radicalField_fixingSubgroup_iff]
  change (fun i => radicalAdicCoord k i g) = 0 ↔ _
  rw [funext_iff]
  constructor
  · intro h r i
    have he := congrArg (PadicInt.toZModPow r) (h i)
    rw [radicalAdicCoord_reduction, Pi.zero_apply, map_zero] at he
    have he' : radicalExponent k r i g = Multiplicative.ofAdd (0 : ZMod (2 ^ r)) :=
      congrArg Multiplicative.ofAdd he
    have hspec := rootExponentHom_spec (radicalVariable_ne_zero k r i)
      (radicalVariable_pow k r i) (unionPrimitive_isPrimitiveRoot k r) g 0
    simp only [Nat.cast_zero, pow_zero, one_mul] at hspec
    exact hspec.mp he'
  · intro h i
    apply PadicInt.ext_of_toZModPow.mp
    intro r
    rw [radicalAdicCoord_reduction, Pi.zero_apply, map_zero]
    have hspec := rootExponentHom_spec (radicalVariable_ne_zero k r i)
      (radicalVariable_pow k r i) (unionPrimitive_isPrimitiveRoot k r) g 0
    simp only [Nat.cast_zero, pow_zero, one_mul] at hspec
    exact congrArg Multiplicative.toAdd (hspec.mpr (h r i))


private theorem radicalAdicCoord_mod_two (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (i : ℕ) (g : absoluteGalois (unionField k)) :
    PadicInt.toZModPow 1 (radicalAdicCoord k i g) =
      kummerCharacter (unionField k) (variableInUnion k i) g := by
  classical
  rw [radicalAdicCoord_reduction, kummerCharacter_of_root (radicalVariable k 1 i)
    (radicalVariable_pow k 1 i)]
  change (radicalExponent k 1 i g).toAdd =
    if g (radicalVariable k 1 i) = radicalVariable k 1 i then 0 else 1
  have hz : (radicalExponent k 1 i g).toAdd = 0 ↔
      g (radicalVariable k 1 i) = radicalVariable k 1 i := by
    change radicalExponent k 1 i g = Multiplicative.ofAdd (0 : ZMod (2 ^ 1)) ↔ _
    simpa [radicalExponent] using
      (rootExponentHom_spec (radicalVariable_ne_zero k 1 i) (radicalVariable_pow k 1 i)
        (unionPrimitive_isPrimitiveRoot k 1) g 0)
  rcases zmod_two_cases (radicalExponent k 1 i g).toAdd with h | h
  · rw [if_pos (hz.mp h), h]
  · have hn : (radicalExponent k 1 i g).toAdd ≠ 0 := by
      simpa only [h] using (one_ne_zero : (1 : ZMod 2) ≠ 0)
    rw [if_neg (fun he => hn (hz.mpr he)), h]

private theorem modTwo_surjective_of_independent {G : Type*} [Group G]
    {ι : Type*} [Fintype ι] (f : G →* Multiplicative (ι → ZMod 2))
    (hind : ∀ s : Finset ι, (∀ g : G, ∑ i ∈ s, (f g).toAdd i = 0) → s = ∅) :
    Function.Surjective f := by
  classical
  let fa : Additive G →+ (ι → ZMod 2) := f.toAdditive
  let S := AddSubgroup.toZModSubmodule 2 fa.range
  have memS (g : G) : (f g).toAdd ∈ S := ⟨Additive.ofMul g, rfl⟩
  have htop : S = ⊤ := by
    by_contra h
    obtain ⟨l, hl, hSl⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    let b := Pi.basisFun (ZMod 2) ι
    let s := Finset.univ.filter (fun i => l (b i) = 1)
    have he (x : ι → ZMod 2) : l x = ∑ i ∈ s, x i := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change x i • l (b i) = _
      by_cases hi : l (b i) = 1
      · simp [hi, smul_eq_mul]
      · have hz : l (b i) = 0 := by
          have hh : (l (b i)).val = 0 ∨ (l (b i)).val = 1 := by
            have := ZMod.val_lt (l (b i))
            omega
          rcases hh with hz | ho
          · simpa only [hz, Nat.cast_zero] using (ZMod.natCast_zmod_val (l (b i))).symm
          · exact (hi (by simpa only [ho, Nat.cast_one] using
              (ZMod.natCast_zmod_val (l (b i))).symm)).elim
        simp [hz, hi]
    have hs : s = ∅ := hind s fun g => (he _).symm.trans (hSl (memS g))
    apply hl
    ext x
    simp [he, hs]
  intro x
  have hx : x.toAdd ∈ S := htop ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := hx
  exact ⟨g.toMul, congrArg Multiplicative.ofAdd hg⟩

private theorem padic_dvd_sub_iff (r : ℕ) (x y : ℤ_[2]) :
    (2 : ℤ_[2]) ^ r ∣ x - y ↔ PadicInt.toZModPow r x = PadicInt.toZModPow r y := by
  change ((2 : ℕ) : ℤ_[2]) ^ r ∣ x - y ↔ _
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow (p := 2),
    RingHom.mem_ker, map_sub, sub_eq_zero]

private theorem padic_finite_lift {G : Type*} [Group G] {ι : Type*}
    (q : G →* Multiplicative (ι → ℤ_[2]))
    (h₁ : ∀ z : ι → ZMod 2, ∃ g, ∀ i, PadicInt.toZModPow 1 ((q g).toAdd i) = z i) :
    ∀ (r : ℕ) (y : ι → ℤ_[2]), ∃ g, ∀ i,
      PadicInt.toZModPow r ((q g).toAdd i) = PadicInt.toZModPow r (y i) := by
  classical
  intro r
  induction r with
  | zero =>
    intro y
    refine ⟨1, fun i => ?_⟩
    exact Subsingleton.elim (α := ZMod 1) _ _
  | succ r ih =>
    intro y
    obtain ⟨g, hg⟩ := ih y
    choose z hz using fun i => (padic_dvd_sub_iff r (y i) ((q g).toAdd i)).mpr (hg i).symm
    obtain ⟨h, hh⟩ := h₁ (fun i => PadicInt.toZModPow 1 (z i))
    refine ⟨g * h ^ (2 ^ r), fun i => ?_⟩
    obtain ⟨w, hw⟩ := (padic_dvd_sub_iff 1 ((q h).toAdd i) (z i)).mpr (hh i)
    apply (padic_dvd_sub_iff (r + 1) _ _).mp
    refine ⟨w, ?_⟩
    rw [map_mul, map_pow]
    change (q g).toAdd i + (2 ^ r : ℕ) • (q h).toAdd i - y i = _
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hz' : y i = (q g).toAdd i + 2 ^ r * z i := by
      exact eq_add_of_sub_eq' (hz i)
    rw [hz', add_sub_add_left_eq_sub, ← mul_sub, hw, pow_one, pow_succ, mul_assoc]

private theorem padic_product_surjective {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (q : G →* Multiplicative (ℕ → ℤ_[2]))
    (hc : ∀ r i, Continuous fun g => PadicInt.toZModPow r ((q g).toAdd i))
    (hf : ∀ (m r : ℕ) (y : ℕ → ℤ_[2]), ∃ g, ∀ i < m,
      PadicInt.toZModPow r ((q g).toAdd i) = PadicInt.toZModPow r (y i)) :
    Function.Surjective q := by
  intro y
  let T (m : ℕ) : Set G := { g | ∀ i < m,
    PadicInt.toZModPow m ((q g).toAdd i) = PadicInt.toZModPow m (y.toAdd i) }
  have hclose (m : ℕ) : IsClosed (T m) := by
    have he : T m = ⋂ (i : ℕ), ⋂ (_ : i < m),
        {g : G | PadicInt.toZModPow m ((q g).toAdd i) = PadicInt.toZModPow m (y.toAdd i)} := by
      ext g
      simp [T]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hc m i) continuous_const
  have hanti : Antitone T := by
    intro m n hmn g hg i hi
    have e := congrArg (ZMod.cast : ZMod (2 ^ n) → ZMod (2 ^ m)) (hg i (hi.trans_le hmn))
    simpa only [PadicInt.cast_toZModPow m n hmn] using e
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    hanti.directed_ge (fun m => hf m m y.toAdd) (fun m => (hclose m).isCompact) hclose
  refine ⟨g, congrArg Multiplicative.ofAdd (funext fun i => PadicInt.ext_of_toZModPow.mp ?_)⟩
  intro r
  let m := max (i + 1) r
  have he := (Set.mem_iInter.mp hg m) i (show i < m by omega)
  have hr : r ≤ m := le_max_right _ _
  have e := congrArg (ZMod.cast : ZMod (2 ^ m) → ZMod (2 ^ r)) he
  change PadicInt.toZModPow r ((q g).toAdd i) = PadicInt.toZModPow r (y.toAdd i)
  simpa only [PadicInt.cast_toZModPow r m hr] using e

private noncomputable def restrictAdicHom (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (m : ℕ) :
    absoluteGalois (unionField k) →* Multiplicative (Fin m → ℤ_[2]) where
  toFun g := Multiplicative.ofAdd fun i => (radicalAdicHom k g).toAdd i
  map_one' := by
    rw [map_one]
    rfl
  map_mul' g h := by
    rw [map_mul]
    rfl

private noncomputable def restrictModTwoHom (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (m : ℕ) :
    absoluteGalois (unionField k) →* Multiplicative (Fin m → ZMod 2) where
  toFun g := Multiplicative.ofAdd fun i => PadicInt.toZModPow 1 ((restrictAdicHom k m g).toAdd i)
  map_one' := by
    rw [map_one]
    change Multiplicative.ofAdd (fun _ : Fin m => PadicInt.toZModPow 1 0) = _
    simp only [map_zero]
    rfl
  map_mul' g h := by
    rw [map_mul]
    change Multiplicative.ofAdd (fun i : Fin m =>
      PadicInt.toZModPow 1 ((restrictAdicHom k m g).toAdd i + (restrictAdicHom k m h).toAdd i)) = _
    simp only [map_add]
    rfl

private theorem restrictModTwoHom_surjective (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (m : ℕ) :
    Function.Surjective (restrictModTwoHom k m) := by
  apply modTwo_surjective_of_independent
  intro s hs
  let e : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hzero (g : absoluteGalois (unionField k)) :
      kummerCharacter (unionField k) (∏ i ∈ s.map e, variableInUnion k i) g = 0 := by
    rw [kummerCharacter_finset_prod _ _ (fun i _ => variableInUnion_ne_zero k i),
      ContinuousMap.sum_apply, Finset.sum_map]
    convert hs g using 1
    apply Finset.sum_congr rfl
    intro i _
    exact (radicalAdicCoord_mod_two k i g).symm
  have hsq := (kummerCharacter_eq_zero_iff _).mp hzero
  exact Finset.map_eq_empty.mp ((union_product_isSquare_iff k _).mp hsq)

private theorem radicalAdicHom_surjective (k : Type*) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] :
    Function.Surjective (radicalAdicHom k) := by
  apply padic_product_surjective
  · intro r i
    change Continuous fun g => PadicInt.toZModPow r (radicalAdicCoord k i g)
    simp only [radicalAdicCoord_reduction]
    exact rootExponentHom_continuous _ _ _
  · intro m r y
    have h₁ (z : Fin m → ZMod 2) : ∃ g, ∀ i,
        PadicInt.toZModPow 1 ((restrictAdicHom k m g).toAdd i) = z i := by
      obtain ⟨g, hg⟩ := restrictModTwoHom_surjective k m (Multiplicative.ofAdd z)
      exact ⟨g, fun i => congrArg (fun t : Multiplicative (Fin m → ZMod 2) => t.toAdd i) hg⟩
    obtain ⟨g, hg⟩ := padic_finite_lift (restrictAdicHom k m) h₁ r (fun i => y i)
    exact ⟨g, fun i hi => hg ⟨i, hi⟩⟩

private theorem radicalAdicHom_odd_kernel (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)]
    {Q : Type*} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (f : (radicalAdicHom k).ker →* Q) (hf : Continuous f)
    (hs : Function.Surjective f) : Odd (Nat.card Q) := by
  revert f
  rw [radicalAdicHom_ker]
  exact fun f hf hs => radicalField_odd_fixingSubgroup_quotients k f hf hs


open scoped Topology

private theorem compact_agreement {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty ι]
    (f : X → Y) (hf : Continuous f) (R : ι → Set (X × X))
    (hclosed : ∀ i, IsClosed (R i)) (hdirected : Directed (· ⊇ ·) R)
    (hsep : ∀ x y, (∀ i, (x, y) ∈ R i) → x = y) :
    ∃ i, ∀ x y, (x, y) ∈ R i → f x = f y := by
  classical
  by_contra! h
  let S (i : ι) := R i ∩ {p : X × X | f p.1 ≠ f p.2}
  have hopen : IsOpen {p : X × X | f p.1 = f p.2} :=
    ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd)).isOpen_preimage
      {p : Y × Y | p.1 = p.2} (isOpen_discrete _)
  have hs i : IsClosed (S i) := (hclosed i).inter hopen.isClosed_compl
  have hdir : Directed (· ⊇ ·) S := by
    intro i j
    obtain ⟨k, hi, hj⟩ := hdirected i j
    exact ⟨k, Set.inter_subset_inter_left _ hi, Set.inter_subset_inter_left _ hj⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hdir (fun i => by obtain ⟨x, y, hr, hn⟩ := h i; exact ⟨(x, y), hr, hn⟩)
    (fun i => (hs i).isCompact) hs
  have he := hsep x y fun i => (Set.mem_iInter.mp hxy i).1
  exact (Set.mem_iInter.mp hxy (Classical.choice inferInstance)).2 (congrArg f he)

section ProfiniteCochains

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

private theorem openNormal_separates {x y : G}
    (h : ∀ N : OpenNormalSubgroup G,
      (QuotientGroup.mk x : G ⧸ N.toSubgroup) = QuotientGroup.mk y) : x = y := by
  by_contra hn
  have ht : x⁻¹ * y ≠ 1 := fun he => hn (inv_mul_eq_one.mp he)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := x⁻¹ * y)) (show (1 : G) ≠ x⁻¹ * y from ht.symm)
  exact hN (QuotientGroup.eq.mp (h N)) rfl

private theorem cochain_agreement (n : ℕ) (f : Cochain G n) :
    ∃ N : OpenNormalSubgroup G, ∀ x y : Fin (n + 1) → G,
      (∀ i, (QuotientGroup.mk (x i) : G ⧸ N.toSubgroup) = QuotientGroup.mk (y i)) →
      f.val x = f.val y := by
  let X := Fin (n + 1) → G
  let R (N : OpenNormalSubgroup G) : Set (X × X) := {p |
    ∀ i, (QuotientGroup.mk (p.1 i) : G ⧸ N.toSubgroup) = QuotientGroup.mk (p.2 i)}
  haveI : Nonempty (OpenNormalSubgroup G) :=
    ⟨⟨⟨⊤, isOpen_univ⟩, inferInstance⟩⟩
  refine compact_agreement f.val f.val.continuous R (fun N => ?_) (fun N M => ?_)
    (fun x y h => funext fun i => openNormal_separates fun N => h N i)
  · haveI := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen'
    have he : R N = ⋂ i : Fin (n + 1), {p : X × X |
        (QuotientGroup.mk (p.1 i) : G ⧸ N.toSubgroup) = QuotientGroup.mk (p.2 i)} := by
      ext p
      simp [R]
    rw [he]
    exact isClosed_iInter fun i => isClosed_eq
      (QuotientGroup.continuous_mk.comp ((continuous_apply i).comp continuous_fst))
      (QuotientGroup.continuous_mk.comp ((continuous_apply i).comp continuous_snd))
  · refine ⟨N ⊓ M, fun p hp i => ?_, fun p hp i => ?_⟩
    · exact QuotientGroup.eq.mpr (QuotientGroup.eq.mp (hp i)).1
    · exact QuotientGroup.eq.mpr (QuotientGroup.eq.mp (hp i)).2

end ProfiniteCochains

private noncomputable def cochainDescent {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [DiscreteTopology H] (p : G →* H) (hs : Function.Surjective p) (n : ℕ)
    (f : Cochain G n)
    (hf : ∀ x y : Fin (n + 1) → G, (∀ i, p (x i) = p (y i)) → f.val x = f.val y) :
    Cochain H n := by
  let l := Function.surjInv hs
  have hl : Function.RightInverse l p := Function.rightInverse_surjInv hs
  refine ⟨⟨fun x => f.val (l ∘ x), continuous_of_discreteTopology⟩, ?_⟩
  intro a x
  obtain ⟨g, rfl⟩ := hs a
  trans f.val (fun i => g * l (x i))
  · apply hf
    intro i
    change p (l (p g * x i)) = p (g * l (x i))
    rw [map_mul, hl (p g * x i), hl (x i)]
  · exact f.property g _

private theorem cochainDescent_apply {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [DiscreteTopology H] (p : G →* H) (hs : Function.Surjective p) (n : ℕ)
    (f : Cochain G n)
    (hf : ∀ x y : Fin (n + 1) → G, (∀ i, p (x i) = p (y i)) → f.val x = f.val y)
    (x : Fin (n + 1) → G) :
    (cochainDescent p hs n f hf).val (p ∘ x) = f.val x :=
  hf _ _ fun i => Function.rightInverse_surjInv hs (p (x i))

private theorem descent_differential_zero {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [DiscreteTopology H] (p : G →* H) (hs : Function.Surjective p) (n : ℕ)
    (f : Cochain G n)
    (hf : ∀ x y : Fin (n + 1) → G, (∀ i, p (x i) = p (y i)) → f.val x = f.val y)
    (hδ : differential G n f = 0) :
    differential H n (cochainDescent p hs n f hf) = 0 := by
  apply Subtype.ext
  ext x
  let y := Function.surjInv hs ∘ x
  have he : x = p ∘ y := funext fun i => (Function.rightInverse_surjInv hs (x i)).symm
  rw [he]
  have hz := congrArg (fun u : Cochain G (n + 1) => u.val y) hδ
  change (∑ i, (cochainDescent p hs n f hf).val.comp (face H n i)) (p ∘ y) = 0
  change (∑ i, f.val.comp (face G n i)) y = 0 at hz
  rw [← hz]
  simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact cochainDescent_apply p hs n f hf _

private theorem continuous_padic_reduction (r : ℕ) :
    Continuous (PadicInt.toZModPow (p := 2) r) := by
  rw [continuous_def]
  intro s _
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  apply Metric.mem_nhds_iff.mpr
  refine ⟨(2 : ℝ) ^ (-(r : ℤ)), zpow_pos (by norm_num) _, ?_⟩
  intro y hy
  have hle := le_of_lt (Metric.mem_ball.mp hy)
  have hle' : ‖y - x‖ ≤ ((2 : ℕ) : ℝ) ^ (-(r : ℤ)) := hle
  rw [PadicInt.norm_le_pow_iff_mem_span_pow (p := 2), ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero] at hle'
  rwa [Set.mem_preimage, hle']

private abbrev AdicProduct := Multiplicative (ℕ → ℤ_[2])

private abbrev AdicBox (m r : ℕ) := Multiplicative (Fin m → ZMod (2 ^ r))

private noncomputable def adicBox (m r : ℕ) : AdicProduct →* AdicBox m r where
  toFun x := Multiplicative.ofAdd fun i => PadicInt.toZModPow r (x.toAdd i)
  map_one' := by
    change Multiplicative.ofAdd (fun _ : Fin m => PadicInt.toZModPow r 0) = _
    simp only [map_zero]
    rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (fun i : Fin m => PadicInt.toZModPow r (x.toAdd i + y.toAdd i)) = _
    simp only [map_add]
    rfl

private theorem adicBox_continuous (m r : ℕ) : Continuous (adicBox m r) := by
  change Continuous (fun (x : ℕ → ℤ_[2]) (i : Fin m) => PadicInt.toZModPow r (x i))
  exact continuous_pi fun i => (continuous_padic_reduction r).comp (continuous_apply i.val)

private theorem adicBox_surjective (m r : ℕ) : Function.Surjective (adicBox m r) := by
  intro x
  let y (i : ℕ) : ℤ_[2] := if h : i < m then (x.toAdd ⟨i, h⟩).val else 0
  refine ⟨Multiplicative.ofAdd y, congrArg Multiplicative.ofAdd (funext fun i => ?_)⟩
  change PadicInt.toZModPow r (y i) = x.toAdd i
  rw [show y i = ((x.toAdd i).val : ℤ_[2]) by simp [y, i.isLt], map_natCast,
    ZMod.natCast_zmod_val]

private theorem adicBox_agreement {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    (f : AdicProduct → Y) (hf : Continuous f) :
    ∃ m r : ℕ, ∀ x y, adicBox m r x = adicBox m r y → f x = f y := by
  let R (m : ℕ) : Set (AdicProduct × AdicProduct) := {p |
    adicBox m m p.1 = adicBox m m p.2}
  have hclosed (m : ℕ) : IsClosed (R m) :=
    isClosed_eq ((adicBox_continuous m m).comp continuous_fst)
      ((adicBox_continuous m m).comp continuous_snd)
  have hanti : Antitone R := by
    intro m n hmn p hp
    change adicBox n n p.1 = adicBox n n p.2 at hp
    change adicBox m m p.1 = adicBox m m p.2
    apply congrArg Multiplicative.ofAdd
    funext i
    let j : Fin n := ⟨i, i.isLt.trans_le hmn⟩
    have e := congrArg (fun t : AdicBox n n => (t.toAdd j).cast : AdicBox n n → ZMod (2 ^ m)) hp
    change (PadicInt.toZModPow n (p.1.toAdd i)).cast =
      (PadicInt.toZModPow n (p.2.toAdd i)).cast at e
    exact (PadicInt.cast_toZModPow m n hmn _).symm.trans
      (e.trans (PadicInt.cast_toZModPow m n hmn _))
  have hsep (x y : AdicProduct) (h : ∀ m, (x, y) ∈ R m) : x = y := by
    apply congrArg Multiplicative.ofAdd
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro r
    let m := max (i + 1) r
    let j : Fin m := ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)⟩
    have hm : adicBox m m x = adicBox m m y := h m
    have e := congrArg (fun t : AdicBox m m => (t.toAdd j).cast : AdicBox m m → ZMod (2 ^ r)) hm
    change (PadicInt.toZModPow m (x.toAdd i)).cast =
      (PadicInt.toZModPow m (y.toAdd i)).cast at e
    exact (PadicInt.cast_toZModPow r m (le_max_right _ _) _).symm.trans
      (e.trans (PadicInt.cast_toZModPow r m (le_max_right _ _) _))
  obtain ⟨m, hm⟩ := compact_agreement f hf R hclosed hanti.directed_ge hsep
  exact ⟨m, m, hm⟩

private theorem adic_finite_quotient_isPGroup {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (p : AdicProduct →* Q) (hp : Continuous p)
    (hs : Function.Surjective p) : IsPGroup 2 Q := by
  obtain ⟨m, r, h⟩ := adicBox_agreement p hp
  rw [isPGroup_iff_pow_pow_eq_one]
  intro x
  obtain ⟨y, rfl⟩ := hs x
  refine ⟨r, ?_⟩
  rw [← map_pow, ← map_one p]
  apply h
  rw [map_pow, map_one]
  apply congrArg Multiplicative.ofAdd
  funext i
  change (2 ^ r : ℕ) • (adicBox m r y).toAdd i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]


private theorem finiteSylow_section {Q : Type*} [Group Q] [Finite Q]
    (K : Subgroup Q) [K.Normal] (hodd : Odd (Nat.card K))
    (hp : IsPGroup 2 (Q ⧸ K)) :
    ∃ s : (Q ⧸ K) →* Q, Function.RightInverse s (QuotientGroup.mk' K) := by
  classical
  let S : Sylow 2 Q := Classical.choice inferInstance
  let p := QuotientGroup.mk' K
  let pS := p.comp (S : Subgroup Q).subtype
  have hS : ((S.mapSurjective (QuotientGroup.mk'_surjective K) : Sylow 2 (Q ⧸ K)) :
      Subgroup (Q ⧸ K)) = ⊤ :=
    ((S.mapSurjective (QuotientGroup.mk'_surjective K)).is_maximal' (hp.to_subgroup ⊤) le_top).symm
  have hsur : Function.Surjective pS := by
    intro x
    have hx : x ∈ (S : Subgroup Q).map p := by
      change x ∈ ((S.mapSurjective (QuotientGroup.mk'_surjective K) :
        Sylow 2 (Q ⧸ K)) : Subgroup (Q ⧸ K))
      rw [hS]
      trivial
    obtain ⟨y, hy, e⟩ := Subgroup.mem_map.mp hx
    exact ⟨⟨y, hy⟩, e⟩
  have hinj : Function.Injective pS := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply le_antisymm _ bot_le
    intro x hx
    have hxK : (x : Q) ∈ K := (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨r, hr⟩ := (isPGroup_iff_pow_pow_eq_one.mp S.isPGroup') x
    have hpow : (x : Q) ^ 2 ^ r = 1 := congrArg Subtype.val hr
    have ho := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hone := Nat.eq_one_of_dvd_coprimes (hodd.coprime_two_left.pow_left r)
      ho (K.orderOf_dvd_natCard hxK)
    exact Subgroup.mem_bot.mpr (Subtype.ext (orderOf_eq_one_iff.mp hone))
  let e := MulEquiv.ofBijective pS ⟨hinj, hsur⟩
  exact ⟨(S : Subgroup Q).subtype.comp e.symm.toMonoidHom, e.apply_symm_apply⟩

section AdicSplitting

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]

private theorem adic_finite_splitting (q : G →* AdicProduct) (hq : Continuous q)
    (hqs : Function.Surjective q) {Q : Type*} [Group Q] [Finite Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [DiscreteTopology Q]
    (u : G →* Q) (hu : Continuous u) (hus : Function.Surjective u)
    (hodd : Odd (Nat.card ((u.comp q.ker.subtype).range))) :
    ∃ t : AdicProduct →* Q, Continuous t ∧ ∀ x, ∃ g, q g = x ∧ u g = t x := by
  let K := q.ker.map u
  haveI : K.Normal := Subgroup.Normal.map (inferInstance : q.ker.Normal) u hus
  let p := QuotientGroup.mk' K
  have hker : q.ker ≤ (p.comp u).ker := by
    intro g hg
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem u hg)
  let e := QuotientGroup.liftEquiv q.ker hqs rfl
  let a := (QuotientGroup.lift q.ker (p.comp u) hker).comp e.symm.toMonoidHom
  have ha g : a (q g) = p (u g) := by
    have he : e.symm (q g) = QuotientGroup.mk g := e.symm_apply_eq.mpr rfl
    show QuotientGroup.lift q.ker (p.comp u) hker (e.symm (q g)) = _
    rw [he]
    rfl
  haveI : DiscreteTopology (Q ⧸ K) :=
    QuotientGroup.discreteTopology (isOpen_discrete (K : Set Q))
  have hac : Continuous a := (Topology.IsQuotientMap.of_surjective_continuous hqs hq).continuous_iff.mpr
    (by
      have he : (a : AdicProduct → Q ⧸ K) ∘ q = (p : Q → Q ⧸ K) ∘ u := funext ha
      rw [he]
      exact QuotientGroup.continuous_mk.comp hu)
  have has : Function.Surjective a := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨g, rfl⟩ := hus y
    exact ⟨q g, ha g⟩
  have hk : Odd (Nat.card K) := by
    simpa only [MonoidHom.range_comp, Subgroup.range_subtype] using hodd
  obtain ⟨s, hs⟩ := finiteSylow_section K hk (adic_finite_quotient_isPGroup a hac has)
  have hsc : Continuous s := continuous_of_discreteTopology
  refine ⟨s.comp a, hsc.comp hac, fun x => ?_⟩
  obtain ⟨g, rfl⟩ := hqs x
  have hkg : s (a (q g)) * (u g)⁻¹ ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change p (s (a (q g)) * (u g)⁻¹) = 1
    rw [map_mul, map_inv, hs (a (q g)), ha, mul_inv_cancel]
  obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp hkg
  exact ⟨k * g, by rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul],
    by rw [map_mul, he, inv_mul_cancel_right]; rfl⟩

end AdicSplitting

private theorem adic_commuting_lifts {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (q : G →* AdicProduct) (hq : Continuous q) (hqs : Function.Surjective q)
    (hodd : ∀ {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
      (u : q.ker →* Q), Continuous u → Function.Surjective u → Odd (Nat.card Q))
    {ι : Type*} (x : ι → AdicProduct) :
    ∃ g : ι → G, (∀ i, q (g i) = x i) ∧ ∀ i j, Commute (g i) (g j) := by
  classical
  let C (N : OpenNormalSubgroup G) : Set (ι → G) := {g |
    (∀ i, q (g i) = x i) ∧
    ∀ i j, (QuotientGroup.mk (g i * g j) : G ⧸ N.toSubgroup) =
      QuotientGroup.mk (g j * g i)}
  have hclosed (N : OpenNormalSubgroup G) : IsClosed (C N) := by
    haveI := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen'
    have he : C N = (⋂ i, {g : ι → G | q (g i) = x i}) ∩
        (⋂ i, ⋂ j, {g : ι → G |
          (QuotientGroup.mk (g i * g j) : G ⧸ N.toSubgroup) =
            QuotientGroup.mk (g j * g i)}) := by ext g; simp [C]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_eq (hq.comp (continuous_apply i)) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
        (QuotientGroup.continuous_mk.comp ((continuous_apply i).mul (continuous_apply j)))
        (QuotientGroup.continuous_mk.comp ((continuous_apply j).mul (continuous_apply i))))
  have hne (N : OpenNormalSubgroup G) : (C N).Nonempty := by
    let u := QuotientGroup.mk' N.toSubgroup
    haveI := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen'
    haveI := N.toSubgroup.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen'
    have hu : Continuous u := QuotientGroup.continuous_mk
    let r := u.comp q.ker.subtype
    have hr : Continuous r.rangeRestrict :=
      (hu.comp continuous_subtype_val).subtype_mk _
    obtain ⟨t, _, ht⟩ := adic_finite_splitting q hq hqs u hu
      (QuotientGroup.mk'_surjective _) (hodd r.rangeRestrict hr r.rangeRestrict_surjective)
    choose g hqg hug using fun i => ht (x i)
    refine ⟨g, hqg, fun i j => ?_⟩
    change u (g i * g j) = u (g j * g i)
    rw [map_mul, map_mul, hug, hug, ← map_mul, ← map_mul, mul_comm (x i)]
  have hdir : Directed (· ⊇ ·) C := by
    intro N M
    refine ⟨N ⊓ M, fun g hg => ⟨hg.1, fun i j => ?_⟩, fun g hg => ⟨hg.1, fun i j => ?_⟩⟩
    · exact QuotientGroup.eq.mpr (QuotientGroup.eq.mp (hg.2 i j)).1
    · exact QuotientGroup.eq.mpr (QuotientGroup.eq.mp (hg.2 i j)).2
  haveI : Nonempty (OpenNormalSubgroup G) := ⟨⟨⟨⊤, isOpen_univ⟩, inferInstance⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hdir hne (fun N => (hclosed N).isCompact) hclosed
  have hC N := Set.mem_iInter.mp hg N
  let N : OpenNormalSubgroup G := ⟨⟨⊤, isOpen_univ⟩, inferInstance⟩
  exact ⟨g, (hC N).1, fun i j => openNormal_separates fun N => (hC N).2 i j⟩

private theorem antisym_cycle {G : Type*} [Group G] (n : ℕ)
    (f : (Fin (n + 1) → G) → ZMod 2)
    (hinv : ∀ a x, f (fun i => a * x i) = f x)
    (v : Fin (n + 1) → G) (hv : ∀ i j, Commute (v i) (v j)) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ∑ j : Fin (n + 2),
      f (fun i => Fin.partialProd (v ∘ σ) (j.succAbove i)) = 0 := by
  classical
  let P (σ : Equiv.Perm (Fin (n + 1))) := Fin.partialProd (v ∘ σ)
  let A (j : Fin (n + 2)) := ∑ σ, f (fun i => P σ (j.succAbove i))
  rw [Finset.sum_comm]
  change ∑ j, A j = 0
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]
  have hm (j : Fin n) : A j.castSucc.succ = 0 := by
    let τ := Equiv.swap j.castSucc j.succ
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    unfold A
    apply Finset.sum_ninvolution (fun σ : Equiv.Perm (Fin (n + 1)) => τ.trans σ)
    · intro σ
      suffices (fun i => P (τ.trans σ) (j.castSucc.succ.succAbove i)) =
          (fun i => P σ (j.castSucc.succ.succAbove i)) by
        rw [this]
        exact add_self_zmod_two _
      change Fin.partialProd (v ∘ (τ.trans σ)) ∘ j.castSucc.succ.succAbove =
        Fin.partialProd (v ∘ σ) ∘ j.castSucc.succ.succAbove
      rw [← Fin.partialProd_contractNth, ← Fin.partialProd_contractNth]
      apply congrArg Fin.partialProd
      funext i
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hi | hi | hi
      · rw [Fin.contractNth_apply_of_lt _ _ _ _ hi, Fin.contractNth_apply_of_lt _ _ _ _ hi]
        have h₁ : i.castSucc ≠ j.castSucc := by
          intro hh
          exact hi.ne (congrArg (fun v : Fin (n + 1) => (v : ℕ)) hh)
        have h₂ : i.castSucc ≠ j.succ := by
          intro hh
          have e := congrArg Fin.val hh
          simp at e
          omega
        simp [τ, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      · have hij : i = j := Fin.ext hi
        subst i
        rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
        simp only [Function.comp_apply, Equiv.trans_apply, τ, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        exact hv _ _
      · rw [Fin.contractNth_apply_of_gt _ _ _ _ hi, Fin.contractNth_apply_of_gt _ _ _ _ hi]
        have h₁ : i.succ ≠ j.castSucc := by
          intro hh
          have e := congrArg Fin.val hh
          simp at e
          omega
        have h₂ : i.succ ≠ j.succ := by
          intro hh
          have e := congrArg Fin.val hh
          simp at e
          omega
        simp [τ, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · intro σ _ h
      have h' := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e j.castSucc) h
      exact hne (σ.injective (by simpa [τ] using h'.symm))
    · simp
    · intro σ
      ext i
      simp [τ]
  have he : A 0 = A (Fin.last (n + 1)) := by
    unfold A
    simp only [Fin.succAbove_zero, Fin.succAbove_last, P, Fin.partialProd_succ',
      ← Fin.partialProd_init]
    simp only [hinv]
    let ρ : Equiv.Perm (Fin (n + 1)) := finRotate (n + 1)
    calc
      _ = ∑ σ : Equiv.Perm (Fin (n + 1)),
          f (Fin.partialProd (Fin.init (v ∘ (ρ.trans σ)))) := by
        apply Finset.sum_congr rfl
        intro σ _
        congr 2
        funext i
        change v (σ i.succ) = v (σ (ρ i.castSucc))
        congr 2
        apply Fin.ext
        rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
        rfl
      _ = _ := by
        exact Equiv.sum_comp (Equiv.mulRight ρ)
          (fun σ => f (Fin.partialProd (Fin.init (v ∘ σ))))
  simp only [hm, Finset.sum_const_zero, zero_add, he]
  exact add_self_zmod_two _


private noncomputable def cycleEval {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) (g : Fin (n + 1) → G)
    (hg : ∀ i j, Commute (g i) (g j)) : cohomology G n →ₗ[ZMod 2] ZMod 2 := by
  let e : Cochain G (n + 1) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => ∑ σ : Equiv.Perm (Fin (n + 1)), f.val (Fin.partialProd (g ∘ σ))
      map_add' := fun a b => Finset.sum_add_distrib
      map_smul' := fun c a => by
        change (∑ σ : Equiv.Perm (Fin (n + 1)), c * a.val (Fin.partialProd (g ∘ σ))) =
          c * ∑ σ : Equiv.Perm (Fin (n + 1)), a.val (Fin.partialProd (g ∘ σ))
        rw [Finset.mul_sum] }
  have he : LinearMap.range (differential G n) ≤ LinearMap.ker e := by
    rintro _ ⟨f, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (∑ σ : Equiv.Perm (Fin (n + 1)), (∑ j : Fin (n + 2), f.val.comp (face G n j))
      (Fin.partialProd (g ∘ σ))) = 0
    simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply, face, ContinuousMap.coe_mk]
    exact antisym_cycle n f.val f.property g hg
  exact ((LinearMap.range (differential G n)).liftQ e he).comp (cohomology G n).subtype

private theorem cycleEval_symbol {F : Type*} [Field F] [NeZero (2 : F)] (n : ℕ)
    (a : ℕ → F) (J : {s : Finset ℕ // s.card = n + 1})
    (g : Fin (n + 1) → absoluteGalois F) (hg : ∀ i j, Commute (g i) (g j))
    (hχ : ∀ i j, kummerCharacter F (a j) (g i) =
      if j = J.val.orderEmbOfFin J.property i then 1 else 0)
    (I : {s : Finset ℕ // s.card = n + 1}) :
    cycleEval n g hg (symbolClass n (fun i => a (I.val.orderEmbOfFin I.property i))) =
      if J = I then 1 else 0 := by
  classical
  let e (L : {s : Finset ℕ // s.card = n + 1}) := L.val.orderEmbOfFin L.property
  change (∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i : Fin (n + 1),
    kummerCharacter F (a (e I i))
      ((Fin.partialProd (g ∘ σ) i.castSucc)⁻¹ * Fin.partialProd (g ∘ σ) i.succ)) = _
  simp only [Fin.partialProd_right_inv, Function.comp_apply, hχ]
  have hterm (σ : Equiv.Perm (Fin (n + 1))) :
      (∏ i : Fin (n + 1), (if e I i = e J (σ i) then (1 : ZMod 2) else 0)) =
        if J = I ∧ σ = Equiv.refl _ then 1 else 0 := by
    have hiff : (∀ i, e I i = e J (σ i)) ↔ J = I ∧ σ = Equiv.refl _ := by
      constructor
      · intro h
        have hI : J = I := by
          apply Subtype.ext
          apply Finset.coe_injective
          rw [← J.val.range_orderEmbOfFin J.property, ← I.val.range_orderEmbOfFin I.property]
          change Set.range (e J) = Set.range (e I)
          have hE : e I = (e J : Fin (n + 1) → ℕ) ∘ σ := funext h
          rw [hE, Set.range_comp, σ.surjective.range_eq, Set.image_univ]
        subst I
        exact ⟨rfl, Equiv.ext fun i => (e J).injective (h i).symm⟩
      · rintro ⟨rfl, rfl⟩ i
        rfl
    by_cases h : ∀ i, e I i = e J (σ i)
    · simp [h, hiff.mp h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [if_neg (fun he => h (hiff.mpr he))]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  trans (∑ σ : Equiv.Perm (Fin (n + 1)), if J = I ∧ σ = Equiv.refl _ then 1 else 0)
  · exact Finset.sum_congr rfl (fun σ _ => hterm σ)
  by_cases h : J = I
  · subst I
    rw [if_pos rfl]
    simp
  · rw [if_neg h]
    simp [h]

private theorem symbols_independent_of_commuting {F : Type*} [Field F] [NeZero (2 : F)]
    (n : ℕ) (a : ℕ → F)
    (h : ∀ J : {s : Finset ℕ // s.card = n + 1}, ∃ g : Fin (n + 1) → absoluteGalois F,
      (∀ i j, Commute (g i) (g j)) ∧
      ∀ i j, kummerCharacter F (a j) (g i) =
        if j = J.val.orderEmbOfFin J.property i then 1 else 0) :
    LinearIndependent (ZMod 2) (fun I : {s : Finset ℕ // s.card = n + 1} =>
      symbolClass n (fun i => a (I.val.orderEmbOfFin I.property i))) := by
  classical
  rw [linearIndependent_iff']
  intro S c hz J hJ
  obtain ⟨g, hg, hχ⟩ := h J
  have he := congrArg (cycleEval n g hg) hz
  rw [map_sum, map_zero] at he
  simp only [map_smul, cycleEval_symbol n a J g hg hχ, smul_eq_mul] at he
  simpa [eq_comm, hJ] using he


private theorem union_symbols_independent (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (n : ℕ) :
    LinearIndependent (ZMod 2) (fun I : {s : Finset ℕ // s.card = n + 1} =>
      symbolClass n (fun i => variableInUnion k (I.val.orderEmbOfFin I.property i))) := by
  classical
  apply symbols_independent_of_commuting
  intro J
  let x (i : Fin (n + 1)) : AdicProduct := Multiplicative.ofAdd fun j =>
    if j = J.val.orderEmbOfFin J.property i then 1 else 0
  obtain ⟨g, hgq, hg⟩ := adic_commuting_lifts (radicalAdicHom k)
    (radicalAdicHom_continuous k) (radicalAdicHom_surjective k)
    (fun u hu hs => radicalAdicHom_odd_kernel k u hu hs) x
  refine ⟨g, hg, fun i j => ?_⟩
  rw [← radicalAdicCoord_mod_two]
  change PadicInt.toZModPow 1 ((radicalAdicHom k (g i)).toAdd j) = _
  rw [hgq i]
  change PadicInt.toZModPow 1 (if j = J.val.orderEmbOfFin J.property i then 1 else 0) = _
  split_ifs <;> simp

private def prismStep {X : Type*} {n : ℕ} (a b : X → X) (i : Fin (n + 1))
    (x : Fin (n + 1) → X) (j : Fin (n + 2)) : X :=
  if (j : ℕ) ≤ i then a (x (i.predAbove j)) else b (x (i.predAbove j))

private theorem prismStep_cut_left {X : Type*} {n : ℕ} (a b : X → X) (i : Fin (n + 1))
    (x : Fin (n + 1) → X) :
    prismStep a b i x ∘ i.castSucc.succAbove =
      fun j => if j < i then a (x j) else b (x j) := by
  funext j
  simp only [Function.comp_apply, prismStep, Fin.predAbove_succAbove]
  have h : ((i.castSucc.succAbove j : Fin (n + 2)) : ℕ) ≤ i ↔ j < i := by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> omega
  simp only [h]

private theorem prismStep_cut_right {X : Type*} {n : ℕ} (a b : X → X) (i : Fin (n + 1))
    (x : Fin (n + 1) → X) :
    prismStep a b i x ∘ i.succ.succAbove =
      fun j => if j ≤ i then a (x j) else b (x j) := by
  funext j
  simp only [Function.comp_apply, prismStep]
  have he : i.predAbove (i.succ.succAbove j) = j := by
    apply Fin.ext
    simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
      Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> omega
  have h : ((i.succ.succAbove j : Fin (n + 2)) : ℕ) ≤ i ↔ j ≤ i := by
    simp only [Fin.succAbove, Fin.le_def, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> omega
  simp only [he, h]

private theorem prismStep_other {X : Type*} {n : ℕ} (a b : X → X) (i : Fin (n + 2))
    (k : Fin (n + 1)) (x : Fin (n + 2) → X) :
    prismStep a b i x ∘ (i.castSucc.succAbove (i.succAbove k)).succAbove =
      prismStep a b (k.predAbove i) (x ∘ (i.succAbove k).succAbove) := by
  funext j
  simp only [Function.comp_apply, prismStep]
  let d := i.succAbove k
  let p := k.predAbove i
  let e := i.castSucc.succAbove d
  have h : ((e.succAbove j : Fin (n + 3)) : ℕ) ≤ i ↔ (j : ℕ) ≤ p := by
    simp only [e, p, d, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
      Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> omega
  have he : i.predAbove (e.succAbove j) = d.succAbove (p.predAbove j) := by
    apply Fin.ext
    simp only [e, p, d, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
      Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> omega
  change (if ((e.succAbove j : Fin (n + 3)) : ℕ) ≤ i then a (x (i.predAbove (e.succAbove j)))
    else b (x (i.predAbove (e.succAbove j)))) =
    if (j : ℕ) ≤ p then a (x (d.succAbove (p.predAbove j))) else b (x (d.succAbove (p.predAbove j)))
  simp only [he, h]

private theorem prism_identity_at {X : Type*} (n : ℕ) (a b : X → X)
    (f : (Fin (n + 2) → X) → ZMod 2)
    (x : Fin (n + 2) → X)
    (hf : ∀ i : Fin (n + 2), ∑ j : Fin (n + 3),
      f (prismStep a b i x ∘ j.succAbove) = 0) :
    (∑ d : Fin (n + 2), ∑ p : Fin (n + 1), f (prismStep a b p (x ∘ d.succAbove))) =
      f (a ∘ x) + f (b ∘ x) := by
  let A (i : Fin (n + 3)) := f (fun j => if (j : ℕ) < i then a (x j) else b (x j))
  have hcut (i : Fin (n + 2)) :
      (∑ j : Fin (n + 3), f (prismStep a b i x ∘ j.succAbove)) =
        A i.castSucc + A i.succ +
          ∑ k : Fin (n + 1), f (prismStep a b (k.predAbove i) (x ∘ (i.succAbove k).succAbove)) := by
    rw [Fin.sum_univ_succAbove _ i.castSucc, Fin.sum_univ_succAbove _ i]
    have h₁ : i.castSucc.succAbove i = i.succ := by
      exact Fin.succAbove_castSucc_of_le i i le_rfl
    have hleft : f (prismStep a b i x ∘ i.castSucc.succAbove) = A i.castSucc := by
      rw [prismStep_cut_left]
      rfl
    have hright : f (prismStep a b i x ∘ i.succ.succAbove) = A i.succ := by
      rw [prismStep_cut_right]
      apply congrArg f
      funext j
      have hh : j ≤ i ↔ (j : ℕ) < (i.succ : ℕ) := by
        simp only [Fin.le_def, Fin.val_succ]
        omega
      simp only [hh]
    simp only [h₁, hleft, hright, prismStep_other, add_assoc]
  let e : (Fin (n + 2) × Fin (n + 1)) ≃ (Fin (n + 2) × Fin (n + 1)) :=
    { toFun := fun p => (p.1.succAbove p.2, p.2.predAbove p.1)
      invFun := fun p => (p.1.succAbove p.2, p.2.predAbove p.1)
      left_inv := fun p => Prod.ext (Fin.succAbove_succAbove_predAbove _ _)
        (Fin.predAbove_predAbove_succAbove _ _)
      right_inv := fun p => Prod.ext (Fin.succAbove_succAbove_predAbove _ _)
        (Fin.predAbove_predAbove_succAbove _ _) }
  have hswap :
      (∑ i : Fin (n + 2), ∑ k : Fin (n + 1),
        f (prismStep a b (k.predAbove i) (x ∘ (i.succAbove k).succAbove))) =
        ∑ d : Fin (n + 2), ∑ p : Fin (n + 1), f (prismStep a b p (x ∘ d.succAbove)) := by
    simpa only [e, Fintype.sum_prod_type, Equiv.coe_fn_mk] using
      Equiv.sum_comp e (fun p => f (prismStep a b p.2 (x ∘ p.1.succAbove)))
  have hz : (∑ i : Fin (n + 2), ∑ j : Fin (n + 3), f (prismStep a b i x ∘ j.succAbove)) = 0 :=
    Finset.sum_eq_zero fun i _ => hf i
  simp_rw [hcut, Finset.sum_add_distrib, hswap] at hz
  have he : (∑ i : Fin (n + 2), A i.castSucc) + (∑ i : Fin (n + 2), A i.succ) =
      f (a ∘ x) + f (b ∘ x) := by
    rw [Fin.sum_univ_succ (fun i : Fin (n + 2) => A i.castSucc),
      Fin.sum_univ_castSucc (fun i : Fin (n + 2) => A i.succ)]
    simp only [Fin.castSucc_succ, Fin.succ_last, Fin.castSucc_zero]
    rw [add_assoc, ← add_assoc (∑ i : Fin (n + 1), A i.castSucc.succ), add_self_zmod_two, zero_add]
    have hA0 : A 0 = f (b ∘ x) := by
      change f (fun j => if (j : ℕ) < 0 then a (x j) else b (x j)) = f (fun j => b (x j))
      simp
    have hAlast : A (Fin.last (n + 2)) = f (a ∘ x) := by
      unfold A
      apply congrArg f
      funext j
      simp [j.isLt]
    rw [hA0, hAlast, add_comm]
  rw [he] at hz
  let a₀ := f (a ∘ x) + f (b ∘ x)
  let b₀ := ∑ d : Fin (n + 2), ∑ p : Fin (n + 1), f (prismStep a b p (x ∘ d.succAbove))
  change a₀ + b₀ = 0 at hz
  change b₀ = a₀
  calc
    b₀ = (a₀ + b₀) + a₀ := by rw [add_comm a₀ b₀, add_assoc, add_self_zmod_two, add_zero]
    _ = a₀ := by rw [hz, zero_add]

private theorem odd_quotient_coboundary {Q : Type*} [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q] [IsTopologicalGroup Q]
    (K : Subgroup Q) [K.Normal] (hodd : Odd (Nat.card K))
    (s : (Q ⧸ K) →* Q) (hs : Function.RightInverse s (QuotientGroup.mk' K))
    (n : ℕ) (f : Cochain Q (n + 1)) (hf : differential Q (n + 1) f = 0) :
    ∃ b : Cochain Q n, ∀ x : Fin (n + 2) → Q,
      (differential Q n b).val x = f.val x + f.val (fun i => s (QuotientGroup.mk (x i))) := by
  classical
  letI := Fintype.ofFinite K
  let p := QuotientGroup.mk' K
  let T (k : K) (x : Q) : Q := k * s (p x)
  let B (k : K) (x : Fin (n + 1) → Q) :=
    ∑ i : Fin (n + 1), f.val (prismStep id (T k) i x)
  let b : Cochain Q n := ⟨⟨fun x => ∑ k : K, B k x, continuous_of_discreteTopology⟩, by
    intro a x
    change (∑ k : K, B k (fun i => a * x i)) = ∑ k : K, B k x
    have hp (k : K) : p (k : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
    let e : K ≃ K :=
      { toFun := fun k => ⟨a⁻¹ * (k : Q) * s (p a), by
          apply (QuotientGroup.eq_one_iff _).mp
          change p (a⁻¹ * (k : Q) * s (p a)) = 1
          rw [map_mul, map_mul, map_inv, hp, hs (p a), mul_one, inv_mul_cancel]⟩
        invFun := fun k => ⟨a * (k : Q) * (s (p a))⁻¹, by
          apply (QuotientGroup.eq_one_iff _).mp
          change p (a * (k : Q) * (s (p a))⁻¹) = 1
          rw [map_mul, map_mul, map_inv, hp, hs (p a), mul_one, mul_inv_cancel]⟩
        left_inv := fun k => Subtype.ext (by simp [mul_assoc])
        right_inv := fun k => Subtype.ext (by simp [mul_assoc]) }
    trans ∑ k : K, B (e k) x
    · apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [← f.property a (prismStep id (T (e k)) i x)]
      apply congrArg f.val
      funext j
      by_cases hij : (j : ℕ) ≤ i
      · simp [prismStep, hij]
      · simp [prismStep, hij, e, T, map_mul, mul_assoc]
    · exact Equiv.sum_comp e (fun k => B k x)⟩
  refine ⟨b, fun x => ?_⟩
  have hd (z : Fin (n + 3) → Q) : ∑ j : Fin (n + 3), f.val (z ∘ j.succAbove) = 0 := by
    have hz := congrArg (fun h : Cochain Q (n + 2) => h.val z) hf
    change (∑ j : Fin (n + 3), f.val.comp (face Q (n + 1) j)) z = 0 at hz
    simpa only [ContinuousMap.sum_apply, ContinuousMap.comp_apply, face, ContinuousMap.coe_mk, Function.comp_def] using hz
  change (∑ j : Fin (n + 2), b.val.comp (face Q n j)) x = _
  simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply, face, ContinuousMap.coe_mk]
  change (∑ j : Fin (n + 2), ∑ k : K, B k (x ∘ j.succAbove)) = _
  rw [Finset.sum_comm]
  trans ∑ _k : K, (f.val x + f.val (fun i => s (p (x i))))
  · apply Finset.sum_congr rfl
    intro k _
    have h := prism_identity_at n id (T k) f.val x (fun i => hd _)
    change (∑ j : Fin (n + 2), B k (x ∘ j.succAbove)) =
      f.val x + f.val (T k ∘ x) at h
    rw [h]
    congr 1
    exact f.property k (fun i => s (p (x i)))
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hcast : (Nat.card K : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hodd
    rw [ht]
    push_cast
    norm_num [two_mul, add_self_zmod_two]
  rw [hcast, one_mul]
  rfl

private theorem adic_cocycle_inflation {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (q : G →* AdicProduct) (hq : Continuous q) (hqs : Function.Surjective q)
    (hodd : ∀ {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
      (u : q.ker →* Q), Continuous u → Function.Surjective u → Odd (Nat.card Q))
    (n : ℕ) (f : Cochain G (n + 1)) (hf : differential G (n + 1) f = 0) :
    ∃ f' : Cochain AdicProduct (n + 1), differential AdicProduct (n + 1) f' = 0 ∧
      ∃ b : Cochain G n, f + pullCochain q hq (n + 1) f' = differential G n b := by
  classical
  obtain ⟨N, hN⟩ := cochain_agreement (n + 1) f
  let Q := G ⧸ N.toSubgroup
  let u := QuotientGroup.mk' N.toSubgroup
  haveI : DiscreteTopology Q := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen'
  haveI : Finite Q := N.toSubgroup.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen'
  have hu : Continuous u := QuotientGroup.continuous_mk
  have hus := QuotientGroup.mk'_surjective N.toSubgroup
  let fQ := cochainDescent u hus (n + 1) f hN
  have hfQ : differential Q (n + 1) fQ = 0 :=
    descent_differential_zero u hus (n + 1) f hN hf
  let K := q.ker.map u
  let r := u.comp q.ker.subtype
  have hr : Continuous r.rangeRestrict := (hu.comp continuous_subtype_val).subtype_mk _
  have hoddR := hodd r.rangeRestrict hr r.rangeRestrict_surjective
  have hoddK : Odd (Nat.card K) := by
    simpa only [r, K, MonoidHom.range_comp, Subgroup.range_subtype] using hoddR
  haveI : K.Normal := Subgroup.Normal.map (inferInstance : q.ker.Normal) u hus
  haveI : DiscreteTopology (Q ⧸ K) := QuotientGroup.discreteTopology (isOpen_discrete (K : Set Q))
  let p := QuotientGroup.mk' K
  have hpc : Continuous p := continuous_of_discreteTopology
  obtain ⟨t, htc, htt⟩ := adic_finite_splitting q hq hqs u hu hus hoddR
  have ht (g : G) : p (t (q g)) = p (u g) := by
    obtain ⟨g', hg', hu'⟩ := htt (q g)
    have hk : g' * g⁻¹ ∈ q.ker := by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul, map_inv, hg', mul_inv_cancel]
    have he : p (u (g' * g⁻¹)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem u hk)
    rw [map_mul, map_mul, map_inv, map_inv, hu'] at he
    exact eq_of_mul_inv_eq_one he
  have hps : Function.Surjective (p.comp t) := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨g, rfl⟩ := hus y
    exact ⟨q g, ht g⟩
  obtain ⟨s, hs⟩ := finiteSylow_section K hoddK
    (adic_finite_quotient_isPGroup (p.comp t) (hpc.comp htc) hps)
  have hsc : Continuous s := continuous_of_discreteTopology
  let v := s.comp (p.comp t)
  have hv : Continuous v := hsc.comp (hpc.comp htc)
  let f' := pullCochain v hv (n + 1) fQ
  have hf' : differential AdicProduct (n + 1) f' = 0 := by
    rw [← pullCochain_differential, hfQ, map_zero]
  obtain ⟨b, hb⟩ := odd_quotient_coboundary K hoddK s hs n fQ hfQ
  refine ⟨f', hf', pullCochain u hu n b, ?_⟩
  rw [← pullCochain_differential]
  apply Subtype.ext
  ext x
  change f.val x + fQ.val (fun i => s (p (t (q (x i))))) =
    (differential Q n b).val (u ∘ x)
  rw [hb]
  simp only [Function.comp_apply, ht]
  congr 1
  exact (cochainDescent_apply u hus (n + 1) f hN x).symm

private theorem adicBox_cochain_descent (n : ℕ) (f : Cochain AdicProduct n)
    (hf : differential AdicProduct n f = 0) :
    ∃ m : ℕ, ∃ f' : Cochain (AdicBox m m) n,
      differential (AdicBox m m) n f' = 0 ∧
      pullCochain (adicBox m m) (adicBox_continuous m m) n f' = f := by
  let X := Fin (n + 1) → AdicProduct
  let R (m : ℕ) : Set (X × X) := {p |
    ∀ i, adicBox m m (p.1 i) = adicBox m m (p.2 i)}
  have hclosed (m : ℕ) : IsClosed (R m) := by
    have he : R m = ⋂ i : Fin (n + 1), {p : X × X |
        adicBox m m (p.1 i) = adicBox m m (p.2 i)} := by ext p; simp [R]
    rw [he]
    exact isClosed_iInter fun i => isClosed_eq
      ((adicBox_continuous m m).comp ((continuous_apply i).comp continuous_fst))
      ((adicBox_continuous m m).comp ((continuous_apply i).comp continuous_snd))
  have hanti : Antitone R := by
    intro m l hml p hp i
    apply congrArg Multiplicative.ofAdd
    funext j
    let j' : Fin l := ⟨j, j.isLt.trans_le hml⟩
    have e := congrArg (fun t : AdicBox l l => (t.toAdd j').cast : AdicBox l l → ZMod (2 ^ m)) (hp i)
    change (PadicInt.toZModPow l ((p.1 i).toAdd j)).cast =
      (PadicInt.toZModPow l ((p.2 i).toAdd j)).cast at e
    exact (PadicInt.cast_toZModPow m l hml _).symm.trans
      (e.trans (PadicInt.cast_toZModPow m l hml _))
  have hsep (x y : X) (h : ∀ m, (x, y) ∈ R m) : x = y := by
    funext i
    apply congrArg Multiplicative.ofAdd
    funext j
    apply PadicInt.ext_of_toZModPow.mp
    intro r
    let m := max (j + 1) r
    let j' : Fin m := ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)⟩
    have e := congrArg (fun t : AdicBox m m => (t.toAdd j').cast : AdicBox m m → ZMod (2 ^ r)) (h m i)
    change (PadicInt.toZModPow m ((x i).toAdd j)).cast =
      (PadicInt.toZModPow m ((y i).toAdd j)).cast at e
    exact (PadicInt.cast_toZModPow r m (le_max_right _ _) _).symm.trans
      (e.trans (PadicInt.cast_toZModPow r m (le_max_right _ _) _))
  obtain ⟨m, hm⟩ := compact_agreement f.val f.val.continuous R hclosed hanti.directed_ge hsep
  let p := adicBox m m
  have hs := adicBox_surjective m m
  have hpc := adicBox_continuous m m
  let f' := cochainDescent p hs n f hm
  refine ⟨m, f', descent_differential_zero p hs n f hm hf, ?_⟩
  apply Subtype.ext
  ext x
  exact cochainDescent_apply p hs n f hm x

section FiniteBox

open scoped Classical BigOperators

private abbrev BoxVec (ι : Type*) (r : ℕ) := ι → ZMod (2 ^ r)

private abbrev BoxAlg (ι : Type*) (r : ℕ) := AddMonoidAlgebra (ZMod 2) (BoxVec ι r)

private noncomputable def boxGen {ι : Type*} [DecidableEq ι] (r : ℕ) (i : ι) : BoxAlg ι r :=
  AddMonoidAlgebra.single (Pi.single i 1) 1 + 1

private noncomputable def boxMon {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (a : ι → ℕ) : BoxAlg ι r :=
  ∏ i, boxGen r i ^ a i

private theorem boxSingle_pow {ι : Type*} {r : ℕ} (a : BoxVec ι r) (n : ℕ) :
    (AddMonoidAlgebra.single a (1 : ZMod 2) : BoxAlg ι r) ^ n =
      AddMonoidAlgebra.single (n • a) 1 := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul, add_comm]

private theorem boxMon_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (a b : ι → ℕ) : boxMon r (a + b) = boxMon r a * boxMon r b := by
  simp only [boxMon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem boxGen_pow_zero {ι : Type*} [DecidableEq ι] (r : ℕ) (i : ι) :
    boxGen r i ^ 2 ^ r = 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : CharP (BoxAlg ι r) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (BoxAlg ι r)).injective 2
  rw [boxGen, add_pow_char_pow _ _ 2 r, boxSingle_pow, one_pow]
  have h : (2 ^ r : ℕ) • (Pi.single i 1 : BoxVec ι r) = 0 := by
    ext j
    simp [nsmul_eq_mul]
  rw [h, ← AddMonoidAlgebra.one_def, ← two_mul]
  rw [mul_one]
  exact CharP.cast_eq_zero (BoxAlg ι r) 2

private theorem boxMon_zero_of_large {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (a : ι → ℕ) (i : ι) (hi : 2 ^ r ≤ a i) : boxMon r a = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [show a i = 2 ^ r + (a i - 2 ^ r) from (Nat.add_sub_of_le hi).symm,
    pow_add, boxGen_pow_zero, zero_mul]

private noncomputable def boxCoeff {ι : Type*} [Fintype ι] {r : ℕ}
    (a : BoxVec ι r) (b : ι → Fin (2 ^ r)) : ZMod 2 :=
  ∏ i, ((a i).val.choose (b i).val : ZMod 2)

private theorem box_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) (a : BoxVec ι r) :
    (AddMonoidAlgebra.single a 1 : BoxAlg ι r) =
      ∑ b : ι → Fin (2 ^ r), boxCoeff a b • boxMon r (fun i => (b i).val) := by
  classical
  let U : (Multiplicative (BoxVec ι r)) →* BoxAlg ι r := AddMonoidAlgebra.of _ _
  have hsum : (∑ i, Pi.single i (a i)) = a := by
    funext i
    simp [Finset.sum_pi_single]
  have hprod : (AddMonoidAlgebra.single a 1 : BoxAlg ι r) =
      ∏ i, (AddMonoidAlgebra.single (Pi.single i (a i)) 1 : BoxAlg ι r) := by
    change U (Multiplicative.ofAdd a) = ∏ i, U (Multiplicative.ofAdd (Pi.single i (a i)))
    rw [← map_prod]
    congr 1
    exact hsum.symm
  rw [hprod]
  have hfactor (i : ι) : (AddMonoidAlgebra.single (Pi.single i (a i)) 1 : BoxAlg ι r) =
      ∑ t : Fin (2 ^ r), (((a i).val.choose t.val : ℕ) : BoxAlg ι r) * boxGen r i ^ t.val := by
    have htwo : (2 : BoxAlg ι r) = 0 := by
      letI : CharP (BoxAlg ι r) 2 :=
        charP_of_injective_algebraMap (algebraMap (ZMod 2) (BoxAlg ι r)).injective 2
      exact CharP.cast_eq_zero (BoxAlg ι r) 2
    have hgen : (boxGen r i + 1 : BoxAlg ι r) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
      rw [boxGen, add_assoc, ← two_mul, htwo, zero_mul, add_zero]
    have hcast : (a i).val • (Pi.single i 1 : BoxVec ι r) = Pi.single i (a i) := by
      ext j
      by_cases h : j = i
      · subst j
        simp [nsmul_eq_mul]
      · simp [Pi.single_eq_of_ne h]
    rw [← hcast, ← boxSingle_pow, ← hgen, add_pow]
    rw [Fin.sum_univ_eq_sum_range (f := fun t => (((a i).val.choose t : ℕ) : BoxAlg ι r) * boxGen r i ^ t)]
    simp only [one_pow, mul_one]
    simp_rw [mul_comm (a := boxGen r i ^ _)]
    have hle : (a i).val + 1 ≤ 2 ^ r := ZMod.val_lt _
    apply Finset.sum_subset (Finset.range_mono hle)
    intro t ht hnt
    rw [Nat.choose_eq_zero_of_lt (by simpa using hnt), Nat.cast_zero, zero_mul]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [boxCoeff, boxMon, Algebra.smul_def, map_prod, map_natCast, Finset.prod_mul_distrib]

private noncomputable def boxBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Module.Basis (ι → Fin (2 ^ r)) (ZMod 2) (BoxAlg ι r) := by
  classical
  let v (b : ι → Fin (2 ^ r)) := boxMon r (fun i => (b i).val)
  refine basisOfTopLeSpanOfCardEqFinrank v ?_ ?_
  · rw [← (AddMonoidAlgebra.basis (BoxVec ι r) (ZMod 2)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change (AddMonoidAlgebra.single a 1 : BoxAlg ι r) ∈ _
    rw [box_expand]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨b, rfl⟩)
  · calc
      _ = Fintype.card (BoxVec ι r) := by simp [Fintype.card_fun, ZMod.card]
      _ = _ := (Module.finrank_eq_card_basis (AddMonoidAlgebra.basis (BoxVec ι r) (ZMod 2))).symm

private theorem boxBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (b : ι → Fin (2 ^ r)) : boxBasis r b = boxMon r (fun i => (b i).val) := by
  unfold boxBasis
  exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) b

private noncomputable def boxLin {ι : Type*} {r : ℕ} (f : BoxVec ι r → ZMod 2) :
    BoxAlg ι r →ₗ[ZMod 2] ZMod 2 :=
  (AddMonoidAlgebra.basis (BoxVec ι r) (ZMod 2)).constr (ZMod 2) f

private theorem boxLin_single {ι : Type*} {r : ℕ} (f : BoxVec ι r → ZMod 2) (a : BoxVec ι r) :
    boxLin f (AddMonoidAlgebra.single a 1) = f a :=
  Module.Basis.constr_basis _ _ _ _

private theorem boxLin_ext {ι : Type*} {r : ℕ} (L M : BoxAlg ι r →ₗ[ZMod 2] ZMod 2)
    (h : ∀ a, L (AddMonoidAlgebra.single a 1) = M (AddMonoidAlgebra.single a 1)) : L = M :=
  (AddMonoidAlgebra.basis (BoxVec ι r) (ZMod 2)).ext h

private theorem boxLin_reconstruct {ι : Type*} {r : ℕ}
    (L : BoxAlg ι r →ₗ[ZMod 2] ZMod 2) :
    boxLin (fun a => L (AddMonoidAlgebra.single a 1)) = L :=
  boxLin_ext _ _ (boxLin_single _)

private theorem boxLin_map {ι κ : Type*} {r s : ℕ} (p : BoxVec ι r →+ BoxVec κ s)
    (f : BoxVec κ s → ZMod 2) (x : BoxAlg ι r) :
    boxLin (f ∘ p) x = boxLin f (AddMonoidAlgebra.mapDomainRingHom (ZMod 2) p x) := by
  let P : BoxAlg ι r →ₗ[ZMod 2] BoxAlg κ s := AddMonoidAlgebra.mapDomainLinearMap (ZMod 2) (ZMod 2) p
  have h : boxLin (f ∘ p) = (boxLin f).comp P := by
    apply boxLin_ext
    intro a
    simp [P, boxLin_single]
  exact LinearMap.congr_fun h x

private def pushVec {ι κ A : Type*} [Fintype ι] [DecidableEq κ] [AddCommMonoid A]
    (p : ι → Option κ) : (ι → A) →+ (κ → A) where
  toFun a j := ∑ i, if p i = some j then a i else 0
  map_zero' := by ext j; simp
  map_add' a b := by
    ext j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp

private theorem pushVec_single {ι κ A : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] [AddCommMonoid A] (p : ι → Option κ) (i : ι) (v : A) :
    pushVec p (Pi.single i v) = (p i).elim 0 (fun j => Pi.single j v) := by
  ext j
  change (∑ l, if p l = some j then Pi.single i v l else 0) = _
  rw [Finset.sum_eq_single i]
  · cases h : p i with
    | none => simp [h]
    | some k => by_cases hk : k = j <;> simp [h, hk, Pi.single_apply]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private theorem mapBoxMon {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (r : ℕ) (p : ι → Option κ) (a : ι → ℕ) :
    AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (pushVec (A := ZMod (2 ^ r)) p) (boxMon r a) =
      if ∀ i, p i = none → a i = 0 then boxMon r (pushVec p a) else 0 := by
  classical
  let L := AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (pushVec (A := ZMod (2 ^ r)) p)
  have hg (i : ι) : L (boxGen r i) = (p i).elim 0 (boxGen r) := by
    rw [boxGen, map_add, map_one]
    simp only [L, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    rw [pushVec_single]
    cases h : p i with
    | none =>
      simp only [Option.elim]
      rw [← AddMonoidAlgebra.one_def, ← two_mul, mul_one]
      letI : CharP (BoxAlg κ r) 2 :=
        charP_of_injective_algebraMap (algebraMap (ZMod 2) (BoxAlg κ r)).injective 2
      exact CharP.cast_eq_zero (BoxAlg κ r) 2
    | some j => rfl
  change L (boxMon r a) = _
  simp only [boxMon, map_prod, map_pow, hg]
  by_cases h : ∀ i, p i = none → a i = 0
  · rw [if_pos h]
    rw [← Finset.prod_fiberwise Finset.univ p]
    rw [Fintype.prod_option]
    have hn : (∏ i ∈ Finset.univ.filter (fun i => p i = none), (p i).elim 0 (boxGen r) ^ a i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [h i ((Finset.mem_filter.mp hi).2), pow_zero]
    rw [hn, one_mul]
    apply Finset.prod_congr rfl
    intro j _
    trans ∏ i ∈ Finset.univ.filter (fun i => p i = some j), boxGen r j ^ a i
    · apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
      rfl
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_filter _ _
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi, hai⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, zero_pow hai]

private def rowFace {d : ℕ} (i : Fin (d + 2)) : Fin (d + 1) → Option (Fin d) :=
  Fin.cases (Fin.cases none some)
    (fun t => Fin.lastCases (Fin.lastCases none some) (fun j k => some (j.predAbove k)) t) i

private theorem rowFace_zero {d : ℕ} : rowFace (0 : Fin (d + 2)) = Fin.cases none some := rfl

private theorem rowFace_last {d : ℕ} : rowFace (Fin.last (d + 1)) = Fin.lastCases none some := by
  unfold rowFace
  rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]

private theorem rowFace_inner {d : ℕ} (j : Fin d) :
    rowFace j.castSucc.succ = fun k => some (j.predAbove k) := by
  simp [rowFace]

private def flatFace {m d : ℕ} (i : Fin (d + 2)) (t : Fin (d + 1) × Fin m) :
    Option (Fin d × Fin m) := (rowFace i t.1).map (fun j => (j, t.2))

private def flat {m d : ℕ} {A : Type*} (a : Fin d → Fin m → A) : Fin d × Fin m → A :=
  fun t => a t.1 t.2

private theorem push_flatFace {m d : ℕ} {A : Type*} [AddCommMonoid A] (i : Fin (d + 2))
    (a : Fin (d + 1) → Fin m → A) (j : Fin d) (k : Fin m) :
    pushVec (flatFace i) (flat a) (j,k) =
      ∑ t : Fin (d + 1), if rowFace i t = some j then a t k else 0 := by
  change (∑ t : Fin (d + 1) × Fin m, if flatFace i t = some (j,k) then a t.1 t.2 else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  cases h : rowFace i t with
  | none => simp [flatFace, h]
  | some l =>
    by_cases hl : l = j
    · subst l
      simp [flatFace, h, eq_comm]
    · simp [flatFace, h, hl]

private def rowPush {m d : ℕ} {A : Type*} [AddCommMonoid A] (i : Fin (d + 2))
    (a : Fin (d + 1) → Fin m → A) : Fin d → Fin m → A :=
  fun j k => pushVec (flatFace i) (flat a) (j,k)

private theorem rowPush_zero {m d : ℕ} {A : Type*} [AddCommMonoid A]
    (a : Fin (d + 1) → Fin m → A) : rowPush 0 a = Fin.tail a := by
  funext j k
  rw [rowPush, push_flatFace, rowFace_zero, Fin.sum_univ_succ]
  simp [Fin.tail, eq_comm]

private theorem rowPush_last {m d : ℕ} {A : Type*} [AddCommMonoid A]
    (a : Fin (d + 1) → Fin m → A) : rowPush (Fin.last (d + 1)) a = Fin.init a := by
  funext j k
  rw [rowPush, push_flatFace, rowFace_last, Fin.sum_univ_castSucc]
  simp [Fin.init, eq_comm]

private theorem rowPush_inner {m d : ℕ} {A : Type*} [AddCommMonoid A]
    (j : Fin d) (a : Fin (d + 1) → Fin m → A) :
    rowPush j.castSucc.succ a = Fin.contractNth j.castSucc (· + ·) a := by
  funext l k
  rw [rowPush, push_flatFace, rowFace_inner, Fin.sum_univ_succAbove _ j.castSucc]
  have he : j.predAbove j.castSucc = j := by
    apply Fin.ext
    simp [Fin.predAbove]
  simp only [he, Fin.predAbove_succAbove, Option.some.injEq]
  rw [Finset.sum_eq_single l]
  · by_cases hl : l = j
    · subst l
      rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.succAbove_castSucc_of_le _ _ le_rfl]
      simp
    · rw [Fin.contractNth_apply_of_ne _ _ _ _ (fun h => hl (Fin.ext h.symm))]
      simp [hl, Ne.symm hl]
  · intro i _ hi
    simp [hi]
  · simp

private theorem rowPush_partialSum {m d : ℕ} {A : Type*} [AddCommMonoid A]
    (i : Fin (d + 2)) (a : Fin (d + 1) → Fin m → A) (t : Fin (d + 1)) :
    Fin.partialSum a (i.succAbove 0) + Fin.partialSum (rowPush i a) t =
      Fin.partialSum a (i.succAbove t) := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) i
  · simp [rowPush_zero, Fin.succAbove_zero, Fin.partialSum_succ']
    rw [show (1 : Fin (d + 2)) = (0 : Fin (d + 1)).succ by rfl, Fin.partialSum_succ]
    simp
  · rw [Fin.succ_last, rowPush_last, Fin.succAbove_last,
      Fin.castSucc_zero, Fin.partialSum_zero, zero_add, Fin.partialSum_init]
  · rw [rowPush_inner, Fin.partialSum_contractNth, Fin.succAbove_of_castSucc_lt _ _ (by
      simp [Fin.lt_def]), Fin.castSucc_zero, Fin.partialSum_zero, zero_add]
    rfl

private abbrev Weight (m : ℕ) := Fin m → ℕ

private abbrev WFun (m d : ℕ) := (Fin (d + 1) → Weight m) → ZMod 2

private def wδ {m d : ℕ} (f : WFun m d) : WFun m (d + 1) :=
  fun x => ∑ i : Fin (d + 2), f (x ∘ i.succAbove)

private def BoxChain {m d : ℕ} (w : Weight m) (x : Fin (d + 1) → Weight m) : Prop :=
  Monotone x ∧ ∀ i, x i ≤ w

private def EndSupport {m d : ℕ} (w : Weight m) (f : WFun m d) : Prop :=
  ∀ x, BoxChain w x → (x 0 ≠ 0 ∨ x (Fin.last d) ≠ w) → f x = 0

private theorem BoxChain.face {m d : ℕ} {w : Weight m}
    {x : Fin (d + 2) → Weight m} (hx : BoxChain w x) (i : Fin (d + 2)) :
    BoxChain w (x ∘ i.succAbove) :=
  ⟨hx.1.comp (Fin.strictMono_succAbove _).monotone, fun j => hx.2 _⟩

private theorem BoxChain.mono {m d : ℕ} {u w : Weight m}
    {x : Fin (d + 1) → Weight m} (hx : BoxChain u x) (h : u ≤ w) :
    BoxChain w x := ⟨hx.1, fun i => le_trans (hx.2 i) h⟩

private theorem isChain_dropLast {m d : ℕ} {w : Weight m}
    {x : Fin (d + 2) → Weight m} (hx : BoxChain w x) :
    BoxChain (x (Fin.last d).castSucc) (x ∘ Fin.castSucc) :=
  ⟨hx.1.comp Fin.strictMono_castSucc.monotone, fun i => hx.1 (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))⟩

private def clamp {m : ℕ} (j : Fin m) (a : Weight m) : Weight m :=
  Function.update a j (max (a j) 1)

private theorem clamp_mono {m : ℕ} (j : Fin m) : Monotone (clamp j) := by
  intro a b hab i
  by_cases hi : i = j
  · subst i
    simp [clamp, max_le_max (hab j) le_rfl]
  · simpa [clamp, Function.update_of_ne hi] using hab i

private theorem le_clamp {m : ℕ} (j : Fin m) (a : Weight m) : a ≤ clamp j a := by
  intro i
  by_cases hi : i = j
  · subst i
    simp [clamp]
  · simp [clamp, Function.update_of_ne hi]

private theorem clamp_le {m : ℕ} {j : Fin m} {a w : Weight m}
    (ha : a ≤ w) (hw : 0 < w j) : clamp j a ≤ w := by
  intro i
  by_cases hi : i = j
  · subst i
    simpa [clamp, max_le_iff] using And.intro (ha j) (Nat.succ_le_of_lt hw)
  · simpa [clamp, Function.update_of_ne hi] using ha i

private theorem clamp_ne_zero {m : ℕ} (j : Fin m) (a : Weight m) : clamp j a ≠ 0 := by
  intro h
  have he := congrFun h j
  simp [clamp] at he

private theorem prism_chain {m d : ℕ} {w : Weight m} {j : Fin m} (hj : 0 < w j)
    {x : Fin (d + 1) → Weight m} (hx : BoxChain w x) (i : Fin (d + 1)) :
    BoxChain w (prismStep id (clamp j) i x) := by
  have hp : Monotone i.predAbove := by
    intro a b hab
    simp only [Fin.predAbove, Fin.le_def, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
      Fin.val_pred, Fin.coe_castPred, dite_eq_ite] at *
    split_ifs <;> omega
  constructor
  · intro a b hab
    have h := hx.1 (hp hab)
    simp only [prismStep, id_eq]
    split_ifs with ha hb
    · exact h
    · exact h.trans (le_clamp _ _)
    · exact False.elim (ha (le_trans hab (by assumption)))
    · exact clamp_mono _ h
  · intro a
    simp only [prismStep, id_eq]
    split_ifs
    · exact hx.2 _
    · exact clamp_le (hx.2 _) hj

private theorem prism_first {X : Type*} {d : ℕ} (a b : X → X) (i : Fin (d + 1))
    (x : Fin (d + 1) → X) : prismStep a b i x 0 = a (x 0) := by
  have he : i.predAbove 0 = 0 := by
    apply Fin.ext
    simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
      Fin.val_pred, Fin.coe_castPred, dite_eq_ite, Fin.val_zero]
    split_ifs <;> omega
  simp [prismStep, he]

private theorem prism_last {X : Type*} {d : ℕ} (a b : X → X) (i : Fin (d + 1))
    (x : Fin (d + 1) → X) : prismStep a b i x (Fin.last (d + 1)) = b (x (Fin.last d)) := by
  have he : i.predAbove (Fin.last (d + 1)) = Fin.last d := by
    apply Fin.ext
    simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
      Fin.val_pred, Fin.coe_castPred, dite_eq_ite, Fin.val_last]
    split_ifs <;> omega
  simp [prismStep, he, Nat.not_le.mpr i.isLt]

private theorem prism_relative {m d : ℕ} {w : Weight m} {j : Fin m} (hj : 0 < w j)
    (f : WFun m (d + 1)) (hf : EndSupport w f)
    (hz : ∀ x, BoxChain w x → wδ f x = 0) :
    let h : WFun m d := fun x => ∑ i, f (prismStep id (clamp j) i x)
    (∀ x, BoxChain w x → wδ h x = f x) ∧
    (∀ x, BoxChain w x → (x 0 ≠ 0 ∨ clamp j (x (Fin.last d)) ≠ w) → h x = 0) := by
  dsimp
  constructor
  · intro x hx
    have h := prism_identity_at d id (clamp j) f x (fun i => hz _ (prism_chain hj hx i))
    have hzero : f (clamp j ∘ x) = 0 := hf _ ⟨(clamp_mono j).comp hx.1,
      fun i => clamp_le (hx.2 i) hj⟩ (Or.inl (clamp_ne_zero j _))
    simpa [wδ, hzero] using h
  · intro x hx hh
    apply Finset.sum_eq_zero
    intro i _
    apply hf _ (prism_chain hj hx i)
    simpa only [prism_first, prism_last, id_eq] using hh

private def trim {m : ℕ} (w : Weight m) (j : Fin m) : Weight m :=
  Function.update w j (w j - 1)

private theorem trim_le {m : ℕ} (w : Weight m) (j : Fin m) : trim w j ≤ w := by
  intro i
  by_cases hi : i = j
  · subst i
    simp [trim]
  · simp [trim, Function.update_of_ne hi]

private theorem trim_lt {m : ℕ} (w : Weight m) (j : Fin m) (hj : 0 < w j) :
    trim w j < w := by
  refine lt_of_le_of_ne (trim_le w j) (fun h => ?_)
  have e := congrFun h j
  simp [trim] at e
  omega

private theorem clamp_eq_cases {m : ℕ} {w a : Weight m} {j : Fin m} (hj : 0 < w j)
    (ha : a ≤ w) (h : clamp j a = w) : a = w ∨ w j = 1 ∧ a = trim w j := by
  have he (i : Fin m) (hi : i ≠ j) : a i = w i := by
    simpa [clamp, Function.update_of_ne hi] using congrFun h i
  have ee := congrFun h j
  simp only [clamp, Function.update_self] at ee
  by_cases hh : a j = w j
  · left
    ext i
    by_cases hi : i = j
    · simpa [hi] using hh
    · exact he i hi
  · right
    have h₁ : w j = 1 := by omega
    refine ⟨h₁, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst i
      simp [trim]
      omega
    · simp [trim, Function.update_of_ne hi, he i hi]

private theorem trim_coatom {m : ℕ} {w a : Weight m} {j : Fin m}
    (ha : trim w j ≤ a) (hb : a ≤ w) (hc : a ≠ trim w j) : a = w := by
  have he (i : Fin m) (hi : i ≠ j) : a i = w i :=
    le_antisymm (hb i) (by simpa [trim, Function.update_of_ne hi] using ha i)
  have hh : a j ≠ w j - 1 := by
    intro e
    apply hc
    ext i
    by_cases hi : i = j
    · subst i
      simpa [trim] using e
    · simp [trim, Function.update_of_ne hi, he i hi]
  ext i
  by_cases hi : i = j
  · subst i
    have h₁ : a j ≤ w j := hb j
    have h₂ : trim w j j ≤ a j := ha j
    simp only [trim, Function.update_self] at h₂
    omega
  · exact he i hi

private def atEnd {m d : ℕ} (w : Weight m) (f : WFun m d) : WFun m d :=
  fun x => if x (Fin.last d) = w then f x else 0

private def appendEnd {m d : ℕ} (w : Weight m) (f : WFun m d) : WFun m (d + 1) :=
  fun x => if x (Fin.last (d + 1)) = w then f (x ∘ Fin.castSucc) else 0

private theorem wδ_add {m d : ℕ} (a b : WFun m d) (x : Fin (d + 2) → Weight m) :
    wδ (a + b) x = wδ a x + wδ b x := by
  exact Finset.sum_add_distrib

private theorem wδ_split_last {m d : ℕ} (f : WFun m d) (x : Fin (d + 2) → Weight m) :
    wδ f x = (∑ i : Fin (d + 1), f (x ∘ i.castSucc.succAbove)) + f (x ∘ Fin.castSucc) := by
  rw [wδ, Fin.sum_univ_castSucc, Fin.succAbove_last]

private theorem wδ_atEnd {m d : ℕ} {w : Weight m} {j : Fin m} (hj : 0 < w j)
    (f : WFun m d) (hc : ∀ x, BoxChain (trim w j) x → wδ (atEnd (trim w j) f) x = 0)
    (x : Fin (d + 2) → Weight m) (hx : BoxChain w x) :
    wδ (atEnd (trim w j) f) x = appendEnd w (atEnd (trim w j) f) x := by
  let c := trim w j
  by_cases he : x (Fin.last (d + 1)) = c
  · have h : BoxChain c x := ⟨hx.1, fun i => he ▸ hx.1 (Fin.le_last i)⟩
    rw [hc x h]
    simp [appendEnd, he, c, (trim_lt w j hj).ne]
  · rw [wδ_split_last]
    have hz : (∑ i : Fin (d + 1), atEnd c f (x ∘ i.castSucc.succAbove)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simpa [atEnd, Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i)] using
        (if_neg he : (if x (Fin.last (d + 1)) = c then f (x ∘ i.castSucc.succAbove) else 0) = 0)
    rw [hz, zero_add]
    by_cases hp : x (Fin.last d).castSucc = c
    · have hcw : c ≤ x (Fin.last (d + 1)) := hp ▸ hx.1 (Fin.le_last _)
      rw [appendEnd, if_pos (trim_coatom hcw (hx.2 _) he)]
    · simp [appendEnd, atEnd, Function.comp_apply, c, show x (Fin.last d).castSucc ≠ trim w j from hp]

private theorem wδ_eq_on_box {m d : ℕ} {w : Weight m} {a b : WFun m d}
    (h : ∀ x, BoxChain w x → a x = b x) (x : Fin (d + 2) → Weight m)
    (hx : BoxChain w x) : wδ a x = wδ b x :=
  Finset.sum_congr rfl (fun i _ => h _ (hx.face i))

private theorem atEnd_eq_of_support {m d : ℕ} {c : Weight m} {b : WFun m d}
    (hb : EndSupport c b) (x : Fin (d + 1) → Weight m) (hx : BoxChain c x) :
    atEnd c b x = b x := by
  by_cases h : x (Fin.last d) = c
  · simp [atEnd, h]
  · rw [hb x hx (Or.inr h)]
    simp [atEnd, h]

private theorem appendEnd_support {m d : ℕ} {w c : Weight m} (b : WFun m d)
    (hb : EndSupport c b) : EndSupport w (appendEnd w (atEnd c b)) := by
  intro x hx hh
  by_cases hw : x (Fin.last (d + 1)) = w
  · by_cases hc : x (Fin.last d).castSucc = c
    · have hc' : BoxChain c (x ∘ Fin.castSucc) := hc ▸ isChain_dropLast hx
      have h0 := hh.resolve_right (not_not_intro hw)
      rw [appendEnd, if_pos hw, atEnd_eq_of_support hb _ hc']
      exact hb _ hc' (Or.inl h0)
    · simp [appendEnd, atEnd, hw, hc]
  · simp [appendEnd, hw]

private theorem dropLast_face {X : Type*} {d : ℕ} (x : Fin (d + 3) → X) (i : Fin (d + 2)) :
    (x ∘ i.castSucc.succAbove) ∘ Fin.castSucc = (x ∘ Fin.castSucc) ∘ i.succAbove := by
  funext j
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private theorem wδ_appendEnd {m d : ℕ} {w : Weight m} {j : Fin m} (hj : 0 < w j)
    (b : WFun m d) (hb : EndSupport (trim w j) b)
    (x : Fin (d + 3) → Weight m) (hx : BoxChain w x) :
    wδ (appendEnd w (atEnd (trim w j) b)) x =
      if x (Fin.last (d + 2)) = w ∧ x (Fin.last (d + 1)).castSucc ≤ trim w j then
        wδ b (x ∘ Fin.castSucc) else 0 := by
  let c := trim w j
  let y : Fin (d + 2) → Weight m := x ∘ Fin.castSucc
  let z : Fin (d + 1) → Weight m := y ∘ Fin.castSucc
  have hlast (i : Fin (d + 2)) :
      i.castSucc.succAbove (Fin.last (d + 1)) = Fin.last (d + 2) := by
    rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i), Fin.succ_last]
  have hsplit : wδ (appendEnd w (atEnd c b)) x =
      (if x (Fin.last (d + 2)) = w then wδ (atEnd c b) y else 0) +
      (if y (Fin.last (d + 1)) = w then atEnd c b z else 0) := by
    rw [wδ_split_last]
    congr 1
    · by_cases he : x (Fin.last (d + 2)) = w
      · simp only [appendEnd, Function.comp_apply, hlast, he, if_true, wδ, y, dropLast_face]
      · simp [appendEnd, hlast, he]
  rw [hsplit]
  change _ = if x (Fin.last (d + 2)) = w ∧ y (Fin.last (d + 1)) ≤ c then wδ b y else 0
  by_cases htop : x (Fin.last (d + 2)) = w
  · by_cases hle : y (Fin.last (d + 1)) ≤ c
    · have hz : y (Fin.last (d + 1)) ≠ w := fun h =>
        (not_le_of_gt (trim_lt w j hj)) (le_trans (le_of_eq h.symm) hle)
      rw [if_pos htop, if_neg hz, add_zero, if_pos ⟨htop, hle⟩]
      apply wδ_eq_on_box (atEnd_eq_of_support hb)
      exact (isChain_dropLast hx).mono hle
    · have hne : y (Fin.last (d + 1)) ≠ c := fun h => hle (h ▸ le_rfl)
      rw [if_pos htop, if_neg (show ¬ (_ ∧ _) from fun h => hle h.2), wδ_split_last]
      have hz : (∑ i : Fin (d + 1), atEnd c b (y ∘ i.castSucc.succAbove)) = 0 := by
        simp [atEnd, Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _), hne]
      rw [hz, zero_add]
      by_cases hzc : z (Fin.last d) = c
      · have hcy : c ≤ y (Fin.last (d + 1)) := hzc ▸ (isChain_dropLast hx).1 (Fin.le_last _)
        rw [if_pos (trim_coatom hcy (hx.2 _) hne)]
        exact add_self_zmod_two _
      · simp [z, atEnd, show y (Fin.last d).castSucc ≠ c from hzc]
  · have hne : y (Fin.last (d + 1)) ≠ w := fun h =>
      htop (le_antisymm (hx.2 _) (h ▸ hx.1 (Fin.le_last _)))
    simp [htop, hne]

private theorem relative_reduction_step {m d : ℕ} {w : Weight m} {j : Fin m} (hj : 0 < w j)
    (f : WFun m (d + 1)) (hf : EndSupport w f)
    (hz : ∀ x, BoxChain w x → wδ f x = 0) :
    ∃ a : WFun m d, EndSupport w a ∧
      ((∀ x, BoxChain w x → f x = wδ a x) ∨
       (w j = 1 ∧ ∃ g : WFun m d, EndSupport (trim w j) g ∧
        (∀ x, BoxChain (trim w j) x → wδ g x = 0) ∧
        (∀ x, x (Fin.last d) ≠ trim w j → g x = 0) ∧
        ∀ x, BoxChain w x → f x = wδ a x + appendEnd w g x)) := by
  classical
  let c := trim w j
  let h : WFun m d := fun x => ∑ i, f (prismStep id (clamp j) i x)
  obtain ⟨hd, hs⟩ := prism_relative hj f hf hz
  change ∀ x, BoxChain w x → wδ h x = f x at hd
  change ∀ x, BoxChain w x → (x 0 ≠ 0 ∨ clamp j (x (Fin.last d)) ≠ w) → h x = 0 at hs
  let a := atEnd w h
  refine ⟨a, ?_, ?_⟩
  · intro x hx he
    rcases he with h0 | hlast
    · simpa [a, atEnd, hs x hx (Or.inl h0)]
    · simp [a, atEnd, hlast]
  by_cases hone : w j = 1
  · let g := atEnd c h
    have he (x : Fin (d + 1) → Weight m) (hx : BoxChain w x) : h x = (a + g) x := by
      by_cases hw : x (Fin.last d) = w
      · simp [a, g, atEnd, hw, c, (trim_lt w j hj).ne']
      · by_cases hc : x (Fin.last d) = c
        · simp [a, g, atEnd, hw, hc, show c ≠ w from (trim_lt w j hj).ne]
        · have hh := hs x hx (Or.inr fun e => by
            rcases clamp_eq_cases hj (hx.2 _) e with e' | ⟨_, e'⟩
            · exact hw e'
            · exact hc e')
          simp [a, g, atEnd, hw, hc, hh]
    have hg (x : Fin (d + 2) → Weight m) (hx : BoxChain c x) : wδ g x = 0 := by
      have hh (y : Fin (d + 1) → Weight m) (hy : BoxChain c y) : g y = h y := by
        have hn : y (Fin.last d) ≠ w := fun e =>
          (not_le_of_gt (trim_lt w j hj)) (le_trans (le_of_eq e.symm) (hy.2 _))
        simpa [a, atEnd, hn] using (he y (hy.mono (trim_le w j))).symm
      rw [wδ_eq_on_box hh x hx, hd x (hx.mono (trim_le w j))]
      exact hf x (hx.mono (trim_le w j)) (Or.inr fun e =>
        (not_le_of_gt (trim_lt w j hj)) (le_trans (le_of_eq e.symm) (hx.2 _)))
    refine Or.inr ⟨hone, g, ?_, hg, fun x he => if_neg he, fun x hx => ?_⟩
    · intro x hx hh
      rcases hh with h0 | hc
      · simp [g, atEnd, hs x (hx.mono (trim_le w j)) (Or.inl h0)]
      · simp [g, atEnd, c, hc]
    · rw [← hd x hx, wδ_eq_on_box he x hx, wδ_add, wδ_atEnd hj h hg x hx]
  · left
    intro x hx
    have he (y : Fin (d + 1) → Weight m) (hy : BoxChain w y) : h y = a y := by
      by_cases hw : y (Fin.last d) = w
      · simp [a, atEnd, hw]
      · have hn : clamp j (y (Fin.last d)) ≠ w := fun e =>
          (clamp_eq_cases hj (hy.2 _) e).elim hw (fun e => hone e.1)
        simp [a, atEnd, hw, hs y hy (Or.inr hn)]
    rw [← hd x hx, wδ_eq_on_box he x hx]

private def WPrim (m : ℕ) : ℕ → Type
  | 0 => Unit
  | d + 1 => WFun m d

private def wbd {m : ℕ} : (d : ℕ) → WPrim m d → WFun m d
  | 0, _ => 0
  | _ + 1, b => wδ b

private def primSupport {m : ℕ} (w : Weight m) : (d : ℕ) → WPrim m d → Prop
  | 0, _ => True
  | _ + 1, b => EndSupport w b

private def wordAt {m d : ℕ} (w : Weight m) (e : Fin d → Fin m) : WFun m d :=
  fun x => if x 0 = 0 ∧ x (Fin.last d) = w ∧
    ∀ i, x i.succ = x i.castSucc + Pi.single (e i) 1 then 1 else 0

private theorem trim_add_single {m : ℕ} (w : Weight m) (j : Fin m) (hj : 0 < w j) :
    trim w j + Pi.single j 1 = w := by
  funext i
  by_cases hi : i = j
  · subst i
    simpa [trim] using (Nat.sub_add_cancel (Nat.succ_le_of_lt hj))
  · simp [trim, Function.update_of_ne hi, Pi.single_eq_of_ne hi]

private theorem wordAt_append {m d : ℕ} {w : Weight m} {j : Fin m} (hj : 0 < w j)
    (e : Fin d → Fin m) (x : Fin (d + 2) → Weight m) :
    appendEnd w (wordAt (trim w j) e) x = wordAt w (Fin.snoc e j) x := by
  classical
  have hcancel (v : Weight m) : v + Pi.single j 1 = w ↔ v = trim w j := by
    conv_lhs => rw [← trim_add_single w j hj]
    exact add_right_cancel_iff
  unfold appendEnd wordAt
  by_cases h : x (Fin.last (d + 1)) = w
  · rw [if_pos h]
    congr 1
    simp only [Function.comp_apply, Fin.castSucc_zero, h, true_and]
    rw [Fin.forall_fin_succ']
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, ← Fin.succ_castSucc, h,
      eq_comm (a := w)]
    rw [hcancel]
    apply propext
    tauto
  · simp [h]

private theorem relative_word {m : ℕ} (d : ℕ) (w : Weight m) (f : WFun m d)
    (hf : EndSupport w f) (hz : ∀ x, BoxChain w x → wδ f x = 0) :
    ∃ b : WPrim m d, primSupport w d b ∧
      ((∀ x, BoxChain w x → f x = wbd d b x) ∨
       ∃ a : ZMod 2, ∃ e : Fin d → Fin m, StrictMono e ∧
        (∀ i, 0 < w (e i)) ∧ w = ∑ i, Pi.single (e i) 1 ∧
        ∀ x, BoxChain w x → f x = wbd d b x + a * wordAt w e x) := by
  classical
  induction d generalizing w with
  | zero =>
    refine ⟨(), trivial, ?_⟩
    by_cases hw : w = 0
    · subst w
      let x₀ : Fin 1 → Weight m := 0
      refine Or.inr ⟨f x₀, Fin.elim0, fun i => i.elim0, (fun i => i.elim0), by simp, ?_⟩
      intro x hx
      have he : x = x₀ := funext fun i => le_antisymm (hx.2 i) (fun _ => Nat.zero_le _)
      subst x
      simp [wbd, wordAt, x₀]
    · left
      intro x hx
      exact hf x hx (by
        by_contra! h
        have e : (Fin.last 0 : Fin 1) = 0 := by apply Fin.ext; rfl
        rw [e, h.1] at h
        exact hw h.2.symm)
  | succ d ih =>
    by_cases hw : w = 0
    · subst w
      let f₀ := f 0
      refine ⟨fun x => atEnd 0 (fun y => if y 0 = 0 then f₀ else 0) x, ?_, Or.inl ?_⟩
      · intro x _ hh
        rcases hh with h₁ | h₂
        · simp [atEnd, h₁]
        · simp [atEnd, h₂]
      · intro x hx
        have he : x = 0 := funext fun i => le_antisymm (hx.2 i) (fun _ => Nat.zero_le _)
        subst x
        have hzz : BoxChain (0 : Weight m) (0 : Fin (d + 3) → Weight m) :=
          ⟨fun _ _ _ => le_rfl, fun _ => le_rfl⟩
        have h := hz 0 hzz
        change (∑ _ : Fin (d + 3), f₀) = 0 at h
        rw [Fin.sum_univ_castSucc] at h
        have hs := eq_of_sub_eq_zero (show (∑ _ : Fin (d + 2), f₀) - f₀ = 0 by
          simpa only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using h)
        change f₀ = ∑ _ : Fin (d + 2), (if (0 : Weight m) = 0 then
          (if (0 : Weight m) = 0 then f₀ else 0) else 0)
        simpa using hs.symm
    · let s : Finset (Fin m) := Finset.univ.filter (fun i => 0 < w i)
      have hs : s.Nonempty := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
        exact ⟨i, by simp [s, Nat.pos_of_ne_zero hi]⟩
      let j := s.max' hs
      have hj : 0 < w j := (Finset.mem_filter.mp (s.max'_mem hs)).2
      have hjmax (i : Fin m) (hi : 0 < w i) : i ≤ j :=
        Finset.le_max' _ _ (by simp [s, hi])
      let c := trim w j
      obtain ⟨a, ha, hstep⟩ := relative_reduction_step hj f hf hz
      rcases hstep with hex | ⟨hj1, g, hg, hgz, hgend, hfg⟩
      · exact ⟨a, ha, Or.inl hex⟩
      obtain ⟨b, hb, hh⟩ := ih c g hg hgz
      let b' : WFun m d := match d, b with
        | 0, _ => 0
        | _ + 1, b => appendEnd w (atEnd c b)
      have hb' : EndSupport w b' := by
        cases d with
        | zero => intro x _ _; rfl
        | succ d => exact appendEnd_support b hb
      have hbδ (x : Fin (d + 2) → Weight m) (hx : BoxChain w x) :
          wδ b' x = if x (Fin.last (d + 1)) = w ∧ x (Fin.last d).castSucc ≤ c then
            wbd d b (x ∘ Fin.castSucc) else 0 := by
        cases d with
        | zero => simp [b', wδ, wbd]
        | succ d => exact wδ_appendEnd hj b hb x hx
      have hext (x : Fin (d + 2) → Weight m) (hx : BoxChain w x)
          (t : WFun m d) (ht : EndSupport c t)
          (he : ∀ y, BoxChain c y → g y = wbd d b y + t y) :
          appendEnd w g x = wδ b' x + appendEnd w (atEnd c t) x := by
        rw [hbδ x hx]
        unfold appendEnd
        by_cases htop : x (Fin.last (d + 1)) = w
        · by_cases hc : x (Fin.last d).castSucc ≤ c
          · have hc' := (isChain_dropLast hx).mono hc
            rw [if_pos htop, if_pos htop, if_pos ⟨htop, hc⟩,
              atEnd_eq_of_support ht _ hc', he _ hc']
          · have hn : x (Fin.last d).castSucc ≠ c := fun e => hc (e ▸ le_rfl)
            have h0 := hgend (x ∘ Fin.castSucc) hn
            simp [htop, hc, atEnd, hn, h0]
        · simp [htop]
      refine ⟨a + b', ?_, ?_⟩
      · intro x hx he
        simp [ha x hx he, hb' x hx he]
      rcases hh with hzero | ⟨q, e, he, hepos, hew, hrep⟩
      · left
        intro x hx
        rw [hfg x hx, hext x hx 0 (fun _ _ _ => rfl) (fun y hy => by simp [hzero y hy])]
        change _ = wδ (a + b') x
        rw [wδ_add]
        simp [appendEnd, atEnd]
      · right
        have hte : EndSupport c (fun y => q * wordAt c e y) := by
          intro x hx hh
          rcases hh with hh | hh <;> simp [wordAt, hh]
        refine ⟨q, Fin.snoc e j, ?_, ?_, ?_, ?_⟩
        · intro l i hli
          revert l
          refine Fin.lastCases ?_ (fun i => ?_) i
          · intro l
            refine Fin.lastCases (fun h => (lt_irrefl _ h).elim) (fun l _ => ?_) l
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            refine lt_of_le_of_ne (hjmax _ (lt_of_lt_of_le (hepos l) ((trim_le w j) _))) ?_
            intro h
            have hh := hepos l
            rw [h] at hh
            simpa [c, trim, hj1] using hh
          · intro l
            refine Fin.lastCases (fun h => (not_lt_of_ge (Fin.le_last _) h).elim) (fun l h => ?_) l
            simp only [Fin.snoc_castSucc]
            exact he (Fin.castSucc_lt_castSucc_iff.mp h)
        · intro i
          refine Fin.lastCases ?_ (fun l => ?_) i
          · simpa using hj
          · simpa only [Fin.snoc_castSucc] using
              lt_of_lt_of_le (hepos l) ((trim_le w j) (e l))
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [← hew, trim_add_single w j hj]
        · intro x hx
          rw [hfg x hx, hext x hx _ hte hrep ]
          change _ = wδ (a + b') x + _
          rw [wδ_add, add_assoc]
          congr 1
          have hmul : appendEnd w (atEnd c (fun y => q * wordAt c e y)) x =
              q * appendEnd w (wordAt c e) x := by
            simp only [appendEnd, atEnd, wordAt]
            split_ifs <;> simp_all
          rw [hmul, wordAt_append hj]

private abbrev BoxGroup (m r : ℕ) := Multiplicative (Fin m → ZMod (2 ^ r))

private def boxDelta {m r d : ℕ} (x : Fin (d + 1) → BoxGroup m r) : BoxVec (Fin d × Fin m) r :=
  fun t => ((x t.1.castSucc)⁻¹ * x t.1.succ).toAdd t.2

private def boxVertices {m r d : ℕ} (a : BoxVec (Fin d × Fin m) r) :
    Fin (d + 1) → BoxGroup m r :=
  fun i => Multiplicative.ofAdd (Fin.partialSum (fun (j : Fin d) (k : Fin m) => a (j,k)) i)

private theorem boxDelta_vertices {m r d : ℕ} (a : BoxVec (Fin d × Fin m) r) :
    boxDelta (boxVertices a) = a := by
  ext ⟨j,k⟩
  change (- Fin.partialSum (fun (j : Fin d) (k : Fin m) => a (j,k)) j.castSucc +
    Fin.partialSum (fun (j : Fin d) (k : Fin m) => a (j,k)) j.succ) k = a (j,k)
  rw [Fin.partialSum_succ, neg_add_cancel_left]

private theorem boxVertices_delta {m r d : ℕ} (x : Fin (d + 1) → BoxGroup m r) :
    (fun i => x 0 * boxVertices (boxDelta x) i) = x :=
  Fin.partialProd_left_inv x

private noncomputable def barOf {m r d : ℕ} (f : Cochain (BoxGroup m r) d) :
    BoxAlg (Fin d × Fin m) r →ₗ[ZMod 2] ZMod 2 :=
  boxLin (fun a => f.val (boxVertices a))

private noncomputable def barTo {m r d : ℕ}
    (L : BoxAlg (Fin d × Fin m) r →ₗ[ZMod 2] ZMod 2) : Cochain (BoxGroup m r) d :=
  ⟨⟨fun x => L (AddMonoidAlgebra.single (boxDelta x) 1), continuous_of_discreteTopology⟩,
    fun a x => by
      change L (AddMonoidAlgebra.single (boxDelta (fun i => a * x i)) 1) =
        L (AddMonoidAlgebra.single (boxDelta x) 1)
      congr 2
      funext t
      simp [boxDelta, mul_assoc]⟩

private theorem barOf_to {m r d : ℕ}
    (L : BoxAlg (Fin d × Fin m) r →ₗ[ZMod 2] ZMod 2) : barOf (barTo L) = L := by
  unfold barOf
  simpa only [barTo, ContinuousMap.coe_mk, boxDelta_vertices] using boxLin_reconstruct L

private theorem barOf_inj {m r d : ℕ} :
    Function.Injective (barOf (m := m) (r := r) (d := d)) := by
  intro f g h
  apply Subtype.ext
  ext x
  have he := LinearMap.congr_fun h (AddMonoidAlgebra.single (boxDelta x) 1)
  change boxLin _ _ = boxLin _ _ at he
  rw [boxLin_single, boxLin_single] at he
  rw [← boxVertices_delta x, f.property, g.property]
  exact he

private theorem boxLin_sum {ι τ : Type*} [Fintype τ] {r : ℕ}
    (f : τ → BoxVec ι r → ZMod 2) :
    boxLin (fun a => ∑ i, f i a) = ∑ i, boxLin (f i) := by
  apply boxLin_ext
  intro a
  simp [boxLin_single, LinearMap.sum_apply]

private theorem barOf_add {m r d : ℕ} (f g : Cochain (BoxGroup m r) d) :
    barOf (f + g) = barOf f + barOf g := by
  apply boxLin_ext
  intro a
  simp [barOf, boxLin_single]

private theorem barOf_smul {m r d : ℕ} (c : ZMod 2) (f : Cochain (BoxGroup m r) d) :
    barOf (c • f) = c • barOf f := by
  apply boxLin_ext
  intro a
  simp [barOf, boxLin_single]

private theorem barOf_sum {m r d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Cochain (BoxGroup m r) d) : barOf (∑ i, f i) = ∑ i, barOf (f i) := by
  apply boxLin_ext
  intro a
  simp [barOf, boxLin_single, LinearMap.sum_apply, Submodule.coe_sum]

private theorem barOf_zero {m r d : ℕ} : barOf (0 : Cochain (BoxGroup m r) d) = 0 := by
  apply boxLin_ext
  intro a
  simp [barOf, boxLin_single]

private theorem boxVertices_face {m r d : ℕ} (a : BoxVec (Fin (d + 1) × Fin m) r)
    (i : Fin (d + 2)) :
    boxVertices a ∘ i.succAbove =
      fun j => boxVertices a (i.succAbove 0) * boxVertices (pushVec (flatFace i) a) j := by
  funext j
  exact congrArg Multiplicative.ofAdd
    (rowPush_partialSum i (fun (j : Fin (d + 1)) (k : Fin m) => a (j,k)) j).symm

private theorem differential_boxVertices {m r d : ℕ} (f : Cochain (BoxGroup m r) d)
    (a : BoxVec (Fin (d + 1) × Fin m) r) :
    (differential (BoxGroup m r) d f).val (boxVertices a) =
      ∑ i : Fin (d + 2), f.val (boxVertices (pushVec (flatFace i) a)) := by
  change (∑ i : Fin (d + 2), f.val.comp (face _ d i)) (boxVertices a) = _
  simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply, face, ContinuousMap.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  exact (congrArg f.val (boxVertices_face a i)).trans (f.property _ _)

private noncomputable def boxFaceLinear {m r d : ℕ} (i : Fin (d + 2)) :
    BoxAlg (Fin (d + 1) × Fin m) r →ₗ[ZMod 2] BoxAlg (Fin d × Fin m) r :=
  AddMonoidAlgebra.mapDomainLinearMap (ZMod 2) (ZMod 2) (pushVec (flatFace i))

private theorem boxFaceLinear_single {m r d : ℕ} (i : Fin (d + 2))
    (a : BoxVec (Fin (d + 1) × Fin m) r) :
    boxFaceLinear i (AddMonoidAlgebra.single a 1) =
      AddMonoidAlgebra.single (pushVec (flatFace i) a) 1 := by
  simp [boxFaceLinear]

private theorem boxFaceLinear_apply {m r d : ℕ} (i : Fin (d + 2))
    (v : BoxAlg (Fin (d + 1) × Fin m) r) :
    boxFaceLinear i v =
      AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (pushVec (flatFace i)) v := rfl

private theorem barOf_single {m r d : ℕ} (f : Cochain (BoxGroup m r) d)
    (a : BoxVec (Fin d × Fin m) r) :
    barOf f (AddMonoidAlgebra.single a 1) = f.val (boxVertices a) :=
  boxLin_single _ a

private theorem barOf_differential_map {m r d : ℕ} (f : Cochain (BoxGroup m r) d) :
    barOf (differential (BoxGroup m r) d f) =
      ∑ i : Fin (d + 2), (barOf f).comp (boxFaceLinear i) := by
  apply boxLin_ext
  intro a
  simp only [barOf_single, LinearMap.sum_apply, LinearMap.comp_apply, boxFaceLinear_single]
  exact differential_boxVertices f a

private theorem barOf_differential {m r d : ℕ} (f : Cochain (BoxGroup m r) d)
    (v : BoxAlg (Fin (d + 1) × Fin m) r) :
    barOf (differential (BoxGroup m r) d f) v =
      ∑ i : Fin (d + 2), barOf f (AddMonoidAlgebra.mapDomainRingHom (ZMod 2)
        (pushVec (flatFace i)) v) := by
  rw [barOf_differential_map, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, boxFaceLinear_apply]

private def matDiff {m d : ℕ} (x : Fin (d + 1) → Weight m) : Fin d → Weight m :=
  fun j k => x j.succ k - x j.castSucc k

private theorem partialSum_matDiff {m d : ℕ} {x : Fin (d + 1) → Weight m}
    (hx : Monotone x) (j : Fin (d + 1)) :
    x 0 + Fin.partialSum (matDiff x) j = x j := by
  induction j using Fin.inductionOn with
  | zero => simp
  | succ j ih =>
    rw [Fin.partialSum_succ, ← add_assoc, ih]
    funext k
    exact Nat.add_sub_of_le (hx (Fin.castSucc_le_succ j) k)

private theorem matDiff_partialSum {m d : ℕ} (a : Fin d → Weight m) :
    matDiff (Fin.partialSum a) = a := by
  funext j k
  simp [matDiff, Fin.partialSum_succ]

private theorem partialSum_mono {m d : ℕ} (a : Fin d → Weight m) : Monotone (Fin.partialSum a) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [Fin.partialSum_succ]
  exact fun k => Nat.le_add_right _ _

private theorem partialSum_last_eq {m d : ℕ} (a : Fin d → Weight m) :
    Fin.partialSum a (Fin.last d) = ∑ i, a i := by
  simp [Fin.partialSum, ← List.sum_ofFn, List.take_of_length_le]

private theorem matDiff_face {m d : ℕ} {x : Fin (d + 2) → Weight m} (hx : Monotone x)
    (i : Fin (d + 2)) :
    matDiff (x ∘ i.succAbove) = rowPush i (matDiff x) := by
  let a := matDiff x
  have hs (t : Fin (d + 1)) :
      x (i.succAbove 0) + Fin.partialSum (rowPush i a) t = x (i.succAbove t) := by
    rw [← partialSum_matDiff hx (i.succAbove 0), add_assoc, rowPush_partialSum, partialSum_matDiff hx]
  funext j k
  have hl := congrFun (hs j.castSucc) k
  have hr := congrFun (hs j.succ) k
  rw [Fin.partialSum_succ] at hr
  simp only [Pi.add_apply] at hl hr
  change x (i.succAbove j.succ) k - x (i.succAbove j.castSucc) k = rowPush i a j k
  change x (i.succAbove 0) k + (Fin.partialSum (rowPush i a) j.castSucc k +
    rowPush i a j k) = x (i.succAbove j.succ) k at hr
  omega

private theorem face_matDiff_loss {m d : ℕ} {x : Fin (d + 2) → Weight m} (hx : Monotone x)
    (i : Fin (d + 2)) :
    (∀ t : Fin (d + 1) × Fin m, flatFace i t = none → flat (matDiff x) t = 0) ↔
      x (i.succAbove 0) = x 0 ∧ x (i.succAbove (Fin.last d)) = x (Fin.last (d + 1)) := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) i
  · have hlast : (Fin.last d).succ = Fin.last (d + 1) := Fin.succ_last _
    simp only [Fin.succAbove_zero, hlast, and_true]
    constructor
    · intro h
      funext k
      have he := h (0,k) (by simp [flatFace, rowFace_zero])
      have hn : x 0 k ≤ x (0 : Fin (d + 1)).succ k := hx (Fin.zero_le _) k
      change x (0 : Fin (d + 1)).succ k - x 0 k = 0 at he
      change x (0 : Fin (d + 1)).succ k = x 0 k
      exact le_antisymm (Nat.sub_eq_zero_iff_le.mp he) hn
    · intro h t ht
      rcases t with ⟨t,k⟩
      revert ht
      refine Fin.cases ?_ (fun j => ?_) t
      all_goals intro ht
      · change x (0 : Fin (d + 1)).succ k - x 0 k = 0
        rw [h, Nat.sub_self]
      · exfalso
        simpa [flatFace, rowFace_zero] using ht
  · simp only [Fin.succ_last, Fin.succAbove_last, Fin.castSucc_zero, true_and]
    constructor
    · intro h
      funext k
      have he := h (Fin.last d,k) (by simp [flatFace, rowFace_last])
      have hn := hx (Fin.castSucc_le_succ (Fin.last d)) k
      change x (Fin.last d).succ k - x (Fin.last d).castSucc k = 0 at he
      rw [Fin.succ_last] at he
      change x (Fin.last d).castSucc k ≤ x (Fin.last (d + 1)) k at hn
      change x (Fin.last d).castSucc k = x (Fin.last (d + 1)) k
      exact le_antisymm hn (Nat.sub_eq_zero_iff_le.mp he)
    · intro h t ht
      rcases t with ⟨t,k⟩
      revert ht
      refine Fin.lastCases ?_ (fun j => ?_) t
      all_goals intro ht
      · change x (Fin.last d).succ k - x (Fin.last d).castSucc k = 0
        rw [Fin.succ_last, h, Nat.sub_self]
      · exfalso
        simpa [flatFace, rowFace_last] using ht
  · have h0 : i.castSucc.succ.succAbove 0 = (0 : Fin (d + 1)).castSucc := by
      apply Fin.succAbove_of_castSucc_lt
      simp [Fin.lt_def]
    have hL : i.castSucc.succ.succAbove (Fin.last d) = Fin.last (d + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]), Fin.succ_last]
    simp [h0, hL, flatFace, rowFace_inner]

private noncomputable def relOf {m r d : ℕ} (w : Weight m)
    (L : BoxAlg (Fin d × Fin m) r →ₗ[ZMod 2] ZMod 2) : WFun m d :=
  fun x => if x 0 = 0 ∧ x (Fin.last d) = w then L (boxMon r (flat (matDiff x))) else 0

private theorem relOf_support {m r d : ℕ} (w : Weight m)
    (L : BoxAlg (Fin d × Fin m) r →ₗ[ZMod 2] ZMod 2) : EndSupport w (relOf w L) := by
  intro x _ h
  rcases h with h | h <;> simp [relOf, h]

private theorem relOf_differential {m r d : ℕ} (w : Weight m)
    (f : Cochain (BoxGroup m r) d) (x : Fin (d + 2) → Weight m) (hx : BoxChain w x) :
    relOf w (barOf (differential (BoxGroup m r) d f)) x =
      wδ (relOf w (barOf f)) x := by
  by_cases he : x 0 = 0 ∧ x (Fin.last (d + 1)) = w
  · rw [relOf, if_pos he, barOf_differential, wδ]
    apply Finset.sum_congr rfl
    intro i _
    rw [mapBoxMon, relOf]
    have hh := face_matDiff_loss hx.1 i
    rw [he.1, he.2] at hh
    by_cases ht : (x ∘ i.succAbove) 0 = 0 ∧ (x ∘ i.succAbove) (Fin.last d) = w
    · rw [if_pos ht, if_pos (hh.mpr ht), matDiff_face hx.1]
      rfl
    · rw [if_neg ht, if_neg (fun h => ht (hh.mp h)), map_zero]
  · rw [relOf, if_neg he, wδ]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply relOf_support w _ _ (hx.face i)
    by_contra! h
    apply he
    exact ⟨le_antisymm (h.1 ▸ hx.1 (Fin.zero_le _)) (fun _ => Nat.zero_le _),
      le_antisymm (hx.2 _) (h.2 ▸ hx.1 (Fin.le_last _))⟩

private def wordWeight {m d : ℕ} (e : Fin d → Fin m) : Weight m :=
  ∑ i, Pi.single (e i) 1

private def blockWeight {m d : ℕ} (a : Fin d → Weight m) : Weight m :=
  ∑ i, a i

private theorem boxChain_partialSum {m d : ℕ} (a : Fin d → Weight m) :
    BoxChain (blockWeight a) (Fin.partialSum a) := by
  refine ⟨partialSum_mono a, fun j => ?_⟩
  rw [blockWeight, ← partialSum_last_eq]
  exact partialSum_mono a (Fin.le_last _)

private theorem relOf_partialSum {m r d : ℕ} (L : BoxAlg (Fin d × Fin m) r →ₗ[ZMod 2] ZMod 2)
    (a : Fin d → Weight m) :
    relOf (blockWeight a) L (Fin.partialSum a) = L (boxMon r (flat a)) := by
  simp [relOf, blockWeight, partialSum_last_eq, matDiff_partialSum]

private theorem relative_word_sum {m d : ℕ} (w : Weight m) (f : WFun m (d + 1))
    (hf : EndSupport w f) (hz : ∀ x, BoxChain w x → wδ f x = 0) :
    ∃ b : WFun m d, EndSupport w b ∧ ∃ c : (Fin (d + 1) ↪o Fin m) → ZMod 2,
      (∀ e, w ≠ wordWeight (fun j => e j) → c e = 0) ∧
      ∀ x, BoxChain w x → f x = wδ b x + ∑ e : Fin (d + 1) ↪o Fin m, c e * wordAt w (fun j => e j) x := by
  obtain ⟨b, hb, hh⟩ := relative_word (d + 1) w f hf hz
  refine ⟨b, hb, ?_⟩
  rcases hh with h | ⟨q,e,he,_,hw,h⟩
  · exact ⟨0, fun _ _ => rfl, fun x hx => by simpa [wbd] using h x hx⟩
  · let E : Fin (d + 1) ↪o Fin m := OrderEmbedding.ofStrictMono e he
    refine ⟨fun i => if i = E then q else 0, fun i hi => ?_, fun x hx => ?_⟩
    · have hn : i ≠ E := fun h => hi (h.symm ▸ hw)
      exact if_neg hn
    · simpa [wbd, E] using h x hx

private theorem mon_zero_bound {m d r : ℕ} {w : Weight m} (k : Fin m)
    (hk : d * (2 ^ r - 1) < w k) (x : Fin (d + 1) → Weight m) (hx : BoxChain w x) :
    ∀ L : BoxAlg (Fin d × Fin m) r →ₗ[ZMod 2] ZMod 2, relOf w L x = 0 := by
  intro L
  unfold relOf
  split_ifs with he
  · have hs := congrFun (partialSum_matDiff hx.1 (Fin.last d)) k
    simp only [he.1, zero_add, partialSum_last_eq, he.2, Finset.sum_apply] at hs
    have hlarge : ∃ j : Fin d, 2 ^ r ≤ matDiff x j k := by
      by_contra! h
      apply (not_le_of_gt hk)
      rw [← hs]
      exact (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
        Nat.le_pred_of_lt (h j))).trans_eq (by simp)
    obtain ⟨j,hj⟩ := hlarge
    rw [boxMon_zero_of_large r _ (j,k) hj, map_zero]
  · rfl

private theorem wordAt_partialSum {m d : ℕ} (e : Fin d → Fin m) (a : Fin d → Weight m) :
    wordAt (blockWeight a) e (Fin.partialSum a) =
      if a = (fun j => Pi.single (e j) 1) then 1 else 0 := by
  have h (i : Fin d) : Fin.partialSum a i.succ = Fin.partialSum a i.castSucc +
      Pi.single (e i) 1 ↔ a i = Pi.single (e i) 1 := by
    rw [Fin.partialSum_succ, add_left_cancel_iff]
  simp only [wordAt, Fin.partialSum_zero, blockWeight, partialSum_last_eq, true_and, h, funext_iff]

private noncomputable def boxFromCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (f : (ι → ℕ) → ZMod 2) : BoxAlg ι s →ₗ[ZMod 2] ZMod 2 :=
  (boxBasis s).constr (ZMod 2) (fun b : ι → Fin (2 ^ s) => f (fun i => (b i).val))

private theorem boxFromCoeff_mon {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (f : (ι → ℕ) → ZMod 2) (a : ι → ℕ)
    (h : ∀ i, 2 ^ s ≤ a i → f a = 0) :
    boxFromCoeff s f (boxMon s a) = f a := by
  by_cases hlt : ∀ i, a i < 2 ^ s
  · let b (i : ι) : Fin (2 ^ s) := ⟨a i, hlt i⟩
    have he : boxBasis s b = boxMon s a := boxBasis_apply s b
    rw [← he, boxFromCoeff, Module.Basis.constr_basis]
  · obtain ⟨i, hi⟩ := not_forall.mp hlt
    rw [boxMon_zero_of_large s a i (Nat.le_of_not_gt hi), map_zero, h i (Nat.le_of_not_gt hi)]

private noncomputable def boxParity {m d : ℕ} (s : ℕ) (e : Fin d → Fin m) :
    BoxAlg (Fin d × Fin m) s →ₗ[ZMod 2] ZMod 2 :=
  boxFromCoeff s (fun a => if a = flat (fun j => Pi.single (e j) 1) then 1 else 0)

private theorem boxParity_mon {m d s : ℕ} (hs : 1 < 2 ^ s) (e : Fin d → Fin m)
    (a : (Fin d × Fin m) → ℕ) :
    boxParity s e (boxMon s a) = if a = flat (fun j => Pi.single (e j) 1) then 1 else 0 := by
  apply boxFromCoeff_mon
  intro i hi
  rw [if_neg]
  intro h
  rw [h] at hi
  rcases i with ⟨j,k⟩
  by_cases hk : k = e j
  · subst k
    simp [flat] at hi
    omega
  · simp [flat, Pi.single_eq_of_ne hk, Nat.not_le_of_gt (lt_trans Nat.zero_lt_one hs)] at hi

private theorem boxParity_single {m d s : ℕ} (hs : 1 < 2 ^ s) (e : Fin d → Fin m)
    (a : BoxVec (Fin d × Fin m) s) :
    boxParity s e (AddMonoidAlgebra.single a 1) = ∏ j, ((a (j,e j)).val : ZMod 2) := by
  let b (j : Fin d × Fin m) : Fin (2 ^ s) :=
    ⟨flat (fun j => Pi.single (e j) 1) j, by
      rcases j with ⟨i,k⟩
      by_cases h : k = e i
      · simp [flat, h, hs]
      · simp [flat, Pi.single_eq_of_ne h, lt_trans Nat.zero_lt_one hs]⟩
  rw [box_expand, map_sum]
  simp_rw [map_smul, boxParity_mon hs]
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl, smul_eq_mul, mul_one, boxCoeff, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.prod_eq_single (e j)]
    · simp [b, flat]
    · intro k _ h
      simp [b, flat, Pi.single_eq_of_ne h]
    · simp
  · intro t _ ht
    refine smul_eq_zero_of_right _ (if_neg fun h => ht ?_)
    funext j
    exact Fin.ext (congrFun h j)
  · simp

private def boxCastVec {ι : Type*} {r s : ℕ} (hrs : r ≤ s) : BoxVec ι s →+ BoxVec ι r where
  toFun a i := ZMod.castHom (pow_dvd_pow _ hrs) _ (a i)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; exact map_add (ZMod.castHom (pow_dvd_pow _ hrs) _) _ _

private def boxReduce {m r s : ℕ} (hrs : r ≤ s) : BoxGroup m s →* BoxGroup m r :=
  (boxCastVec hrs).toMultiplicative

private theorem boxCast_mon {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ} (hrs : r ≤ s)
    (a : ι → ℕ) :
    AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (boxCastVec hrs) (boxMon s a) = boxMon r a := by
  simp only [boxMon, map_prod, map_pow, boxGen, map_add, map_one,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  have he (i : ι) : boxCastVec hrs (Pi.single i 1) = Pi.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst j
      change ZMod.castHom (pow_dvd_pow 2 hrs) (ZMod (2 ^ r))
        ((Pi.single i (1 : ZMod (2 ^ s)) : BoxVec ι s) i) =
        (Pi.single i (1 : ZMod (2 ^ r)) : BoxVec ι r) i
      simp only [Pi.single_eq_same, map_one]
    · simp [boxCastVec, Pi.single_eq_of_ne hj]
  simp_rw [he]

private theorem barOf_boxReduce {m r s d : ℕ} (hrs : r ≤ s) (f : Cochain (BoxGroup m r) d)
    (a : (Fin d × Fin m) → ℕ) :
    barOf (pullCochain (boxReduce hrs) continuous_of_discreteTopology d f) (boxMon s a) =
      barOf f (boxMon r a) := by
  rw [barOf, ← boxCast_mon hrs a, barOf, ← boxLin_map _ _ _]
  have hfun : (fun a => (pullCochain (boxReduce hrs) continuous_of_discreteTopology d f).val
      (boxVertices a)) = (fun a => f.val (boxVertices a)) ∘ boxCastVec hrs := by
    funext a
    apply congrArg f.val
    funext j
    change Multiplicative.ofAdd (boxCastVec hrs (Fin.partialSum (fun i k => a (i,k)) j)) = _
    apply congrArg Multiplicative.ofAdd
    induction j using Fin.inductionOn with
    | zero => simp
    | succ j ih =>
      rw [Fin.partialSum_succ, map_add, ih, Fin.partialSum_succ]
      rfl
  rw [hfun]

set_option maxHeartbeats 1700000 in
private theorem finite_box_spans {m r d : ℕ} (f : Cochain (BoxGroup m r) (d + 1))
    (hf : differential (BoxGroup m r) (d + 1) f = 0) :
    ∃ s : ℕ, ∃ hrs : r ≤ s, 1 < 2 ^ s ∧
      ∃ b : Cochain (BoxGroup m s) d, ∃ c : (Fin (d + 1) ↪o Fin m) → ZMod 2,
        pullCochain (boxReduce hrs) continuous_of_discreteTopology (d + 1) f =
          differential (BoxGroup m s) d b + ∑ e : Fin (d + 1) ↪o Fin m, c e • barTo (boxParity s (fun j => e j)) := by
  classical
  let M := (d + 1) * (2 ^ r - 1)
  let s := max r (M + 1)
  have hrs : r ≤ s := le_max_left _ _
  have hM : M < 2 ^ s := (Nat.lt_succ_self M).trans_le
    ((le_max_right r (M + 1)).trans ((Nat.lt_two_pow_self (n := s))).le)
  have hs : 1 < 2 ^ s := (Nat.succ_le_succ (Nat.zero_le M)).trans_lt
    ((le_max_right r (M + 1)).trans_lt ((Nat.lt_two_pow_self (n := s))))
  have hwf (w : Weight m) :
      ∃ b : WFun m d, EndSupport w b ∧ ∃ c : (Fin (d + 1) ↪o Fin m) → ZMod 2,
        (∀ e, w ≠ wordWeight (fun j => e j) → c e = 0) ∧
        (∀ k, M < w k → b = 0) ∧
        ∀ x, BoxChain w x → relOf w (barOf f) x = wδ b x + ∑ e : Fin (d + 1) ↪o Fin m, c e * wordAt w (fun j => e j) x := by
    by_cases hw : ∃ k, M < w k
    · obtain ⟨k,hk⟩ := hw
      exact ⟨0, fun _ _ _ => rfl, 0, fun _ _ => rfl, fun _ _ => rfl,
        fun x hx => by simp [wδ, mon_zero_bound k hk x hx]⟩
    · obtain ⟨b,hb,c,hc,h⟩ := relative_word_sum w _ (relOf_support w _) (fun x hx => by
        rw [← relOf_differential w f x hx, hf, barOf_zero]
        simp [relOf])
      exact ⟨b,hb,c,hc,fun k hk => (hw ⟨k,hk⟩).elim,h⟩
  choose B hB C hC hBound hRep using hwf
  let L (a : Fin d × Fin m → ℕ) : ZMod 2 :=
    let a' (j : Fin d) (k : Fin m) := a (j,k)
    B (blockWeight a') (Fin.partialSum a')
  let b := barTo (boxFromCoeff s L)
  have hL (a : Fin d × Fin m → ℕ) (i : Fin d × Fin m) (hi : 2 ^ s ≤ a i) : L a = 0 := by
    have ha : a i ≤ blockWeight (fun j k => a (j,k)) i.2 := by
      simp only [blockWeight, Finset.sum_apply]
      rcases i with ⟨j,k⟩
      exact Finset.single_le_sum (f := fun l : Fin d => a (l,k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp [L, hBound _ i.2 (hM.trans_le (hi.trans ha))]
  have hrel (w : Weight m) (x : Fin (d + 1) → Weight m) (hx : BoxChain w x) :
      relOf w (barOf b) x = B w x := by
    by_cases he : x 0 = 0 ∧ x (Fin.last d) = w
    · have hpa : Fin.partialSum (matDiff x) = x := by
        funext i
        simpa [he.1] using partialSum_matDiff hx.1 i
      have hwa : blockWeight (matDiff x) = w := by
        rw [blockWeight, ← partialSum_last_eq, hpa, he.2]
      rw [relOf, if_pos he, barOf_to, boxFromCoeff_mon _ _ _ (hL _)]
      simp only [L, flat, hpa, hwa]
    · rw [relOf, if_neg he]
      exact (hB w x hx (by tauto)).symm
  refine ⟨s, hrs, hs, b, fun e => C (wordWeight (fun j => e j)) e, ?_⟩
  apply barOf_inj
  apply (boxBasis s).ext
  intro v
  rw [boxBasis_apply, barOf_add, barOf_sum, LinearMap.add_apply, LinearMap.sum_apply,
    barOf_boxReduce]
  let a (j : Fin (d + 1)) (k : Fin m) := (v (j,k)).val
  let w := blockWeight a
  let x := Fin.partialSum a
  have hx : BoxChain w x := boxChain_partialSum a
  change barOf f (boxMon r (flat a)) = barOf (differential (BoxGroup m s) d b)
    (boxMon s (flat a)) + ∑ e : Fin (d + 1) ↪o Fin m,
      barOf (C (wordWeight (fun j => e j)) e • barTo (boxParity s (fun j => e j))) (boxMon s (flat a))
  rw [← relOf_partialSum (barOf f) a, ← relOf_partialSum (barOf (differential _ _ b)) a,
    relOf_differential w b x hx, hRep w x hx, wδ_eq_on_box (hrel w) x hx]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [barOf_smul, LinearMap.smul_apply, smul_eq_mul, barOf_to, boxParity_mon hs,
    wordAt_partialSum]
  by_cases he : a = fun j => Pi.single (e j) 1
  · have hw : w = wordWeight (fun j => e j) := by rw [show w = blockWeight a from rfl, he]; rfl
    simp [he, hw]
  · have hn : flat a ≠ flat (fun j => Pi.single (e j) 1) :=
      fun h => he (funext fun j => funext fun k => congrFun h (j,k))
    simp [he, hn]

private theorem boxReduce_adicBox {m r s : ℕ} (hrs : r ≤ s) (x : AdicProduct) :
    boxReduce hrs (adicBox m s x) = adicBox m r x := by
  apply congrArg Multiplicative.ofAdd
  funext i
  exact PadicInt.cast_toZModPow r s hrs (x.toAdd i)

private theorem pull_boxReduce {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (q : G →* AdicProduct) (hq : Continuous q)
    {m r s : ℕ} (hrs : r ≤ s) (d : ℕ) (f : Cochain (BoxGroup m r) d) :
    pullCochain q hq d (pullCochain (adicBox m r) (adicBox_continuous m r) d f) =
      pullCochain ((adicBox m s).comp q) ((adicBox_continuous m s).comp hq) d
        (pullCochain (boxReduce hrs) continuous_of_discreteTopology d f) := by
  apply Subtype.ext
  ext x
  change f.val (fun i => adicBox m r (q (x i))) =
    f.val (fun i => boxReduce hrs (adicBox m s (q (x i))))
  simp only [boxReduce_adicBox hrs]

private def boxSymbolEmbed {d m : ℕ} (e : Fin d ↪o Fin m) : Fin d ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i => (e i).val) e.strictMono

private def boxSymbolIndex {d m : ℕ} (e : Fin d ↪o Fin m) : {s : Finset ℕ // s.card = d} :=
  ⟨Finset.univ.map (boxSymbolEmbed e).toEmbedding, by simp⟩

private theorem boxSymbolIndex_apply {d m : ℕ} (e : Fin d ↪o Fin m) (i : Fin d) :
    (boxSymbolIndex e).val.orderEmbOfFin (boxSymbolIndex e).property i = (e i).val := by
  have he : boxSymbolEmbed e = (boxSymbolIndex e).val.orderEmbOfFin (boxSymbolIndex e).property :=
    Finset.orderEmbOfFin_unique' _ (fun j => Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  exact congrArg (fun f : Fin d ↪o ℕ => f i) he.symm

private theorem pull_barTo_boxParity_apply {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {m s d : ℕ} (hs : 1 < 2 ^ s)
    (P : G →* BoxGroup m s) (hP : Continuous P) (e : Fin d → Fin m)
    (x : Fin (d + 1) → G) :
    (pullCochain P hP d (barTo (boxParity s e))).val x =
      ∏ i, (((P ((x i.castSucc)⁻¹ * x i.succ)).toAdd (e i)).val : ZMod 2) := by
  change boxParity s e (AddMonoidAlgebra.single (boxDelta (fun i => P (x i))) 1) = _
  rw [boxParity_single hs]
  apply Finset.prod_congr rfl
  intro i _
  simp only [boxDelta, map_mul, map_inv]

private theorem adicBox_kummer (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] {m s : ℕ} (hs : 1 ≤ s)
    (i : Fin m) (g : absoluteGalois (unionField k)) :
    (((adicBox m s (radicalAdicHom k g)).toAdd i).val : ZMod 2) =
      kummerCharacter (unionField k) (variableInUnion k i.val) g := by
  let a := radicalAdicCoord k i.val g
  change ((PadicInt.toZModPow s a).val : ZMod 2) = _
  calc
    _ = (PadicInt.toZModPow s a).cast := (ZMod.cast_eq_val _).symm
    _ = PadicInt.toZModPow 1 a := PadicInt.cast_toZModPow 1 s hs a
    _ = _ := radicalAdicCoord_mod_two k i.val g

private theorem pull_boxParity_symbol (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] {m s d : ℕ} (hs : 1 < 2 ^ s)
    (e : Fin d ↪o Fin m) :
    pullCochain ((adicBox m s).comp (radicalAdicHom k))
      ((adicBox_continuous m s).comp (radicalAdicHom_continuous k)) d
      (barTo (boxParity s (fun i => e i))) =
      symbolCochain (unionField k) d (fun i => variableInUnion k
        ((boxSymbolIndex e).val.orderEmbOfFin (boxSymbolIndex e).property i)) := by
  have hs' : 1 ≤ s := by
    by_contra! h
    have hs0 : s = 0 := by omega
    simp [hs0] at hs
  apply Subtype.ext
  ext x
  rw [pull_barTo_boxParity_apply hs]
  change (∏ i, (((adicBox m s (radicalAdicHom k ((x i.castSucc)⁻¹ * x i.succ))).toAdd
    (e i)).val : ZMod 2)) = ∏ i, kummerCharacter (unionField k)
    (variableInUnion k ((boxSymbolIndex e).val.orderEmbOfFin (boxSymbolIndex e).property i))
    ((x i.castSucc)⁻¹ * x i.succ)
  simp only [adicBox_kummer k hs', boxSymbolIndex_apply]

private theorem cohomology_neg_of_add {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) (f g : Cochain G (n + 1)) (a b : Cochain G n)
    (z w : cohomology G n)
    (hz : (LinearMap.range (differential G n)).mkQ f = z.val)
    (hw : (LinearMap.range (differential G n)).mkQ g = w.val)
    (h : f + (differential G n a + g) = differential G n b) : z = -w := by
  let D := differential G n
  let Q := (LinearMap.range D).mkQ
  have hQ (y : Cochain G n) : Q (D y) = 0 := by
    change (D y) ∈ LinearMap.ker (LinearMap.range D).mkQ
    rw [Submodule.ker_mkQ]
    exact ⟨y, rfl⟩
  have he : z.val + w.val = 0 := calc
    _ = Q f + Q g := congrArg₂ (· + ·) hz.symm hw.symm
    _ = Q f + (Q (D a) + Q g) := by rw [hQ a, zero_add]
    _ = Q (f + (D a + g)) := by rw [map_add, map_add]
    _ = 0 := (congrArg Q h).trans (hQ b)
  exact Subtype.ext (eq_neg_of_add_eq_zero_left he)

private theorem span_symbols_of_cochain {k : Type u} [Field k] [NeZero (2 : unionField k)]
    {m n : ℕ} (z : cohomology (absoluteGalois (unionField k)) n)
    (f : Cochain (absoluteGalois (unionField k)) (n + 1))
    (hf : (LinearMap.range (differential (absoluteGalois (unionField k)) n)).mkQ f = z.val)
    (a b : Cochain (absoluteGalois (unionField k)) n)
    (c : (Fin (n + 1) ↪o Fin m) → ZMod 2)
    (h : f + (differential (absoluteGalois (unionField k)) n a +
      ∑ e, c e • symbolCochain (unionField k) (n + 1) (fun i => variableInUnion k
        ((boxSymbolIndex e).val.orderEmbOfFin (boxSymbolIndex e).property i))) =
      differential (absoluteGalois (unionField k)) n b) :
    z ∈ Submodule.span (ZMod 2) (Set.range
      (fun (I : {s : Finset ℕ // s.card = n + 1}) =>
        symbolClass n (fun i => variableInUnion k (I.val.orderEmbOfFin I.property i)))) := by
  let G := absoluteGalois (unionField k)
  let Q := (LinearMap.range (differential G n)).mkQ
  let v (I : {s : Finset ℕ // s.card = n + 1}) : cohomology G n :=
    symbolClass n (fun i => variableInUnion k (I.val.orderEmbOfFin I.property i))
  let S : cohomology G n := ∑ e, c e • v (boxSymbolIndex e)
  have hS : S.val = Q (∑ e, c e • symbolCochain (unionField k) (n + 1)
      (fun i => variableInUnion k ((boxSymbolIndex e).val.orderEmbOfFin (boxSymbolIndex e).property i))) := by
    change (cohomology G n).subtype S = _
    simp only [S, map_sum, map_smul]
    rfl
  have hz : z = -S := cohomology_neg_of_add (G := G) n f _ a b z S hf hS.symm h
  rw [hz]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨boxSymbolIndex e, rfl⟩

private theorem pull_adic_decomposition {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (q : G →* AdicProduct) (hq : Continuous q)
    (n : ℕ) (f : Cochain AdicProduct (n + 1))
    (hf : differential AdicProduct (n + 1) f = 0) :
    ∃ m s : ℕ, 1 < 2 ^ s ∧
      ∃ a : Cochain G n, ∃ c : (Fin (n + 1) ↪o Fin m) → ZMod 2,
        pullCochain q hq (n + 1) f =
          differential G n a +
            ∑ e, c e • pullCochain ((adicBox m s).comp q) ((adicBox_continuous m s).comp hq)
              (n + 1) (barTo (boxParity s (fun j => e j))) := by
  obtain ⟨m, fB, hfB, hfB'⟩ := adicBox_cochain_descent (n + 1) f hf
  obtain ⟨s, hrs, hs, bB, c, hc⟩ := finite_box_spans fB hfB
  let P := (adicBox m s).comp q
  have hP : Continuous P := (adicBox_continuous m s).comp hq
  refine ⟨m, s, hs, pullCochain P hP n bB, c, ?_⟩
  rw [← hfB', pull_boxReduce q hq hrs, hc]
  simp only [map_add, pullCochain_differential, map_sum, map_smul, P]

private theorem union_cocycle_decomposition (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (n : ℕ)
    (f : Cochain (absoluteGalois (unionField k)) (n + 1))
    (hf : differential (absoluteGalois (unionField k)) (n + 1) f = 0) :
    ∃ (m : ℕ) (a b : Cochain (absoluteGalois (unionField k)) n)
      (c : (Fin (n + 1) ↪o Fin m) → ZMod 2),
      f + (differential (absoluteGalois (unionField k)) n a +
        ∑ e, c e • symbolCochain (unionField k) (n + 1) (fun i => variableInUnion k
          ((boxSymbolIndex e).val.orderEmbOfFin (boxSymbolIndex e).property i))) =
        differential (absoluteGalois (unionField k)) n b := by
  obtain ⟨f', hf', b, hb⟩ := adic_cocycle_inflation (radicalAdicHom k)
    (radicalAdicHom_continuous k) (radicalAdicHom_surjective k)
    (fun u hu hs => radicalAdicHom_odd_kernel k u hu hs) n f hf
  obtain ⟨m, s, hs, a, c, ha⟩ := pull_adic_decomposition (radicalAdicHom k)
    (radicalAdicHom_continuous k) n f' hf'
  refine ⟨m, a, b, c, ?_⟩
  simp only [pull_boxParity_symbol k hs] at ha
  exact (congrArg (fun x => f + x) ha).symm.trans hb

private theorem cohomology_induction_on_rep {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) {P : cohomology G n → Prop}
    (z : cohomology G n)
    (h : ∀ (f : Cochain G (n + 1)), differential G (n + 1) f = 0 →
      (LinearMap.range (differential G n)).mkQ f = z.val → P z) : P z := by
  obtain ⟨f, hf, hz⟩ := z.property
  exact h f hf hz

private theorem span_symbols_of_representative (k : Type u) [K : Field k] [AC : IsAlgClosed k]
    [NZk : NeZero (2 : k)] [NZF : NeZero (2 : unionField k)] (n : ℕ)
    (z : cohomology (absoluteGalois (unionField k)) n)
    (f : Cochain (absoluteGalois (unionField k)) (n + 1))
    (hf : differential (absoluteGalois (unionField k)) (n + 1) f = 0)
    (hz : (LinearMap.range (differential (absoluteGalois (unionField k)) n)).mkQ f = z.val) :
    z ∈ Submodule.span (ZMod 2) (Set.range (fun (I : {s : Finset ℕ // s.card = n + 1}) =>
      symbolClass n (fun i => variableInUnion k (I.val.orderEmbOfFin I.property i)))) := by
  have hd := @union_cocycle_decomposition k K AC NZk NZF n f hf
  rcases hd with ⟨m, a, b, c, h⟩
  exact span_symbols_of_cochain (k := k) (m := m) (n := n) z f hz a b c h

private theorem union_symbols_span (k : Type u) [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] [NeZero (2 : unionField k)] (n : ℕ) :
    ⊤ ≤ Submodule.span (ZMod 2) (Set.range (fun (I : {s : Finset ℕ // s.card = n + 1}) =>
      symbolClass n (fun i => variableInUnion k (I.val.orderEmbOfFin I.property i)))) := by
  intro z _
  exact cohomology_induction_on_rep (G := absoluteGalois (unionField k)) n z
    (span_symbols_of_representative k n z)

end FiniteBox

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_478234.main := by
  intro k _ _ _ n
  let F := unionField k
  letI : NeZero (2 : F) := ⟨by
    let f := DirectLimit.Ring.of (stage k) (inclusion k) 0
    change (2 : unionField k) ≠ 0
    rw [← map_ofNat f 2]
    exact (map_ne_zero f).2 (NeZero.ne (2 : k))⟩
  let IType := {s : Finset ℕ // s.card = n + 1}
  let v : IType → cohomology (absoluteGalois F) n := fun I =>
    symbolClass n (fun i => variableInUnion k (I.val.orderEmbOfFin I.property i))
  obtain ⟨hli, hsp⟩ : LinearIndependent (ZMod 2) v ∧
      ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    cases n with
    | zero => exact firstSymbol_basis k
    | succ n =>
      refine ⟨union_symbols_independent k (n + 1), ?_⟩
      exact union_symbols_span k (n + 1)
  refine ⟨Module.Basis.mk hli hsp, ?_⟩
  intro I
  rw [Module.Basis.mk_apply]
  rfl
