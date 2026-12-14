import OMAStatements.S_mo_293131
import Mathlib

-- Problem: mo-293131
-- Upstream: https://mathoverflow.net/questions/293131
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_293131

open OMA.S_mo_293131

noncomputable def piece (a : LineBundleAtlas) (k : ℤ) :
    GlobalSection a k →+ RegularFunctionOnZ a where
  toFun s := ⟨fun i => AddMonoidAlgebra.single (-k) (s.1 i), by
    intro i j d
    change _ * a.resL i j ((AddMonoidAlgebra.single (-k) (s.1 i)).coeff d) =
      a.resR i j ((AddMonoidAlgebra.single (-k) (s.1 j)).coeff d)
    by_cases hd : -k = d
    · subst d
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      rw [s.2 i j, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      simp
    · simp only [map_zero, mul_zero, if_neg hd, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    exact AddMonoidAlgebra.single_zero _
  map_add' s t := by
    apply Subtype.ext
    funext i
    exact AddMonoidAlgebra.single_add _ _ _

noncomputable def assemble (a : LineBundleAtlas) : SectionRing a →+* RegularFunctionOnZ a :=
  DirectSum.toSemiring (piece a)
    (by
      apply Subtype.ext
      funext i
      rfl)
    (by
      intro k m s t
      apply Subtype.ext
      funext i
      change AddMonoidAlgebra.single (-(k + m)) (s.1 i * t.1 i) =
        AddMonoidAlgebra.single (-k) (s.1 i) * AddMonoidAlgebra.single (-m) (t.1 i)
      rw [AddMonoidAlgebra.single_mul_single, neg_add])

theorem assemble_coeff (a : LineBundleAtlas) (s : SectionRing a) (d : ℤ) (i : a.ι) :
    ((assemble a s).1 i).coeff d = (s (-d)).1 i := by
  classical
  induction s using DirectSum.induction_on with
  | zero => simp
  | of k x =>
    rw [assemble, DirectSum.toSemiring_of]
    change (AddMonoidAlgebra.single (-k) (x.1 i)).coeff d =
      (DirectSum.of (fun k => GlobalSection a k) k x (-d)).1 i
    by_cases h : -k = d
    · subst d
      rw [neg_neg, DirectSum.of_eq_same, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega : -d ≠ k)]
      simp only [if_neg h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rfl
  | add x y hx hy =>
    rw [map_add]
    change ((assemble a x).1 i + (assemble a y).1 i).coeff d = _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
    rfl

noncomputable def component (a : LineBundleAtlas) (f : RegularFunctionOnZ a) (k : ℤ) :
    GlobalSection a k :=
  ⟨fun i => (f.1 i).coeff (-k), by
    intro i j
    have h := f.2 i j (-k)
    change _ * _ = _ at h
    change a.resL i j ((f.1 i).coeff (-k)) = _ * a.resR i j ((f.1 j).coeff (-k))
    rw [← h, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    simp⟩

theorem assemble_bijective (a : LineBundleAtlas) : Function.Bijective (assemble a) := by
  classical
  constructor
  · intro s t h
    ext k i
    have hs := assemble_coeff a s (-k) i
    have ht := assemble_coeff a t (-k) i
    rw [h] at hs
    rw [neg_neg] at hs ht
    exact hs.symm.trans ht
  · intro f
    let S : Finset ℤ := Finset.univ.biUnion fun i : a.ι => ((f.1 i).coeff.support).image Neg.neg
    let s : SectionRing a := DirectSum.mk _ S fun k => component a f k
    refine ⟨s, Subtype.ext (funext fun i => LaurentPolynomial.ext fun d => ?_)⟩
    rw [assemble_coeff]
    by_cases h : -d ∈ S
    · rw [show s (-d) = component a f (-d) from DirectSum.mk_apply_of_mem h]
      simp [component]
    · rw [show s (-d) = 0 from DirectSum.mk_apply_of_notMem h]
      change 0 = (f.1 i).coeff d
      symm
      apply Finsupp.notMem_support_iff.mp
      intro hd
      apply h
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩

noncomputable def decompose (a : LineBundleAtlas) : RegularFunctionOnZ a ≃+* SectionRing a :=
  (RingEquiv.ofBijective (assemble a) (assemble_bijective a)).symm

theorem decompose_coeff (a : LineBundleAtlas) (f : RegularFunctionOnZ a) (d : ℤ) (i : a.ι) :
    ((decompose a f) (-d)).1 i = (f.1 i).coeff d := by
  have h := assemble_coeff a (decompose a f) d i
  rw [show assemble a (decompose a f) = f from
    (RingEquiv.ofBijective (assemble a) (assemble_bijective a)).apply_symm_apply f] at h
  exact h.symm

theorem decompose_homogeneous (a : LineBundleAtlas) (d : ℤ) (f : RegularFunctionOnZ a) :
    IsHomogeneousOnZ a d f ↔ ∃ s : GlobalSection a (-d),
      decompose a f = DirectSum.of (fun k => GlobalSection a k) (-d) s := by
  constructor
  · intro h
    refine ⟨decompose a f (-d), ?_⟩
    ext k i
    by_cases hk : k = -d
    · subst k
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hk]
      have H := decompose_coeff a f (-k) i
      rw [neg_neg] at H
      rw [H, h i (-k) (by omega)]
      rfl
  · rintro ⟨s, hs⟩ i m hm
    rw [← decompose_coeff, hs, DirectSum.of_eq_of_ne _ _ _ (by omega : -m ≠ -d)]
    rfl

end OMA.Aux_mo_293131

namespace OMA.Aux_mo_293131

open OMA.S_mo_293131 Polynomial LaurentPolynomial

theorem eval_shift_monomial {R : Type} [CommRing R] (k e : ℤ) (n : ℕ) (r : R) :
    T k * aeval (T (R := R) e) (Polynomial.monomial n r) =
      AddMonoidAlgebra.single (k + (n : ℤ) * e) r := by
  rw [Polynomial.aeval_monomial, ← LaurentPolynomial.C_eq_algebraMap, T_pow,
    mul_left_comm, ← T_add, ← LaurentPolynomial.single_eq_C_mul_T]

theorem shift_coeff {R : Type} [CommRing R] (k e d : ℤ) (he : e = 1 ∨ e = -1)
    (p : Polynomial R) :
    (T k * aeval (T (R := R) e) p).coeff d =
      if 0 ≤ (d - k) * e then p.coeff ((d - k) * e).toNat else 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add]
    split <;> simp
  | monomial n r =>
    rw [eval_shift_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Polynomial.coeff_monomial]
    rcases he with rfl | rfl
    · simp only [mul_one]
      by_cases h : k + (n : ℤ) = d
      · have h₀ : 0 ≤ d - k := by omega
        have hn : n = (d - k).toNat := by omega
        rw [if_pos h, if_pos h₀, if_pos hn]
      · rw [if_neg h]
        split
        · rw [if_neg (by omega)]
        · rfl
    · simp only [mul_neg, mul_one]
      by_cases h : k + -(n : ℤ) = d
      · have h₀ : 0 ≤ -(d - k) := by omega
        have hn : n = (-(d - k)).toNat := by omega
        rw [if_pos h, if_pos h₀, if_pos hn]
      · rw [if_neg h]
        split
        · rw [if_neg (by omega)]
        · rfl

theorem shift_injective {R : Type} [CommRing R] (k e : ℤ) (he : e = 1 ∨ e = -1) :
    Function.Injective (fun p : Polynomial R => T k * aeval (T (R := R) e) p) := by
  intro p q h
  apply Polynomial.ext
  intro n
  have H := congrArg (fun f : LaurentPolynomial R => f.coeff (k + (n : ℤ) * e)) h
  rw [shift_coeff k e _ he, shift_coeff k e _ he] at H
  rcases he with rfl | rfl
  · simpa using H
  · simpa using H

theorem zpow_T_unit {R : Type} [CommRing R] (u : (LaurentPolynomial R)ˣ) (e : ℤ)
    (hu : (u : LaurentPolynomial R) = T e) (n : ℤ) :
    ((u ^ n : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = T (n * e) := by
  have hInv : ((u⁻¹ : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = T (-e) := by
    calc
      _ = (↑u⁻¹ : LaurentPolynomial R) * (T e * T (-e)) := by rw [← T_add]; simp
      _ = T (-e) := by rw [← hu, ← mul_assoc, ← Units.val_mul]; simp
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu, T_pow]
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hInv, T_pow]
    congr 1
    push_cast
    ring

theorem p1_relation {R : Type} [CommRing R] {k : ℤ}
    (s : GlobalSection (p1TautologicalAtlas R) k) :
    T (R := R) 0 * aeval (T (R := R) 1) (s.1 false) =
      T (-k) * aeval (T (R := R) (-1)) (s.1 true) := by
  have h := s.2 false true
  change aeval (T (R := R) 1) (s.1 false) = _ * aeval (T (R := R) (-1)) (s.1 true) at h
  erw [zpow_T_unit _ (-1) rfl, mul_neg_one] at h
  simpa only [T_zero, one_mul] using h

theorem p1_coeff_bound {R : Type} [CommRing R] {k : ℤ}
    (s : GlobalSection (p1TautologicalAtlas R) k) (n : ℕ) (hn : -k < (n : ℤ)) :
    (s.1 false).coeff n = 0 := by
  have H := congrArg (fun f : LaurentPolynomial R => f.coeff (n : ℤ)) (p1_relation s)
  erw [shift_coeff _ _ _ (Or.inl rfl), shift_coeff _ _ _ (Or.inr rfl)] at H
  have hp : 0 ≤ ((n : ℤ) - 0) * 1 := by simp
  have hq : ¬ 0 ≤ ((n : ℤ) - -k) * -1 := by simp; omega
  rw [if_pos hp, if_neg hq] at H
  simpa using H

theorem p1_section_ext {R : Type} [CommRing R] {k : ℤ}
    {s t : GlobalSection (p1TautologicalAtlas R) k}
    (h : s.1 false = t.1 false) : s = t := by
  have a := p1_relation s
  have b := p1_relation t
  rw [h] at a
  have H := shift_injective (-k) (-1) (Or.inr rfl) (a.symm.trans b)
  apply Subtype.ext
  funext i
  cases i
  · exact h
  · exact H

theorem p1_positive {R : Type} [CommRing R] (k : ℤ) (hk : 0 < k)
    (s : GlobalSection (p1TautologicalAtlas R) k) : s = 0 := by
  apply p1_section_ext
  apply Polynomial.ext
  intro n
  exact p1_coeff_bound s n (by omega)

end OMA.Aux_mo_293131

namespace OMA.Aux_mo_293131

open OMA.S_mo_293131 Polynomial LaurentPolynomial

noncomputable def p1MonoSection {R : Type} [CommRing R] (a b : ℕ) (r : R) :
    GlobalSection (p1TautologicalAtlas R) (-(a + b : ℤ)) :=
  ⟨fun i => Polynomial.monomial (if (show Bool from i) then a else b) r, by
    intro i j
    cases i <;> cases j
    · change Polynomial.monomial b r = ((1 : (Polynomial R)ˣ) ^ (-(a+b : ℤ)) : (Polynomial R)ˣ).val * Polynomial.monomial b r
      rw [one_zpow, Units.val_one, one_mul]
    · change aeval (T (R := R) 1) (Polynomial.monomial b r) =
        _ * aeval (T (R := R) (-1)) (Polynomial.monomial a r)
      erw [zpow_T_unit _ (-1) rfl]
      rw [← one_mul (aeval (T (R := R) 1) (Polynomial.monomial b r)), ← T_zero,
        eval_shift_monomial, eval_shift_monomial]
      congr 1
      ring
    · change aeval (T (R := R) (-1)) (Polynomial.monomial a r) =
        _ * aeval (T (R := R) 1) (Polynomial.monomial b r)
      erw [zpow_T_unit _ 1 rfl]
      rw [← one_mul (aeval (T (R := R) (-1)) (Polynomial.monomial a r)), ← T_zero,
        eval_shift_monomial, eval_shift_monomial]
      congr 1
      ring
    · change Polynomial.monomial a r = ((1 : (Polynomial R)ˣ) ^ (-(a+b : ℤ)) : (Polynomial R)ˣ).val * Polynomial.monomial a r
      rw [one_zpow, Units.val_one, one_mul]⟩

noncomputable def monoReg {R : Type} [CommRing R] (a b : ℕ) (r : R) :
    RegularFunctionOnZ (p1TautologicalAtlas R) :=
  piece _ _ (p1MonoSection a b r)

theorem monoReg_apply {R : Type} [CommRing R] (a b : ℕ) (r : R) (i : Bool) :
    (monoReg a b r).1 i =
      AddMonoidAlgebra.single (a + b : ℤ) (Polynomial.monomial (if i then a else b) r) := by
  change @AddMonoidAlgebra.single (Polynomial R) ℤ _ (- -(a + b : ℤ)) _ = _
  rw [neg_neg]
  rfl

theorem monoReg_mul {R : Type} [CommRing R] (a b c d : ℕ) (r s : R) :
    monoReg a b r * monoReg c d s = monoReg (a + c) (b + d) (r * s) := by
  apply Subtype.ext
  funext i
  change (monoReg a b r).1 i * (monoReg c d s).1 i = (monoReg (a+c) (b+d) (r*s)).1 i
  erw [monoReg_apply, monoReg_apply, monoReg_apply, AddMonoidAlgebra.single_mul_single,
    Polynomial.monomial_mul_monomial]
  congr 1
  · push_cast
    ring
  · cases i <;> rfl

theorem monoReg_one {R : Type} [CommRing R] : monoReg 0 0 (1 : R) = 1 := by
  apply Subtype.ext
  funext i
  erw [monoReg_apply]
  cases i <;> simp only [CharP.cast_eq_zero, zero_add, Bool.false_eq_true,
    ↓reduceIte, Polynomial.monomial_zero_left, map_one] <;> rfl

noncomputable def p1Constant (R : Type) [CommRing R] : R →+* RegularFunctionOnZ (p1TautologicalAtlas R) where
  toFun := monoReg 0 0
  map_one' := monoReg_one
  map_mul' r s := by simpa only [zero_add] using (monoReg_mul 0 0 0 0 r s).symm
  map_zero' := by
    apply Subtype.ext
    funext i
    change (monoReg 0 0 (0 : R)).1 i = 0
    erw [monoReg_apply, map_zero, AddMonoidAlgebra.single_zero]
    rfl
  map_add' r s := by
    apply Subtype.ext
    funext i
    change (monoReg 0 0 (r+s)).1 i = (monoReg 0 0 r).1 i + (monoReg 0 0 s).1 i
    erw [monoReg_apply, monoReg_apply, monoReg_apply, map_add, AddMonoidAlgebra.single_add]
    rfl

noncomputable def p1Powers (R : Type) [CommRing R] :
    Multiplicative (Fin 2 →₀ ℕ) →* RegularFunctionOnZ (p1TautologicalAtlas R) where
  toFun m := monoReg (m.toAdd 0) (m.toAdd 1) 1
  map_one' := monoReg_one
  map_mul' a b := by
    change monoReg (a.toAdd 0 + b.toAdd 0) (a.toAdd 1 + b.toAdd 1) (1 : R) =
      monoReg (a.toAdd 0) (a.toAdd 1) 1 * monoReg (b.toAdd 0) (b.toAdd 1) 1
    rw [monoReg_mul, mul_one]

noncomputable def p1Map (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R →+* RegularFunctionOnZ (p1TautologicalAtlas R) :=
  AddMonoidAlgebra.liftNCRingHom (p1Constant R) (p1Powers R) fun _ _ => mul_comm _ _

theorem p1Map_monomial {R : Type} [CommRing R] (m : Fin 2 →₀ ℕ) (r : R) :
    p1Map R (MvPolynomial.monomial m r) = monoReg (m 0) (m 1) r := by
  erw [← MvPolynomial.single_eq_monomial, p1Map, AddMonoidAlgebra.liftNCRingHom_single]
  change monoReg 0 0 r * monoReg (m 0) (m 1) 1 = _
  rw [monoReg_mul, zero_add, zero_add, mul_one]

end OMA.Aux_mo_293131

namespace OMA.Aux_mo_293131

open OMA.S_mo_293131 Polynomial LaurentPolynomial

noncomputable def p1Chart (R : Type) [CommRing R] :
    RegularFunctionOnZ (p1TautologicalAtlas R) →+* LaurentPolynomial (Polynomial R) where
  toFun f := f.1 false
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem p1Chart_injective (R : Type) [CommRing R] : Function.Injective (p1Chart R) := by
  intro f g h
  apply Subtype.ext
  funext i
  apply LaurentPolynomial.ext
  intro d
  have H : component (p1TautologicalAtlas R) f (-d) =
      component (p1TautologicalAtlas R) g (-d) := by
    apply p1_section_ext
    change (p1Chart R f).coeff (- -d) = (p1Chart R g).coeff (- -d)
    exact congrArg (fun f : LaurentPolynomial (Polynomial R) => f.coeff (- -d)) h
  have hh := congrArg (fun s : GlobalSection (p1TautologicalAtlas R) (-d) => s.1 i) H
  change (f.1 i).coeff (- -d) = (g.1 i).coeff (- -d) at hh
  rw [neg_neg] at hh
  exact hh

theorem chart_monoReg {R : Type} [CommRing R] (a b : ℕ) (r : R) :
    p1Chart R (monoReg a b r) = AddMonoidAlgebra.single (a + b : ℤ) (Polynomial.monomial b r) :=
  monoReg_apply a b r false

theorem chart_piece {R : Type} [CommRing R] (k : ℤ)
    (s : GlobalSection (p1TautologicalAtlas R) k) :
    p1Chart R (piece (p1TautologicalAtlas R) k s) = AddMonoidAlgebra.single (-k) (show Polynomial R from s.1 false) := rfl

theorem p1Map_coeff {R : Type} [CommRing R] (p : MvPolynomial (Fin 2) R) (m : Fin 2 →₀ ℕ) :
    ((p1Chart R (p1Map R p)).coeff (m 0 + m 1 : ℤ)).coeff (m 1) = MvPolynomial.coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial n r =>
    rw [p1Map_monomial, chart_monoReg, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      MvPolynomial.coeff_monomial]
    by_cases h : n = m
    · subst n
      rw [if_pos rfl, if_pos rfl, Polynomial.coeff_monomial, if_pos rfl]
    · rw [if_neg h]
      split
      · rename_i he
        rw [Polynomial.coeff_monomial, if_neg]
        intro h1
        apply h
        ext i
        fin_cases i
        · change n 0 = m 0; omega
        · change n 1 = m 1; exact h1
      · exact Polynomial.coeff_zero _
  | add p q hp hq =>
    rw [(p1Map R).map_add, (p1Chart R).map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add,
      hp, hq, MvPolynomial.coeff_add]

theorem p1Map_injective (R : Type) [CommRing R] : Function.Injective (p1Map R) := by
  intro p q h
  ext m
  rw [← p1Map_coeff p m, ← p1Map_coeff q m, h]

theorem p1_piece_surj {R : Type} [CommRing R] (k : ℤ)
    (s : GlobalSection (p1TautologicalAtlas R) k) :
    ∃ p, p1Map R p = piece (p1TautologicalAtlas R) k s := by
  classical
  let f : Polynomial R := s.1 false
  let E (n : ℕ) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 ((-k).toNat - n) + Finsupp.single 1 n
  refine ⟨∑ n ∈ f.support, MvPolynomial.monomial (E n) (f.coeff n), ?_⟩
  apply p1Chart_injective R
  rw [map_sum, map_sum, chart_piece]
  calc
    _ = ∑ n ∈ f.support, AddMonoidAlgebra.single (-k) (Polynomial.monomial n (f.coeff n)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [p1Map_monomial, chart_monoReg]
      have h₀ : E n 0 = (-k).toNat - n := by simp [E]
      have h₁ : E n 1 = n := by simp [E]
      have hb : (n : ℤ) ≤ -k := by
        by_contra h
        exact (Polynomial.mem_support_iff.mp hn) (p1_coeff_bound s n (by omega))
      rw [h₀, h₁]
      congr 1
      omega
    _ = AddMonoidAlgebra.single (-k) (∑ n ∈ f.support, Polynomial.monomial n (f.coeff n)) :=
      (map_sum (AddMonoidAlgebra.singleAddHom (-k)) _ _).symm
    _ = AddMonoidAlgebra.single (-k) f := by
      rw [← Polynomial.sum_def, Polynomial.sum_monomial_eq]

theorem p1Map_surjective (R : Type) [CommRing R] : Function.Surjective (p1Map R) := by
  intro f
  obtain ⟨s, rfl⟩ := (assemble_bijective (p1TautologicalAtlas R)).2 f
  induction s using DirectSum.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | of k s =>
    rw [assemble, DirectSum.toSemiring_of]
    exact p1_piece_surj k s
  | add s t hs ht =>
    obtain ⟨p, hp⟩ := hs
    obtain ⟨q, hq⟩ := ht
    exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩

end OMA.Aux_mo_293131

theorem OMA.solution : type_of% @OMA.S_mo_293131.main := by
  open OMA.Aux_mo_293131 in
  constructor
  · intro atlas
    exact ⟨decompose atlas, decompose_coeff atlas, decompose_homogeneous atlas⟩
  · intro R inst
    exact ⟨p1_positive, ⟨(RingEquiv.ofBijective (p1Map R)
      ⟨p1Map_injective R, p1Map_surjective R⟩).symm⟩⟩
