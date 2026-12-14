import OMAStatements.S_mo_515042

-- The candidate counterexample is the completion at the identity of the units of
-- the cubic algebra T^3 = T+1 modulo scalar units. The finite freeness crux is:
-- for every u : Fin 2 → MvPowerSeries (Fin 2) (PadicInt 2) with zero constant
-- coefficients, if coefficientwise reduction of u 0 is X 1 ^ 2 and of u 1 is
-- X 0 ^ 2 + X 1 ^ 2 over ZMod 2, then for every series f over PadicInt 2 there
-- exists a unique family of series a indexed by i, j : Fin 2 such that
-- f = ∑ i, ∑ j, X 0 ^ i.val * X 1 ^ j.val * (a i j).subst u.

noncomputable section
open MvPowerSeries
open OMA.S_mo_515042

namespace OMA
namespace CubicExample

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev R₂ := PadicInt 2

def prod3 {A : Type*} [CommRing A] (a b : A × A × A) : A × A × A :=
  (a.1*b.1 + a.2.1*b.2.2 + a.2.2*b.2.1,
   a.1*b.2.1 + a.2.1*b.1 + a.2.1*b.2.2 + a.2.2*b.2.1 + a.2.2*b.2.2,
   a.1*b.2.2 + a.2.2*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2)

theorem prod3_assoc {A : Type*} [CommRing A] (a b c : A × A × A) :
    prod3 (prod3 a b) c = prod3 a (prod3 b c) := by
  ext <;> simp only [prod3] <;> ring

theorem prod3_comm {A : Type*} [CommRing A] (a b : A × A × A) :
    prod3 a b = prod3 b a := by
  ext <;> simp only [prod3] <;> ring

def scale3 {A : Type*} [CommRing A] (r : A) (a : A × A × A) : A × A × A :=
  (r*a.1, r*a.2.1, r*a.2.2)

theorem prod3_scale {A : Type*} [CommRing A] (r s : A) (a b : A × A × A) :
    prod3 (scale3 r a) (scale3 s b) = scale3 (r*s) (prod3 a b) := by
  ext <;> simp only [prod3, scale3] <;> ring

def pair3 {A : Type*} [CommRing A] (a : Fin 2 → A) : A × A × A :=
  (1, a 0, a 1)

def norm3 {A : Type*} [CommRing A] (a : A × A × A) : A × A × A :=
  scale3 (Ring.inverse a.1) a

theorem inverse_isUnit {A : Type*} [CommRing A] {a : A} (ha : IsUnit a) :
    IsUnit (Ring.inverse a) := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit]
  exact u⁻¹.isUnit

theorem norm3_scale {A : Type*} [CommRing A] (r : A) (a : A × A × A)
    (hr : IsUnit r) (ha : IsUnit a.1) : norm3 (scale3 r a) = norm3 a := by
  obtain ⟨r, rfl⟩ := hr
  obtain ⟨s, hs⟩ := ha
  have hi : Ring.inverse (r.val * a.1) * r.val = Ring.inverse a.1 := by
    rw [← hs, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit]
    simp [mul_assoc, mul_comm, mul_left_comm]
  ext <;> simp only [norm3, scale3] <;> rw [← mul_assoc, hi]

def join {A : Type*} [CommRing A] (a b : Fin 2 → A) : Fin 2 → A :=
  let c := norm3 (prod3 (pair3 a) (pair3 b))
  ![c.2.1, c.2.2]

theorem pair3_join {A : Type*} [CommRing A] (a b : Fin 2 → A)
    (h : IsUnit (prod3 (pair3 a) (pair3 b)).1) :
    pair3 (join a b) = norm3 (prod3 (pair3 a) (pair3 b)) := by
  apply Prod.ext
  · exact (Ring.inverse_mul_cancel _ h).symm
  · rfl

theorem join_comm {A : Type*} [CommRing A] (a b : Fin 2 → A) :
    join a b = join b a := by rw [join, join, prod3_comm]

theorem join_zero {A : Type*} [CommRing A] (a : Fin 2 → A) :
    join a 0 = a := by
  funext i
  fin_cases i <;> simp [join, norm3, scale3, prod3, pair3]

theorem join_assoc {A : Type*} [CommRing A] (a b c : Fin 2 → A)
    (hab : IsUnit (prod3 (pair3 a) (pair3 b)).1)
    (hbc : IsUnit (prod3 (pair3 b) (pair3 c)).1)
    (habc : IsUnit (prod3 (pair3 a) (prod3 (pair3 b) (pair3 c))).1) :
    join (join a b) c = join a (join b c) := by
  unfold join
  change (let v := norm3 (prod3 (pair3 (join a b)) (pair3 c)); ![v.2.1, v.2.2]) =
    (let v := norm3 (prod3 (pair3 a) (pair3 (join b c))); ![v.2.1, v.2.2])
  rw [pair3_join _ _ hab, pair3_join _ _ hbc]
  have scale_one (v : A × A × A) : scale3 1 v = v := by
    ext <;> simp [scale3]
  have left (r : A) (v w : A × A × A) :
      prod3 (scale3 r v) w = scale3 r (prod3 v w) := by
    simpa only [scale_one, mul_one] using prod3_scale r 1 v w
  have right (r : A) (v w : A × A × A) :
      prod3 v (scale3 r w) = scale3 r (prod3 v w) := by
    simpa only [scale_one, one_mul] using prod3_scale 1 r v w
  rw [show norm3 (prod3 (pair3 a) (pair3 b)) =
    scale3 (Ring.inverse (prod3 (pair3 a) (pair3 b)).1) (prod3 (pair3 a) (pair3 b)) from rfl]
  rw [show norm3 (prod3 (pair3 b) (pair3 c)) =
    scale3 (Ring.inverse (prod3 (pair3 b) (pair3 c)).1) (prod3 (pair3 b) (pair3 c)) from rfl]
  rw [left, right, prod3_assoc, norm3_scale _ _ (inverse_isUnit hab) habc,
    norm3_scale _ _ (inverse_isUnit hbc) habc]

theorem prod3_unit {σ A : Type*} [CommRing A]
    (a b : Fin 2 → MvPowerSeries σ A)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) :
    IsUnit (prod3 (pair3 a) (pair3 b)).1 := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  simp [prod3, pair3, ha, hb]

theorem triple_unit {σ A : Type*} [CommRing A]
    (a b c : Fin 2 → MvPowerSeries σ A)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hc : ∀ i, constantCoeff (c i) = 0) :
    IsUnit (prod3 (pair3 a) (prod3 (pair3 b) (pair3 c))).1 := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  simp [prod3, pair3, ha, hb, hc]

theorem join_const {σ A : Type*} [CommRing A]
    (a b : Fin 2 → MvPowerSeries σ A)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (i : Fin 2) : constantCoeff (join a b i) = 0 := by
  fin_cases i <;> simp [join, norm3, scale3, prod3, pair3, ha, hb]

theorem map_join {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a b : Fin 2 → A) (hu : IsUnit (prod3 (pair3 a) (pair3 b)).1) (i : Fin 2) :
    f (join a b i) = join (f ∘ a) (f ∘ b) i := by
  have hd : f ((prod3 (pair3 a) (pair3 b)).1) =
      (prod3 (pair3 (f ∘ a)) (pair3 (f ∘ b))).1 := by
    simp [prod3, pair3]
  have hi : f (Ring.inverse (prod3 (pair3 a) (pair3 b)).1) =
      Ring.inverse (f (prod3 (pair3 a) (pair3 b)).1) := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu, Ring.inverse_unit]
    change (u.map f.toMonoidHom).inv = Ring.inverse (u.map f.toMonoidHom).val
    rw [Ring.inverse_unit]
    rfl
  rw [hd] at hi
  fin_cases i
  · change f (Ring.inverse (prod3 (pair3 a) (pair3 b)).1 * (prod3 (pair3 a) (pair3 b)).2.1) = _
    rw [map_mul, hi]
    simp [join, norm3, scale3, prod3, pair3]
  · change f (Ring.inverse (prod3 (pair3 a) (pair3 b)).1 * (prod3 (pair3 a) (pair3 b)).2.2) = _
    rw [map_mul, hi]
    simp [join, norm3, scale3, prod3, pair3]

def lawSum (i : Fin 2) : MvPowerSeries (Fin 2 ⊕ Fin 2) R₂ :=
  join (X ∘ Sum.inl) (X ∘ Sum.inr) i

theorem subst_law {σ : Type*} (a : Fin 2 ⊕ Fin 2 → MvPowerSeries σ R₂)
    (ha : ∀ i, constantCoeff (a i) = 0) (i : Fin 2) :
    (lawSum i).subst a = join (a ∘ Sum.inl) (a ∘ Sum.inr) i := by
  let h := hasSubst_of_constantCoeff_zero ha
  rw [← substAlgHom_apply h]
  change (substAlgHom (R := R₂) h).toRingHom (lawSum i) = _
  rw [lawSum, map_join (substAlgHom (R := R₂) h).toRingHom (X ∘ Sum.inl) (X ∘ Sum.inr)
    (prod3_unit _ _ (fun j => constantCoeff_X _) (fun j => constantCoeff_X _))]
  have hX (j : Fin 2 ⊕ Fin 2) : (substAlgHom (R := R₂) h).toRingHom (X j) = a j :=
    substAlgHom_X h j
  rw [show (⇑(substAlgHom (R := R₂) h).toRingHom ∘ (X ∘ Sum.inl)) = a ∘ Sum.inl
    from funext fun j => hX (Sum.inl j),
    show (⇑(substAlgHom (R := R₂) h).toRingHom ∘ (X ∘ Sum.inr)) = a ∘ Sum.inr
    from funext fun j => hX (Sum.inr j)]

def group : FormalLieGroup R₂ 2 where
  law := lawSum
  law_zero := join_const _ _ (fun j => constantCoeff_X _) (fun j => constantCoeff_X _)
  identity := by
    intro i
    rw [subst_law _ (by intro j; cases j <;> simp)]
    exact congrFun (join_zero X) i
  commutative := by
    intro i
    rw [subst_law _ (by intro j; cases j <;> simp)]
    exact congrFun (join_comm (X ∘ Sum.inr) (X ∘ Sum.inl)) i
  associative := by
    intro i
    have hl (a b : Fin 2 → MvPowerSeries (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) R₂)
        (ha : ∀ j, constantCoeff (a j) = 0)
        (hb : ∀ j, constantCoeff (b j) = 0) (j : Fin 2) :
        (lawSum j).subst (Sum.elim a b) = join a b j :=
      subst_law _ (by intro j; cases j <;> simp [ha, hb]) j
    change (lawSum i).subst (Sum.elim _ _) = (lawSum i).subst (Sum.elim _ _)
    simp only [hl _ _ (fun j => constantCoeff_X _) (fun j => constantCoeff_X _),
      hl _ _ (join_const _ _ (fun j => constantCoeff_X _) (fun j => constantCoeff_X _))
        (fun j => constantCoeff_X _),
      hl _ _ (fun j => constantCoeff_X _)
        (join_const _ _ (fun j => constantCoeff_X _) (fun j => constantCoeff_X _))]
    exact congrFun (join_assoc _ _ _
      (prod3_unit _ _ (fun j => constantCoeff_X _) (fun j => constantCoeff_X _))
      (prod3_unit _ _ (fun j => constantCoeff_X _) (fun j => constantCoeff_X _))
      (triple_unit _ _ _ (fun j => constantCoeff_X _) (fun j => constantCoeff_X _)
        (fun j => constantCoeff_X _))) i

theorem multiple_const (n : ℕ) (i : Fin 2) : constantCoeff (group.multiple n i) = 0 := by
  induction n generalizing i with
  | zero => simp [FormalLieGroup.multiple]
  | succ n hn =>
    change constantCoeff ((lawSum i).subst (Sum.elim (group.multiple n) X)) = 0
    rw [subst_law _ (by intro j; cases j <;> simp [hn])]
    exact join_const _ _ hn (fun j => constantCoeff_X _) i

theorem multiple_succ (n : ℕ) :
    group.multiple (n+1) = join (group.multiple n) X := by
  funext i
  exact subst_law _ (by intro j; cases j <;> simp [multiple_const]) i

theorem multiple_two : group.multiple 2 = join X X := by
  change group.multiple (0+1+1) = _
  rw [multiple_succ, multiple_succ]
  change join (join 0 X) X = _
  rw [join_comm 0 X, join_zero]

def red {σ : Type*} : MvPowerSeries σ R₂ →+* MvPowerSeries σ (ZMod 2) :=
  MvPowerSeries.map PadicInt.toZMod

theorem red_multiple (i : Fin 2) :
    red (group.multiple 2 i) =
      ![X (1 : Fin 2)^2, X (0 : Fin 2)^2 + X (1 : Fin 2)^2] i := by
  rw [multiple_two, map_join red _ _ (prod3_unit _ _ constantCoeff_X constantCoeff_X)]
  have hX : (red ∘ X : Fin 2 → MvPowerSeries (Fin 2) (ZMod 2)) = X := by
    funext j
    exact map_X _ _
  rw [hX]
  letI : CharP (MvPowerSeries (Fin 2) (ZMod 2)) 2 :=
    charP_of_injective_ringHom (f := C) (Function.LeftInverse.injective constantCoeff_C) 2
  have h₂ : (2 : MvPowerSeries (Fin 2) (ZMod 2)) = 0 := by
    exact CharP.cast_eq_zero _ 2
  have hd : (prod3 (pair3 (X : Fin 2 → MvPowerSeries (Fin 2) (ZMod 2))) (pair3 X)).1 = 1 := by
    simp only [prod3, pair3, one_mul]
    linear_combination (X (0 : Fin 2) * X (1 : Fin 2)) * h₂
  fin_cases i <;> simp [join, norm3, scale3, hd, prod3, pair3] <;> ring_nf <;> simp [h₂]

abbrev A₂ := Series R₂ 2
abbrev B₂ := Series (ZMod 2) 2
abbrev Digits := Fin 2 → Fin 2
abbrev Exponent := Fin 2 →₀ ℕ

def ofCoeffs {A σ : Type*} (a : (σ →₀ ℕ) → A) : MvPowerSeries σ A := a

def digit (j : Digits) : Exponent := Finsupp.equivFunOnFinite.symm fun k => (j k).val

theorem digit_apply (j : Digits) (k : Fin 2) : digit j k = (j k).val := rfl

def parity (m : Exponent) : Digits := fun k => ⟨m k % 2, Nat.mod_lt _ (by decide)⟩

def half (m : Exponent) : Exponent := Finsupp.equivFunOnFinite.symm fun k => m k / 2

theorem half_apply (m : Exponent) (k : Fin 2) : half m k = m k / 2 := rfl

theorem split_exponent (m : Exponent) : 2 • half m + digit (parity m) = m := by
  apply Finsupp.ext
  intro k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, half_apply, digit_apply, parity]
  omega

def unpack (a : Digits → B₂) : B₂ :=
  ∑ j, monomial (digit j) 1 * (a j).expand 2 (by decide)

theorem unpack_coeff (a : Digits → B₂) (j : Digits) (m : Exponent) :
    coeff (2 • m + digit j) (unpack a) = coeff m (a j) := by
  classical
  rw [unpack, map_sum, Finset.sum_eq_single j]
  · rw [coeff_monomial_mul, if_pos (by simp), add_tsub_cancel_right, coeff_expand_smul, one_mul]
  · intro k _ hkj
    rw [coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨l, hl⟩ : ∃ l, k l ≠ j l := by
        by_contra! h
        exact hkj (funext h)
      have hld := hle l
      have hn : ¬ 2 ∣ (2 • m + digit j - digit k) l := by
        have hj := (j l).isLt
        have hk := (k l).isLt
        have hne : (j l).val ≠ (k l).val := fun h => hl (Fin.ext h.symm)
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply,
          nsmul_eq_mul, digit_apply] at hld ⊢
        omega
      rw [coeff_expand_of_not_dvd _ _ _ hn, mul_zero]
    · rfl
  · simp

theorem unpack_bijective : Function.Bijective unpack := by
  constructor
  · intro a b h
    funext j
    apply MvPowerSeries.ext
    intro m
    rw [← unpack_coeff a j m, h, unpack_coeff]
  · intro f
    refine ⟨fun j => ofCoeffs (fun m => coeff (2 • m + digit j) f), ?_⟩
    apply MvPowerSeries.ext
    intro m
    conv_lhs => rw [← split_exponent m]
    rw [unpack_coeff]
    exact congrArg (fun k => coeff k f) (split_exponent m)

def substituteReduced : B₂ → B₂ :=
  subst ![X (1 : Fin 2)^2, X (0 : Fin 2)^2 + X (1 : Fin 2)^2]

theorem reduce_split (a : B₂) :
    substituteReduced a = (a.subst ![X (1 : Fin 2), X 0 + X 1]).expand 2 (by decide) := by
  let b : Fin 2 → B₂ := ![X (1 : Fin 2), X 0 + X 1]
  have hb : ∀ i, constantCoeff (b i) = 0 := by intro i; fin_cases i <;> simp [b]
  rw [expand_subst _ _ (hasSubst_of_constantCoeff_zero hb)]
  unfold substituteReduced
  apply congrArg (fun q : Fin 2 → B₂ => a.subst q)
  funext i
  fin_cases i
  · change (X (1 : Fin 2) : B₂)^2 = expand 2 _ (X 1)
    rw [expand_X]
  · change (X (0 : Fin 2) : B₂)^2 + X 1^2 = expand 2 _ (X 0 + X 1)
    rw [map_add, expand_X, expand_X]

theorem coordinate_change_bijective :
    Function.Bijective (subst ![X (1 : Fin 2), (X 0 + X 1 : B₂)] : B₂ → B₂) := by
  let b : Fin 2 → B₂ := ![X (1 : Fin 2), X 0 + X 1]
  let c : Fin 2 → B₂ := ![X (0 : Fin 2) - X 1, X 0]
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [b])
  have hc : HasSubst c := hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [c])
  letI : CharP B₂ 2 :=
    charP_of_injective_ringHom (f := C) (Function.LeftInverse.injective constantCoeff_C) 2
  have htwo : (2 : B₂) = 0 := CharP.cast_eq_zero B₂ 2
  have hbc : Function.LeftInverse (subst c) (subst b) := by
    intro f
    rw [subst_comp_subst_apply hb hc, show (fun i => (b i).subst c) = X by
      funext i
      fin_cases i
      · simp [b, c, subst_X hc]
      · change subst c (X 0 + X 1) = X 1
        rw [subst_add hc, subst_X hc, subst_X hc]
        change X 0 - X 1 + X 0 = (X 1 : B₂)
        linear_combination ((X (0 : Fin 2) : B₂) - X 1) * htwo]
    exact congrFun subst_self f
  have hcb : Function.RightInverse (subst c) (subst b) := by
    intro f
    rw [subst_comp_subst_apply hc hb, show (fun i => (c i).subst b) = X by
      funext i
      fin_cases i
      · change subst b (X 0 - X 1) = X 0
        rw [subst_sub hb, subst_X hb, subst_X hb]
        change X 1 - (X 0 + X 1) = (X 0 : B₂)
        linear_combination -(X (0 : Fin 2) : B₂) * htwo
      · simp [b, c, subst_X hb]]
    exact congrFun subst_self f
  exact ⟨hbc.injective, hcb.surjective⟩

def I₂ : Ideal R₂ := IsLocalRing.maximalIdeal R₂

theorem I₂_eq : I₂ = Ideal.span {(2 : R₂)} := PadicInt.maximalIdeal_eq_span_p

theorem mem_pow {M : Type*} [AddCommGroup M] [Module R₂ M] (x : M) (n : ℕ) :
    x ∈ (I₂ ^ n • ⊤ : Submodule R₂ M) ↔ ∃ a : M, (2 : R₂)^n • a = x := by
  rw [I₂_eq, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  change x ∈ Submodule.map _ ⊤ ↔ _
  simp [Submodule.mem_map]

theorem coeff_adic (f : A₂) (n : ℕ) :
    f ∈ (I₂ ^ n • ⊤ : Submodule R₂ A₂) ↔
      ∀ m : Exponent, coeff m f ∈ (I₂ ^ n • ⊤ : Submodule R₂ R₂) := by
  simp only [mem_pow]
  constructor
  · rintro ⟨g, rfl⟩ m
    exact ⟨coeff m g, (coeff_smul _ _ _).symm⟩
  · intro h
    choose a ha using h
    refine ⟨ofCoeffs a, MvPowerSeries.ext fun m => ?_⟩
    rw [coeff_smul]
    exact ha m

theorem pi_adic {J : Type*} (f : J → A₂) (n : ℕ) :
    f ∈ (I₂ ^ n • ⊤ : Submodule R₂ (J → A₂)) ↔
      ∀ j, f j ∈ (I₂ ^ n • ⊤ : Submodule R₂ A₂) := by
  simp only [mem_pow]
  constructor
  · rintro ⟨g, rfl⟩ j
    exact ⟨g j, rfl⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

instance : IsPrecomplete I₂ A₂ where
  prec' f hf := by
    have hh (j : Exponent) : ∃ a : R₂, ∀ n, coeff j (f n) ≡ a
        [SMOD (I₂ ^ n • ⊤ : Submodule R₂ R₂)] := by
      apply IsPrecomplete.prec (inferInstanceAs (IsPrecomplete (IsLocalRing.maximalIdeal R₂) R₂))
      intro m n h
      simpa only [SModEq.sub_mem, ← map_sub] using (coeff_adic _ m).mp (SModEq.sub_mem.mp (hf h)) j
    choose a ha using hh
    refine ⟨ofCoeffs a, fun n => SModEq.sub_mem.mpr ((coeff_adic _ n).mpr fun j => ?_)⟩
    rw [map_sub]
    exact SModEq.sub_mem.mp (ha j n)

instance : IsHausdorff I₂ A₂ where
  haus' f hf := by
    apply MvPowerSeries.ext
    intro j
    rw [map_zero]
    apply IsHausdorff.haus (I := I₂) (inferInstanceAs (IsHausdorff (IsLocalRing.maximalIdeal R₂) R₂))
    intro n
    exact SModEq.sub_mem.mpr (by simpa using (coeff_adic _ n).mp (SModEq.sub_mem.mp (hf n)) j)

instance {J : Type*} : IsPrecomplete I₂ (J → A₂) where
  prec' f hf := by
    have hh (j : J) : ∃ a : A₂, ∀ n, f n j ≡ a [SMOD (I₂ ^ n • ⊤ : Submodule R₂ A₂)] := by
      apply IsPrecomplete.prec (inferInstance : IsPrecomplete I₂ A₂)
      intro m n h
      exact SModEq.sub_mem.mpr ((pi_adic _ m).mp (SModEq.sub_mem.mp (hf h)) j)
    choose a ha using hh
    exact ⟨a, fun n => SModEq.sub_mem.mpr ((pi_adic _ n).mpr fun j => SModEq.sub_mem.mp (ha j n))⟩

instance {J : Type*} : IsHausdorff I₂ (J → A₂) where
  haus' f hf := by
    funext j
    apply IsHausdorff.haus (inferInstance : IsHausdorff I₂ A₂)
    intro n
    exact SModEq.sub_mem.mpr ((pi_adic _ n).mp (SModEq.sub_mem.mp (hf n)) j)

theorem red_surjective : Function.Surjective (red : A₂ →+* B₂) := by
  intro f
  choose a ha using fun j : Exponent => ZMod.ringHom_surjective PadicInt.toZMod (coeff j f)
  refine ⟨ofCoeffs a, MvPowerSeries.ext fun j => ?_⟩
  rw [red, coeff_map]
  exact ha j

theorem red_zero (x : A₂) : red x = 0 ↔ x ∈ (I₂ • ⊤ : Submodule R₂ A₂) := by
  rw [← pow_one I₂, coeff_adic]
  change MvPowerSeries.map PadicInt.toZMod x = 0 ↔ _
  rw [MvPowerSeries.ext_iff]
  simp only [coeff_map, map_zero, pow_one]
  constructor <;> intro h m
  · have hh := h m
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod] at hh
    simpa [I₂, ← Ideal.one_eq_top, smul_eq_mul] using hh
  · have hh := h m
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    simpa [I₂, ← Ideal.one_eq_top, smul_eq_mul] using hh

theorem divisible : IsPDivisible 2 group := by
  classical
  let φ := substAlgHom (R := R₂) (hasSubst_of_constantCoeff_zero (multiple_const 2))
  let standard : Module A₂ (Digits → A₂) := inferInstance
  let L : (Digits → A₂) → A₂ := fun a => ∑ j, monomial (digit j) 1 * φ (a j)
  have addL (a b : Digits → A₂) : L (a+b) = L a + L b := by
    simp [L, mul_add, Finset.sum_add_distrib]
  let Lr : (Digits → A₂) →ₗ[R₂] A₂ :=
    ⟨⟨L, addL⟩, fun r a => by
      change (∑ j, monomial (digit j) 1 * φ (r • a j)) = _
      simp [L, Finset.smul_sum, mul_smul_comm]⟩
  let Lb : (Digits → B₂) → B₂ := fun a => unpack
    (fun j => (a j).subst ![X (1 : Fin 2), X 0 + X 1])
  have hb : Function.Bijective Lb := unpack_bijective.comp
    ⟨fun _ _ h => funext fun j => coordinate_change_bijective.injective (congrFun h j),
     fun a => by
      choose b hb using fun j => coordinate_change_bijective.surjective (a j)
      exact ⟨b, funext hb⟩⟩
  have hred (a : Digits → A₂) : red (L a) = Lb (fun j => red (a j)) := by
    simp only [L, Lb, unpack, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    · simp [red, map_monomial]
    · change MvPowerSeries.map PadicInt.toZMod (φ (a j)) = _
      have hm := funext red_multiple
      change (fun i => (group.multiple 2 i).map PadicInt.toZMod) = _ at hm
      change (substAlgHom (hasSubst_of_constantCoeff_zero (multiple_const 2)) (a j)).map
        PadicInt.toZMod = _
      rw [substAlgHom_apply, map_subst (hasSubst_of_constantCoeff_zero (multiple_const 2)), hm]
      exact reduce_split _
  have hs : Function.Surjective Lr := by
    apply surjective_of_mkQ_comp_surjective (I := I₂)
    intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨b, hb'⟩ := hb.surjective (red y)
    choose a ha using fun j => red_surjective (b j)
    refine ⟨a, ?_⟩
    change Submodule.Quotient.mk (L a) = Submodule.Quotient.mk y
    apply (SModEq.sub_mem).mpr
    apply (red_zero _).mp
    rw [map_sub, hred, show (fun j => red (a j)) = b from funext ha, hb', sub_self]
  have hi : Function.Injective Lr := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro a ha
    apply IsHausdorff.haus (inferInstance : IsHausdorff I₂ (Digits → A₂)) a
    simp only [SModEq.sub_mem, sub_zero]
    have hk : ∀ k, ∃ b : Digits → A₂, (2 : R₂)^k • b = a ∧ Lr b = 0 := by
      intro k
      induction k with
      | zero => exact ⟨a, by simp, ha⟩
      | succ k ih =>
        obtain ⟨b, hb', hz⟩ := ih
        have hz' : red (L b) = 0 := by
          change L b = 0 at hz
          rw [hz, map_zero]
        rw [hred] at hz'
        have hzb : ∀ j, red (b j) = 0 := by
          have hh := hred (0 : Digits → A₂)
          have hL0 : L 0 = 0 := map_zero Lr
          simp only [hL0, map_zero, Pi.zero_apply] at hh
          exact fun j => congrFun (hb.injective (hz'.trans hh)) j
        have hmem := (pi_adic b 1).mpr fun j => by
          rw [pow_one]
          exact (red_zero _).mp (hzb j)
        obtain ⟨c, hc⟩ := (mem_pow b 1).mp hmem
        refine ⟨c, ?_, ?_⟩
        · rw [pow_one] at hc
          rw [pow_succ, mul_smul, hc, hb']
        · rw [← hc, map_smul, pow_one, smul_eq_C_mul] at hz
          exact (mul_eq_zero.mp hz).resolve_left (by
            intro hn
            have hh := congrArg constantCoeff hn
            simpa using hh)
    intro n
    obtain ⟨b, hb, _⟩ := hk n
    exact (mem_pow a n).mpr ⟨b, hb⟩
  refine ⟨2, ⟨?_⟩⟩
  letI : Module A₂ A₂ := Module.compHom A₂ φ.toRingHom
  letI : Module A₂ (Digits → A₂) := standard
  let Ls : (Digits → A₂) →ₗ[A₂] A₂ :=
    ⟨⟨L, addL⟩, fun r a => by
      change (∑ j, monomial (digit j) 1 * φ (r * a j)) = φ r * L a
      simp only [L, map_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring⟩
  have hcard : Fintype.card Digits = Fintype.card (Fin (2^2)) := by simp [Digits]
  let e := Fintype.equivOfCardEq hcard
  exact (Module.Basis.ofEquivFun (LinearEquiv.ofBijective Ls ⟨hi, hs⟩).symm).reindex e

theorem constant_subst_eq {A σ τ : Type*} [CommRing A] [Finite σ]
    (a : σ → MvPowerSeries τ A) (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries σ A) :
    constantCoeff (f.subst a) = constantCoeff f := by
  let h := hasSubst_of_constantCoeff_zero ha
  have hc : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  have hz := constantCoeff_subst_eq_zero h ha hc
  simpa [subst_sub h, sub_eq_zero] using hz

theorem join_double {A : Type*} [CommRing A] [CharP A 2] (a : Fin 2 → A) :
    join a a = ![a 1 ^ 2, a 0 ^ 2 + a 1 ^ 2] := by
  have h₂ : (2 : A) = 0 := CharP.cast_eq_zero A 2
  have hd : (prod3 (pair3 a) (pair3 a)).1 = 1 := by
    simp only [prod3, pair3, one_mul]
    linear_combination (a 0 * a 1) * h₂
  funext i
  fin_cases i <;> simp [join, norm3, scale3, hd, prod3, pair3] <;> ring_nf <;> simp [h₂]

theorem diagonal_hom {e : ℕ} {H : FormalLieGroup R₂ e}
    (E : ClosedEmbedding H group) (i : Fin 2) :
    (E.coordinates i).subst
      (fun j => (H.law j).subst (Sum.elim X X)) = join E.coordinates E.coordinates i := by
  let q : Fin e ⊕ Fin e → Series R₂ e := Sum.elim X X
  have hq : ∀ k, constantCoeff (q k) = 0 := by intro k; cases k <;> simp [q]
  let a : Fin 2 ⊕ Fin 2 → MvPowerSeries (Fin e ⊕ Fin e) R₂ :=
    Sum.elim (fun j => (E.coordinates j).subst (X ∘ Sum.inl))
      (fun j => (E.coordinates j).subst (X ∘ Sum.inr))
  have hl : HasSubst (X ∘ Sum.inl : Fin e → MvPowerSeries (Fin e ⊕ Fin e) R₂) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hr : HasSubst (X ∘ Sum.inr : Fin e → MvPowerSeries (Fin e ⊕ Fin e) R₂) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have ha : ∀ k, constantCoeff (a k) = 0 := by
    intro k
    cases k with
    | inl j => exact constantCoeff_subst_eq_zero hl (fun _ => constantCoeff_X _) (E.coordinates_zero j)
    | inr j => exact constantCoeff_subst_eq_zero hr (fun _ => constantCoeff_X _) (E.coordinates_zero j)
  have he := congrArg (subst q) (E.homomorphism i)
  change ((E.coordinates i).subst H.law).subst q = ((lawSum i).subst a).subst q at he
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero H.law_zero)
    (hasSubst_of_constantCoeff_zero hq),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha)
    (hasSubst_of_constantCoeff_zero hq)] at he
  have harg : (fun k => (a k).subst q) = Sum.elim E.coordinates E.coordinates := by
    funext k
    cases k with
    | inl j =>
      change ((E.coordinates j).subst (X ∘ Sum.inl)).subst q = E.coordinates j
      rw [subst_comp_subst_apply hl (hasSubst_of_constantCoeff_zero hq)]
      simp only [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero hq)]
      exact congrFun subst_self (E.coordinates j)
    | inr j =>
      change ((E.coordinates j).subst (X ∘ Sum.inr)).subst q = E.coordinates j
      rw [subst_comp_subst_apply hr (hasSubst_of_constantCoeff_zero hq)]
      simp only [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero hq)]
      exact congrFun subst_self (E.coordinates j)
  rwa [harg, subst_law _ (by intro j; cases j <;> exact E.coordinates_zero _)] at he

abbrev S₁ := MvPowerSeries (Fin 1) (ZMod 2)
def lin (f : S₁) : ZMod 2 := coeff (Finsupp.single 0 1) f

theorem const_and_lin_order {f : S₁} (hc : constantCoeff f = 0)
    (h : lin f = 0) : 2 ≤ f.order := by
  apply nat_le_order (n := 2)
  intro d hd
  have he : d = Finsupp.single 0 (d 0) := by
    apply Finsupp.ext
    intro j
    have : j = 0 := Subsingleton.elim _ _
    subst j
    simp
  have hd' : d 0 < 2 := by
    rw [he, Finsupp.degree_single] at hd
    exact hd
  rcases show d 0 = 0 ∨ d 0 = 1 by omega with hz | ho
  · rw [he, hz, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
    exact hc
  · rw [he, ho]
    exact h

theorem order_one {f : S₁} (hc : constantCoeff f = 0) (h : lin f = 1) :
    f.order = 1 := by
  apply le_antisymm _ (one_le_order_iff_constCoeff_eq_zero.mpr hc)
  have hh : coeff (Finsupp.single (0 : Fin 1) 1) f ≠ 0 := by
    change lin f ≠ 0
    simp [h]
  simpa using order_le hh

theorem order_sq {f : S₁} (hc : constantCoeff f = 0) (h : lin f = 1) :
    (f ^ 2).order = 2 := by
  rw [pow_two, order_mul, order_one hc h]
  norm_num

theorem order_sq_ge {f : S₁} (hc : constantCoeff f = 0) : 2 ≤ (f ^ 2).order := by
  rw [pow_two, order_mul]
  have h := one_le_order_iff_constCoeff_eq_zero.mpr hc
  exact add_le_add h h

theorem order_sq_ge_four {f : S₁} (hc : constantCoeff f = 0) (h : lin f = 0) :
    4 ≤ (f ^ 2).order := by
  rw [pow_two, order_mul]
  exact add_le_add (const_and_lin_order hc h) (const_and_lin_order hc h)

theorem simple : IsSimple group := by
  intro e he hd H
  have he' : e = 1 := by omega
  subst e
  constructor
  intro E
  let g : Fin 2 → S₁ := red ∘ E.coordinates
  let v : S₁ := red ((H.law 0).subst (Sum.elim X X))
  let w : Fin 1 → S₁ := fun _ => v
  have hg : ∀ i, constantCoeff (g i) = 0 := by
    intro i
    simp [g, red, E.coordinates_zero]
  have hv : constantCoeff v = 0 := by
    change constantCoeff (MvPowerSeries.map PadicInt.toZMod _) = 0
    simp only [constantCoeff_map]
    rw [constant_subst_eq _ (by intro i; cases i <;> simp), H.law_zero, map_zero]
  have hw := hasSubst_of_constantCoeff_zero (a := w) (fun _ => hv)
  letI : CharP S₁ 2 :=
    charP_of_injective_ringHom (f := C) (Function.LeftInverse.injective constantCoeff_C) 2
  have heq (i : Fin 2) :
      (g i).subst w = ![g 1 ^ 2, g 0 ^ 2 + g 1 ^ 2] i := by
    have h := congrArg red (diagonal_hom E i)
    rw [map_join red _ _ (prod3_unit _ _ E.coordinates_zero E.coordinates_zero)] at h
    change red ((E.coordinates i).subst _) = join g g i at h
    rw [join_double] at h
    rw [show (fun j : Fin 1 => (H.law j).subst (Sum.elim X X)) =
      (fun _ => (H.law 0).subst (Sum.elim X X)) by
        funext j; rw [Subsingleton.elim j 0]] at h
    change MvPowerSeries.map PadicInt.toZMod ((E.coordinates i).subst _) = _ at h
    rw [map_subst (hasSubst_of_constantCoeff_zero (fun _ =>
      (constant_subst_eq _ (by intro j; cases j <;> simp) _).trans (H.law_zero 0)))] at h
    exact h
  obtain ⟨f, hf⟩ := E.closed (X (0 : Fin 1))
  have hf' : (red f).subst g = X 0 := by
    have h := congrArg red (show f.subst E.coordinates = X 0 from
      (substAlgHom_apply (hasSubst_of_constantCoeff_zero E.coordinates_zero) f).symm.trans hf)
    change ((f.map PadicInt.toZMod).subst (fun i => (E.coordinates i).map PadicInt.toZMod)) = X 0
    simpa only [red, map_subst (hasSubst_of_constantCoeff_zero E.coordinates_zero), map_X]
      using h
  have hfz : constantCoeff (red f) = 0 := by
    rw [← constant_subst_eq g hg, hf', constantCoeff_X]
  have hf1 := one_le_order_iff_constCoeff_eq_zero.mpr hfz
  have hX : (X (0 : Fin 1) : S₁).order = 1 := by
    apply order_one (constantCoeff_X _)
    simp [lin, coeff_X]
  have hv2 : 2 ≤ v.order := by
    let b : Fin 2 → S₁ := ![g 1 ^ 2, g 0 ^ 2 + g 1 ^ 2]
    have hb (i : Fin 2) : 2 ≤ (b i).order := by
      fin_cases i
      · exact order_sq_ge (hg 1)
      · exact le_trans (le_min (order_sq_ge (hg 0)) (order_sq_ge (hg 1))) min_order_le_add
    have hsub := subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg) hw (red f)
    rw [hf', subst_X hw, show (fun i => (g i).subst w) = b from funext heq] at hsub
    change v = _ at hsub
    rw [hsub]
    exact le_trans (show 2 * 1 ≤ (⨅ i, (b i).order) * (red f).order from
      mul_le_mul' (le_iInf hb) hf1) (le_order_subst
        (hasSubst_of_constantCoeff_zero (fun j => by
          change constantCoeff (![g 1 ^ 2, g 0 ^ 2 + g 1 ^ 2] j) = 0
          rw [← heq j]
          exact constantCoeff_subst_eq_zero hw (fun _ => hv) (hg j))) _)
  have subst_ge_four (a : S₁) (hc : constantCoeff a = 0) (h : lin a = 0) :
      4 ≤ (a.subst w).order :=
    le_trans (show 2 * 2 ≤ (⨅ i, (w i).order) * a.order from
      mul_le_mul' (le_iInf fun _ => hv2) (const_and_lin_order hc h)) (le_order_subst hw a)
  have h0 : (g 0).subst w = g 1 ^ 2 := heq 0
  have h1 : (g 1).subst w = g 0 ^ 2 + g 1 ^ 2 := heq 1
  have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases₂ (lin (g 0)) with h00 | h01 <;> rcases cases₂ (lin (g 1)) with h10 | h11
  · have hg2 (i : Fin 2) : 2 ≤ (g i).order := by
      fin_cases i
      · exact const_and_lin_order (hg 0) h00
      · exact const_and_lin_order (hg 1) h10
    have hh := le_trans (show 2 * 1 ≤ (⨅ i, (g i).order) * (red f).order from
      mul_le_mul' (le_iInf hg2) hf1) (le_order_subst (hasSubst_of_constantCoeff_zero hg) (red f))
    rw [hf', hX] at hh
    norm_num at hh
  · have hh := subst_ge_four (g 0) (hg 0) h00
    rw [h0, order_sq (hg 1) h11] at hh
    norm_num at hh
  · have heo : (g 0 ^ 2 + g 1 ^ 2).order = 2 := by
      rw [order_add_of_order_ne]
      · rw [order_sq (hg 0) h01]
        exact min_eq_left ((by norm_num : (2 : ℕ∞) ≤ 4).trans (order_sq_ge_four (hg 1) h10))
      · rw [order_sq (hg 0) h01]
        exact ne_of_lt (lt_of_lt_of_le (by norm_num) (order_sq_ge_four (hg 1) h10))
    have hh := subst_ge_four (g 1) (hg 1) h10
    rw [h1, heo] at hh
    norm_num at hh
  · have hz : lin (g 0 + g 1) = 0 := by
      simp only [lin, map_add]
      change lin (g 0) + lin (g 1) = 0
      rw [h01, h11]
      decide
    have hh := subst_ge_four (g 0 + g 1) (by simp [hg]) hz
    have hsum : (g 0 + g 1).subst w = g 0 ^ 2 := by
      rw [subst_add hw, h0, h1, ← add_left_comm]
      have htwo : (2 : S₁) = 0 := CharP.cast_eq_zero S₁ 2
      have hz : g 1 ^ 2 + g 1 ^ 2 = 0 := by rw [← two_mul, htwo, zero_mul]
      rw [hz, add_zero]
    rw [hsum, order_sq (hg 0) h01] at hh
    norm_num at hh

abbrev K₂ := PadicComplex 2

theorem small_two : ‖(2 : K₂)‖ < 1 := by
  calc
    ‖(2 : K₂)‖ = ‖(2 : Padic 2)‖ := by
      have h := PadicComplex.norm_extends' 2 (2 : Padic 2)
      change ‖(algebraMap (Padic 2) K₂) (2 : Padic 2)‖ = _ at h
      simpa only [map_ofNat] using h
    _ = ((2 : ℝ)⁻¹) := Padic.norm_p (p := 2)
    _ < 1 := by norm_num

theorem norm_sub_bound (a b : K₂) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using (PadicComplex.isNonarchimedean 2 a (-b))

theorem norm_add_small {a b : K₂} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) :
    ‖a + b‖ = 1 := by
  have hu := PadicComplex.isNonarchimedean 2 a b
  rw [ha, max_eq_left hb.le] at hu
  have hv := norm_sub_bound (a+b) b
  rw [add_sub_cancel_right, ha] at hv
  exact le_antisymm hu (by
    by_contra! h
    exact (not_lt_of_ge hv) (max_lt h hb))

def intRing : Subring K₂ where
  carrier := {z | ‖z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (PadicComplex.isNonarchimedean 2 a b).trans (max_le ha hb)
  neg_mem' := fun {a} ha => by simpa using ha
  mul_mem' := fun {a b} ha hb => by
    change ‖a*b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb

abbrev O₂ := ↥intRing

instance : CompleteSpace O₂ :=
  (show IsClosed (intRing : Set K₂) from isClosed_le continuous_norm continuous_const).completeSpace_coe

def intBall (r : ℝ) (hr : 0 < r) : Ideal O₂ where
  carrier := {z | ‖(z : K₂)‖ < r}
  zero_mem' := by simpa using hr
  add_mem' := fun {a b} ha hb => (PadicComplex.isNonarchimedean 2 (a : K₂) b).trans_lt (max_lt ha hb)
  smul_mem' := fun c a ha => by
    change ‖(c : K₂) * (a : K₂)‖ < r
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.property).trans_lt ha

instance : IsLinearTopology O₂ O₂ := by
  rw [isLinearTopology_iff_hasBasis_ideal, Filter.hasBasis_iff]
  intro s
  constructor
  · intro hs
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_ball.mem_iff.mp hs
    have he : (intBall r hr : Set O₂) = Metric.ball 0 r := by
      ext x
      change (‖(x : K₂)‖ < r) ↔ _
      simp [Metric.mem_ball, dist_zero_right]
    exact ⟨intBall r hr, he ▸ Metric.ball_mem_nhds _ hr, he ▸ hrs⟩
  · rintro ⟨I, hI, hIs⟩
    exact Filter.mem_of_superset hI hIs

def intCoe : R₂ →+* O₂ := (coefficientMap 2).codRestrict intRing fun x => by
  change ‖(algebraMap (Padic 2) K₂) (x : Padic 2)‖ ≤ 1
  exact (PadicComplex.norm_extends' 2 (x : Padic 2)).le.trans (PadicInt.norm_le_one x)

section Evaluation

open scoped MvPowerSeries.WithPiTopology

local instance (priority := high) discreteU : UniformSpace R₂ := ⊥
local instance : DiscreteUniformity R₂ := ⟨rfl⟩
theorem continuous_intCoe : Continuous intCoe := continuous_of_discreteTopology

def liftPoint {d : ℕ} (x : Fin d → K₂) (hx : x ∈ OpenPolydisc 2 d) :
    Fin d → O₂ := fun i => ⟨x i, (hx i).le⟩

theorem point_eval {d : ℕ} (x : Fin d → K₂) (hx : x ∈ OpenPolydisc 2 d) :
    HasEval (liftPoint x hx) := by
  constructor
  · intro j
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hx j)
  · rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot

def ev {d : ℕ} (x : Fin d → K₂) (hx : x ∈ OpenPolydisc 2 d) :
    Series R₂ d →+* K₂ :=
  intRing.subtype.comp (eval₂Hom continuous_intCoe (point_eval x hx))

theorem ev_agrees {d : ℕ} (x : Fin d → K₂) (hx : x ∈ OpenPolydisc 2 d)
    (f : Series R₂ d) : ev x hx f = evaluate 2 f x := by
  change (intRing.subtype (eval₂Hom continuous_intCoe (point_eval x hx) f)) = _
  rw [coe_eval₂Hom]
  have hs := hasSum_eval₂ continuous_intCoe (point_eval x hx) f
  have h := hs.map intRing.subtype continuous_subtype_val
  convert h.tsum_eq.symm using 1
  apply tsum_congr
  intro m
  change (coefficientMap 2 (coeff m f)) * (m.prod fun i n => x i ^ n) =
    (intRing.subtype (intCoe (coeff m f) * (m.prod fun i n => (liftPoint x hx i) ^ n)))
  simp only [map_mul, map_finsuppProd, map_pow]
  rfl

theorem ev_on_X {d : ℕ} (x : Fin d → K₂) (hx : x ∈ OpenPolydisc 2 d) (j : Fin d) :
    ev x hx (X j) = x j := by
  change (intRing.subtype (eval₂Hom continuous_intCoe (point_eval x hx) (X j))) = _
  rw [coe_eval₂Hom, eval₂_X]
  rfl

theorem ev_join (x : Fin 2 → K₂) (hx : x ∈ OpenPolydisc 2 2) (n : ℕ) (i : Fin 2) :
    ev x hx (group.multiple (n+1) i) =
      join (fun j => ev x hx (group.multiple n j)) x i := by
  rw [multiple_succ, map_join (ev x hx) _ _
      (prod3_unit _ _ (multiple_const n) constantCoeff_X)]
  congr 1
  funext j
  exact ev_on_X x hx j

end Evaluation

theorem cubic_root : ∃ t : K₂, t^3 - t - 1 = 0 := by
  let P : Polynomial K₂ := Polynomial.X^3 - Polynomial.X - 1
  have hP : P.degree ≠ 0 := by
    intro he
    have h := Polynomial.coeff_eq_zero_of_degree_lt (p := P) (n := 3) (by rw [he]; norm_num)
    norm_num [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one] at h
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P hP
  exact ⟨t, by simpa [P, Polynomial.IsRoot] using ht⟩

theorem cubic_norm {t : K₂} (ht : t^3 - t - 1 = 0) : ‖t‖ = 1 := by
  apply le_antisymm
  · by_contra! h
    have hh := PadicComplex.isNonarchimedean 2 t 1
    have he : t^3 = t + 1 := by linear_combination ht
    rw [← he, norm_pow, norm_one, max_eq_left h.le] at hh
    have hsq : 1 < ‖t‖ ^ 2 := by nlinarith [sq_nonneg (‖t‖ - 1)]
    nlinarith [mul_pos (sub_pos.mpr hsq) (show 0 < ‖t‖ by linarith)]
  · by_contra! h
    have hh := norm_sub_bound (t^3) t
    have he : t^3 - t = 1 := by linear_combination ht
    rw [he, norm_one, norm_pow] at hh
    exact (not_lt_of_ge hh) (max_lt
      (pow_lt_one₀ (norm_nonneg _) h (by decide)) h)

def s (t : K₂) : K₂ := 3*t^2-1
def c (t : K₂) : K₂ := t^2-1

theorem s_norm {t : K₂} (ht : t^3 - t - 1 = 0) : ‖s t‖ = 1 := by
  have hn := cubic_norm ht
  have hr : ‖t+1‖ = 1 := by
    have he : t+1 = t^3 := by linear_combination -ht
    rw [he, norm_pow, hn, one_pow]
  have he : s t = (t+1)^2 + 2*((t^2-t)-1) := by unfold s; ring
  rw [he]
  apply norm_add_small
  · rw [norm_pow, hr, one_pow]
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt small_two
    exact (norm_sub_bound (t^2-t) 1).trans (max_le
      ((norm_sub_bound (t^2) t).trans (by simp [norm_pow, hn])) (by simp))

theorem c_norm {t : K₂} (ht : t^3 - t - 1 = 0) : ‖c t‖ ≤ 1 := by
  exact (norm_sub_bound (t^2) 1).trans (by simp [norm_pow, cubic_norm ht])

def representative (t z : K₂) : K₂ × K₂ × K₂ :=
  (s t + (z-1)*c t, (z-1)*t, z-1)

theorem representative_mul {t : K₂} (ht : t^3 - t - 1 = 0) (z w : K₂) :
    prod3 (representative t z) (representative t w) =
      scale3 (s t) (representative t (z*w)) := by
  apply Prod.ext
  · simp only [prod3, representative, scale3, s, c]
    linear_combination -2*t*(z-1)*(w-1)*ht
  · apply Prod.ext
    · simp only [prod3, representative, scale3, s, c]
      linear_combination -(z-1)*(w-1)*ht
    · simp only [prod3, representative, scale3, s, c]
      ring

theorem repr_norm {t z : K₂} (ht : t^3 - t - 1 = 0) (hz : ‖z-1‖ < 1) :
    ‖(representative t z).1‖ = 1 := by
  apply norm_add_small (s_norm ht)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (c_norm ht)).trans_lt hz

theorem repr_unit {t z : K₂} (ht : t^3 - t - 1 = 0) (hz : ‖z-1‖ < 1) :
    IsUnit (representative t z).1 :=
  isUnit_iff_ne_zero.mpr (by intro h; simpa [h] using repr_norm ht hz)

def line (t z : K₂) : Fin 2 → K₂ :=
  let a := norm3 (representative t z)
  ![a.2.1, a.2.2]

theorem pair_line {t z : K₂} (ht : t^3 - t - 1 = 0) (hz : ‖z-1‖ < 1) :
    pair3 (line t z) = norm3 (representative t z) := by
  apply Prod.ext
  · exact (Ring.inverse_mul_cancel _ (repr_unit ht hz)).symm
  · rfl

theorem line_small {t z : K₂} (ht : t^3 - t - 1 = 0) (hz : ‖z-1‖ < 1) :
    line t z ∈ OpenPolydisc 2 2 := by
  intro i
  have h : ‖Ring.inverse (representative t z).1‖ = 1 := by
    rw [Ring.inverse_eq_inv, norm_inv, repr_norm ht hz, inv_one]
  fin_cases i
  · change ‖Ring.inverse (representative t z).1 * ((z-1)*t)‖ < 1
    rwa [norm_mul, h, one_mul, norm_mul, cubic_norm ht, mul_one]
  · change ‖Ring.inverse (representative t z).1 * (z-1)‖ < 1
    rwa [norm_mul, h, one_mul]

theorem line_join {t z w : K₂} (ht : t^3 - t - 1 = 0)
    (hz : ‖z-1‖ < 1) (hw : ‖w-1‖ < 1) (hzw : ‖z*w-1‖ < 1) :
    join (line t z) (line t w) = line t (z*w) := by
  have hu : IsUnit (s t) := isUnit_iff_ne_zero.mpr (by
    intro h
    simpa [h] using s_norm ht)
  unfold join line
  change (let a := norm3 (prod3 (pair3 (line t z)) (pair3 (line t w))); ![a.2.1, a.2.2]) = _
  rw [pair_line ht hz, pair_line ht hw]
  have h (v : K₂ × K₂ × K₂) : norm3 v = scale3 (Ring.inverse v.1) v := rfl
  rw [h (representative t z), h (representative t w), prod3_scale, representative_mul ht,
    norm3_scale _ _ ((inverse_isUnit (repr_unit ht hz)).mul (inverse_isUnit (repr_unit ht hw)))
      (hu.mul (repr_unit ht hzw)), norm3_scale _ _ hu (repr_unit ht hzw)]

theorem line_one (t : K₂) : line t 1 = 0 := by
  funext i
  fin_cases i <;> simp [line, representative, norm3, scale3]

def roots₂ : Set K₂ := {z | ∃ n : ℕ, z^(2^n : ℕ) = 1}

theorem roots_norm {z : K₂} (hz : z ∈ roots₂) : ‖z‖ = 1 := by
  obtain ⟨n, hn⟩ := hz
  have h := congrArg (fun w : K₂ => ‖w‖) hn
  rw [norm_pow, norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (by positivity : (2^n : ℕ) ≠ 0)).mp
    (h.trans (one_pow _).symm)

theorem roots_small {z : K₂} (hz : z ∈ roots₂) : ‖z-1‖ < 1 := by
  obtain ⟨n, hn⟩ := hz
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, pow_one] at hn
    simp [hn]
  | succ n ih =>
    have h : (z^2)^(2^n : ℕ) = 1 := by rw [← pow_mul, ← pow_succ']; exact hn
    have hh := ih h
    have hz1 := roots_norm (show z ∈ roots₂ from ⟨n+1, hn⟩)
    have hb : ‖z-1‖ ≤ 1 := (norm_sub_bound z 1).trans (by simp [hz1])
    have he : (z-1)^2 = (z^2-1)-2*(z-1) := by ring
    have ho := norm_sub_bound (z^2-1) (2*(z-1))
    rw [← he, norm_pow, norm_mul] at ho
    have hs := ho.trans_lt (max_lt hh
      ((mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt small_two))
    nlinarith [sq_nonneg (‖z-1‖ - 1)]

theorem roots_pow {z : K₂} (hz : z ∈ roots₂) (m : ℕ) : z^m ∈ roots₂ := by
  obtain ⟨n, hn⟩ := hz
  exact ⟨n, by rw [← pow_mul, mul_comm m, pow_mul, hn, one_pow]⟩

theorem roots_infinite : roots₂.Infinite := by
  intro hfin
  classical
  letI := hfin.fintype
  choose n hn using fun z : roots₂ => z.property
  let N := Finset.univ.sup n
  have hN (z : roots₂) : (z : K₂)^(2^N : ℕ) = 1 := by
    have hle : n z ≤ N := Finset.le_sup (Finset.mem_univ z)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, pow_mul, hn, one_pow]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K₂) (n := 2^N) (by positivity)
  have hz' : z ∈ roots₂ := ⟨N+1, by rw [pow_succ, pow_mul, hz]; norm_num⟩
  have hz'' := hN ⟨z, hz'⟩
  exact (by norm_num : (-1 : K₂) ≠ 1) (hz.symm.trans hz'')

theorem line_injective {t : K₂} (ht : t^3 - t - 1 = 0) :
    Set.InjOn (line t) roots₂ := by
  intro z hz w hw h
  have h' := congrFun h (1 : Fin 2)
  change Ring.inverse (representative t z).1 * (z-1) =
    Ring.inverse (representative t w).1 * (w-1) at h'
  rw [Ring.inverse_eq_inv, Ring.inverse_eq_inv] at h'
  have hzu := (repr_unit ht (roots_small hz)).ne_zero
  have hwu := (repr_unit ht (roots_small hw)).ne_zero
  field_simp [hzu, hwu] at h'
  have hm : (z-w) * s t = 0 := by
    change (z-1) * (s t + (w-1)*c t) = (s t + (z-1)*c t) * (w-1) at h'
    linear_combination h'
  have hs : s t ≠ 0 := by intro h; simpa [h] using s_norm ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hs)

theorem line_multiple {t z : K₂} (ht : t^3 - t - 1 = 0) (hz : z ∈ roots₂) (n : ℕ) :
    ∀ i, evaluate 2 (group.multiple n i) (line t z) = line t (z^n) i := by
  let h := line_small ht (roots_small hz)
  simp only [← ev_agrees (line t z) h]
  induction n with
  | zero =>
    intro i
    simp [FormalLieGroup.multiple, line_one]
  | succ n ih =>
    intro i
    rw [ev_join, funext ih, pow_succ,
      line_join ht (roots_small (roots_pow hz n)) (roots_small hz)
        (by rw [← pow_succ]; exact roots_small (roots_pow hz _))]

def vanishing : A₂ := X (0 : Fin 2)^3 - X 0 * X 1^2 - X 1^3

theorem vanishing_nonzero : vanishing ≠ 0 := by
  intro h
  have hh := congrArg (coeff (Finsupp.single (0 : Fin 2) 3)) h
  have hX : X (0 : Fin 2) * (X (1 : Fin 2) : A₂)^2 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
    rw [← pow_one (X (0 : Fin 2) : A₂), X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one]
  rw [vanishing, hX, map_sub, map_sub, coeff_X_pow, coeff_X_pow, coeff_monomial, map_zero] at hh
  have h₁ : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 1 3 := by
    intro he
    have hh := DFunLike.congr_fun he (0 : Fin 2)
    simp at hh
  have h₂ : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 0 1 + Finsupp.single 1 2 := by
    intro he
    have hh := DFunLike.congr_fun he (0 : Fin 2)
    simp at hh
  simp [h₁, h₂] at hh

theorem failure : ∃ Z : Set (Fin 2 → PadicComplex 2),
    Z ⊆ Torsion 2 group ∧ Z.Infinite ∧ ¬ IsFormallyZariskiDense 2 Z := by
  obtain ⟨t, ht⟩ := cubic_root
  refine ⟨line t '' roots₂, ?_, roots_infinite.image (line_injective ht), ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨line_small ht (roots_small hz), ?_⟩
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, fun i => by rw [line_multiple ht ⟨n, hn⟩, hn, line_one]; rfl⟩
  · intro hd
    apply vanishing_nonzero
    apply hd vanishing
    rintro _ ⟨z, hz, rfl⟩
    rw [← ev_agrees _ (line_small ht (roots_small hz)), vanishing]
    simp only [map_sub, map_mul, map_pow, ev_on_X]
    have he : line t z 0 = t * line t z 1 := by
      simp [line, norm3, scale3, representative]
      ring
    rw [he]
    linear_combination (line t z 1)^3 * ht

end CubicExample
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515042.main) := by
  intro h
  obtain ⟨Z, ht, hi, hn⟩ := CubicExample.failure
  exact hn (h 2 2 CubicExample.group CubicExample.divisible CubicExample.simple Z ht hi)

