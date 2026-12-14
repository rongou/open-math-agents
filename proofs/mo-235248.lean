import OMAStatements.S_mo_235248

open OMA.S_mo_235248

namespace MO235248
open Polynomial
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev R := ℤ_[2]
abbrev L := AddMonoidAlgebra R ℤ
noncomputable def transition (E : Type) [AddCommMonoid E] (k : ℕ) :
    AddMonoidAlgebra (ZMod (2 ^ (k + 1))) E →+* AddMonoidAlgebra (ZMod (2 ^ k)) E :=
  AddMonoidAlgebra.mapRingHom E (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ k)) _)
lemma cast_reduce (k : ℕ) :
    (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))).comp
      (PadicInt.toZModPow (k + 1)) = PadicInt.toZModPow k :=
  PadicInt.zmod_cast_comp_toZModPow k (k+1) (Nat.le_succ k)
lemma map_coeff {A B E : Type} [Semiring A] [Semiring B] [AddMonoid E]
    (r : A →+* B) (a : AddMonoidAlgebra A E) (i : E) :
    (AddMonoidAlgebra.mapRingHom E r a).coeff i = r (a.coeff i) := rfl
lemma stage_reduce (E : Type) [AddCommMonoid E] (a : AddMonoidAlgebra R E) (k : ℕ) :
    transition E k (reduce 2 E a (k+1)) = reduce 2 E a k := by
  ext i
  simp only [transition, reduce, RingHom.pi_apply, map_coeff]
  exact DFunLike.congr_fun (cast_reduce k) (a.coeff i)
noncomputable def v : L := AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1
noncomputable def u : ℕ → L
  | 0 => 0
  | n+1 => -v - 2 * u n ^ 2
lemma u_step (n : ℕ) : ∃ t : L, u (n+1) - u n = 2 ^ n * t := by
  induction n with
  | zero => exact ⟨u 1 - u 0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨-t * (u (n+1) + u n), ?_⟩
    calc
      u (n+2) - u (n+1) = -2 * (u (n+1) - u n) * (u (n+1) + u n) := by
        have h₁ : u (n+2) = -v - 2 * u (n+1)^2 := rfl
        have h₂ : u (n+1) = -v - 2 * u n ^ 2 := rfl
        rw [h₁, h₂]
        ring
      _ = _ := by rw [ht, pow_succ]; ring
noncomputable def rr (k : ℕ) : L →+* AddMonoidAlgebra (ZMod (2^k)) ℤ :=
  AddMonoidAlgebra.mapRingHom ℤ (PadicInt.toZModPow k)
lemma rr_two (k : ℕ) : rr k ((2 : L)^k) = 0 := by
  have h := ZMod.natCast_self (2^k)
  calc
    rr k ((2 : L)^k) = ((2^k : ℕ) : AddMonoidAlgebra (ZMod (2^k)) ℤ) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    _ = _ := by
      let g := (AddMonoidAlgebra.singleZeroRingHom (M := ℤ) : ZMod (2^k) →+* _)
      simpa only [map_natCast, map_zero] using congrArg g h
lemma rr_step (k : ℕ) : rr k (u (k+1)) = rr k (u k) := by
  obtain ⟨t, ht⟩ := u_step k
  have h := congrArg (rr k) ht
  simpa only [map_sub, map_mul, rr_two, zero_mul, sub_eq_zero] using h
noncomputable def f : TateStages 2 ℤ := fun k => rr k (1 + 4 * u k)
noncomputable def q : L := 1 - 8 * v
lemma f_square : f ^ 2 = reduce 2 ℤ q := by
  funext k
  change (rr k (1 + 4 * u k))^2 = rr k (1 - 8 * v)
  have h := rr_step k
  rw [u, map_sub, map_neg, map_mul, map_pow] at h
  simp only [map_add, map_one, map_mul, map_sub]
  simp only [map_ofNat] at h ⊢
  linear_combination -8 * h
lemma f_compatible : IsCompatible f := by
  intro k
  change transition ℤ k (reduce 2 ℤ (1 + 4 * u (k+1)) (k+1)) = rr k (1 + 4 * u k)
  rw [stage_reduce]
  change rr k (1 + 4 * u (k+1)) = _
  simp only [map_add, map_mul, rr_step]
lemma f_hensel : InHenselization f := by
  letI : Algebra L (TateStages 2 ℤ) := (reduce 2 ℤ).toAlgebra
  refine ⟨f_compatible, f, 1, f_compatible, ?_, ?_, isIntegral_one, rfl, one_mul _⟩
  · intro k
    exact map_one (transition ℤ k)
  · refine ⟨X^2 - C q, monic_X_pow_sub_C q (by decide), ?_⟩
    simp [f_square, RingHom.algebraMap_toAlgebra]
lemma reduce_inj : Function.Injective (reduce 2 ℤ) := by
  intro a b h
  apply LaurentPolynomial.ext
  intro i
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  exact congrArg (fun z : TateStages 2 ℤ => (z k).coeff i) h
lemma pos_coeff {A : Type} [Semiring A] (z : LaurentPolynomial A) (n : ℕ) :
    (LaurentPolynomial.trunc z).toFinsupp.coeff n = z.coeff (n : ℤ) := rfl
lemma pos_compat : IsCompatible (positivePart f) := by
  intro k
  ext i
  have h := congrArg (fun z : LaurentPolynomial (ZMod (2^k)) => z.coeff (i : ℤ))
    (f_compatible k)
  simpa only [positivePart, map_coeff, pos_coeff] using h
open LaurentPolynomial in
lemma q_mul_T : q * T 1 = Polynomial.toLaurent (X - 8 * (X^2 + 1) : Polynomial R) := by
  have ht : T (-1 : ℤ) * T (1 : ℤ) = (1 : LaurentPolynomial R) := by
    rw [← T_add]
    change T 0 = _
    simp
  change (1 - 8 * (T (1 : ℤ) + T (-1 : ℤ))) * T 1 = _
  simp only [map_sub, map_mul, map_add, map_one, map_pow, map_ofNat, Polynomial.toLaurent_X]
  rw [sub_mul, one_mul, mul_assoc, add_mul, ht, pow_two]
open LaurentPolynomial in
lemma f_not_rational (a b : L) (hb : b ≠ 0) :
    reduce 2 ℤ b * f ≠ reduce 2 ℤ a := by
  intro h
  have he : a^2 = b^2 * q := by
    apply reduce_inj
    simp only [map_pow, map_mul, ← f_square, ← h, mul_pow]
  obtain ⟨n, A, hA⟩ := exists_T_pow a
  obtain ⟨m, B, hB⟩ := exists_T_pow b
  have ht (i : ℕ) : (T (1 : ℤ) : LaurentPolynomial R)^i = T (i : ℤ) := by
    simpa only [mul_one] using (T_pow (R := R) (1 : ℤ) i)
  have ht0 (i : ℕ) : (T (i : ℤ) : LaurentPolynomial R) ≠ 0 := by
    rw [← ht, ← Polynomial.toLaurent_X, ← map_pow]
    exact Polynomial.toLaurent_ne_zero.mpr (pow_ne_zero _ X_ne_zero)
  let A' := A * X^m
  let B' := B * X^n
  have hA' : Polynomial.toLaurent A' = a * (T (n : ℤ) * T (m : ℤ)) := by
    simp only [A', map_mul, map_pow, Polynomial.toLaurent_X, hA]
    rw [ht, mul_assoc]
  have hB' : Polynomial.toLaurent B' = b * (T (n : ℤ) * T (m : ℤ)) := by
    simp only [B', map_mul, map_pow, Polynomial.toLaurent_X, hB]
    rw [ht, mul_assoc, mul_comm (T (m : ℤ)) (T (n : ℤ))]
  have hB0 : B' ≠ 0 := by
    intro hz
    have hh := hB'
    rw [hz, map_zero] at hh
    exact hb ((mul_eq_zero.mp hh.symm).resolve_right (mul_ne_zero (ht0 _) (ht0 _)))
  let Q : Polynomial R := X - 8 * (X^2 + 1)
  have he' : A'^2 * X = B'^2 * Q := by
    apply Polynomial.toLaurent_injective
    simp only [map_pow, map_mul, Polynomial.toLaurent_X, hA', hB', show Polynomial.toLaurent Q = q * T 1 from q_mul_T.symm]
    rw [mul_pow, mul_pow, he]
    ring
  have hQ : Q.natDegree = 2 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · dsimp [Q]; compute_degree
    · have hq : Q = X - Polynomial.C 8 * (X ^ 2 + 1) := by
        unfold Q
        rw [map_ofNat]
      rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_add]
      norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hQ0 : Q ≠ 0 := by intro hh; simp [hh] at hQ
  have hA0 : A' ≠ 0 := by
    intro hz
    simp [hz, hB0, hQ0] at he'
  have hd := congrArg Polynomial.natDegree he'
  rw [natDegree_mul (pow_ne_zero _ hA0) X_ne_zero,
    natDegree_mul (pow_ne_zero _ hB0) hQ0, natDegree_pow, natDegree_pow, natDegree_X, hQ] at hd
  omega
abbrev U := AddMonoidAlgebra R ℕ

def coherent (E : Type) [AddCommMonoid E] : Subring (TateStages 2 E) where
  carrier := {x | IsCompatible x}
  zero_mem' := fun k => map_zero (transition E k)
  one_mem' := fun k => map_one (transition E k)
  add_mem' := fun {a b} ha hb k => by
    change transition E k (a (k+1) + b (k+1)) = a k + b k
    unfold transition; rw [map_add, ha k, hb k]
  mul_mem' := fun {a b} ha hb k => by
    change transition E k (a (k+1) * b (k+1)) = a k * b k
    unfold transition; rw [map_mul, ha k, hb k]
  neg_mem' := fun {a} ha k => by
    change transition E k (-a (k+1)) = -a k
    unfold transition; rw [map_neg, ha k]

noncomputable def coherentReduce (E : Type) [AddCommMonoid E] :
    AddMonoidAlgebra R E →+* coherent E :=
  (reduce 2 E).codRestrict (coherent E) (stage_reduce E)

def scalars : Subring ((k : ℕ) → ZMod (2^k)) where
  carrier := {x | ∀ k, ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ k)) _ (x (k+1)) = x k}
  zero_mem' := fun k => map_zero _
  one_mem' := fun k => map_one _
  add_mem' := fun {a b} ha hb k => by change (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k))) (a (k+1) + b (k+1)) = _; simp only [map_add, ha k, hb k]; rfl
  mul_mem' := fun {a b} ha hb k => by change (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k))) (a (k+1) * b (k+1)) = _; simp only [map_mul, ha k, hb k]; rfl
  neg_mem' := fun {a} ha k => by change (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k))) (-a (k+1)) = _; simp only [map_neg, ha k]; rfl

def scalarEval (k : ℕ) : scalars →+* ZMod (2^k) :=
  (Pi.evalRingHom _ k).comp scalars.subtype

lemma scalar_compat (i j : ℕ) (h : i ≤ j) :
    (ZMod.castHom (Nat.pow_dvd_pow 2 h) _).comp (scalarEval j) = scalarEval i := by
  induction j, h using Nat.le_induction with
  | base => simp [ZMod.castHom_self]
  | succ j h ih =>
    have hj : (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ j)) _).comp (scalarEval (j+1)) =
        scalarEval j := RingHom.ext fun x => x.property j
    rw [← ih, ← hj, ← RingHom.comp_assoc, ZMod.castHom_comp]

noncomputable def scalarLift : scalars →+* R := PadicInt.lift scalar_compat

lemma scalar_red (x : scalars) (k : ℕ) : PadicInt.toZModPow k (scalarLift x) = x.val k :=
  DFunLike.congr_fun (PadicInt.lift_spec scalar_compat k) x

def coeffSeq (a : coherent ℕ) (n : ℕ) : scalars :=
  ⟨fun k => (a.val k).coeff n, fun k => by
    have h := a.property k
    exact (congrArg (fun z : AddMonoidAlgebra (ZMod (2^k)) ℕ => z.coeff n) h)⟩

noncomputable def series (a : coherent ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => scalarLift (coeffSeq a n)

lemma series_red (a : coherent ℕ) (k n : ℕ) :
    PadicInt.toZModPow k (PowerSeries.coeff n (series a)) = (a.val k).coeff n := by
  simp only [series, PowerSeries.coeff_mk, scalar_red, coeffSeq]

noncomputable def polySeries (A : Type) [Semiring A] : Polynomial A →+* PowerSeries A where
  toFun := Polynomial.toPowerSeries
  map_zero' := Polynomial.coe_zero
  map_one' := Polynomial.coe_one
  map_add' := Polynomial.coe_add
  map_mul' := Polynomial.coe_mul

noncomputable def asSeries (A : Type) [Semiring A] :
    AddMonoidAlgebra A ℕ →+* PowerSeries A :=
  (polySeries _).comp (Polynomial.toFinsuppIso _).symm.toRingHom

lemma asSeries_coeff (A : Type) [Semiring A] (a : AddMonoidAlgebra A ℕ) (n : ℕ) :
    PowerSeries.coeff n (asSeries A a) = a.coeff n := by
  exact Polynomial.coeff_coe (Polynomial.ofFinsupp a) n

lemma series_map (a : coherent ℕ) (k : ℕ) :
    PowerSeries.map (PadicInt.toZModPow k) (series a) = asSeries _ (a.val k) := by
  ext n
  rw [PowerSeries.coeff_map, series_red, asSeries_coeff]

lemma series_ext (a b : PowerSeries R)
    (h : ∀ k, PowerSeries.map (PadicInt.toZModPow k) a = PowerSeries.map (PadicInt.toZModPow k) b) :
    a = b := by
  ext n
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) (h k)

noncomputable def seriesHom : coherent ℕ →+* PowerSeries R where
  toFun := series
  map_zero' := by apply series_ext; intro k; rw [series_map, map_zero]; exact map_zero (asSeries _)
  map_one' := by apply series_ext; intro k; rw [series_map, map_one]; exact map_one (asSeries _)
  map_add' a b := by
    apply series_ext
    intro k
    rw [series_map, map_add, series_map, series_map]
    exact map_add (asSeries _) _ _
  map_mul' a b := by
    apply series_ext
    intro k
    rw [series_map, map_mul, series_map, series_map]
    exact map_mul (asSeries _) _ _

lemma series_reduce (a : U) : series (coherentReduce ℕ a) = asSeries R a := by
  apply series_ext
  intro k
  rw [series_map]
  ext n
  simp only [PowerSeries.coeff_map, asSeries_coeff]
  rfl

noncomputable def g : PowerSeries R := series ⟨positivePart f, pos_compat⟩

lemma g_alg (h : InHenselization (positivePart f)) :
    ∃ P : Polynomial (Polynomial R), P ≠ 0 ∧ P.eval₂ (polySeries _) g = 0 := by
  letI : Algebra U (TateStages 2 ℕ) := (reduce 2 ℕ).toAlgebra
  letI : Algebra U (coherent ℕ) := (coherentReduce ℕ).toAlgebra
  letI : Algebra U (PowerSeries R) := (asSeries R).toAlgebra
  obtain ⟨_, b, s, hb, hs, hbi, hsi, hs1, he⟩ := h
  let bh : coherent ℕ := ⟨b, hb⟩
  let sh : coherent ℕ := ⟨s, hs⟩
  have intLift (a : coherent ℕ) (ha : IsIntegral U (a.val : TateStages 2 ℕ)) :
      IsIntegral U (seriesHom a) := by
    obtain ⟨P, hm, hp⟩ := ha
    refine ⟨P, hm, ?_⟩
    have hz : P.eval₂ (coherentReduce ℕ) a = 0 := by
      apply Subtype.ext
      change (coherent ℕ).subtype (P.eval₂ (coherentReduce ℕ) a) = 0
      rw [Polynomial.hom_eval₂]
      exact hp
    have hmap : seriesHom.comp (coherentReduce ℕ) = asSeries R := RingHom.ext series_reduce
    rw [RingHom.algebraMap_toAlgebra, ← hmap, ← Polynomial.hom_eval₂, hz, map_zero]
  have hsb : seriesHom sh * g = seriesHom bh := by
    change seriesHom sh * seriesHom ⟨positivePart f, pos_compat⟩ = _
    rw [← map_mul]
    exact congrArg seriesHom (Subtype.ext he)
  have hn : seriesHom sh ≠ 0 := by
    intro hz
    have hh := series_map sh 1
    change series sh = 0 at hz
    rw [hz, map_zero] at hh
    change 0 = asSeries _ (s 1) at hh
    rw [hs1, map_one] at hh
    change (0 : PowerSeries (ZMod 2)) = 1 at hh
    exact zero_ne_one hh
  have ha := IsAlgebraic.of_mul (y := seriesHom sh) (z := g)
    (mem_nonZeroDivisors_iff_ne_zero.mpr hn) (intLift sh hsi).isAlgebraic
    (hsb ▸ (intLift bh hbi).isAlgebraic)
  obtain ⟨P, hP, hp⟩ := ha
  refine ⟨P.map (Polynomial.toFinsuppIso _).symm.toRingHom, ?_, ?_⟩
  · intro hz
    apply hP
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    have hh := congrArg (fun Q : Polynomial (Polynomial R) => Q.coeff i) hz
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hh
    exact (Polynomial.toFinsuppIso R).symm.injective (hh.trans (map_zero _).symm)
  · rw [Polynomial.eval₂_map]
    exact hp
open LaurentPolynomial in
lemma single_ind {A : Type} [Semiring A] (a : LaurentPolynomial A)
    {M : LaurentPolynomial A → Prop} (add : ∀ a b, M a → M b → M (a+b))
    (single : ∀ i c, M (AddMonoidAlgebra.single i c)) : M a := by
  refine LaurentPolynomial.induction_on' (motive := M) a (fun x y hx hy => add x y hx hy) ?_
  intro i c
  change M (AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single i 1)
  simpa only [AddMonoidAlgebra.single_mul_single, zero_add, mul_one] using single i c

noncomputable def D {A : Type} [CommRing A] (a : LaurentPolynomial A) : LaurentPolynomial A :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset a.coeff.support (fun i => (i : A) * a.coeff i)
    (fun i h => Finsupp.mem_support_iff.mpr (fun hz => h (by simp [hz]))))

@[simp] lemma D_coeff {A : Type} [CommRing A] (a : LaurentPolynomial A) (i : ℤ) :
    (D a).coeff i = (i : A) * a.coeff i := rfl
@[simp] lemma D_add {A : Type} [CommRing A] (a b : LaurentPolynomial A) :
    D (a+b) = D a + D b := by ext i; simp [mul_add]
@[simp] lemma D_single {A : Type} [CommRing A] (i : ℤ) (c : A) :
    D (AddMonoidAlgebra.single i c) = AddMonoidAlgebra.single i ((i : A)*c) := by
  ext j
  by_cases h : i = j
  · subst j; simp only [D_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · simp only [D_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]
lemma D_mul {A : Type} [CommRing A] (a b : LaurentPolynomial A) :
    D (a*b) = D a*b + a*D b := by
  induction a using single_ind with
  | add x y hx hy => simp only [add_mul, mul_add, D_add, hx, hy]; abel
  | single i c =>
    induction b using single_ind with
    | add x y hx hy => simp only [mul_add, add_mul, D_add, hx, hy]; abel
    | single j d =>
      simp only [AddMonoidAlgebra.single_mul_single, D_single, Int.cast_add]
      rw [← AddMonoidAlgebra.single_add]
      congr 1
      ring

lemma shift {A : Type} [CommRing A] (a : LaurentPolynomial A) (i j : ℤ) (c : A) :
    (AddMonoidAlgebra.single i c * a).coeff j = c * a.coeff (j-i) := by
  induction a using single_ind with
  | add a b ha hb => simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, mul_add]
  | single l d =>
    by_cases h : j = i + l
    · subst j; simp only [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, add_sub_cancel_left]
    · have h' : j - i ≠ l := by omega
      simp only [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h', mul_zero]

lemma stage_diff (k : ℕ) :
    let a := f k
    let A := ZMod (2^k)
    let B : LaurentPolynomial A :=
      AddMonoidAlgebra.single 2 (-8) + AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single 0 (-8)
    let J : LaurentPolynomial A := AddMonoidAlgebra.single 2 (-8) + AddMonoidAlgebra.single 0 8
    B * D a + B * D a = J * a := by
  dsimp only
  let a := f k
  let t : LaurentPolynomial (ZMod (2^k)) := AddMonoidAlgebra.single 1 1
  let b := rr k q
  have ha : a*a = b := by
    have h := congrFun f_square k
    change a^2 = b at h
    rwa [pow_two] at h
  have hD : D a * a + a * D a = D b := by rw [← D_mul, ha]
  have hE : (t*b)*D a + (t*b)*D a = (D (t*b) - t*b)*a := by
    have ht : D t = t := by dsimp only [t]; rw [D_single]; simp
    rw [D_mul, ht, add_sub_cancel_left, ← hD, ← ha]
    ring
  have hB : t*b = AddMonoidAlgebra.single 2 (-8) + AddMonoidAlgebra.single 1 1 +
      AddMonoidAlgebra.single 0 (-8) := by
    have h := congrArg (rr k) q_mul_T
    change rr k (q * AddMonoidAlgebra.single 1 1) = _ at h
    simp only [map_mul, rr, AddMonoidAlgebra.mapRingHom_single, map_one] at h
    change b*t = _ at h
    rw [mul_comm, h]
    simp only [map_sub, map_mul, map_add, map_one, map_pow, map_ofNat, Polynomial.toLaurent_X]
    change rr k (AddMonoidAlgebra.single 1 1) - 8 *
      (rr k (AddMonoidAlgebra.single 1 1)^2 + 1) = _
    simp only [rr, AddMonoidAlgebra.mapRingHom_single, map_one]
    change t - 8 * (t^2 + 1) = _
    have ht2 : t^2 = AddMonoidAlgebra.single 2 1 := by
      rw [pow_two]
      change AddMonoidAlgebra.single 1 1 * AddMonoidAlgebra.single 1 1 = _
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      rfl
    rw [ht2]
    change AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single 0 8 *
      (AddMonoidAlgebra.single 2 1 + AddMonoidAlgebra.single 0 1) = _
    rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    norm_num only [zero_add, mul_one]
    rw [sub_eq_add_neg, neg_add, ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
    abel
  rw [hB, D_add, D_add, D_single, D_single, D_single] at hE
  have hj : D (t*b) - t*b =
      AddMonoidAlgebra.single 2 (-8) + AddMonoidAlgebra.single 0 8 := by
    rw [hB, D_add, D_add, D_single, D_single, D_single]
    simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, one_mul, zero_mul,
      AddMonoidAlgebra.single_zero, add_zero]
    calc
      _ = (AddMonoidAlgebra.single (2:ℤ) ((2 : ZMod (2^k)) * -8) -
        AddMonoidAlgebra.single 2 (-8)) - AddMonoidAlgebra.single 0 (-8) := by abel
      _ = _ := by
        rw [sub_eq_add_neg, ← AddMonoidAlgebra.single_neg, sub_eq_add_neg,
          ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_add]
        simp only [neg_neg]
        congr 2
        ring
  rw [hB] at hj
  rw [D_add, D_add, D_single, D_single, D_single] at hj
  rwa [hj] at hE
noncomputable def E (z : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative R z

lemma E_coeff (z : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (E z) = (n : R) * PowerSeries.coeff n z := by
  cases n with
  | zero => simp [E, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n => rw [E, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

lemma E_add (x y : PowerSeries R) : E (x+y) = E x + E y := by
  simp only [E, map_add, mul_add]

lemma E_mul (x y : PowerSeries R) : E (x*y) = E x*y + x*E y := by
  simp only [E, Derivation.leibniz, smul_eq_mul]
  ring

noncomputable def e (a : Polynomial R) : Polynomial R := X * derivative a

lemma e_coe (a : Polynomial R) : polySeries R (e a) = E (polySeries R a) := by
  change ((e a : Polynomial R) : PowerSeries R) = E (a : PowerSeries R)
  simp only [e, E, Polynomial.coe_mul, Polynomial.coe_X, PowerSeries.derivative_coe]

noncomputable def ep (P : Polynomial (Polynomial R)) : Polynomial (Polynomial R) :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange e (by simp [e]) P.toFinsupp.coeff))

@[simp] lemma ep_coeff (P : Polynomial (Polynomial R)) (i : ℕ) :
    (ep P).coeff i = e (P.coeff i) := rfl

lemma ep_add (P Q : Polynomial (Polynomial R)) : ep (P+Q) = ep P + ep Q := by
  ext i
  simp [e, mul_add]

lemma ep_mono (i : ℕ) (a : Polynomial R) : ep (monomial i a) = monomial i (e a) := by
  ext j
  by_cases h : i = j <;> simp [Polynomial.coeff_monomial, h, e]

lemma E_pow (z : PowerSeries R) (n : ℕ) :
    E (z^n) = (n : PowerSeries R) * z^(n-1) * E z := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ z (n+1), E_mul, ih, Nat.cast_succ]
      simp only [Nat.succ_sub_one]
      rw [pow_succ z n]
      push_cast
      ring

lemma eval_E (P : Polynomial (Polynomial R)) (z : PowerSeries R) :
    E (P.eval₂ (polySeries R) z) =
      (ep P).eval₂ (polySeries R) z + P.derivative.eval₂ (polySeries R) z * E z := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [eval₂_add, E_add, hp, hq, ep_add, map_add, add_mul]; abel
  | monomial n a =>
    rw [eval₂_monomial, E_mul, ← e_coe, E_pow, ep_mono, eval₂_monomial,
      Polynomial.derivative_monomial, eval₂_monomial, map_mul, map_natCast]
    ring

noncomputable def B : Polynomial R := C (-8) * X^2 + X + C (-8)
noncomputable def J : Polynomial R := C (-8) * X^2 + C 8
noncomputable def A : Polynomial R := B+B

lemma lead_mul (x y : PowerSeries R) (m n : ℕ)
    (hx : ∀ i < m, PowerSeries.coeff i x = 0)
    (hy : ∀ i < n, PowerSeries.coeff i y = 0) :
    PowerSeries.coeff (m+n) (x*y) = PowerSeries.coeff m x * PowerSeries.coeff n y := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_single (m,n)
  · intro ij hij hne
    obtain ⟨i,j⟩ := ij
    have hij' : i+j=m+n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i < m
    · simp [hx i hi]
    · have hj : j < n := by
        by_contra hn
        have hi' : i = m := by omega
        have hj' : j = n := by omega
        exact hne (by simp [hi', hj'])
      simp [hy j hj]
  · simp

lemma low_mul (x y : PowerSeries R) (m n k : ℕ) (hk : k < m+n)
    (hx : ∀ i < m, PowerSeries.coeff i x = 0)
    (hy : ∀ i < n, PowerSeries.coeff i y = 0) :
    PowerSeries.coeff k (x*y) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : ij.1 < m
  · simp [hx _ hi]
  · have hj : ij.2 < n := by omega
    simp [hy _ hj]

lemma lowest (z : PowerSeries R) (hz : z ≠ 0) :
    ∃ n : ℕ, PowerSeries.coeff n z ≠ 0 ∧ ∀ i < n, PowerSeries.coeff i z = 0 := by
  refine ⟨z.order.toNat, PowerSeries.coeff_order hz, ?_⟩
  have h := ENat.coe_toNat (ne_of_lt (PowerSeries.order_finite_iff_ne_zero.mpr hz))
  intro i hi
  apply PowerSeries.coeff_of_lt_order
  rw [← h]
  exact_mod_cast hi

lemma coeff_A0 : PowerSeries.coeff 0 (polySeries R A) = -16 := by
  change PowerSeries.coeff 0 (A : PowerSeries R) = _
  rw [Polynomial.coeff_coe]
  norm_num [A,B, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]

lemma coeff_J0 : PowerSeries.coeff 0 (polySeries R J) = 8 := by
  change PowerSeries.coeff 0 (J : PowerSeries R) = _
  rw [Polynomial.coeff_coe]
  simp [J, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

lemma homogeneous (d z : PowerSeries R) (hd : d ≠ 0)
    (h : polySeries R A * (d * E z - E d * z) = polySeries R J * (d*z)) : z = 0 := by
  by_contra hz
  obtain ⟨m, hm, hml⟩ := lowest d hd
  obtain ⟨n, hn, hnl⟩ := lowest z hz
  have hde : ∀ i < m, PowerSeries.coeff i (E d) = 0 := by
    intro i hi; simp [E_coeff, hml i hi]
  have hze : ∀ i < n, PowerSeries.coeff i (E z) = 0 := by
    intro i hi; simp [E_coeff, hnl i hi]
  have hl : ∀ i < m+n, PowerSeries.coeff i (d * E z - E d * z) = 0 := by
    intro i hi
    rw [map_sub, low_mul _ _ m n i hi hml hze, low_mul _ _ m n i hi hde hnl, sub_zero]
  have hh := congrArg (PowerSeries.coeff (0+(m+n))) h
  rw [lead_mul _ _ 0 (m+n) (by simp) hl,
    lead_mul _ _ 0 (m+n) (by simp) (fun i hi => low_mul _ _ m n i hi hml hnl),
    coeff_A0, coeff_J0, map_sub, lead_mul _ _ m n hml hze, lead_mul _ _ m n hde hnl,
    lead_mul _ _ m n hml hnl, E_coeff, E_coeff] at hh
  have hh' : (8 * ((2 : R) * (m : R) - 2 * (n : R) - 1)) *
      (PowerSeries.coeff m d * PowerSeries.coeff n z) = 0 := by
    linear_combination hh
  have hmn : (2 : R) * (m : R) - 2 * (n : R) - 1 ≠ 0 := by
    exact_mod_cast (show (2 : ℤ) * (m : ℤ) - 2 * (n : ℤ) - 1 ≠ 0 by omega)
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hmn) (mul_ne_zero hm hn)) hh'

lemma polySeries_inj : Function.Injective (polySeries R) := by
  intro a b h
  ext i
  have hh := congrArg (PowerSeries.coeff i) h
  change PowerSeries.coeff i (a : PowerSeries R) = PowerSeries.coeff i (b : PowerSeries R) at hh
  simpa only [Polynomial.coeff_coe] using hh

lemma g_rational (H : Polynomial R) (hg : polySeries R A * E g = polySeries R J * g + polySeries R H)
    (halg : ∃ P : Polynomial (Polynomial R), P ≠ 0 ∧ P.eval₂ (polySeries R) g = 0) :
    ∃ a b : Polynomial R, b ≠ 0 ∧ polySeries R b * g = polySeries R a := by
  classical
  let S (n : ℕ) := ∃ P : Polynomial (Polynomial R),
    P ≠ 0 ∧ P.eval₂ (polySeries R) g = 0 ∧ P.natDegree = n
  have hS : ∃ n, S n := by obtain ⟨P,hP,h⟩ := halg; exact ⟨_,P,hP,h,rfl⟩
  let n := Nat.find hS
  obtain ⟨P,hP,hPg,hn⟩ := Nat.find_spec hS
  have hn0 : n ≠ 0 := by
    intro hz
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (hn.trans hz)
    rw [← hc, eval₂_C] at hPg
    exact hP (by rw [← hc, show c = 0 from polySeries_inj (hPg.trans (map_zero _).symm), C_0])
  let d := P.coeff n
  have hd : d ≠ 0 := by
    change P.coeff n ≠ 0
    change P.coeff (Nat.find hS) ≠ 0
    rw [← hn]
    exact leadingCoeff_ne_zero.mpr hP
  let W := C A * ep P + C J * (X * P.derivative) + C H * P.derivative
  have hWg : W.eval₂ (polySeries R) g = 0 := by
    have hh := eval_E P g
    rw [hPg, show E 0 = 0 by simp [E]] at hh
    simp only [W, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
    linear_combination polySeries R A * hh.symm + P.derivative.eval₂ (polySeries R) g * (-hg)
  have hW (i : ℕ) :
      W.coeff i = A * e (P.coeff i) + J * (i : Polynomial R) * P.coeff i +
        H * ((i+1 : ℕ) : Polynomial R) * P.coeff (i+1) := by
    have hx : (X * P.derivative).coeff i = (i : Polynomial R) * P.coeff i := by
      cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
    simp only [W, coeff_add, coeff_C_mul, ep_coeff, hx, coeff_derivative, Nat.cast_succ]
    ring
  let c := A * e d + J * (n : Polynomial R) * d
  let K := C d * W - C c * P
  have hKg : K.eval₂ (polySeries R) g = 0 := by
    simp [K, eval₂_mul, hPg, hWg]
  have hKn (i : ℕ) (hi : n ≤ i) : K.coeff i = 0 := by
    simp only [K, coeff_sub, coeff_C_mul, hW]
    have hi' : P.coeff (i+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hi', mul_zero, add_zero]
    rcases eq_or_lt_of_le hi with rfl | hi
    · change d*c-c*d=0
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
      simp [e]
  have hK : K = 0 := by
    by_contra hz
    have hl := natDegree_le_iff_coeff_eq_zero.mpr
      (show ∀ i, n-1 < i → K.coeff i = 0 from fun i hi => hKn i (by omega))
    have hh : S K.natDegree := ⟨K,hz,hKg,rfl⟩
    have hm := Nat.find_min' hS hh
    change n ≤ K.natDegree at hm
    omega
  let v := P.coeff (n-1)
  have hv := congrArg (fun Q : Polynomial (Polynomial R) => Q.coeff (n-1)) hK
  change K.coeff (n-1) = 0 at hv
  simp only [K, coeff_sub, coeff_C_mul, hW, show n-1+1=n by omega] at hv
  change d * (A * e v + J * ((n-1 : ℕ) : Polynomial R) * v + H * (n : Polynomial R) * d) -
      c*v = 0 at hv
  have he := congrArg (polySeries R) hv
  simp only [c, map_add, map_sub, map_mul, map_zero, map_natCast, e_coe] at he
  have hn' : (((n-1 : ℕ) : ℕ) : PowerSeries R) = (n : PowerSeries R)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn'] at he
  let z := (n : PowerSeries R) * polySeries R d * g + polySeries R v
  have hEd : E ((n : PowerSeries R)) = 0 := by simp [E]
  have hz : polySeries R A * (polySeries R d * E z - E (polySeries R d) * z) =
      polySeries R J * (polySeries R d * z) := by
    simp only [z, E_add, E_mul, hEd, zero_mul, zero_add]
    linear_combination he + (n : PowerSeries R) * (polySeries R d)^2 * hg
  have hz0 := homogeneous (polySeries R d) z
    (fun h => hd (polySeries_inj (h.trans (map_zero _).symm))) hz
  refine ⟨-v, (n : Polynomial R)*d, mul_ne_zero (by exact_mod_cast hn0) hd, ?_⟩
  simp only [map_mul, map_natCast, map_neg]
  exact eq_neg_of_add_eq_zero_left hz0
lemma g_ode : ∃ H : Polynomial R,
    polySeries R A * E g = polySeries R J * g + polySeries R H := by
  let z := polySeries R A * E g - polySeries R J * g
  let H := C (PowerSeries.coeff 0 z) + C (PowerSeries.coeff 1 z) * X
  refine ⟨H, (sub_eq_iff_eq_add.mp ?_).trans (add_comm _ _)⟩
  change z = polySeries R H
  have hz (n : ℕ) : PowerSeries.coeff (n+2) z = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    have hh := congrArg (fun x : LaurentPolynomial (ZMod (2^k)) => x.coeff ((n:ℤ)+2)) (stage_diff k)
    simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, shift, D_coeff] at hh
    have h0 : (n : ℤ)+2-2 = (n:ℤ) := by omega
    have h1 : (n : ℤ)+2-1 = ((n+1:ℕ):ℤ) := by push_cast; ring
    have h2 : (n : ℤ)+2-0 = ((n+2:ℕ):ℤ) := by push_cast; ring
    rw [h0,h1,h2] at hh
    have red (j : ℕ) : PadicInt.toZModPow k (PowerSeries.coeff j g) = (f k).coeff (j:ℤ) :=
      (series_red ⟨positivePart f, pos_compat⟩ k j).trans (pos_coeff (f k) j)
    change PadicInt.toZModPow k (PowerSeries.coeff (n+2) z) = PadicInt.toZModPow k 0
    have hB : polySeries R B = PowerSeries.C (-8) * PowerSeries.X^2 +
        PowerSeries.X + PowerSeries.C (-8) := by
      change ((B : Polynomial R) : PowerSeries R) = _
      simp [B]
    have hJ : polySeries R J = PowerSeries.C (-8) * PowerSeries.X^2 + PowerSeries.C 8 := by
      change ((J : Polynomial R) : PowerSeries R) = _
      simp [J]
    simp only [z, A, map_add, hB, hJ, add_mul, map_sub]
    simp only [add_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_succ_X_mul, E_coeff]
    simp only [map_mul, map_neg, map_ofNat, map_natCast, red, Int.cast_natCast, one_mul, map_zero] at hh ⊢
    linear_combination hh
  apply PowerSeries.ext
  intro i
  change PowerSeries.coeff i z = PowerSeries.coeff i (H : PowerSeries R)
  rw [Polynomial.coeff_coe]
  rcases i with _ | _ | n
  · simp [H, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  · simp [H, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  · rw [hz]
    simp [H, Polynomial.coeff_C_mul, Polynomial.coeff_X]

def negExp : ℤ →+ ℤ where
  toFun i := -i
  map_zero' := neg_zero
  map_add' := neg_add

def natExp : ℕ →+ ℤ where
  toFun n := n
  map_zero' := Int.ofNat_zero
  map_add' := Int.natCast_add

noncomputable def rev (S : Type) [Semiring S] : LaurentPolynomial S →+* LaurentPolynomial S :=
  AddMonoidAlgebra.mapDomainRingHom S negExp

noncomputable def emb (S : Type) [Semiring S] : AddMonoidAlgebra S ℕ →+* LaurentPolynomial S :=
  AddMonoidAlgebra.mapDomainRingHom S natExp

lemma rev_coeff {S : Type} [Semiring S] (a : LaurentPolynomial S) (i : ℤ) :
    (rev S a).coeff i = a.coeff (-i) := by
  have h := Finsupp.mapDomain_apply (f := (negExp : ℤ → ℤ)) neg_injective a.coeff (-i)
  change (Finsupp.mapDomain (negExp : ℤ → ℤ) a.coeff) i = _
  simpa only [negExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, neg_neg] using h

lemma emb_coeff {S : Type} [Semiring S] (a : AddMonoidAlgebra S ℕ) (n : ℕ) :
    (emb S a).coeff (n:ℤ) = a.coeff n :=
  Finsupp.mapDomain_apply (f := (natExp : ℕ → ℤ)) Int.ofNat_injective a.coeff n

lemma emb_neg {S : Type} [Semiring S] (a : AddMonoidAlgebra S ℕ) (i : ℤ) (hi : i < 0) :
    (emb S a).coeff i = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨n, hn⟩
  change (n:ℤ) = i at hn
  omega

lemma rev_f (k : ℕ) : rev _ (f k) = f k := by
  have hu (n : ℕ) : rev _ (rr k (u n)) = rr k (u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hv : rev _ (rr k v) = rr k v := by
        unfold v
        change rev _ ((rr k) (AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1)) = _
        simp only [rr, map_add, AddMonoidAlgebra.mapRingHom_single, map_one]
        change AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain negExp (Finsupp.single 1 1)) +
          AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain negExp (Finsupp.single (-1) 1)) = _
        simp only [Finsupp.mapDomain_single]
        change AddMonoidAlgebra.single (-1) (1 : ZMod (2^k)) +
          AddMonoidAlgebra.single 1 1 = AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1
        exact add_comm _ _
      simp only [u, map_sub, map_neg, map_mul, map_ofNat, map_pow, hv, ih]
  simp only [f, map_add, map_one, map_mul, map_ofNat, hu]

lemma emb_reduce (a : U) (k : ℕ) :
    emb _ (reduce 2 ℕ a k) = reduce 2 ℤ (emb R a) k := by
  ext i
  change (emb _ (reduce 2 ℕ a k)).coeff i = PadicInt.toZModPow k ((emb R a).coeff i)
  cases i with
  | ofNat n =>
    change (emb _ (reduce 2 ℕ a k)).coeff (n:ℤ) =
      PadicInt.toZModPow k ((emb R a).coeff (n:ℤ))
    rw [emb_coeff, emb_coeff]
    rfl
  | negSucc n => rw [emb_neg _ _ (by omega), emb_neg _ _ (by omega), map_zero]

lemma rev_reduce (a : L) (k : ℕ) :
    rev _ (reduce 2 ℤ a k) = reduce 2 ℤ (rev R a) k := by
  ext i
  rw [rev_coeff]
  change PadicInt.toZModPow k (a.coeff (-i)) = PadicInt.toZModPow k ((rev R a).coeff i)
  rw [rev_coeff]

lemma f_split (k : ℕ) :
    f k = emb _ (positivePart f k) + rev _ (emb _ (positivePart f k)) -
      AddMonoidAlgebra.single 0 ((f k).coeff 0) := by
  have hv (i : ℤ) : (f k).coeff (-i) = (f k).coeff i := by
    rw [← rev_coeff, rev_f]
  ext i
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, rev_coeff, AddMonoidAlgebra.coeff_single]
  by_cases h : i = 0
  · subst i
    change (f k).coeff 0 =
      (emb _ (positivePart f k)).coeff (0:ℕ) + (emb _ (positivePart f k)).coeff (0:ℕ) -
        Finsupp.single 0 ((f k).coeff 0) 0
    rw [emb_coeff, Finsupp.single_eq_same]
    change _ = (f k).coeff 0 + (f k).coeff 0 - (f k).coeff 0
    ring
  · rw [Finsupp.single_eq_of_ne h, sub_zero]
    cases i with
    | ofNat n =>
      change _ = (emb _ (positivePart f k)).coeff (n:ℤ) + (emb _ (positivePart f k)).coeff (-(n:ℤ))
      have hn : (n : ℤ) ≠ 0 := h
      have hh : -(n:ℤ) < 0 := by have hi : 0 ≤ (n:ℤ) := Int.natCast_nonneg n; omega
      rw [emb_coeff, emb_neg _ _ hh, add_zero]
      exact (pos_coeff (f k) n).symm
    | negSucc n =>
      rw [emb_neg _ _ (by omega), zero_add]
      change _ = (emb _ (positivePart f k)).coeff ((n+1:ℕ):ℤ)
      rw [emb_coeff]
      exact (hv (Int.negSucc n)).symm

lemma g_not_rational (a b : Polynomial R) (hb : b ≠ 0)
    (h : polySeries R b * g = polySeries R a) : False := by
  let a' : L := emb R a.toFinsupp
  let b' : L := emb R b.toFinsupp
  have hb' : b' ≠ 0 := by
    intro hz
    apply hb
    ext n
    have hh := congrArg (fun x : L => x.coeff (n:ℤ)) hz
    change (emb R b.toFinsupp).coeff (n:ℤ) = 0 at hh
    rwa [emb_coeff] at hh
  have hc : rev R b' ≠ 0 := by
    intro hz
    apply hb'
    ext i
    have hh := congrArg (fun x : L => x.coeff (-i)) hz
    rw [rev_coeff, neg_neg] at hh
    exact hh
  let c : L := AddMonoidAlgebra.single 0 (PowerSeries.coeff 0 g)
  apply f_not_rational (rev R b' * a' + b' * rev R a' - (b' * rev R b') * c)
    (b' * rev R b') (mul_ne_zero hb' hc)
  funext k
  have hs : reduce 2 ℕ b.toFinsupp k * positivePart f k = reduce 2 ℕ a.toFinsupp k := by
    have hh := congrArg (PowerSeries.map (PadicInt.toZModPow k)) h
    change PowerSeries.map (PadicInt.toZModPow k) (asSeries R b.toFinsupp * g) =
      PowerSeries.map (PadicInt.toZModPow k) (asSeries R a.toFinsupp) at hh
    rw [← series_reduce, ← series_reduce, map_mul, series_map, series_map] at hh
    unfold g at hh
    rw [series_map, ← map_mul] at hh
    ext i
    exact (asSeries_coeff _ _ i).symm.trans
      ((congrArg (PowerSeries.coeff i) hh).trans (asSeries_coeff _ _ i))
  have hs' := congrArg (emb (ZMod (2^k))) hs
  rw [map_mul, emb_reduce, emb_reduce] at hs'
  have ht := congrArg (rev (ZMod (2^k))) hs'
  rw [map_mul, rev_reduce, rev_reduce] at ht
  have hck : reduce 2 ℤ c k = AddMonoidAlgebra.single 0 ((f k).coeff 0) := by
    change rr k c = _
    simp only [c, rr, AddMonoidAlgebra.mapRingHom_single]
    exact congrArg (AddMonoidAlgebra.single 0) (series_red ⟨positivePart f,pos_compat⟩ k 0)
  change reduce 2 ℤ (b' * rev R b') k * f k = _
  simp only [map_add, map_sub, map_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [f_split k, ← hck]
  change reduce 2 ℤ b' k * reduce 2 ℤ (rev R b') k * _ = _
  linear_combination reduce 2 ℤ (rev R b') k * hs' + reduce 2 ℤ b' k * ht

end MO235248

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235248.main) := by
  intro h
  open MO235248 in
  have ha := g_alg (h 2 f f_hensel)
  open MO235248 in
  obtain ⟨H,hH⟩ := g_ode
  open MO235248 in
  obtain ⟨a,b,hb,hab⟩ := g_rational H hH ha
  exact MO235248.g_not_rational a b hb hab
