import OMAReductions.R_mse_3925067_R1_H2_R1
import Mathlib

/-!
When the automorphism group is isomorphic to the additive reals, every
automorphism fixes the torsion of the group. Characters into the divisible
primary component detect displacements of infinite order in the abelianization.
The difference of the displacements of an automorphism and its inverse then
generates, as the automorphism and the argument vary, a divisible central
subgroup containing the commutators. This subgroup gives an involution by
exchanging the coordinates of a subgroup of the direct square.
-/

namespace OMA.Mse3925067DivisibleTorsion

open scoped commutatorElement IsMulCommutative
open OMA.R_mse_3925067_R1 (aut_comm aut_torsionfree comm_central not_abelian quot_torsionfree)

variable {G : Type} [Group G]

private theorem isCentral {x : G} (hx : x ∈ Subgroup.center G) (y : G) : Commute x y :=
  (Subgroup.mem_center_iff.mp hx y).symm

private theorem commutatorCentral (e : MulAut G ≃* Multiplicative ℝ) (x y : G) :
    ⁅x, y⁆ ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun z => (comm_central e x y z).symm

private theorem commutator_le_center (e : MulAut G ≃* Multiplicative ℝ) :
    commutator G ≤ Subgroup.center G :=
  Subgroup.commutator_le.mpr fun x _ y _ => commutatorCentral e x y

private theorem central_of_pow (e : MulAut G ≃* Multiplicative ℝ)
    {x : G} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ Subgroup.center G) : x ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun y => (quot_torsionfree e x n hn (isCentral h) y).symm

private theorem torsion_central (e : MulAut G ≃* Multiplicative ℝ)
    {x : G} (hx : IsOfFinOrder x) : x ∈ Subgroup.center G := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact central_of_pow e hn (h ▸ (Subgroup.center G).one_mem)

private abbrev centralCommGroup (D : Subgroup G) (hD : D ≤ Subgroup.center G) : CommGroup D :=
  { (inferInstance : Group D) with
    mul_comm := fun x y => Subtype.ext (isCentral (hD x.property) y).eq }

private theorem commutator_mul_left (e : MulAut G ≃* Multiplicative ℝ) (x y z : G) :
    ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
    (isCentral (commutatorCentral e y z) x).symm.eq]
  have h := (isCentral (commutatorCentral e x z) ⁅y, z⁆).eq
  calc
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by group
    _ = _ := h.symm

private theorem commutator_mul_right (e : MulAut G ≃* Multiplicative ℝ) (x y z : G) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y⁆ y,
    (isCentral (commutatorCentral e x z) y).symm.eq]
  group

private theorem commutator_inv_left (e : MulAut G ≃* Multiplicative ℝ) (x y : G) :
    ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← commutator_mul_left e, inv_mul_cancel, commutatorElement_one_left]

private theorem commutator_inv_right (e : MulAut G ≃* Multiplicative ℝ) (x y : G) :
    ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← commutator_mul_right e, inv_mul_cancel, commutatorElement_one_right]

private theorem center_power_surjective (e : MulAut G ≃* Multiplicative ℝ)
    {n : ℕ} (hn : 0 < n) (h : Function.Surjective (fun a : Abelianization G => a ^ n)) :
    Function.Surjective (fun z : Subgroup.center G => z ^ n) := by
  let C := commutator G
  let : CommGroup C := centralCommGroup C (commutator_le_center e)
  let roots : C →* C := powMonoidHom n
  have hc : C ≤ roots.range.map C.subtype := by
    refine Subgroup.commutator_le.mpr fun x _ y _ => ?_
    let c : G →* C :=
      { toFun := fun z => ⟨⁅z, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top z)
          (Subgroup.mem_top y)⟩
        map_one' := Subtype.ext (commutatorElement_one_left y)
        map_mul' := fun a b => Subtype.ext (commutator_mul_left e a b y) }
    obtain ⟨a, ha⟩ := h (Abelianization.of x)
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective (s := commutator G) a
    change (Abelianization.of z) ^ n = Abelianization.of x at ha
    have hz : (c z) ^ n = c x := by
      simpa only [map_pow, Abelianization.lift_apply_of] using
        congrArg (Abelianization.lift c) ha
    exact Subgroup.mem_map.mpr ⟨c x, ⟨c z, hz⟩, rfl⟩
  intro z
  obtain ⟨a, ha⟩ := h (Abelianization.of (z : G))
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := commutator G) a
  change (Abelianization.of x) ^ n = Abelianization.of (z : G) at ha
  have hC : x ^ n * (z : G)⁻¹ ∈ C := by
    change x ^ n * (z : G)⁻¹ ∈ commutator G
    rw [← Abelianization.ker_of G, MonoidHom.mem_ker, map_mul, map_inv, map_pow, ha,
      mul_inv_cancel]
  have hZ := commutator_le_center e hC
  have hx : x ∈ Subgroup.center G :=
    central_of_pow e hn (show x ^ n ∈ Subgroup.center G from by
      simpa using (Subgroup.center G).mul_mem hZ z.property)
  obtain ⟨c, ⟨w, hw⟩, hc'⟩ := Subgroup.mem_map.mp (hc hC)
  have he : (w : G) ^ n = x ^ n * (z : G)⁻¹ := by
    exact (congrArg Subtype.val hw).trans hc'
  let u : Subgroup.center G := ⟨w, commutator_le_center e w.property⟩
  refine ⟨⟨x, hx⟩ * u⁻¹, Subtype.ext ?_⟩
  change (x * (w : G)⁻¹) ^ n = (z : G)
  rw [(isCentral (commutator_le_center e w.property) x).symm.inv_right.mul_pow, inv_pow, he]
  rw [mul_inv_rev, inv_inv, ← mul_assoc, (isCentral z.property (x ^ n)).symm.eq,
    mul_assoc, mul_inv_cancel, mul_one]

private theorem aut_power_surjective (e : MulAut G ≃* Multiplicative ℝ)
    {n : ℕ} (hn : 0 < n) (α : MulAut G) : ∃ β : MulAut G, β ^ n = α := by
  let r : ℝ := (e α).toAdd / (n : ℝ)
  refine ⟨e.symm (Multiplicative.ofAdd r), e.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, nsmul_eq_mul]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (n : ℝ) * ((e α).toAdd / (n : ℝ)) = (e α).toAdd
  field_simp

-- Extension from divisible groups, using the construction in mo-461547.
private theorem extendHom {A B D : Type} [CommGroup A] [CommGroup B] [CommGroup D]
    (hd : ∀ n : ℕ, 0 < n → Function.Surjective (fun d : D => d ^ n))
    (f : A →* B) (g : A →* D) (h : f.ker ≤ g.ker) :
    ∃ k : B →* D, ∀ a, k (f a) = g a := by
  let : DivisibleBy (Additive D) ℕ :=
    divisibleByOfSMulRightSurj (Additive D) ℕ (fun hn a => hd _ (Nat.pos_of_ne_zero hn) a)
  let : DivisibleBy (Additive D) ℤ := AddGroup.divisibleByIntOfDivisibleByNat (Additive D)
  let i := MonoidHom.toAdditive (QuotientGroup.kerLift f)
  let g' := MonoidHom.toAdditive (QuotientGroup.lift f.ker g h)
  obtain ⟨k, hk⟩ := (Module.Baer.of_divisible (Additive D)).extension_property_addMonoidHom
    i (QuotientGroup.kerLift_injective f) g'
  exact ⟨MonoidHom.toAdditive.symm k,
    fun a => DFunLike.congr_fun hk (Additive.ofMul (QuotientGroup.mk a))⟩

private theorem characterAtInfiniteOrder {A D : Type} [CommGroup A] [CommGroup D]
    (hd : ∀ n : ℕ, 0 < n → Function.Surjective (fun d : D => d ^ n))
    {a : A} (ha : ¬ IsOfFinOrder a) (d : D) : ∃ f : A →* D, f a = d := by
  let f := zpowersHom A a
  let g := zpowersHom D d
  have hker : f.ker ≤ g.ker := by
    intro k hk
    have h : a ^ k.toAdd = 1 := hk
    have hz : orderOf a = 0 := orderOf_eq_zero_iff.mpr ha
    have hk0 : k.toAdd = 0 := by
      have hh := orderOf_dvd_iff_zpow_eq_one.mpr h
      simpa [hz] using hh
    change d ^ k.toAdd = 1
    rw [hk0, zpow_zero]
  obtain ⟨φ, hφ⟩ := extendHom hd f g hker
  exact ⟨φ, by simpa [f, g, zpowersHom] using hφ (Multiplicative.ofAdd (1 : ℤ))⟩

-- Centrality of the displacement follows by conjugating inner automorphisms
-- as in mse-3925067.R1.H1.R1.
private theorem displacement_central (e : MulAut G ≃* Multiplicative ℝ)
    (α : MulAut G) (x : G) : α x * x⁻¹ ∈ Subgroup.center G := by
  have h (y : G) : x * y * x⁻¹ = α x * y * (α x)⁻¹ := by
    have H := congrArg (fun f : MulAut G => f (α.symm y)) (aut_comm e (MulAut.conj x) α)
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
      MulEquiv.apply_symm_apply] using H
  apply Subgroup.mem_center_iff.mpr
  intro y
  have he : y = (α x * x⁻¹) * y * (α x * x⁻¹)⁻¹ := by
    calc
      y = x * (x⁻¹ * y * x) * x⁻¹ := by group
      _ = α x * (x⁻¹ * y * x) * (α x)⁻¹ := h _
      _ = _ := by group
  exact (mul_inv_eq_iff_eq_mul.mp he.symm).symm

-- The square-zero central twist and the characters modulo a prime are from
-- mse-3925067.R1.H2.R1.
private def twist (τ : G →* G) (hc : ∀ x, τ x ∈ Subgroup.center G)
    (hzero : ∀ x, τ (τ x) = 1) : MulAut G where
  toFun x := x * τ x
  invFun x := x * (τ x)⁻¹
  left_inv x := by simp [hzero]
  right_inv x := by simp [hzero]
  map_mul' x y := by
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc y, ← (isCentral (hc x) y).eq, mul_assoc]

private theorem twist_pow (τ : G →* G) (hc : ∀ x, τ x ∈ Subgroup.center G)
    (hzero : ∀ x, τ (τ x) = 1) (k : ℕ) (x : G) :
    (twist τ hc hzero ^ k) x = x * (τ x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    change (x * (τ x) ^ k) * τ (x * (τ x) ^ k) = x * (τ x) ^ (k + 1)
    simp [hzero, pow_succ, mul_assoc]

private theorem twist_intertwines (e : MulAut G ≃* Multiplicative ℝ)
    (τ : G →* G) (hc : ∀ x, τ x ∈ Subgroup.center G)
    (hzero : ∀ x, τ (τ x) = 1) (α : MulAut G) (x : G) :
    α (τ x) = τ (α x) := by
  have h := congrArg (fun f : MulAut G => f x) (aut_comm e α (twist τ hc hzero))
  change α (x * τ x) = α x * τ (α x) at h
  rw [map_mul] at h
  exact mul_left_cancel h

private theorem additiveDualOne (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : ∃ f : V →+ F, f v = 1 := by
  obtain ⟨dual, hdual⟩ := Module.Projective.exists_dual_eq_one F hv
  exact ⟨dual.toAddMonoidHom, hdual⟩

private theorem characterOfNonsurj (p : ℕ) [Fact p.Prime]
    (hn : ¬ Function.Surjective (fun x : Abelianization G => x ^ p)) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (x : G), χ x = Multiplicative.ofAdd 1 := by
  classical
  let A := Additive (Abelianization G)
  let multiples := (nsmulAddMonoidHom (α := A) p).range
  let projection := QuotientAddGroup.mk' multiples
  let inst : Module (ZMod p) (A ⧸ multiples) :=
    QuotientAddGroup.zmodModule (n := p) (fun x => ⟨x, rfl⟩)
  obtain ⟨value, hvalue⟩ := not_forall.mp hn
  have hnonzero : projection (Additive.ofMul value) ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    exact hvalue ⟨Additive.toMul y, congrArg Additive.toMul hy⟩
  obtain ⟨dual, hdual⟩ := @additiveDualOne (ZMod p) (A ⧸ multiples) _ _ inst _ hnonzero
  let χ : G →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (dual (projection (Additive.ofMul (Abelianization.of x))))
      map_one' := by simp
      map_mul' := by intro x y; simp }
  have hs : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective (s := commutator G)
  obtain ⟨x, rfl⟩ := hs value
  exact ⟨χ, x, congrArg Multiplicative.ofAdd hdual⟩

private theorem cyclicExponent {p : ℕ} [Fact p.Prime] (c : Multiplicative (ZMod p)) :
    (Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd c).val = c := by
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow, nsmul_eq_mul]

private theorem characterNonzeroOnTorsion {p : ℕ} [hp : Fact p.Prime]
    (e : MulAut G ≃* Multiplicative ℝ) {t : G} (ho : orderOf t = p)
    (χ : G →* Multiplicative (ZMod p)) {x : G}
    (hx : χ x = Multiplicative.ofAdd 1) : χ t ≠ 1 := by
  intro hzero
  have hpow : t ^ p = 1 := ho ▸ pow_orderOf_eq_one t
  have ht := torsion_central e (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.out.pos, hpow⟩)
  let s : Multiplicative (ZMod p) →* G :=
    { toFun := fun c => t ^ (Multiplicative.toAdd c).val
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        simpa only [ho] using pow_mod_orderOf t ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) }
  have hs : s (Multiplicative.ofAdd 1) = t := by
    change t ^ (1 : ZMod p).val = t
    rw [ZMod.val_one'' hp.out.ne_one, pow_one]
  let τ := s.comp χ
  have hc (y : G) : τ y ∈ Subgroup.center G := (Subgroup.center G).pow_mem ht _
  have hz (y : G) : τ (τ y) = 1 := by
    change s (χ (s (χ y))) = 1
    have h (c : Multiplicative (ZMod p)) : χ (s c) = 1 := by
      rw [← cyclicExponent c, map_pow, map_pow, hs, hzero, one_pow]
    rw [h, map_one]
  have hex (y : G) : (τ y) ^ p = 1 := by
    change (t ^ (Multiplicative.toAdd (χ y)).val) ^ p = 1
    rw [pow_right_comm, hpow, one_pow]
  have htw : twist τ hc hz ^ p = 1 := MulEquiv.ext fun y => by
    rw [twist_pow, hex, mul_one, MulAut.one_apply]
  have he := aut_torsionfree e _ p hp.out.pos htw
  have hh := congrArg (fun f : MulAut G => f x) he
  change x * τ x = x at hh
  have htx : τ x = 1 := mul_left_cancel (hh.trans (mul_one x).symm)
  change s (χ x) = 1 at htx
  rw [hx, hs] at htx
  exact hp.out.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr htx))

private def primary (G : Type) [Group G] (p : ℕ) : Subgroup G :=
  (CommGroup.primaryComponent (Subgroup.center G) p).map (Subgroup.center G).subtype

private theorem mem_primary {p : ℕ} {x : G} :
    x ∈ primary G p ↔ x ∈ Subgroup.center G ∧ ∃ k : ℕ, x ^ (p ^ k) = 1 := by
  change (∃ z : Subgroup.center G, z ∈ CommGroup.primaryComponent (Subgroup.center G) p ∧
    (z : G) = x) ↔ _
  constructor
  · rintro ⟨z, ⟨k, hk⟩, rfl⟩
    exact ⟨z.property, k, congrArg Subtype.val hk⟩
  · rintro ⟨hz, k, hk⟩
    exact ⟨⟨x, hz⟩, ⟨k, Subtype.ext hk⟩, rfl⟩

private instance (p : ℕ) : CommGroup (primary G p) :=
  centralCommGroup (primary G p) (fun _ hx => (mem_primary.mp hx).1)

private instance (p : ℕ) : (primary G p).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro α x hx
  obtain ⟨hZ, k, hk⟩ := mem_primary.mp hx
  exact mem_primary.mpr ⟨(Subgroup.centerCongr α ⟨x, hZ⟩).property, k,
    by rw [← map_pow, hk, map_one]⟩

private theorem primary_isPGroup (p : ℕ) : IsPGroup p (primary G p) := by
  intro x
  obtain ⟨_, k, hk⟩ := mem_primary.mp x.property
  exact ⟨k, Subtype.ext hk⟩

private theorem primary_divisible (e : MulAut G ≃* Multiplicative ℝ) {p : ℕ}
    (hp : p.Prime) (hs : Function.Surjective (fun a : Abelianization G => a ^ p)) :
    ∀ n : ℕ, 0 < n → Function.Surjective (fun z : primary G p => z ^ n) := by
  have hpSurj : Function.Surjective (fun z : primary G p => z ^ p) := by
    intro z
    obtain ⟨hZ, k, hk⟩ := mem_primary.mp z.property
    obtain ⟨y, hy⟩ := center_power_surjective e hp.pos hs ⟨z, hZ⟩
    have hy' : (y : G) ^ p = (z : G) := congrArg Subtype.val hy
    refine ⟨⟨y, mem_primary.mpr ⟨y.property, k + 1, ?_⟩⟩, Subtype.ext hy'⟩
    rw [pow_succ', pow_mul, hy', hk]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨m, hm⟩ := h
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
      have hmn : m < n := by
        rw [hm]
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
      intro z
      obtain ⟨a, ha⟩ := ih m hmn hm0 z
      obtain ⟨b, hb⟩ := hpSurj a
      change a ^ m = z at ha
      change b ^ p = a at hb
      exact ⟨b, show b ^ n = z by rw [hm, pow_mul, hb, ha]⟩
    · exact ((primary_isPGroup (G := G) p).powEquiv (hp.coprime_iff_not_dvd.mpr h)).surjective

-- A twist through the central quotient can translate any chosen element of
-- a divisible central subgroup at a fixed noncentral element of G.
private theorem fixes_divisible_central (e : MulAut G ≃* Multiplicative ℝ)
    (D : Subgroup G) (hD : D ≤ Subgroup.center G)
    (hd : ∀ n : ℕ, 0 < n → Function.Surjective (fun d : D => d ^ n))
    (α : MulAut G) (d : D) : α d = (d : G) := by
  let : CommGroup D := centralCommGroup D hD
  let Z := Subgroup.center G
  let : IsMulCommutative (G ⧸ Z) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (commutator_le_center e)
  let π := QuotientGroup.mk' Z
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ Z := by
    by_contra! h
    exact not_abelian e (fun x y => (isCentral (h x) y).eq)
  have hInf : ¬ IsOfFinOrder (π x) := by
    intro h
    obtain ⟨n, hn, h⟩ := h.exists_pow_eq_one
    apply hx
    apply central_of_pow e hn
    apply (QuotientGroup.eq_one_iff (x ^ n)).mp
    change π (x ^ n) = 1
    rwa [map_pow]
  obtain ⟨f, hf⟩ := characterAtInfiniteOrder hd hInf d
  let τ := D.subtype.comp (f.comp π)
  have hc (y : G) : τ y ∈ Z := hD (f (π y)).property
  have hz (y : G) : τ (τ y) = 1 := by
    have h : π (τ y) = 1 := (QuotientGroup.eq_one_iff _).mpr (hc y)
    change (f (π (τ y)) : G) = 1
    simp [h]
  have hi : π (α x) = π x := by
    have h : π (α x * x⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (displacement_central e α x)
    simpa only [map_mul, map_inv, mul_inv_eq_one] using h
  have h := twist_intertwines e τ hc hz α x
  change α (f (π x) : G) = (f (π (α x)) : G) at h
  rwa [hi, hf] at h

private theorem fixes_primary (e : MulAut G ≃* Multiplicative ℝ) {p : ℕ}
    (hp : p.Prime) (α : MulAut G) (z : primary G p) : α z = (z : G) := by
  classical
  by_cases hs : Function.Surjective (fun a : Abelianization G => a ^ p)
  · exact fixes_divisible_central e _ (fun _ hz => (mem_primary.mp hz).1)
      (primary_divisible e hp hs) α z
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨χ, x, hx⟩ := characterOfNonsurj p hs
    have trivial (k : ℕ) (u : G) (hu : u ^ (p ^ k) = 1) (hχ : χ u = 1) : u = 1 := by
      induction k generalizing u with
      | zero => simpa using hu
      | succ k ih =>
        rw [pow_succ', pow_mul] at hu
        have hpow : u ^ p = 1 := ih _ hu (by rw [map_pow, hχ, one_pow])
        by_contra hne
        have ho := orderOf_eq_prime_iff.mpr ⟨hpow, hne⟩
        exact characterNonzeroOnTorsion e ho χ hx hχ
    let ψ := χ.comp (primary G p).subtype
    have hinj : Function.Injective ψ := by
      apply ψ.ker_eq_bot_iff.mp
      apply bot_unique
      intro u hu
      obtain ⟨_, k, hk⟩ := mem_primary.mp u.property
      have h : (u : G) = 1 := trivial k _ hk hu
      exact Subgroup.mem_bot.mpr (Subtype.ext h)
    let : Finite (primary G p) := Finite.of_injective ψ hinj
    let : Finite (MulAut (primary G p)) :=
      Finite.of_injective (fun f : MulAut (primary G p) => (f : primary G p → primary G p))
        (fun _ _ h => MulEquiv.ext (congrFun h))
    let : Fintype (MulAut (primary G p)) := Fintype.ofFinite _
    let n := Fintype.card (MulAut (primary G p))
    obtain ⟨β, hβ⟩ := aut_power_surjective e (n := n) Fintype.card_pos α
    let res := MulAut.characteristic (primary G p)
    have h : res α = 1 := by rw [← hβ, map_pow]; exact pow_card_eq_one
    exact congrArg (fun f : MulAut (primary G p) => (f z : G)) h

private theorem fixes_torsion (e : MulAut G ≃* Multiplicative ℝ)
    (α : MulAut G) {x : G} (hx : IsOfFinOrder x) : α x = x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  refine Nat.recOnPrimeCoprime (motive := fun n => 0 < n → ∀ x : G, x ^ n = 1 → α x = x)
    ?_ ?_ ?_ n hn x h
  · omega
  · intro p k hp hpos y hy
    have hZ := torsion_central e (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, hpos, hy⟩)
    exact fixes_primary e hp α ⟨y, mem_primary.mpr ⟨hZ, k, hy⟩⟩
  · intro a b ha hb hab iha ihb hpos y hy
    have hya : α (y ^ a) = y ^ a := ihb (by omega) _ (by rwa [← pow_mul])
    have hyb : α (y ^ b) = y ^ b := iha (by omega) _ (by rwa [← pow_mul, Nat.mul_comm b a])
    have hZ := torsion_central e (isOfFinOrder_iff_pow_eq_one.mpr ⟨a * b, hpos, hy⟩)
    let d := α y * y⁻¹
    have hcomm : Commute (α y) y⁻¹ := ((isCentral hZ (α y)).symm).inv_right
    have hda : d ^ a = 1 := by
      rw [show d ^ a = (α y * y⁻¹) ^ a from rfl, hcomm.mul_pow, inv_pow, ← map_pow, hya,
        mul_inv_cancel]
    have hdb : d ^ b = 1 := by
      rw [show d ^ b = (α y * y⁻¹) ^ b from rfl, hcomm.mul_pow, inv_pow, ← map_pow, hyb,
        mul_inv_cancel]
    have hd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hda) (orderOf_dvd_iff_pow_eq_one.mpr hdb)
    rw [hab.gcd_eq_one, Nat.dvd_one] at hd
    exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hd)

private def displacement (e : MulAut G ≃* Multiplicative ℝ) (α : MulAut G) :
    G →* Subgroup.center G where
  toFun x := ⟨α x * x⁻¹, displacement_central e α x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := by
    apply Subtype.ext
    let a := α x * x⁻¹
    let b := α y * y⁻¹
    change α (x * y) * (x * y)⁻¹ = a * b
    have hc : x * b = b * x := Subgroup.mem_center_iff.mp (displacement_central e α y) x
    calc
      α (x * y) * (x * y)⁻¹ = (a * x) * (b * y) * (x * y)⁻¹ := by
        simp [a, b, map_mul]
      _ = a * b := by
        rw [← mul_assoc (a * x) b y, mul_assoc a x b, hc]
        group

private theorem fixes_commutator (e : MulAut G ≃* Multiplicative ℝ)
    (α : MulAut G) {x : G} (hx : x ∈ commutator G) : α x = x := by
  have h : displacement e α x = 1 :=
    Abelianization.commutator_subset_ker (displacement e α) hx
  exact mul_inv_eq_one.mp (congrArg Subtype.val h)

-- Characters into the divisible primary component detect any displacement of
-- infinite order in the abelianization modulo its torsion.
private theorem displacement_torsion_in_abelianization (e : MulAut G ≃* Multiplicative ℝ)
    {p : ℕ} (hp : p.Prime) {t : G} (ht : orderOf t = p)
    (hs : Function.Surjective (fun a : Abelianization G => a ^ p))
    (α : MulAut G) (x : G) : IsOfFinOrder (Abelianization.of (α x * x⁻¹)) := by
  let A := Abelianization G
  let π := (QuotientGroup.mk' (CommGroup.torsion A)).comp (Abelianization.of : G →* A)
  have kill (y : G) (hy : IsOfFinOrder y) : π y = 1 := by
    obtain ⟨n, hn, h⟩ := hy.exists_pow_eq_one
    apply (QuotientGroup.eq_one_iff _).mpr
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, h, map_one]⟩
  let z := α x * x⁻¹
  by_contra hz
  have hinf : ¬ IsOfFinOrder (π z) := by
    intro h
    exact hz ((QuotientGroup.eq_one_iff _).mp ((isOfFinOrder_iff_eq_one _).mp h))
  have hpow : t ^ p = 1 := ht ▸ pow_orderOf_eq_one t
  have htc := torsion_central e (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hpow⟩)
  let d : primary G p := ⟨t, mem_primary.mpr ⟨htc, 1, by simpa using hpow⟩⟩
  obtain ⟨f, hf⟩ := characterAtInfiniteOrder (primary_divisible e hp hs) hinf d
  let τ := (primary G p).subtype.comp (f.comp π)
  have hc (y : G) : τ y ∈ Subgroup.center G := (mem_primary.mp (f (π y)).property).1
  have hfinite (y : G) : IsOfFinOrder (τ y) := by
    obtain ⟨_, k, hk⟩ := mem_primary.mp (f (π y)).property
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.pos _, hk⟩
  have hzero (y : G) : τ (τ y) = 1 := by
    change (f (π (τ y)) : G) = 1
    simp [kill _ (hfinite y)]
  have he : τ (α x) = τ x :=
    (twist_intertwines e τ hc hzero α x).symm.trans (fixes_torsion e α (hfinite x))
  have hz' : τ z = 1 := by
    change τ (α x * x⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  have ht1 : t = 1 := by
    change (f (π z) : G) = 1 at hz'
    rwa [hf] at hz'
  exact hp.ne_one (ht.symm.trans (orderOf_eq_one_iff.mpr ht1))

private theorem displacement_of_central (e : MulAut G ≃* Multiplicative ℝ)
    (α : MulAut G) {z : G} (hz : z ∈ Subgroup.center G)
    (h : IsOfFinOrder (Abelianization.of z)) :
    IsOfFinOrder (displacement e α z : G) := by
  obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
  have hc : z ^ n ∈ commutator G := by
    rw [← Abelianization.ker_of G, MonoidHom.mem_ker, map_pow, hpow]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  change (α z * z⁻¹) ^ n = 1
  rw [((isCentral hz (α z)).symm.inv_right).mul_pow, inv_pow, ← map_pow,
    fixes_commutator e α hc, mul_inv_cancel]

private abbrev δ (e : MulAut G ≃* Multiplicative ℝ) (α : MulAut G) (x : G) :
    Additive (Subgroup.center G) := Additive.ofMul (displacement e α x)

private theorem δ_comp (e : MulAut G ≃* Multiplicative ℝ) (α β : MulAut G) (x : G) :
    δ e (α * β) x = δ e α x + δ e β x + δ e α (displacement e β x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  let y : G := displacement e β x
  change α (β x) * x⁻¹ = (α x * x⁻¹) * y * (α y * y⁻¹)
  have hβ : β x = y * x := by simp [y, displacement]
  have hy : y ∈ Subgroup.center G := (displacement e β x).property
  rw [hβ, map_mul, mul_assoc (α y)]
  calc
    α y * (α x * x⁻¹) = (α x * x⁻¹) * α y :=
      (isCentral (displacement_central e α x) (α y)).symm.eq
    _ = (α x * x⁻¹) * y * (α y * y⁻¹) := by
      rw [mul_assoc (α x * x⁻¹) y, ← mul_assoc y (α y), (isCentral hy (α y)).eq,
        mul_assoc (α y), mul_inv_cancel, mul_one]

private theorem δ_cross_comm (e : MulAut G ≃* Multiplicative ℝ) (α β : MulAut G) (x : G) :
    δ e α (displacement e β x) = δ e β (displacement e α x) := by
  have h := δ_comp e α β x
  rw [aut_comm e α β, δ_comp e β α x, add_comm (δ e β x) (δ e α x)] at h
  exact add_left_cancel h.symm

private theorem δ_inv_of_torsion (e : MulAut G ≃* Multiplicative ℝ)
    (α : MulAut G) (z : G) (h : IsOfFinOrder (displacement e α z : G)) :
    δ e α⁻¹ z = -δ e α z := by
  have hfix := fixes_torsion e α⁻¹ h
  change α.symm (α z * z⁻¹) = α z * z⁻¹ at hfix
  rw [map_mul, map_inv, MulEquiv.symm_apply_apply] at hfix
  apply Additive.toMul.injective
  apply Subtype.ext
  change α.symm z * z⁻¹ = (α z * z⁻¹)⁻¹
  rw [← hfix]
  group

-- The two displacement terms have equal quadratic corrections under
-- composition. Their difference is a homomorphism in the automorphism.
private def symmetricDisplacement (e : MulAut G ≃* Multiplicative ℝ)
    (h : ∀ (α : MulAut G) (x : G),
      IsOfFinOrder (Abelianization.of (displacement e α x : G))) (x : G) :
    MulAut G →* Subgroup.center G where
  toFun α := displacement e α x * (displacement e α⁻¹ x)⁻¹
  map_one' := Subtype.ext (by simp [displacement])
  map_mul' α β := by
    have hinv (a b : MulAut G) :
        δ e a⁻¹ (displacement e b x) = -δ e a (displacement e b x) :=
      δ_inv_of_torsion e a _ (displacement_of_central e a (displacement e b x).property (h b x))
    have cross : δ e β⁻¹ (displacement e α⁻¹ x) = δ e α (displacement e β x) := by
      rw [hinv β α⁻¹, δ_cross_comm e β α⁻¹, hinv α β, neg_neg]
    apply Additive.ofMul.injective
    change δ e (α * β) x + -δ e (α * β)⁻¹ x =
      (δ e α x + -δ e α⁻¹ x) + (δ e β x + -δ e β⁻¹ x)
    rw [mul_inv_rev, δ_comp, δ_comp, cross]
    abel

private theorem symmetricDisplacement_conj (e : MulAut G ≃* Multiplicative ℝ)
    (h : ∀ (α : MulAut G) (x : G),
      IsOfFinOrder (Abelianization.of (displacement e α x : G))) (a x : G) :
    ∃ β : MulAut G, (symmetricDisplacement e h x β : G) = ⁅a, x⁆ := by
  obtain ⟨β, hβ⟩ := aut_power_surjective e (n := 2) (by decide) (MulAut.conj a)
  refine ⟨β, ?_⟩
  let d : G := displacement e β⁻¹ x
  have hd : β⁻¹ x = d * x := by
    change β⁻¹ x = (β⁻¹ x * x⁻¹) * x
    group
  have hc (y : G) : Commute d y := isCentral (displacement e β⁻¹ x).property y
  have hstep : β x = d * (MulAut.conj a) x := by
    calc
      β x = (β ^ 2) (β⁻¹ x) := by
        simp only [pow_two, MulAut.mul_apply, MulAut.inv_apply, MulEquiv.apply_symm_apply]
      _ = (MulAut.conj a) (d * x) := by rw [hβ, hd]
      _ = d * (MulAut.conj a) x := by
        rw [map_mul]
        congr 1
        rw [MulAut.conj_apply, (hc a).symm.eq, mul_assoc, mul_inv_cancel, mul_one]
  change β x * x⁻¹ * d⁻¹ = ⁅a, x⁆
  rw [hstep, mul_assoc d, (hc ((MulAut.conj a) x * x⁻¹)).eq, mul_assoc, mul_inv_cancel, mul_one]
  rfl

private theorem divisible_commutator_container (e : MulAut G ≃* Multiplicative ℝ)
    (h : ∀ (α : MulAut G) (x : G),
      IsOfFinOrder (Abelianization.of (displacement e α x : G))) :
    ∃ D : Subgroup G, commutator G ≤ D ∧ D ≤ Subgroup.center G ∧
      ∀ n : ℕ, 0 < n → Function.Surjective (fun d : D => d ^ n) := by
  let S : Set G := {z | ∃ x α, (symmetricDisplacement e h x α : G) = z}
  let D := Subgroup.closure S
  have hD : D ≤ Subgroup.center G := (Subgroup.closure_le (Subgroup.center G)).mpr (by
    rintro z ⟨x, α, rfl⟩
    exact (symmetricDisplacement e h x α).property)
  refine ⟨D, Subgroup.commutator_le.mpr ?_, hD, ?_⟩
  · intro a _ x _
    obtain ⟨β, hβ⟩ := symmetricDisplacement_conj e h a x
    exact Subgroup.subset_closure ⟨x, β, hβ⟩
  · intro n hn d
    have roots (z : G) (hz : z ∈ D) : ∃ w : G, w ∈ D ∧ w ^ n = z := by
      refine Subgroup.closure_induction (p := fun z _ => ∃ w : G, w ∈ D ∧ w ^ n = z)
        ?_ ⟨1, D.one_mem, one_pow n⟩ ?_ ?_ hz
      · rintro z ⟨x, α, rfl⟩
        obtain ⟨β, hβ⟩ := aut_power_surjective e hn α
        refine ⟨symmetricDisplacement e h x β, Subgroup.subset_closure ⟨x, β, rfl⟩, ?_⟩
        exact (congrArg Subtype.val (map_pow (symmetricDisplacement e h x) β n)).symm.trans
          (congrArg (fun a => (symmetricDisplacement e h x a : G)) hβ)
      · rintro a b _ _ ⟨u, hu, h_u⟩ ⟨v, hv, h_v⟩
        exact ⟨u * v, D.mul_mem hu hv, by rw [(isCentral (hD hu) v).mul_pow, h_u, h_v]⟩
      · rintro a _ ⟨u, hu, h_u⟩
        exact ⟨u⁻¹, D.inv_mem hu, by rw [inv_pow, h_u]⟩
    obtain ⟨w, hw, hw'⟩ := roots d d.property
    exact ⟨⟨w, hw⟩, Subtype.ext hw'⟩

-- Pairs whose images modulo D are inverse have equal commutators in their two
-- coordinates. A homomorphism extending the ratio on D × D then has a kernel
-- which is the graph of an involution.
private theorem involution_of_divisible_container (e : MulAut G ≃* Multiplicative ℝ)
    (D : Subgroup G) (hC : commutator G ≤ D) (hD : D ≤ Subgroup.center G)
    (hd : ∀ n : ℕ, 0 < n → Function.Surjective (fun d : D => d ^ n)) :
    ∃ α : MulAut G, α ≠ 1 ∧ α ^ 2 = 1 := by
  let : CommGroup D := centralCommGroup D hD
  let : D.Normal := Subgroup.Normal.of_commutator_le G hC
  let : IsMulCommutative (G ⧸ D) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hC
  let π := QuotientGroup.mk' D
  let μ : (G × G) →* G ⧸ D :=
    { toFun := fun xy => π xy.1 * π xy.2
      map_one' := by simp
      map_mul' := fun a b => by
        change π (a.1 * b.1) * π (a.2 * b.2) = (π a.1 * π a.2) * (π b.1 * π b.2)
        simp only [map_mul]
        ac_rfl }
  let P := μ.ker
  have memP (x y : G) : (x,y) ∈ P ↔ x * y ∈ D := by
    change π x * π y = 1 ↔ x * y ∈ D
    rw [← map_mul]
    exact QuotientGroup.eq_one_iff _
  let f₁ := (MonoidHom.fst G G).comp P.subtype
  let f₂ := (MonoidHom.snd G G).comp P.subtype
  have pair_mem (z : P) : f₁ z * f₂ z ∈ D := (memP _ _).mp z.property
  have pair_comm (z : P) : Commute (f₁ z) (f₂ z) := by
    apply mul_left_cancel (a := f₁ z)
    calc
      f₁ z * (f₁ z * f₂ z) = (f₁ z * f₂ z) * f₁ z :=
        (isCentral (hD (pair_mem z)) (f₁ z)).symm.eq
      _ = f₁ z * (f₂ z * f₁ z) := mul_assoc _ _ _
  have comm_eq : commutator P ≤ f₁.eqLocus f₂ := by
    refine Subgroup.commutator_le.mpr fun s _ t _ => ?_
    change f₁ ⁅s, t⁆ = f₂ ⁅s, t⁆
    let u : G := f₁ s * f₂ s
    let v : G := f₁ t * f₂ t
    have hu : u ∈ Subgroup.center G := hD (pair_mem s)
    have hv : v ∈ Subgroup.center G := hD (pair_mem t)
    have hs : f₂ s = (f₁ s)⁻¹ * u := by simp [u]
    have ht : f₂ t = (f₁ t)⁻¹ * v := by simp [v]
    rw [map_commutatorElement, map_commutatorElement, hs, ht, commutator_mul_left e,
      (isCentral hu ((f₁ t)⁻¹ * v)).commutator_eq, mul_one, commutator_mul_right e,
      (isCentral hv (f₁ s)⁻¹).symm.commutator_eq, mul_one, commutator_inv_left e,
      commutator_inv_right e, inv_inv]
  let i : (D × D) →* P :=
    { toFun := fun z => ⟨((z.1 : G), (z.2 : G)),
        (memP _ _).mpr (D.mul_mem z.1.property z.2.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ratio : (D × D) →* D :=
    { toFun := fun z => z.1⁻¹ * z.2
      map_one' := by simp
      map_mul' := fun a b => by
        change (a.1 * b.1)⁻¹ * (a.2 * b.2) = (a.1⁻¹ * a.2) * (b.1⁻¹ * b.2)
        rw [mul_inv_rev]
        ac_rfl }
  let f : (D × D) →* Abelianization P := Abelianization.of.comp i
  have hker : f.ker ≤ ratio.ker := by
    intro z hz
    have h : i z ∈ commutator P := by
      rw [← Abelianization.ker_of P]
      exact hz
    have he : (z.1 : G) = (z.2 : G) := comm_eq h
    change z.1⁻¹ * z.2 = 1
    rw [Subtype.ext he, inv_mul_cancel]
  obtain ⟨r, hr⟩ := extendHom hd f ratio hker
  let retract : P →* D := r.comp Abelianization.of
  have hre (z : D × D) : retract (i z) = ratio z := hr z
  let swap : P →* P :=
    { toFun := fun z => ⟨(f₂ z, f₁ z), (memP _ _).mpr (by
        rw [← (pair_comm z).eq]
        exact pair_mem z)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hswap (z : P) : retract (swap z) = (retract z)⁻¹ := by
    let d : D := ⟨f₁ z * f₂ z, pair_mem z⟩
    have he : z * swap z = i (d,d) := Subtype.ext (Prod.ext rfl (pair_comm z).eq.symm)
    have h := congrArg retract he
    rw [map_mul, hre] at h
    change retract z * retract (swap z) = d⁻¹ * d at h
    rw [inv_mul_cancel] at h
    exact eq_inv_of_mul_eq_one_right h
  let K := retract.ker
  let φ := f₁.comp K.subtype
  have hinj : Function.Injective φ := by
    apply φ.ker_eq_bot_iff.mp
    apply bot_unique
    intro z hz
    have hz1 : f₁ z = 1 := hz
    have hz2 : f₂ z ∈ D := by simpa only [hz1, one_mul] using pair_mem z
    let d : D := ⟨f₂ z, hz2⟩
    have he : (z : P) = i (1,d) := Subtype.ext (Prod.ext hz1 rfl)
    have hrz : retract z = 1 := z.property
    rw [he, hre] at hrz
    have hd1 : d = 1 := by simpa [ratio] using hrz
    exact Subgroup.mem_bot.mpr (Subtype.ext (by rw [he, hd1]; exact map_one i))
  have hsurj : Function.Surjective φ := by
    intro x
    let z : P := ⟨(x,x⁻¹), (memP _ _).mpr (by rw [mul_inv_cancel]; exact D.one_mem)⟩
    let k : P := z * i (1,(retract z)⁻¹)
    have hk : retract k = 1 := by
      change retract (z * i (1,(retract z)⁻¹)) = 1
      rw [map_mul, hre]
      simp [ratio]
    refine ⟨⟨k, hk⟩, ?_⟩
    change f₁ (z * i (1,(retract z)⁻¹)) = x
    rw [map_mul]
    exact mul_one x
  let equiv := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hkerSwap (z : K) : swap z ∈ K := by
    change retract (swap z) = 1
    rw [hswap, (show retract z = 1 from z.property), inv_one]
  have hswap₂ (z : P) : swap (swap z) = z := by
    apply Subtype.ext
    exact Prod.ext rfl rfl
  let flip : MulAut K :=
    { toFun := fun z => ⟨swap z, hkerSwap z⟩
      invFun := fun z => ⟨swap z, hkerSwap z⟩
      left_inv := fun z => Subtype.ext (hswap₂ z)
      right_inv := fun z => Subtype.ext (hswap₂ z)
      map_mul' := fun x y => Subtype.ext (map_mul swap (x : P) (y : P)) }
  let α : MulAut G := (equiv.symm.trans flip).trans equiv
  have hα (x : G) : α x = f₂ (equiv.symm x : K) := rfl
  refine ⟨α, ?_, ?_⟩
  · intro h
    apply not_abelian e
    intro x y
    have hx : f₁ (equiv.symm x : K) = x := equiv.apply_symm_apply x
    have hxD : x * α x ∈ D := by
      rw [hα]
      simpa only [hx] using pair_mem (equiv.symm x : K)
    have hxZ : x ^ 2 ∈ Subgroup.center G := by simpa [h, pow_two] using hD hxD
    exact (isCentral (central_of_pow e (by decide) hxZ) y).eq
  · apply MulEquiv.ext
    intro x
    rw [pow_two, MulAut.mul_apply, MulAut.one_apply]
    change equiv (flip (equiv.symm (equiv (flip (equiv.symm x))))) = x
    rw [equiv.symm_apply_apply]
    have h : flip (flip (equiv.symm x)) = equiv.symm x := Subtype.ext (hswap₂ _)
    rw [h, equiv.apply_symm_apply]

end OMA.Mse3925067DivisibleTorsion

open OMA.Mse3925067DivisibleTorsion in
theorem OMA.solution : OMA.R_mse_3925067_R1_H2_R1.H1 := by
  intro G _ p hp ht hs
  obtain ⟨t, ht⟩ := ht
  rintro ⟨e⟩
  have h (α : MulAut G) (x : G) :
      IsOfFinOrder (Abelianization.of (displacement e α x : G)) :=
    displacement_torsion_in_abelianization e hp ht hs α x
  obtain ⟨D, hC, hD, hd⟩ := divisible_commutator_container e h
  obtain ⟨α, hα, h2⟩ := involution_of_divisible_container e D hC hD hd
  exact hα (OMA.R_mse_3925067_R1.aut_torsionfree e α 2 (by decide) h2)
