import OMAStatements.S_mo_392353

/-!
# Proof of MathOverflow 392353: Structure of Fibers of Complex Moment Map of Hypertoric Variety

We give a completely constructive, choice-free proof of `OMA.S_mo_392353.main` using only
`[propext, Quot.sound]`:
- Section 1: Torus algebra, dual exponent pairing, and linear-algebraic consequences of
  essentiality and smooth unimodularity (free gauge action, unique complex moment fiber,
  `T`-invariance of fibers).
- Section 2: Constructive orbit bijection `OrbitInFiber A lam <-> FeasSign A lam`,
  base-3 constructive finiteness bound `<= 3^{|F_lam|}`, exact stabilizer group isomorphism
  `Stab_T(x) ~= (k^*)^{|Z(eps)|}`, generic fiber structure, and constructive chamber
  perturbation proving face-closure stratification.
- Section 3: Explicit braid arrangement `B_d` (`d >= 2`): base-3 non-cancellation on simple
  cycles, constructive walk-shortening and BFS forest-cut dual vectors proving smooth
  unimodularity, and explicit construction of two distinct open `(d - 1)`-dimensional free
  `T`-orbits and a `T`-fixed point in the central fiber `p^{-1}(0)`.
-/

namespace OMA.P_mo_392353

open OMA.S_mo_392353

section GeneralHypertoric

private lemma finset_prod_comm {α β γ : Type} [CommMonoid γ]
    (s : Finset α) (t : Finset β) (f : α → β → γ) :
    ∏ a ∈ s, ∏ b ∈ t, f a b = ∏ b ∈ t, ∏ a ∈ s, f a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, ih, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => (Finset.prod_cons (f := fun a => f a b) ha).symm

private lemma finset_sum_comm {α β γ : Type} [AddCommMonoid γ]
    (s : Finset α) (t : Finset β) (f : α → β → γ) :
    ∑ a ∈ s, ∑ b ∈ t, f a b = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => (Finset.sum_cons (f := fun a => f a b) ha).symm

private lemma rat_inv_pos {b : Rat} (hb : (0 : Rat) < b) : (0 : Rat) < b⁻¹ := by
  by_contra h
  have hle : b⁻¹ ≤ 0 := le_of_not_gt h
  have h1 : b * b⁻¹ ≤ b * 0 := Rat.mul_le_mul_of_nonneg_left hle (le_of_lt hb)
  rw [mul_inv_cancel₀ (ne_of_gt hb), mul_zero] at h1
  exact not_lt_of_ge h1 zero_lt_one

private lemma rat_div_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) :
    (0 : Rat) < a / b := by
  rw [div_eq_mul_inv]
  exact Rat.mul_pos ha (rat_inv_pos hb)

private lemma rat_mul_le_of_le_div {a b c : Rat} (hc : (0 : Rat) < c) (h : a ≤ b / c) :
    a * c ≤ b := by
  have h1 : c * a ≤ c * (b / c) := Rat.mul_le_mul_of_nonneg_left h (le_of_lt hc)
  have h2 : c * (b / c) = b := by
    rw [div_eq_mul_inv, mul_comm b, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
  rw [h2, mul_comm] at h1
  exact h1

private lemma rat_zero_lt_two : (0 : Rat) < 2 := by
  have h1 : (0 : Rat) < 1 := zero_lt_one
  have h2 : (0 : Rat) < 1 + 1 := add_pos h1 h1
  rwa [show (1 : Rat) + 1 = 2 by ring] at h2

private lemma rat_zero_le_three : (0 : Rat) ≤ 3 := by
  have h1 : (0 : Rat) < 2 + 1 := add_pos rat_zero_lt_two zero_lt_one
  rw [show (2 : Rat) + 1 = 3 by ring] at h1
  exact le_of_lt h1

private lemma rat_sum_nonneg {α : Type} (s : Finset α) (f : α → Rat)
    (hf : ∀ a ∈ s, (0 : Rat) ≤ f a) : (0 : Rat) ≤ ∑ a ∈ s, f a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact add_nonneg (hf a (Finset.mem_cons_self a s))
      (ih (fun b hb => hf b (Finset.mem_cons_of_mem hb)))

private lemma rat_abs_sum_le {α : Type} (s : Finset α) (f : α → Rat) :
    |∑ a ∈ s, f a| ≤ ∑ a ∈ s, |f a| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (abs_add_le _ _) (add_le_add_right ih _)

private lemma rat_sum_le_of_subset {α : Type} [DecidableEq α] {s t : Finset α} (hst : s ⊆ t)
    (f : α → Rat) (hf : ∀ a ∈ t, (0 : Rat) ≤ f a) :
    ∑ a ∈ s, f a ≤ ∑ a ∈ t, f a := by
  have hdiff : ∑ a ∈ t, f a = (∑ a ∈ s, f a) + ∑ a ∈ t \ s, f a := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
  rw [hdiff]
  exact le_add_of_nonneg_right (rat_sum_nonneg (t \ s) f (fun a ha => hf a (Finset.sdiff_subset ha)))

private lemma rat_abs_mul (a b : Rat) : |a * b| = |a| * |b| := by
  rcases le_total (0 : Rat) a with ha | ha <;> rcases le_total (0 : Rat) b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (Rat.mul_nonneg ha hb)]
  · have hnb : 0 ≤ -b := neg_nonneg.mpr hb
    have hmul : a * b ≤ 0 := by
      have h1 : 0 ≤ a * (-b) := Rat.mul_nonneg ha hnb
      rw [mul_neg] at h1; exact neg_nonneg.mp h1
    rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hmul, mul_neg]
  · have hna : 0 ≤ -a := neg_nonneg.mpr ha
    have hmul : a * b ≤ 0 := by
      have h1 : 0 ≤ (-a) * b := Rat.mul_nonneg hna hb
      rw [neg_mul] at h1; exact neg_nonneg.mp h1
    rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hmul, neg_mul]
  · have hna : 0 ≤ -a := neg_nonneg.mpr ha
    have hnb : 0 ≤ -b := neg_nonneg.mpr hb
    have hmul : 0 ≤ a * b := by
      have h1 : 0 ≤ (-a) * (-b) := Rat.mul_nonneg hna hnb
      rwa [neg_mul_neg] at h1
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hmul, neg_mul_neg]

private lemma rat_pow_nonneg {a : Rat} (ha : (0 : Rat) ≤ a) (n : Nat) : (0 : Rat) ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact Rat.mul_nonneg ih ha

private lemma rat_pow_le_pow {a : Rat} (ha : (1 : Rat) ≤ a) {m n : Nat} (h : m ≤ n) :
    a ^ m ≤ a ^ n := by
  have ha0 : (0 : Rat) ≤ a := le_trans zero_le_one ha
  induction h with
  | refl => exact le_refl _
  | @step k _ ih =>
    rw [pow_succ]
    calc a ^ m ≤ a ^ k := ih
      _ = a ^ k * 1 := (mul_one _).symm
      _ ≤ a ^ k * a := Rat.mul_le_mul_of_nonneg_left ha (rat_pow_nonneg ha0 k)

variable {k : Type} [Field k]

/-! ## Section 1: Torus Algebra, Dual Exponent Pairing, and Free Gauge Action -/

private def torusInv {r : Nat} (t : Torus k r) : Torus k r :=
  fun i => (t i)⁻¹

private lemma torusMul_comm {r : Nat} (t₁ t₂ : Torus k r) :
    torusMul t₁ t₂ = torusMul t₂ t₁ := by
  funext i; exact mul_comm _ _

private lemma torusOne_mul {r : Nat} (t : Torus k r) :
    torusMul (torusOne k r) t = t := by
  funext i; exact one_mul _

private lemma torusInv_mul {r : Nat} (t : Torus k r) :
    torusMul (torusInv t) t = torusOne k r := by
  funext i; exact inv_mul_cancel _

private lemma torusMul_inv {r : Nat} (t : Torus k r) :
    torusMul t (torusInv t) = torusOne k r := by
  funext i; exact mul_inv_cancel _

private lemma betaMap_one {n m : Nat} (A : ArrData n m) :
    betaMap (k := k) A (torusOne k m) = torusOne k n := by
  funext i
  dsimp only [betaMap, torusOne]
  exact Finset.prod_eq_one fun _ _ => one_zpow _

private lemma betaMap_mul {n m : Nat} (A : ArrData n m) (t₁ t₂ : Torus k m) :
    betaMap (k := k) A (torusMul t₁ t₂) = torusMul (betaMap A t₁) (betaMap A t₂) := by
  funext i
  dsimp only [betaMap, torusMul]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => mul_zpow _ _ _

private lemma betaMap_inv {n m : Nat} (A : ArrData n m) (t : Torus k m) :
    betaMap (k := k) A (torusInv t) = torusInv (betaMap A t) := by
  funext i
  dsimp only [betaMap, torusInv]
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun e _ => inv_zpow _ _

private lemma inGaugeK_one {n m : Nat} (A : ArrData n m) :
    InGaugeK (k := k) A (torusOne k m) :=
  betaMap_one A

private lemma inGaugeK_mul {n m : Nat} (A : ArrData n m) {t₁ t₂ : Torus k m}
    (h₁ : InGaugeK (k := k) A t₁) (h₂ : InGaugeK A t₂) :
    InGaugeK A (torusMul t₁ t₂) := by
  dsimp only [InGaugeK] at h₁ h₂ ⊢
  rw [betaMap_mul, h₁, h₂, torusOne_mul]

private lemma inGaugeK_inv {n m : Nat} (A : ArrData n m) {t : Torus k m}
    (h : InGaugeK (k := k) A t) :
    InGaugeK A (torusInv t) := by
  dsimp only [InGaugeK] at h ⊢
  rw [betaMap_inv, h]
  funext i; exact inv_one

private lemma torusActD_one {m : Nat} (p : CotangentPt k m) :
    torusActD (torusOne k m) p = p := by
  cases p with | mk z w =>
  dsimp only [torusActD, torusOne]
  congr 1
  · funext e; exact one_mul _
  · funext e; simp

private lemma torusActD_mul {m : Nat} (t₁ t₂ : Torus k m) (p : CotangentPt k m) :
    torusActD (torusMul t₁ t₂) p = torusActD t₁ (torusActD t₂ p) := by
  cases p with | mk z w =>
  dsimp only [torusActD, torusMul]
  congr 1
  · funext e
    change ((t₁ e : k) * (t₂ e : k)) * z e = (t₁ e : k) * ((t₂ e : k) * z e)
    ring
  · funext e
    change ((t₁ e : k) * (t₂ e : k))⁻¹ * w e = (t₁ e : k)⁻¹ * ((t₂ e : k)⁻¹ * w e)
    rw [mul_inv_rev]
    ring

private lemma torusActD_preserves_zw {m : Nat} (t : Torus k m) (p : CotangentPt k m) (e : Fin m) :
    (torusActD t p).z e * (torusActD t p).w e = p.z e * p.w e := by
  dsimp only [torusActD]
  have h1 : (t e : k) * (t e : k)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero (t e))
  calc ((t e : k) * p.z e) * ((t e : k)⁻¹ * p.w e)
      = ((t e : k) * (t e : k)⁻¹) * (p.z e * p.w e) := by ring
    _ = 1 * (p.z e * p.w e) := by rw [h1]
    _ = p.z e * p.w e := one_mul _

private lemma unit_mul_eq_zero_iff (u : kˣ) (a : k) : (u : k) * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 : (u : k)⁻¹ * ((u : k) * a) = (u : k)⁻¹ * 0 := congrArg (fun x => (u : k)⁻¹ * x) h
    rw [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero u), one_mul, mul_zero] at h1
    exact h1
  · intro h; rw [h, mul_zero]

private lemma unit_inv_mul_eq_zero_iff (u : kˣ) (a : k) : (u : k)⁻¹ * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 : (u : k) * ((u : k)⁻¹ * a) = (u : k) * 0 := congrArg (fun x => (u : k) * x) h
    rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero u), one_mul, mul_zero] at h1
    exact h1
  · intro h; rw [h, mul_zero]

private lemma torusActD_preserves_sign [DecidableEq k] {m : Nat} (t : Torus k m) (p : CotangentPt k m) (e : Fin m) :
    signOfPair ((torusActD t p).z e) ((torusActD t p).w e) = signOfPair (p.z e) (p.w e) := by
  dsimp only [torusActD, signOfPair]
  have hz : (t e : k) * p.z e = 0 ↔ p.z e = 0 := unit_mul_eq_zero_iff (t e) (p.z e)
  have hw : (t e : k)⁻¹ * p.w e = 0 ↔ p.w e = 0 := unit_inv_mul_eq_zero_iff (t e) (p.w e)
  by_cases h1 : p.z e = 0
  · rw [if_pos (hz.mpr h1), if_pos h1]
    by_cases h2 : p.w e = 0
    · rw [if_pos (hw.mpr h2), if_pos h2]
    · rw [if_neg (fun h => h2 (hw.mp h)), if_neg h2]
  · rw [if_neg (fun h => h1 (hz.mp h)), if_neg h1]
    by_cases h2 : p.w e = 0
    · rw [if_pos (hw.mpr h2), if_pos h2]
    · rw [if_neg (fun h => h2 (hw.mp h)), if_neg h2]

private lemma finset_prod_zpow {α : Type} (s : Finset α) (f : α → kˣ) (c : Int) :
    (∏ a ∈ s, f a) ^ c = ∏ a ∈ s, (f a) ^ c := by
  induction s using Finset.cons_induction with
  | empty => exact one_zpow c
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_zpow, ih]

private lemma finset_prod_zpow_sum {α : Type} (s : Finset α) (u : kˣ) (f : α → Int) :
    ∏ a ∈ s, u ^ (f a) = u ^ (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]

private lemma zpow_dual_extract {n m : Nat} (A : ArrData n m) (t : Torus k m) (v : Fin n → Int) :
    ∏ i : Fin n, (betaMap A t i) ^ (v i) =
      ∏ e : Fin m, (t e) ^ (∑ i : Fin n, A.a e i * v i) := by
  dsimp only [betaMap]
  have h1 : ∀ i : Fin n, (∏ e : Fin m, (t e) ^ (A.a e i)) ^ (v i) =
      ∏ e : Fin m, (t e) ^ (A.a e i * v i) := fun i => by
    rw [finset_prod_zpow]
    refine Finset.prod_congr rfl fun e _ => (zpow_mul (t e) (A.a e i) (v i)).symm
  simp_rw [h1]
  rw [finset_prod_comm]
  refine Finset.prod_congr rfl fun e _ => finset_prod_zpow_sum Finset.univ (t e) (fun i => A.a e i * v i)

private lemma fix_pt_implies_one_outside_zeroSet [DecidableEq k] {m : Nat} {t : Torus k m} {p : CotangentPt k m}
    (hfix : torusActD t p = p) {e : Fin m}
    (hne : e ∉ zeroSet (fun e => signOfPair (p.z e) (p.w e))) :
    t e = 1 := by
  have hz : (t e : k) * p.z e = p.z e := congrFun (congrArg CotangentPt.z hfix) e
  have hw : (t e : k)⁻¹ * p.w e = p.w e := congrFun (congrArg CotangentPt.w hfix) e
  by_cases hze : p.z e = 0
  · by_cases hwe : p.w e = 0
    · exfalso
      apply hne
      rw [zeroSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ e, by dsimp only [signOfPair]; rw [if_pos hze, if_pos hwe]⟩
    · apply Units.ext
      have h1 : (t e : k)⁻¹ * p.w e = 1 * p.w e := hw.trans (one_mul _).symm
      have h2 : (t e : k)⁻¹ = 1 := mul_right_cancel₀ hwe h1
      calc (t e : k) = ((t e : k)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (1 : k)⁻¹ := by rw [h2]
        _ = 1 := inv_one
  · apply Units.ext
    have h1 : (t e : k) * p.z e = 1 * p.z e := hz.trans (one_mul _).symm
    exact mul_right_cancel₀ hze h1

private lemma gauge_supported_on_zeroSet_eq_one {n m : Nat} {A : ArrData n m}
    (hA : IsSmoothUnimodular A) {eps : Fin m → Sign} (heps : OpenFace A eps)
    {t : Torus k m} (htK : InGaugeK (k := k) A t)
    (hsupp : ∀ e : Fin m, e ∉ zeroSet eps → t e = 1) :
    t = torusOne k m := by
  have hinter : ∃ x : Fin n → Rat, ∀ e ∈ zeroSet eps, evalArr A e x = 0 := by
    rcases heps with ⟨x, hx⟩
    refine ⟨x, fun e he => ?_⟩
    rw [zeroSet, Finset.mem_filter] at he
    have hxe := hx e
    rw [he.2] at hxe
    exact hxe
  rcases hA.simple_unimodular (zeroSet eps) hinter with ⟨v, hv⟩
  funext e₀
  by_cases he₀ : e₀ ∈ zeroSet eps
  · have h1 := zpow_dual_extract A t (v e₀)
    have hL : ∏ i : Fin n, (betaMap A t i) ^ (v e₀ i) = 1 := by
      rw [htK]
      exact Finset.prod_eq_one fun i _ => one_zpow _
    have hR : ∏ e : Fin m, (t e) ^ (∑ i : Fin n, A.a e i * v e₀ i) = t e₀ := by
      refine (Finset.prod_eq_single e₀ ?_ ?_).trans ?_
      · intro e _ hne
        by_cases he : e ∈ zeroSet eps
        · rw [hv e he e₀ he₀, if_neg hne, zpow_zero]
        · rw [hsupp e he, one_zpow]
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [hv e₀ he₀ e₀ he₀, if_pos rfl, zpow_one]
    rw [hL, hR] at h1
    exact h1.symm
  · exact hsupp e₀ he₀

/-- (1a) The gauge torus `K` acts freely on `mu_K^{-1}(0)^{st}`. -/
private lemma free_gauge_action [DecidableEq k] {n m : Nat} {A : ArrData n m} (hA : IsSmoothUnimodular A)
    (p : StableMomentPt k A) (t : Torus k m)
    (htK : InGaugeK A t) (hfix : torusActD t p.1 = p.1) :
    t = torusOne k m :=
  gauge_supported_on_zeroSet_eq_one hA p.2.2 htK
    (fun _ he => fix_pt_implies_one_outside_zeroSet hfix he)

private lemma gaugeRel_refl [DecidableEq k] {n m : Nat} (A : ArrData n m) (p : StableMomentPt k A) :
    GaugeRel (k := k) A p p :=
  ⟨torusOne k m, inGaugeK_one A, torusActD_one p.1⟩

private lemma gaugeRel_symm [DecidableEq k] {n m : Nat} (A : ArrData n m) {p q : StableMomentPt k A}
    (h : GaugeRel (k := k) A p q) : GaugeRel A q p := by
  rcases h with ⟨t, htK, hact⟩
  refine ⟨torusInv t, inGaugeK_inv A htK, ?_⟩
  rw [← hact, ← torusActD_mul, torusInv_mul, torusActD_one]

private lemma gaugeRel_trans [DecidableEq k] {n m : Nat} (A : ArrData n m) {p q r : StableMomentPt k A}
    (h₁ : GaugeRel (k := k) A p q) (h₂ : GaugeRel A q r) : GaugeRel A p r := by
  rcases h₁ with ⟨t₁, ht₁, ha₁⟩
  rcases h₂ with ⟨t₂, ht₂, ha₂⟩
  exact ⟨torusMul t₂ t₁, inGaugeK_mul A ht₂ ht₁, by rw [torusActD_mul, ha₁, ha₂]⟩

private lemma gaugeRel_of_quot_eq [DecidableEq k] {n m : Nat} (A : ArrData n m) {p q : StableMomentPt k A}
    (h : Quot.mk (GaugeRel (k := k) A) p = Quot.mk (GaugeRel A) q) :
    GaugeRel A p q := by
  let pred : HypertoricVar k A → Prop :=
    Quot.lift (fun r => GaugeRel A p r)
      (fun _ _ hrel => propext ⟨fun hpr => gaugeRel_trans A hpr hrel,
        fun hqr => gaugeRel_trans A hqr (gaugeRel_symm A hrel)⟩)
  have hp : pred (Quot.mk (GaugeRel A) p) := gaugeRel_refl A p
  rw [h] at hp
  exact hp

private lemma evalLinear_injective {n m : Nat} {A : ArrData n m} (hA : IsSmoothUnimodular A)
    {lam₁ lam₂ : Fin n → k} (h : ∀ e : Fin m, evalLinear A e lam₁ = evalLinear A e lam₂) :
    lam₁ = lam₂ := by
  rcases hA.essential with ⟨s, hs⟩
  funext j
  have hrecon : ∀ lam : Fin n → k, ∑ e : Fin m, (s j e : k) * evalLinear A e lam = lam j := fun lam => by
    dsimp only [evalLinear]
    simp_rw [Finset.mul_sum]
    rw [finset_sum_comm]
    refine (Finset.sum_eq_single j ?_ ?_).trans ?_
    · intro i _ hij
      have hfactor : ∑ e : Fin m, (s j e : k) * ((A.a e i : k) * lam i) =
          ((∑ e : Fin m, A.a e i * s j e : Int) : k) * lam i := by
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Int.cast_mul]; ring
      rw [hfactor, hs i j, if_neg hij, Int.cast_zero, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hfactor : ∑ e : Fin m, (s j e : k) * ((A.a e j : k) * lam j) =
          ((∑ e : Fin m, A.a e j * s j e : Int) : k) * lam j := by
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Int.cast_mul]; ring
      rw [hfactor, hs j j, if_pos rfl, Int.cast_one, one_mul]
  rw [← hrecon lam₁, ← hrecon lam₂]
  refine Finset.sum_congr rfl fun e _ => congrArg _ (h e)

/-- (1b) Every point in `M(A, eta)` lies in a unique complex moment map fiber. -/
private lemma unique_moment_fiber [DecidableEq k] {n m : Nat} {A : ArrData n m} (hA : IsSmoothUnimodular A)
    (x : HypertoricVar k A) :
    (∃ lam : Fin n → k, InMomentFiber A lam x) ∧
    (∀ lam₁ lam₂, InMomentFiber A lam₁ x → InMomentFiber A lam₂ x → lam₁ = lam₂) := by
  constructor
  · induction x using Quot.ind with | _ p =>
    rcases p.2.1 with ⟨lam, hlam⟩
    exact ⟨lam, p, rfl, hlam⟩
  · intro lam₁ lam₂ ⟨p₁, hp₁, hzw₁⟩ ⟨p₂, hp₂, hzw₂⟩
    have hrel : GaugeRel A p₁ p₂ := gaugeRel_of_quot_eq A (hp₁.trans hp₂.symm)
    rcases hrel with ⟨t, _, ht⟩
    apply evalLinear_injective hA
    intro e
    rw [← hzw₁ e, ← hzw₂ e, ← ht, torusActD_preserves_zw]

/-- (1b) `T`-orbits preserve complex moment map fibers. -/
private lemma sameTOrbit_preserves_fiber [DecidableEq k] {n m : Nat} {A : ArrData n m}
    (lam : Fin n → k) {x y : HypertoricVar k A}
    (hx : InMomentFiber A lam x) (hxy : SameTOrbit A x y) :
    InMomentFiber A lam y := by
  rcases hx with ⟨p₁, hp₁, hzw₁⟩
  rcases hxy with ⟨p, q, t, hp, hq, ht⟩
  rcases gaugeRel_of_quot_eq A (hp₁.trans hp.symm) with ⟨s, _, hs⟩
  refine ⟨q, hq, fun e => ?_⟩
  rw [← ht, torusActD_preserves_zw, ← hs, torusActD_preserves_zw, hzw₁ e]

/-! ## Section 2: Combinatorial Orbit Bijection, Finiteness, Stabilizers, and Chambers -/

private lemma same_sign_same_D_orbit [DecidableEq k] {m : Nat} {p q : CotangentPt k m}
    (hzw : ∀ e : Fin m, p.z e * p.w e = q.z e * q.w e)
    (hsgn : ∀ e : Fin m, signOfPair (p.z e) (p.w e) = signOfPair (q.z e) (q.w e)) :
    ∃ t : Torus k m, torusActD t p = q := by
  let t : Torus k m := fun e =>
    if hpz : p.z e = 0 then
      if hpw : p.w e = 0 then 1
      else if hqw : q.w e = 0 then 1
      else Units.mk0 (p.w e * (q.w e)⁻¹) (mul_ne_zero hpw (inv_ne_zero hqw))
    else if hqz : q.z e = 0 then 1
    else Units.mk0 (q.z e * (p.z e)⁻¹) (mul_ne_zero hqz (inv_ne_zero hpz))
  refine ⟨t, ?_⟩
  cases p with | mk pz pw =>
  cases q with | mk qz qw =>
  dsimp only [torusActD]
  congr 1
  · funext e
    have hse := hsgn e
    dsimp only [t, signOfPair] at hse ⊢
    by_cases hpz : pz e = 0
    · rw [dif_pos hpz]
      rw [if_pos hpz] at hse
      have hqz : qz e = 0 := by
        by_contra hq
        rw [if_neg hq] at hse
        by_cases hpw : pw e = 0 <;> by_cases hqw : qw e = 0 <;> simp [hpw, hqw] at hse
      rw [hpz, hqz, mul_zero]
    · rw [dif_neg hpz]
      rw [if_neg hpz] at hse
      have hqz : qz e ≠ 0 := by
        intro hq; rw [if_pos hq] at hse
        by_cases hpw : pw e = 0 <;> by_cases hqw : qw e = 0 <;> simp [hpw, hqw] at hse
      rw [dif_neg hqz]
      change (qz e * (pz e)⁻¹) * pz e = qz e
      rw [mul_assoc, inv_mul_cancel₀ hpz, mul_one]
  · funext e
    have hse := hsgn e
    dsimp only [t, signOfPair] at hse ⊢
    by_cases hpz : pz e = 0
    · rw [dif_pos hpz]
      rw [if_pos hpz] at hse
      have hqz : qz e = 0 := by
        by_contra hq
        rw [if_neg hq] at hse
        by_cases hpw : pw e = 0 <;> by_cases hqw : qw e = 0 <;> simp [hpw, hqw] at hse
      rw [if_pos hqz] at hse
      by_cases hpw : pw e = 0
      · rw [dif_pos hpw]
        rw [if_pos hpw] at hse
        have hqw : qw e = 0 := by
          by_contra hq; rw [if_neg hq] at hse; cases hse
        rw [hpw, hqw, mul_zero]
      · rw [dif_neg hpw]
        rw [if_neg hpw] at hse
        have hqw : qw e ≠ 0 := by
          intro hq; rw [if_pos hq] at hse; cases hse
        rw [dif_neg hqw]
        change (pw e * (qw e)⁻¹)⁻¹ * pw e = qw e
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ hpw, mul_one]
    · rw [dif_neg hpz]
      rw [if_neg hpz] at hse
      have hqz : qz e ≠ 0 := by
        intro hq; rw [if_pos hq] at hse
        by_cases hpw : pw e = 0 <;> by_cases hqw : qw e = 0 <;> simp [hpw, hqw] at hse
      rw [dif_neg hqz]
      change (qz e * (pz e)⁻¹)⁻¹ * pw e = qw e
      rw [mul_inv_rev, inv_inv]
      calc (pz e * (qz e)⁻¹) * pw e
          = (pz e * pw e) * (qz e)⁻¹ := by ring
        _ = (qz e * qw e) * (qz e)⁻¹ := by rw [hzw e]
        _ = qw e * (qz e * (qz e)⁻¹) := by ring
        _ = qw e * 1 := by rw [mul_inv_cancel₀ hqz]
        _ = qw e := mul_one _

private def signOfHypertoric [DecidableEq k] {n m : Nat} (A : ArrData n m) :
    HypertoricVar k A → (Fin m → Sign) :=
  Quot.lift (fun p e => signOfPair (p.1.z e) (p.1.w e))
    (fun _ _ hrel => by
      rcases hrel with ⟨t, _, ht⟩
      funext e
      rw [← ht, torusActD_preserves_sign])

private lemma signOfHypertoric_eq_of_sameTOrbit [DecidableEq k] {n m : Nat} {A : ArrData n m}
    {x y : HypertoricVar k A} (h : SameTOrbit A x y) :
    signOfHypertoric A x = signOfHypertoric A y := by
  rcases h with ⟨p, q, t, rfl, rfl, ht⟩
  funext e
  dsimp only [signOfHypertoric]
  rw [← ht, torusActD_preserves_sign]

private lemma signOfHypertoric_feas [DecidableEq k] {n m : Nat} {A : ArrData n m} {lam : Fin n → k}
    {x : HypertoricVar k A} (hx : InMomentFiber A lam x) :
    FeasSign A lam (signOfHypertoric A x) := by
  rcases hx with ⟨p, rfl, hzw⟩
  refine ⟨p.2.2, fun e => ?_⟩
  dsimp only [signOfHypertoric, signOfPair]
  rw [← hzw e]
  by_cases hz : p.1.z e = 0
  · rw [if_pos hz, hz, zero_mul]
    by_cases hw : p.1.w e = 0 <;> simp [hw]
  · rw [if_neg hz]
    by_cases hw : p.1.w e = 0
    · rw [if_pos hw, hw, mul_zero]; simp
    · rw [if_neg hw]; simp [mul_ne_zero hz hw]

private def canonRep {n m : Nat} (A : ArrData n m) (lam : Fin n → k) (eps : Fin m → Sign) :
    CotangentPt k m where
  z e := match eps e with
    | .pos => 1
    | .neg => 0
    | .zero => 0
    | .both => 1
  w e := match eps e with
    | .pos => 0
    | .neg => 1
    | .zero => 0
    | .both => evalLinear A e lam

private lemma canonRep_zw {n m : Nat} (A : ArrData n m) (lam : Fin n → k)
    {eps : Fin m → Sign} (heps : FeasSign A lam eps) (e : Fin m) :
    (canonRep A lam eps).z e * (canonRep A lam eps).w e = evalLinear A e lam := by
  dsimp only [canonRep]
  have hcomp := heps.2 e
  cases he : eps e with
  | pos =>
    have h0 : evalLinear A e lam = 0 := hcomp.mpr (by rw [he]; intro h; cases h)
    rw [h0, mul_zero]
  | neg =>
    have h0 : evalLinear A e lam = 0 := hcomp.mpr (by rw [he]; intro h; cases h)
    rw [h0, zero_mul]
  | zero =>
    have h0 : evalLinear A e lam = 0 := hcomp.mpr (by rw [he]; intro h; cases h)
    rw [h0, mul_zero]
  | both =>
    exact one_mul _

private lemma canonRep_sign [DecidableEq k] {n m : Nat} (A : ArrData n m) (lam : Fin n → k)
    {eps : Fin m → Sign} (heps : FeasSign A lam eps) (e : Fin m) :
    signOfPair ((canonRep A lam eps).z e) ((canonRep A lam eps).w e) = eps e := by
  dsimp only [canonRep, signOfPair]
  have hcomp := heps.2 e
  cases he : eps e with
  | pos => simp
  | neg => simp
  | zero => simp
  | both =>
    have hne : evalLinear A e lam ≠ 0 := by
      intro h0
      exact (hcomp.mp h0) he
    simp [hne]

private def canonStablePt [DecidableEq k] {n m : Nat} (A : ArrData n m) (lam : Fin n → k)
    {eps : Fin m → Sign} (heps : FeasSign A lam eps) : StableMomentPt k A :=
  ⟨canonRep A lam eps,
    ⟨lam, canonRep_zw A lam heps⟩,
    by
      rcases heps.1 with ⟨x, hx⟩
      refine ⟨x, fun e => ?_⟩
      change match signOfPair ((canonRep A lam eps).z e) ((canonRep A lam eps).w e) with
        | .pos => 0 < evalArr A e x
        | .neg => evalArr A e x < 0
        | .zero => evalArr A e x = 0
        | .both => True
      rw [canonRep_sign A lam heps e]
      exact hx e⟩

private lemma sameTOrbit_of_eq_sign [DecidableEq k] {n m : Nat} {A : ArrData n m} {lam : Fin n → k}
    {x y : HypertoricVar k A} (hx : InMomentFiber A lam x) (hy : InMomentFiber A lam y)
    (hs : signOfHypertoric A x = signOfHypertoric A y) :
    SameTOrbit A x y := by
  rcases hx with ⟨p, rfl, hzw_p⟩
  rcases hy with ⟨q, rfl, hzw_q⟩
  have hzw : ∀ e, p.1.z e * p.1.w e = q.1.z e * q.1.w e := fun e => (hzw_p e).trans (hzw_q e).symm
  have hsgn : ∀ e, signOfPair (p.1.z e) (p.1.w e) = signOfPair (q.1.z e) (q.1.w e) := fun e =>
    congrFun hs e
  rcases same_sign_same_D_orbit hzw hsgn with ⟨t, ht⟩
  exact ⟨p, q, t, rfl, rfl, ht⟩

/-- (1c, part 1) Explicit bijection between `OrbitInFiber A lam` and `FeasSign A lam`. -/
private lemma orbit_bijection [DecidableEq k] {n m : Nat} (A : ArrData n m) (lam : Fin n → k) :
    ∃ f : OrbitInFiber (k := k) A lam → { eps : Fin m → Sign // FeasSign A lam eps },
      Function.Bijective f := by
  let f : OrbitInFiber (k := k) A lam → { eps : Fin m → Sign // FeasSign A lam eps } :=
    Quot.lift (fun x => ⟨signOfHypertoric A x.1, signOfHypertoric_feas x.2⟩)
      (fun _ _ hrel => Subtype.ext (signOfHypertoric_eq_of_sameTOrbit hrel))
  refine ⟨f, ?_, ?_⟩
  · intro o₁ o₂ h
    induction o₁ using Quot.ind with | _ x₁ =>
    induction o₂ using Quot.ind with | _ x₂ =>
    apply Quot.sound
    exact sameTOrbit_of_eq_sign x₁.2 x₂.2 (congrArg Subtype.val h)
  · rintro ⟨eps, heps⟩
    let p : StableMomentPt k A := canonStablePt A lam heps
    let x : HypertoricVar k A := Quot.mk (GaugeRel A) p
    have hx : InMomentFiber A lam x := ⟨p, rfl, canonRep_zw A lam heps⟩
    refine ⟨Quot.mk _ ⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    funext e
    exact canonRep_sign A lam heps e

private def signDigit : Sign → Nat
  | .pos => 0
  | .neg => 1
  | .zero => 2
  | .both => 0

private lemma signDigit_lt_three (s : Sign) : signDigit s < 3 := by
  cases s <;> decide

private lemma signDigit_inj_of_ne_both {s₁ s₂ : Sign}
    (h₁ : s₁ ≠ .both) (h₂ : s₂ ≠ .both) (heq : signDigit s₁ = signDigit s₂) :
    s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [signDigit] at heq h₁ h₂ ⊢

private def encodeSignList {m : Nat} (eps : Fin m → Sign) :
    (l : List (Fin m)) → Fin (3 ^ l.length)
  | [] => ⟨0, Nat.zero_lt_one⟩
  | e :: rest =>
    let r := encodeSignList eps rest
    ⟨signDigit (eps e) + 3 * r.1, by
      have h1 : signDigit (eps e) < 3 := signDigit_lt_three (eps e)
      have h2 : r.1 < 3 ^ rest.length := r.2
      have hpow : 3 ^ (e :: rest).length = 3 * 3 ^ rest.length := by
        dsimp only [List.length_cons]
        rw [pow_succ']
      omega⟩

private lemma encodeSignList_eq_imp {m : Nat} {eps₁ eps₂ : Fin m → Sign} :
    ∀ (l : List (Fin m)),
      (encodeSignList eps₁ l).1 = (encodeSignList eps₂ l).1 →
      ∀ e ∈ l, signDigit (eps₁ e) = signDigit (eps₂ e)
  | [], _, _, he => by cases he
  | a :: rest, heq, e, he => by
    dsimp only [encodeSignList] at heq
    have hd1 : signDigit (eps₁ a) < 3 := signDigit_lt_three (eps₁ a)
    have hd2 : signDigit (eps₂ a) < 3 := signDigit_lt_three (eps₂ a)
    have hhead : signDigit (eps₁ a) = signDigit (eps₂ a) := by omega
    have htail : (encodeSignList eps₁ rest).1 = (encodeSignList eps₂ rest).1 := by omega
    rcases List.mem_cons.mp he with rfl | hmem
    · exact hhead
    · exact encodeSignList_eq_imp rest htail e hmem

/-- (1c, part 2) Constructive finiteness of feasible orbits with explicit bound `<= 3^{|F_lam|}`. -/
private lemma orbit_finiteness [DecidableEq k] {n m : Nat} (A : ArrData n m) (lam : Fin n → k) :
    ∃ (N : Nat) (inj : { eps : Fin m → Sign // FeasSign A lam eps } → Fin N),
      Function.Injective inj ∧ N ≤ 3 ^ (flatOf A lam).card := by
  let fl : List (Fin m) := (List.finRange m).filter (fun e => decide (evalLinear A e lam = 0))
  have hnd : fl.Nodup := List.Nodup.filter _ (List.nodup_finRange m)
  have hmem_iff : ∀ e : Fin m, e ∈ fl ↔ e ∈ flatOf A lam := fun e => by
    simp [fl, flatOf]
  have hfin : fl.toFinset = flatOf A lam := by
    ext e; rw [List.mem_toFinset, hmem_iff]
  have hlen : fl.length = (flatOf A lam).card := by
    rw [← hfin, List.toFinset_card_of_nodup hnd]
  refine ⟨3 ^ fl.length, fun s => encodeSignList s.1 fl, ?_, by rw [hlen]⟩
  intro ⟨eps₁, h₁⟩ ⟨eps₂, h₂⟩ heq
  apply Subtype.ext
  funext e
  by_cases h0 : evalLinear A e lam = 0
  · have hmem : e ∈ fl := (hmem_iff e).mpr (by rw [flatOf, Finset.mem_filter]; exact ⟨Finset.mem_univ e, h0⟩)
    have hdig := encodeSignList_eq_imp fl (congrArg Fin.val heq) e hmem
    exact signDigit_inj_of_ne_both ((h₁.2 e).mp h0) ((h₂.2 e).mp h0) hdig
  · have hb1 : eps₁ e = .both := by
      cases h : eps₁ e with
      | both => rfl
      | pos => exact False.elim (h0 ((h₁.2 e).mpr (by rw [h]; intro hc; cases hc)))
      | neg => exact False.elim (h0 ((h₁.2 e).mpr (by rw [h]; intro hc; cases hc)))
      | zero => exact False.elim (h0 ((h₁.2 e).mpr (by rw [h]; intro hc; cases hc)))
    have hb2 : eps₂ e = .both := by
      cases h : eps₂ e with
      | both => rfl
      | pos => exact False.elim (h0 ((h₂.2 e).mpr (by rw [h]; intro hc; cases hc)))
      | neg => exact False.elim (h0 ((h₂.2 e).mpr (by rw [h]; intro hc; cases hc)))
      | zero => exact False.elim (h0 ((h₂.2 e).mpr (by rw [h]; intro hc; cases hc)))
    exact hb1.trans hb2.symm

/-- (1d) Exact stabilizer group isomorphism `Stab_T(x) ~= (k^*)^{|Z(eps)|}`. -/
private lemma stabilizer_iso [DecidableEq k] {n m : Nat} {A : ArrData n m} (hA : IsSmoothUnimodular A)
    (p : StableMomentPt k A) :
    let eps : Fin m → Sign := fun e => signOfPair (p.1.z e) (p.1.w e)
    let x : HypertoricVar k A := Quot.mk (GaugeRel A) p
    ∃ φ : ({ e : Fin m // e ∈ zeroSet eps } → kˣ) → { g : Torus k n // InTStab A x g },
      Function.Bijective φ ∧
      ∀ u₁ u₂, (φ (fun e => u₁ e * u₂ e)).1 = torusMul (φ u₁).1 (φ u₂).1 := by
  intro eps x
  let liftT : ({ e : Fin m // e ∈ zeroSet eps } → kˣ) → Torus k m :=
    fun u e => if h : e ∈ zeroSet eps then u ⟨e, h⟩ else 1
  have hlift_fix : ∀ u, torusActD (liftT u) p.1 = p.1 := fun u => by
    cases hp : p.1 with | mk pz pw =>
    dsimp only [torusActD]
    congr 1
    · funext e
      dsimp only [liftT]
      by_cases he : e ∈ zeroSet eps
      · rw [dif_pos he]
        rw [zeroSet, Finset.mem_filter] at he
        have hse : signOfPair (pz e) (pw e) = .zero := by
          have := he.2; dsimp only [eps] at this; rw [hp] at this; exact this
        have hpz : pz e = 0 := by
          dsimp only [signOfPair] at hse
          by_cases h1 : pz e = 0
          · exact h1
          · rw [if_neg h1] at hse; by_cases h2 : pw e = 0 <;> simp [h2] at hse
        rw [hpz, mul_zero]
      · rw [dif_neg he]; exact one_mul _
    · funext e
      dsimp only [liftT]
      by_cases he : e ∈ zeroSet eps
      · rw [dif_pos he]
        rw [zeroSet, Finset.mem_filter] at he
        have hse : signOfPair (pz e) (pw e) = .zero := by
          have := he.2; dsimp only [eps] at this; rw [hp] at this; exact this
        have hpw : pw e = 0 := by
          dsimp only [signOfPair] at hse
          by_cases h1 : pz e = 0
          · rw [if_pos h1] at hse
            by_cases h2 : pw e = 0
            · exact h2
            · rw [if_neg h2] at hse; cases hse
          · rw [if_neg h1] at hse; by_cases h2 : pw e = 0 <;> simp [h2] at hse
        rw [hpw, mul_zero]
      · rw [dif_neg he]; simp
  let φ : ({ e : Fin m // e ∈ zeroSet eps } → kˣ) → { g : Torus k n // InTStab A x g } :=
    fun u =>
      ⟨betaMap A (liftT u),
        ⟨p, liftT u, torusOne k m, rfl, rfl, inGaugeK_one A,
          by rw [torusOne_mul]; exact hlift_fix u⟩⟩
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · intro u₁ u₂ heq
    have hbeta : betaMap A (liftT u₁) = betaMap A (liftT u₂) := congrArg Subtype.val heq
    let t : Torus k m := torusMul (liftT u₁) (torusInv (liftT u₂))
    have htK : InGaugeK A t := by
      dsimp only [InGaugeK, t]
      rw [betaMap_mul, betaMap_inv, hbeta, torusMul_inv]
    have hsupp : ∀ e : Fin m, e ∉ zeroSet eps → t e = 1 := fun e he => by
      dsimp only [t, torusMul, torusInv, liftT]
      simp only [dif_neg he, inv_one, mul_one]
    have htone : t = torusOne k m := gauge_supported_on_zeroSet_eq_one hA p.2.2 htK hsupp
    funext ⟨e, he⟩
    have hte : (liftT u₁ e) * (liftT u₂ e)⁻¹ = 1 := congrFun htone e
    dsimp only [liftT] at hte
    simp only [dif_pos he] at hte
    calc u₁ ⟨e, he⟩ = (u₁ ⟨e, he⟩ * (u₂ ⟨e, he⟩)⁻¹) * u₂ ⟨e, he⟩ := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = 1 * u₂ ⟨e, he⟩ := by rw [hte]
      _ = u₂ ⟨e, he⟩ := one_mul _
  · rintro ⟨g, q, t, s, hqx, hbt, hsK, hfix⟩
    rcases gaugeRel_of_quot_eq A hqx with ⟨r, _, hrp⟩
    let u_tot : Torus k m := torusMul s t
    have hfix_p : torusActD u_tot p.1 = p.1 := by
      have hfix' : torusActD u_tot q.1 = q.1 := hfix
      calc torusActD u_tot p.1
          = torusActD u_tot (torusActD r q.1) := by rw [← hrp]
        _ = torusActD (torusMul u_tot r) q.1 := (torusActD_mul u_tot r q.1).symm
        _ = torusActD (torusMul r u_tot) q.1 := by rw [torusMul_comm]
        _ = torusActD r (torusActD u_tot q.1) := torusActD_mul r u_tot q.1
        _ = torusActD r q.1 := by rw [hfix']
        _ = p.1 := hrp
    refine ⟨fun ⟨e, _⟩ => u_tot e, ?_⟩
    apply Subtype.ext
    have hlift_eq : liftT (fun ⟨e, _⟩ => u_tot e) = u_tot := by
      funext e
      dsimp only [liftT]
      by_cases he : e ∈ zeroSet eps
      · rw [dif_pos he]
      · rw [dif_neg he]
        exact (fix_pt_implies_one_outside_zeroSet hfix_p he).symm
    change betaMap A (liftT (fun ⟨e, _⟩ => u_tot e)) = g
    rw [hlift_eq]
    dsimp only [u_tot]
    rw [betaMap_mul, hsK, hbt, torusOne_mul]
  · intro u₁ u₂
    change betaMap A (liftT (fun e => u₁ e * u₂ e)) =
      torusMul (betaMap A (liftT u₁)) (betaMap A (liftT u₂))
    have hmul : liftT (fun e => u₁ e * u₂ e) = torusMul (liftT u₁) (liftT u₂) := by
      funext e
      dsimp only [liftT, torusMul]
      by_cases he : e ∈ zeroSet eps
      · simp only [dif_pos he]
      · simp only [dif_neg he, mul_one]
    rw [hmul, betaMap_mul]

private lemma trivial_stab_of_empty_zeroSet [DecidableEq k] {n m : Nat} {A : ArrData n m}
    (hA : IsSmoothUnimodular A) (p : StableMomentPt k A)
    (hzero : zeroSet (fun e => signOfPair (p.1.z e) (p.1.w e)) = ∅) (g : Torus k n) :
    InTStab A (Quot.mk (GaugeRel A) p) g ↔ g = torusOne k n := by
  rcases stabilizer_iso hA p with ⟨φ, ⟨_, hsurj⟩, hmul⟩
  constructor
  · intro hg
    rcases hsurj ⟨g, hg⟩ with ⟨u, hu⟩
    have hu_mul : (fun e => u e * u e) = u := by
      funext ⟨e, he⟩
      rw [hzero] at he; cases he
    have hgg : torusMul g g = g := by
      have h1 := hmul u u
      rw [hu_mul, hu] at h1
      exact h1.symm
    funext i
    have hi : g i * g i = g i := congrFun hgg i
    calc g i = (g i * g i) * (g i)⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = g i * (g i)⁻¹ := by rw [hi]
      _ = 1 := mul_inv_cancel _
  · intro hg
    rw [hg]
    exact ⟨p, torusOne k m, torusOne k m, rfl, betaMap_one A, inGaugeK_one A,
      by rw [torusOne_mul, torusActD_one]⟩

/-- (1e) Generic fiber (`F_lam = empty`) is a single free `T`-orbit. -/
private lemma generic_fiber_single_free_orbit [DecidableEq k] {n m : Nat} {A : ArrData n m}
    (hA : IsSmoothUnimodular A) (lam : Fin n → k)
    (hgen : ∀ e : Fin m, evalLinear A e lam ≠ 0) :
    (∃ x : HypertoricVar k A, InMomentFiber A lam x) ∧
    (∀ x y : HypertoricVar k A, InMomentFiber A lam x → InMomentFiber A lam y → SameTOrbit A x y) ∧
    (∀ (x : HypertoricVar k A) (g : Torus k n),
      InMomentFiber A lam x → (InTStab A x g ↔ g = torusOne k n)) := by
  let eps_both : Fin m → Sign := fun _ => .both
  have hfeas : FeasSign A lam eps_both :=
    ⟨⟨fun _ => 0, fun _ => trivial⟩, fun e => ⟨fun h0 => False.elim (hgen e h0), fun h => False.elim (h rfl)⟩⟩
  have hsign_eq : ∀ {x : HypertoricVar k A}, InMomentFiber A lam x → signOfHypertoric A x = eps_both := by
    intro x hx
    have hf := signOfHypertoric_feas hx
    funext e
    cases h : signOfHypertoric A x e with
    | both => rfl
    | pos => exact False.elim (hgen e ((hf.2 e).mpr (by rw [h]; intro hc; cases hc)))
    | neg => exact False.elim (hgen e ((hf.2 e).mpr (by rw [h]; intro hc; cases hc)))
    | zero => exact False.elim (hgen e ((hf.2 e).mpr (by rw [h]; intro hc; cases hc)))
  refine ⟨?_, ?_, ?_⟩
  · let p := canonStablePt A lam hfeas
    exact ⟨Quot.mk (GaugeRel A) p, p, rfl, canonRep_zw A lam hfeas⟩
  · intro x y hx hy
    exact sameTOrbit_of_eq_sign hx hy ((hsign_eq hx).trans (hsign_eq hy).symm)
  · intro x g hx
    rcases hx with ⟨p, rfl, hzw⟩
    have hsp : (fun e => signOfPair (p.1.z e) (p.1.w e)) = eps_both :=
      hsign_eq ⟨p, rfl, hzw⟩
    have hzero : zeroSet (fun e => signOfPair (p.1.z e) (p.1.w e)) = ∅ := by
      ext e; rw [zeroSet, Finset.mem_filter]
      have hbe : signOfPair (p.1.z e) (p.1.w e) = .both := congrFun hsp e
      simp [hbe]
    exact trivial_stab_of_empty_zeroSet hA p hzero g

private def ratMinList : List Rat → Rat
  | [] => 1
  | r :: rest => min r (ratMinList rest)

private lemma ratMinList_pos : ∀ l : List Rat, (∀ r ∈ l, (0 : Rat) < r) → 0 < ratMinList l
  | [], _ => by decide
  | r :: rest, h => by
    dsimp only [ratMinList]
    exact lt_min (h r List.mem_cons_self)
      (ratMinList_pos rest (fun s hs => h s (List.mem_cons_of_mem r hs)))

private lemma ratMinList_le : ∀ (l : List Rat) (r : Rat), r ∈ l → ratMinList l ≤ r
  | [], _, hr => by cases hr
  | a :: rest, r, hr => by
    dsimp only [ratMinList]
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ratMinList_le rest r hmem)

/-- (1f) Every feasible orbit in `p^{-1}(lam)` lies in the face-closure of an open
`n`-dimensional free `T`-orbit (`zeroSet eps_max = empty`). -/
private lemma chamber_stratification {n m : Nat} {A : ArrData n m} (hA : IsSmoothUnimodular A)
    (lam : Fin n → k) (eps : Fin m → Sign) (heps : FeasSign A lam eps) :
    ∃ eps_max : Fin m → Sign,
      FeasSign A lam eps_max ∧ zeroSet eps_max = ∅ ∧ FaceLe eps eps_max := by
  rcases heps.1 with ⟨x, hx⟩
  have hinter : ∃ y : Fin n → Rat, ∀ e ∈ zeroSet eps, evalArr A e y = 0 := by
    refine ⟨x, fun e he => ?_⟩
    rw [zeroSet, Finset.mem_filter] at he
    have hxe := hx e
    rw [he.2] at hxe
    exact hxe
  rcases hA.simple_unimodular (zeroSet eps) hinter with ⟨v, hv⟩
  let w : Fin n → Rat := fun i => ∑ e ∈ zeroSet eps, (v e i : Rat)
  let dir : Fin m → Rat := fun e => ∑ i : Fin n, (A.a e i : Rat) * w i
  have hdir_zero : ∀ e ∈ zeroSet eps, dir e = 1 := fun e he => by
    dsimp only [dir, w]
    simp_rw [Finset.mul_sum]
    rw [finset_sum_comm]
    refine (Finset.sum_eq_single e ?_ ?_).trans ?_
    · intro e' he' hne
      have hsum : ∑ i : Fin n, (A.a e i : Rat) * (v e' i : Rat) =
          ((∑ i : Fin n, A.a e i * v e' i : Int) : Rat) := by
        rw [Int.cast_sum]; refine Finset.sum_congr rfl fun i _ => (Int.cast_mul _ _).symm
      rw [hsum, hv e he e' he', if_neg (Ne.symm hne), Int.cast_zero]
    · intro hmem; exact False.elim (hmem he)
    · have hsum : ∑ i : Fin n, (A.a e i : Rat) * (v e i : Rat) =
          ((∑ i : Fin n, A.a e i * v e i : Int) : Rat) := by
        rw [Int.cast_sum]; refine Finset.sum_congr rfl fun i _ => (Int.cast_mul _ _).symm
      rw [hsum, hv e he e he, if_pos rfl, Int.cast_one]
  let margin : Fin m → Rat := fun e =>
    match eps e with
    | .pos => (evalArr A e x) / (2 * (|dir e| + 1))
    | .neg => (- evalArr A e x) / (2 * (|dir e| + 1))
    | .zero => 1
    | .both => 1
  have hden_pos : ∀ e : Fin m, (0 : Rat) < 2 * (|dir e| + 1) := fun e => by
    have h1 : (0 : Rat) ≤ |dir e| := abs_nonneg _
    have h2 : (0 : Rat) < |dir e| + 1 := add_pos_of_nonneg_of_pos h1 zero_lt_one
    exact Rat.mul_pos rat_zero_lt_two h2
  have hmargin_pos : ∀ e : Fin m, (0 : Rat) < margin e := fun e => by
    have hxe := hx e
    dsimp only [margin]
    cases he : eps e with
    | pos =>
      rw [he] at hxe
      exact rat_div_pos hxe (hden_pos e)
    | neg =>
      rw [he] at hxe
      exact rat_div_pos (neg_pos.mpr hxe) (hden_pos e)
    | zero => exact zero_lt_one
    | both => exact zero_lt_one
  let δ : Rat := ratMinList ((List.finRange m).map margin)
  have hδ_pos : (0 : Rat) < δ :=
    ratMinList_pos _ (fun r hr => by
      rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
      exact hmargin_pos e)
  have hδ_le : ∀ e : Fin m, δ ≤ margin e := fun e =>
    ratMinList_le _ _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
  let x' : Fin n → Rat := fun i => x i + δ * w i
  have heval_x' : ∀ e : Fin m, evalArr A e x' = evalArr A e x + δ * dir e := fun e => by
    dsimp only [evalArr, x', dir]
    have h1 : ∑ i : Fin n, (A.a e i : Rat) * (x i + δ * w i) =
        (∑ i : Fin n, (A.a e i : Rat) * x i) + δ * (∑ i : Fin n, (A.a e i : Rat) * w i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; ring
  let eps_max : Fin m → Sign := fun e => if eps e = .zero then .pos else eps e
  refine ⟨eps_max, ⟨⟨x', ?_⟩, ?_⟩, ?_, ?_⟩
  · intro e
    have hxe := hx e
    rw [heval_x' e]
    dsimp only [eps_max]
    cases he : eps e with
    | zero =>
      rw [if_pos rfl]
      rw [he] at hxe
      have hmem : e ∈ zeroSet eps := by rw [zeroSet, Finset.mem_filter]; exact ⟨Finset.mem_univ e, he⟩
      rw [hxe, hdir_zero e hmem, zero_add, mul_one]
      exact hδ_pos
    | pos =>
      rw [if_neg (by intro hc; cases hc)]
      rw [he] at hxe
      have hle := hδ_le e
      dsimp only [margin] at hle
      rw [he] at hle
      have hmul : δ * (2 * (|dir e| + 1)) ≤ evalArr A e x :=
        rat_mul_le_of_le_div (hden_pos e) hle
      have hstep1 : -(δ * |dir e|) ≤ δ * dir e := by
        have h1 : -|dir e| ≤ dir e := neg_abs_le (dir e)
        have h2 := Rat.mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
        rw [mul_neg] at h2
        exact h2
      have hstep2 : δ * |dir e| < evalArr A e x := by
        have h1 : |dir e| < 2 * (|dir e| + 1) := by
          have habs : (0 : Rat) ≤ |dir e| := abs_nonneg _
          have hpos : (0 : Rat) < |dir e| + 2 :=
            add_pos_of_nonneg_of_pos habs rat_zero_lt_two
          calc |dir e| < |dir e| + (|dir e| + 2) := lt_add_of_pos_right _ hpos
            _ = 2 * (|dir e| + 1) := by ring
        exact lt_of_lt_of_le (Rat.mul_lt_mul_of_pos_left h1 hδ_pos) hmul
      have hpos : 0 < evalArr A e x - δ * |dir e| := sub_pos.mpr hstep2
      calc (0 : Rat) < evalArr A e x - δ * |dir e| := hpos
        _ = evalArr A e x + -(δ * |dir e|) := sub_eq_add_neg _ _
        _ ≤ evalArr A e x + δ * dir e := add_le_add_right hstep1 _
    | neg =>
      rw [if_neg (by intro hc; cases hc)]
      rw [he] at hxe
      have hle := hδ_le e
      dsimp only [margin] at hle
      rw [he] at hle
      have hmul : δ * (2 * (|dir e| + 1)) ≤ -evalArr A e x :=
        rat_mul_le_of_le_div (hden_pos e) hle
      have hstep1 : δ * dir e ≤ δ * |dir e| :=
        Rat.mul_le_mul_of_nonneg_left (le_abs_self (dir e)) (le_of_lt hδ_pos)
      have hstep2 : δ * |dir e| < -evalArr A e x := by
        have h1 : |dir e| < 2 * (|dir e| + 1) := by
          have habs : (0 : Rat) ≤ |dir e| := abs_nonneg _
          have hpos : (0 : Rat) < |dir e| + 2 :=
            add_pos_of_nonneg_of_pos habs rat_zero_lt_two
          calc |dir e| < |dir e| + (|dir e| + 2) := lt_add_of_pos_right _ hpos
            _ = 2 * (|dir e| + 1) := by ring
        exact lt_of_lt_of_le (Rat.mul_lt_mul_of_pos_left h1 hδ_pos) hmul
      have hneg : evalArr A e x + δ * |dir e| < 0 := by
        have h1 := sub_neg.mpr hstep2
        have h2 : evalArr A e x + δ * |dir e| = δ * |dir e| - -evalArr A e x := by ring
        rw [h2]; exact h1
      exact lt_of_le_of_lt (add_le_add_right hstep1 _) hneg
    | both =>
      rw [if_neg (by intro hc; cases hc)]
      trivial
  · intro e
    dsimp only [eps_max]
    rw [heps.2 e]
    cases h : eps e <;> simp
  · ext e
    rw [zeroSet, Finset.mem_filter]
    dsimp only [eps_max]
    cases h : eps e <;> simp
  · intro e
    dsimp only [eps_max]
    by_cases h : eps e = .zero
    · exact Or.inr h
    · rw [if_neg h]; exact Or.inl rfl

end GeneralHypertoric

/-! ## Section 3: Braid Arrangement `B_d` (`d >= 2`) -/

section BraidArrangement

private lemma braidEdges_mem_iff {d : Nat} (p : Fin d × Fin d) :
    p ∈ braidEdges d ↔ p.1.1 < p.2.1 := by
  dsimp only [braidEdges]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨j, hj, hpair⟩
    rw [List.mem_filter] at hj
    rw [← hpair]
    exact of_decide_eq_true hj.2
  · intro hlt
    refine ⟨p.1, List.mem_finRange p.1, ?_⟩
    rw [List.mem_map]
    refine ⟨p.2, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_finRange p.2, decide_eq_true hlt⟩

private lemma braidEdges_nodup (d : Nat) : (braidEdges d).Nodup := by
  dsimp only [braidEdges]
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    refine List.Nodup.map (fun _ _ h => congrArg Prod.snd h) ?_
    exact List.Nodup.filter _ (List.nodup_finRange d)
  · refine List.Pairwise.imp ?_ (List.nodup_finRange d)
    intro i₁ i₂ hne p hp₁ hp₂
    rw [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, hpair⟩
    exact hne (congrArg Prod.fst hpair).symm

private lemma list_nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso; apply hnd.1
        rw [show x = xs[j']'(Nat.lt_of_succ_lt_succ hj) from heq]
        exact List.getElem_mem _
    | succ i' =>
      cases j with
      | zero =>
        exfalso; apply hnd.1
        rw [show x = xs[i']'(Nat.lt_of_succ_lt_succ hi) from heq.symm]
        exact List.getElem_mem _
      | succ j' =>
        exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private lemma braidEdge_lt {d : Nat} (e : Fin (braidEdges d).length) :
    ((braidEdges d)[e.1]'e.2).1.1 < ((braidEdges d)[e.1]'e.2).2.1 :=
  (braidEdges_mem_iff _).mp (List.getElem_mem e.2)

private lemma braidArr_eval_as_diff {d : Nat}
    (e : Fin (braidEdges d).length) (x : Fin (d - 1) → Rat) :
    let X : Fin d → Rat := fun r => if h : r.1 < d - 1 then x ⟨r.1, h⟩ else 0
    let p := (braidEdges d)[e.1]'e.2
    evalArr (braidArr d) e x = X p.1 - X p.2 + (3 ^ e.1 : Rat) := by
  intro X p
  dsimp only [evalArr, braidArr]
  congr 1
  have hsplit : ∀ (u : Fin d),
      (∑ r : Fin (d - 1), (if u.1 = r.1 then (1 : Rat) else 0) * x r) = X u := fun u => by
    dsimp only [X]
    by_cases hu : u.1 < d - 1
    · rw [dif_pos hu]
      refine (Finset.sum_eq_single (⟨u.1, hu⟩ : Fin (d - 1)) ?_ ?_).trans ?_
      · intro r _ hne
        have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h.symm)
        rw [if_neg hne', zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [if_pos rfl, one_mul]
    · rw [dif_neg hu]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : u.1 ≠ r.1 := by omega
      rw [if_neg hne, zero_mul]
  have hsub : ∑ r : Fin (d - 1),
      (((if p.1.1 = r.1 then (1 : Int) else 0) - (if p.2.1 = r.1 then 1 else 0) : Int) : Rat) * x r =
      (∑ r : Fin (d - 1), (if p.1.1 = r.1 then (1 : Rat) else 0) * x r) -
      (∑ r : Fin (d - 1), (if p.2.1 = r.1 then (1 : Rat) else 0) * x r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : p.1.1 = r.1 <;> by_cases h2 : p.2.1 = r.1 <;> simp [h1, h2]
  rw [hsub, hsplit p.1, hsplit p.2]

private lemma braidArr_dot_int_as_diff {d : Nat} (hd : 2 ≤ d)
    (e : Fin (braidEdges d).length) (chi : Fin d → Int) (hlast : chi ⟨d - 1, by omega⟩ = 0) :
    let v : Fin (d - 1) → Int := fun r => chi ⟨r.1, by omega⟩
    let p := (braidEdges d)[e.1]'e.2
    ∑ r : Fin (d - 1), (braidArr d).a e r * v r = chi p.1 - chi p.2 := by
  intro v p
  dsimp only [braidArr]
  have hsplit : ∀ (u : Fin d),
      (∑ r : Fin (d - 1), (if u.1 = r.1 then (1 : Int) else 0) * v r) = chi u := fun u => by
    by_cases hu : u.1 < d - 1
    · refine (Finset.sum_eq_single (⟨u.1, hu⟩ : Fin (d - 1)) ?_ ?_).trans ?_
      · intro r _ hne
        have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h.symm)
        rw [if_neg hne', zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [if_pos rfl, one_mul]
    · have hu_lt := u.2; have hu_eq : u = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hu_eq, hlast]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : (⟨d - 1, by omega⟩ : Fin d).1 ≠ r.1 := Nat.ne_of_gt r.2
      rw [if_neg hne, zero_mul]
  have hsub : ∑ r : Fin (d - 1),
      ((if p.1.1 = r.1 then (1 : Int) else 0) - (if p.2.1 = r.1 then 1 else 0)) * v r =
      (∑ r : Fin (d - 1), (if p.1.1 = r.1 then (1 : Int) else 0) * v r) -
      (∑ r : Fin (d - 1), (if p.2.1 = r.1 then (1 : Int) else 0) * v r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsub, hsplit p.1, hsplit p.2]

private lemma two_mul_sum_pow_three (M : Nat) :
    2 * (∑ j ∈ Finset.range M, (3 : Rat) ^ j) + 1 = (3 : Rat) ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have h1 : 2 * (∑ j ∈ Finset.range m, (3 : Rat) ^ j) = (3 : Rat) ^ m - 1 := by
      have h2 : 2 * (∑ j ∈ Finset.range m, (3 : Rat) ^ j) =
          (2 * (∑ j ∈ Finset.range m, (3 : Rat) ^ j) + 1) - 1 := by ring
      rw [h2, ih]
    rw [h1]; ring

private lemma sum_pow_three_lt (M : Nat) :
    (∑ j ∈ Finset.range M, (3 : Rat) ^ j) < (3 : Rat) ^ M := by
  have h := two_mul_sum_pow_three M
  have hnn : (0 : Rat) ≤ ∑ j ∈ Finset.range M, (3 : Rat) ^ j :=
    rat_sum_nonneg _ _ fun j _ => rat_pow_nonneg rat_zero_le_three j
  have hpos : (0 : Rat) < (∑ j ∈ Finset.range M, (3 : Rat) ^ j) + 1 :=
    add_pos_of_nonneg_of_pos hnn zero_lt_one
  calc (∑ j ∈ Finset.range M, (3 : Rat) ^ j)
      < (∑ j ∈ Finset.range M, (3 : Rat) ^ j) + ((∑ j ∈ Finset.range M, (3 : Rat) ^ j) + 1) :=
        lt_add_of_pos_right _ hpos
    _ = 2 * (∑ j ∈ Finset.range M, (3 : Rat) ^ j) + 1 := by ring
    _ = (3 : Rat) ^ M := h

private lemma signed_sum_pow_three_ne_zero (s : Finset Nat) (hs : s.Nonempty)
    (σ : Nat → Rat) (hσ : ∀ j ∈ s, σ j = 1 ∨ σ j = -1) :
    ∑ j ∈ s, σ j * (3 : Rat) ^ j ≠ 0 := by
  let M : Nat := s.max' hs
  have hM_mem : M ∈ s := Finset.max'_mem s hs
  let rest : Finset Nat := s.erase M
  have hsplit : ∑ j ∈ s, σ j * (3 : Rat) ^ j =
      σ M * (3 : Rat) ^ M + ∑ j ∈ rest, σ j * (3 : Rat) ^ j := by
    rw [← Finset.add_sum_erase s (fun j => σ j * (3 : Rat) ^ j) hM_mem]
  have hsub : rest ⊆ Finset.range M := fun j hj => by
    rw [Finset.mem_erase] at hj
    rw [Finset.mem_range]
    have hle : j ≤ M := Finset.le_max' s j hj.2
    omega
  have habs_rest : |∑ j ∈ rest, σ j * (3 : Rat) ^ j| ≤ ∑ j ∈ Finset.range M, (3 : Rat) ^ j := by
    calc |∑ j ∈ rest, σ j * (3 : Rat) ^ j|
        ≤ ∑ j ∈ rest, |σ j * (3 : Rat) ^ j| := rat_abs_sum_le _ _
      _ = ∑ j ∈ rest, (3 : Rat) ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [rat_abs_mul]
          have h1 : |σ j| = 1 := by
            rcases hσ j (Finset.mem_of_mem_erase hj) with h | h
            · rw [h, abs_of_nonneg zero_le_one]
            · rw [h, abs_neg, abs_of_nonneg zero_le_one]
          have h2 : |(3 : Rat) ^ j| = (3 : Rat) ^ j := abs_of_nonneg (rat_pow_nonneg rat_zero_le_three j)
          rw [h1, h2, one_mul]
      _ ≤ ∑ j ∈ Finset.range M, (3 : Rat) ^ j :=
          rat_sum_le_of_subset hsub _ (fun j _ => rat_pow_nonneg rat_zero_le_three j)
  have hlt : |∑ j ∈ rest, σ j * (3 : Rat) ^ j| < (3 : Rat) ^ M :=
    lt_of_le_of_lt habs_rest (sum_pow_three_lt M)
  intro hzero
  rw [hsplit] at hzero
  have heq : σ M * (3 : Rat) ^ M = -(∑ j ∈ rest, σ j * (3 : Rat) ^ j) := eq_neg_of_add_eq_zero_left hzero
  have habs_eq : |σ M * (3 : Rat) ^ M| = |∑ j ∈ rest, σ j * (3 : Rat) ^ j| := by
    rw [heq, abs_neg]
  have hL : |σ M * (3 : Rat) ^ M| = (3 : Rat) ^ M := by
    rw [rat_abs_mul]
    have h1 : |σ M| = 1 := by
      rcases hσ M hM_mem with h | h
      · rw [h, abs_of_nonneg zero_le_one]
      · rw [h, abs_neg, abs_of_nonneg zero_le_one]
    have h2 : |(3 : Rat) ^ M| = (3 : Rat) ^ M := abs_of_nonneg (rat_pow_nonneg rat_zero_le_three M)
    rw [h1, h2, one_mul]
  rw [hL] at habs_eq
  exact ne_of_lt hlt habs_eq.symm

private def edgeConnects {d : Nat} (e : Fin (braidEdges d).length) (u v : Fin d) : Bool :=
  let p := (braidEdges d)[e.1]'e.2
  (decide (p.1 = u) && decide (p.2 = v)) || (decide (p.1 = v) && decide (p.2 = u))

private lemma edgeConnects_symm {d : Nat} (e : Fin (braidEdges d).length) (u v : Fin d) :
    edgeConnects e u v = edgeConnects e v u := by
  dsimp only [edgeConnects]
  cases decide (((braidEdges d)[e.1]'e.2).1 = u) <;>
  cases decide (((braidEdges d)[e.1]'e.2).2 = v) <;>
  cases decide (((braidEdges d)[e.1]'e.2).1 = v) <;>
  cases decide (((braidEdges d)[e.1]'e.2).2 = u) <;> rfl

private lemma edgeConnects_iff {d : Nat} (e : Fin (braidEdges d).length) (u v : Fin d) :
    edgeConnects e u v = true ↔
      (((braidEdges d)[e.1]'e.2).1 = u ∧ ((braidEdges d)[e.1]'e.2).2 = v) ∨
      (((braidEdges d)[e.1]'e.2).1 = v ∧ ((braidEdges d)[e.1]'e.2).2 = u) := by
  dsimp only [edgeConnects]
  simp [Bool.or_eq_true, Bool.and_eq_true]

/-- A walk in edge set `T` from `u` to `v`, recording the list of traversed edges. -/
private inductive Walk {d : Nat} (T : Finset (Fin (braidEdges d).length)) :
    Fin d → Fin d → List (Fin (braidEdges d).length) → Prop where
  | nil (u : Fin d) : Walk T u u []
  | cons {u w v : Fin d} {e : Fin (braidEdges d).length}
      {es : List (Fin (braidEdges d).length)}
      (he : e ∈ T) (hconn : edgeConnects e u w = true)
      (hrest : Walk T w v es) : Walk T u v (e :: es)

private lemma walk_suffix_from_edge {d : Nat} {T : Finset (Fin (braidEdges d).length)}
    {w v u : Fin d} {e₀ : Fin (braidEdges d).length} {es : List (Fin (braidEdges d).length)}
    (hw : Walk T w v es) (hnd : es.Nodup) (hmem : e₀ ∈ es)
    (hu : ((braidEdges d)[e₀.1]'e₀.2).1 = u ∨ ((braidEdges d)[e₀.1]'e₀.2).2 = u) :
    ∃ es' : List (Fin (braidEdges d).length), Walk T u v es' ∧ es'.Nodup := by
  induction hw with
  | nil _ => cases hmem
  | @cons a b c e rest he hconn hrest ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | hrest_mem
    · subst heq
      rcases (edgeConnects_iff e₀ a b).mp hconn with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rcases hu with h1 | h2
        · have hua : u = a := h1.symm.trans ha
          rw [hua]
          exact ⟨e₀ :: rest, Walk.cons he hconn hrest, List.nodup_cons.mpr hnd⟩
        · have hub : u = b := h2.symm.trans hb
          rw [hub]
          exact ⟨rest, hrest, hnd.2⟩
      · rcases hu with h1 | h2
        · have hub : u = b := h1.symm.trans hb
          rw [hub]
          exact ⟨rest, hrest, hnd.2⟩
        · have hua : u = a := h2.symm.trans ha
          rw [hua]
          exact ⟨e₀ :: rest, Walk.cons he hconn hrest, List.nodup_cons.mpr hnd⟩
    · exact ih hnd.2 hrest_mem

private lemma walk_shorten_nodup {d : Nat} {T : Finset (Fin (braidEdges d).length)}
    {u v : Fin d} {es : List (Fin (braidEdges d).length)} (hw : Walk T u v es) :
    ∃ es' : List (Fin (braidEdges d).length), Walk T u v es' ∧ es'.Nodup := by
  induction hw with
  | nil u => exact ⟨[], Walk.nil u, List.nodup_nil⟩
  | @cons a b c e rest he hconn _ ih =>
    rcases ih with ⟨rest', hwalk', hnd'⟩
    by_cases hmem : e ∈ rest'
    · exact walk_suffix_from_edge hwalk' hnd' hmem (by rcases (edgeConnects_iff e a b).mp hconn with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2)
    · exact ⟨e :: rest', Walk.cons he hconn hwalk', List.nodup_cons.mpr ⟨hmem, hnd'⟩⟩

private lemma walk_nodup_sum {d : Nat} {T : Finset (Fin (braidEdges d).length)}
    {X : Fin d → Rat}
    (hX : ∀ e ∈ T,
      let p := (braidEdges d)[e.1]'e.2
      X p.1 - X p.2 + (3 ^ e.1 : Rat) = 0)
    {u v : Fin d} {es : List (Fin (braidEdges d).length)}
    (hw : Walk T u v es) (hnd : es.Nodup) :
    ∃ σ : Nat → Rat,
      (∀ e ∈ es, σ e.1 = 1 ∨ σ e.1 = -1) ∧
      X v - X u = ∑ e ∈ es.toFinset, σ e.1 * (3 : Rat) ^ e.1 := by
  induction hw with
  | nil u =>
    refine ⟨fun _ => 1, fun _ h => False.elim (List.not_mem_nil h), by simp⟩
  | @cons a b c e rest he hconn _ ih =>
    rw [List.nodup_cons] at hnd
    rcases ih hnd.2 with ⟨σ_rest, hσ_rest, hsum_rest⟩
    have hXe := hX e he
    dsimp only at hXe
    have hstep : ∃ s : Rat, (s = 1 ∨ s = -1) ∧ X b - X a = s * (3 : Rat) ^ e.1 := by
      rcases (edgeConnects_iff e a b).mp hconn with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [ha, hb] at hXe
        refine ⟨1, Or.inl rfl, ?_⟩
        rw [one_mul]
        have := congrArg (fun z => z - X a + X b) hXe
        have h1 : X a - X b + (3 : Rat) ^ e.1 - X a + X b = (3 : Rat) ^ e.1 := by ring
        have h2 : (0 : Rat) - X a + X b = X b - X a := by ring
        rw [h1, h2] at this
        exact this.symm
      · rw [ha, hb] at hXe
        refine ⟨-1, Or.inr rfl, ?_⟩
        have := congrArg (fun z => z - (3 : Rat) ^ e.1) hXe
        have h1 : X b - X a + (3 : Rat) ^ e.1 - (3 : Rat) ^ e.1 = X b - X a := by ring
        have h2 : (0 : Rat) - (3 : Rat) ^ e.1 = (-1) * (3 : Rat) ^ e.1 := by ring
        rw [h1, h2] at this
        exact this
    rcases hstep with ⟨s, hs, hba⟩
    let σ : Nat → Rat := fun idx => if idx = e.1 then s else σ_rest idx
    refine ⟨σ, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · dsimp only [σ]; rw [if_pos rfl]; exact hs
      · dsimp only [σ]
        have hne : e'.1 ≠ e.1 := fun h => hnd.1 (by rwa [show e = e' from Fin.ext h.symm])
        rw [if_neg hne]
        exact hσ_rest e' hmem
    · have hnotin : e ∉ rest.toFinset := by rw [List.mem_toFinset]; exact hnd.1
      have htoFin : (e :: rest).toFinset = insert e rest.toFinset := List.toFinset_cons
      rw [htoFin, Finset.sum_insert hnotin]
      have hcongr : ∑ e' ∈ rest.toFinset, σ e'.1 * (3 : Rat) ^ e'.1 =
          ∑ e' ∈ rest.toFinset, σ_rest e'.1 * (3 : Rat) ^ e'.1 := by
        refine Finset.sum_congr rfl fun e' he' => ?_
        rw [List.mem_toFinset] at he'
        have hne : e'.1 ≠ e.1 := fun h => hnd.1 (by rwa [show e = e' from Fin.ext h.symm])
        dsimp only [σ]; rw [if_neg hne]
      rw [hcongr, ← hsum_rest]
      dsimp only [σ]; rw [if_pos rfl, ← hba]
      ring

private lemma braid_no_walk_after_remove {d : Nat}
    {S : Finset (Fin (braidEdges d).length)} {X : Fin d → Rat}
    (hX : ∀ e ∈ S,
      let p := (braidEdges d)[e.1]'e.2
      X p.1 - X p.2 + (3 ^ e.1 : Rat) = 0)
    {e₀ : Fin (braidEdges d).length} (he₀ : e₀ ∈ S)
    {es : List (Fin (braidEdges d).length)}
    (hw : Walk (S.erase e₀) ((braidEdges d)[e₀.1]'e₀.2).1 ((braidEdges d)[e₀.1]'e₀.2).2 es) :
    False := by
  rcases walk_shorten_nodup hw with ⟨es', hw', hnd'⟩
  have hX' : ∀ e ∈ S.erase e₀,
      let p := (braidEdges d)[e.1]'e.2
      X p.1 - X p.2 + (3 ^ e.1 : Rat) = 0 := fun e he => hX e (Finset.mem_of_mem_erase he)
  rcases walk_nodup_sum hX' hw' hnd' with ⟨σ, hσ, hsum⟩
  have hmem_walk : ∀ {a b : Fin d} {l : List (Fin (braidEdges d).length)},
      Walk (S.erase e₀) a b l → ∀ e ∈ l, e ∈ S.erase e₀ := by
    intro a b l hwl
    induction hwl with
    | nil _ => intro _ h; cases h
    | @cons _ _ _ e _ he _ _ ih =>
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact he
      · exact ih e' hmem
  have he₀_notin : ∀ e ∈ es', e ∈ S.erase e₀ := hmem_walk hw'
  have hnot_idx : e₀.1 ∉ es'.toFinset.image Fin.val := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨e, he, hval⟩
    rw [List.mem_toFinset] at he
    have heq : e = e₀ := Fin.ext hval
    have := he₀_notin e he
    rw [heq] at this
    exact (Finset.mem_erase.mp this).1 rfl
  let idxSet : Finset Nat := insert e₀.1 (es'.toFinset.image Fin.val)
  let σ' : Nat → Rat := fun j => if j = e₀.1 then -1 else σ j
  have hσ' : ∀ j ∈ idxSet, σ' j = 1 ∨ σ' j = -1 := fun j hj => by
    dsimp only [idxSet] at hj
    rcases Finset.mem_insert.mp hj with rfl | hmem
    · dsimp only [σ']; rw [if_pos rfl]; exact Or.inr rfl
    · rw [Finset.mem_image] at hmem
      rcases hmem with ⟨e, he, rfl⟩
      rw [List.mem_toFinset] at he
      have hne : e.1 ≠ e₀.1 := fun h => (Finset.mem_erase.mp (he₀_notin e he)).1 (Fin.ext h)
      dsimp only [σ']; rw [if_neg hne]; exact hσ e he
  have hne0 := signed_sum_pow_three_ne_zero idxSet ⟨e₀.1, Finset.mem_insert_self _ _⟩ σ' hσ'
  apply hne0
  dsimp only [idxSet]
  rw [Finset.sum_insert hnot_idx]
  have himg : ∑ j ∈ es'.toFinset.image Fin.val, σ' j * (3 : Rat) ^ j =
      ∑ e ∈ es'.toFinset, σ e.1 * (3 : Rat) ^ e.1 := by
    rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [List.mem_toFinset] at he
    have hne : e.1 ≠ e₀.1 := fun h => (Finset.mem_erase.mp (he₀_notin e he)).1 (Fin.ext h)
    dsimp only [σ']; rw [if_neg hne]
  rw [himg, ← hsum]
  dsimp only [σ']; rw [if_pos rfl]
  have hXe₀ := hX e₀ he₀
  have hgoal : (-1 : Rat) * (3 : Rat) ^ e₀.1 +
      (X ((braidEdges d)[e₀.1]'e₀.2).2 - X ((braidEdges d)[e₀.1]'e₀.2).1) =
      -(X ((braidEdges d)[e₀.1]'e₀.2).1 - X ((braidEdges d)[e₀.1]'e₀.2).2 + (3 : Rat) ^ e₀.1) := by ring
  rw [hgoal, hXe₀, neg_zero]

private def reachN {d : Nat} (T : Finset (Fin (braidEdges d).length)) (u₀ : Fin d) :
    Nat → (Fin d → Bool)
  | 0 => fun v => decide (v = u₀)
  | n + 1 => fun v =>
      reachN T u₀ n v ||
        (List.finRange d).any (fun w =>
          reachN T u₀ n w &&
            (List.finRange (braidEdges d).length).any (fun e => decide (e ∈ T) && edgeConnects e w v))

private lemma reachN_mono {d : Nat} (T : Finset (Fin (braidEdges d).length)) (u₀ : Fin d)
    (n : Nat) (v : Fin d) (h : reachN T u₀ n v = true) :
    reachN T u₀ (n + 1) v = true := by
  dsimp only [reachN]
  rw [h]; rfl

private lemma reachN_step {d : Nat} (T : Finset (Fin (braidEdges d).length)) (u₀ : Fin d)
    (n : Nat) {w v : Fin d} {e : Fin (braidEdges d).length}
    (hw : reachN T u₀ n w = true) (he : e ∈ T) (hconn : edgeConnects e w v = true) :
    reachN T u₀ (n + 1) v = true := by
  dsimp only [reachN]
  rw [Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  refine ⟨w, List.mem_finRange w, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨hw, ?_⟩
  rw [List.any_eq_true]
  refine ⟨e, List.mem_finRange e, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true he, hconn⟩

private lemma reachN_imp_walk {d : Nat} (T : Finset (Fin (braidEdges d).length)) (u₀ : Fin d) :
    ∀ (n : Nat) (v : Fin d), reachN T u₀ n v = true →
      ∃ es : List (Fin (braidEdges d).length), Walk T u₀ v es
  | 0, v, hv => by
    dsimp only [reachN] at hv
    have heq : v = u₀ := of_decide_eq_true hv
    rw [heq]; exact ⟨[], Walk.nil u₀⟩
  | n + 1, v, hv => by
    dsimp only [reachN] at hv
    rcases Bool.or_eq_true_iff.mp hv with hprev | hstep
    · exact reachN_imp_walk T u₀ n v hprev
    · rw [List.any_eq_true] at hstep
      rcases hstep with ⟨w, _, hwe⟩
      rw [Bool.and_eq_true] at hwe
      rcases hwe with ⟨hw, he_any⟩
      rw [List.any_eq_true] at he_any
      rcases he_any with ⟨e, _, he_conn⟩
      rw [Bool.and_eq_true] at he_conn
      rcases reachN_imp_walk T u₀ n w hw with ⟨es, hwalk⟩
      -- Append single step (w -> v) via reverse/append
      have happend : ∀ {a b c : Fin d} {l : List (Fin (braidEdges d).length)},
          Walk T a b l → e ∈ T → edgeConnects e b c = true →
          ∃ l', Walk T a c l' := by
        intro a b c l hwl heT hbc
        induction hwl with
        | nil x => exact ⟨[e], Walk.cons heT hbc (Walk.nil c)⟩
        | cons he₁ hc₁ _ ih =>
          rcases ih hbc with ⟨l', hl'⟩
          exact ⟨_ :: l', Walk.cons he₁ hc₁ hl'⟩
      exact happend hwalk (of_decide_eq_true he_conn.1) he_conn.2

private lemma reachN_stab_propagates {d : Nat} (T : Finset (Fin (braidEdges d).length)) (u₀ : Fin d)
    (n : Nat) (h : reachN T u₀ (n + 1) = reachN T u₀ n) :
    reachN T u₀ (n + 2) = reachN T u₀ (n + 1) := by
  funext v
  change (reachN T u₀ (n + 1) v ||
    (List.finRange d).any (fun w =>
      reachN T u₀ (n + 1) w &&
        (List.finRange (braidEdges d).length).any (fun e => decide (e ∈ T) && edgeConnects e w v))) =
    reachN T u₀ (n + 1) v
  rw [h]
  exact congrFun h v

private lemma reachN_stab_le {d : Nat} (T : Finset (Fin (braidEdges d).length)) (u₀ : Fin d)
    (n : Nat) (h : reachN T u₀ (n + 1) = reachN T u₀ n) :
    ∀ k : Nat, reachN T u₀ (n + k + 1) = reachN T u₀ (n + k)
  | 0 => h
  | k + 1 => reachN_stab_propagates T u₀ (n + k) (reachN_stab_le T u₀ n h k)

private lemma reachN_fixpoint_at_d {d : Nat} (T : Finset (Fin (braidEdges d).length)) (u₀ : Fin d) :
    reachN T u₀ (d + 1) = reachN T u₀ d := by
  let cardAt : Nat → Nat := fun n => (Finset.univ.filter (fun v : Fin d => reachN T u₀ n v = true)).card
  have hstep : ∀ n : Nat, reachN T u₀ (n + 1) = reachN T u₀ n ∨ cardAt n + 1 ≤ cardAt (n + 1) := by
    intro n
    by_cases heq : reachN T u₀ (n + 1) = reachN T u₀ n
    · exact Or.inl heq
    · right
      have hsub : (Finset.univ.filter (fun v : Fin d => reachN T u₀ n v = true)) ⊂
          (Finset.univ.filter (fun v : Fin d => reachN T u₀ (n + 1) v = true)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv => ?_, ?_⟩
        · rw [Finset.mem_filter] at hv ⊢
          exact ⟨Finset.mem_univ v, reachN_mono T u₀ n v hv.2⟩
        · intro hfin
          apply heq; funext v
          have hmem : v ∈ Finset.univ.filter (fun v : Fin d => reachN T u₀ n v = true) ↔
              v ∈ Finset.univ.filter (fun v : Fin d => reachN T u₀ (n + 1) v = true) := by rw [hfin]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          cases h1 : reachN T u₀ n v <;> cases h2 : reachN T u₀ (n + 1) v
          · rfl
          · exact False.elim (by have := hmem.mpr h2; rw [h1] at this; cases this)
          · exact False.elim (by have := hmem.mp h1; rw [h2] at this; cases this)
          · rfl
      exact Finset.card_lt_card hsub
  have hbase : 1 ≤ cardAt 0 := by
    have hmem : u₀ ∈ Finset.univ.filter (fun v : Fin d => reachN T u₀ 0 v = true) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ u₀, by dsimp only [reachN]; exact decide_eq_true rfl⟩
    exact Finset.card_pos.mpr ⟨u₀, hmem⟩
  have hrec : ∀ m : Nat, (∃ k ≤ m, reachN T u₀ (k + 1) = reachN T u₀ k) ∨ m + 1 ≤ cardAt m := by
    intro m
    induction m with
    | zero => exact Or.inr hbase
    | succ m ih =>
      rcases ih with ⟨k, hkm, hstab⟩ | hcard
      · exact Or.inl ⟨k, Nat.le_succ_of_le hkm, hstab⟩
      · rcases hstep m with hstab | hinc
        · exact Or.inl ⟨m, Nat.le_succ m, hstab⟩
        · exact Or.inr (by omega)
  rcases hrec d with ⟨k, hkd, hstab⟩ | hcard
  · have hdiff := reachN_stab_le T u₀ k hstab (d - k)
    have hkd' : k + (d - k) = d := by omega
    rw [hkd'] at hdiff
    exact hdiff
  · have hle : cardAt d ≤ d := by
      calc cardAt d ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Finset.card_fin d
    omega

/-- (2, part 1) The braid arrangement `B_d` (`d >= 2`) is smooth and unimodular. -/
private lemma braidArr_smooth_unimodular (d : Nat) (hd : 2 ≤ d) :
    IsSmoothUnimodular (braidArr d) where
  essential := by
    let s : Fin (d - 1) → Fin (braidEdges d).length → Int := fun j e =>
      let p := (braidEdges d)[e.1]'e.2
      if p.1.1 = j.1 ∧ p.2.1 = d - 1 then 1 else 0
    refine ⟨s, fun i j => ?_⟩
    have hmem : (⟨j.1, by omega⟩, ⟨d - 1, by omega⟩) ∈ braidEdges d :=
      (braidEdges_mem_iff _).mpr (by dsimp only; omega)
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
    let e₀ : Fin (braidEdges d).length := ⟨idx, hidx⟩
    refine (Finset.sum_eq_single e₀ ?_ ?_).trans ?_
    · intro e _ hne
      dsimp only [s]
      by_cases hcond : ((braidEdges d)[e.1]'e.2).1.1 = j.1 ∧ ((braidEdges d)[e.1]'e.2).2.1 = d - 1
      · exfalso
        have hpair : (braidEdges d)[e.1]'e.2 = (braidEdges d)[e₀.1]'e₀.2 := by
          rw [show (braidEdges d)[e₀.1]'e₀.2 = (⟨j.1, by omega⟩, ⟨d - 1, by omega⟩) from hget]
          exact Prod.ext (Fin.ext hcond.1) (Fin.ext hcond.2)
        exact hne (Fin.ext (list_nodup_getElem_inj (braidEdges_nodup d) e.2 e₀.2 hpair))
      · rw [if_neg hcond, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
    · dsimp only [s, braidArr]
      have he0 : (braidEdges d)[e₀.1]'e₀.2 = (⟨j.1, by omega⟩, ⟨d - 1, by omega⟩) := hget
      rw [he0]
      dsimp only
      have hcond : j.1 = j.1 ∧ d - 1 = d - 1 := ⟨rfl, rfl⟩
      rw [if_pos hcond, mul_one]
      have hne_last : ¬ (d - 1 = i.1) := by omega
      rw [if_neg hne_last, sub_zero]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hji : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        rw [if_neg hji, if_neg hij]
  simple_unimodular := by
    intro S ⟨x, hx⟩
    let X : Fin d → Rat := fun r => if h : r.1 < d - 1 then x ⟨r.1, h⟩ else 0
    have hX : ∀ e ∈ S,
        let p := (braidEdges d)[e.1]'e.2
        X p.1 - X p.2 + (3 ^ e.1 : Rat) = 0 := fun e he => by
      have := hx e
      rw [braidArr_eval_as_diff e x] at this
      exact this he
    let v : Fin (braidEdges d).length → Fin (d - 1) → Int := fun e₀ r =>
      let T := S.erase e₀
      let u₀ := ((braidEdges d)[e₀.1]'e₀.2).1
      (if reachN T u₀ d ⟨r.1, by omega⟩ then 1 else 0) -
      (if reachN T u₀ d ⟨d - 1, by omega⟩ then 1 else 0)
    refine ⟨v, fun e₁ he₁ e₂ he₂ => ?_⟩
    let T := S.erase e₂
    let u₀ := ((braidEdges d)[e₂.1]'e₂.2).1
    let w₀ := ((braidEdges d)[e₂.1]'e₂.2).2
    let chi : Fin d → Int := fun r =>
      (if reachN T u₀ d r then 1 else 0) - (if reachN T u₀ d ⟨d - 1, by omega⟩ then 1 else 0)
    have hlast : chi ⟨d - 1, by omega⟩ = 0 := sub_self _
    have hdot := braidArr_dot_int_as_diff hd e₁ chi hlast
    change ∑ r : Fin (d - 1), (braidArr d).a e₁ r * chi ⟨r.1, by omega⟩ = if e₁ = e₂ then 1 else 0
    rw [hdot]
    by_cases h12 : e₁ = e₂
    · subst h12
      rw [if_pos rfl]
      have hu₀ : reachN T u₀ d u₀ = true := by
        have h0 : reachN T u₀ 0 u₀ = true := by dsimp only [reachN]; exact decide_eq_true rfl
        have hmon : ∀ n, reachN T u₀ n u₀ = true := fun n => by
          induction n with
          | zero => exact h0
          | succ n ih => exact reachN_mono T u₀ n u₀ ih
        exact hmon d
      have hw₀ : reachN T u₀ d w₀ = false := by
        cases h : reachN T u₀ d w₀
        · rfl
        · exfalso
          rcases reachN_imp_walk T u₀ d w₀ h with ⟨es, hw⟩
          exact braid_no_walk_after_remove hX he₁ hw
      dsimp only [chi]
      change (if reachN T u₀ d u₀ then (1 : Int) else 0) - _ -
          ((if reachN T u₀ d w₀ then (1 : Int) else 0) - _) = 1
      rw [hu₀, hw₀]
      simp
    · rw [if_neg h12]
      have he₁T : e₁ ∈ T := Finset.mem_erase.mpr ⟨h12, he₁⟩
      let a := ((braidEdges d)[e₁.1]'e₁.2).1
      let b := ((braidEdges d)[e₁.1]'e₁.2).2
      have hconn_ab : edgeConnects e₁ a b = true :=
        (edgeConnects_iff e₁ a b).mpr (Or.inl ⟨rfl, rfl⟩)
      have hconn_ba : edgeConnects e₁ b a = true := by
        rw [edgeConnects_symm]; exact hconn_ab
      have hfix := reachN_fixpoint_at_d T u₀
      have hab : reachN T u₀ d a = reachN T u₀ d b := by
        cases ha : reachN T u₀ d a <;> cases hb : reachN T u₀ d b
        · rfl
        · have h1 := reachN_step T u₀ d hb he₁T hconn_ba
          rw [hfix, ha] at h1; cases h1
        · have h1 := reachN_step T u₀ d ha he₁T hconn_ab
          rw [hfix, hb] at h1; cases h1
        · rfl
      dsimp only [chi]
      change ((if reachN T u₀ d a then (1 : Int) else 0) - _) -
          ((if reachN T u₀ d b then (1 : Int) else 0) - _) = 0
      rw [hab, sub_self]

/-- (2, part 2) The central fiber `p^{-1}(0)` of `M(B_d)` (`d >= 2`) contains at least
two distinct open `(d - 1)`-dimensional free `T`-orbits, so it is not a single toric variety. -/
private lemma braid_central_fiber_two_open_orbits {k : Type} [Field k] [DecidableEq k]
    (d : Nat) (hd : 2 ≤ d) :
    ∃ x₁ x₂ : HypertoricVar k (braidArr d),
      InMomentFiber (braidArr d) (fun _ => (0 : k)) x₁ ∧
      InMomentFiber (braidArr d) (fun _ => (0 : k)) x₂ ∧
      ¬ SameTOrbit (braidArr d) x₁ x₂ ∧
      (∀ g, InTStab (braidArr d) x₁ g ↔ g = torusOne k (d - 1)) ∧
      (∀ g, InTStab (braidArr d) x₂ g ↔ g = torusOne k (d - 1)) := by
  have hB : IsSmoothUnimodular (braidArr d) := braidArr_smooth_unimodular d hd
  have hzero_lin : ∀ e : Fin (braidEdges d).length, evalLinear (braidArr d) e (fun _ => (0 : k)) = 0 :=
    fun e => Finset.sum_eq_zero fun _ _ => mul_zero _
  let M : Rat := (3 : Rat) ^ (braidEdges d).length + 1
  have h3ge1 : (1 : Rat) ≤ 3 := le_of_lt (by
    calc (1 : Rat) < 1 + 2 := lt_add_of_pos_right _ rat_zero_lt_two
      _ = 3 := by ring)
  have h3nn : (0 : Rat) ≤ 3 := le_trans zero_le_one h3ge1
  have hM_gt : ∀ e : Fin (braidEdges d).length, (3 : Rat) ^ e.1 < M := fun e => by
    have hle : (3 : Rat) ^ e.1 ≤ (3 : Rat) ^ (braidEdges d).length :=
      rat_pow_le_pow h3ge1 (Nat.le_of_lt e.2)
    exact lt_of_le_of_lt hle (lt_add_of_pos_right _ zero_lt_one)
  have hM_pos : (0 : Rat) < M :=
    add_pos_of_nonneg_of_pos (rat_pow_nonneg h3nn _) zero_lt_one
  let x_pos : Fin (d - 1) → Rat := fun r => ((d - 1 - r.1 : Nat) : Rat) * M
  let x_neg : Fin (d - 1) → Rat := fun r => -(((d - 1 - r.1 : Nat) : Rat) * M)
  have hX_pos : ∀ r : Fin d,
      (if h : r.1 < d - 1 then x_pos ⟨r.1, h⟩ else 0) = ((d - 1 - r.1 : Nat) : Rat) * M := fun r => by
    by_cases hr : r.1 < d - 1
    · rw [dif_pos hr]
    · rw [dif_neg hr]
      have h0 : d - 1 - r.1 = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul]
  have hX_neg : ∀ r : Fin d,
      (if h : r.1 < d - 1 then x_neg ⟨r.1, h⟩ else 0) = -(((d - 1 - r.1 : Nat) : Rat) * M) := fun r => by
    by_cases hr : r.1 < d - 1
    · rw [dif_pos hr]
    · rw [dif_neg hr]
      have h0 : d - 1 - r.1 = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul, neg_zero]
  let eps₁ : Fin (braidEdges d).length → Sign := fun _ => .pos
  let eps₂ : Fin (braidEdges d).length → Sign := fun _ => .neg
  have hfeas₁ : FeasSign (braidArr d) (fun _ => (0 : k)) eps₁ := by
    refine ⟨⟨x_pos, fun e => ?_⟩, fun e => ⟨fun _ => by decide, fun _ => hzero_lin e⟩⟩
    rw [braidArr_eval_as_diff e x_pos]
    dsimp only
    rw [hX_pos, hX_pos]
    have hlt := braidEdge_lt e
    have hle_sub : (d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) + 1 ≤ d - 1 - ((braidEdges d)[e.1]'e.2).1.1 := by
      have h2 := ((braidEdges d)[e.1]'e.2).2.2
      omega
    have hcast : ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) + 1 ≤
        ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) := by
      exact_mod_cast hle_sub
    have h1le : (1 : Rat) ≤ ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) -
        ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) := by
      rw [le_sub_iff_add_le, add_comm]; exact hcast
    have hdiff : M ≤ ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) * M -
        ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) * M := by
      have h1 : M * (1 : Rat) ≤ M * (((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) -
          ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat)) :=
        Rat.mul_le_mul_of_nonneg_left h1le (le_of_lt hM_pos)
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * (((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) -
            ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat)) := h1
        _ = ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) * M -
            ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) * M := by ring
    have h3pos : (0 : Rat) ≤ (3 : Rat) ^ e.1 := rat_pow_nonneg h3nn e.1
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le hM_pos hdiff) h3pos
  have hfeas₂ : FeasSign (braidArr d) (fun _ => (0 : k)) eps₂ := by
    refine ⟨⟨x_neg, fun e => ?_⟩, fun e => ⟨fun _ => by decide, fun _ => hzero_lin e⟩⟩
    rw [braidArr_eval_as_diff e x_neg]
    dsimp only
    rw [hX_neg, hX_neg]
    have hlt := braidEdge_lt e
    have hle_sub : (d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) + 1 ≤ d - 1 - ((braidEdges d)[e.1]'e.2).1.1 := by
      have h2 := ((braidEdges d)[e.1]'e.2).2.2
      omega
    have hcast : ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) + 1 ≤
        ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) := by
      exact_mod_cast hle_sub
    have h1le : (1 : Rat) ≤ ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) -
        ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) := by
      rw [le_sub_iff_add_le, add_comm]; exact hcast
    have hdiff : M ≤ ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) * M -
        ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) * M := by
      have h1 : M * (1 : Rat) ≤ M * (((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) -
          ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat)) :=
        Rat.mul_le_mul_of_nonneg_left h1le (le_of_lt hM_pos)
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * (((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) -
            ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat)) := h1
        _ = ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) * M -
            ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) * M := by ring
    have h3lt : (3 : Rat) ^ e.1 < ((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) * M -
        ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) * M := lt_of_lt_of_le (hM_gt e) hdiff
    have hneg : (3 : Rat) ^ e.1 - (((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) * M -
        ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) * M) < 0 := sub_neg.mpr h3lt
    have hrew : -(((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) * M) -
        -(((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) * M) + (3 : Rat) ^ e.1 =
        (3 : Rat) ^ e.1 - (((d - 1 - ((braidEdges d)[e.1]'e.2).1.1 : Nat) : Rat) * M -
        ((d - 1 - ((braidEdges d)[e.1]'e.2).2.1 : Nat) : Rat) * M) := by ring
    rw [hrew]; exact hneg
  let p₁ : StableMomentPt k (braidArr d) := canonStablePt (braidArr d) (fun _ => (0 : k)) hfeas₁
  let p₂ : StableMomentPt k (braidArr d) := canonStablePt (braidArr d) (fun _ => (0 : k)) hfeas₂
  let x₁ : HypertoricVar k (braidArr d) := Quot.mk (GaugeRel (braidArr d)) p₁
  let x₂ : HypertoricVar k (braidArr d) := Quot.mk (GaugeRel (braidArr d)) p₂
  refine ⟨x₁, x₂,
    ⟨p₁, rfl, canonRep_zw (braidArr d) (fun _ => (0 : k)) hfeas₁⟩,
    ⟨p₂, rfl, canonRep_zw (braidArr d) (fun _ => (0 : k)) hfeas₂⟩,
    ?_, ?_, ?_⟩
  · intro hsame
    have hseq := signOfHypertoric_eq_of_sameTOrbit hsame
    have hmem01 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ braidEdges d :=
      (braidEdges_mem_iff _).mpr Nat.zero_lt_one
    rcases List.getElem_of_mem hmem01 with ⟨idx, hidx, _⟩
    let e0 : Fin (braidEdges d).length := ⟨idx, hidx⟩
    have h1 : signOfHypertoric (braidArr d) x₁ e0 = .pos :=
      canonRep_sign (braidArr d) (fun _ => (0 : k)) hfeas₁ e0
    have h2 : signOfHypertoric (braidArr d) x₂ e0 = .neg :=
      canonRep_sign (braidArr d) (fun _ => (0 : k)) hfeas₂ e0
    have h3 := congrFun hseq e0
    rw [h1, h2] at h3
    cases h3
  · intro g
    have hz₁ : zeroSet (fun e => signOfPair (p₁.1.z e) (p₁.1.w e)) = ∅ := by
      ext e; rw [zeroSet, Finset.mem_filter]
      have hs : signOfPair (p₁.1.z e) (p₁.1.w e) = .pos :=
        canonRep_sign (braidArr d) (fun _ => (0 : k)) hfeas₁ e
      simp only [Finset.notMem_empty, iff_false]
      intro h; rw [hs] at h; cases h.2
    exact trivial_stab_of_empty_zeroSet hB p₁ hz₁ g
  · intro g
    have hz₂ : zeroSet (fun e => signOfPair (p₂.1.z e) (p₂.1.w e)) = ∅ := by
      ext e; rw [zeroSet, Finset.mem_filter]
      have hs : signOfPair (p₂.1.z e) (p₂.1.w e) = .neg :=
        canonRep_sign (braidArr d) (fun _ => (0 : k)) hfeas₂ e
      simp only [Finset.notMem_empty, iff_false]
      intro h; rw [hs] at h; cases h.2
    exact trivial_stab_of_empty_zeroSet hB p₂ hz₂ g

/-- (2, part 3) The central fiber `p^{-1}(0)` of `M(B_d)` (`d >= 2`) contains a `T`-fixed point
(corresponding to the spanning star tree vertex of `B_d`). -/
private lemma braid_central_fiber_fixed_point {k : Type} [Field k] [DecidableEq k]
    (d : Nat) (hd : 2 ≤ d) :
    ∃ x₀ : HypertoricVar k (braidArr d),
      InMomentFiber (braidArr d) (fun _ => (0 : k)) x₀ ∧
      ∀ g : Torus k (d - 1), InTStab (braidArr d) x₀ g := by
  have hzero_lin : ∀ e : Fin (braidEdges d).length, evalLinear (braidArr d) e (fun _ => (0 : k)) = 0 :=
    fun e => Finset.sum_eq_zero fun _ _ => mul_zero _
  -- Construct the index of the star edge `(r, d - 1)` in `braidEdges d`
  let starEdge (r : Fin (d - 1)) : Fin (braidEdges d).length :=
    ⟨(braidEdges d).idxOf (⟨r.1, by omega⟩, ⟨d - 1, by omega⟩),
      List.idxOf_lt_length_of_mem ((braidEdges_mem_iff _).mpr (by dsimp only; omega))⟩
  have hstar_get : ∀ r : Fin (d - 1),
      (braidEdges d)[(starEdge r).1]'(starEdge r).2 = (⟨r.1, by omega⟩, ⟨d - 1, by omega⟩) :=
    fun r => List.getElem_idxOf _
  let x₀_rat : Fin (d - 1) → Rat := fun r => -((3 : Rat) ^ (starEdge r).1)
  let eps₀ : Fin (braidEdges d).length → Sign := fun e =>
    let val := evalArr (braidArr d) e x₀_rat
    if val = 0 then .zero else if 0 < val then .pos else .neg
  have hfeas₀ : FeasSign (braidArr d) (fun _ => (0 : k)) eps₀ := by
    refine ⟨⟨x₀_rat, fun e => ?_⟩, fun e => ?_⟩
    · dsimp only [eps₀]
      by_cases h0 : evalArr (braidArr d) e x₀_rat = 0
      · rw [if_pos h0]; exact h0
      · rw [if_neg h0]
        by_cases hpos : 0 < evalArr (braidArr d) e x₀_rat
        · rw [if_pos hpos]; exact hpos
        · rw [if_neg hpos]
          exact lt_of_le_of_ne (le_of_not_gt hpos) h0
    · constructor
      · intro _
        dsimp only [eps₀]
        by_cases h0 : evalArr (braidArr d) e x₀_rat = 0
        · rw [if_pos h0]; intro hc; cases hc
        · rw [if_neg h0]
          by_cases hpos : 0 < evalArr (braidArr d) e x₀_rat
          · rw [if_pos hpos]; intro hc; cases hc
          · rw [if_neg hpos]; intro hc; cases hc
      · intro _; exact hzero_lin e
  have hstar_zero : ∀ r : Fin (d - 1), eps₀ (starEdge r) = .zero := fun r => by
    dsimp only [eps₀]
    have heval : evalArr (braidArr d) (starEdge r) x₀_rat = 0 := by
      rw [braidArr_eval_as_diff (starEdge r) x₀_rat]
      dsimp only
      rw [hstar_get r]
      dsimp only
      rw [dif_pos r.2, dif_neg (by omega)]
      dsimp only [x₀_rat]
      ring
    rw [if_pos heval]
  let p₀ : StableMomentPt k (braidArr d) := canonStablePt (braidArr d) (fun _ => (0 : k)) hfeas₀
  let x₀ : HypertoricVar k (braidArr d) := Quot.mk (GaugeRel (braidArr d)) p₀
  refine ⟨x₀, ⟨p₀, rfl, canonRep_zw (braidArr d) (fun _ => (0 : k)) hfeas₀⟩, fun g => ?_⟩
  let t_g : Torus k (braidEdges d).length := fun e =>
    let p := (braidEdges d)[e.1]'e.2
    if h : p.1.1 < d - 1 ∧ p.2.1 = d - 1 then g ⟨p.1.1, h.1⟩ else 1
  have hbeta : betaMap (braidArr d) t_g = g := by
    funext i
    dsimp only [betaMap]
    refine (Finset.prod_eq_single (starEdge i) ?_ ?_).trans ?_
    · intro e _ hne
      dsimp only [t_g, braidArr]
      by_cases hcond : ((braidEdges d)[e.1]'e.2).1.1 < d - 1 ∧ ((braidEdges d)[e.1]'e.2).2.1 = d - 1
      · rw [dif_pos hcond]
        have hne_i : ((braidEdges d)[e.1]'e.2).1.1 ≠ i.1 := by
          intro heq_i
          have hpair : (braidEdges d)[e.1]'e.2 = (braidEdges d)[(starEdge i).1]'(starEdge i).2 := by
            rw [hstar_get i]
            exact Prod.ext (Fin.ext heq_i) (Fin.ext hcond.2)
          exact hne (Fin.ext (list_nodup_getElem_inj (braidEdges_nodup d) e.2 (starEdge i).2 hpair))
        have hne_last : ((braidEdges d)[e.1]'e.2).2.1 ≠ i.1 := by omega
        rw [if_neg hne_i, if_neg hne_last, sub_self, zpow_zero]
      · rw [dif_neg hcond, one_zpow]
    · intro h; exact False.elim (h (Finset.mem_univ _))
    · dsimp only [t_g, braidArr]
      rw [hstar_get i]
      dsimp only
      rw [dif_pos ⟨i.2, rfl⟩, if_pos rfl, if_neg (by omega), sub_zero, zpow_one]
  have hfix : torusActD t_g p₀.1 = p₀.1 := by
    cases hp : p₀.1 with | mk pz pw =>
    dsimp only [torusActD]
    congr 1
    · funext e
      dsimp only [t_g]
      by_cases hcond : ((braidEdges d)[e.1]'e.2).1.1 < d - 1 ∧ ((braidEdges d)[e.1]'e.2).2.1 = d - 1
      · rw [dif_pos hcond]
        let r : Fin (d - 1) := ⟨((braidEdges d)[e.1]'e.2).1.1, hcond.1⟩
        have he_eq : e = starEdge r := by
          apply Fin.ext
          refine list_nodup_getElem_inj (braidEdges_nodup d) e.2 (starEdge r).2 ?_
          rw [hstar_get r]
          exact Prod.ext (Fin.ext rfl) (Fin.ext hcond.2)
        have hze : pz e = 0 := by
          have hz0 : p₀.1.z e = 0 := by
            change (canonRep (braidArr d) (fun _ => (0 : k)) eps₀).z e = 0
            dsimp only [canonRep]
            rw [he_eq, hstar_zero r]
          rw [hp] at hz0; exact hz0
        rw [hze, mul_zero]
      · rw [dif_neg hcond]; exact one_mul _
    · funext e
      dsimp only [t_g]
      by_cases hcond : ((braidEdges d)[e.1]'e.2).1.1 < d - 1 ∧ ((braidEdges d)[e.1]'e.2).2.1 = d - 1
      · rw [dif_pos hcond]
        let r : Fin (d - 1) := ⟨((braidEdges d)[e.1]'e.2).1.1, hcond.1⟩
        have he_eq : e = starEdge r := by
          apply Fin.ext
          refine list_nodup_getElem_inj (braidEdges_nodup d) e.2 (starEdge r).2 ?_
          rw [hstar_get r]
          exact Prod.ext (Fin.ext rfl) (Fin.ext hcond.2)
        have hwe : pw e = 0 := by
          have hw0 : p₀.1.w e = 0 := by
            change (canonRep (braidArr d) (fun _ => (0 : k)) eps₀).w e = 0
            dsimp only [canonRep]
            rw [he_eq, hstar_zero r]
          rw [hp] at hw0; exact hw0
        rw [hwe, mul_zero]
      · rw [dif_neg hcond]; simp
  exact ⟨p₀, t_g, torusOne k (braidEdges d).length, rfl, hbeta, inGaugeK_one (braidArr d),
    by rw [torusOne_mul]; exact hfix⟩

end BraidArrangement

end OMA.P_mo_392353

/-! ## Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_392353.main := fun _ _ _ =>
  ⟨fun _ _ _ hA =>
    ⟨OMA.P_mo_392353.free_gauge_action hA,
      OMA.P_mo_392353.unique_moment_fiber hA,
      fun lam _ _ hx hxy => OMA.P_mo_392353.sameTOrbit_preserves_fiber lam hx hxy,
      fun lam => ⟨OMA.P_mo_392353.orbit_bijection _ lam, OMA.P_mo_392353.orbit_finiteness _ lam⟩,
      fun p => OMA.P_mo_392353.stabilizer_iso hA p,
      fun lam hgen => OMA.P_mo_392353.generic_fiber_single_free_orbit hA lam hgen,
      fun lam eps heps => OMA.P_mo_392353.chamber_stratification hA lam eps heps⟩,
    fun d hd =>
      ⟨OMA.P_mo_392353.braidArr_smooth_unimodular d hd,
        OMA.P_mo_392353.braid_central_fiber_two_open_orbits d hd,
        OMA.P_mo_392353.braid_central_fiber_fixed_point d hd⟩⟩
