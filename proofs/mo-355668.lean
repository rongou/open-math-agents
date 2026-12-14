import OMAStatements.S_mo_355668

namespace OMA.P_mo_355668

open OMA.S_mo_355668

/-! ### Section 1: Elementary arithmetic & `ZMod p` unit-group helpers -/

private lemma coprime_two_of_odd {n : ℕ} (hn : Odd n) : Nat.Coprime 2 n :=
  Nat.prime_two.coprime_iff_not_dvd.mpr (fun ⟨r, hr⟩ => by rcases hn with ⟨t, ht⟩; omega)

private lemma card_pow_two_pow_le {p : ℕ} [Fact (Nat.Prime p)] :
    ∀ j : ℕ, Fintype.card {r : (ZMod p)ˣ // r ^ (2 ^ j) = 1} ≤ 2 ^ j
  | 0 => by
    have hsub : Subsingleton {r : (ZMod p)ˣ // r ^ (2 ^ 0) = 1} :=
      ⟨fun a b => Subtype.ext (by
        have ha := a.property; have hb := b.property
        simp only [pow_zero, pow_one] at ha hb
        rw [ha, hb])⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  | j + 1 => by
    let f : {r : (ZMod p)ˣ // r ^ (2 ^ (j + 1)) = 1} →
        {r : (ZMod p)ˣ // r ^ (2 ^ j) = 1} :=
      fun r => ⟨r.val ^ 2, by
        rw [← pow_mul, mul_comm, ← pow_succ]
        exact r.property⟩
    have hfib : ∀ y : {r : (ZMod p)ˣ // r ^ (2 ^ j) = 1},
        (Finset.univ.filter (fun x => f x = y)).card ≤ 2 := by
      intro y
      by_cases hne : (Finset.univ.filter (fun x => f x = y)).Nonempty
      · rcases hne with ⟨x₀, hx₀⟩
        have hx₀' : f x₀ = y := (Finset.mem_filter.mp hx₀).2
        have hneg_pow : (-x₀.val) ^ (2 ^ (j + 1)) = 1 := by
          have hx0 := x₀.property
          set u := x₀.val
          rw [pow_succ', pow_mul, neg_sq, ← pow_mul, ← pow_succ']
          exact hx0
        let nx₀ : {r : (ZMod p)ˣ // r ^ (2 ^ (j + 1)) = 1} := ⟨-x₀.val, hneg_pow⟩
        have hsub : Finset.univ.filter (fun x => f x = y) ⊆ ({x₀, nx₀} : Finset _) := by
          intro x hx
          have hfx : f x = f x₀ := (Finset.mem_filter.mp hx).2.trans hx₀'.symm
          have hsq : (x.val : ZMod p) ^ 2 = (x₀.val : ZMod p) ^ 2 := by
            have := congr_arg (fun z => (z.val : ZMod p)) hfx
            simpa [f] using this
          have hmul : ((x.val : ZMod p) - (x₀.val : ZMod p)) *
              ((x.val : ZMod p) + (x₀.val : ZMod p)) = 0 := by
            calc ((x.val : ZMod p) - (x₀.val : ZMod p)) * ((x.val : ZMod p) + (x₀.val : ZMod p))
                = (x.val : ZMod p) ^ 2 - (x₀.val : ZMod p) ^ 2 := by ring
              _ = 0 := sub_eq_zero.mpr hsq
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases mul_eq_zero.mp hmul with h1 | h2
          · left
            apply Subtype.ext; apply Units.ext
            exact sub_eq_zero.mp h1
          · right
            apply Subtype.ext; apply Units.ext
            have : (x.val : ZMod p) = -(x₀.val : ZMod p) := eq_neg_of_add_eq_zero_left h2
            simpa [nx₀] using this
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le 2
    have hsum : Fintype.card {r : (ZMod p)ˣ // r ^ (2 ^ (j + 1)) = 1} =
        ∑ y : {r : (ZMod p)ˣ // r ^ (2 ^ j) = 1},
          (Finset.univ.filter (fun x => f x = y)).card := by
      rw [← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)]
    calc Fintype.card {r : (ZMod p)ˣ // r ^ (2 ^ (j + 1)) = 1}
        = ∑ y : {r : (ZMod p)ˣ // r ^ (2 ^ j) = 1},
            (Finset.univ.filter (fun x => f x = y)).card := hsum
      _ ≤ ∑ _y : {r : (ZMod p)ˣ // r ^ (2 ^ j) = 1}, 2 := Finset.sum_le_sum (fun y _ => hfib y)
      _ = Fintype.card {r : (ZMod p)ˣ // r ^ (2 ^ j) = 1} * 2 := by simp
      _ ≤ 2 ^ j * 2 := Nat.mul_le_mul_right 2 (card_pow_two_pow_le j)
      _ = 2 ^ (j + 1) := by rw [pow_succ]

private lemma odd_card_pow_odd {p m : ℕ} [Fact (Nat.Prime p)] (hm : Odd m) :
    Odd (Fintype.card {r : (ZMod p)ˣ // r ^ m = 1}) := by
  classical
  let S := {r : (ZMod p)ˣ // r ^ m = 1}
  let inv : S → S := fun r => ⟨r.val⁻¹, by rw [inv_pow, r.property, inv_one]⟩
  have hinv_invol : ∀ x : S, inv (inv x) = x := fun x => Subtype.ext (inv_inv x.val)
  have hfix : ∀ x : S, inv x = x ↔ x = ⟨1, one_pow m⟩ := by
    intro x
    constructor
    · intro hx
      have hsq : x.val ^ 2 = 1 := by
        have h1 : x.val⁻¹ = x.val := congr_arg Subtype.val hx
        calc x.val ^ 2 = x.val⁻¹ * x.val := by rw [sq, h1]
          _ = 1 := inv_mul_cancel x.val
      have hcop : Nat.Coprime 2 m := coprime_two_of_odd hm
      have hord : orderOf x.val ∣ 2 ∧ orderOf x.val ∣ m :=
        ⟨orderOf_dvd_of_pow_eq_one hsq, orderOf_dvd_of_pow_eq_one x.property⟩
      have hdvd1 : orderOf x.val ∣ 1 := by
        have := Nat.dvd_gcd hord.1 hord.2
        rwa [hcop.gcd_eq_one] at this
      exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd1))
    · rintro rfl
      exact Subtype.ext inv_one
  let U : Finset S := Finset.univ.erase ⟨1, one_pow m⟩
  have hcard : Fintype.card S = U.card + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨1, one_pow m⟩⟩
    omega
  have heven : Even U.card := by
    have haux : ∀ (T : Finset S), (∀ x ∈ T, inv x ∈ T ∧ inv x ≠ x) → Even T.card := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hT
        by_cases hne : T.Nonempty
        · rcases hne with ⟨x, hx⟩
          have hix : inv x ∈ T := (hT x hx).1
          have hne_ix : inv x ≠ x := (hT x hx).2
          let T' := (T.erase x).erase (inv x)
          have hssub : T' ⊂ T := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _), ?_⟩
            intro heq
            have : x ∈ T' := heq ▸ hx
            exact (Finset.notMem_erase x T) (Finset.mem_of_mem_erase this)
          have hT' : ∀ y ∈ T', inv y ∈ T' ∧ inv y ≠ y := by
            intro y hy
            have hy1 : y ≠ inv x := (Finset.mem_erase.mp hy).1
            have hy2 : y ∈ T.erase x := (Finset.mem_erase.mp hy).2
            have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
            have hyT : y ∈ T := (Finset.mem_erase.mp hy2).2
            refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hT y hyT).1⟩⟩, (hT y hyT).2⟩
            · intro h; apply hy3; rw [← hinv_invol y, h, hinv_invol]
            · intro h; apply hy1; rw [← hinv_invol y, h]
          have hcard' : T.card = T'.card + 2 := by
            have h1 : inv x ∈ T.erase x := Finset.mem_erase.mpr ⟨hne_ix, hix⟩
            rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hx]
            have hle2 : 2 ≤ T.card := by
              have hsub2 : ({x, inv x} : Finset S) ⊆ T := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              have := Finset.card_le_card hsub2
              rwa [Finset.card_pair hne_ix.symm] at this
            omega
          rcases ih T' hssub hT' with ⟨r, hr⟩
          exact ⟨r + 1, by omega⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact ⟨0, rfl⟩
    apply haux U
    intro x hx
    have hx1 : x ≠ ⟨1, one_pow m⟩ := (Finset.mem_erase.mp hx).1
    have hinv_ne : inv x ≠ x := fun h => hx1 ((hfix x).mp h)
    have hinv_ne1 : inv x ≠ ⟨1, one_pow m⟩ := by
      intro h; apply hx1; rw [← hinv_invol x, h]; exact Subtype.ext inv_one
    exact ⟨Finset.mem_erase.mpr ⟨hinv_ne1, Finset.mem_univ _⟩, hinv_ne⟩
  rcases heven with ⟨r, hr⟩
  rw [hcard, hr]
  exact ⟨r, by omega⟩

private lemma card_pow_two_pow_eq {p k m : ℕ} [Fact (Nat.Prime p)]
    (hm : Odd m) (hpm : p - 1 = 2 ^ k * m) :
    Fintype.card {r : (ZMod p)ˣ // r ^ (2 ^ k) = 1} = 2 ^ k := by
  let H2 := {r : (ZMod p)ˣ // r ^ (2 ^ k) = 1}
  let Hm := {r : (ZMod p)ˣ // r ^ m = 1}
  have hcop : Nat.Coprime (2 ^ k) m := (coprime_two_of_odd hm).pow_left k
  have hbez : ((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) m + (m : ℤ) * Nat.gcdB (2 ^ k) m = 1 := by
    have h := Nat.gcd_eq_gcd_ab (2 ^ k) m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let e : H2 × Hm ≃ (ZMod p)ˣ :=
    { toFun := fun ⟨x, y⟩ => x.val * y.val
      invFun := fun u =>
        let a := Nat.gcdA (2 ^ k) m
        let b := Nat.gcdB (2 ^ k) m
        ⟨⟨u ^ (b * (m : ℤ)), by
            rw [← zpow_natCast, ← zpow_mul]
            have hord : u ^ (p - 1) = 1 := by
              rw [← ZMod.card_units p]
              exact pow_card_eq_one
            have hmul : b * (m : ℤ) * ((2 ^ k : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) * b := by
              rw [hpm]; push_cast; ring
            rw [hmul, zpow_mul, zpow_natCast, hord, one_zpow]⟩,
         ⟨u ^ (a * ((2 ^ k : ℕ) : ℤ)), by
            rw [← zpow_natCast, ← zpow_mul]
            have hord : u ^ (p - 1) = 1 := by
              rw [← ZMod.card_units p]
              exact pow_card_eq_one
            have hmul : a * ((2 ^ k : ℕ) : ℤ) * (m : ℤ) = ((p - 1 : ℕ) : ℤ) * a := by
              rw [hpm]; push_cast; ring
            rw [hmul, zpow_mul, zpow_natCast, hord, one_zpow]⟩⟩
      left_inv := fun ⟨x, y⟩ => by
        have hx2 : x.val ^ ((2 ^ k : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact x.property
        have hym : y.val ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact y.property
        ext : 1
        · apply Subtype.ext
          dsimp only
          rw [mul_zpow]
          have h1 : y.val ^ (Nat.gcdB (2 ^ k) m * (m : ℤ)) = 1 := by
            rw [mul_comm, zpow_mul, hym, one_zpow]
          have h2 : x.val ^ (Nat.gcdB (2 ^ k) m * (m : ℤ)) = x.val := by
            have heq : Nat.gcdB (2 ^ k) m * (m : ℤ) = 1 - ((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) m := by
              linarith
            rw [heq, zpow_sub, zpow_one, zpow_mul, hx2, one_zpow, inv_one, mul_one]
          rw [h1, h2, mul_one]
        · apply Subtype.ext
          dsimp only
          rw [mul_zpow]
          have h1 : x.val ^ (Nat.gcdA (2 ^ k) m * ((2 ^ k : ℕ) : ℤ)) = 1 := by
            rw [mul_comm, zpow_mul, hx2, one_zpow]
          have h2 : y.val ^ (Nat.gcdA (2 ^ k) m * ((2 ^ k : ℕ) : ℤ)) = y.val := by
            have heq : Nat.gcdA (2 ^ k) m * ((2 ^ k : ℕ) : ℤ) = 1 - (m : ℤ) * Nat.gcdB (2 ^ k) m := by
              linarith
            rw [heq, zpow_sub, zpow_one, zpow_mul, hym, one_zpow, inv_one, mul_one]
          rw [h1, h2, one_mul]
      right_inv := fun u => by
        dsimp only
        rw [← zpow_add]
        have hsum : Nat.gcdB (2 ^ k) m * (m : ℤ) + Nat.gcdA (2 ^ k) m * ((2 ^ k : ℕ) : ℤ) = 1 := by
          linarith
        rw [hsum, zpow_one] }
  have hprod : Fintype.card H2 * Fintype.card Hm = 2 ^ k * m := by
    rw [← Fintype.card_prod, Fintype.card_congr e, ZMod.card_units p, hpm]
  have hodd : Odd (Fintype.card Hm) := odd_card_pow_odd hm
  have hcop2 : Nat.Coprime (2 ^ k) (Fintype.card Hm) := (coprime_two_of_odd hodd).pow_left k
  have hdvd : 2 ^ k ∣ Fintype.card H2 := by
    have h1 : 2 ^ k ∣ Fintype.card H2 * Fintype.card Hm := ⟨m, hprod⟩
    exact hcop2.dvd_of_dvd_mul_right h1
  have hpos : 0 < Fintype.card H2 := Fintype.card_pos_iff.mpr ⟨⟨1, one_pow _⟩⟩
  have hge : 2 ^ k ≤ Fintype.card H2 := Nat.le_of_dvd hpos hdvd
  have hle : Fintype.card H2 ≤ 2 ^ k := card_pow_two_pow_le k
  exact le_antisymm hle hge

/-! ### Section 2: Jürgen Müller's group `G = E ⋊ N` and subnormal subgroup `H ≅ D_{2p}` -/

private structure MullerN (p k : ℕ) where
  a : (ZMod p)ˣ
  b : (ZMod p)ˣ
  swap : Bool
  hratio : (a * b⁻¹) ^ (2 ^ k) = 1

private lemma MullerN.ext {p k : ℕ} {x y : MullerN p k}
    (ha : x.a = y.a) (hb : x.b = y.b) (hs : x.swap = y.swap) : x = y := by
  cases x; cases y; simp only at ha hb hs; subst ha hb hs; rfl

private instance instDecidableEqMullerN {p k : ℕ} : DecidableEq (MullerN p k) :=
  fun x y =>
    if h : x.a = y.a ∧ x.b = y.b ∧ x.swap = y.swap then
      isTrue (MullerN.ext h.1 h.2.1 h.2.2)
    else
      isFalse (fun hxy => h (by subst hxy; exact ⟨rfl, rfl, rfl⟩))

private def mullerNEquiv (p k : ℕ) :
    MullerN p k ≃ (ZMod p)ˣ × {r : (ZMod p)ˣ // r ^ (2 ^ k) = 1} × Bool where
  toFun n := (n.b, ⟨n.a * n.b⁻¹, n.hratio⟩, n.swap)
  invFun t := ⟨t.2.1.val * t.1, t.1, t.2.2, by
    simpa [mul_assoc] using t.2.1.property⟩
  left_inv n := MullerN.ext (by simp [mul_assoc]) rfl rfl
  right_inv t := by
    rcases t with ⟨b, ⟨r, hr⟩, s⟩
    simp [mul_assoc]

private instance instFintypeMullerN {p k : ℕ} [NeZero p] : Fintype (MullerN p k) :=
  Fintype.ofEquiv _ (mullerNEquiv p k).symm

private def mullerNOne {p k : ℕ} : MullerN p k := ⟨1, 1, false, by simp⟩

private def mullerNMul {p k : ℕ} (x y : MullerN p k) : MullerN p k :=
  if x.swap then
    ⟨x.a * y.b, x.b * y.a, !y.swap, by
      have h : (x.a * y.b) * (x.b * y.a)⁻¹ = (x.a * x.b⁻¹) * (y.a * y.b⁻¹)⁻¹ := by
        simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      rw [h, mul_pow, inv_pow, x.hratio, y.hratio, inv_one, mul_one]⟩
  else
    ⟨x.a * y.a, x.b * y.b, y.swap, by
      have h : (x.a * y.a) * (x.b * y.b)⁻¹ = (x.a * x.b⁻¹) * (y.a * y.b⁻¹) := by
        simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      rw [h, mul_pow, x.hratio, y.hratio, mul_one]⟩

private def mullerNInv {p k : ℕ} (x : MullerN p k) : MullerN p k :=
  if x.swap then
    ⟨x.b⁻¹, x.a⁻¹, true, by
      have h : x.b⁻¹ * (x.a⁻¹)⁻¹ = x.a * x.b⁻¹ := by rw [inv_inv, mul_comm]
      rw [h]; exact x.hratio⟩
  else
    ⟨x.a⁻¹, x.b⁻¹, false, by
      have h : x.a⁻¹ * (x.b⁻¹)⁻¹ = (x.a * x.b⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_comm]
      rw [h, inv_pow, x.hratio, inv_one]⟩

private instance instGroupMullerN {p k : ℕ} : Group (MullerN p k) where
  one := mullerNOne
  mul := mullerNMul
  inv := mullerNInv
  mul_assoc x y z := by
    change mullerNMul (mullerNMul x y) z = mullerNMul x (mullerNMul y z)
    cases hx : x.swap <;> cases hy : y.swap <;> cases hz : z.swap <;>
      apply MullerN.ext <;> simp [mullerNMul, hx, hy, hz, mul_assoc]
  one_mul x := by
    change mullerNMul mullerNOne x = x
    apply MullerN.ext <;> simp [mullerNOne, mullerNMul]
  mul_one x := by
    change mullerNMul x mullerNOne = x
    cases hx : x.swap <;> apply MullerN.ext <;> simp [mullerNOne, mullerNMul, hx]
  inv_mul_cancel x := by
    change mullerNMul (mullerNInv x) x = mullerNOne
    cases hx : x.swap <;> apply MullerN.ext <;> simp [mullerNOne, mullerNMul, mullerNInv, hx]

private def actE {p k : ℕ} (n : MullerN p k) (v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  if n.swap then ((n.a : ZMod p) * v.2, (n.b : ZMod p) * v.1)
  else ((n.a : ZMod p) * v.1, (n.b : ZMod p) * v.2)

private lemma actE_one {p k : ℕ} (v : ZMod p × ZMod p) : actE (1 : MullerN p k) v = v := by
  change actE mullerNOne v = v
  ext <;> simp [actE, mullerNOne]

private lemma actE_mul {p k : ℕ} (x y : MullerN p k) (v : ZMod p × ZMod p) :
    actE (x * y) v = actE x (actE y v) := by
  change actE (mullerNMul x y) v = _
  cases hx : x.swap <;> cases hy : y.swap <;>
    ext <;> simp [actE, mullerNMul, hx, hy, mul_assoc]

private lemma actE_add {p k : ℕ} (n : MullerN p k) (v w : ZMod p × ZMod p) :
    actE n (v + w) = actE n v + actE n w := by
  cases hn : n.swap <;> ext <;> simp [actE, hn, mul_add]

private lemma actE_neg {p k : ℕ} (n : MullerN p k) (v : ZMod p × ZMod p) :
    actE n (-v) = -(actE n v) := by
  cases hn : n.swap <;> ext <;> simp [actE, hn]

private lemma actE_zero {p k : ℕ} (n : MullerN p k) : actE n (0 : ZMod p × ZMod p) = 0 := by
  cases hn : n.swap <;> ext <;> simp [actE, hn]

private structure MullerG (p k : ℕ) where
  v : ZMod p × ZMod p
  n : MullerN p k

private lemma MullerG.ext {p k : ℕ} {x y : MullerG p k}
    (hv : x.v = y.v) (hn : x.n = y.n) : x = y := by
  cases x; cases y; simp only at hv hn; subst hv hn; rfl

private instance instDecidableEqMullerG {p k : ℕ} : DecidableEq (MullerG p k) :=
  fun x y =>
    if h : x.v = y.v ∧ x.n = y.n then isTrue (MullerG.ext h.1 h.2)
    else isFalse (fun hxy => h (by subst hxy; exact ⟨rfl, rfl⟩))

private def mullerGEquiv (p k : ℕ) : MullerG p k ≃ (ZMod p × ZMod p) × MullerN p k where
  toFun g := (g.v, g.n)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeMullerG {p k : ℕ} [NeZero p] : Fintype (MullerG p k) :=
  Fintype.ofEquiv _ (mullerGEquiv p k).symm

private instance instGroupMullerG {p k : ℕ} : Group (MullerG p k) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.v + actE x.n y.v, x.n * y.n⟩
  inv x := ⟨-(actE x.n⁻¹ x.v), x.n⁻¹⟩
  mul_assoc x y z := MullerG.ext
    (by change (x.v + actE x.n y.v) + actE (x.n * y.n) z.v = x.v + actE x.n (y.v + actE y.n z.v)
        rw [actE_add, actE_mul, add_assoc])
    (mul_assoc _ _ _)
  one_mul x := MullerG.ext
    (by change 0 + actE 1 x.v = x.v; rw [zero_add, actE_one])
    (one_mul _)
  mul_one x := MullerG.ext
    (by change x.v + actE x.n 0 = x.v; rw [actE_zero, add_zero])
    (mul_one _)
  inv_mul_cancel x := MullerG.ext
    (by change -(actE x.n⁻¹ x.v) + actE x.n⁻¹ x.v = 0; exact neg_add_cancel _)
    (inv_mul_cancel _)

private lemma card_mullerG {p k m : ℕ} [Fact (Nat.Prime p)] (hm : Odd m) (hpm : p - 1 = 2 ^ k * m) :
    Fintype.card (MullerG p k) = 2 * 2 ^ k * (p - 1) * p ^ 2 := by
  rw [Fintype.card_congr (mullerGEquiv p k), Fintype.card_prod, Fintype.card_prod, ZMod.card,
    Fintype.card_congr (mullerNEquiv p k), Fintype.card_prod, Fintype.card_prod,
    ZMod.card_units p, card_pow_two_pow_eq hm hpm, Fintype.card_bool]
  ring

private def mullerM (p k j : ℕ) : Subgroup (MullerG p k) where
  carrier := {g | (g.n.a * g.n.b⁻¹) ^ (2 ^ j) = 1}
  one_mem' := by change ((1 : (ZMod p)ˣ) * 1⁻¹) ^ (2 ^ j) = 1; simp
  mul_mem' {x y} hx hy := by
    change (x.n.a * x.n.b⁻¹) ^ (2 ^ j) = 1 at hx
    change (y.n.a * y.n.b⁻¹) ^ (2 ^ j) = 1 at hy
    change ((mullerNMul x.n y.n).a * (mullerNMul x.n y.n).b⁻¹) ^ (2 ^ j) = 1
    cases hxs : x.n.swap
    · simp only [mullerNMul, hxs, Bool.false_eq_true, ↓reduceIte]
      have h : (x.n.a * y.n.a) * (x.n.b * y.n.b)⁻¹ = (x.n.a * x.n.b⁻¹) * (y.n.a * y.n.b⁻¹) := by
        simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      rw [h, mul_pow, hx, hy, mul_one]
    · simp only [mullerNMul, hxs, ↓reduceIte]
      have h : (x.n.a * y.n.b) * (x.n.b * y.n.a)⁻¹ = (x.n.a * x.n.b⁻¹) * (y.n.a * y.n.b⁻¹)⁻¹ := by
        simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      rw [h, mul_pow, inv_pow, hx, hy, inv_one, mul_one]
  inv_mem' {x} hx := by
    change (x.n.a * x.n.b⁻¹) ^ (2 ^ j) = 1 at hx
    change ((mullerNInv x.n).a * (mullerNInv x.n).b⁻¹) ^ (2 ^ j) = 1
    cases hxs : x.n.swap
    · simp only [mullerNInv, hxs, Bool.false_eq_true, ↓reduceIte]
      have h : x.n.a⁻¹ * (x.n.b⁻¹)⁻¹ = (x.n.a * x.n.b⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_comm]
      rw [h, inv_pow, hx, inv_one]
    · simp only [mullerNInv, hxs, ↓reduceIte]
      have h : x.n.b⁻¹ * (x.n.a⁻¹)⁻¹ = x.n.a * x.n.b⁻¹ := by rw [inv_inv, mul_comm]
      rw [h]; exact hx

private lemma ratio_mul_pow {p k j : ℕ} (x y : MullerN p k)
    (_hx : (x.a * x.b⁻¹) ^ (2 ^ (j + 1)) = 1) (hy : (y.a * y.b⁻¹) ^ (2 ^ (j + 1)) = 1) :
    ((x * y).a * (x * y).b⁻¹) ^ (2 ^ j) =
      (x.a * x.b⁻¹) ^ (2 ^ j) * (y.a * y.b⁻¹) ^ (2 ^ j) := by
  have hy2 : ((y.a * y.b⁻¹) ^ (2 ^ j)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ]; exact hy
  have hy_inv : ((y.a * y.b⁻¹) ^ (2 ^ j))⁻¹ = (y.a * y.b⁻¹) ^ (2 ^ j) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← sq]; exact hy2
  change ((mullerNMul x y).a * (mullerNMul x y).b⁻¹) ^ (2 ^ j) = _
  cases hxs : x.swap
  · simp only [mullerNMul, hxs, Bool.false_eq_true, ↓reduceIte]
    have h : (x.a * y.a) * (x.b * y.b)⁻¹ = (x.a * x.b⁻¹) * (y.a * y.b⁻¹) := by
      simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
    rw [h, mul_pow]
  · simp only [mullerNMul, hxs, ↓reduceIte]
    have h : (x.a * y.b) * (x.b * y.a)⁻¹ = (x.a * x.b⁻¹) * (y.a * y.b⁻¹)⁻¹ := by
      simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
    rw [h, mul_pow, inv_pow, hy_inv]

private lemma mullerM_subnormal {p k : ℕ} : ∀ j ≤ k, IsSubnormal (mullerM p k j) := by
  intro j hjk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
  induction d generalizing j with
  | zero =>
    have hjk' : j = k := by omega
    subst hjk'
    have htop : mullerM p j j = ⊤ := by
      ext g; simp [mullerM, g.n.hratio]
    rw [htop]
    exact IsSubnormal.top
  | succ d ih =>
    have hle : mullerM p k j ≤ mullerM p k (j + 1) := by
      intro g hg
      change (g.n.a * g.n.b⁻¹) ^ (2 ^ j) = 1 at hg
      change (g.n.a * g.n.b⁻¹) ^ (2 ^ (j + 1)) = 1
      rw [pow_succ, pow_mul, hg, one_pow]
    have hnorm : ∀ x ∈ mullerM p k (j + 1), ∀ y ∈ mullerM p k j, x * y * x⁻¹ ∈ mullerM p k j := by
      intro x hx y hy
      have hy1 : y ∈ mullerM p k (j + 1) := hle hy
      have hxy : x * y ∈ mullerM p k (j + 1) := (mullerM p k (j + 1)).mul_mem hx hy1
      have hxinv : x⁻¹ ∈ mullerM p k (j + 1) := (mullerM p k (j + 1)).inv_mem hx
      change ((x.n * y.n * x.n⁻¹).a * (x.n * y.n * x.n⁻¹).b⁻¹) ^ (2 ^ j) = 1
      rw [ratio_mul_pow (x.n * y.n) x.n⁻¹ hxy hxinv, ratio_mul_pow x.n y.n hx hy1]
      change (y.n.a * y.n.b⁻¹) ^ (2 ^ j) = 1 at hy
      rw [hy, mul_one, ← ratio_mul_pow x.n x.n⁻¹ hx hxinv, mul_inv_cancel]
      change ((1 : (ZMod p)ˣ) * 1⁻¹) ^ (2 ^ j) = 1; simp
    exact IsSubnormal.step hle hnorm (ih (j + 1) (by omega) (by omega))

private def mullerH (p k : ℕ) : Subgroup (MullerG p k) where
  carrier := {g | g.v.1 + g.v.2 = 0 ∧ g.n.a = 1 ∧ g.n.b = 1}
  one_mem' := ⟨by change (0 : ZMod p) + 0 = 0; simp, rfl, rfl⟩
  mul_mem' {x y} hx hy := by
    rcases hx with ⟨hxv, hxa, hxb⟩
    rcases hy with ⟨hyv, hya, hyb⟩
    refine ⟨?_, ?_, ?_⟩
    · change (x.v + actE x.n y.v).1 + (x.v + actE x.n y.v).2 = 0
      cases hxs : x.n.swap <;> simp only [Prod.fst_add, Prod.snd_add, actE, hxs,
        Bool.false_eq_true, ↓reduceIte, hxa, hxb, Units.val_one, one_mul]
      · calc x.v.1 + y.v.1 + (x.v.2 + y.v.2) = (x.v.1 + x.v.2) + (y.v.1 + y.v.2) := by ring
          _ = 0 := by rw [hxv, hyv, add_zero]
      · calc x.v.1 + y.v.2 + (x.v.2 + y.v.1) = (x.v.1 + x.v.2) + (y.v.1 + y.v.2) := by ring
          _ = 0 := by rw [hxv, hyv, add_zero]
    · change (mullerNMul x.n y.n).a = 1
      cases hxs : x.n.swap <;> simp [mullerNMul, hxs, hxa, hxb, hya, hyb]
    · change (mullerNMul x.n y.n).b = 1
      cases hxs : x.n.swap <;> simp [mullerNMul, hxs, hxa, hxb, hya, hyb]
  inv_mem' {x} hx := by
    rcases hx with ⟨hxv, hxa, hxb⟩
    have hinv_a : (x.n⁻¹).a = 1 := by
      change (mullerNInv x.n).a = 1
      cases hxs : x.n.swap <;> simp [mullerNInv, hxs, hxa, hxb]
    have hinv_b : (x.n⁻¹).b = 1 := by
      change (mullerNInv x.n).b = 1
      cases hxs : x.n.swap <;> simp [mullerNInv, hxs, hxa, hxb]
    refine ⟨?_, hinv_a, hinv_b⟩
    change (-(actE x.n⁻¹ x.v)).1 + (-(actE x.n⁻¹ x.v)).2 = 0
    cases hxs : (x.n⁻¹).swap <;> simp only [Prod.fst_neg, Prod.snd_neg, actE, hxs,
      Bool.false_eq_true, ↓reduceIte, hinv_a, hinv_b, Units.val_one, one_mul]
    · calc -x.v.1 + -x.v.2 = -(x.v.1 + x.v.2) := by ring
        _ = 0 := by rw [hxv, neg_zero]
    · calc -x.v.2 + -x.v.1 = -(x.v.1 + x.v.2) := by ring
        _ = 0 := by rw [hxv, neg_zero]

private lemma mullerH_subnormal (p k : ℕ) : IsSubnormal (mullerH p k) := by
  have hle : mullerH p k ≤ mullerM p k 0 := by
    intro g ⟨_, ha, hb⟩
    change (g.n.a * g.n.b⁻¹) ^ (2 ^ 0) = 1
    simp [ha, hb]
  have hnorm : ∀ x ∈ mullerM p k 0, ∀ h ∈ mullerH p k, x * h * x⁻¹ ∈ mullerH p k := by
    intro x hx h hh
    change (x.n.a * x.n.b⁻¹) ^ (2 ^ 0) = 1 at hx
    simp only [pow_zero, pow_one, mul_inv_eq_one] at hx
    rcases hh with ⟨hhv, hha, hhb⟩
    have hconj_n : x.n * h.n * x.n⁻¹ = h.n := by
      have hcomm : x.n * h.n = h.n * x.n := by
        change mullerNMul x.n h.n = mullerNMul h.n x.n
        cases hxs : x.n.swap <;> cases hhs : h.n.swap <;>
          apply MullerN.ext <;> simp [mullerNMul, hxs, hhs, hx, hha, hhb]
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    have hna : (x * h * x⁻¹).n.a = 1 := by
      change (x.n * h.n * x.n⁻¹).a = 1; rw [hconj_n]; exact hha
    have hnb : (x * h * x⁻¹).n.b = 1 := by
      change (x.n * h.n * x.n⁻¹).b = 1; rw [hconj_n]; exact hhb
    refine ⟨?_, hna, hnb⟩
    have hv : (x * h * x⁻¹).v = x.v + actE x.n h.v - actE h.n x.v := by
      change x.v + actE x.n h.v + actE (x.n * h.n) (-(actE x.n⁻¹ x.v)) = _
      rw [actE_neg, ← actE_mul, hconj_n, sub_eq_add_neg]
    rw [hv]
    have hsum1 : (actE x.n h.v).1 + (actE x.n h.v).2 = 0 := by
      cases hxs : x.n.swap <;> simp only [actE, hxs, Bool.false_eq_true, ↓reduceIte, hx]
      · calc (x.n.b : ZMod p) * h.v.1 + (x.n.b : ZMod p) * h.v.2
            = (x.n.b : ZMod p) * (h.v.1 + h.v.2) := by ring
          _ = 0 := by rw [hhv, mul_zero]
      · calc (x.n.b : ZMod p) * h.v.2 + (x.n.b : ZMod p) * h.v.1
            = (x.n.b : ZMod p) * (h.v.1 + h.v.2) := by ring
          _ = 0 := by rw [hhv, mul_zero]
    have hsum2 : (x.v.1 - (actE h.n x.v).1) + (x.v.2 - (actE h.n x.v).2) = 0 := by
      cases hhs : h.n.swap <;> simp only [actE, hhs, Bool.false_eq_true, ↓reduceIte, hha, hhb,
        Units.val_one, one_mul]
      · ring
      · ring
    change (x.v.1 + (actE x.n h.v).1 - (actE h.n x.v).1) +
      (x.v.2 + (actE x.n h.v).2 - (actE h.n x.v).2) = 0
    calc (x.v.1 + (actE x.n h.v).1 - (actE h.n x.v).1) +
          (x.v.2 + (actE x.n h.v).2 - (actE h.n x.v).2)
        = ((actE x.n h.v).1 + (actE x.n h.v).2) +
          ((x.v.1 - (actE h.n x.v).1) + (x.v.2 - (actE h.n x.v).2)) := by ring
      _ = 0 := by rw [hsum1, hsum2, add_zero]
  exact IsSubnormal.step hle hnorm (mullerM_subnormal 0 (Nat.zero_le k))

private def mullerHEquiv (p k : ℕ) : mullerH p k ≃ ZMod p × Bool where
  toFun h := (h.val.v.1, h.val.n.swap)
  invFun t :=
    ⟨⟨(t.1, -t.1), ⟨1, 1, t.2, by simp⟩⟩, ⟨by simp, rfl, rfl⟩⟩
  left_inv h := by
    apply Subtype.ext
    apply MullerG.ext
    · ext
      · rfl
      · have hv := h.property.1
        exact (eq_neg_of_add_eq_zero_right hv).symm
    · exact MullerN.ext h.property.2.1.symm h.property.2.2.symm rfl
  right_inv t := by cases t; rfl

private instance instFintypeMullerH {p k : ℕ} [NeZero p] : Fintype (mullerH p k) :=
  Fintype.ofEquiv _ (mullerHEquiv p k).symm

private lemma card_mullerH {p k : ℕ} [NeZero p] :
    Fintype.card (mullerH p k) = 2 * p := by
  rw [Fintype.card_congr (mullerHEquiv p k), Fintype.card_prod, ZMod.card, Fintype.card_bool,
    mul_comm]

/-! ### Section 3: Characterization of `2`-regular elements of `MullerG` and `mullerH` -/

private lemma swap_pow {p k : ℕ} (x : MullerN p k) :
    ∀ d : ℕ, (x ^ d).swap = (x.swap && decide (Odd d))
  | 0 => by
    have h0 : ¬ Odd 0 := by intro ⟨r, hr⟩; omega
    simp [h0]; rfl
  | d + 1 => by
    rw [pow_succ']
    have ih := swap_pow x d
    change (mullerNMul x (x ^ d)).swap = _
    cases hxs : x.swap
    · simp [mullerNMul, ih, hxs]
    · simp only [mullerNMul, hxs, ↓reduceIte, Bool.true_and, ih]
      by_cases hd : Odd d
      · have hnot : ¬ Odd (d + 1) := by rcases hd with ⟨r, rfl⟩; intro ⟨s, hs⟩; omega
        simp [hd, hnot]
      · have hodd : Odd (d + 1) := by
          rcases Nat.even_or_odd d with ⟨r, rfl⟩ | h
          · exact ⟨r, by omega⟩
          · exact absurd h hd
        simp [hd, hodd]

private lemma pow_of_swap_false {p k : ℕ} {x : MullerN p k} (hs : x.swap = false) :
    ∀ d : ℕ, (x ^ d).a = x.a ^ d ∧ (x ^ d).b = x.b ^ d ∧ (x ^ d).swap = false
  | 0 => ⟨(pow_zero _).symm, (pow_zero _).symm, rfl⟩
  | d + 1 => by
    rcases pow_of_swap_false hs d with ⟨ha, hb, hsd⟩
    rw [pow_succ']
    refine ⟨?_, ?_, ?_⟩
    · change (mullerNMul x (x ^ d)).a = _
      simp [mullerNMul, hs, ha, pow_succ']
    · change (mullerNMul x (x ^ d)).b = _
      simp [mullerNMul, hs, hb, pow_succ']
    · change (mullerNMul x (x ^ d)).swap = _
      simp [mullerNMul, hs, hsd]

private lemma mullerG_pow_n {p k : ℕ} (g : MullerG p k) :
    ∀ d : ℕ, (g ^ d).n = g.n ^ d
  | 0 => rfl
  | d + 1 => by
    rw [pow_succ, pow_succ]
    change (g ^ d).n * g.n = _
    rw [mullerG_pow_n g d]

private lemma mullerG_pow_v_scalar {p k : ℕ} {g : MullerG p k}
    (hs : g.n.swap = false) (hab : g.n.a = g.n.b) :
    ∀ d : ℕ, (g ^ d).v =
      ((∑ j ∈ Finset.range d, (g.n.a : ZMod p) ^ j) * g.v.1,
       (∑ j ∈ Finset.range d, (g.n.a : ZMod p) ^ j) * g.v.2)
  | 0 => by change (0 : ZMod p × ZMod p) = _; ext <;> simp
  | d + 1 => by
    rw [pow_succ', Finset.sum_range_succ']
    have ih := mullerG_pow_v_scalar hs hab d
    change g.v + actE g.n (g ^ d).v = _
    rw [ih]
    simp only [actE, hs, Bool.false_eq_true, ↓reduceIte, ← hab]
    ext
    · simp only [Prod.fst_add, pow_zero, add_mul, one_mul, Finset.sum_mul, Finset.mul_sum, pow_succ', mul_assoc]
      rw [add_comm]
    · simp only [Prod.snd_add, pow_zero, add_mul, one_mul, Finset.sum_mul, Finset.mul_sum, pow_succ', mul_assoc]
      rw [add_comm]

private lemma isTwoRegular_mullerG_iff {p k m : ℕ} [Fact (Nat.Prime p)]
    (hk : 2 ≤ k) (hm : Odd m) (hpm : p - 1 = 2 ^ k * m) (g : MullerG p k) :
    IsTwoRegular g ↔ g.n.swap = false ∧ g.n.a = g.n.b ∧ g.n.a ^ m = 1 := by
  have hp_odd : Odd p := by
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rcases hm with ⟨r, rfl⟩
    have : 4 ≤ 2 ^ k * (2 * r + 1) := by nlinarith
    exact (Nat.Prime.odd_of_ne_two Fact.out (by omega))
  constructor
  · intro hodd
    have hord := pow_orderOf_eq_one g
    have hnswap : g.n.swap = false := by
      by_contra hne
      have htrue : g.n.swap = true := Bool.eq_true_of_not_eq_false hne
      have h1 : (g ^ orderOf g).n.swap = false := by rw [hord]; rfl
      have hodd' : Odd (orderOf g) := hodd
      rw [mullerG_pow_n, swap_pow, htrue, Bool.true_and, decide_eq_true hodd'] at h1
      exact Bool.noConfusion h1
    have hpow := pow_of_swap_false hnswap (orderOf g)
    have ha_ord : g.n.a ^ orderOf g = 1 := by
      have h1 : (g ^ orderOf g).n.a = 1 := by rw [hord]; rfl
      rw [mullerG_pow_n] at h1; exact hpow.1.symm.trans h1
    have hb_ord : g.n.b ^ orderOf g = 1 := by
      have h1 : (g ^ orderOf g).n.b = 1 := by rw [hord]; rfl
      rw [mullerG_pow_n] at h1; exact hpow.2.1.symm.trans h1
    have hcop : Nat.Coprime (orderOf g) (2 ^ k) := (coprime_two_of_odd hodd).symm.pow_right k
    have hab : g.n.a = g.n.b := by
      have h1 : (g.n.a * g.n.b⁻¹) ^ orderOf g = 1 := by
        rw [mul_pow, inv_pow, ha_ord, hb_ord, inv_one, mul_one]
      have h2 : (g.n.a * g.n.b⁻¹) ^ (2 ^ k) = 1 := g.n.hratio
      have hdvd : orderOf (g.n.a * g.n.b⁻¹) ∣ 1 := by
        have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
        rwa [hcop.gcd_eq_one] at this
      exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd))
    have ham : g.n.a ^ m = 1 := by
      have h1 : (g.n.a ^ m) ^ orderOf g = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, ha_ord, one_pow]
      have h2 : (g.n.a ^ m) ^ (2 ^ k) = 1 := by
        rw [← pow_mul, mul_comm, ← hpm, ← ZMod.card_units p]
        exact pow_card_eq_one
      have hdvd : orderOf (g.n.a ^ m) ∣ 1 := by
        have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
        rwa [hcop.gcd_eq_one] at this
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd)
    exact ⟨hnswap, hab, ham⟩
  · rintro ⟨hnswap, hab, ham⟩
    have hpow_pm : g ^ (p * m) = 1 := by
      by_cases ha1 : g.n.a = 1
      · have hgp : g ^ p = 1 := by
          apply MullerG.ext
          · change (g ^ p).v = 0
            rw [mullerG_pow_v_scalar hnswap hab p]
            ext <;> simp [ha1]
          · rw [mullerG_pow_n]
            have hp' := pow_of_swap_false hnswap p
            apply MullerN.ext
            · rw [hp'.1, ha1, one_pow]; rfl
            · rw [hp'.2.1, ← hab, ha1, one_pow]; rfl
            · exact hp'.2.2
        rw [pow_mul, hgp, one_pow]
      · have hsum0 : ∑ j ∈ Finset.range m, (g.n.a : ZMod p) ^ j = 0 := by
          have hne : (g.n.a : ZMod p) - 1 ≠ 0 := by
            intro h
            apply ha1
            apply Units.ext
            exact sub_eq_zero.mp h
          have hgeom : ((g.n.a : ZMod p) - 1) * ∑ j ∈ Finset.range m, (g.n.a : ZMod p) ^ j =
              (g.n.a : ZMod p) ^ m - 1 := by
            simpa [mul_comm] using geom_sum_mul (g.n.a : ZMod p) m
          have hpow1 : (g.n.a : ZMod p) ^ m = 1 := by
            have := congr_arg Units.val ham
            simpa using this
          rw [hpow1, sub_self] at hgeom
          exact (mul_eq_zero.mp hgeom).resolve_left hne
        have hgm : g ^ m = 1 := by
          apply MullerG.ext
          · change (g ^ m).v = 0
            rw [mullerG_pow_v_scalar hnswap hab m, hsum0]
            ext <;> simp
          · rw [mullerG_pow_n]
            have hm' := pow_of_swap_false hnswap m
            apply MullerN.ext
            · rw [hm'.1, ham]; rfl
            · rw [hm'.2.1, ← hab, ham]; rfl
            · exact hm'.2.2
        rw [mul_comm, pow_mul, hgm, one_pow]
    have hdvd : orderOf g ∣ p * m := orderOf_dvd_of_pow_eq_one hpow_pm
    exact (hp_odd.mul hm).of_dvd_nat hdvd

private lemma isTwoRegular_mullerH_iff {p k m : ℕ} [Fact (Nat.Prime p)]
    (hk : 2 ≤ k) (hm : Odd m) (hpm : p - 1 = 2 ^ k * m) (h : mullerH p k) :
    IsTwoRegular h ↔ h.val.n.swap = false := by
  have hord : orderOf h = orderOf h.val := (Subgroup.orderOf_coe h).symm
  change Odd (orderOf h) ↔ _
  rw [hord]
  change IsTwoRegular h.val ↔ _
  rw [isTwoRegular_mullerG_iff hk hm hpm h.val]
  have ha := h.property.2.1
  have hb := h.property.2.2
  simp [ha, hb]

/-! ### Section 4: Irreducible `F`-representation `ρ_G` and real `2`-Brauer character `χ` -/

private abbrev OrbitSet (p k : ℕ) :=
  {q : (ZMod p)ˣ × (ZMod p)ˣ // (q.1 * q.2⁻¹) ^ (2 ^ k) = 1}

private def orbitEquiv (p k : ℕ) :
    OrbitSet p k ≃ (ZMod p)ˣ × {r : (ZMod p)ˣ // r ^ (2 ^ k) = 1} where
  toFun q := (q.val.2, ⟨q.val.1 * q.val.2⁻¹, q.property⟩)
  invFun t := ⟨(t.2.val * t.1, t.1), by simpa [mul_assoc] using t.2.property⟩
  left_inv q := Subtype.ext (by ext <;> simp [mul_assoc])
  right_inv t := by rcases t with ⟨b, ⟨r, hr⟩⟩; simp [mul_assoc]

private lemma card_orbitSet {p k m : ℕ} [Fact (Nat.Prime p)] (hm : Odd m)
    (hpm : p - 1 = 2 ^ k * m) :
    Fintype.card (OrbitSet p k) = 2 ^ k * (p - 1) := by
  rw [Fintype.card_congr (orbitEquiv p k), Fintype.card_prod, ZMod.card_units p,
    card_pow_two_pow_eq hm hpm, mul_comm]

private def actQ {p k : ℕ} (n : MullerN p k) (q : OrbitSet p k) : OrbitSet p k :=
  if n.swap then
    ⟨(n.a⁻¹ * q.val.2, n.b⁻¹ * q.val.1), by
      have h : (n.a⁻¹ * q.val.2) * (n.b⁻¹ * q.val.1)⁻¹ =
          (n.a * n.b⁻¹)⁻¹ * (q.val.1 * q.val.2⁻¹)⁻¹ := by
        simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      rw [h, mul_pow, inv_pow, inv_pow, n.hratio, q.property, inv_one, mul_one]⟩
  else
    ⟨(n.a⁻¹ * q.val.1, n.b⁻¹ * q.val.2), by
      have h : (n.a⁻¹ * q.val.1) * (n.b⁻¹ * q.val.2)⁻¹ =
          (n.a * n.b⁻¹)⁻¹ * (q.val.1 * q.val.2⁻¹) := by
        simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      rw [h, mul_pow, inv_pow, n.hratio, q.property, inv_one, mul_one]⟩

private lemma actQ_one {p k : ℕ} (q : OrbitSet p k) : actQ (1 : MullerN p k) q = q := by
  change actQ mullerNOne q = q
  apply Subtype.ext; ext <;> simp [actQ, mullerNOne]

private lemma actQ_mul {p k : ℕ} (x y : MullerN p k) (q : OrbitSet p k) :
    actQ (x * y) q = actQ x (actQ y q) := by
  change actQ (mullerNMul x y) q = _
  cases hx : x.swap <;> cases hy : y.swap <;>
    apply Subtype.ext <;> ext <;>
    simp [actQ, mullerNMul, hx, hy, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

private def dotQE {p k : ℕ} (q : OrbitSet p k) (v : ZMod p × ZMod p) : ZMod p :=
  (q.val.1 : ZMod p) * v.1 + (q.val.2 : ZMod p) * v.2

private lemma dotQE_actQ_actE {p k : ℕ} (n : MullerN p k) (q : OrbitSet p k)
    (v : ZMod p × ZMod p) :
    dotQE (actQ n q) (actE n v) = dotQE q v := by
  cases hn : n.swap <;>
    simp only [dotQE, actQ, actE, hn, Bool.false_eq_true, ↓reduceIte, Units.val_mul]
  · have ha : ((n.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (n.a : ZMod p) = 1 := Units.inv_mul n.a
    have hb : ((n.b⁻¹ : (ZMod p)ˣ) : ZMod p) * (n.b : ZMod p) = 1 := Units.inv_mul n.b
    calc ((n.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (q.val.1 : ZMod p) * ((n.a : ZMod p) * v.1) +
        ((n.b⁻¹ : (ZMod p)ˣ) : ZMod p) * (q.val.2 : ZMod p) * ((n.b : ZMod p) * v.2)
      = (((n.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (n.a : ZMod p)) * ((q.val.1 : ZMod p) * v.1) +
        (((n.b⁻¹ : (ZMod p)ˣ) : ZMod p) * (n.b : ZMod p)) * ((q.val.2 : ZMod p) * v.2) := by ring
      _ = (q.val.1 : ZMod p) * v.1 + (q.val.2 : ZMod p) * v.2 := by
        rw [ha, hb, one_mul, one_mul]
  · have ha : ((n.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (n.a : ZMod p) = 1 := Units.inv_mul n.a
    have hb : ((n.b⁻¹ : (ZMod p)ˣ) : ZMod p) * (n.b : ZMod p) = 1 := Units.inv_mul n.b
    calc ((n.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (q.val.2 : ZMod p) * ((n.a : ZMod p) * v.2) +
        ((n.b⁻¹ : (ZMod p)ˣ) : ZMod p) * (q.val.1 : ZMod p) * ((n.b : ZMod p) * v.1)
      = (((n.a⁻¹ : (ZMod p)ˣ) : ZMod p) * (n.a : ZMod p)) * ((q.val.2 : ZMod p) * v.2) +
        (((n.b⁻¹ : (ZMod p)ˣ) : ZMod p) * (n.b : ZMod p)) * ((q.val.1 : ZMod p) * v.1) := by ring
      _ = (q.val.1 : ZMod p) * v.1 + (q.val.2 : ZMod p) * v.2 := by
        rw [ha, hb, one_mul, one_mul, add_comm]

private lemma dotQE_actQ_inv {p k : ℕ} (n : MullerN p k) (q : OrbitSet p k)
    (v : ZMod p × ZMod p) :
    dotQE (actQ n⁻¹ q) v = dotQE q (actE n v) := by
  have h := dotQE_actQ_actE n (actQ n⁻¹ q) v
  rw [← actQ_mul, mul_inv_cancel, actQ_one] at h
  exact h.symm

private lemma zpow_zmod_add {p : ℕ} [NeZero p] {M : Type*} [Monoid M] (ω : M)
    (hω : ω ^ p = 1) (x y : ZMod p) :
    ω ^ (x + y).val = ω ^ x.val * ω ^ y.val := by
  rw [← pow_add, ZMod.val_add]
  have hmod : ω ^ ((x.val + y.val) % p) = ω ^ (x.val + y.val) := by
    conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) p]
    rw [pow_add, pow_mul, hω, one_pow, one_mul]
  exact hmod

private lemma zpow_zmod_zero {p : ℕ} [NeZero p] {M : Type*} [Monoid M] (ω : M) :
    ω ^ (0 : ZMod p).val = 1 := by simp

private lemma zpow_zmod_neg {p : ℕ} [NeZero p] {G : Type*} [Group G] (ω : G)
    (hω : ω ^ p = 1) (x : ZMod p) :
    ω ^ (-x).val = (ω ^ x.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← zpow_zmod_add ω hω, neg_add_cancel, zpow_zmod_zero]

private lemma sum_zmod_pow_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    (ζ : K) (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) {c : ZMod p} (hc : c ≠ 0) :
    ∑ x : ZMod p, ζ ^ (c * x).val = 0 := by
  have hbij : Function.Bijective (fun x : ZMod p => c * x) :=
    (Equiv.mulLeft₀ c hc).bijective
  have h1 : ∑ x : ZMod p, ζ ^ (c * x).val = ∑ y : ZMod p, ζ ^ y.val :=
    Fintype.sum_bijective (fun x => c * x) hbij _ _ (fun _ => rfl)
  rw [h1]
  have hshift : ζ * ∑ y : ZMod p, ζ ^ y.val = ∑ y : ZMod p, ζ ^ y.val := by
    rw [Finset.mul_sum]
    have hbij2 : Function.Bijective (fun y : ZMod p => (1 : ZMod p) + y) :=
      (Equiv.addLeft (1 : ZMod p)).bijective
    refine Fintype.sum_bijective (fun y => (1 : ZMod p) + y) hbij2 _ _ (fun y => ?_)
    have hp1 : (1 : ZMod p).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (Fact.out : Nat.Prime p).one_lt]
    rw [zpow_zmod_add ζ hζp, hp1, pow_one]
  have hmul : (ζ - 1) * ∑ y : ZMod p, ζ ^ y.val = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ1)

private def repG {p k : ℕ} [NeZero p] {F : Type*} [Field F] (ω : Fˣ) (hωp : ω ^ p = 1) :
    MullerG p k →* ((OrbitSet p k → F) →ₗ[F] (OrbitSet p k → F)) where
  toFun g :=
    { toFun := fun f q => ((ω ^ (dotQE q g.v).val : Fˣ) : F) * f (actQ g.n⁻¹ q)
      map_add' := fun f₁ f₂ => by funext q; simp [mul_add]
      map_smul' := fun c f => by funext q; simp [mul_left_comm] }
  map_one' := by
    apply LinearMap.ext; intro f; funext q
    change ((ω ^ (dotQE q 0).val : Fˣ) : F) * f (actQ (1 : MullerN p k)⁻¹ q) = f q
    simp [dotQE, inv_one, actQ_one]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro f; funext q
    change ((ω ^ (dotQE q (g₁.v + actE g₁.n g₂.v)).val : Fˣ) : F) *
        f (actQ (g₁.n * g₂.n)⁻¹ q) =
      ((ω ^ (dotQE q g₁.v).val : Fˣ) : F) *
        (((ω ^ (dotQE (actQ g₁.n⁻¹ q) g₂.v).val : Fˣ) : F) * f (actQ g₂.n⁻¹ (actQ g₁.n⁻¹ q)))
    have hdot : dotQE q (g₁.v + actE g₁.n g₂.v) = dotQE q g₁.v + dotQE (actQ g₁.n⁻¹ q) g₂.v := by
      rw [dotQE_actQ_inv]
      simp [dotQE, mul_add]
      ring
    rw [hdot, zpow_zmod_add ω hωp, Units.val_mul, mul_inv_rev, actQ_mul, mul_assoc]

private lemma repG_irrep {p k m : ℕ} [Fact (Nat.Prime p)] (hk : 2 ≤ k) (hm : Odd m) (hpm : p - 1 = 2 ^ k * m)
    {F : Type*} [Field F] [CharP F 2] (ω : Fˣ) (hω : orderOf ω = p) :
    0 < Fintype.card (OrbitSet p k) ∧
    ∀ W : Submodule F (OrbitSet p k → F),
      (∀ g : MullerG p k, ∀ f ∈ W, repG (k := k) ω (by rw [← hω]; exact pow_orderOf_eq_one ω) g f ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
  have hωp : ω ^ p = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
  have hp_prime : Nat.Prime p := Fact.out
  have hω1 : (ω : F) ≠ 1 := by
    intro h
    have h1 : ω = 1 := Units.ext h
    rw [h1, orderOf_one] at hω
    exact absurd hω.symm hp_prime.ne_one
  have hp_odd : Odd p := by
    have : 2 < p := by
      rcases hm with ⟨r, rfl⟩
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 4 ≤ 2 ^ k * (2 * r + 1) := by nlinarith
      omega
    exact hp_prime.odd_of_ne_two (by omega)
  constructor
  · rw [card_orbitSet hm hpm]
    exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hp_prime.one_lt)
  · intro W hW
    by_cases hbot : W = ⊥
    · left; exact hbot
    · right
      have hne : ∃ f ∈ W, f ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        rw [eq_bot_iff]
        intro f hf
        exact (Submodule.mem_bot F).mpr (h f hf)
      rcases hne with ⟨f, hfW, hf0⟩
      have hq0 : ∃ q₀ : OrbitSet p k, f q₀ ≠ 0 := by
        by_contra h; push Not at h; exact hf0 (funext h)
      rcases hq0 with ⟨q₀, hfq0⟩
      let proj : OrbitSet p k → F :=
        ∑ v : ZMod p × ZMod p,
          (((ω ^ (-(dotQE q₀ v)).val : Fˣ) : F) • repG (k := k) ω hωp ⟨v, 1⟩ f)
      have hprojW : proj ∈ W :=
        W.sum_mem (fun v _ => W.smul_mem _ (hW ⟨v, 1⟩ f hfW))
      have hproj_eq : proj = f q₀ • Pi.single q₀ (1 : F) := by
        funext q
        simp only [proj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, repG, MonoidHom.coe_mk,
          OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, inv_one, actQ_one]
        have hsum_eq :
            ∑ v : ZMod p × ZMod p,
              ((ω ^ (-(dotQE q₀ v)).val : Fˣ) : F) *
                (((ω ^ (dotQE q v).val : Fˣ) : F) * f q) =
            (∑ v : ZMod p × ZMod p,
              ((ω : F) ^ (dotQE q v - dotQE q₀ v).val)) * f q := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← mul_assoc]
          congr 1
          rw [sub_eq_add_neg, add_comm, ← Units.val_mul, ← zpow_zmod_add ω hωp]
          simp
        rw [hsum_eq]
        by_cases hqq : q = q₀
        · subst hqq
          simp only [sub_self, zpow_zmod_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one, Pi.single_eq_same]
          have hp2_one : ((p * p : ℕ) : F) = 1 := by
            have hodd2 : Odd (p * p) := hp_odd.mul hp_odd
            rcases hodd2 with ⟨r, hr⟩
            rw [hr]
            push_cast
            have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            simp [h2]
          rw [hp2_one, one_mul]
        · rw [Pi.single_eq_of_ne hqq, mul_zero]
          have hzero : ∑ v : ZMod p × ZMod p, (ω : F) ^ (dotQE q v - dotQE q₀ v).val = 0 := by
            have hsplit : ∑ v : ZMod p × ZMod p, (ω : F) ^ (dotQE q v - dotQE q₀ v).val =
                (∑ v₁ : ZMod p, (ω : F) ^ (((q.val.1 : ZMod p) - (q₀.val.1 : ZMod p)) * v₁).val) *
                (∑ v₂ : ZMod p, (ω : F) ^ (((q.val.2 : ZMod p) - (q₀.val.2 : ZMod p)) * v₂).val) := by
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v₂ _ => ?_
              have hd : dotQE q (v₁, v₂) - dotQE q₀ (v₁, v₂) =
                  ((q.val.1 : ZMod p) - (q₀.val.1 : ZMod p)) * v₁ +
                  ((q.val.2 : ZMod p) - (q₀.val.2 : ZMod p)) * v₂ := by
                simp only [dotQE]; ring
              have hωpF' : (ω : F) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hωp, Units.val_one]
              rw [hd, zpow_zmod_add (ω : F) hωpF']
            rw [hsplit]
            have hωpF : (ω : F) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hωp, Units.val_one]
            by_cases h1 : (q.val.1 : ZMod p) - (q₀.val.1 : ZMod p) ≠ 0
            · rw [sum_zmod_pow_eq_zero (ω : F) hωpF hω1 h1, zero_mul]
            · push Not at h1
              have h2 : (q.val.2 : ZMod p) - (q₀.val.2 : ZMod p) ≠ 0 := by
                intro h2'
                apply hqq
                apply Subtype.ext; ext
                · exact sub_eq_zero.mp h1
                · exact sub_eq_zero.mp h2'
              rw [sum_zmod_pow_eq_zero (ω : F) hωpF hω1 h2, mul_zero]
          rw [hzero, zero_mul]
      have hsingle0 : Pi.single q₀ (1 : F) ∈ W := by
        have h1 : (f q₀)⁻¹ • proj ∈ W := W.smul_mem _ hprojW
        rwa [hproj_eq, smul_smul, inv_mul_cancel₀ hfq0, one_smul] at h1
      have hsingle_all : ∀ q : OrbitSet p k, Pi.single q (1 : F) ∈ W := by
        intro q
        let n : MullerN p k := ⟨q₀.val.1 * q.val.1⁻¹, q₀.val.2 * q.val.2⁻¹, false, by
          have h : (q₀.val.1 * q.val.1⁻¹) * (q₀.val.2 * q.val.2⁻¹)⁻¹ =
              (q₀.val.1 * q₀.val.2⁻¹) * (q.val.1 * q.val.2⁻¹)⁻¹ := by
            simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
          rw [h, mul_pow, inv_pow, q₀.property, q.property, inv_one, mul_one]⟩
        have hact : actQ n⁻¹ q = q₀ := by
          apply Subtype.ext
          change (actQ (mullerNInv n) q).val = q₀.val
          ext <;> simp [actQ, mullerNInv, n, mul_assoc]
        have hmap : repG (k := k) ω hωp ⟨0, n⟩ (Pi.single q₀ (1 : F)) = Pi.single q (1 : F) := by
          funext q'
          simp only [repG, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            dotQE, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zpow_zmod_zero,
            Units.val_one, one_mul]
          by_cases hqq' : q' = q
          · subst hqq'; rw [hact, Pi.single_eq_same, Pi.single_eq_same]
          · have hne : actQ n⁻¹ q' ≠ q₀ := by
              intro heq
              apply hqq'
              have h1 := congr_arg (actQ n) heq
              have h2 := congr_arg (actQ n) hact
              rw [← actQ_mul, mul_inv_cancel, actQ_one] at h1 h2
              rw [h1, ← h2]
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hqq']
        rw [← hmap]
        exact hW ⟨0, n⟩ _ hsingle0
      rw [eq_top_iff]
      intro u _
      have hu : u = ∑ q : OrbitSet p k, u q • Pi.single q (1 : F) := by
        funext q
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hu]
      exact W.sum_mem (fun q _ => W.smul_mem _ (hsingle_all q))

/-! ### Section 5: Brauer character `χ` of `repG` and diagonalization on `2`-regular elements -/

private def chiG {p k : ℕ} [NeZero p] {F : Type*} [Field F] (ω : Fˣ) (θ : Fˣ →* ℂˣ)
    (g : MullerG p k) : ℂ :=
  if g.n.a = 1 ∧ g.n.b = 1 ∧ g.n.swap = false then
    ∑ q : OrbitSet p k, (θ (ω ^ (dotQE q g.v).val) : ℂ)
  else 0

private lemma chiG_real {p k : ℕ} [NeZero p] {F : Type*} [Field F]
    (ω : Fˣ) (hωp : ω ^ p = 1) (θ : Fˣ →* ℂˣ) (hθ : IsBrauerLift θ) (g : MullerG p k) :
    starRingEnd ℂ (chiG ω θ g) = chiG ω θ g := by
  unfold chiG
  split_ifs with h
  · rw [map_sum]
    let negQ : OrbitSet p k ≃ OrbitSet p k :=
      { toFun := fun q => ⟨(-q.val.1, -q.val.2), by
          have : (-q.val.1) * (-q.val.2)⁻¹ = q.val.1 * q.val.2⁻¹ := by simp
          rw [this]; exact q.property⟩
        invFun := fun q => ⟨(-q.val.1, -q.val.2), by
          have : (-q.val.1) * (-q.val.2)⁻¹ = q.val.1 * q.val.2⁻¹ := by simp
          rw [this]; exact q.property⟩
        left_inv := fun q => Subtype.ext (by ext <;> simp)
        right_inv := fun q => Subtype.ext (by ext <;> simp) }
    symm
    refine Fintype.sum_equiv negQ _ _ fun q => ?_
    rw [hθ.2]
    have hdot : dotQE (negQ q) g.v = -(dotQE q g.v) := by
      simp only [dotQE, negQ, Equiv.coe_fn_mk, Units.val_neg]; ring
    rw [hdot, zpow_zmod_neg ω hωp, map_inv, inv_inv]
  · simp

private def conjEquiv {α β F : Type*} [Field F] (e : α ≃ β) :
    ((α → F) →ₗ[F] (α → F)) ≃* ((β → F) →ₗ[F] (β → F)) :=
  let lin : (α → F) ≃ₗ[F] (β → F) := LinearEquiv.funCongrLeft F F e.symm
  { toFun := fun T => lin.toLinearMap.comp (T.comp lin.symm.toLinearMap)
    invFun := fun S => lin.symm.toLinearMap.comp (S.comp lin.toLinearMap)
    left_inv := fun T => by
      apply LinearMap.ext; intro f
      change lin.symm (lin (T (lin.symm (lin f)))) = T f
      rw [lin.symm_apply_apply, lin.symm_apply_apply]
    right_inv := fun S => by
      apply LinearMap.ext; intro f
      change lin (lin.symm (S (lin (lin.symm f)))) = S f
      rw [lin.apply_symm_apply, lin.apply_symm_apply]
    map_mul' := fun T₁ T₂ => by
      apply LinearMap.ext; intro f
      change lin (T₁ (T₂ (lin.symm f))) = lin (T₁ (lin.symm (lin (T₂ (lin.symm f)))))
      rw [lin.symm_apply_apply] }

private lemma diag_scalar_perm {p k m : ℕ} [Fact (Nat.Prime p)] (hm : Odd m)
    {F : Type*} [Field F] [CharP F 2] (θ : Fˣ →* ℂˣ) (hθ : IsBrauerLift θ)
    (η : Fˣ) (hη : orderOf η = m)
    {a : (ZMod p)ˣ} (ha1 : a ≠ 1) (ham : a ^ m = 1) :
    let n : MullerN p k := ⟨a, a, false, by simp⟩
    ∃ (e : (OrbitSet p k → F) ≃ₗ[F] (OrbitSet p k → F)) (lam : OrbitSet p k → Fˣ),
      (∀ q : OrbitSet p k,
        ({ toFun := fun f r => f (actQ n⁻¹ r), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : (OrbitSet p k → F) →ₗ[F] (OrbitSet p k → F))
          (e (Pi.single q 1)) = (lam q : F) • e (Pi.single q 1)) ∧
      ∑ q : OrbitSet p k, (θ (lam q) : ℂ) = 0 := by
  classical
  intro n
  set d := orderOf a with hd_def
  have had : a ^ d = 1 := pow_orderOf_eq_one a
  have hd_dvd : d ∣ m := orderOf_dvd_of_pow_eq_one ham
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm.pos, ham⟩)
  have hd_gt1 : 1 < d := by
    have : d ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
    omega
  have hd_odd : Odd d := hm.of_dvd_nat hd_dvd
  let α : Fˣ := η ^ (m / d)
  have hαd : α ^ d = 1 := by
    dsimp [α]; rw [← pow_mul, Nat.div_mul_cancel hd_dvd, ← hη, pow_orderOf_eq_one]
  have hα_ord : orderOf α = d := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hαd)
    have hpow1 : η ^ ((m / d) * orderOf α) = 1 := by
      rw [pow_mul]; exact pow_orderOf_eq_one α
    have hm_dvd : m ∣ (m / d) * orderOf α := by
      have := orderOf_dvd_of_pow_eq_one hpow1; rwa [hη] at this
    have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm.pos hd_dvd) hd_pos
    have hm_dvd' : (m / d) * d ∣ (m / d) * orderOf α := by
      rwa [Nat.div_mul_cancel hd_dvd]
    exact (Nat.mul_dvd_mul_iff_left hmd_pos).mp hm_dvd'
  have hα1 : α ≠ 1 := fun h => by rw [h, orderOf_one] at hα_ord; omega
  let step : OrbitSet p k → OrbitSet p k := actQ n⁻¹
  have hstep_val : ∀ (q : OrbitSet p k),
      (step q).val = (a * q.val.1, a * q.val.2) := by
    intro q
    change (actQ (mullerNInv n) q).val = (a * q.val.1, a * q.val.2)
    ext <;> simp [actQ, mullerNInv, n]
  have hstep_iter : ∀ (j : ℕ) (q : OrbitSet p k),
      (step^[j] q).val = (a ^ j * q.val.1, a ^ j * q.val.2) := by
    intro j
    induction j with
    | zero => intro q; simp
    | succ j ih =>
      intro q
      rw [Function.iterate_succ_apply', hstep_val, ih]
      ext <;> simp [pow_succ', mul_assoc]
  have hstep_d : ∀ q : OrbitSet p k, step^[d] q = q := by
    intro q; apply Subtype.ext
    rw [hstep_iter, had, one_mul, one_mul]
  have hstep_inj : ∀ (q : OrbitSet p k) (i j : Fin d), step^[i.val] q = step^[j.val] q → i = j := by
    intro q i j hij
    have h1 : a ^ i.val = a ^ j.val := by
      have := congr_arg (fun z => z.val.1) hij
      simp only [hstep_iter] at this
      exact mul_right_cancel this
    have hmod : i.val ≡ j.val [MOD d] := pow_eq_pow_iff_modEq.mp h1
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod)
  let rel : Setoid (OrbitSet p k) :=
    { r := fun q₁ q₂ => ∃ j : Fin d, step^[j.val] q₁ = q₂
      iseqv :=
        { refl := fun q => ⟨⟨0, hd_pos⟩, rfl⟩
          symm := fun {q₁ q₂} ⟨j, hj⟩ => by
            refine ⟨⟨(d - j.val) % d, Nat.mod_lt _ hd_pos⟩, ?_⟩
            rw [← hj, ← Function.iterate_add_apply]
            by_cases hj0 : j.val = 0
            · simp [hj0]
            · have : (d - j.val) % d + j.val = d := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [this, hstep_d]
          trans := fun {q₁ q₂ q₃} ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ => by
            refine ⟨⟨(j₂.val + j₁.val) % d, Nat.mod_lt _ hd_pos⟩, ?_⟩
            rw [← h₂, ← h₁, ← Function.iterate_add_apply]
            apply Subtype.ext
            rw [hstep_iter, hstep_iter]
            have hpow : a ^ ((j₂.val + j₁.val) % d) = a ^ (j₂.val + j₁.val) := by
              conv_rhs => rw [← Nat.div_add_mod (j₂.val + j₁.val) d]
              rw [pow_add, pow_mul, had, one_pow, one_mul]
            rw [hpow] } }
  let Q := Quotient rel
  let rep : Q → OrbitSet p k := Quotient.out
  have hrep_equiv : ∀ q : OrbitSet p k, rel.r (rep (Quotient.mk rel q)) q :=
    fun q => Quotient.mk_out q
  let orbEquiv : Q × Fin d ≃ OrbitSet p k :=
    Equiv.ofBijective (fun cj => step^[cj.2.val] (rep cj.1)) (by
      constructor
      · rintro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ h
        have hrel : rel.r (rep c₁) (rep c₂) := by
          have h1 : rel.r (rep c₁) (step^[j₁.val] (rep c₁)) := ⟨j₁, rfl⟩
          have h2 : rel.r (rep c₂) (step^[j₂.val] (rep c₂)) := ⟨j₂, rfl⟩
          dsimp only at h
          rw [h] at h1
          exact rel.iseqv.trans h1 (rel.iseqv.symm h2)
        have hc : c₁ = c₂ := by
          rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
          exact Quotient.sound hrel
        subst hc
        exact Prod.ext rfl (hstep_inj (rep c₁) j₁ j₂ h)
      · intro q
        rcases hrep_equiv q with ⟨j, hj⟩
        exact ⟨(Quotient.mk rel q, j), hj⟩)
  have hd_F : (d : F) = 1 := by
    rcases hd_odd with ⟨r, hr⟩
    rw [hr]; push_cast
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    simp [h2]
  have horth : ∀ r₁ r₂ : Fin d,
      ∑ j : Fin d, ((α ^ (r₁.val * j.val) : Fˣ) : F) * ((α⁻¹ ^ (r₂.val * j.val) : Fˣ) : F) =
        if r₁ = r₂ then 1 else 0 := by
    intro r₁ r₂
    by_cases h : r₁ = r₂
    · subst h
      have hterm : ∀ j : Fin d,
          ((α ^ (r₁.val * j.val) : Fˣ) : F) * ((α⁻¹ ^ (r₁.val * j.val) : Fˣ) : F) = 1 := by
        intro j
        rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
      simp_rw [hterm]; simp [hd_F]
    · rw [if_neg h]
      let β : Fˣ := α ^ r₁.val * (α ^ r₂.val)⁻¹
      have hβd : (β : F) ^ d = 1 := by
        have h1 : β ^ d = 1 := by
          dsimp [β]; rw [mul_pow, inv_pow, ← pow_mul, mul_comm r₁.val, pow_mul, hαd, one_pow,
            ← pow_mul, mul_comm r₂.val, pow_mul, hαd, one_pow, inv_one, mul_one]
        rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
      have hβ1 : (β : F) ≠ 1 := by
        intro h1
        have hβu : β = 1 := Units.ext h1
        have heq : α ^ r₁.val = α ^ r₂.val := mul_inv_eq_one.mp hβu
        have hmod : r₁.val ≡ r₂.val [MOD d] := by
          have h0 : r₁.val ≡ r₂.val [MOD orderOf α] := pow_eq_pow_iff_modEq.mp heq
          rwa [hα_ord] at h0
        apply h
        exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod)
      have hsum_eq :
          ∑ j : Fin d, ((α ^ (r₁.val * j.val) : Fˣ) : F) * ((α⁻¹ ^ (r₂.val * j.val) : Fˣ) : F) =
          ∑ j ∈ Finset.range d, (β : F) ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun j => ((α ^ (r₁.val * j) : Fˣ) : F) *
          ((α⁻¹ ^ (r₂.val * j) : Fˣ) : F))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]
        congr 1
        dsimp only [β, α]
        simp only [mul_pow, inv_pow, ← pow_mul, mul_assoc]
      rw [hsum_eq]
      have hgeom : ((β : F) - 1) * ∑ j ∈ Finset.range d, (β : F) ^ j = (β : F) ^ d - 1 := by
        simpa [mul_comm] using geom_sum_mul (β : F) d
      rw [hβd, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hβ1)
  let dft : (Q × Fin d → F) ≃ₗ[F] (Q × Fin d → F) :=
    { toFun := fun g cj => ∑ r : Fin d, ((α ^ (r.val * cj.2.val) : Fˣ) : F) * g (cj.1, r)
      invFun := fun f cr => ∑ j : Fin d, ((α⁻¹ ^ (cr.2.val * j.val) : Fˣ) : F) * f (cr.1, j)
      map_add' := fun g₁ g₂ => by funext cj; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s g => by
        funext cj
        change ∑ r : Fin d, ((α ^ (r.val * cj.2.val) : Fˣ) : F) * (s * g (cj.1, r)) =
          s * ∑ r : Fin d, ((α ^ (r.val * cj.2.val) : Fˣ) : F) * g (cj.1, r)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      left_inv := fun g => by
        funext ⟨c, r₀⟩
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∑ r : Fin d, ∑ j : Fin d,
            ((α⁻¹ ^ (r₀.val * j.val) : Fˣ) : F) *
              (((α ^ (r.val * j.val) : Fˣ) : F) * g (c, r)) =
            ∑ r : Fin d,
              (∑ j : Fin d, ((α ^ (r.val * j.val) : Fˣ) : F) *
                ((α⁻¹ ^ (r₀.val * j.val) : Fˣ) : F)) * g (c, r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        simp_rw [horth]
        simp
      right_inv := fun f => by
        funext ⟨c, j₀⟩
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∑ j : Fin d, ∑ r : Fin d,
            ((α ^ (r.val * j₀.val) : Fˣ) : F) *
              (((α⁻¹ ^ (r.val * j.val) : Fˣ) : F) * f (c, j)) =
            ∑ j : Fin d,
              (∑ r : Fin d, ((α ^ (j₀.val * r.val) : Fˣ) : F) *
                ((α⁻¹ ^ (j.val * r.val) : Fˣ) : F)) * f (c, j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by rw [mul_comm r.val j₀.val, mul_comm r.val j.val]; ring
        rw [this]
        simp_rw [horth]
        simp }
  let transport : (OrbitSet p k → F) ≃ₗ[F] (Q × Fin d → F) :=
    LinearEquiv.funCongrLeft F F orbEquiv
  let e : (OrbitSet p k → F) ≃ₗ[F] (OrbitSet p k → F) :=
    transport.trans (dft.trans transport.symm)
  let lam : OrbitSet p k → Fˣ := fun q => α ^ (orbEquiv.symm q).2.val
  refine ⟨e, lam, ?_, ?_⟩
  · intro q₀
    funext q
    set cr := orbEquiv.symm q₀
    set cj := orbEquiv.symm q
    have hstep_orb : orbEquiv.symm (step q) =
        (cj.1, ⟨(cj.2.val + 1) % d, Nat.mod_lt _ hd_pos⟩) := by
      apply orbEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hq : q = orbEquiv cj := (Equiv.apply_symm_apply orbEquiv q).symm
      rw [hq]
      change step (step^[cj.2.val] (rep cj.1)) = step^[((cj.2.val + 1) % d)] (rep cj.1)
      rw [← Function.iterate_succ_apply' step cj.2.val (rep cj.1)]
      apply Subtype.ext
      rw [hstep_iter, hstep_iter]
      have hpow : a ^ (cj.2.val + 1) = a ^ ((cj.2.val + 1) % d) := by
        conv_lhs => rw [← Nat.div_add_mod (cj.2.val + 1) d]
        rw [pow_add, pow_mul, had, one_pow, one_mul]
      rw [hpow]
    have he_apply : ∀ (x : OrbitSet p k),
        e (Pi.single q₀ (1 : F)) x =
          if (orbEquiv.symm x).1 = cr.1 then
            ((α ^ (cr.2.val * (orbEquiv.symm x).2.val) : Fˣ) : F)
          else 0 := by
      intro x
      simp only [e, LinearEquiv.trans_apply, transport, LinearEquiv.funCongrLeft_apply,
        dft, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have hsingle : ∀ r : Fin d,
          (Pi.single q₀ (1 : F) : OrbitSet p k → F) (orbEquiv ((orbEquiv.symm x).1, r)) =
            if (orbEquiv.symm x).1 = cr.1 ∧ r = cr.2 then 1 else 0 := by
        intro r
        by_cases h : (orbEquiv.symm x).1 = cr.1 ∧ r = cr.2
        · have heq : orbEquiv ((orbEquiv.symm x).1, r) = q₀ := by
            rw [h.1, h.2]; exact Equiv.apply_symm_apply orbEquiv q₀
          rw [if_pos h, heq, Pi.single_eq_same]
        · have hne : orbEquiv ((orbEquiv.symm x).1, r) ≠ q₀ := by
            intro heq
            apply h
            have h' : ((orbEquiv.symm x).1, r) = cr := by
              have h0 := congr_arg orbEquiv.symm heq
              rwa [Equiv.symm_apply_apply] at h0
            exact ⟨by rw [← h'], by rw [← h']⟩
          rw [if_neg h, Pi.single_eq_of_ne hne]
      have hsum_single :
          ∑ r : Fin d, ((α ^ (r.val * (orbEquiv.symm x).2.val) : Fˣ) : F) *
            ((LinearMap.funLeft F F ⇑orbEquiv) (Pi.single q₀ (1 : F))) ((orbEquiv.symm x).1, r) =
          ∑ r : Fin d, ((α ^ (r.val * (orbEquiv.symm x).2.val) : Fˣ) : F) *
            (if (orbEquiv.symm x).1 = cr.1 ∧ r = cr.2 then 1 else 0) :=
        Finset.sum_congr rfl fun r _ => by rw [show ((LinearMap.funLeft F F ⇑orbEquiv) (Pi.single q₀ (1 : F))) ((orbEquiv.symm x).1, r) = (Pi.single q₀ (1 : F) : OrbitSet p k → F) (orbEquiv ((orbEquiv.symm x).1, r)) from rfl, hsingle r]
      change ∑ r : Fin d, ((α ^ (r.val * (orbEquiv.symm x).2.val) : Fˣ) : F) *
          ((LinearMap.funLeft F F ⇑orbEquiv) (Pi.single q₀ (1 : F))) ((orbEquiv.symm x).1, r) = _
      rw [hsum_single]
      by_cases hc : (orbEquiv.symm x).1 = cr.1
      · simp [hc]
      · simp [hc]
    change e (Pi.single q₀ (1 : F)) (step q) = (lam q₀ : F) * e (Pi.single q₀ (1 : F)) q
    rw [he_apply (step q), he_apply q, hstep_orb]
    have hcj : (orbEquiv.symm q).1 = cj.1 := rfl
    have hcj2 : (orbEquiv.symm q).2 = cj.2 := rfl
    rw [hcj, hcj2]
    by_cases hc : cj.1 = cr.1
    · simp only [hc, ↓reduceIte, lam, cr]
      rw [← Units.val_mul]
      congr 1
      have hpow : α ^ (cr.2.val * ((cj.2.val + 1) % d)) = α ^ (cr.2.val * (cj.2.val + 1)) := by
        have h1 : α ^ ((cj.2.val + 1) % d) = α ^ (cj.2.val + 1) := by
          conv_rhs => rw [← Nat.div_add_mod (cj.2.val + 1) d]
          rw [pow_add, pow_mul, hαd, one_pow, one_mul]
        rw [mul_comm, pow_mul, h1, ← pow_mul, mul_comm]
      rw [hpow, mul_add, mul_one, pow_add, mul_comm]
    · simp [hc]
  · rw [← Fintype.sum_equiv orbEquiv (fun cj => (θ (α ^ cj.2.val) : ℂ)) (fun q => (θ (lam q) : ℂ)) (fun cj => by simp [lam])]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro c _
    have hθ1 : (θ α : ℂ) ≠ 1 := by
      intro h
      have h1 : θ α = 1 := Units.ext h
      have h2 : θ α = θ 1 := by rw [h1, map_one]
      exact hα1 (hθ.1 h2)
    have hθd : (θ α : ℂ) ^ d = 1 := by
      have h1 : (θ α) ^ d = 1 := by rw [← map_pow, hαd, map_one]
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have hsum_eq : ∑ r : Fin d, (θ (α ^ r.val) : ℂ) = ∑ r ∈ Finset.range d, (θ α : ℂ) ^ r := by
      rw [Fin.sum_univ_eq_sum_range (fun r => (θ (α ^ r) : ℂ))]
      refine Finset.sum_congr rfl fun r _ => by simp
    rw [hsum_eq]
    have hgeom : ((θ α : ℂ) - 1) * ∑ r ∈ Finset.range d, (θ α : ℂ) ^ r = (θ α : ℂ) ^ d - 1 := by
      simpa [mul_comm] using geom_sum_mul (θ α : ℂ) d
    rw [hθd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hθ1)

private lemma isBrauerChar_repG {p k m : ℕ} [Fact (Nat.Prime p)]
    (hk : 2 ≤ k) (hm : Odd m) (hpm : p - 1 = 2 ^ k * m)
    {F : Type*} [Field F] [CharP F 2] (θ : Fˣ →* ℂˣ) (hθ : IsBrauerLift θ)
    (ω η : Fˣ) (hω : orderOf ω = p) (hη : orderOf η = m) :
    let hωp : ω ^ p = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
    let nG := Fintype.card (OrbitSet p k)
    let eOrb : OrbitSet p k ≃ Fin nG := Fintype.equivFin (OrbitSet p k)
    let ρ : MullerG p k →* ((Fin nG → F) →ₗ[F] (Fin nG → F)) :=
      (conjEquiv eOrb).toMonoidHom.comp (repG (k := k) ω hωp)
    IsIrrep ρ ∧ IsBrauerCharOf ρ θ (chiG ω θ) := by
  intro hωp nG eOrb ρ
  have hirr_orb := repG_irrep (p := p) (k := k) hk hm hpm ω hω
  let linOrb : (OrbitSet p k → F) ≃ₗ[F] (Fin nG → F) := LinearEquiv.funCongrLeft F F eOrb.symm
  constructor
  · refine ⟨hirr_orb.1, ?_⟩
    intro W hW
    let W' : Submodule F (OrbitSet p k → F) := W.comap linOrb.toLinearMap
    have hW' : ∀ g : MullerG p k, ∀ f ∈ W', repG (k := k) ω hωp g f ∈ W' := by
      intro g f hf
      change linOrb (repG (k := k) ω hωp g f) ∈ W
      have heq : linOrb (repG (k := k) ω hωp g f) = ρ g (linOrb f) := by
        change linOrb (repG (k := k) ω hωp g f) = linOrb (repG (k := k) ω hωp g (linOrb.symm (linOrb f)))
        rw [linOrb.symm_apply_apply]
      rw [heq]
      exact hW g (linOrb f) hf
    rcases hirr_orb.2 W' hW' with hbot | htop
    · left
      rw [eq_bot_iff]
      intro u hu
      have h1 : linOrb.symm u ∈ W' := by
        change linOrb (linOrb.symm u) ∈ W; simpa using hu
      rw [hbot, Submodule.mem_bot] at h1
      have h2 := congr_arg linOrb h1
      simpa using h2
    · right
      rw [eq_top_iff]
      intro u _
      have h1 : linOrb.symm u ∈ W' := by rw [htop]; trivial
      change linOrb (linOrb.symm u) ∈ W at h1
      simpa using h1
  · intro g hreg
    rcases (isTwoRegular_mullerG_iff hk hm hpm g).mp hreg with ⟨hnswap, hab, ham⟩
    by_cases ha1 : g.n.a = 1
    · have hb1 : g.n.b = 1 := hab.symm.trans ha1
      have hn1 : g.n = 1 := MullerN.ext ha1 hb1 hnswap
      refine ⟨LinearEquiv.refl F (Fin nG → F),
        fun idx => ω ^ (dotQE (eOrb.symm idx) g.v).val, ?_, ?_⟩
      · intro idx
        funext j
        change ((ω ^ (dotQE (eOrb.symm j) g.v).val : Fˣ) : F) *
            (Pi.single idx (1 : F) : Fin nG → F) (eOrb (actQ g.n⁻¹ (eOrb.symm j))) =
          ((ω ^ (dotQE (eOrb.symm idx) g.v).val : Fˣ) : F) * (Pi.single idx (1 : F) : Fin nG → F) j
        rw [hn1, inv_one, actQ_one, Equiv.apply_symm_apply]
        by_cases hj : j = idx
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      · unfold chiG
        rw [if_pos ⟨ha1, hb1, hnswap⟩]
        symm
        exact Fintype.sum_equiv eOrb.symm _ _ (fun _ => rfl)
    · have h1sub : (1 : ZMod p) - (g.n.a : ZMod p) ≠ 0 := by
        intro h; apply ha1; apply Units.ext; exact (sub_eq_zero.mp h).symm
      let z : ZMod p × ZMod p :=
        (((1 : ZMod p) - (g.n.a : ZMod p))⁻¹ * g.v.1,
         ((1 : ZMod p) - (g.n.a : ZMod p))⁻¹ * g.v.2)
      let c : MullerG p k := ⟨z, 1⟩
      have hconj_g : c⁻¹ * g * c = ⟨0, g.n⟩ := by
        apply MullerG.ext
        · change (-(actE (1 : MullerN p k)⁻¹ z) + actE (1 : MullerN p k)⁻¹ g.v) +
            actE ((1 : MullerN p k)⁻¹ * g.n) z = 0
          simp only [inv_one, one_mul, actE_one]
          ext
          · simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_zero, actE, hnswap,
              Bool.false_eq_true, ↓reduceIte, z]
            have h1 : (1 - (g.n.a : ZMod p)) * (1 - (g.n.a : ZMod p))⁻¹ = 1 :=
              mul_inv_cancel₀ h1sub
            calc -((1 - (g.n.a : ZMod p))⁻¹ * g.v.1) + g.v.1 +
                  (g.n.a : ZMod p) * ((1 - (g.n.a : ZMod p))⁻¹ * g.v.1)
              = g.v.1 - ((1 - (g.n.a : ZMod p)) * (1 - (g.n.a : ZMod p))⁻¹) * g.v.1 := by ring
              _ = 0 := by rw [h1, one_mul, sub_self]
          · simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_zero, actE, hnswap,
              Bool.false_eq_true, ↓reduceIte, ← hab, z]
            have h1 : (1 - (g.n.a : ZMod p)) * (1 - (g.n.a : ZMod p))⁻¹ = 1 :=
              mul_inv_cancel₀ h1sub
            calc -((1 - (g.n.a : ZMod p))⁻¹ * g.v.2) + g.v.2 +
                  (g.n.a : ZMod p) * ((1 - (g.n.a : ZMod p))⁻¹ * g.v.2)
              = g.v.2 - ((1 - (g.n.a : ZMod p)) * (1 - (g.n.a : ZMod p))⁻¹) * g.v.2 := by ring
              _ = 0 := by rw [h1, one_mul, sub_self]
        · change (1 : MullerN p k)⁻¹ * g.n * 1 = g.n; simp
      have hn_eq : g.n = ⟨g.n.a, g.n.a, false, by simp⟩ := MullerN.ext rfl hab.symm hnswap
      rcases diag_scalar_perm (p := p) (k := k) hm θ hθ η hη ha1 ham with
        ⟨e0, lam0, heig0, hsum0⟩
      let repC : (OrbitSet p k → F) ≃ₗ[F] (OrbitSet p k → F) :=
        { toLinearMap := repG (k := k) ω hωp c
          invFun := repG (k := k) ω hωp c⁻¹
          left_inv := fun f => by
            have := congr_fun (congr_arg DFunLike.coe ((repG (k := k) ω hωp).map_mul c⁻¹ c)) f
            rw [inv_mul_cancel, map_one] at this
            exact this.symm
          right_inv := fun f => by
            have := congr_fun (congr_arg DFunLike.coe ((repG (k := k) ω hωp).map_mul c c⁻¹)) f
            rw [mul_inv_cancel, map_one] at this
            exact this.symm }
      let eFin : (Fin nG → F) ≃ₗ[F] (Fin nG → F) :=
        linOrb.symm.trans (e0.trans (repC.trans linOrb))
      refine ⟨eFin, fun idx => lam0 (eOrb.symm idx), ?_, ?_⟩
      · intro idx
        set q := eOrb.symm idx
        have hsingle : linOrb.symm (Pi.single idx (1 : F)) = Pi.single q (1 : F) := by
          funext x
          change (Pi.single idx (1 : F) : Fin nG → F) (eOrb x) = (Pi.single q (1 : F) : OrbitSet p k → F) x
          by_cases hx : x = q
          · subst hx; simp [q]
          · have hne : eOrb x ≠ idx :=
              fun h => hx (by dsimp [q]; rw [← h, Equiv.symm_apply_apply])
            simp [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hne]
        have hrep0 : repG (k := k) ω hωp ⟨0, g.n⟩ (e0 (Pi.single q 1)) =
            (lam0 q : F) • e0 (Pi.single q 1) := by
          have heq := heig0 q
          have hfun : ∀ f : OrbitSet p k → F,
              repG (k := k) ω hωp ⟨0, g.n⟩ f =
                fun r => f (actQ (⟨g.n.a, g.n.a, false, by simp⟩ : MullerN p k)⁻¹ r) := by
            intro f; funext r
            change ((ω ^ (dotQE r 0).val : Fˣ) : F) * f (actQ g.n⁻¹ r) = _
            have h0 : dotQE r 0 = 0 := by simp [dotQE]
            rw [h0, zpow_zmod_zero, Units.val_one, one_mul, hn_eq]
          rw [hfun]
          exact heq
        have hconj_rep : repG (k := k) ω hωp g (repC (e0 (Pi.single q 1))) =
            repC (repG (k := k) ω hωp ⟨0, g.n⟩ (e0 (Pi.single q 1))) := by
          have hg_eq : g * c = c * ⟨0, g.n⟩ := by
            rw [← hconj_g, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
          have hmul := congr_fun (congr_arg DFunLike.coe
            ((repG (k := k) ω hωp).map_mul g c)) (e0 (Pi.single q 1))
          have hmul2 := congr_fun (congr_arg DFunLike.coe
            ((repG (k := k) ω hωp).map_mul c ⟨0, g.n⟩)) (e0 (Pi.single q 1))
          rw [hg_eq] at hmul
          exact hmul.symm.trans hmul2
        simp only [eFin, LinearEquiv.trans_apply, hsingle]
        have hρ_lin : ∀ v : OrbitSet p k → F, ρ g (linOrb v) = linOrb (repG (k := k) ω hωp g v) := by
          intro v
          change linOrb (repG (k := k) ω hωp g (linOrb.symm (linOrb v))) = linOrb (repG (k := k) ω hωp g v)
          rw [linOrb.symm_apply_apply]
        rw [hρ_lin, hconj_rep, hrep0, map_smul, map_smul]
      · unfold chiG
        rw [if_neg (fun h => ha1 h.1)]
        exact (Fintype.sum_equiv eOrb.symm (fun idx => (θ (lam0 (eOrb.symm idx)) : ℂ)) (fun q => (θ (lam0 q) : ℂ)) (fun _ => rfl)).trans hsum0 |>.symm

/-! ### Section 6: Irreducible `F`-representations of `mullerH ≅ D_{2p}`, `μ`, and restriction -/

private def repH0 {p k : ℕ} {F : Type*} [Field F] :
    mullerH p k →* ((Fin 1 → F) →ₗ[F] (Fin 1 → F)) := 1

private lemma isRealBrauer_mu0 {p k : ℕ} {F : Type*} [Field F] (θ : Fˣ →* ℂˣ) :
    IsRealTwoBrauerChar θ (fun _ : mullerH p k => (1 : ℂ)) := by
  refine ⟨⟨1, repH0, ?_, ?_⟩, fun _ _ => map_one _⟩
  · refine ⟨Nat.zero_lt_one, fun W _ => ?_⟩
    by_cases hbot : W = ⊥
    · left; exact hbot
    · right
      have hne : ∃ v ∈ W, v ≠ 0 := by
        by_contra h; push Not at h; apply hbot; rw [eq_bot_iff]
        intro v hv; exact (Submodule.mem_bot F).mpr (h v hv)
      rcases hne with ⟨v, hvW, hv0⟩
      have hv00 : v 0 ≠ 0 := fun h => hv0 (funext fun i => by fin_cases i; exact h)
      rw [eq_top_iff]
      intro u _
      have hu : u = (u 0 * (v 0)⁻¹) • v := by
        funext i; fin_cases i; simp [mul_assoc, inv_mul_cancel₀ hv00]
      rw [hu]; exact W.smul_mem _ hvW
  · intro h _
    refine ⟨LinearEquiv.refl F (Fin 1 → F), fun _ => 1, ?_, ?_⟩
    · intro k; simp [repH0]
    · simp

private def repH2 {p k : ℕ} [NeZero p] {F : Type*} [Field F]
    (ω : Fˣ) (hωp : ω ^ p = 1) (c : ℕ) :
    mullerH p k →* ((Fin 2 → F) →ₗ[F] (Fin 2 → F)) where
  toFun h :=
    { toFun := fun f idx =>
        if h.val.n.swap then
          if idx = 0 then ((ω ^ ((c : ZMod p) * h.val.v.1).val : Fˣ) : F) * f 1
          else ((ω ^ (-((c : ZMod p) * h.val.v.1)).val : Fˣ) : F) * f 0
        else
          if idx = 0 then ((ω ^ ((c : ZMod p) * h.val.v.1).val : Fˣ) : F) * f 0
          else ((ω ^ (-((c : ZMod p) * h.val.v.1)).val : Fˣ) : F) * f 1
      map_add' := fun f₁ f₂ => by
        funext idx; dsimp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun s f => by
        funext idx; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  map_one' := by
    apply LinearMap.ext; intro f; funext idx
    have h1s : ((1 : mullerH p k).val.n.swap) = false := rfl
    have h1v : ((1 : mullerH p k).val.v.1) = 0 := rfl
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
    rw [h1s, h1v]
    fin_cases idx <;> simp
  map_mul' h₁ h₂ := by
    apply LinearMap.ext; intro f; funext idx
    have hv1 : (h₁ * h₂).val.v.1 =
        if h₁.val.n.swap then h₁.val.v.1 - h₂.val.v.1 else h₁.val.v.1 + h₂.val.v.1 := by
      change (h₁.val.v + actE h₁.val.n h₂.val.v).1 = _
      have h1a := h₁.property.2.1
      have h2v : h₂.val.v.2 = -h₂.val.v.1 := eq_neg_of_add_eq_zero_right h₂.property.1
      cases hs1 : h₁.val.n.swap <;>
        simp [actE, hs1, h1a, h2v, sub_eq_add_neg]
    have hsw : (h₁ * h₂).val.n.swap = (h₁.val.n.swap != h₂.val.n.swap) := by
      change (mullerNMul h₁.val.n h₂.val.n).swap = _
      cases h1s : h₁.val.n.swap <;> cases h2s : h₂.val.n.swap <;> simp [mullerNMul, h1s, h2s]
    change (if (h₁ * h₂).val.n.swap then
      if idx = 0 then ((ω ^ ((c : ZMod p) * (h₁ * h₂).val.v.1).val : Fˣ) : F) * f 1
      else ((ω ^ (-((c : ZMod p) * (h₁ * h₂).val.v.1)).val : Fˣ) : F) * f 0
    else
      if idx = 0 then ((ω ^ ((c : ZMod p) * (h₁ * h₂).val.v.1).val : Fˣ) : F) * f 0
      else ((ω ^ (-((c : ZMod p) * (h₁ * h₂).val.v.1)).val : Fˣ) : F) * f 1) =
    (if h₁.val.n.swap then
      if idx = 0 then ((ω ^ ((c : ZMod p) * h₁.val.v.1).val : Fˣ) : F) *
        (if h₂.val.n.swap then ((ω ^ (-((c : ZMod p) * h₂.val.v.1)).val : Fˣ) : F) * f 0
         else ((ω ^ (-((c : ZMod p) * h₂.val.v.1)).val : Fˣ) : F) * f 1)
      else ((ω ^ (-((c : ZMod p) * h₁.val.v.1)).val : Fˣ) : F) *
        (if h₂.val.n.swap then ((ω ^ ((c : ZMod p) * h₂.val.v.1).val : Fˣ) : F) * f 1
         else ((ω ^ ((c : ZMod p) * h₂.val.v.1).val : Fˣ) : F) * f 0)
    else
      if idx = 0 then ((ω ^ ((c : ZMod p) * h₁.val.v.1).val : Fˣ) : F) *
        (if h₂.val.n.swap then ((ω ^ ((c : ZMod p) * h₂.val.v.1).val : Fˣ) : F) * f 1
         else ((ω ^ ((c : ZMod p) * h₂.val.v.1).val : Fˣ) : F) * f 0)
      else ((ω ^ (-((c : ZMod p) * h₁.val.v.1)).val : Fˣ) : F) *
        (if h₂.val.n.swap then ((ω ^ (-((c : ZMod p) * h₂.val.v.1)).val : Fˣ) : F) * f 0
         else ((ω ^ (-((c : ZMod p) * h₂.val.v.1)).val : Fˣ) : F) * f 1))
    rw [hsw, hv1]
    cases hs1 : h₁.val.n.swap <;> cases hs2 : h₂.val.n.swap <;> fin_cases idx <;>
      simp only [Bool.false_eq_true, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
        Fin.isValue, ↓reduceIte,
        ← mul_assoc, ← Units.val_mul, ← zpow_zmod_add ω hωp] <;>
      split_ifs <;>
      (congr 1; congr 1; congr 1; congr 1; simp only [mul_add, mul_neg, neg_add, sub_eq_add_neg, neg_neg])

private def muH {p k : ℕ} [NeZero p] {F : Type*} [Field F]
    (ω : Fˣ) (θ : Fˣ →* ℂˣ) (i : Fin ((p - 1) / 2 + 1)) (h : mullerH p k) : ℂ :=
  if i.val = 0 then 1
  else
    (θ (ω ^ ((i.val : ZMod p) * h.val.v.1).val) : ℂ) +
    (θ (ω ^ (-((i.val : ZMod p) * h.val.v.1)).val) : ℂ)

private lemma isRealBrauer_muH {p k m : ℕ} [Fact (Nat.Prime p)]
    (hk : 2 ≤ k) (hm : Odd m) (hpm : p - 1 = 2 ^ k * m)
    {F : Type*} [Field F] [CharP F 2] (θ : Fˣ →* ℂˣ) (hθ : IsBrauerLift θ)
    (ω : Fˣ) (hω : orderOf ω = p) (i : Fin ((p - 1) / 2 + 1)) :
    IsRealTwoBrauerChar θ (muH (k := k) ω θ i) := by
  have hωp : ω ^ p = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
  by_cases hi0 : i.val = 0
  · have hfun : muH (k := k) ω θ i = fun _ => (1 : ℂ) := by
      funext h; simp [muH, hi0]
    rw [hfun]; exact isRealBrauer_mu0 θ
  · refine ⟨⟨2, repH2 ω hωp i.val, ?_, ?_⟩, ?_⟩
    · refine ⟨by norm_num, fun W hW => ?_⟩
      by_cases hbot : W = ⊥
      · left; exact hbot
      · right
        have hne : ∃ v ∈ W, v ≠ 0 := by
          by_contra h; push Not at h; apply hbot; rw [eq_bot_iff]
          intro v hv; exact (Submodule.mem_bot F).mpr (h v hv)
        rcases hne with ⟨v, hvW, hv0⟩
        let gx : mullerH p k := ⟨⟨(1, -1), 1⟩, ⟨by simp, rfl, rfl⟩⟩
        let gt : mullerH p k := ⟨⟨0, ⟨1, 1, true, by simp⟩⟩, ⟨by simp, rfl, rfl⟩⟩
        have hne_eig : ((ω ^ ((i.val : ZMod p) * 1).val : Fˣ) : F) ≠
            ((ω ^ (-((i.val : ZMod p) * 1)).val : Fˣ) : F) := by
          intro heq
          have hu : ω ^ ((i.val : ZMod p) * 1).val = ω ^ (-((i.val : ZMod p) * 1)).val :=
            Units.ext heq
          have h2 : ω ^ ((2 * i.val : ℕ) : ZMod p).val = 1 := by
            have hmul : ((2 * i.val : ℕ) : ZMod p) = (i.val : ZMod p) * 1 + (i.val : ZMod p) * 1 := by
              push_cast; ring
            rw [hmul, zpow_zmod_add ω hωp]
            nth_rw 1 [hu]
            rw [← zpow_zmod_add ω hωp, neg_add_cancel, zpow_zmod_zero]
          have hdvd : p ∣ ((2 * i.val : ℕ) : ZMod p).val := by
            have h0 := orderOf_dvd_of_pow_eq_one h2; rwa [hω] at h0
          have hlt : 2 * i.val < p := by omega
          have hval : ((2 * i.val : ℕ) : ZMod p).val = 2 * i.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [hval] at hdvd
          have hpos : 0 < 2 * i.val := by omega
          exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
        set lam0 : F := ((ω ^ ((i.val : ZMod p) * 1).val : Fˣ) : F)
        set lam1 : F := ((ω ^ (-((i.val : ZMod p) * 1)).val : Fˣ) : F)
        have hgv : repH2 ω hωp i.val gx v = ![lam0 * v 0, lam1 * v 1] := by
          have h1s : (1 : MullerN p k).swap = false := rfl
          funext idx; fin_cases idx <;> simp [repH2, gx, h1s, lam0, lam1]
        have he0_mem : ((lam0 - lam1) * v 0) • Pi.single (0 : Fin 2) (1 : F) ∈ W := by
          have h1 : repH2 ω hωp i.val gx v - lam1 • v ∈ W :=
            W.sub_mem (hW gx v hvW) (W.smul_mem lam1 hvW)
          have heq : repH2 ω hωp i.val gx v - lam1 • v =
              ((lam0 - lam1) * v 0) • Pi.single (0 : Fin 2) (1 : F) := by
            rw [hgv]; funext idx; fin_cases idx <;> simp [sub_mul]
          rwa [← heq]
        have he1_mem : ((lam1 - lam0) * v 1) • Pi.single (1 : Fin 2) (1 : F) ∈ W := by
          have h1 : repH2 ω hωp i.val gx v - lam0 • v ∈ W :=
            W.sub_mem (hW gx v hvW) (W.smul_mem lam0 hvW)
          have heq : repH2 ω hωp i.val gx v - lam0 • v =
              ((lam1 - lam0) * v 1) • Pi.single (1 : Fin 2) (1 : F) := by
            rw [hgv]; funext idx; fin_cases idx <;> simp [sub_mul]
          rwa [← heq]
        have hswap01 : repH2 ω hωp i.val gt (Pi.single (0 : Fin 2) (1 : F)) =
            Pi.single (1 : Fin 2) (1 : F) := by
          funext idx; fin_cases idx <;> simp [repH2, gt]
        have hswap10 : repH2 ω hωp i.val gt (Pi.single (1 : Fin 2) (1 : F)) =
            Pi.single (0 : Fin 2) (1 : F) := by
          funext idx; fin_cases idx <;> simp [repH2, gt]
        have hboth : Pi.single (0 : Fin 2) (1 : F) ∈ W ∧ Pi.single (1 : Fin 2) (1 : F) ∈ W := by
          by_cases h0 : v 0 ≠ 0
          · have hcoef : (lam0 - lam1) * v 0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne_eig) h0
            have hmem0 : Pi.single (0 : Fin 2) (1 : F) ∈ W := by
              have := W.smul_mem ((lam0 - lam1) * v 0)⁻¹ he0_mem
              rwa [smul_smul, inv_mul_cancel₀ hcoef, one_smul] at this
            exact ⟨hmem0, hswap01 ▸ hW gt _ hmem0⟩
          · push Not at h0
            have h1 : v 1 ≠ 0 := by
              intro h1'; apply hv0; funext idx; fin_cases idx <;> assumption
            have hcoef : (lam1 - lam0) * v 1 ≠ 0 :=
              mul_ne_zero (sub_ne_zero.mpr hne_eig.symm) h1
            have hmem1 : Pi.single (1 : Fin 2) (1 : F) ∈ W := by
              have := W.smul_mem ((lam1 - lam0) * v 1)⁻¹ he1_mem
              rwa [smul_smul, inv_mul_cancel₀ hcoef, one_smul] at this
            exact ⟨hswap10 ▸ hW gt _ hmem1, hmem1⟩
        rw [eq_top_iff]
        intro u _
        have hu : u = u 0 • Pi.single (0 : Fin 2) (1 : F) + u 1 • Pi.single (1 : Fin 2) (1 : F) := by
          funext idx; fin_cases idx <;> simp
        rw [hu]
        exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)
    · intro h hreg
      have hsw : h.val.n.swap = false := (isTwoRegular_mullerH_iff hk hm hpm h).mp hreg
      refine ⟨LinearEquiv.refl F (Fin 2 → F),
        ![ω ^ ((i.val : ZMod p) * h.val.v.1).val, ω ^ (-((i.val : ZMod p) * h.val.v.1)).val],
        ?_, ?_⟩
      · intro idx
        fin_cases idx <;> funext j <;> fin_cases j <;> simp [repH2, hsw]
      · simp [muH, hi0, Fin.sum_univ_two]
    · intro h _
      simp only [muH, if_neg hi0, map_add, hθ.2]
      rw [zpow_zmod_neg ω hωp, map_inv, inv_inv, add_comm]

private lemma muH_linear_independent {p k m : ℕ} [Fact (Nat.Prime p)]
    (hk : 2 ≤ k) (hm : Odd m) (hpm : p - 1 = 2 ^ k * m)
    {F : Type*} [Field F] (θ : Fˣ →* ℂˣ) (hθ : IsBrauerLift θ)
    (ω : Fˣ) (hω : orderOf ω = p)
    (a : Fin ((p - 1) / 2 + 1) → ℂ)
    (hsum : ∀ h : mullerH p k, IsTwoRegular h → ∑ i, a i * muH ω θ i h = 0) :
    ∀ i, a i = 0 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hωp : ω ^ p = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
  set ζ : ℂ := (θ ω : ℂ)
  have hζp : ζ ^ p = 1 := by
    have h1 : (θ ω) ^ p = 1 := by rw [← map_pow, hωp, map_one]
    change ((θ ω : ℂˣ) : ℂ) ^ p = 1
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h1 : θ ω = θ 1 := by rw [map_one]; exact Units.ext h
    have h2 : ω = 1 := hθ.1 h1
    rw [h2, orderOf_one] at hω
    exact absurd hω.symm hp_prime.ne_one
  have hx_eq : ∀ x : ZMod p,
      a 0 + ∑ j : Fin ((p - 1) / 2),
        a j.succ * (ζ ^ ((j.val + 1 : ZMod p) * x).val + ζ ^ (-((j.val + 1 : ZMod p) * x)).val) = 0 := by
    intro x
    let hx : mullerH p k := ⟨⟨(x, -x), 1⟩, ⟨by simp, rfl, rfl⟩⟩
    have hreg : IsTwoRegular hx := (isTwoRegular_mullerH_iff hk hm hpm hx).mpr rfl
    have h0 := hsum hx hreg
    rw [Fin.sum_univ_succ] at h0
    have hmu0 : muH (k := k) ω θ 0 hx = 1 := by simp [muH]
    rw [hmu0, mul_one] at h0
    refine Eq.trans ?_ h0
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [muH, hx, ζ]
  have horth : ∀ (d : ℕ) (hd : d ≤ (p - 1) / 2),
      ∑ x : ZMod p, ζ ^ (-((d : ZMod p) * x)).val *
        (a 0 + ∑ j : Fin ((p - 1) / 2),
          a j.succ * (ζ ^ ((j.val + 1 : ZMod p) * x).val +
            ζ ^ (-((j.val + 1 : ZMod p) * x)).val)) =
      (p : ℂ) * a ⟨d, Nat.lt_succ_of_le hd⟩ := by
    intro d hd
    have hdist :
        ∑ x : ZMod p, ζ ^ (-((d : ZMod p) * x)).val *
          (a 0 + ∑ j : Fin ((p - 1) / 2),
            a j.succ * (ζ ^ ((j.val + 1 : ZMod p) * x).val +
              ζ ^ (-((j.val + 1 : ZMod p) * x)).val)) =
        a 0 * (∑ x : ZMod p, ζ ^ (-((d : ZMod p) * x)).val) +
        ∑ j : Fin ((p - 1) / 2), a j.succ *
          ((∑ x : ZMod p, ζ ^ (((j.val + 1 : ZMod p) - (d : ZMod p)) * x).val) +
           (∑ x : ZMod p, ζ ^ ((-(j.val + 1 : ZMod p) - (d : ZMod p)) * x).val)) := by
      have hsplit1 :
          ∑ x : ZMod p, ζ ^ (-((d : ZMod p) * x)).val *
            (a 0 + ∑ j : Fin ((p - 1) / 2),
              a j.succ * (ζ ^ ((j.val + 1 : ZMod p) * x).val +
                ζ ^ (-((j.val + 1 : ZMod p) * x)).val)) =
          (∑ x : ZMod p, ζ ^ (-((d : ZMod p) * x)).val * a 0) +
          (∑ x : ZMod p, ζ ^ (-((d : ZMod p) * x)).val *
            ∑ j : Fin ((p - 1) / 2),
              a j.succ * (ζ ^ ((j.val + 1 : ZMod p) * x).val +
                ζ ^ (-((j.val + 1 : ZMod p) * x)).val)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => mul_add _ _ _
      rw [hsplit1]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      · have hmul_in :
            ∑ x : ZMod p, ζ ^ (-((d : ZMod p) * x)).val *
              ∑ j : Fin ((p - 1) / 2), a j.succ *
                (ζ ^ ((j.val + 1 : ZMod p) * x).val + ζ ^ (-((j.val + 1 : ZMod p) * x)).val) =
            ∑ x : ZMod p, ∑ j : Fin ((p - 1) / 2),
              ζ ^ (-((d : ZMod p) * x)).val * (a j.succ *
                (ζ ^ ((j.val + 1 : ZMod p) * x).val + ζ ^ (-((j.val + 1 : ZMod p) * x)).val)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
        rw [hmul_in, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ζ ^ (-((d : ZMod p) * x)).val * ζ ^ ((j.val + 1 : ZMod p) * x).val =
            ζ ^ (((j.val + 1 : ZMod p) - (d : ZMod p)) * x).val := by
          rw [← zpow_zmod_add ζ hζp]; congr 1; apply congr_arg ZMod.val; ring
        have h2 : ζ ^ (-((d : ZMod p) * x)).val * ζ ^ (-((j.val + 1 : ZMod p) * x)).val =
            ζ ^ ((-(j.val + 1 : ZMod p) - (d : ZMod p)) * x).val := by
          rw [← zpow_zmod_add ζ hζp]; congr 1; apply congr_arg ZMod.val; ring
        rw [mul_left_comm, mul_add, h1, h2]
    rw [hdist]
    have hsum_neg : ∀ j : Fin ((p - 1) / 2),
        ∑ x : ZMod p, ζ ^ ((-(j.val + 1 : ZMod p) - (d : ZMod p)) * x).val = 0 := by
      intro j
      apply sum_zmod_pow_eq_zero ζ hζp hζ1
      intro h0
      have hsum_p : ((j.val + 1 + d : ℕ) : ZMod p) = 0 := by
        have hneg : -((j.val + 1 + d : ℕ) : ZMod p) = 0 := by
          calc -((j.val + 1 + d : ℕ) : ZMod p)
              = -(j.val + 1 : ZMod p) - (d : ZMod p) := by push_cast; ring
            _ = 0 := h0
        exact neg_eq_zero.mp hneg
      have hdvd : p ∣ j.val + 1 + d := (ZMod.natCast_eq_zero_iff _ _).mp hsum_p
      have hpos : 0 < j.val + 1 + d := by omega
      have hlt : j.val + 1 + d < p := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    simp only [hsum_neg, add_zero]
    by_cases hd0 : d = 0
    · subst hd0
      have h0_sum : ∑ x : ZMod p, ζ ^ (-((0 : ZMod p) * x)).val = (p : ℂ) := by
        simp [ZMod.card]
      have hj_zero : ∀ j : Fin ((p - 1) / 2),
          ∑ x : ZMod p, ζ ^ (((j.val + 1 : ZMod p) - (0 : ZMod p)) * x).val = 0 := by
        intro j
        apply sum_zmod_pow_eq_zero ζ hζp hζ1
        rw [sub_zero]
        intro h0
        have hcast : ((j.val + 1 : ℕ) : ZMod p) = 0 := by simpa using h0
        have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      simp only [Nat.cast_zero, h0_sum, hj_zero, mul_zero, Finset.sum_const_zero, add_zero]
      rw [mul_comm]; rfl
    · have h0_zero : ∑ x : ZMod p, ζ ^ (-((d : ZMod p) * x)).val = 0 := by
        have : ∀ x : ZMod p, -((d : ZMod p) * x) = (-(d : ZMod p)) * x := fun x => by ring
        simp_rw [this]
        apply sum_zmod_pow_eq_zero ζ hζp hζ1
        intro h0
        have hcast : (d : ZMod p) = 0 := neg_eq_zero.mp h0
        have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      rw [h0_zero, mul_zero, zero_add]
      let j₀ : Fin ((p - 1) / 2) := ⟨d - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj0_eq : (j₀.val + 1 : ZMod p) - (d : ZMod p) = 0 := by
          have : j₀.val + 1 = d := by dsimp [j₀]; omega
          rw [← Nat.cast_add_one, this, sub_self]
        have hsum_p : ∑ x : ZMod p, ζ ^ (((j₀.val + 1 : ZMod p) - (d : ZMod p)) * x).val = (p : ℂ) := by
          simp [hj0_eq, ZMod.card]
        rw [hsum_p, mul_comm]
        congr 1
        exact congr_arg a (Fin.ext (by dsimp [j₀]; omega))
      · intro j _ hne
        have hj_zero : ∑ x : ZMod p, ζ ^ (((j.val + 1 : ZMod p) - (d : ZMod p)) * x).val = 0 := by
          apply sum_zmod_pow_eq_zero ζ hζp hζ1
          intro h0
          have hne_nat : j.val + 1 ≠ d := fun heq => hne (Fin.ext (by dsimp [j₀]; omega))
          rcases lt_or_gt_of_ne hne_nat with hlt | hgt
          · have hcast : ((d - (j.val + 1) : ℕ) : ZMod p) = 0 := by
              rw [Nat.cast_sub (le_of_lt hlt), Nat.cast_add_one]
              calc (d : ZMod p) - ((j.val : ZMod p) + 1)
                  = -(((j.val : ZMod p) + 1) - (d : ZMod p)) := by ring
                _ = 0 := by rw [h0, neg_zero]
            have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
            exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
          · have hcast : ((j.val + 1 - d : ℕ) : ZMod p) = 0 := by
              rw [Nat.cast_sub (le_of_lt hgt), Nat.cast_add_one]
              exact h0
            have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
            exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        rw [hj_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  intro i
  have h1 := horth i.val (by omega)
  have h2 : ∑ x : ZMod p, ζ ^ (-((i.val : ZMod p) * x)).val *
      (a 0 + ∑ j : Fin ((p - 1) / 2),
        a j.succ * (ζ ^ ((j.val + 1 : ZMod p) * x).val +
          ζ ^ (-((j.val + 1 : ZMod p) * x)).val)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _; rw [hx_eq x, mul_zero]
  rw [h2] at h1
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  exact (mul_eq_zero.mp h1.symm).resolve_left hpC

private lemma chiG_restrict_mullerH {p k m : ℕ} [Fact (Nat.Prime p)]
    (hk : 2 ≤ k) (hm : Odd m) (hpm : p - 1 = 2 ^ k * m)
    {F : Type*} [Field F] (θ : Fˣ →* ℂˣ) (ω : Fˣ)
    (h : mullerH p k) (hreg : IsTwoRegular h) :
    chiG ω θ h.val =
      ((p - 1 : ℕ) : ℂ) * muH ω θ 0 h +
      ((2 ^ k - 1 : ℕ) : ℂ) * ∑ j : Fin ((p - 1) / 2), muH ω θ j.succ h := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := by
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rcases hm with ⟨r, rfl⟩
    have : 4 ≤ 2 ^ k * (2 * r + 1) := by nlinarith
    exact hp_prime.odd_of_ne_two (by omega)
  have hsw : h.val.n.swap = false := (isTwoRegular_mullerH_iff hk hm hpm h).mp hreg
  have hna := h.property.2.1
  have hnb := h.property.2.2
  have hv2 : h.val.v.2 = -h.val.v.1 := eq_neg_of_add_eq_zero_right h.property.1
  set x : ZMod p := h.val.v.1
  have hchi : chiG ω θ h.val =
      ∑ b : (ZMod p)ˣ, ∑ r : {r : (ZMod p)ˣ // r ^ (2 ^ k) = 1},
        (θ (ω ^ (((r.val : ZMod p) - 1) * (b : ZMod p) * x).val) : ℂ) := by
    unfold chiG
    rw [if_pos ⟨hna, hnb, hsw⟩]
    rw [← Fintype.sum_equiv (orbitEquiv p k).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
    have hdot : dotQE ((orbitEquiv p k).symm (b, r)) h.val.v = ((r.val : ZMod p) - 1) * (b : ZMod p) * x := by
      simp only [orbitEquiv, Equiv.coe_fn_symm_mk, dotQE, Units.val_mul, hv2, x]
      ring
    rw [hdot]
  rw [hchi, Finset.sum_comm]
  let r1 : {r : (ZMod p)ˣ // r ^ (2 ^ k) = 1} := ⟨1, one_pow _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1)]
  have hterm1 : ∑ b : (ZMod p)ˣ, (θ (ω ^ (((r1.val : ZMod p) - 1) * (b : ZMod p) * x).val) : ℂ) =
      ((p - 1 : ℕ) : ℂ) * muH ω θ 0 h := by
    simp [r1, muH, ZMod.card_units p]
  rw [hterm1]
  congr 1
  have hsum_units :
      ∑ u : (ZMod p)ˣ, (θ (ω ^ ((u : ZMod p) * x).val) : ℂ) =
      ∑ j : Fin ((p - 1) / 2), muH ω θ j.succ h := by
    let eU : Fin ((p - 1) / 2) × Bool ≃ (ZMod p)ˣ :=
      Equiv.ofBijective (fun jb =>
        let c : ZMod p := (jb.1.val + 1 : ℕ)
        have hc : c ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        if jb.2 then Units.mk0 (-c) (neg_ne_zero.mpr hc) else Units.mk0 c hc) (by
        have hcard_eq : Fintype.card (Fin ((p - 1) / 2) × Bool) = Fintype.card (ZMod p)ˣ := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card_units p]
          rcases hp_odd with ⟨r, hr⟩; omega
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard_eq⟩
        rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
        have hval := congr_arg Units.val heq
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Units.val_mk0] at hval
        · have h1 : (j₁.val + 1 : ℕ) % p = (j₂.val + 1 : ℕ) % p := by
            have h0 := congr_arg ZMod.val hval
            rwa [ZMod.val_natCast, ZMod.val_natCast] at h0
          have hj1 := j₁.isLt; have hj2 := j₂.isLt; have hp1 := hp_prime.one_lt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          exact Prod.ext (Fin.ext (Nat.add_right_cancel h1)) rfl
        · exfalso
          have hsum0 : ((j₁.val + 1 + (j₂.val + 1) : ℕ) : ZMod p) = 0 := by
            calc ((j₁.val + 1 + (j₂.val + 1) : ℕ) : ZMod p)
                = ((j₁.val + 1 : ℕ) : ZMod p) + ((j₂.val + 1 : ℕ) : ZMod p) := by push_cast; ring
              _ = -((j₂.val + 1 : ℕ) : ZMod p) + ((j₂.val + 1 : ℕ) : ZMod p) := by rw [hval]
              _ = 0 := neg_add_cancel _
          have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        · exfalso
          have hsum0 : ((j₁.val + 1 + (j₂.val + 1) : ℕ) : ZMod p) = 0 := by
            calc ((j₁.val + 1 + (j₂.val + 1) : ℕ) : ZMod p)
                = ((j₁.val + 1 : ℕ) : ZMod p) + ((j₂.val + 1 : ℕ) : ZMod p) := by push_cast; ring
              _ = ((j₁.val + 1 : ℕ) : ZMod p) + -((j₁.val + 1 : ℕ) : ZMod p) := by rw [← hval]
              _ = 0 := add_neg_cancel _
          have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        · have h1' : ((j₁.val + 1 : ℕ) : ZMod p) = ((j₂.val + 1 : ℕ) : ZMod p) := neg_inj.mp hval
          have h1 : (j₁.val + 1 : ℕ) % p = (j₂.val + 1 : ℕ) % p := by
            have h0 := congr_arg ZMod.val h1'
            rwa [ZMod.val_natCast, ZMod.val_natCast] at h0
          have hj1 := j₁.isLt; have hj2 := j₂.isLt; have hp1 := hp_prime.one_lt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          exact Prod.ext (Fin.ext (Nat.add_right_cancel h1)) rfl)
    rw [← Fintype.sum_equiv eU _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, add_comm]
    simp only [eU, Equiv.ofBijective_apply, Bool.false_eq_true, ↓reduceIte, Units.val_mk0,
      muH, Fin.val_succ, Nat.succ_ne_zero, Nat.cast_add, Nat.cast_one]
    have hneg : (-((j.val : ZMod p) + 1)) * x = -(((j.val : ZMod p) + 1) * h.val.v.1) := by
      dsimp [x]; ring
    rw [hneg]
  have hterm_ne : ∀ r ∈ Finset.univ.erase r1,
      ∑ b : (ZMod p)ˣ, (θ (ω ^ (((r.val : ZMod p) - 1) * (b : ZMod p) * x).val) : ℂ) =
      ∑ j : Fin ((p - 1) / 2), muH ω θ j.succ h := by
    intro r hr
    have hr1 : (r.val : ZMod p) - 1 ≠ 0 := by
      intro h0
      apply (Finset.mem_erase.mp hr).1
      apply Subtype.ext; apply Units.ext
      exact sub_eq_zero.mp h0
    let u0 : (ZMod p)ˣ := Units.mk0 ((r.val : ZMod p) - 1) hr1
    rw [← hsum_units]
    refine Fintype.sum_equiv (Equiv.mulLeft u0) _ _ fun b => ?_
    simp [u0]
  rw [Finset.sum_congr rfl hterm_ne, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ r1), Finset.card_univ,
    card_pow_two_pow_eq hm hpm, nsmul_eq_mul]

/-! ### Section 7: Proof of Part 2 (Jürgen Müller's infinite family) -/

private lemma part2 :
    ∀ (p k m : ℕ), Nat.Prime p → 2 ≤ k → Odd m → p - 1 = 2 ^ k * m →
      ∀ (F : Type) [Field F] [CharP F 2] (θ : Fˣ →* ℂˣ), IsBrauerLift θ →
      ∀ (ω η : Fˣ), orderOf ω = p → orderOf η = m →
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Subgroup G) (_ : Fintype H)
        (χ : G → ℂ) (μ : Fin ((p - 1) / 2 + 1) → H → ℂ),
        Fintype.card G = 2 * 2 ^ k * (p - 1) * p ^ 2 ∧
        Fintype.card H = 2 * p ∧
        IsSubnormal H ∧
        IsRealTwoBrauerChar θ χ ∧
        χ 1 = (2 ^ k * (p - 1) : ℂ) ∧
        (∀ i, IsRealTwoBrauerChar θ (μ i)) ∧
        (∀ h : H, IsTwoRegular h → μ 0 h = 1) ∧
        (∀ c : Fin ((p - 1) / 2 + 1) → ℂ,
          (∀ h : H, IsTwoRegular h → ∑ i, c i * μ i h = 0) → ∀ i, c i = 0) ∧
        (∀ h : H, IsTwoRegular h →
          χ h = ((p - 1 : ℕ) : ℂ) * μ 0 h +
            ((2 ^ k - 1 : ℕ) : ℂ) * ∑ j : Fin ((p - 1) / 2), μ j.succ h) ∧
        Odd (2 ^ k - 1) ∧ 3 ≤ 2 ^ k - 1 := by
  intro p k m hp hk hm hpm F _ _ θ hθ ω η hω hη
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hωp : ω ^ p = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
  have hbrG := isBrauerChar_repG (p := p) (k := k) hk hm hpm θ hθ ω η hω hη
  refine ⟨MullerG p k, inferInstance, inferInstance, mullerH p k, inferInstance,
    chiG ω θ, muH ω θ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact card_mullerG hm hpm
  · exact card_mullerH
  · exact mullerH_subnormal p k
  · exact ⟨⟨_, _, hbrG.1, hbrG.2⟩, fun g _ => chiG_real ω hωp θ hθ g⟩
  · unfold chiG
    have h1 : (1 : MullerG p k).n.a = 1 ∧ (1 : MullerG p k).n.b = 1 ∧
        (1 : MullerG p k).n.swap = false := ⟨rfl, rfl, rfl⟩
    have hv1 : (1 : MullerG p k).v = 0 := rfl
    rw [if_pos h1, hv1]
    simp only [dotQE, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zpow_zmod_zero,
      map_one, Units.val_one, Finset.sum_const, Finset.card_univ, card_orbitSet hm hpm,
      nsmul_eq_mul, mul_one]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  · intro i
    exact isRealBrauer_muH hk hm hpm θ hθ ω hω i
  · intro h _; simp [muH]
  · exact muH_linear_independent hk hm hpm θ hθ ω hω
  · intro h hreg
    exact chiG_restrict_mullerH hk hm hpm θ ω h hreg
  · have h2k : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have heven : Even (2 ^ k) := ⟨2 ^ (k - 1), by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega⟩
    rcases heven with ⟨r, hr⟩
    exact ⟨r - 1, by omega⟩
  · have h2k : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

/-! ### Section 8: Explicit finite field `F16` (via `F2 → F4 → F16`) and Brauer lift for `p = 5` -/

private structure F4 where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq

private lemma F4.ext {x y : F4} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha hb; rfl

private def f4Equiv : F4 ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.a, x.b)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeF4 : Fintype F4 := Fintype.ofEquiv _ f4Equiv.symm

private def f4Add (x y : F4) : F4 := ⟨x.a + y.a, x.b + y.b⟩
private def f4Mul (x y : F4) : F4 := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
private def f4Inv (x : F4) : F4 := ⟨x.a + x.b, x.b⟩

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by fin_cases z <;> decide

private instance instZeroF4 : Zero F4 := ⟨⟨0, 0⟩⟩
private instance instOneF4 : One F4 := ⟨⟨1, 0⟩⟩
private instance instAddF4 : Add F4 := ⟨f4Add⟩
private instance instNegF4 : Neg F4 := ⟨id⟩
private instance instMulF4 : Mul F4 := ⟨f4Mul⟩

private instance instCommRingF4 : CommRing F4 where
  add_assoc x y z := F4.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := F4.ext (zero_add _) (zero_add _)
  add_zero x := F4.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := F4.ext (zmod2_add_self x.a) (zmod2_add_self x.b)
  add_comm x y := F4.ext (add_comm _ _) (add_comm _ _)
  mul_assoc x y z := by
    change f4Mul (f4Mul x y) z = f4Mul x (f4Mul y z)
    apply F4.ext <;> dsimp [f4Mul] <;> ring
  one_mul x := by
    change f4Mul ⟨1, 0⟩ x = x
    apply F4.ext <;> dsimp [f4Mul] <;> ring
  mul_one x := by
    change f4Mul x ⟨1, 0⟩ = x
    apply F4.ext <;> dsimp [f4Mul] <;> ring
  left_distrib x y z := by
    change f4Mul x (f4Add y z) = f4Add (f4Mul x y) (f4Mul x z)
    apply F4.ext <;> dsimp [f4Mul, f4Add] <;> ring
  right_distrib x y z := by
    change f4Mul (f4Add x y) z = f4Add (f4Mul x z) (f4Mul y z)
    apply F4.ext <;> dsimp [f4Mul, f4Add] <;> ring
  zero_mul x := by
    change f4Mul ⟨0, 0⟩ x = ⟨0, 0⟩
    apply F4.ext <;> dsimp [f4Mul] <;> ring
  mul_zero x := by
    change f4Mul x ⟨0, 0⟩ = ⟨0, 0⟩
    apply F4.ext <;> dsimp [f4Mul] <;> ring
  mul_comm x y := by
    change f4Mul x y = f4Mul y x
    apply F4.ext <;> dsimp [f4Mul] <;> ring

private instance instFieldF4 : Field F4 where
  inv := f4Inv
  inv_zero := by decide
  mul_inv_cancel := by
    rintro ⟨a, b⟩ hne
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    all_goals decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnqsmul := _
  qsmul := _

private def f4U : F4 := ⟨0, 1⟩

private structure F16 where
  x : F4
  y : F4
  deriving DecidableEq

private lemma F16.ext {p q : F16} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; simp only at hx hy; subst hx hy; rfl

private def f16Equiv : F16 ≃ F4 × F4 where
  toFun p := (p.x, p.y)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeF16 : Fintype F16 := Fintype.ofEquiv _ f16Equiv.symm

private def f16Add (p q : F16) : F16 := ⟨p.x + q.x, p.y + q.y⟩
private def f16Mul (p q : F16) : F16 :=
  ⟨p.x * q.x + f4U * (p.y * q.y), p.x * q.y + p.y * q.x + p.y * q.y⟩
private def f16Inv (p : F16) : F16 :=
  let n := (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹
  ⟨(p.x + p.y) * n, p.y * n⟩

private lemma f4_add_self (z : F4) : z + z = 0 :=
  F4.ext (zmod2_add_self z.a) (zmod2_add_self z.b)

private instance instZeroF16 : Zero F16 := ⟨⟨0, 0⟩⟩
private instance instOneF16 : One F16 := ⟨⟨1, 0⟩⟩
private instance instAddF16 : Add F16 := ⟨f16Add⟩
private instance instNegF16 : Neg F16 := ⟨id⟩
private instance instMulF16 : Mul F16 := ⟨f16Mul⟩

private instance instCommRingF16 : CommRing F16 where
  add_assoc p q r := F16.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add p := F16.ext (zero_add _) (zero_add _)
  add_zero p := F16.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel p := F16.ext (f4_add_self p.x) (f4_add_self p.y)
  add_comm p q := F16.ext (add_comm _ _) (add_comm _ _)
  mul_assoc p q r := by
    change f16Mul (f16Mul p q) r = f16Mul p (f16Mul q r)
    apply F16.ext <;> dsimp [f16Mul] <;> ring
  one_mul p := by
    change f16Mul ⟨1, 0⟩ p = p
    apply F16.ext <;> dsimp [f16Mul] <;> ring
  mul_one p := by
    change f16Mul p ⟨1, 0⟩ = p
    apply F16.ext <;> dsimp [f16Mul] <;> ring
  left_distrib p q r := by
    change f16Mul p (f16Add q r) = f16Add (f16Mul p q) (f16Mul p r)
    apply F16.ext <;> dsimp [f16Mul, f16Add] <;> ring
  right_distrib p q r := by
    change f16Mul (f16Add p q) r = f16Add (f16Mul p r) (f16Mul q r)
    apply F16.ext <;> dsimp [f16Mul, f16Add] <;> ring
  zero_mul p := by
    change f16Mul ⟨0, 0⟩ p = ⟨0, 0⟩
    apply F16.ext <;> dsimp [f16Mul] <;> ring
  mul_zero p := by
    change f16Mul p ⟨0, 0⟩ = ⟨0, 0⟩
    apply F16.ext <;> dsimp [f16Mul] <;> ring
  mul_comm p q := by
    change f16Mul p q = f16Mul q p
    apply F16.ext <;> dsimp [f16Mul] <;> ring

private lemma f16_norm_ne_zero : ∀ p : F16, p ≠ 0 →
    p.x * p.x + p.x * p.y + f4U * (p.y * p.y) ≠ 0 := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact absurd rfl hne
  all_goals decide

private instance instFieldF16 : Field F16 where
  inv := f16Inv
  inv_zero := by decide
  mul_inv_cancel p hp := by
    have hn : p.x * p.x + p.x * p.y + f4U * (p.y * p.y) ≠ 0 := f16_norm_ne_zero p hp
    apply F16.ext
    · change p.x * ((p.x + p.y) * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹) +
        f4U * (p.y * (p.y * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹)) = 1
      calc p.x * ((p.x + p.y) * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹) +
            f4U * (p.y * (p.y * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹))
          = (p.x * p.x + p.x * p.y + f4U * (p.y * p.y)) *
            (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hn
    · change p.x * (p.y * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹) +
        p.y * ((p.x + p.y) * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹) +
        p.y * (p.y * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹) = 0
      have h2 : (2 : F4) = 0 := by decide
      calc p.x * (p.y * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹) +
            p.y * ((p.x + p.y) * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹) +
            p.y * (p.y * (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹)
          = (2 : F4) * (p.x * p.y + p.y * p.y) *
            (p.x * p.x + p.x * p.y + f4U * (p.y * p.y))⁻¹ := by ring
        _ = 0 := by rw [h2, zero_mul, zero_mul]
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnqsmul := _
  qsmul := _

private instance instCharPF16 : CharP F16 2 := by
  have hval : ∀ n : ℕ, (n : F16).x.a = (n : ZMod 2) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      change (k : F16).x.a + 1 = _
      rw [ih]
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have ha : (n : ZMod 2) = 0 := by rw [← hval n, h]; rfl
    exact (ZMod.natCast_eq_zero_iff n 2).mp ha
  · rintro ⟨r, rfl⟩
    have h2 : ((2 : ℕ) : F16) = 0 := by decide
    rw [Nat.cast_mul, h2, zero_mul]

private def f16Gen : F16ˣ := Units.mk0 ⟨0, 1⟩ (by decide)

private lemma f16Gen_pow_5 : (f16Gen : F16) ^ 5 = ⟨f4U, 0⟩ := by
  have hg : (f16Gen : F16) = ⟨0, 1⟩ := rfl
  have h2 : (f16Gen : F16) ^ 2 = ⟨f4U, 1⟩ := by rw [sq, hg]; decide
  have h4 : (f16Gen : F16) ^ 4 = ⟨1, 1⟩ := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]; decide
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, h4, hg]; decide

private lemma f16Gen_pow_15 : f16Gen ^ 15 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, show (15 : ℕ) = 5 * 3 by rfl, pow_mul, f16Gen_pow_5]
  decide

private lemma f16Gen_order : orderOf f16Gen = 15 := by
  have hdvd : orderOf f16Gen ∣ 15 := orderOf_dvd_of_pow_eq_one f16Gen_pow_15
  have hpos : 0 < orderOf f16Gen :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨15, by norm_num, f16Gen_pow_15⟩)
  have hne1 : f16Gen ^ 1 ≠ 1 := fun h => by
    have := congr_arg Units.val h
    rw [pow_one, Units.val_one] at this; revert this; decide
  have hne3 : f16Gen ^ 3 ≠ 1 := fun h => by
    have h1 := congr_arg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h1
    have hg : (f16Gen : F16) = ⟨0, 1⟩ := rfl
    have h2 : (f16Gen : F16) ^ 2 = ⟨f4U, 1⟩ := by rw [sq, hg]; decide
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, h2, hg] at h1
    revert h1; decide
  have hne5 : f16Gen ^ 5 ≠ 1 := fun h => by
    have h1 := congr_arg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_one, f16Gen_pow_5] at h1
    revert h1; decide
  have hle : orderOf f16Gen ≤ 15 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : orderOf f16Gen
  all_goals first
    | (exfalso; exact hne1 (by rw [← h]; exact pow_orderOf_eq_one f16Gen))
    | (exfalso; exact hne3 (by rw [← h]; exact pow_orderOf_eq_one f16Gen))
    | (exfalso; exact hne5 (by rw [← h]; exact pow_orderOf_eq_one f16Gen))
    | rfl
    | omega

private lemma f16_card_units : Fintype.card F16ˣ = 15 := by
  let e : F16ˣ ≃ {x : F16 // x ≠ 0} :=
    { toFun := fun u => ⟨u.val, u.ne_zero⟩
      invFun := fun x => Units.mk0 x.val x.property
      left_inv := fun u => by ext; rfl
      right_inv := fun x => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_congr f16Equiv,
    Fintype.card_prod, Fintype.card_congr f4Equiv, Fintype.card_prod, ZMod.card,
    Fintype.card_unique]

private noncomputable def zeta3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private noncomputable def zeta5 : ℂ :=
  ⟨(Real.sqrt 5 - 1) / 4, Real.sqrt (10 + 2 * Real.sqrt 5) / 4⟩

private lemma zeta3_sq_norm : zeta3.re ^ 2 + zeta3.im ^ 2 = 1 := by
  simp only [zeta3]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, zeta3, Complex.one_re]
    nlinarith
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, zeta3, Complex.one_im]
    have hfac :
        (-(1 / 2 : ℝ) * -(1 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)) * (Real.sqrt 3 / 2) +
          (-(1 / 2) * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 * -(1 / 2)) * -(1 / 2) =
        Real.sqrt 3 / 8 * (3 - Real.sqrt 3 ^ 2) := by ring
    rw [hfac, h3]; norm_num

private lemma zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have := congr_arg Complex.re h
  simp only [zeta3, Complex.one_re] at this
  linarith

private lemma zeta5_sq_norm : zeta5.re ^ 2 + zeta5.im ^ 2 = 1 := by
  simp only [zeta5]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h10 : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 :=
    Real.sq_sqrt (by linarith)
  nlinarith

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  set a : ℝ := (Real.sqrt 5 - 1) / 4
  set b : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5) / 4
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ha_poly : 4 * a ^ 2 + 2 * a - 1 = 0 := by
    dsimp [a]; linarith [h5]
  have hb2 : b ^ 2 = 1 - a ^ 2 := by
    have hnorm : a ^ 2 + b ^ 2 = 1 := zeta5_sq_norm
    linarith
  have hpow : ∀ z : ℂ, (z ^ 5).re = z.re ^ 5 - 10 * z.re ^ 3 * z.im ^ 2 + 5 * z.re * z.im ^ 4 ∧
      (z ^ 5).im = 5 * z.re ^ 4 * z.im - 10 * z.re ^ 2 * z.im ^ 3 + z.im ^ 5 := by
    intro z
    constructor <;>
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im] <;> ring
  apply Complex.ext
  · rw [(hpow zeta5).1, Complex.one_re]
    change a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4 = 1
    have hb4 : b ^ 4 = (1 - a ^ 2) ^ 2 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2]
    rw [hb2, hb4]
    calc a ^ 5 - 10 * a ^ 3 * (1 - a ^ 2) + 5 * a * (1 - a ^ 2) ^ 2
        = 1 + (4 * a ^ 2 + 2 * a - 1) * (4 * a ^ 3 - 2 * a ^ 2 - 3 * a + 1) := by ring
      _ = 1 := by rw [ha_poly, zero_mul, add_zero]
  · rw [(hpow zeta5).2, Complex.one_im]
    change 5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5 = 0
    have hb3 : b ^ 3 = b * (1 - a ^ 2) := by rw [show b ^ 3 = b * b ^ 2 by ring, hb2]
    have hb5 : b ^ 5 = b * (1 - a ^ 2) ^ 2 := by rw [show b ^ 5 = b * (b ^ 2) ^ 2 by ring, hb2]
    rw [hb3, hb5]
    calc 5 * a ^ 4 * b - 10 * a ^ 2 * (b * (1 - a ^ 2)) + b * (1 - a ^ 2) ^ 2
        = b * (4 * a ^ 2 + 2 * a - 1) * (4 * a ^ 2 - 2 * a - 1) := by ring
      _ = 0 := by rw [ha_poly, mul_zero, zero_mul]

private lemma zeta5_ne_one : zeta5 ≠ 1 := by
  intro h
  have := congr_arg Complex.re h
  simp only [zeta5, Complex.one_re] at this
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma conj_eq_inv_of_sq_norm {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) :
    z * starRingEnd ℂ z = 1 := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
    linarith
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
    ring

private noncomputable def zeta15 : ℂˣ :=
  Units.mk0 (zeta3 * zeta5) (mul_ne_zero
    (fun h => by have := zeta3_sq_norm; simp [h] at this)
    (fun h => by have := zeta5_sq_norm; simp [h] at this))

private lemma zeta15_pow_15 : zeta15 ^ 15 = 1 := by
  apply Units.ext
  change (zeta3 * zeta5) ^ 15 = 1
  rw [mul_pow]
  have h3 : zeta3 ^ 15 = 1 := by
    calc zeta3 ^ 15 = (zeta3 ^ 3) ^ 5 := by ring
      _ = 1 := by rw [zeta3_cube, one_pow]
  have h5 : zeta5 ^ 15 = 1 := by
    calc zeta5 ^ 15 = (zeta5 ^ 5) ^ 3 := by ring
      _ = 1 := by rw [zeta5_pow_five, one_pow]
  rw [h3, h5, one_mul]

private lemma zeta15_order : orderOf zeta15 = 15 := by
  have hdvd : orderOf zeta15 ∣ 15 := orderOf_dvd_of_pow_eq_one zeta15_pow_15
  have hpos : 0 < orderOf zeta15 :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨15, by norm_num, zeta15_pow_15⟩)
  have hne3 : zeta15 ^ 3 ≠ 1 := by
    intro h
    have h1 : (zeta3 * zeta5) ^ 3 = 1 := congr_arg Units.val h
    rw [mul_pow, zeta3_cube, one_mul] at h1
    have h5 : zeta5 = 1 := by
      calc zeta5 = zeta5 * zeta5 ^ 5 := by rw [zeta5_pow_five, mul_one]
        _ = (zeta5 ^ 3) ^ 2 := by ring
        _ = 1 := by rw [h1]; norm_num
    exact zeta5_ne_one h5
  have hne5 : zeta15 ^ 5 ≠ 1 := by
    intro h
    have h1 : (zeta3 * zeta5) ^ 5 = 1 := congr_arg Units.val h
    rw [mul_pow, zeta5_pow_five, mul_one] at h1
    have h3 : zeta3 = 1 := by
      calc zeta3 = zeta3 * (zeta3 ^ 3) ^ 3 := by rw [zeta3_cube, one_pow, mul_one]
        _ = (zeta3 ^ 5) ^ 2 := by ring
        _ = 1 := by rw [h1]; norm_num
    exact zeta3_ne_one h3
  have hne1 : zeta15 ^ 1 ≠ 1 := fun h => hne3 (by rw [pow_one] at h; rw [h, one_pow])
  have hle : orderOf zeta15 ≤ 15 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : orderOf zeta15
  all_goals first
    | (exfalso; exact hne1 (by rw [← h]; exact pow_orderOf_eq_one zeta15))
    | (exfalso; exact hne3 (by rw [← h]; exact pow_orderOf_eq_one zeta15))
    | (exfalso; exact hne5 (by rw [← h]; exact pow_orderOf_eq_one zeta15))
    | rfl
    | omega

private lemma zeta15_conj : starRingEnd ℂ (zeta15 : ℂ) = ((zeta15⁻¹ : ℂˣ) : ℂ) := by
  have hmul : (zeta15 : ℂ) * starRingEnd ℂ (zeta15 : ℂ) = 1 := by
    change (zeta3 * zeta5) * starRingEnd ℂ (zeta3 * zeta5) = 1
    rw [map_mul]
    calc (zeta3 * zeta5) * (starRingEnd ℂ zeta3 * starRingEnd ℂ zeta5)
      = (zeta3 * starRingEnd ℂ zeta3) * (zeta5 * starRingEnd ℂ zeta5) := by ring
      _ = 1 := by
        rw [conj_eq_inv_of_sq_norm zeta3_sq_norm, conj_eq_inv_of_sq_norm zeta5_sq_norm, mul_one]
  have hinv : (zeta15 : ℂ) * ((zeta15⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv zeta15
  exact mul_left_cancel₀ zeta15.ne_zero (hmul.trans hinv.symm)

private noncomputable def f16PowEquiv : ZMod 15 ≃ F16ˣ :=
  Equiv.ofBijective (fun r => f16Gen ^ r.val) (by
    have hcard : Fintype.card (ZMod 15) = Fintype.card F16ˣ := by
      rw [ZMod.card, f16_card_units]
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
    intro r₁ r₂ h
    have hmod : r₁.val ≡ r₂.val [MOD 15] := by
      have h0 : r₁.val ≡ r₂.val [MOD orderOf f16Gen] := pow_eq_pow_iff_modEq.mp h
      rwa [f16Gen_order] at h0
    rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.val_lt, Nat.mod_eq_of_lt r₂.val_lt] at hmod
    exact (ZMod.val_injective 15) hmod)

private noncomputable def thetaF16 : F16ˣ →* ℂˣ where
  toFun u := zeta15 ^ (f16PowEquiv.symm u).val
  map_one' := by
    have h0 : f16PowEquiv.symm 1 = 0 := by
      apply f16PowEquiv.injective
      rw [Equiv.apply_symm_apply]
      simp [f16PowEquiv]
    rw [h0]; simp
  map_mul' u₁ u₂ := by
    set r₁ := f16PowEquiv.symm u₁
    set r₂ := f16PowEquiv.symm u₂
    have hmul : f16PowEquiv.symm (u₁ * u₂) = r₁ + r₂ := by
      apply f16PowEquiv.injective
      rw [Equiv.apply_symm_apply]
      symm
      change f16Gen ^ (r₁ + r₂).val = u₁ * u₂
      rw [zpow_zmod_add f16Gen f16Gen_pow_15]
      exact congr_arg₂ (· * ·) (Equiv.apply_symm_apply f16PowEquiv u₁)
        (Equiv.apply_symm_apply f16PowEquiv u₂)
    rw [hmul, zpow_zmod_add zeta15 zeta15_pow_15]

private lemma isBrauerLift_thetaF16 : IsBrauerLift thetaF16 := by
  constructor
  · intro u₁ u₂ h
    have hmod : (f16PowEquiv.symm u₁).val ≡ (f16PowEquiv.symm u₂).val [MOD 15] := by
      have h0 : (f16PowEquiv.symm u₁).val ≡ (f16PowEquiv.symm u₂).val [MOD orderOf zeta15] :=
        pow_eq_pow_iff_modEq.mp h
      rwa [zeta15_order] at h0
    rw [Nat.ModEq, Nat.mod_eq_of_lt (f16PowEquiv.symm u₁).val_lt,
      Nat.mod_eq_of_lt (f16PowEquiv.symm u₂).val_lt] at hmod
    exact f16PowEquiv.symm.injective ((ZMod.val_injective 15) hmod)
  · intro u
    change starRingEnd ℂ ((zeta15 ^ (f16PowEquiv.symm u).val : ℂˣ) : ℂ) =
      (((zeta15 ^ (f16PowEquiv.symm u).val)⁻¹ : ℂˣ) : ℂ)
    rw [Units.val_pow_eq_pow_val, map_pow, zeta15_conj, ← Units.val_pow_eq_pow_val, inv_pow]

private lemma part1 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Subgroup G)
      (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2)
      (θ : Fˣ →* ℂˣ) (χ : G → ℂ) (r : ℕ) (μ : Fin r → H → ℂ)
      (mult : Fin r → ℕ) (i₀ : Fin r),
      IsSubnormal H ∧
      IsBrauerLift θ ∧
      IsRealTwoBrauerChar θ χ ∧
      (∀ i : Fin r, IsRealTwoBrauerChar θ (μ i)) ∧
      (∀ c : Fin r → ℂ,
        (∀ h : H, IsTwoRegular h → ∑ i : Fin r, c i * μ i h = 0) → ∀ i, c i = 0) ∧
      (∀ h : H, IsTwoRegular h → χ h = ∑ i : Fin r, (mult i : ℂ) * μ i h) ∧
      Odd (mult i₀) ∧ 3 ≤ mult i₀ := by
  have hω5 : orderOf (f16Gen ^ 3) = 5 := by
    rw [orderOf_pow, f16Gen_order]; norm_num
  have hη1 : orderOf (1 : F16ˣ) = 1 := orderOf_one
  rcases part2 5 2 1 (by decide) (le_refl 2) ⟨0, rfl⟩ (by norm_num)
      F16 thetaF16 isBrauerLift_thetaF16 (f16Gen ^ 3) 1 hω5 hη1 with
    ⟨G, hG, hFG, H, hFH, χ, μ, _, _, hsub, hχ, _, hμ, _, hlin, hdecomp, hodd, hge3⟩
  let mult : Fin 3 → ℕ := ![4, 3, 3]
  refine ⟨G, hG, hFG, H, F16, inferInstance, inferInstance, inferInstance,
    thetaF16, χ, 3, μ, mult, 1, hsub, isBrauerLift_thetaF16, hχ, hμ, hlin, ?_, hodd, hge3⟩
  intro h hreg
  have hd := hdecomp h hreg
  simpa [mult, Fin.sum_univ_three, Fin.sum_univ_two, mul_add, add_assoc] using hd

end OMA.P_mo_355668

theorem OMA.solution : type_of% @OMA.S_mo_355668.main :=
  ⟨OMA.P_mo_355668.part1, OMA.P_mo_355668.part2⟩
