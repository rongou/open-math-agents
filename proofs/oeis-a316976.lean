import OMAStatements.S_oeis_a316976
import Mathlib

namespace OMA.A316976Proof

open OMA.S_oeis_a316976

/-! ### Part 1: Reformulation in `ZMod k` and uniqueness characterization -/

/-- `q31 k` holds iff some residue `d : ZMod k` is uniquely represented as `a - b`
with `a, b` squares in `ZMod k`. -/
private def q31 (k : ℕ) : Prop :=
  ∃ d : ZMod k, ∃! p : ZMod k × ZMod k, IsSquare p.1 ∧ IsSquare p.2 ∧ p.1 - p.2 = d

private lemma q23 {k r : ℕ} (hk : 1 ≤ k) :
    r ∈ qrSet k ↔ r < k ∧ IsSquare (r : ZMod k) := by
  haveI : NeZero k := ⟨by omega⟩
  unfold qrSet
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, _, rfl⟩
    refine ⟨Nat.mod_lt _ (by omega), ⟨(x : ZMod k), ?_⟩⟩
    rw [ZMod.natCast_mod, Nat.cast_mul]
  · rintro ⟨hr, ⟨y, hy⟩⟩
    refine ⟨y.val, y.val_lt, ?_⟩
    have h1 : ((y.val * y.val % k : ℕ) : ZMod k) = (r : ZMod k) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← hy]
    have h2 : ((y.val * y.val % k : ℕ) : ZMod k).val = (r : ZMod k).val := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt hr] at h2

private lemma q4 {k : ℕ} (hk : 1 ≤ k) :
    HasUniqueQRDiff k ↔ q31 k := by
  haveI : NeZero k := ⟨by omega⟩
  unfold HasUniqueQRDiff q31
  constructor
  · rintro ⟨d, hd, hcard⟩
    rw [Finset.card_eq_one] at hcard
    rcases hcard with ⟨⟨r0, r1⟩, hset⟩
    have hmem : (r0, r1) ∈ (qrSet k ×ˢ qrSet k).filter (fun p => (p.1 + k - p.2) % k = d) := by
      rw [hset]; exact Finset.mem_singleton_self _
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    rcases hmem with ⟨⟨hr0, hr1⟩, hdiff⟩
    rw [q23 hk] at hr0 hr1
    refine ⟨(d : ZMod k), ((r0 : ZMod k), (r1 : ZMod k)), ⟨hr0.2, hr1.2, ?_⟩, ?_⟩
    · have h1 : ((r0 + k - r1 : ℕ) : ZMod k) = (d : ZMod k) := by
        rw [← ZMod.natCast_mod, hdiff]
      have hle : r1 ≤ r0 + k := by omega
      have h2 : ((r0 + k - r1 : ℕ) : ZMod k) = (r0 : ZMod k) - (r1 : ZMod k) := by
        have hadd : (r0 + k - r1) + r1 = r0 + k := Nat.sub_add_cancel hle
        have hc := congrArg (fun t : ℕ => (t : ZMod k)) hadd
        push_cast at hc
        rw [ZMod.natCast_self, add_zero] at hc
        exact eq_sub_of_add_eq hc
      rw [← h2, h1]
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      have ha_mem : a.val ∈ qrSet k := (q23 hk).mpr ⟨a.val_lt, by rwa [ZMod.natCast_zmod_val]⟩
      have hb_mem : b.val ∈ qrSet k := (q23 hk).mpr ⟨b.val_lt, by rwa [ZMod.natCast_zmod_val]⟩
      have hsub : (a.val + k - b.val) % k = d := by
        have hle : b.val ≤ a.val + k := by have := b.val_lt; omega
        have hadd : (a.val + k - b.val) + b.val = a.val + k := Nat.sub_add_cancel hle
        have hc := congrArg (fun t : ℕ => (t : ZMod k)) hadd
        push_cast at hc
        rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
        have hcast : ((a.val + k - b.val : ℕ) : ZMod k) = (d : ZMod k) := by
          rw [eq_sub_of_add_eq hc, hab]
        have hval := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hd] at hval
      have hin : (a.val, b.val) ∈ (qrSet k ×ˢ qrSet k).filter (fun p => (p.1 + k - p.2) % k = d) := by
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha_mem, hb_mem⟩, hsub⟩
      rw [hset, Finset.mem_singleton, Prod.mk.injEq] at hin
      exact Prod.ext (by rw [← ZMod.natCast_zmod_val a, hin.1]) (by rw [← ZMod.natCast_zmod_val b, hin.2])
  · rintro ⟨d, ⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩
    refine ⟨d.val, d.val_lt, ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨(a.val, b.val), ?_⟩
    ext ⟨r0, r1⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hr0, hr1⟩, hdiff⟩
      rw [q23 hk] at hr0 hr1
      have hcast : (r0 : ZMod k) - (r1 : ZMod k) = d := by
        have hle : r1 ≤ r0 + k := by omega
        have hadd : (r0 + k - r1) + r1 = r0 + k := Nat.sub_add_cancel hle
        have hc := congrArg (fun t : ℕ => (t : ZMod k)) hadd
        push_cast at hc
        rw [ZMod.natCast_self, add_zero] at hc
        rw [← eq_sub_of_add_eq hc, ← ZMod.natCast_mod, hdiff, ZMod.natCast_zmod_val]
      have heq := huniq ((r0 : ZMod k), (r1 : ZMod k)) ⟨hr0.2, hr1.2, hcast⟩
      have h1 := congrArg (fun p : ZMod k × ZMod k => p.1.val) heq
      have h2 := congrArg (fun p : ZMod k × ZMod k => p.2.val) heq
      dsimp only at h1 h2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr0.1] at h1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr1.1] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨(q23 hk).mpr ⟨a.val_lt, by rwa [ZMod.natCast_zmod_val]⟩,
               (q23 hk).mpr ⟨b.val_lt, by rwa [ZMod.natCast_zmod_val]⟩⟩, ?_⟩
      have hle : b.val ≤ a.val + k := by have := b.val_lt; omega
      have hadd : (a.val + k - b.val) + b.val = a.val + k := Nat.sub_add_cancel hle
      have hc := congrArg (fun t : ℕ => (t : ZMod k)) hadd
      push_cast at hc
      rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
      have hcast : ((a.val + k - b.val : ℕ) : ZMod k) = d := by
        rw [eq_sub_of_add_eq hc, hab]
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast] at hval

/-- Convenient criterion for `¬ q31 k`: every valid difference `d = a - b` of squares
has another square pair `(a', b')` with `a' ≠ a`. -/
private lemma q5 {k : ℕ}
    (h : ∀ d a b : ZMod k, IsSquare a → IsSquare b → a - b = d →
      ∃ a' b' : ZMod k, IsSquare a' ∧ IsSquare b' ∧ a' - b' = d ∧ a' ≠ a) :
    ¬ q31 k := by
  rintro ⟨d, ⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩
  obtain ⟨a', b', ha', hb', hab', hne⟩ := h d a b ha hb hab
  have heq := huniq (a', b') ⟨ha', hb', hab'⟩
  exact hne (congrArg Prod.fst heq)

/-- Even more convenient: if every representable `d` has TWO distinct square pairs `(a₁, b₁)` and `(a₂, b₂)`
with `a₁ ≠ a₂`, then `¬ q31 k`! -/
private lemma q6 {k : ℕ}
    (h : ∀ d : ZMod k, (∃ a b : ZMod k, IsSquare a ∧ IsSquare b ∧ a - b = d) →
      ∃ a₁ b₁ a₂ b₂ : ZMod k,
        IsSquare a₁ ∧ IsSquare b₁ ∧ a₁ - b₁ = d ∧
        IsSquare a₂ ∧ IsSquare b₂ ∧ a₂ - b₂ = d ∧ a₁ ≠ a₂) :
    ¬ q31 k := by
  refine q5 fun d a b ha hb hab => ?_
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, h1, ha₂, hb₂, h2, hne⟩ := h d ⟨a, b, ha, hb, hab⟩
  by_cases h1a : a₁ = a
  · exact ⟨a₂, b₂, ha₂, hb₂, h2, fun h2a => hne (h1a.trans h2a.symm)⟩
  · exact ⟨a₁, b₁, ha₁, hb₁, h1, h1a⟩

/-! ### Part 2: CRT multiplicativity of `q31` -/

private lemma q12 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) : IsSquare (e x) ↔ IsSquare x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    exact ⟨e y, by rw [map_mul]⟩

private lemma q17 {R S : Type*} [CommRing R] [CommRing S] (p : R × S) :
    IsSquare p ↔ IsSquare p.1 ∧ IsSquare p.2 := by
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    exact ⟨⟨x, congrArg Prod.fst h⟩, ⟨y, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), Prod.ext hx hy⟩

private lemma q15 {a b : ℕ} (hcop : Nat.Coprime a b) :
    q31 (a * b) ↔ q31 a ∧ q31 b := by
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  constructor
  · intro h
    constructor
    · by_contra hna
      refine (q5 fun d u v hu hv huv => ?_) h
      have hna' : ¬ q31 a := hna
      have ⟨u1', v1', hu1', hv1', huv1', hne1⟩ :
          ∃ u1' v1' : ZMod a, IsSquare u1' ∧ IsSquare v1' ∧ u1' - v1' = (e d).1 ∧ u1' ≠ (e u).1 := by
        by_contra hall
        push Not at hall
        apply hna'
        refine ⟨(e d).1, ((e u).1, (e v).1), ?_, ?_⟩
        · have hu' := ((q17 (e u)).mp ((q12 e u).mpr hu)).1
          have hv' := ((q17 (e v)).mp ((q12 e v).mpr hv)).1
          have hsub : (e u).1 - (e v).1 = (e d).1 := by
            have := congrArg Prod.fst (congrArg e huv)
            simpa [map_sub] using this
          exact ⟨hu', hv', hsub⟩
        · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
          have hx_eq := hall x y hx hy hxy
          have hsub : (e u).1 - (e v).1 = (e d).1 := by
            have := congrArg Prod.fst (congrArg e huv)
            simpa [map_sub] using this
          have hy_eq : y = (e v).1 := by
            rw [hx_eq] at hxy
            exact sub_right_inj.mp (hxy.trans hsub.symm)
          exact Prod.ext hx_eq hy_eq
      have hu2 : IsSquare (e u).2 := ((q17 (e u)).mp ((q12 e u).mpr hu)).2
      have hv2 : IsSquare (e v).2 := ((q17 (e v)).mp ((q12 e v).mpr hv)).2
      have hsub2 : (e u).2 - (e v).2 = (e d).2 := by
        have := congrArg Prod.snd (congrArg e huv)
        simpa [map_sub] using this
      refine ⟨e.symm (u1', (e u).2), e.symm (v1', (e v).2), ?_, ?_, ?_, ?_⟩
      · exact (q12 e _).mp (by rw [e.apply_symm_apply]; exact (q17 _).mpr ⟨hu1', hu2⟩)
      · exact (q12 e _).mp (by rw [e.apply_symm_apply]; exact (q17 _).mpr ⟨hv1', hv2⟩)
      · apply e.injective
        rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
        exact Prod.ext huv1' hsub2
      · intro heq
        have := congrArg (fun z => (e z).1) heq
        rw [e.apply_symm_apply] at this
        exact hne1 this
    · by_contra hnb
      refine (q5 fun d u v hu hv huv => ?_) h
      have ⟨u2', v2', hu2', hv2', huv2', hne2⟩ :
          ∃ u2' v2' : ZMod b, IsSquare u2' ∧ IsSquare v2' ∧ u2' - v2' = (e d).2 ∧ u2' ≠ (e u).2 := by
        by_contra hall
        push Not at hall
        apply hnb
        refine ⟨(e d).2, ((e u).2, (e v).2), ?_, ?_⟩
        · have hu' := ((q17 (e u)).mp ((q12 e u).mpr hu)).2
          have hv' := ((q17 (e v)).mp ((q12 e v).mpr hv)).2
          have hsub : (e u).2 - (e v).2 = (e d).2 := by
            have := congrArg Prod.snd (congrArg e huv)
            simpa [map_sub] using this
          exact ⟨hu', hv', hsub⟩
        · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
          have hx_eq := hall x y hx hy hxy
          have hsub : (e u).2 - (e v).2 = (e d).2 := by
            have := congrArg Prod.snd (congrArg e huv)
            simpa [map_sub] using this
          have hy_eq : y = (e v).2 := by
            rw [hx_eq] at hxy
            exact sub_right_inj.mp (hxy.trans hsub.symm)
          exact Prod.ext hx_eq hy_eq
      have hu1 : IsSquare (e u).1 := ((q17 (e u)).mp ((q12 e u).mpr hu)).1
      have hv1 : IsSquare (e v).1 := ((q17 (e v)).mp ((q12 e v).mpr hv)).1
      have hsub1 : (e u).1 - (e v).1 = (e d).1 := by
        have := congrArg Prod.fst (congrArg e huv)
        simpa [map_sub] using this
      refine ⟨e.symm ((e u).1, u2'), e.symm ((e v).1, v2'), ?_, ?_, ?_, ?_⟩
      · exact (q12 e _).mp (by rw [e.apply_symm_apply]; exact (q17 _).mpr ⟨hu1, hu2'⟩)
      · exact (q12 e _).mp (by rw [e.apply_symm_apply]; exact (q17 _).mpr ⟨hv1, hv2'⟩)
      · apply e.injective
        rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
        exact Prod.ext hsub1 huv2'
      · intro heq
        have := congrArg (fun z => (e z).2) heq
        rw [e.apply_symm_apply] at this
        exact hne2 this
  · rintro ⟨⟨d₁, ⟨u₁, v₁⟩, ⟨hu₁, hv₁, huv₁⟩, huniq₁⟩, ⟨d₂, ⟨u₂, v₂⟩, ⟨hu₂, hv₂, huv₂⟩, huniq₂⟩⟩
    refine ⟨e.symm (d₁, d₂), (e.symm (u₁, u₂), e.symm (v₁, v₂)), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact (q12 e _).mp (by rw [e.apply_symm_apply]; exact (q17 _).mpr ⟨hu₁, hu₂⟩)
      · exact (q12 e _).mp (by rw [e.apply_symm_apply]; exact (q17 _).mpr ⟨hv₁, hv₂⟩)
      · apply e.injective
        rw [map_sub, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
        exact Prod.ext huv₁ huv₂
    · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      have hx' := (q17 (e x)).mp ((q12 e x).mpr hx)
      have hy' := (q17 (e y)).mp ((q12 e y).mpr hy)
      have hsub := congrArg e hxy
      rw [map_sub, e.apply_symm_apply] at hsub
      have h1 := huniq₁ ((e x).1, (e y).1) ⟨hx'.1, hy'.1, congrArg Prod.fst hsub⟩
      have h2 := huniq₂ ((e x).2, (e y).2) ⟨hx'.2, hy'.2, congrArg Prod.snd hsub⟩
      have hx1 : (e x).1 = u₁ := (Prod.mk.inj h1).1
      have hy1 : (e y).1 = v₁ := (Prod.mk.inj h1).2
      have hx2 : (e x).2 = u₂ := (Prod.mk.inj h2).1
      have hy2 : (e y).2 = v₂ := (Prod.mk.inj h2).2
      have hx_eq : x = e.symm (u₁, u₂) := e.injective (by
        rw [e.apply_symm_apply]; exact Prod.ext hx1 hx2)
      have hy_eq : y = e.symm (v₁, v₂) := e.injective (by
        rw [e.apply_symm_apply]; exact Prod.ext hy1 hy2)
      exact Prod.ext hx_eq hy_eq

/-! ### Part 3: Elementary Hensel square-lifting lemmas -/

/-- Every integer `u ≡ 1 (mod 8)` is a square modulo `2 ^ e` for all `e ≥ 3`. -/
private lemma q14 :
    ∀ e : ℕ, 3 ≤ e → ∀ u : ℕ, u % 8 = 1 → ∃ x : ℕ, x * x ≡ u [MOD 2 ^ e] := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    intro u hu
    by_cases h3 : e = 2
    · subst h3
      refine ⟨1, ?_⟩
      change 1 % 8 = u % 8
      omega
    · obtain ⟨x, hx⟩ := ih (by omega) u hu
      have hdiv : 2 ^ e ∣ (x * x : ℤ) - u :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hx).symm
      rcases hdiv with ⟨q, hq⟩
      have hx_odd : x % 2 = 1 := by
        have h2 : (2 : ℕ) ∣ 2 ^ e := dvd_pow_self 2 (by omega)
        have hmod2 : x * x % 2 = u % 2 := Nat.ModEq.of_dvd h2 hx
        have hu2 : u % 2 = 1 := by omega
        rw [hu2] at hmod2
        have := Nat.mod_lt x (by omega : 0 < 2)
        interval_cases h : x % 2
        · simp [Nat.mul_mod, h] at hmod2
        · rfl
      let t : ℕ := Int.toNat (q % 2)
      have ht_mod : (t : ℤ) ≡ q [ZMOD 2] := by
        have h0 : 0 ≤ q % 2 := Int.emod_nonneg q (by omega)
        change ((Int.toNat (q % 2) : ℤ)) % 2 = q % 2
        rw [Int.toNat_of_nonneg h0, Int.emod_emod]
      refine ⟨x + 2 ^ (e - 1) * t, ?_⟩
      rw [← Int.natCast_modEq_iff]
      push_cast
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd]
      have hsub : ((x : ℤ) + 2 ^ (e - 1) * t) * (x + 2 ^ (e - 1) * t) - u =
          2 ^ e * (q + x * t) + 2 ^ (2 * e - 2) * (t * t) := by
        have h2e : (2 : ℤ) ^ e = 2 * 2 ^ (e - 1) := by
          have : e = (e - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        have h2e2 : (2 : ℤ) ^ (2 * e - 2) = 2 ^ (e - 1) * 2 ^ (e - 1) := by
          rw [← pow_add]; congr 1; omega
        linear_combination hq - (x * t) * h2e - (t * t) * h2e2
      rw [hsub]
      apply dvd_add
      · have h2dvd : (2 : ℤ) ∣ q + x * t := by
          have hx1 : (x : ℤ) ≡ 1 [ZMOD 2] := Int.natCast_modEq_iff.mpr hx_odd
          have hxt : (x : ℤ) * t ≡ 1 * q [ZMOD 2] := hx1.mul ht_mod
          have hsum : q + (x : ℤ) * t ≡ q + 1 * q [ZMOD 2] := Int.ModEq.rfl.add hxt
          have hzero : q + 1 * q ≡ 0 [ZMOD 2] := by
            rw [Int.modEq_zero_iff_dvd]; exact ⟨q, by ring⟩
          exact Int.modEq_zero_iff_dvd.mp (hsum.trans hzero)
        rcases h2dvd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hc, pow_succ]; ring
      · have hpow : (2 : ℤ) ^ (e + 1) ∣ 2 ^ (2 * e - 2) :=
          pow_dvd_pow 2 (by omega)
        exact dvd_mul_of_dvd_left hpow _

private lemma q1 {e : ℕ} (he : 3 ≤ e) (u : ZMod (2 ^ e))
    (hu : u.val % 8 = 1) : IsSquare u := by
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  obtain ⟨x, hx⟩ := q14 e he u.val hu
  refine ⟨(x : ZMod (2 ^ e)), ?_⟩
  rw [← Nat.cast_mul, ← ZMod.natCast_zmod_val u]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx.symm

private lemma q3 {e : ℕ} (he : 5 ≤ e) (u : ZMod (2 ^ e))
    (hu : u.val % 32 = 4) : IsSquare u := by
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  have hm : (u.val / 4) % 8 = 1 := by omega
  obtain ⟨x, hx⟩ := q14 (e - 2) (by omega) (u.val / 4) hm
  refine ⟨((2 * x : ℕ) : ZMod (2 ^ e)), ?_⟩
  rw [← Nat.cast_mul, ← ZMod.natCast_zmod_val u]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  have hmul : 4 * (x * x) ≡ 4 * (u.val / 4) [MOD 4 * 2 ^ (e - 2)] :=
    Nat.ModEq.mul_left' 4 hx
  have hpow : 4 * 2 ^ (e - 2) = 2 ^ e := by
    have : 4 = 2 ^ 2 := by norm_num
    rw [this, ← pow_add]; congr 1; omega
  have huv : 4 * (u.val / 4) = u.val := by omega
  have h2x : 2 * x * (2 * x) = 4 * (x * x) := by ring
  rw [hpow, huv] at hmul
  rw [h2x]
  exact hmul.symm

/-- Elementary Hensel lifting for odd primes `p`: if `p ∤ u` and `u` is a square mod `p`,
then `u` is a square mod `p ^ e` for all `e ≥ 1`. -/
private lemma q8 (p : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∀ e : ℕ, 1 ≤ e → ∀ u : ℕ, ¬ p ∣ u → (∃ x0 : ℕ, x0 * x0 ≡ u [MOD p]) →
      ∃ x : ℕ, x * x ≡ u [MOD p ^ e] := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    intro u hndiv hx0
    by_cases he0 : e = 0
    · subst he0; simpa using hx0
    · obtain ⟨x, hx⟩ := ih (by omega) u hndiv hx0
      have hdiv : (p : ℤ) ^ e ∣ (x * x : ℤ) - u :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hx).symm
      rcases hdiv with ⟨q, hq⟩
      -- Show ¬ p ∣ 2 * x, so 2 * x is invertible mod p
      have hpx : ¬ p ∣ x := by
        intro hdx
        have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hxmod : x * x ≡ u [MOD p] := Nat.ModEq.of_dvd hp_pe hx
        have h0 : p ∣ x * x := dvd_mul_of_dvd_left hdx x
        exact hndiv ((Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hxmod]; exact Nat.dvd_iff_mod_eq_zero.mp h0)))
      haveI : Fact p.Prime := ⟨hp⟩
      have h2x_ne : ((2 * x : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        rcases hp.dvd_mul.mp h0 with h2 | hx'
        · have hle := Nat.le_of_dvd (by omega) h2
          have hp2 := hp.two_le
          omega
        · exact hpx hx'
      let tz : ZMod p := -(q : ZMod p) * (((2 * x : ℕ) : ZMod p))⁻¹
      let t : ℕ := tz.val
      have ht_eq : (2 * x : ℤ) * t + q ≡ 0 [ZMOD p] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        have htcast : (t : ZMod p) = tz := ZMod.natCast_zmod_val tz
        rw [htcast]
        dsimp only [tz]
        have hmul : (2 : ZMod p) * (x : ZMod p) = ((2 * x : ℕ) : ZMod p) := by push_cast; rfl
        rw [hmul]
        have hinv : ((2 * x : ℕ) : ZMod p) * (((2 * x : ℕ) : ZMod p))⁻¹ = 1 :=
          mul_inv_cancel₀ h2x_ne
        calc ((2 * x : ℕ) : ZMod p) * (-(q : ZMod p) * (((2 * x : ℕ) : ZMod p))⁻¹) + (q : ZMod p)
            = -(q : ZMod p) * (((2 * x : ℕ) : ZMod p) * (((2 * x : ℕ) : ZMod p))⁻¹) + (q : ZMod p) := by ring
          _ = -(q : ZMod p) * 1 + (q : ZMod p) := by rw [hinv]
          _ = 0 := by ring
      refine ⟨x + p ^ e * t, ?_⟩
      rw [← Int.natCast_modEq_iff]
      push_cast
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd]
      have hsub : ((x : ℤ) + (p : ℤ) ^ e * t) * (x + (p : ℤ) ^ e * t) - u =
          (p : ℤ) ^ e * (q + 2 * x * t) + (p : ℤ) ^ (2 * e) * (t * t) := by
        have h2e : (p : ℤ) ^ (2 * e) = (p : ℤ) ^ e * (p : ℤ) ^ e := by
          rw [← pow_add]; congr 1; omega
        linear_combination hq - (t * t) * h2e
      rw [hsub]
      apply dvd_add
      · have hpdvd : (p : ℤ) ∣ q + 2 * x * t := by
          have := Int.modEq_zero_iff_dvd.mp ht_eq
          rwa [add_comm] at this
        rcases hpdvd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hc, pow_succ]; ring
      · have hpow : (p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ (2 * e) :=
          pow_dvd_pow (p : ℤ) (by omega)
        exact dvd_mul_of_dvd_left hpow _

private lemma q7 {p e : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (he : 1 ≤ e)
    (u : ZMod (p ^ e)) (hndiv : ¬ p ∣ u.val) (hsq : ∃ x0 : ℕ, x0 * x0 ≡ u.val [MOD p]) :
    IsSquare u := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨x, hx⟩ := q8 p hp hp_odd e he u.val hndiv hsq
  refine ⟨(x : ZMod (p ^ e)), ?_⟩
  rw [← Nat.cast_mul, ← ZMod.natCast_zmod_val u]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx.symm

/-! ### Part 4: Disproving `q31` for forbidden prime powers -/

private lemma q16 : ¬ q31 2 := by
  rw [← q4 (by omega)]
  unfold HasUniqueQRDiff
  decide

private lemma q13 {e : ℕ} (he : 8 ≤ e) : ¬ q31 (2 ^ e) := by
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  have h256 : 256 ≤ 2 ^ e := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
  have hmod8_eq : ∀ z : ZMod (2 ^ e), ∀ c : ℕ,
      (z + (c : ZMod (2 ^ e))).val % 8 = (z.val + c) % 8 := by
    intro z c
    have h1 : (z + (c : ZMod (2 ^ e))).val = (z.val + c) % 2 ^ e := by
      have : z + (c : ZMod (2 ^ e)) = ((z.val + c : ℕ) : ZMod (2 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast]
    rw [h1, Nat.mod_mod_of_dvd _ (dvd_trans (show 8 ∣ 2 ^ 8 by decide) (pow_dvd_pow 2 he))]
  have hmod32_eq : ∀ z : ZMod (2 ^ e), ∀ c : ℕ,
      (z + (c : ZMod (2 ^ e))).val % 32 = (z.val + c) % 32 := by
    intro z c
    have h1 : (z + (c : ZMod (2 ^ e))).val = (z.val + c) % 2 ^ e := by
      have : z + (c : ZMod (2 ^ e)) = ((z.val + c : ℕ) : ZMod (2 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast]
    rw [h1, Nat.mod_mod_of_dvd _ (dvd_trans (show 32 ∣ 2 ^ 8 by decide) (pow_dvd_pow 2 he))]
  have hneg_mod8 : ∀ z : ZMod (2 ^ e), ∀ c : ℕ,
      ((c : ZMod (2 ^ e)) - z).val % 8 = (c + (8 - z.val % 8)) % 8 := by
    intro z c
    have h8 : 8 ∣ 2 ^ e := dvd_trans (show 8 ∣ 2 ^ 8 by decide) (pow_dvd_pow 2 he)
    have hsum : ((c : ZMod (2 ^ e)) - z) + z = (c : ZMod (2 ^ e)) := sub_add_cancel _ _
    have hval := congrArg (fun w : ZMod (2 ^ e) => w.val % 8) hsum
    have hlhs : (((c : ZMod (2 ^ e)) - z) + z).val % 8 = ((((c : ZMod (2 ^ e)) - z).val + z.val) % 8) := by
      have : ((c : ZMod (2 ^ e)) - z) + z = ((((c : ZMod (2 ^ e)) - z).val + z.val : ℕ) : ZMod (2 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8]
    have hrhs : (c : ZMod (2 ^ e)).val % 8 = c % 8 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8]
    rw [hlhs, hrhs] at hval
    omega
  have hneg_mod32 : ∀ z : ZMod (2 ^ e), ∀ c : ℕ,
      ((c : ZMod (2 ^ e)) - z).val % 32 = (c + (32 - z.val % 32)) % 32 := by
    intro z c
    have h32 : 32 ∣ 2 ^ e := dvd_trans (show 32 ∣ 2 ^ 8 by decide) (pow_dvd_pow 2 he)
    have hsum : ((c : ZMod (2 ^ e)) - z) + z = (c : ZMod (2 ^ e)) := sub_add_cancel _ _
    have hval := congrArg (fun w : ZMod (2 ^ e) => w.val % 32) hsum
    have hlhs : (((c : ZMod (2 ^ e)) - z) + z).val % 32 = ((((c : ZMod (2 ^ e)) - z).val + z.val) % 32) := by
      have : ((c : ZMod (2 ^ e)) - z) + z = ((((c : ZMod (2 ^ e)) - z).val + z.val : ℕ) : ZMod (2 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h32]
    have hrhs : (c : ZMod (2 ^ e)).val % 32 = c % 32 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h32]
    rw [hlhs, hrhs] at hval
    omega
  have hne_nat : ∀ a b : ℕ, a < 256 → b < 256 → a ≠ b → (a : ZMod (2 ^ e)) ≠ (b : ZMod (2 ^ e)) := by
    intro a b ha hb hab heq
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact hab this
  have hsq_mod8 : ∀ x : ZMod (2 ^ e), IsSquare x → x.val % 8 = 0 ∨ x.val % 8 = 1 ∨ x.val % 8 = 4 := by
    rintro x ⟨y, rfl⟩
    have h8 : 8 ∣ 2 ^ e := dvd_trans (show 8 ∣ 2 ^ 8 by decide) (pow_dvd_pow 2 he)
    have h1 : (y * y).val % 8 = (y.val * y.val) % 8 := by
      have : y * y = ((y.val * y.val : ℕ) : ZMod (2 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8]
    rw [h1, Nat.mul_mod]
    have := Nat.mod_lt y.val (by omega : 0 < 8)
    interval_cases y.val % 8 <;> decide
  refine q6 fun d ⟨a, b, ha, hb, hab⟩ => ?_
  have hd8 := Nat.mod_lt d.val (by omega : 0 < 8)
  interval_cases hr : d.val % 8
  · -- d ≡ 0 (mod 8): (d + 1, 1) and (d + 9, 9)
    refine ⟨d + 1, 1, d + 9, 9,
      q1 (by omega) _ (by rw [← Nat.cast_one, hmod8_eq]; omega),
      ⟨1, by ring⟩, by ring,
      q1 (by omega) _ (by rw [show (9 : ZMod (2 ^ e)) = ((9 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hmod8_eq]; omega),
      ⟨3, by norm_num⟩, by ring,
      fun h => hne_nat 1 9 (by omega) (by omega) (by omega) (by simpa using add_left_cancel h)⟩
  · -- d ≡ 1 (mod 8): (d, 0) and (d + 64, 64)
    refine ⟨d, 0, d + 64, 64,
      q1 (by omega) d hr,
      ⟨0, by ring⟩, by ring,
      q1 (by omega) _ (by rw [show (64 : ZMod (2 ^ e)) = ((64 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hmod8_eq]; omega),
      ⟨8, by norm_num⟩, by ring,
      fun h => hne_nat 0 64 (by omega) (by omega) (by omega) (by simpa using add_left_cancel (show d + (0 : ZMod (2 ^ e)) = d + 64 by simpa using h))⟩
  · -- d ≡ 2 (mod 8): impossible!
    exfalso
    have ha8 := hsq_mod8 a ha
    have hb8 := hsq_mod8 b hb
    have hsum : d + b = a := by rw [← hab]; ring
    have hval : (d.val + b.val) % 8 = a.val % 8 := by
      have h8 : 8 ∣ 2 ^ e := dvd_trans (show 8 ∣ 2 ^ 8 by decide) (pow_dvd_pow 2 he)
      have : d + b = ((d.val + b.val : ℕ) : ZMod (2 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hsum, this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8]
    omega
  · -- d ≡ 3 (mod 8): (4, 4 - d) and (36, 36 - d)
    refine ⟨4, 4 - d, 36, 36 - d,
      ⟨2, by norm_num⟩,
      q1 (by omega) _ (by rw [show (4 : ZMod (2 ^ e)) = ((4 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hneg_mod8]; omega),
      by ring,
      ⟨6, by norm_num⟩,
      q1 (by omega) _ (by rw [show (36 : ZMod (2 ^ e)) = ((36 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hneg_mod8]; omega),
      by ring,
      hne_nat 4 36 (by omega) (by omega) (by omega)⟩
  · -- d ≡ 4 (mod 8): split on d % 32 ∈ {4, 12, 20, 28}
    have hd32 : d.val % 32 = 4 ∨ d.val % 32 = 12 ∨ d.val % 32 = 20 ∨ d.val % 32 = 28 := by omega
    rcases hd32 with h4 | h12 | h20 | h28
    · -- d ≡ 4 (mod 32): (d, 0) and (d + 64, 64)
      refine ⟨d, 0, d + 64, 64,
        q3 (by omega) d h4,
        ⟨0, by ring⟩, by ring,
        q3 (by omega) _ (by rw [show (64 : ZMod (2 ^ e)) = ((64 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hmod32_eq]; omega),
        ⟨8, by norm_num⟩, by ring,
        fun h => hne_nat 0 64 (by omega) (by omega) (by omega) (by simpa using add_left_cancel (show d + (0 : ZMod (2 ^ e)) = d + 64 by simpa using h))⟩
    · -- d ≡ 12 (mod 32): (16, 16 - d) and (144, 144 - d)
      refine ⟨16, 16 - d, 144, 144 - d,
        ⟨4, by norm_num⟩,
        q3 (by omega) _ (by rw [show (16 : ZMod (2 ^ e)) = ((16 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hneg_mod32]; omega),
        by ring,
        ⟨12, by norm_num⟩,
        q3 (by omega) _ (by rw [show (144 : ZMod (2 ^ e)) = ((144 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hneg_mod32]; omega),
        by ring,
        hne_nat 16 144 (by omega) (by omega) (by omega)⟩
    · -- d ≡ 20 (mod 32): (d + 16, 16) and (d + 144, 144)
      refine ⟨d + 16, 16, d + 144, 144,
        q3 (by omega) _ (by rw [show (16 : ZMod (2 ^ e)) = ((16 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hmod32_eq]; omega),
        ⟨4, by norm_num⟩, by ring,
        q3 (by omega) _ (by rw [show (144 : ZMod (2 ^ e)) = ((144 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hmod32_eq]; omega),
        ⟨12, by norm_num⟩, by ring,
        fun h => hne_nat 16 144 (by omega) (by omega) (by omega) (by simpa using add_left_cancel h)⟩
    · -- d ≡ 28 (mod 32): (0, 0 - d) and (64, 64 - d)
      refine ⟨0, 0 - d, 64, 64 - d,
        ⟨0, by ring⟩,
        q3 (by omega) _ (by rw [← Nat.cast_zero, hneg_mod32]; omega),
        by ring,
        ⟨8, by norm_num⟩,
        q3 (by omega) _ (by rw [show (64 : ZMod (2 ^ e)) = ((64 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hneg_mod32]; omega),
        by ring,
        by simpa using hne_nat 0 64 (by omega) (by omega) (by omega)⟩
  · -- d ≡ 5 (mod 8): (d + 4, 4) and (d + 36, 36)
    refine ⟨d + 4, 4, d + 36, 36,
      q1 (by omega) _ (by rw [show (4 : ZMod (2 ^ e)) = ((4 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hmod8_eq]; omega),
      ⟨2, by norm_num⟩, by ring,
      q1 (by omega) _ (by rw [show (36 : ZMod (2 ^ e)) = ((36 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hmod8_eq]; omega),
      ⟨6, by norm_num⟩, by ring,
      fun h => hne_nat 4 36 (by omega) (by omega) (by omega) (by simpa using add_left_cancel h)⟩
  · -- d ≡ 6 (mod 8): impossible!
    exfalso
    have ha8 := hsq_mod8 a ha
    have hb8 := hsq_mod8 b hb
    have hsum : d + b = a := by rw [← hab]; ring
    have hval : (d.val + b.val) % 8 = a.val % 8 := by
      have h8 : 8 ∣ 2 ^ e := dvd_trans (show 8 ∣ 2 ^ 8 by decide) (pow_dvd_pow 2 he)
      have : d + b = ((d.val + b.val : ℕ) : ZMod (2 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hsum, this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8]
    omega
  · -- d ≡ 7 (mod 8): (0, 0 - d) and (64, 64 - d)
    refine ⟨0, 0 - d, 64, 64 - d,
      ⟨0, by ring⟩,
      q1 (by omega) _ (by rw [← Nat.cast_zero, hneg_mod8]; omega),
      by ring,
      ⟨8, by norm_num⟩,
      q1 (by omega) _ (by rw [show (64 : ZMod (2 ^ e)) = ((64 : ℕ) : ZMod (2 ^ e)) from Nat.cast_ofNat.symm, hneg_mod8]; omega),
      by ring,
      by simpa using hne_nat 0 64 (by omega) (by omega) (by omega)⟩

private lemma q9 {e : ℕ} (he : 3 ≤ e) : ¬ q31 (3 ^ e) := by
  haveI : NeZero (3 ^ e) := ⟨by positivity⟩
  have h27 : 27 ≤ 3 ^ e := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) he
  have h3dvd : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
  have hmod3_eq : ∀ z : ZMod (3 ^ e), ∀ c : ℕ,
      (z + (c : ZMod (3 ^ e))).val % 3 = (z.val + c) % 3 := by
    intro z c
    have : z + (c : ZMod (3 ^ e)) = ((z.val + c : ℕ) : ZMod (3 ^ e)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  have hneg_mod3 : ∀ z : ZMod (3 ^ e), ∀ c : ℕ,
      ((c : ZMod (3 ^ e)) - z).val % 3 = (c + (3 - z.val % 3)) % 3 := by
    intro z c
    have hsum : ((c : ZMod (3 ^ e)) - z) + z = (c : ZMod (3 ^ e)) := sub_add_cancel _ _
    have hval := congrArg (fun w : ZMod (3 ^ e) => w.val % 3) hsum
    have hlhs : (((c : ZMod (3 ^ e)) - z) + z).val % 3 = ((((c : ZMod (3 ^ e)) - z).val + z.val) % 3) := by
      have : ((c : ZMod (3 ^ e)) - z) + z = ((((c : ZMod (3 ^ e)) - z).val + z.val : ℕ) : ZMod (3 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
    have hrhs : (c : ZMod (3 ^ e)).val % 3 = c % 3 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
    rw [hlhs, hrhs] at hval
    omega
  have hsq1 : ∀ u : ZMod (3 ^ e), u.val % 3 = 1 → IsSquare u := fun u hu =>
    q7 (by decide : Nat.Prime 3) (by decide) (by omega) u
      (by omega) ⟨1, by change 1 % 3 = u.val % 3; omega⟩
  have hne_nat : ∀ a b : ℕ, a < 27 → b < 27 → a ≠ b → (a : ZMod (3 ^ e)) ≠ (b : ZMod (3 ^ e)) := by
    intro a b ha hb hab heq
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact hab this
  refine q6 fun d _ => ?_
  have hd3 := Nat.mod_lt d.val (by omega : 0 < 3)
  interval_cases hr : d.val % 3
  · -- d ≡ 0 (mod 3): (d + 1, 1) and (d + 4, 4)
    refine ⟨d + 1, 1, d + 4, 4,
      hsq1 _ (by rw [← Nat.cast_one, hmod3_eq]; omega),
      ⟨1, by ring⟩, by ring,
      hsq1 _ (by rw [show (4 : ZMod (3 ^ e)) = ((4 : ℕ) : ZMod (3 ^ e)) from Nat.cast_ofNat.symm, hmod3_eq]; omega),
      ⟨2, by norm_num⟩, by ring,
      fun h => hne_nat 1 4 (by omega) (by omega) (by omega) (by simpa using add_left_cancel h)⟩
  · -- d ≡ 1 (mod 3): (d, 0) and (d + 9, 9)
    refine ⟨d, 0, d + 9, 9,
      hsq1 d hr, ⟨0, by ring⟩, by ring,
      hsq1 _ (by rw [show (9 : ZMod (3 ^ e)) = ((9 : ℕ) : ZMod (3 ^ e)) from Nat.cast_ofNat.symm, hmod3_eq]; omega),
      ⟨3, by norm_num⟩, by ring,
      fun h => hne_nat 0 9 (by omega) (by omega) (by omega) (by simpa using add_left_cancel (show d + (0 : ZMod (3 ^ e)) = d + 9 by simpa using h))⟩
  · -- d ≡ 2 (mod 3): (0, 0 - d) and (9, 9 - d)
    refine ⟨0, 0 - d, 9, 9 - d,
      ⟨0, by ring⟩,
      hsq1 _ (by rw [← Nat.cast_zero, hneg_mod3]; omega),
      by ring,
      ⟨3, by norm_num⟩,
      hsq1 _ (by rw [show (9 : ZMod (3 ^ e)) = ((9 : ℕ) : ZMod (3 ^ e)) from Nat.cast_ofNat.symm, hneg_mod3]; omega),
      by ring,
      by simpa using hne_nat 0 9 (by omega) (by omega) (by omega)⟩

private lemma q11 {e : ℕ} (he : 2 ≤ e) : ¬ q31 (5 ^ e) := by
  haveI : NeZero (5 ^ e) := ⟨by positivity⟩
  have h25 : 25 ≤ 5 ^ e := by
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ e := Nat.pow_le_pow_right (by omega) he
  have h5dvd : 5 ∣ 5 ^ e := dvd_pow_self 5 (by omega)
  have hmod5_eq : ∀ z : ZMod (5 ^ e), ∀ c : ℕ,
      (z + (c : ZMod (5 ^ e))).val % 5 = (z.val + c) % 5 := by
    intro z c
    have : z + (c : ZMod (5 ^ e)) = ((z.val + c : ℕ) : ZMod (5 ^ e)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h5dvd]
  have hneg_mod5 : ∀ z : ZMod (5 ^ e), ∀ c : ℕ,
      ((c : ZMod (5 ^ e)) - z).val % 5 = (c + (5 - z.val % 5)) % 5 := by
    intro z c
    have hsum : ((c : ZMod (5 ^ e)) - z) + z = (c : ZMod (5 ^ e)) := sub_add_cancel _ _
    have hval := congrArg (fun w : ZMod (5 ^ e) => w.val % 5) hsum
    have hlhs : (((c : ZMod (5 ^ e)) - z) + z).val % 5 = ((((c : ZMod (5 ^ e)) - z).val + z.val) % 5) := by
      have : ((c : ZMod (5 ^ e)) - z) + z = ((((c : ZMod (5 ^ e)) - z).val + z.val : ℕ) : ZMod (5 ^ e)) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h5dvd]
    have hrhs : (c : ZMod (5 ^ e)).val % 5 = c % 5 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h5dvd]
    rw [hlhs, hrhs] at hval
    omega
  have hsq1 : ∀ u : ZMod (5 ^ e), u.val % 5 = 1 → IsSquare u := fun u hu =>
    q7 (by decide : Nat.Prime 5) (by decide) (by omega) u
      (by omega) ⟨1, by change 1 % 5 = u.val % 5; omega⟩
  have hsq4 : ∀ u : ZMod (5 ^ e), u.val % 5 = 4 → IsSquare u := fun u hu =>
    q7 (by decide : Nat.Prime 5) (by decide) (by omega) u
      (by omega) ⟨2, by change 4 % 5 = u.val % 5; omega⟩
  have hne_nat : ∀ a b : ℕ, a < 25 → b < 25 → a ≠ b → (a : ZMod (5 ^ e)) ≠ (b : ZMod (5 ^ e)) := by
    intro a b ha hb hab heq
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact hab this
  refine q6 fun d _ => ?_
  have hd5 := Nat.mod_lt d.val (by omega : 0 < 5)
  interval_cases hr : d.val % 5
  · -- d ≡ 0 (mod 5): (d + 1, 1) and (d + 4, 4)
    refine ⟨d + 1, 1, d + 4, 4,
      hsq1 _ (by rw [← Nat.cast_one, hmod5_eq]; omega),
      ⟨1, by ring⟩, by ring,
      hsq4 _ (by rw [show (4 : ZMod (5 ^ e)) = ((4 : ℕ) : ZMod (5 ^ e)) from Nat.cast_ofNat.symm, hmod5_eq]; omega),
      ⟨2, by norm_num⟩, by ring,
      fun h => hne_nat 1 4 (by omega) (by omega) (by omega) (by simpa using add_left_cancel h)⟩
  · -- d ≡ 1 (mod 5): (d, 0) and (0, 0 - d)
    refine ⟨d, 0, 0, 0 - d,
      hsq1 d hr, ⟨0, by ring⟩, by ring,
      ⟨0, by ring⟩,
      hsq4 _ (by rw [← Nat.cast_zero, hneg_mod5]; omega),
      by ring,
      fun h => by rw [h, ZMod.val_zero] at hr; omega⟩
  · -- d ≡ 2 (mod 5): (d + 4, 4) and (d + 9, 9)
    refine ⟨d + 4, 4, d + 9, 9,
      hsq1 _ (by rw [show (4 : ZMod (5 ^ e)) = ((4 : ℕ) : ZMod (5 ^ e)) from Nat.cast_ofNat.symm, hmod5_eq]; omega),
      ⟨2, by norm_num⟩, by ring,
      hsq1 _ (by rw [show (9 : ZMod (5 ^ e)) = ((9 : ℕ) : ZMod (5 ^ e)) from Nat.cast_ofNat.symm, hmod5_eq]; omega),
      ⟨3, by norm_num⟩, by ring,
      fun h => hne_nat 4 9 (by omega) (by omega) (by omega) (by simpa using add_left_cancel h)⟩
  · -- d ≡ 3 (mod 5): (4, 4 - d) and (9, 9 - d)
    refine ⟨4, 4 - d, 9, 9 - d,
      ⟨2, by norm_num⟩,
      hsq1 _ (by rw [show (4 : ZMod (5 ^ e)) = ((4 : ℕ) : ZMod (5 ^ e)) from Nat.cast_ofNat.symm, hneg_mod5]; omega),
      by ring,
      ⟨3, by norm_num⟩,
      hsq1 _ (by rw [show (9 : ZMod (5 ^ e)) = ((9 : ℕ) : ZMod (5 ^ e)) from Nat.cast_ofNat.symm, hneg_mod5]; omega),
      by ring,
      hne_nat 4 9 (by omega) (by omega) (by omega)⟩
  · -- d ≡ 4 (mod 5): (d, 0) and (0, 0 - d)
    refine ⟨d, 0, 0, 0 - d,
      hsq4 d hr, ⟨0, by ring⟩, by ring,
      ⟨0, by ring⟩,
      hsq1 _ (by rw [← Nat.cast_zero, hneg_mod5]; omega),
      by ring,
      fun h => by rw [h, ZMod.val_zero] at hr; omega⟩

/-- For EVERY prime `p ≥ 7` and `e ≥ 1`, `¬ q31 (p ^ e)` via direct algebraic
parametrization `(x(u), y(u)) = ((u + d*u⁻¹)/2, (u - d*u⁻¹)/2)` (works uniformly whether `p ∣ d` or `p ∤ d`)! -/
private lemma q2 {p e : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (he : 1 ≤ e) :
    ¬ q31 (p ^ e) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcop2 : Nat.Coprime 2 (p ^ e) :=
    (Nat.coprime_primes (by decide : Nat.Prime 2) hp |>.mpr (by omega)).pow_right e
  let u2 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 2 hcop2
  let inv2 : ZMod (p ^ e) := (u2⁻¹ : (ZMod (p ^ e))ˣ)
  have h2inv : (2 : ZMod (p ^ e)) * inv2 = 1 := by
    have h2u : (u2 : ZMod (p ^ e)) = 2 := ZMod.coe_unitOfCoprime 2 hcop2
    rw [← h2u]; exact Units.mul_inv u2
  let π : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  refine q6 fun d _ => ?_
  let dp : ZMod p := π d
  let bad : Finset (ZMod p) := {0, 1, -1, dp, -dp}
  have hbad_card : bad.card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    have h1 : bad.card ≤ 5 := by
      calc bad.card ≤ ({1, -1, dp, -dp} : Finset (ZMod p)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({-1, dp, -dp} : Finset (ZMod p)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({dp, -dp} : Finset (ZMod p)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({-dp} : Finset (ZMod p)).card + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 5 := by simp
    omega
  obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
  obtain ⟨hw0, hw1, hwm1, hwd, hwmd⟩ := hw_not
  have hw_pos : 0 < w.val := Nat.pos_of_ne_zero fun h0 => hw0 (by rw [← ZMod.natCast_zmod_val w, h0, Nat.cast_zero])
  have hw_lt : w.val < p := w.val_lt
  have hcop_w : Nat.Coprime w.val (p ^ e) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw_pos hw_lt)).symm).pow_right e
  let uw : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime w.val hcop_w
  let x1 : ZMod (p ^ e) := inv2 * (1 + d)
  let y1 : ZMod (p ^ e) := inv2 * (1 - d)
  let x2 : ZMod (p ^ e) := inv2 * ((uw : ZMod (p ^ e)) + d * (uw⁻¹ : (ZMod (p ^ e))ˣ))
  let y2 : ZMod (p ^ e) := inv2 * ((uw : ZMod (p ^ e)) - d * (uw⁻¹ : (ZMod (p ^ e))ˣ))
  have hdiff1 : x1 * x1 - y1 * y1 = d := by
    dsimp only [x1, y1]
    have h4 : (4 : ZMod (p ^ e)) * inv2 * inv2 = 1 := by
      calc (4 : ZMod (p ^ e)) * inv2 * inv2
          = ((2 : ZMod (p ^ e)) * inv2) * ((2 : ZMod (p ^ e)) * inv2) := by ring
        _ = 1 * 1 := by rw [h2inv]
        _ = 1 := by ring
    calc inv2 * (1 + d) * (inv2 * (1 + d)) - inv2 * (1 - d) * (inv2 * (1 - d))
        = (4 * inv2 * inv2) * d := by ring
      _ = d := by rw [h4, one_mul]
  have hdiff2 : x2 * x2 - y2 * y2 = d := by
    dsimp only [x2, y2]
    have h4 : (4 : ZMod (p ^ e)) * inv2 * inv2 = 1 := by
      calc (4 : ZMod (p ^ e)) * inv2 * inv2
          = ((2 : ZMod (p ^ e)) * inv2) * ((2 : ZMod (p ^ e)) * inv2) := by ring
        _ = 1 * 1 := by rw [h2inv]
        _ = 1 := by ring
    have huw : (uw : ZMod (p ^ e)) * (uw⁻¹ : (ZMod (p ^ e))ˣ) = 1 := Units.mul_inv uw
    calc inv2 * ((uw : ZMod (p ^ e)) + d * (uw⁻¹ : (ZMod (p ^ e))ˣ)) *
            (inv2 * ((uw : ZMod (p ^ e)) + d * (uw⁻¹ : (ZMod (p ^ e))ˣ))) -
          inv2 * ((uw : ZMod (p ^ e)) - d * (uw⁻¹ : (ZMod (p ^ e))ˣ)) *
            (inv2 * ((uw : ZMod (p ^ e)) - d * (uw⁻¹ : (ZMod (p ^ e))ˣ)))
        = (4 * inv2 * inv2) * ((uw : ZMod (p ^ e)) * (uw⁻¹ : (ZMod (p ^ e))ˣ)) * d := by ring
      _ = d := by rw [h4, huw, one_mul, one_mul]
  refine ⟨x1 * x1, y1 * y1, x2 * x2, y2 * y2, ⟨x1, rfl⟩, ⟨y1, rfl⟩, hdiff1, ⟨x2, rfl⟩, ⟨y2, rfl⟩, hdiff2, ?_⟩
  intro heq
  -- Multiply by 4 * uw^2 and project to ZMod p!
  have hmul : (2 * x1) * (2 * x1) * ((uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e))) =
      (2 * x2) * (2 * x2) * ((uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e))) := by
    calc (2 * x1) * (2 * x1) * ((uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e)))
        = 4 * (x1 * x1) * ((uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e))) := by ring
      _ = 4 * (x2 * x2) * ((uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e))) := by rw [heq]
      _ = (2 * x2) * (2 * x2) * ((uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e))) := by ring
  have h2x1 : 2 * x1 = 1 + d := by
    dsimp only [x1]; rw [← mul_assoc, h2inv, one_mul]
  have h2x2 : 2 * x2 = (uw : ZMod (p ^ e)) + d * (uw⁻¹ : (ZMod (p ^ e))ˣ) := by
    dsimp only [x2]; rw [← mul_assoc, h2inv, one_mul]
  have h2x2_uw : (2 * x2) * (uw : ZMod (p ^ e)) = (uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e)) + d := by
    rw [h2x2]
    have huw : (uw⁻¹ : (ZMod (p ^ e))ˣ) * (uw : ZMod (p ^ e)) = 1 := Units.inv_mul uw
    calc ((uw : ZMod (p ^ e)) + d * (uw⁻¹ : (ZMod (p ^ e))ˣ)) * (uw : ZMod (p ^ e))
        = (uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e)) + d * ((uw⁻¹ : (ZMod (p ^ e))ˣ) * (uw : ZMod (p ^ e))) := by ring
      _ = (uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e)) + d := by rw [huw, mul_one]
  have hpoly : (1 + d) ^ 2 * (uw : ZMod (p ^ e)) ^ 2 = ((uw : ZMod (p ^ e)) ^ 2 + d) ^ 2 := by
    calc (1 + d) ^ 2 * (uw : ZMod (p ^ e)) ^ 2
        = (2 * x1) * (2 * x1) * ((uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e))) := by rw [h2x1]; ring
      _ = (2 * x2) * (2 * x2) * ((uw : ZMod (p ^ e)) * (uw : ZMod (p ^ e))) := hmul
      _ = ((2 * x2) * (uw : ZMod (p ^ e))) * ((2 * x2) * (uw : ZMod (p ^ e))) := by ring
      _ = ((uw : ZMod (p ^ e)) ^ 2 + d) ^ 2 := by rw [h2x2_uw]; ring
  have hpi_uw : π (uw : ZMod (p ^ e)) = w := by
    rw [ZMod.coe_unitOfCoprime w.val hcop_w, map_natCast, ZMod.natCast_zmod_val]
  have hpi := congrArg π hpoly
  simp only [map_mul, map_pow, map_add, map_one, hpi_uw] at hpi
  have hfac : (w - 1) * (w + 1) * (w - dp) * (w + dp) = 0 := by
    change (1 + dp) ^ 2 * w ^ 2 = (w ^ 2 + dp) ^ 2 at hpi
    linear_combination -hpi
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hw1 (sub_eq_zero.mp h1)
      · exact hwm1 (eq_neg_of_add_eq_zero_left h2)
    · exact hwd (sub_eq_zero.mp h3)
  · exact hwmd (eq_neg_of_add_eq_zero_left h4)

/-! ### Part 5: Positive prime powers (`decide`) and full characterization -/

private lemma q26 : q31 1 := by
  rw [← q4 (by omega)]; exact ⟨0, by decide⟩
private lemma q28 : q31 4 := by
  rw [← q4 (by omega)]; exact ⟨1, by decide⟩
private lemma q27 : q31 8 := by
  rw [← q4 (by omega)]; exact ⟨1, by decide⟩
private lemma q24 : q31 16 := by
  rw [← q4 (by omega)]; exact ⟨1, by decide⟩
private lemma q21 : q31 32 := by
  rw [← q4 (by omega)]; exact ⟨3, by decide⟩
private lemma q22 : q31 64 := by
  rw [← q4 (by omega)]; exact ⟨4, by decide⟩
private lemma q20 : q31 128 := by
  refine ⟨12, (16, 4), ⟨⟨4, by decide⟩, ⟨2, by decide⟩, by decide⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩, hsub⟩
  have h128 : ((x.val * x.val : ℕ) : ZMod 128) = ((y.val * y.val + 12 : ℕ) : ZMod 128) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← hsub]; ring
  have hmod128 : x.val * x.val ≡ y.val * y.val + 12 [MOD 128] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp h128
  have hmod32 : (x.val * x.val) % 32 = (y.val * y.val + 12) % 32 :=
    Nat.ModEq.of_dvd (by decide : 32 ∣ 128) hmod128
  have hx8 : x.val % 8 = 4 := by
    have h16 : ∀ a b : Fin 16, (a.1 * a.1) % 32 = (b.1 * b.1 + 12) % 32 → a.1 % 8 = 4 := by decide
    have hsq16 : ∀ n : ℕ, (n * n) % 32 = ((n % 16) * (n % 16)) % 32 := by
      intro n
      have hq : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
      set q := n / 16; set r := n % 16
      have hmul : n * n = 32 * (8 * q * q + q * r) + r * r := by rw [hq]; ring
      rw [hmul]; omega
    have hcond : ((x.val % 16) * (x.val % 16)) % 32 = ((y.val % 16) * (y.val % 16) + 12) % 32 := by
      rw [← hsq16 x.val, hmod32]
      have hy := hsq16 y.val
      omega
    have hres := h16 ⟨x.val % 16, Nat.mod_lt _ (by omega)⟩ ⟨y.val % 16, Nat.mod_lt _ (by omega)⟩ hcond
    dsimp only at hres
    omega
  -- Now x.val = 8 * q + 4, so x.val^2 = 64 * q * (q + 1) + 16 ≡ 16 (mod 128)!
  have hxsq : x.val * x.val % 128 = 16 := by
    have hq : x.val = 8 * (x.val / 8) + 4 := by omega
    set q := x.val / 8
    have hmul : x.val * x.val = 64 * (q * (q + 1)) + 16 := by rw [hq]; ring
    have heven : 2 ∣ q * (q + 1) := Nat.even_mul_succ_self q |>.two_dvd
    rcases heven with ⟨k, hk⟩
    rw [hmul, hk]; omega
  have ha16 : x * x = 16 := by
    have h1 : x * x = ((x.val * x.val : ℕ) : ZMod 128) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h1, ← ZMod.natCast_mod, hxsq]; rfl
  have hb4 : y * y = 4 := by
    have : y * y = x * x - 12 := by rw [← hsub]; ring
    rw [this, ha16]; decide
  exact Prod.ext ha16 hb4
private lemma q30 : q31 3 := by
  rw [← q4 (by omega)]; exact ⟨1, by decide⟩
private lemma q29 : q31 9 := by
  rw [← q4 (by omega)]; exact ⟨1, by decide⟩
private lemma q25 : q31 5 := by
  rw [← q4 (by omega)]; exact ⟨2, by decide⟩

private lemma q18 {a b c : ℕ}
    (ha : a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7)
    (hb : b ≤ 2) (hc : c ≤ 1) :
    q31 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have h2 : q31 (2 ^ a) := by
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact q26
    · exact q28
    · exact q27
    · exact q24
    · exact q21
    · exact q22
    · exact q20
  have h3 : q31 (3 ^ b) := by
    interval_cases b
    · exact q26
    · exact q30
    · exact q29
  have h5 : q31 (5 ^ c) := by
    interval_cases c
    · exact q26
    · exact q25
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
    (show Nat.Coprime 2 3 by decide).pow a b
  have hcop23_5 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
    ((show Nat.Coprime 2 5 by decide).pow a c).mul_left ((show Nat.Coprime 3 5 by decide).pow b c)
  rw [q15 hcop23_5, q15 hcop23]
  exact ⟨⟨h2, h3⟩, h5⟩

private lemma q10 {k : ℕ} :
    k ∈ a316976List ↔
      ∃ a b c : ℕ, (a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7) ∧
        b ≤ 2 ∧ c ≤ 1 ∧ k = 2 ^ a * 3 ^ b * 5 ^ c := by
  constructor
  · intro hk
    have hcheck : ∀ x ∈ a316976List,
        ∃ a ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        ∃ b ∈ ({0, 1, 2} : Finset ℕ),
        ∃ c ∈ ({0, 1} : Finset ℕ),
          x = 2 ^ a * 3 ^ b * 5 ^ c := by decide
    obtain ⟨a, ha, b, hb, c, hc, heq⟩ := hcheck k hk
    refine ⟨a, b, c, ?_, ?_, ?_, heq⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha; exact ha
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc; omega
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      interval_cases b <;> interval_cases c <;> decide

/-- Split off the exact `p`-adic power `p ^ e` from `k ≥ 1`: `k = p ^ e * m` with `¬ p ∣ m`. -/
private lemma q19 {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ∃ e m : ℕ, k = p ^ e * m ∧ Nat.Coprime (p ^ e) m ∧ ¬ p ∣ m := by
  let e := k.factorization p
  have hpe : p ^ e ∣ k := Nat.ordProj_dvd k p
  rcases hpe with ⟨m, hm⟩
  have hndiv : ¬ p ∣ m := by
    intro hpm
    have hpow : p ^ (e + 1) ∣ k := by
      rcases hpm with ⟨r, rfl⟩
      exact ⟨r, by rw [hm, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
    omega
  refine ⟨e, m, hm, (hp.coprime_iff_not_dvd.mpr hndiv).pow_left e, hndiv⟩

theorem solve :
    ∀ k : ℕ, 1 ≤ k → (HasUniqueQRDiff k ↔ k ∈ a316976List) := by
  intro k hk
  rw [q4 hk, q10]
  constructor
  · intro hU
    -- Split off powers of 2, 3, 5
    obtain ⟨a, m1, hk1, hcop2, hndiv2⟩ := q19 hk (by decide : Nat.Prime 2)
    have hm1_pos : 1 ≤ m1 := by
      by_contra h0; have hm : m1 = 0 := by omega
      rw [hm, mul_zero] at hk1; omega
    obtain ⟨b, m2, hm1_eq, hcop3, hndiv3⟩ := q19 hm1_pos (by decide : Nat.Prime 3)
    have hm2_pos : 1 ≤ m2 := by
      by_contra h0; have hm : m2 = 0 := by omega
      rw [hm, mul_zero] at hm1_eq; omega
    obtain ⟨c, m3, hm2_eq, hcop5, hndiv5⟩ := q19 hm2_pos (by decide : Nat.Prime 5)
    have hm3_pos : 1 ≤ m3 := by
      by_contra h0; have hm : m3 = 0 := by omega
      rw [hm, mul_zero] at hm2_eq; omega
    have hk_eq : k = 2 ^ a * (3 ^ b * (5 ^ c * m3)) := by rw [hk1, hm1_eq, hm2_eq]
    have hU2 : q31 (2 ^ a) := ((q15 hcop2).mp (by rwa [← hk1])).1
    have hUm1 : q31 m1 := ((q15 hcop2).mp (by rwa [← hk1])).2
    have hU3 : q31 (3 ^ b) := ((q15 hcop3).mp (by rwa [← hm1_eq])).1
    have hUm2 : q31 m2 := ((q15 hcop3).mp (by rwa [← hm1_eq])).2
    have hU5 : q31 (5 ^ c) := ((q15 hcop5).mp (by rwa [← hm2_eq])).1
    have hUm3 : q31 m3 := ((q15 hcop5).mp (by rwa [← hm2_eq])).2
    have ha_ne1 : a ≠ 1 := by rintro rfl; exact q16 (by simpa using hU2)
    have ha_le7 : a ≤ 7 := by
      by_contra hgt; exact q13 (by omega) hU2
    have hb_le2 : b ≤ 2 := by
      by_contra hgt; exact q9 (by omega) hU3
    have hc_le1 : c ≤ 1 := by
      by_contra hgt; exact q11 (by omega) hU5
    have hm3_eq1 : m3 = 1 := by
      by_contra hne1
      let p := m3.minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpm3 : p ∣ m3 := Nat.minFac_dvd m3
      have hp_ne2 : p ≠ 2 := fun h => hndiv2 (by rw [hm1_eq, hm2_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h ▸ hpm3) _) _)
      have hp_ne3 : p ≠ 3 := fun h => hndiv3 (by rw [hm2_eq]; exact dvd_mul_of_dvd_right (h ▸ hpm3) _)
      have hp_ne5 : p ≠ 5 := fun h => hndiv5 (h ▸ hpm3)
      have hp7 : 7 ≤ p := by
        have hp2 := hp.two_le
        by_contra hlt
        interval_cases p
        · exact hp_ne2 rfl
        · exact hp_ne3 rfl
        · exact absurd hp (by decide)
        · exact hp_ne5 rfl
        · exact absurd hp (by decide)
      obtain ⟨e, m4, hm3_eq, hcop_p, hndiv_p⟩ := q19 hm3_pos hp
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0; simp only [pow_zero, one_mul] at hm3_eq
        exact hndiv_p (hm3_eq ▸ hpm3)
      exact q2 hp hp7 he1 (((q15 hcop_p).mp (by rwa [← hm3_eq])).1)
    refine ⟨a, b, c, by omega, hb_le2, hc_le1, ?_⟩
    rw [hk_eq, hm3_eq1, mul_one]; ring
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    exact q18 ha hb hc

end OMA.A316976Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a316976.main :=
  OMA.A316976Proof.solve
