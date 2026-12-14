import OMAReductions.R_oeis_a052274_R1
import Mathlib

-- Step oeis-a052274.R1.H1: hypothesis H1 of reduction oeis-a052274.R1.
-- The body below is the merged root proof proofs/oeis-a052274.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a052274_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
-- Problem: A052274: Number of distinct 5th powers mod n.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Adapted from the merged proof proofs/oeis-a052273.lean on main (Mathar's analogous formulas
for 4th powers), with 4 replaced by 5. Modulo p^e (e >= 1) the 5th powers are the 5th powers of
units together with the multiples of p: for e <= 5 those are just 0, and for e + 5 they are
p^5 times the 5th powers mod p^e, so a(p^(e+5)) = U(p^(e+5)) + a(p^e), where U(p^e) is the
number of 5th powers of units. The unit group is cyclic for odd p, so
U(p^e) = phi(p^e)/gcd(phi(p^e), 5); for p = 2 its order 2^(e-1) is prime to 5, so x -> x^5 is a
bijection and U(2^e) = 2^(e-1). The formulas then follow by induction on e in steps of 5. -/

namespace OMA.P_oeis_a052274

open OMA.S_oeis_a052274

/-- Number of 5th powers in `(ZMod n)ˣ`. -/
private noncomputable def unitPow5 (n : ℕ) : ℕ :=
  Nat.card (Set.range (fun u : (ZMod n)ˣ => u ^ 5))

private lemma card_range_pow_cyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G] (k : ℕ) :
    Nat.card (Set.range (fun u : G => u ^ k)) = Fintype.card G / Nat.gcd (Fintype.card G) k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hrange : Set.range (fun u : G => u ^ k) = (Subgroup.zpowers (g ^ k) : Set G) := by
    ext y
    simp only [Set.mem_range, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      exact ⟨m, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨g ^ m, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩
  rw [hrange]
  change Nat.card (Subgroup.zpowers (g ^ k)) = _
  rw [Nat.card_zpowers, orderOf_pow, hord]

private lemma card_range_pow_coprime {G : Type*} [Group G] (k : ℕ)
    (h : (Nat.card G).Coprime k) : Nat.card (Set.range (fun u : G => u ^ k)) = Nat.card G := by
  have hs : Function.Surjective (fun u : G => u ^ k) := (powCoprime h).surjective
  rw [Set.range_eq_univ.mpr hs, Nat.card_univ]

/-- For an odd prime p, the unit group mod p^e is cyclic. -/
private lemma unitPow5_odd_prime_pow (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    unitPow5 (p ^ e) = ((p - 1) * p ^ (e - 1)) / Nat.gcd ((p - 1) * p ^ (e - 1)) 5 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  unfold unitPow5
  rw [card_range_pow_cyclic 5, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega),
    mul_comm]

/-- For p = 2 the 5th power map on units is a bijection. -/
private lemma unitPow5_two_pow (e : ℕ) (he : 1 ≤ e) : unitPow5 (2 ^ e) = 2 ^ (e - 1) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by decide)⟩
  have hcard : Nat.card (ZMod (2 ^ e))ˣ = 2 ^ (e - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    ring
  have hcop : (Nat.card (ZMod (2 ^ e))ˣ).Coprime 5 := by
    rw [hcard]
    exact Nat.Coprime.pow_left _ (by norm_num)
  unfold unitPow5
  rw [card_range_pow_coprime 5 hcop, hcard]

/-- For a prime p other than 5. -/
private lemma unitPow5_prime_pow (p e : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (he : 1 ≤ e) :
    unitPow5 (p ^ e) = ((p - 1) * p ^ (e - 1)) / Nat.gcd (p - 1) 5 := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [unitPow5_two_pow e he]
    norm_num
  · rw [unitPow5_odd_prime_pow p e hp hp2 he]
    have hcop_p5 : Nat.Coprime p 5 :=
      (Nat.coprime_primes hp (by norm_num)).mpr hp5
    have hcop : Nat.Coprime (p ^ (e - 1)) 5 := hcop_p5.pow_left (e - 1)
    have hgcd : Nat.gcd ((p - 1) * p ^ (e - 1)) 5 = Nat.gcd (p - 1) 5 := by
      rw [mul_comm, Nat.gcd_comm, hcop.gcd_mul_left_cancel_right, Nat.gcd_comm]
    rw [hgcd]

private lemma isUnit_zmod_prime_pow_iff (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (x : ZMod (p ^ e)) :
    IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have h1 : IsUnit (x.val : ZMod (p ^ e)) ↔ Nat.Coprime x.val (p ^ e) :=
    ZMod.isUnit_iff_coprime x.val (p ^ e)
  rw [ZMod.natCast_zmod_val] at h1
  rw [h1]
  have hcop_iff : Nat.Coprime x.val (p ^ e) ↔ Nat.Coprime x.val p := by
    constructor
    · intro h; exact h.coprime_dvd_right (dvd_pow_self p (by omega))
    · intro h; exact h.pow_right e
  rw [hcop_iff, hp.coprime_iff_not_dvd.symm]
  exact Nat.coprime_comm

private lemma a_base (p e : ℕ) (hp : p.Prime) (he1 : 1 ≤ e) (he5 : e ≤ 5) :
    a (p ^ e) = 1 + unitPow5 (p ^ e) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have : Fact (1 < p ^ e) := ⟨hpe_gt1⟩
  set U : Set (ZMod (p ^ e)) := Set.range (fun u : (ZMod (p ^ e))ˣ => (u : ZMod (p ^ e)) ^ 5)
  have hU_card : Nat.card U = unitPow5 (p ^ e) := by
    unfold unitPow5 U
    have heq : Set.range (fun u : (ZMod (p ^ e))ˣ => u ^ 5) ≃
        Set.range (fun u : (ZMod (p ^ e))ˣ => (u : ZMod (p ^ e)) ^ 5) :=
      Equiv.ofBijective
        (fun ⟨y, hy⟩ => ⟨(y : ZMod (p ^ e)), by rcases hy with ⟨u, rfl⟩; exact ⟨u, by simp⟩⟩)
        ⟨fun a b hab => by ext1; apply Units.ext; exact congrArg Subtype.val hab,
         fun ⟨y, hy⟩ => by rcases hy with ⟨u, rfl⟩; exact ⟨⟨u ^ 5, ⟨u, rfl⟩⟩, by ext; simp⟩⟩
    exact (Nat.card_congr heq).symm
  have h0_not_U : (0 : ZMod (p ^ e)) ∉ U := by
    rintro ⟨u, hu⟩
    have hunit : IsUnit ((0 : ZMod (p ^ e))) := hu ▸ (u ^ 5).isUnit
    have h01 : (0 : ZMod (p ^ e)) = 1 := by
      rcases hunit with ⟨v, hv⟩
      have := v.mul_inv; rw [hv, zero_mul] at this; exact this
    have := congrArg ZMod.val h01
    rw [ZMod.val_zero, ZMod.val_one] at this; omega
  have hrange : Set.range (fun x : ZMod (p ^ e) => x ^ 5) = insert 0 U := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, U]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hpdiv : p ∣ x.val
      · left
        have hp5 : p ^ 5 ∣ x.val ^ 5 := pow_dvd_pow_of_dvd hpdiv 5
        have hpe : p ^ e ∣ x.val ^ 5 := dvd_trans (Nat.pow_dvd_pow p he5) hp5
        have hx : (x.val : ZMod (p ^ e)) = x := ZMod.natCast_zmod_val x
        rw [← hx, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact hpe
      · right
        rcases (isUnit_zmod_prime_pow_iff p e hp he1 x).mpr hpdiv with ⟨u, rfl⟩
        exact ⟨u, rfl⟩
    · rintro (rfl | ⟨u, rfl⟩)
      · exact ⟨0, zero_pow (by decide)⟩
      · exact ⟨(u : ZMod (p ^ e)), rfl⟩
  unfold a
  rw [hrange, ← hU_card]
  have hfin : U.Finite := Set.toFinite U
  rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h0_not_U hfin, Nat.card_coe_set_eq, add_comm]

private lemma a_step (p e : ℕ) (hp : p.Prime) :
    a (p ^ (e + 5)) = unitPow5 (p ^ (e + 5)) + a (p ^ e) := by
  have : NeZero (p ^ (e + 5)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set U : Set (ZMod (p ^ (e + 5))) := Set.range (fun u : (ZMod (p ^ (e + 5)))ˣ => (u : ZMod (p ^ (e + 5))) ^ 5)
  set V : Set (ZMod (p ^ (e + 5))) :=
    Set.range (fun y : ZMod (p ^ e) => ((p ^ 5 * y.val ^ 5 : ℕ) : ZMod (p ^ (e + 5))))
  have hU_card : Nat.card U = unitPow5 (p ^ (e + 5)) := by
    unfold unitPow5 U
    have heq : Set.range (fun u : (ZMod (p ^ (e + 5)))ˣ => u ^ 5) ≃
        Set.range (fun u : (ZMod (p ^ (e + 5)))ˣ => (u : ZMod (p ^ (e + 5))) ^ 5) :=
      Equiv.ofBijective
        (fun ⟨y, hy⟩ => ⟨(y : ZMod (p ^ (e + 5))), by rcases hy with ⟨u, rfl⟩; exact ⟨u, by simp⟩⟩)
        ⟨fun a b hab => by ext1; apply Units.ext; exact congrArg Subtype.val hab,
         fun ⟨y, hy⟩ => by rcases hy with ⟨u, rfl⟩; exact ⟨⟨u ^ 5, ⟨u, rfl⟩⟩, by ext; simp⟩⟩
    exact (Nat.card_congr heq).symm
  have hV_card : Nat.card V = a (p ^ e) := by
    unfold a
    have hVeq : V = Set.range (fun z : Set.range (fun y : ZMod (p ^ e) => y ^ 5) =>
        ((p ^ 5 * z.1.val : ℕ) : ZMod (p ^ (e + 5)))) := by
      ext w
      simp only [V, Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨y ^ 5, ⟨y, rfl⟩, ?_⟩
        have hmod : y.val ^ 5 % p ^ e = (y ^ 5).val := by
          rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
        rw [ZMod.natCast_eq_natCast_iff']
        rw [show p ^ (e + 5) = p ^ 5 * p ^ e by rw [pow_add, mul_comm],
            Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      · rintro ⟨z, ⟨y, rfl⟩, rfl⟩
        refine ⟨y, ?_⟩
        have hmod : y.val ^ 5 % p ^ e = (y ^ 5).val := by
          rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
        rw [ZMod.natCast_eq_natCast_iff']
        rw [show p ^ (e + 5) = p ^ 5 * p ^ e by rw [pow_add, mul_comm],
            Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hinj : Function.Injective (fun z : Set.range (fun y : ZMod (p ^ e) => y ^ 5) =>
        ((p ^ 5 * z.1.val : ℕ) : ZMod (p ^ (e + 5)))) := by
      intro z1 z2 hz
      rw [ZMod.natCast_eq_natCast_iff'] at hz
      rw [show p ^ (e + 5) = p ^ 5 * p ^ e by rw [pow_add, mul_comm],
          Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
          Nat.mod_eq_of_lt (ZMod.val_lt z1.1), Nat.mod_eq_of_lt (ZMod.val_lt z2.1)] at hz
      have hval : z1.1.val = z2.1.val := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 5) hz
      exact Subtype.ext (ZMod.val_injective (p ^ e) hval)
    rw [hVeq, Nat.card_range_of_injective hinj]
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro w ⟨u, rfl⟩ ⟨y, hy⟩
    have hu : IsUnit ((u : ZMod (p ^ (e + 5))) ^ 5) := (u ^ 5).isUnit
    have hnd : ¬ p ∣ ((u : ZMod (p ^ (e + 5))) ^ 5).val :=
      (isUnit_zmod_prime_pow_iff p (e + 5) hp (by omega) _).mp hu
    dsimp only at hy
    rw [← hy] at hnd
    apply hnd
    rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mpr (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _)
  have hrange : Set.range (fun x : ZMod (p ^ (e + 5)) => x ^ 5) = U ∪ V := by
    ext w
    simp only [Set.mem_range, Set.mem_union, U, V]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hpdiv : p ∣ x.val
      · right
        rcases hpdiv with ⟨q, hq⟩
        refine ⟨(q : ZMod (p ^ e)), ?_⟩
        have hx : (x.val : ZMod (p ^ (e + 5))) = x := ZMod.natCast_zmod_val x
        rw [← hx, hq, ← Nat.cast_pow, show (p * q) ^ 5 = p ^ 5 * q ^ 5 by ring]
        rw [ZMod.natCast_eq_natCast_iff']
        rw [show p ^ (e + 5) = p ^ 5 * p ^ e by rw [pow_add, mul_comm],
            Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        congr 1
        rw [ZMod.val_natCast, ← Nat.pow_mod]
      · left
        rcases (isUnit_zmod_prime_pow_iff p (e + 5) hp (by omega) x).mpr hpdiv with ⟨u, rfl⟩
        exact ⟨u, rfl⟩
    · rintro (⟨u, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨(u : ZMod (p ^ (e + 5))), rfl⟩
      · refine ⟨((p * y.val : ℕ) : ZMod (p ^ (e + 5))), ?_⟩
        rw [← Nat.cast_pow, show (p * y.val) ^ 5 = p ^ 5 * y.val ^ 5 by ring]
  change Nat.card (Set.range (fun x : ZMod (p ^ (e + 5)) => x ^ 5)) = unitPow5 (p ^ (e + 5)) + a (p ^ e)
  rw [hrange]
  have hfinU : U.Finite := Set.toFinite U
  have hfinV : V.Finite := Set.toFinite V
  rw [Nat.card_coe_set_eq, Set.ncard_union_eq hdisj hfinU hfinV,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hU_card, hV_card]

private lemma a_one (p : ℕ) : a (p ^ 0) = 1 := by
  have : NeZero (1 : ℕ) := ⟨by decide⟩
  unfold a
  rw [pow_zero]
  have hconst : Set.range (fun x : ZMod 1 => x ^ 5) = {0} := by
    ext y; simp [Subsingleton.elim y 0]
  rw [hconst, Nat.card_unique]

private lemma five_prime : Nat.Prime 5 := by norm_num

private lemma prove_main :
    (∀ e : ℕ, e % 5 ≠ 1 → a (5 ^ e) = 1 + (5 - 1) * 5 ^ (e + 3) / (5 ^ 5 - 1)) ∧
    (∀ e : ℕ, e % 5 = 1 → a (5 ^ e) = 5 + (5 - 1) * 5 ^ (e + 3) / (5 ^ 5 - 1)) ∧
    (∀ p e : ℕ, p.Prime → p ≠ 5 →
      a (p ^ e) = 1 + (p - 1) * p ^ (e + 4) / (Nat.gcd (p - 1) 5 * (p ^ 5 - 1))) := by
  have hfive : ∀ e : ℕ,
      a (5 ^ e) = (if e % 5 = 1 then 5 else 1) + 4 * 5 ^ (e + 3) / 3124 := by
    intro e
    induction e using Nat.strong_induction_on with
    | h e ih =>
      match e with
      | 0 =>
        rw [a_one 5]
        norm_num
      | 1 =>
        rw [a_base 5 1 five_prime (by norm_num) (by norm_num),
          unitPow5_odd_prime_pow 5 1 five_prime (by norm_num) (by norm_num)]
        norm_num
      | 2 =>
        rw [a_base 5 2 five_prime (by norm_num) (by norm_num),
          unitPow5_odd_prime_pow 5 2 five_prime (by norm_num) (by norm_num)]
        norm_num
      | 3 =>
        rw [a_base 5 3 five_prime (by norm_num) (by norm_num),
          unitPow5_odd_prime_pow 5 3 five_prime (by norm_num) (by norm_num)]
        norm_num
      | 4 =>
        rw [a_base 5 4 five_prime (by norm_num) (by norm_num),
          unitPow5_odd_prime_pow 5 4 five_prime (by norm_num) (by norm_num)]
        norm_num
      | e' + 5 =>
        have hu : (5 - 1) * 5 ^ (e' + 5 - 1) / Nat.gcd ((5 - 1) * 5 ^ (e' + 5 - 1)) 5 =
            4 * 5 ^ (e' + 3) := by
          rw [show (5 - 1) * 5 ^ (e' + 5 - 1) = 4 * 5 ^ (e' + 3) * 5 by
              rw [show e' + 5 - 1 = e' + 3 + 1 by omega, pow_succ, show (5 : ℕ) - 1 = 4 from rfl]; ring,
            Nat.gcd_eq_right (dvd_mul_left 5 _), Nat.mul_div_cancel _ (by norm_num)]
        rw [a_step 5 e' five_prime,
          unitPow5_odd_prime_pow 5 (e' + 5) five_prime (by norm_num) (by omega), hu,
          ih e' (by omega), show (e' + 5) % 5 = e' % 5 by omega,
          show 4 * 5 ^ (e' + 5 + 3) = 4 * 5 ^ (e' + 3) + 4 * 5 ^ (e' + 3) * 3124 by ring,
          Nat.add_mul_div_right _ _ (by norm_num : 0 < 3124)]
        ring
  refine ⟨fun e h => ?_, fun e h => ?_, ?_⟩
  · rw [hfive e, if_neg h]
    norm_num
  · rw [hfive e, if_pos h]
    norm_num
  intro p e hp hp5
  set g := Nat.gcd (p - 1) 5
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (p - 1) (by decide)
  have hg_dvd : g ∣ p - 1 := Nat.gcd_dvd_left (p - 1) 5
  have hp2 : 2 ≤ p := hp.two_le
  have hp5_pos : 0 < p ^ 5 - 1 := by
    have : 2 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp2 5
    omega
  have hden_pos : 0 < g * (p ^ 5 - 1) := Nat.mul_pos hg_pos hp5_pos
  have hlt4 : (p - 1) * p ^ 4 < p ^ 5 - 1 := by
    have hp4' : 1 < p ^ 4 := one_lt_pow₀ hp.one_lt (by decide)
    have hsub : (p - 1) * p ^ 4 + p ^ 4 = p ^ 5 := by
      zify [show 1 ≤ p by omega]; ring
    omega
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases he0 : e = 0
    · subst he0
      rw [a_one p]
      have hlt : (p - 1) * p ^ (0 + 4) < g * (p ^ 5 - 1) := by
        calc (p - 1) * p ^ (0 + 4) = (p - 1) * p ^ 4 := by norm_num
          _ < p ^ 5 - 1 := hlt4
          _ = 1 * (p ^ 5 - 1) := (one_mul _).symm
          _ ≤ g * (p ^ 5 - 1) := Nat.mul_le_mul_right _ hg_pos
      rw [Nat.div_eq_of_lt hlt, add_zero]
    · by_cases he5 : e ≤ 5
      · rw [a_base p e hp (by omega) he5, unitPow5_prime_pow p e hp hp5 (by omega)]
        rcases hg_dvd with ⟨q, hq⟩
        have hL : (p - 1) * p ^ (e - 1) / g = q * p ^ (e - 1) := by
          rw [hq, show g * q * p ^ (e - 1) = g * (q * p ^ (e - 1)) by ring,
              Nat.mul_div_cancel_left _ hg_pos]
        have hR : (p - 1) * p ^ (e + 4) / (g * (p ^ 5 - 1)) = q * p ^ (e - 1) := by
          rw [hq, show g * q * p ^ (e + 4) = g * (q * p ^ (e + 4)) by ring,
              Nat.mul_div_mul_left _ _ hg_pos]
          have hdecomp : q * p ^ (e + 4) = q * p ^ (e - 1) + (q * p ^ (e - 1)) * (p ^ 5 - 1) := by
            have h1 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
            have hexp : p ^ (e + 4) = p ^ (e - 1) * p ^ 5 := by rw [← pow_add]; congr 1; omega
            rw [hexp]; zify [h1]; ring
          have hrem_lt : q * p ^ (e - 1) < p ^ 5 - 1 := by
            have hqle : q ≤ p - 1 := by
              calc q = 1 * q := (one_mul q).symm
                _ ≤ g * q := Nat.mul_le_mul_right q hg_pos
                _ = p - 1 := hq.symm
            have hpe4 : p ^ (e - 1) ≤ p ^ 4 := Nat.pow_le_pow_right hp.pos (by omega)
            have hmul : q * p ^ (e - 1) ≤ (p - 1) * p ^ 4 := Nat.mul_le_mul hqle hpe4
            omega
          rw [hdecomp, Nat.add_mul_div_right _ _ hp5_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
        rw [hL, hR]
      · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 5 := ⟨e - 5, by omega⟩
        rw [a_step p e' hp, unitPow5_prime_pow p (e' + 5) hp hp5 (by omega), ih e' (by omega)]
        rcases hg_dvd with ⟨q, hq⟩
        have hunit : (p - 1) * p ^ (e' + 5 - 1) / g = q * p ^ (e' + 4) := by
          rw [show e' + 5 - 1 = e' + 4 by omega, hq,
              show g * q * p ^ (e' + 4) = g * (q * p ^ (e' + 4)) by ring,
              Nat.mul_div_cancel_left _ hg_pos]
        have hnum : (p - 1) * p ^ (e' + 5 + 4) =
            (p - 1) * p ^ (e' + 4) + (q * p ^ (e' + 4)) * (g * (p ^ 5 - 1)) := by
          have h1 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
          have hexp : p ^ (e' + 5 + 4) = p ^ (e' + 4) * p ^ 5 := by rw [← pow_add]
          rw [hexp, hq]; zify [h1]; ring
        rw [hunit, hnum, Nat.add_mul_div_right _ _ hden_pos]
        ring

end OMA.P_oeis_a052274

theorem OMA.root : type_of% @OMA.S_oeis_a052274.main :=
  OMA.P_oeis_a052274.prove_main

/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a052274_R1.H1 := OMA.root.1
