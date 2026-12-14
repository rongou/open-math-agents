import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1

-- Reduction opg-subgroup-formed-by-elements-of-order-dividing-n.R2.H2.R1.H2.R1
-- Author: Ethan
-- Credit: @Ethant35

/-!
# Root counts in nonsimple groups via simple quotients and outer actions

Let N be a minimal normal subgroup and d = gcd(n, |N|). Equality of
the ambient count forces equality on N. If N is nonsimple, project onto
a simple quotient S. The translates of the projection by automorphisms
separate points. This forces every prime dividing d to survive the
root-count descent and makes gcd(d, |S|) a Hall divisor of |S|.

If N is simple, its product with its centralizer is proper by direct
indecomposability. Lifting an element of prime order modulo this product
gives a noninner automorphism of prime power order. The occupied cosets
yield exact twisted counts for all powers of this automorphism.

In both cases cyclic subgroups of each order have a whole orbit of
conjugates. Counting their generators gives a lower bound in terms of
subgroup indices and Euler totients. In particular p*q must be smaller
than the root divisor whenever p divides it and q divides the group order.
The only remaining statements concern nonabelian simple groups.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1

/-- The Hall case of the strict simple group inequality, subject to the
prime and cyclic-orbit constraints proved below. -/
def H1 : Prop := ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → ∀ h : ℕ, 1 < h → h < Nat.card S → h ∣ Nat.card S →
    ¬ IsPrimePow h → (∀ M : Subgroup S, M ≠ ⊤ → ¬ h ∣ Nat.card M) →
    (∀ p q : ℕ, p.Prime → p ∣ h → q.Prime → q ∣ Nat.card S → p*q < h) →
    (∃ M : Subgroup S, M ≠ ⊤ ∧ Nat.card S ∣ M.index.factorial ∧
      ∀ J : Finset ℕ, (∀ k ∈ J, 1 < k ∧ k ∣ h ∧ ∃ x : S, orderOf x = k) →
        M.index * (∑ k ∈ J, k.totient) < h) →
    h.Coprime (Nat.card S / h) → h < {x : S | x^h=1}.ncard

/-- The remaining simple groups also have a noninner p-automorphism,
inner on taking its p-th power. All of its nonconstant twists have
the same exact count, with the indicated enlarged exponent. -/
def H2 : Prop := ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → ∀ h : ℕ, 1 < h → h < Nat.card S → h ∣ Nat.card S →
    ¬ IsPrimePow h → (∀ M : Subgroup S, M ≠ ⊤ → ¬ h ∣ Nat.card M) →
    (∀ p q : ℕ, p.Prime → p ∣ h → q.Prime → q ∣ Nat.card S → p*q < h) →
    (∃ M : Subgroup S, M ≠ ⊤ ∧ Nat.card S ∣ M.index.factorial ∧
      ∀ J : Finset ℕ, (∀ k ∈ J, 1 < k ∧ k ∣ h ∧ ∃ x : S, orderOf x = k) →
        M.index * (∑ k ∈ J, k.totient) < h) →
    ¬ h.Coprime (Nat.card S / h) →
    ∀ p : ℕ, p.Prime → p.Coprime (Nat.card S / h) →
    ∀ e : MulAut S, (∀ a : S, e ≠ MulAut.conj a) →
    (∃ a : S, e^p = MulAut.conj a) → (∃ b : ℕ, e^(p^b) = 1) →
    (∀ i : ℕ, 0 < i → i < p →
      {a : S | (MulAut.conj a * e^i)^(p*h) = 1}.ncard = h) →
    h < {x : S | x^h=1}.ncard

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R2.H2.R1.H1.lean#L4-L244 (via LTS Wiki)
-- Adapted to use local definitions in a reduction.
open Subgroup QuotientGroup
open MulAction
open scoped Nat

namespace HallCoset

/- The orbit argument specializes the indexed-group proof of Brusyanskaya,
   Klyachko and Vasil'ev (arXiv:1806.08870), including its use of Brauer's lemma. -/

variable {G : Type} [Group G]

theorem pow_difference_mem {U : Subgroup G} {x u : G} (hu : u ∈ U)
    (hconj : ∀ v ∈ U, x⁻¹ * v * x ∈ U) (i : ℕ) :
    (x ^ i)⁻¹ * (x * u) ^ i ∈ U := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' x, pow_succ (x * u), mul_inv_rev]
    convert U.mul_mem (hconj _ ih) hu using 1
    group

/-- The prime-power case of Brauer's lemma for an element killed by `n`. -/
theorem mul_pow_eq_one {U : Subgroup G} [Finite U] {p a n : ℕ} (hp : p.Prime)
    (hU : Nat.card U = p ^ a) (hn : p ^ a ∣ n) {x u : G} (hx : x ^ n = 1)
    (hu : u ∈ U) (hconj : ∀ v ∈ U, x⁻¹ * v * x ∈ U) : (x * u) ^ n = 1 := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let f (i : Fin (p ^ a + 1)) : U := ⟨_, pow_difference_mem hu hconj i⟩
  have hlt : Fintype.card U < Fintype.card (Fin (p ^ a + 1)) := by
    rw [← Nat.card_eq_fintype_card, hU, Fintype.card_fin]
    omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  -- A repeated value gives a positive period of length at most `|U|`.
  have period (i j : Fin (p ^ a + 1)) (hij : i < j) (he : f i = f j) :
      ∃ l : ℕ, 0 < l ∧ l ≤ p ^ a ∧ x ^ l = (x * u) ^ l := by
    refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    have h := congrArg Subtype.val he
    change (x ^ i.val)⁻¹ * (x * u) ^ i.val = (x ^ j.val)⁻¹ * (x * u) ^ j.val at h
    conv at h => rhs; rw [show j.val = (j.val - i.val) + i.val by omega, pow_add, pow_add, mul_inv_rev]
    have hh := congrArg (fun v => x ^ i.val * v * ((x * u) ^ i.val)⁻¹) h
    have hh' : 1 = (x ^ (j.val - i.val))⁻¹ * (x * u) ^ (j.val - i.val) := by
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left, inv_mul_cancel] using hh
    exact inv_mul_eq_one.mp hh'.symm
  obtain ⟨l, hl, hle, hperiod⟩ := (lt_or_gt_of_ne hne).elim
    (fun h => period i j h heq) (fun h => period j i h heq.symm)
  let m := ordCompl[p] l
  -- The p-part of the period divides n, so the remaining factor is coprime to p.
  have hpd : ordProj[p] l ∣ p ^ a := by
    apply pow_dvd_pow
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp ((Nat.ordProj_le p hl.ne').trans hle)
  have hd : l ∣ n * m := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self l p]
    exact Nat.mul_dvd_mul_right (hpd.trans hn) m
  have hz : (x * u) ^ n ∈ U := by simpa [hx] using pow_difference_mem hu hconj n
  have hz_p : ((x * u) ^ n) ^ (p ^ a) = 1 := by
    have h : (⟨_, hz⟩ : U) ^ Nat.card U = 1 := pow_card_eq_one'
    exact hU ▸ congrArg (fun v : U => (v : G)) h
  have hz_m : ((x * u) ^ n) ^ m = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [← pow_mul, hk, pow_mul, ← hperiod, ← pow_mul, ← hk, pow_mul, hx, one_pow]
  have hc : (p ^ a).Coprime m := (Nat.coprime_ordCompl hp hl.ne').pow_left a
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_p) (orderOf_dvd_of_pow_eq_one hz_m)
  rw [hc.gcd_eq_one] at ho
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)

set_option maxHeartbeats 1200000 in
theorem coset_floor [Finite G] (K : Subgroup G) [K.Normal] (n : ℕ) (y : G ⧸ K)
    (_hn : 0 < n) (hy : {x : G | x^n=1 ∧ mk' K x = y}.Nonempty) :
    n.gcd (Nat.card K) ≤ {x : G | x^n=1 ∧ mk' K x = y}.ncard := by
  classical
  /- Record the successive left cosets of the powers of an element. -/
  let tail (H : Subgroup G) (x : G) : ℕ → G ⧸ H := fun i => (x ^ i : G)

  have tail_eq_iff (H : Subgroup G) (x z : G) :
      tail H x = tail H z ↔ ∀ i : ℕ, (x ^ i)⁻¹ * z ^ i ∈ H := by
    rw [funext_iff]
    exact forall_congr' fun _ => QuotientGroup.eq

  have tail_conj (H : Subgroup G) (h : H) (x : G) :
      tail H (MulAut.conj (h : G) x) = h • tail H x := by
    funext i
    change ((MulAut.conj (h : G) x ^ i : G) : G ⧸ H) = _
    rw [← map_pow, MulAut.conj_apply]
    change QuotientGroup.mk ((h : G) * x ^ i * (h : G)⁻¹) = QuotientGroup.mk ((h : G) * x ^ i)
    exact QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property)

  let tailSubgroup (H : Subgroup G) (x : G) : Subgroup G :=
    (stabilizer H (tail H x)).map H.subtype

  have mem_tailSubgroup (H : Subgroup G) (x v : G) :
      v ∈ tailSubgroup H x ↔ ∀ i : ℕ, (x ^ i)⁻¹ * v * x ^ i ∈ H := by
    have st (h : H) : h ∈ stabilizer H (tail H x) ↔
        ∀ i : ℕ, (x ^ i)⁻¹ * (h : G) * x ^ i ∈ H := by
      rw [mem_stabilizer_iff, eq_comm, funext_iff]
      refine forall_congr' fun i => ?_
      change ((x ^ i : G) : G ⧸ H) = ((h : G) * x ^ i : G) ↔ _
      rw [QuotientGroup.eq, mul_assoc]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact (st h).mp hh
    · intro hv
      have h : v ∈ H := by simpa using hv 0
      exact ⟨⟨v, h⟩, (st ⟨v, h⟩).mpr hv, rfl⟩

  have tailSubgroup_le (H : Subgroup G) (x : G) : tailSubgroup H x ≤ H := by
    intro v hv
    simpa using (mem_tailSubgroup H x v).mp hv 0

  have tailSubgroup_conj (H : Subgroup G) (x v : G) (hv : v ∈ tailSubgroup H x) :
      x⁻¹ * v * x ∈ tailSubgroup H x := by
    rw [mem_tailSubgroup] at hv ⊢
    intro i
    convert hv (i + 1) using 1
    rw [pow_succ' x, mul_inv_rev]
    group

  have tail_mul_iff (H : Subgroup G) (x u : G) :
      tail H x = tail H (x * u) ↔ u ∈ tailSubgroup H x := by
    rw [tail_eq_iff, mem_tailSubgroup]
    constructor
    · intro h i
      have hm := H.mul_mem (h (i + 1)) (H.inv_mem (h i))
      convert hm using 1
      rw [pow_succ' x, pow_succ' (x * u), mul_inv_rev, mul_inv_rev]
      group
    · intro hu i
      exact tailSubgroup_le H x (pow_difference_mem ((mem_tailSubgroup H x u).mpr hu)
        (tailSubgroup_conj H x) i)

  let Roots (K : Subgroup G) [K.Normal] (n : ℕ) (y : G ⧸ K) :=
    {x : G // x ^ n = 1 ∧ mk' K x = y}

  have root_conj {K H : Subgroup G} [K.Normal] (hHK : H ≤ K)
      {n : ℕ} {y : G ⧸ K} (h : H) (x : Roots K n y) :
      MulAut.conj (h : G) x.val ^ n = 1 ∧ mk' K (MulAut.conj (h : G) x.val) = y := by
    have hh : mk' K (h : G) = 1 := (eq_one_iff _).mpr (hHK h.property)
    exact ⟨by rw [← map_pow, x.property.1, map_one],
      by rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hh, x.property.2, one_mul, inv_one,
        mul_one]⟩

  let tails {K H : Subgroup G} [K.Normal] (hHK : H ≤ K)
      (n : ℕ) (y : G ⧸ K) : SubMulAction H (ℕ → G ⧸ H) := {

    carrier := Set.range fun x : Roots K n y => tail H x.val
    smul_mem' h _ := by
      rintro ⟨x, rfl⟩
      exact ⟨⟨_, root_conj hHK h x⟩, tail_conj H h x.val⟩ }

  have card_tail_fiber {K H : Subgroup G} [K.Normal] (hHK : H ≤ K)
      {p a n : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ a) (hn : p ^ a ∣ n)
      {y : G ⧸ K} (x : Roots K n y) :
      Nat.card {z : Roots K n y // tail H z.val = tail H x.val} =
        Nat.card (stabilizer H (tail H x.val)) := by
    let U := tailSubgroup H x.val
    let e : stabilizer H (tail H x.val) ≃* U :=
      Subgroup.equivMapOfInjective _ H.subtype Subtype.val_injective
    have hcard : Nat.card U ∣ p ^ a := hH ▸ (Nat.card_congr e.toEquiv).symm ▸
      (stabilizer H (tail H x.val)).card_subgroup_dvd_card
    obtain ⟨b, _, hU⟩ := (Nat.dvd_prime_pow hp).mp hcard
    have htail (u : U) : tail H (x.val * (u : G)) = tail H x.val :=
      ((tail_mul_iff H x.val u.val).mpr u.property).symm
    have hr (u : U) : (x.val * (u : G)) ^ n = 1 ∧ mk' K (x.val * (u : G)) = y := by
      refine ⟨mul_pow_eq_one hp hU (hU ▸ hcard.trans hn) x.property.1 u.property
        (tailSubgroup_conj H x.val), ?_⟩
      have hu : mk' K (u : G) = 1 := (eq_one_iff _).mpr (hHK (tailSubgroup_le H x.val u.property))
      rw [map_mul, hu, mul_one, x.property.2]
    rw [Nat.card_congr e.toEquiv]
    exact Nat.card_congr (Equiv.ofBijective (fun u : U => ⟨⟨_, hr u⟩, htail u⟩ :
      U → {z : Roots K n y // tail H z.val = tail H x.val}) (by
        constructor
        · intro u v h
          apply Subtype.ext
          exact mul_left_cancel (congrArg (fun z => z.val.val) h)
        · intro z
          have hprod : x.val * (x.val⁻¹ * z.val.val) = z.val.val := by simp
          have hm : x.val⁻¹ * z.val.val ∈ U := (tail_mul_iff H _ _).mp (by rw [hprod, z.property])
          refine ⟨⟨_, hm⟩, ?_⟩
          exact Subtype.ext (Subtype.ext hprod))).symm

  /- Each orbit of tails accounts for exactly `|H|` roots in the chosen coset. -/
  have subgroup_card_dvd {K H : Subgroup G} [K.Normal] (hHK : H ≤ K)
      {p a n : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ a) (hn : p ^ a ∣ n)
      (y : G ⧸ K) : Nat.card H ∣ Nat.card (Roots K n y) := by
    classical
    let T := tails hHK n y
    let : MulAction H T := SubMulAction.mulAction T
    let f (x : Roots K n y) : T := ⟨tail H x.val, ⟨x, rfl⟩⟩
    have f_surj : Function.Surjective f := by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
    let : Finite T := Finite.of_surjective f f_surj
    let : Fintype T := Fintype.ofFinite T
    let Ω := orbitRel.Quotient H T
    let : Fintype Ω := Fintype.ofFinite Ω
    have fiber (t : T) : Nat.card {z : Roots K n y // f z = t} = Nat.card (stabilizer H t) := by
      obtain ⟨x, rfl⟩ := f_surj t
      have hf : Nat.card {z : Roots K n y // f z = f x} =
          Nat.card {z : Roots K n y // tail H z.val = tail H x.val} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
      rw [hf, card_tail_fiber hHK hp hH hn x]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight fun h => ?_
      rw [mem_stabilizer_iff, mem_stabilizer_iff]
      exact ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩
    have total : Nat.card (Roots K n y) = ∑ t : T, Nat.card (stabilizer H t) := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
      exact Finset.sum_congr rfl fun t _ => fiber t
    rw [total, ← Equiv.sum_comp (selfEquivSigmaOrbits' H T).symm]
    rw [Fintype.sum_sigma]
    apply Finset.dvd_sum
    intro o _
    change Nat.card H ∣ ∑ t : (o : Ω).orbit, Nat.card (stabilizer H (t : T))
    have he (t : (o : Ω).orbit) : Nat.card (stabilizer H (t : T)) =
        Nat.card (stabilizer H o.out) := by
      apply Nat.card_congr
      apply MulEquiv.toEquiv
      apply stabilizerEquivStabilizerOfOrbitRel
      exact Quotient.exact ((orbitRel.Quotient.mem_orbit.mp t.property).trans o.out_eq'.symm)
    simp_rw [he]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [Nat.card_congr (Equiv.setCongr (orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq')),
      ← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup H o.out)]

  have hd : n.gcd (Nat.card K) ∣ Nat.card (Roots K n y) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpa
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨J, hJ⟩ := Sylow.exists_subgroup_card_pow_prime p (hpa.trans (Nat.gcd_dvd_right ..))
    let H := J.map K.subtype
    have hHK : H ≤ K := by
      rintro _ ⟨j, _, rfl⟩
      exact j.property
    have hH : Nat.card H = p ^ a :=
      (Nat.card_congr (J.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hJ
    rw [← hH]
    exact subgroup_card_dvd hHK hp hH (hpa.trans (Nat.gcd_dvd_left ..)) y
  let : Nonempty (Roots K n y) := ⟨⟨hy.choose, hy.choose_spec⟩⟩
  exact Nat.le_of_dvd (Nat.card_pos (α := Roots K n y)) hd

end HallCoset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R2.H2.R1.lean#L39-L114 (via LTS Wiki)
-- Adapted from Baris Ari and collaborators. Control every coset, not only the kernel.
/-- The top-subgroup fibre gives the ordinary lower bound for roots. -/
theorem root_lower {G : Type} [Group G] [Finite G]
    {n : ℕ} (hn : 0 < n) (hd : n ∣ Nat.card G) : n ≤ {x : G | x ^ n = 1}.ncard := by
  have hb := HallCoset.coset_floor (⊤ : Subgroup G) n 1 hn ⟨1, one_pow _, map_one _⟩
  rw [card_top, Nat.gcd_eq_left hd] at hb
  exact hb.trans (Set.ncard_le_ncard (fun _ hx => hx.1))

/-- If a quotient element has order dividing n/d, it has an n-root lift. -/
theorem lift_root {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    {n : ℕ} (hn : 0 < n) {y : G ⧸ K} (hy : y ^ (n / n.gcd (Nat.card K)) = 1) :
    ∃ x : G, x ^ n = 1 ∧ mk' K x = y := by
  let d := n.gcd (Nat.card K)
  let m := n / d
  let s := Nat.card K / d
  have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hsd : s * d = Nat.card K := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : s.Coprime m := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hn)).symm
  obtain ⟨x, hx⟩ := mk'_surjective K y
  have hxK : x ^ m ∈ K := (eq_one_iff _).mp (by rw [← mk'_apply, map_pow, hx]; exact hy)
  have hroot : (x ^ s) ^ n = 1 := by
    rw [← pow_mul, ← hmd, ← mul_assoc, mul_comm s m, mul_assoc, hsd, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard hxK)
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime
    (hc.coprime_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hy))
  exact ⟨(x ^ s) ^ a, by rw [pow_right_comm, hroot, one_pow],
    by simpa only [map_pow, hx] using ha⟩

/-- The smaller quotient has at most n/d roots and the identity fibre has at most d. -/
theorem bounds {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] {n : ℕ} (hn : 0 < n) (hd : n ∣ Nat.card G)
    (hr : {x : G | x ^ n = 1}.ncard ≤ n) :
    let d := n.gcd (Nat.card K)
    let m := n / d
    m ∣ Nat.card (G ⧸ K) ∧ {y : G ⧸ K | y ^ m = 1}.ncard ≤ m ∧
      (∀ z : G ⧸ K, {x : G | x ^ n = 1 ∧ mk' K x = z}.ncard ≤ d) ∧
      ∀ x : G, x^n = 1 → (mk' K x)^m = 1 := by
  classical
  let d := n.gcd (Nat.card K)
  let m := n / d
  let s := Nat.card K / d
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hsd : s * d = Nat.card K := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) hdpos
  have hmQ : m ∣ Nat.card (G ⧸ K) := by
    apply (Nat.coprime_div_gcd_div_gcd hdpos).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right hdpos
    rw [hmd, mul_assoc, hsd, ← K.card_eq_card_quotient_mul_card_subgroup]
    exact hd
  let T : Set (G ⧸ K) := {y | y ^ m = 1}
  let F (y : T) : Set G := {x | x ^ n = 1 ∧ mk' K x = y.val}
  let : Fintype T := Fintype.ofFinite T
  have floor (y : T) : d ≤ (F y).ncard := HallCoset.coset_floor K n y.val hn (lift_root K hn y.prop)
  have disj : Pairwise fun y z => Disjoint (F y) (F z) := fun _ _ h =>
    Set.disjoint_left.mpr fun _ hy hz => h (Subtype.ext (hy.2.symm.trans hz.2))
  have count : (∑ y : T, (F y).ncard) = (⋃ y : T, F y).ncard := by
    rw [← finsum_eq_sum_of_fintype, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) disj]
  have sub : (⋃ y : T, F y) ⊆ {x : G | x^n=1} := Set.iUnion_subset fun _ _ hx => hx.1
  have sum_le := count.le.trans ((Set.ncard_le_ncard sub).trans hr)
  have const_sum : (∑ _y : T, d) = T.ncard * d := by simp [Set.ncard]
  have hT : T.ncard ≤ m := by
    apply Nat.le_of_mul_le_mul_right (c := d) _ hdpos
    rw [hmd, ← const_sum]
    exact (Finset.sum_le_sum fun y _ => floor y).trans sum_le

  have eq : T.ncard = m := le_antisymm hT (root_lower hmpos hmQ)
  have fill : (⋃ y : T, F y) = {x : G | x^n=1} := by
    apply Set.eq_of_subset_of_ncard_le sub
    rw [← count]
    apply hr.trans
    have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => floor y)
    rwa [const_sum, eq, hmd] at h
  have projects (x : G) (hx : x^n = 1) : (mk' K x)^m = 1 := by
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp (fill.symm.subset hx)
    rw [he.2]
    exact e.property
  refine ⟨hmQ,hT,?_,projects⟩
  intro z
  by_cases hz : z ∈ T
  · let e : T := ⟨z,hz⟩
    change (F e).ncard ≤ d
    by_contra! he
    have hs : (∑ _y : T, d) < ∑ y : T, (F y).ncard :=
      Finset.sum_lt_sum (fun y _ => floor y) ⟨e, Finset.mem_univ _, he⟩
    rw [const_sum, eq, hmd] at hs
    exact hs.not_ge sum_le
  · have hempty : {x : G | x ^ n = 1 ∧ mk' K x = z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hxz⟩
      obtain ⟨e,he⟩ := Set.mem_iUnion.mp (fill.symm.subset hx)
      exact hz ((he.2.symm.trans hxz) ▸ e.property)
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

theorem normal_bound {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    {n : ℕ} (hn : 0 < n) (hd : n ∣ Nat.card G) (hr : {x : G | x^n=1}.ncard ≤ n) :
    {x : K | x^(n.gcd (Nat.card K))=1}.ncard ≤ n.gcd (Nat.card K) := by
  have identity_le := (bounds K hn hd hr).2.2.1 1
  refine (Set.ncard_le_ncard_of_injOn K.subtype ?_ K.subtype_injective.injOn).trans identity_le
  intro x hx
  change x ^ (n.gcd (Nat.card K)) = 1 at hx
  exact ⟨congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_iff_pow_eq_one.mpr hx).trans (Nat.gcd_dvd_left _ _))),
    (eq_one_iff _).mpr x.prop⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-154025.R1.lean#L136-L153 (via LTS Wiki)
theorem simple_quotient_of_maximal {G : Type} [Group G] {N : Subgroup G} [N.Normal]
    (hN : Maximal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊤) N) : IsSimpleGroup (G ⧸ N) := by
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN.1.2
  refine ⟨?_⟩
  intro S hS
  by_cases htop : S = ⊤
  · exact Or.inr htop
  left
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hle : N ≤ S.comap q := by
    simpa only [q, QuotientGroup.ker_mk'] using S.ker_le_comap q
  have hproper : S.comap q ≠ ⊤ := fun he =>
    htop (Subgroup.comap_injective hq (he.trans (Subgroup.comap_top q).symm))
  have hge : S.comap q ≤ N := hN.2 ⟨hS.comap q, hproper⟩ hle
  apply Subgroup.comap_injective hq
  change S.comap q = q.ker
  simpa only [q, QuotientGroup.ker_mk'] using le_antisymm hge hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H4.R1.H1.lean#L3100-L3113 (via LTS Wiki)
theorem exists_minimal_normal_le {Q : Type*} [Group Q] [Finite Q] (V : Subgroup Q)
    [hVn : V.Normal] (hV1 : V ≠ ⊥) :
    ∃ M : Subgroup Q, M.Normal ∧ M ≠ ⊥ ∧ M ≤ V ∧
      ∀ N : Subgroup Q, N.Normal → N ≤ M → N = ⊥ ∨ N = M := by
  classical
  have hex : ∃ n, ∃ M : Subgroup Q, M.Normal ∧ M ≠ ⊥ ∧ M ≤ V ∧ Nat.card M = n :=
    ⟨_, V, hVn, hV1, le_rfl, rfl⟩
  obtain ⟨M, hMn, hM1, hMV, hMc⟩ := Nat.find_spec hex
  refine ⟨M, hMn, hM1, hMV, fun N hNn hNM => ?_⟩
  by_cases hN1 : N = ⊥
  · exact Or.inl hN1
  · have hle : Nat.find hex ≤ Nat.card N :=
      Nat.find_min' hex ⟨N, hNn, hN1, hNM.trans hMV, rfl⟩
    exact Or.inr (Subgroup.eq_of_le_of_card_ge hNM (hMc ▸ hle))

theorem characteristic_simple_of_minimal {A : Type} [Group A] (N : Subgroup A)
    [N.Normal] (hmin : ∀ M : Subgroup A, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∀ B : Subgroup N, B.Characteristic → B = ⊥ ∨ B = ⊤ := by
  intro B hB
  have hle : B.map N.subtype ≤ N := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  rcases hmin (B.map N.subtype) (by infer_instance) hle with h | h
  · left
    apply eq_bot_iff.mpr
    intro x hx
    have hy : x.val ∈ B.map N.subtype := ⟨x,hx,rfl⟩
    rw [h,mem_bot] at hy
    exact mem_bot.mpr (Subtype.ext hy)
  · right
    apply top_unique
    intro x _
    have hx : x.val ∈ B.map N.subtype := h.symm ▸ x.property
    obtain ⟨y,hy,he⟩ := hx
    exact (show y = x from Subtype.ext he) ▸ hy

/-- The images of any nontrivial quotient under all automorphisms separate
points, since their common kernel is a proper characteristic subgroup. -/
theorem separate_quotient {G : Type} [Group G] (hchar : ∀ B : Subgroup G, B.Characteristic → B = ⊥ ∨ B = ⊤)
    {K : Subgroup G} (hk : K ≠ ⊤) {x : G} (hx : ∀ e : MulAut G, e x ∈ K) : x = 1 := by
  let L := ⨅ e : MulAut G, K.comap e.toMonoidHom
  have hc : L.Characteristic := by
    apply characteristic_iff_le_comap.mpr
    intro psi a ha
    change psi a ∈ L
    exact mem_iInf.mpr fun e => mem_iInf.mp ha (psi.trans e)
  have hsub : L ≤ K := fun _ h => mem_iInf.mp h (MulEquiv.refl G)
  have heq := (hchar L hc).resolve_right (fun h => hk (top_unique (h ▸ hsub)))
  have hm : x ∈ L := mem_iInf.mpr hx
  rw [heq,mem_bot] at hm
  exact hm

theorem simple_quotient_of_nonsimple {G : Type} [Group G] [Finite G] [Nontrivial G]
    (hn : ¬ IsSimpleGroup G) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≠ ⊥ ∧ K ≠ ⊤ ∧ IsSimpleGroup (G ⧸ K) := by
  have ex : ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
    by_contra! h
    exact hn ⟨fun M hm => or_iff_not_imp_left.mpr (h M hm)⟩
  obtain ⟨M,hm,hmb,hmt⟩ := ex
  let S : Set (Subgroup G) := {K | K.Normal ∧ K ≠ ⊤}
  obtain ⟨K,hle,hK⟩ := S.toFinite.exists_le_maximal (show M ∈ S from ⟨hm,hmt⟩)
  let : K.Normal := hK.1.1
  exact ⟨K,this,fun h => hmb (eq_bot_iff.mpr (h ▸ hle)),hK.1.2,simple_quotient_of_maximal hK⟩

theorem quotient_noncomm {G : Type} [Group G] (hchar : ∀ B : Subgroup G, B.Characteristic → B = ⊥ ∨ B = ⊤)
    (hnc : ¬ IsMulCommutative G) {K : Subgroup G} [K.Normal] (hk : K ≠ ⊤) :
    ¬ IsMulCommutative (G ⧸ K) := by
  intro h
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  apply inv_mul_eq_one.mp
  refine separate_quotient hchar hk ?_
  intro e
  apply (eq_one_iff _).mp
  change mk' K (e ((a*b)⁻¹*(b*a))) = 1
  simp only [map_mul,map_inv]
  obtain ⟨⟨hc⟩⟩ := h
  exact inv_mul_eq_one.mpr (hc _ _)

/-- A second conjugate of a nontrivial kernel maps onto the first simple
quotient. Thus the order of that quotient already divides the kernel order. -/
theorem quotient_divides_kernel {G : Type} [Group G] [Finite G] (hchar : ∀ B : Subgroup G, B.Characteristic → B = ⊥ ∨ B = ⊤)
    {K : Subgroup G} [hK : K.Normal] (hb : K ≠ ⊥) (ht : K ≠ ⊤)
    [IsSimpleGroup (G ⧸ K)] : Nat.card (G ⧸ K) ∣ Nat.card K := by
  have hnot : ¬ K.Characteristic := fun h => (hchar K h).elim hb ht
  rw [characteristic_iff_le_comap] at hnot
  push Not at hnot
  obtain ⟨e,he⟩ := hnot
  let f := (mk' K).comp e.toMonoidHom
  have hf : Function.Surjective f := (mk'_surjective K).comp e.surjective
  have hfull : K.map f = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (hK.map f hf)).resolve_left
    intro h
    apply he
    intro x hx
    have hm : f x ∈ K.map f := ⟨x,hx,rfl⟩
    rw [h,mem_bot] at hm
    change e x ∈ K
    exact (QuotientGroup.eq_one_iff (e x)).mp hm
  apply Subgroup.card_dvd_of_surjective (f.comp K.subtype)
  intro y
  have h : y ∈ K.map f := by rw [hfull]; exact mem_top _
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨⟨x,hx⟩,rfl⟩

/-- If a characteristically simple group is not simple, equality of its d-root
count forces a Hall divisor with the same equality on a nonabelian simple
quotient. The key constraint is that every prime in d survives the quotient:
the automorphism translates of the quotient map separate points. -/
theorem hall_quotient {G : Type} [Group G] [Finite G]
    (hchar : ∀ B : Subgroup G, B.Characteristic → B = ⊥ ∨ B = ⊤)
    {K : Subgroup G} [K.Normal] (hb : K ≠ ⊥) (ht : K ≠ ⊤) [IsSimpleGroup (G ⧸ K)]
    {d : ℕ} (hd : 1 < d) (hdg : d ∣ Nat.card G)
    (hy : ∃ x : G, x^d ≠ 1) (hr : {x : G | x^d=1}.ncard ≤ d) :
    ∃ h : ℕ, 1 < h ∧ h < Nat.card (G ⧸ K) ∧ h ∣ Nat.card (G ⧸ K) ∧
      h.Coprime (Nat.card (G ⧸ K) / h) ∧ {z : G ⧸ K | z^h=1}.ncard ≤ h := by
  let k := Nat.card K
  let s := Nat.card (G ⧸ K)
  let c := d.gcd k
  let m := d / c
  let t := k / c
  let h := d.gcd s
  have hd0 : 0 < d := by omega
  have hc0 : 0 < c := Nat.gcd_pos_of_pos_left _ hd0
  have hcd : c ∣ d := Nat.gcd_dvd_left _ _
  have hmd : m ∣ d := Nat.div_dvd_of_dvd hcd
  have hhd : h ∣ d := Nat.gcd_dvd_left _ _
  have hhs : h ∣ s := Nat.gcd_dvd_right _ _
  obtain ⟨hms,hcount,_,hproj⟩ := bounds K hd0 hdg hr
  have hmh : m ∣ h := Nat.dvd_gcd hmd hms
  have hkill : ∀ x : G, x^d = 1 → x^m = 1 := by
    intro x hx
    refine separate_quotient hchar ht fun e => (eq_one_iff _).mp ?_
    rw [← mk'_apply, map_pow, map_pow]
    exact hproj (e x) (by rw [← map_pow,hx,map_one])
  have hexp : ∀ x : G, x^s = 1 := by
    intro x
    refine separate_quotient hchar ht fun e => (eq_one_iff _).mp ?_
    rw [← mk'_apply,map_pow,map_pow]
    exact pow_card_eq_one'
  have hpr : ∀ p, Nat.Prime p → p ∣ d → p ∣ m := by
    intro p hp hpd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p (hpd.trans hdg)
    rw [← hx] at hpd ⊢
    exact orderOf_dvd_iff_pow_eq_one.mpr (hkill _ (orderOf_dvd_iff_pow_eq_one.mp hpd))
  have hmt : m.Coprime t := Nat.coprime_div_gcd_div_gcd hc0
  have hdt : d.Coprime t :=
    Nat.coprime_of_dvd fun p hp hpd hpt => hp.not_dvd_one (hmt.gcd_eq_one ▸
      Nat.dvd_gcd (hpr p hp hpd) hpt : p ∣ 1)
  have hsdt : s ∣ d * t := by
    have hsk : s ∣ k := quotient_divides_kernel hchar hb ht
    have hct : c * t = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    refine hsk.trans ?_
    rw [← hct]
    exact Nat.mul_dvd_mul hcd (dvd_refl t)
  have hh : h.Coprime (s / h) := by
    have hsht : s ∣ h * t := by
      dsimp only [h]
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd hsdt (dvd_mul_right _ _)
    have hht : s / h ∣ t := by
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < h from Nat.gcd_pos_of_pos_left _ hd0)
      rw [Nat.mul_div_cancel' hhs]
      exact hsht
    exact (hdt.coprime_dvd_left hhd).coprime_dvd_right hht
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd.ne'
  have hh0 : 0 < h := Nat.gcd_pos_of_pos_left _ hd0
  have hh1 : 1 < h := hp.one_lt.trans_le (Nat.le_of_dvd hh0 ((hpr p hp hpd).trans hmh))
  have hlt : h < s := by
    apply lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hhs)
    intro heq
    change h = s at heq
    obtain ⟨x,hx⟩ := hy
    exact hx (orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr (hexp x)).trans (heq ▸ hhd)))
  refine ⟨h,hh1,hlt,hhs,hh,?_⟩
  refine le_trans (Set.ncard_le_ncard ?_) (hcount.trans (Nat.le_of_dvd hh0 hmh))
  intro z hz
  have hz' : z^h = 1 := hz
  obtain ⟨x,hx⟩ := mk'_surjective K z
  obtain ⟨a,ha⟩ := exists_pow_eq_self_of_coprime
    ((hdt.coprime_dvd_left hhd).symm.coprime_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hz'))
  have htroot : (x^t)^d = 1 := by
    rw [← pow_mul,Nat.mul_comm t d]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (hexp x)).trans hsdt)
  have hy' := hproj ((x^t)^a) (by rw [pow_right_comm, htroot, one_pow])
  rw [map_pow,map_pow,hx,ha] at hy'
  exact hy'

theorem disjoint_central {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnc : ¬ IsMulCommutative N) : Disjoint N (centralizer (N : Set G)) := by
  rcases hmin (N ⊓ centralizer (N : Set G)) (by infer_instance) inf_le_left with h | h
  · exact disjoint_iff.mpr h
  · exfalso
    apply hnc
    have hc : N ≤ centralizer (N : Set G) := inf_eq_left.mp h
    exact ⟨⟨fun a b => Subtype.ext (mem_centralizer_iff.mp (hc b.property) a.val a.property)⟩⟩

open scoped Pointwise in
theorem proper_join_central {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hb : N ≠ ⊥) (ht : N ≠ ⊤) (hdis : Disjoint N (centralizer (N : Set G)))
    (hprod : ∀ A B : Subgroup G, A ≠ ⊤ → B ≠ ⊤ → ¬ Nonempty ((A × B) ≃* G)) :
    N ⊔ centralizer (N : Set G) ≠ ⊤ := by
  let C := centralizer (N : Set G)
  have hct : C ≠ ⊤ := by
    intro hc
    change Disjoint N C at hdis
    rw [hc,disjoint_iff,inf_top_eq] at hdis
    exact hb hdis
  intro heq
  have hmul : (N : Set G) * (C : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_sup_of_normal_left.mp ((show N ⊔ C = ⊤ from heq).symm ▸ mem_top x : x ∈ N ⊔ C)
  have hcomp : IsComplement' N C := isComplement'_of_disjoint_and_mul_eq_univ hdis hmul
  let f : N × C →* G := {
    toFun := fun x => x.1.val * x.2.val
    map_one' := one_mul _
    map_mul' := by
      intro x y
      change (x.1.val*y.1.val)*(x.2.val*y.2.val) = (x.1.val*x.2.val)*(y.1.val*y.2.val)
      have hc := mem_centralizer_iff.mp x.2.property y.1.val y.1.property
      rw [mul_assoc,← mul_assoc y.1.val,hc,mul_assoc,← mul_assoc x.1.val]
  }
  exact hprod N C ht hct ⟨MulEquiv.ofBijective f ((isComplement_iff_bijective N C).mp hcomp)⟩

theorem central_iff {G : Type} [Group G] (N : Subgroup G) [N.Normal] (x : G) :
    x ∈ centralizer (N : Set G) ↔ (MulAut.conjNormal x : MulAut N) = 1 := by
  rw [mem_centralizer_iff]
  constructor
  · intro hx
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    rw [MulAut.conjNormal_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (hx _ y.property).symm
  · intro hx y hy
    have h := MulAut.conjNormal_apply x (⟨y,hy⟩ : N)
    rw [hx] at h
    exact (mul_inv_eq_iff_eq_mul.mp h.symm).symm

theorem inner_iff {G : Type} [Group G] (N : Subgroup G) [N.Normal] (x : G) :
    x ∈ N ⊔ centralizer (N : Set G) ↔ ∃ a : N, MulAut.conjNormal x = MulAut.conj a := by
  rw [mem_sup_of_normal_left]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨⟨a,ha⟩,?_⟩
    rw [map_mul,(central_iff N b).mp hb,mul_one]
    exact MulAut.conjNormal_val (h := (⟨a,ha⟩ : N))
  · rintro ⟨a,ha⟩
    refine ⟨a.val,a.property,a.val⁻¹*x,(central_iff N _).mpr ?_,mul_inv_cancel_left _ _⟩
    rw [map_mul,map_inv,ha,MulAut.conjNormal_val,inv_mul_cancel]

/-- Conjugation restricted to N sends each n-root whose p-th power acts
by an inner automorphism to an automorphism killed by p * gcd(n, |N|). -/
theorem conj_exponent {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    {z : G} {p n : ℕ} (hz : z^n = 1) (hp : z^p ∈ N ⊔ centralizer (N : Set G)) :
    (MulAut.conjNormal z : MulAut N)^(p * n.gcd (Nat.card N)) = 1 := by
  obtain ⟨a,ha⟩ := (inner_iff N _).mp hp
  rw [pow_mul,← map_pow]
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply Nat.dvd_gcd
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [← map_pow,pow_right_comm,hz,one_pow,map_one]
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [ha,← map_pow,pow_card_eq_one',map_one]

/-- On an occupied coset, multiplying the representative on the left by N
identifies its roots with twisted roots in the inner automorphism coset.
The reverse implication uses N ∩ C_G(N) = 1. -/
theorem twist_count {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hdis : Disjoint N (centralizer (N : Set G)))
    {n : ℕ} (hn : 0 < n) (hd : n ∣ Nat.card G) (hr : {x : G | x^n=1}.ncard ≤ n)
    {x : G} (hx : x^n = 1) {p : ℕ} (hxp : x^p ∈ N ⊔ centralizer (N : Set G))
    (hdiv : p * n.gcd (Nat.card N) ∣ n) :
    let d := n.gcd (Nat.card N)
    {a : N | (MulAut.conj a * MulAut.conjNormal x)^(p*d) = 1}.ncard = d := by
  let d := n.gcd (Nat.card N)
  let D := N ⊔ centralizer (N : Set G)
  let T : Set G := {y | y^n=1 ∧ mk' N y = mk' N x}
  have hcard : T.ncard = d := le_antisymm ((bounds N hn hd hr).2.2.1 _)
    (HallCoset.coset_floor N n _ hn ⟨x,hx,rfl⟩)
  have hiff (a : N) :
      (MulAut.conj a * MulAut.conjNormal x)^(p*d) = 1 ↔ a.val*x ∈ T := by
    have hmul : mk' N (a.val*x) = mk' N x := by
      rw [map_mul,show mk' N a.val = 1 from (eq_one_iff _).mpr a.property,one_mul]
    rw [← MulAut.conjNormal_val,← map_mul]
    constructor
    · intro h
      refine ⟨Subgroup.disjoint_def.mp hdis ?_ ((central_iff N _).mpr ?_),hmul⟩
      · apply (eq_one_iff _).mp
        rw [← mk'_apply,map_pow,hmul,← map_pow,hx,map_one]
      · rw [map_pow]
        exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr h).trans hdiv)
    · intro h
      refine conj_exponent N h.1 ?_
      have ha : a.val ∈ D := (show N ≤ D from le_sup_left) a.property
      apply (eq_one_iff (N := D) _).mp
      rw [← mk'_apply,map_pow,map_mul,show mk' D a.val = 1 from (eq_one_iff _).mpr ha,
        one_mul,← map_pow]
      exact (eq_one_iff _).mpr hxp
  refine Eq.trans (Set.ncard_congr (t := T) (fun a _ => a.val*x)
    (fun a ha => (hiff a).mp ha) (fun a b _ _ hab => Subtype.ext (mul_right_cancel hab)) ?_) hcard
  intro y hy
  let a : N := ⟨y/x,QuotientGroup.eq_iff_div_mem.mp hy.2⟩
  have he : a.val*x = y := div_mul_cancel _ _
  exact ⟨a,(hiff a).mpr (he.symm ▸ hy),he⟩

/-- If the central product fails to exhaust G, Cauchy's theorem in
G/(N C_G(N)) and root lifting supply an outer p-automorphism.
Every power of this automorphism has the exact same twisted root count. -/
theorem outer_witness {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hdis : Disjoint N (centralizer (N : Set G)))
    (ht : N ⊔ centralizer (N : Set G) ≠ ⊤)
    {n : ℕ} (hn : 0 < n) (hd : n ∣ Nat.card G) (hr : {x : G | x^n=1}.ncard ≤ n)
    (hmiss : ∀ M : Subgroup G, M ≠ ⊤ → ¬ n ∣ Nat.card M) :
    let d := n.gcd (Nat.card N)
    ∃ p : ℕ, Nat.Prime p ∧ p.Coprime (Nat.card N / d) ∧
      ∃ e : MulAut N, (∀ a : N, e ≠ MulAut.conj a) ∧
        (∃ a : N, e^p = MulAut.conj a) ∧ (∃ b : ℕ, e^(p^b) = 1) ∧
        ∀ i : ℕ, {a : N | (MulAut.conj a * e^i)^(p*d) = 1}.ncard = d := by
  let d := n.gcd (Nat.card N)
  let D := N ⊔ centralizer (N : Set G)
  let c := n.gcd (Nat.card D)
  have hcn : c ∣ n := Nat.gcd_dvd_left _ _
  have hdc : d ∣ c := Nat.gcd_dvd_gcd_of_dvd_right n (card_dvd_of_le (show N ≤ D from le_sup_left))
  have hne : n / c ≠ 1 := by
    intro he
    have hm := Nat.div_mul_cancel hcn
    rw [he,one_mul] at hm
    exact hmiss D ht (hm ▸ Nat.gcd_dvd_right _ _)
  obtain ⟨p,hp,hpdiv⟩ := Nat.exists_prime_and_dvd hne
  let : Fact p.Prime := ⟨hp⟩
  have hpnd : p ∣ n / d := hpdiv.trans (Nat.div_dvd_div_left hcn hdc)
  have hpn : p * d ∣ n := (Nat.mul_comm p d).symm ▸
    ((Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mp hpnd)
  have hcop : p.Coprime (Nat.card N / d) :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hn)).coprime_dvd_left hpnd
  obtain ⟨q,hq⟩ := exists_prime_orderOf_dvd_card' p (hpdiv.trans (bounds D hn hd hr).1)
  obtain ⟨x,hx,hxq⟩ := lift_root D hn (y := q)
    (orderOf_dvd_iff_pow_eq_one.mp (hq.symm ▸ hpdiv))
  let t := ordCompl[p] n
  let z := x^t
  have hz : z^n = 1 := by dsimp only [z]; rw [pow_right_comm,hx,one_pow]
  have hzD : z ∉ D := by
    intro h
    have hq' : q^t = 1 := by
      rw [← hxq,← map_pow]
      exact (eq_one_iff _).mpr h
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hq'
    rw [hq] at hdiv
    exact Nat.not_dvd_ordCompl hp hn.ne' hdiv
  have hzp : z^p ∈ D := by
    apply (eq_one_iff _).mp
    rw [← mk'_apply,show z = x^t from rfl, pow_right_comm,map_pow,map_pow,hxq,← hq,
      pow_orderOf_eq_one,one_pow]
  let e : MulAut N := MulAut.conjNormal z
  refine ⟨p,hp,hcop,e,fun a ha => hzD ((inner_iff N _).mpr ⟨a,ha⟩),?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := (inner_iff N _).mp hzp
    exact ⟨a, (map_pow (MulAut.conjNormal (H := N)) _ _).symm.trans ha⟩
  · refine ⟨n.factorization p,?_⟩
    dsimp only [e,z]
    rw [← map_pow,← pow_mul,Nat.mul_comm,show p ^ n.factorization p * t = n from
      Nat.ordProj_mul_ordCompl_eq_self n p,hx,map_one]
  · intro i
    dsimp only [e]
    rw [← map_pow]
    exact twist_count N hdis hn hd hr (x := z^i) (by rw [pow_right_comm,hz,one_pow])
      (by rw [pow_right_comm]; exact D.pow_mem hzp _) hpn

/-- Each subgroup whose order is a multiple of h already contains at least
h roots. Under equality it contains all conjugates of a fixed nontrivial
root, so its normal core is the entire simple group. -/
theorem missed_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {h : ℕ}
    (hh : 1 < h) (hd : h ∣ Nat.card G) (hr : {x : G | x^h=1}.ncard ≤ h)
    (M : Subgroup G) (ht : M ≠ ⊤) : ¬ h ∣ Nat.card M := by
  intro hm
  have h0 : 0 < h := by omega
  have he : M.subtype '' {x : M | x^h=1} = {x : G | x^h=1} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact congrArg Subtype.val (show x^h = 1 from hx)
    · rw [Set.ncard_image_of_injective _ M.subtype_injective]
      exact hr.trans (root_lower h0 hm)
  obtain ⟨p,hp,hph⟩ := Nat.exists_prime_and_dvd hh.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p (hph.trans hd)
  have hx1 : x^h = 1 := orderOf_dvd_iff_pow_eq_one.mp (hx.symm ▸ hph)
  have hxM : x ∈ M.normalCore := by
    intro b
    have hb : MulAut.conj b x ∈ {x : G | x^h=1} := by
      change (MulAut.conj b x)^h = 1
      rw [← map_pow,hx1,map_one]
    rw [← he] at hb
    obtain ⟨y,_,hy⟩ := hb
    exact (show M.subtype y = b*x*b⁻¹ from hy) ▸ (show M.subtype y ∈ M from y.property)
  have hmb := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore M.normalCore_normal).resolve_right
    (fun h => ht (top_unique (h ▸ M.normalCore_le)))
  rw [hmb,mem_bot] at hxM
  exact hp.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr hxM))

theorem not_pp {G : Type} [Group G] [Finite G] {h : ℕ} (hlt : h < Nat.card G)
    (hd : h ∣ Nat.card G) (hmiss : ∀ M : Subgroup G, M ≠ ⊤ → ¬ h ∣ Nat.card M) :
    ¬ IsPrimePow h := by
  intro hpp
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff h).mp hpp
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨M,he⟩ := Sylow.exists_subgroup_card_pow_prime p hd
  refine hmiss M (fun ht => hlt.ne ?_) (dvd_of_eq he.symm)
  rw [← he,ht,card_top]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-206188.R1.H2.R2.lean#L4175-L4253 (via LTS Wiki)
open scoped Classical in
lemma powCount_eq_sum_cycCount {G : Type} [Group G] [Fintype G]
    {d : ℕ} (hd : 0 < d) :
    Fintype.card {x : G // x ^ d = 1} =
      ∑ k ∈ d.divisors, Fintype.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} * k.totient := by
  classical
  let A := Finset.univ.filter (fun x : G => x ^ d = 1)
  have hA : Fintype.card {x : G // x ^ d = 1} = A.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl G) fun x => by simp [A])
  rw [hA, Finset.card_eq_sum_card_fiberwise (f := Subgroup.zpowers)
    (t := A.image Subgroup.zpowers) (fun x hx => Finset.mem_image_of_mem _ hx)]
  have himg : A.image Subgroup.zpowers =
      Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d) := by
    ext H
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_zpowers]
      exact orderOf_dvd_iff_pow_eq_one.mpr hx
    · rintro ⟨hcyc, hdvd⟩
      obtain ⟨⟨x, hxH⟩, hxgen⟩ := IsCyclic.exists_generator (α := H)
      have hH_eq : Subgroup.zpowers x = H := by
        apply le_antisymm (Subgroup.zpowers_le_of_mem hxH)
        intro y hy
        obtain ⟨k, hk⟩ := hxgen ⟨y, hy⟩
        rw [Subgroup.mem_zpowers_iff]
        exact ⟨k, congrArg Subtype.val hk⟩
      refine ⟨x, ?_, hH_eq⟩
      rw [← orderOf_dvd_iff_pow_eq_one, ← Nat.card_zpowers, hH_eq]
      exact hdvd
  rw [himg]
  have hfib : ∀ H ∈ Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d),
      (A.filter (fun x => Subgroup.zpowers x = H)).card = (Nat.card H).totient := by
    intro H hH
    obtain ⟨hcyc, hdvd⟩ := (Finset.mem_filter.mp hH).2
    have hset : (A.filter (fun x => Subgroup.zpowers x = H)).card =
        (Finset.univ.filter (fun x : H => orderOf x = Fintype.card H)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨⟨x, by
            have hzx : Subgroup.zpowers x = H := (Finset.mem_filter.mp hx).2
            rw [← hzx]
            exact Subgroup.mem_zpowers x⟩, by
            have hzx : Subgroup.zpowers x = H := (Finset.mem_filter.mp hx).2
            have hxH : x ∈ H := hzx ▸ Subgroup.mem_zpowers x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Nat.card_eq_fintype_card]
            have hord : orderOf (⟨x, hxH⟩ : H) = orderOf x := (Subgroup.orderOf_coe ⟨x, hxH⟩).symm
            rw [hord, ← hzx, Nat.card_zpowers]⟩
          invFun := fun ⟨⟨x, hxH⟩, hxord⟩ => ⟨x, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
            have hxord' : orderOf x = Fintype.card H := by simpa [Subgroup.orderOf_coe] using hxord
            have hxord'' : orderOf x = Nat.card H := by rw [Nat.card_eq_fintype_card]; exact hxord'
            refine ⟨orderOf_dvd_iff_pow_eq_one.mp (hxord'' ▸ hdvd), ?_⟩
            exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem hxH)
              (by rw [Nat.card_zpowers, hxord''])⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [hset, IsCyclic.card_orderOf_eq_totient dvd_rfl, ← Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl hfib]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun H : Subgroup G => Nat.card H)
    (t := d.divisors) (fun H hH => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hH).2.2, hd.ne'⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_const : ∀ H ∈ (Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d)).filter
      (fun H : Subgroup G => Nat.card H = k), (Nat.card H).totient = k.totient := by
    intro H hH
    rw [(Finset.mem_filter.mp hH).2]
  rw [Finset.sum_congr rfl hk_const, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact Equiv.subtypeEquiv (Equiv.refl _) fun H => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, (Nat.mem_divisors.mp hk).1⟩, rfl⟩

open scoped Pointwise in
/-- All conjugates of a proper nontrivial cyclic subgroup are distinct at
the cosets of a proper stabilizer. Their cardinalities are unchanged. -/
theorem cyclic_orbit {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {k : ℕ} (hk : 1 < k) (hlt : k < Nat.card G) (hex : ∃ x : G, orderOf x = k) :
    ∃ M : Subgroup G, M ≠ ⊤ ∧
      M.index ≤ Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} := by
  classical
  obtain ⟨x,hx⟩ := hex
  let P := zpowers x
  have hP : Nat.card P = k := (Nat.card_zpowers _).trans hx
  let : MulAction G (Subgroup G) := MulAction.compHom (Subgroup G) (ConjAct.toConjAct (G := G)).toMonoidHom
  let M := stabilizer G P
  have mt : M ≠ ⊤ := by
    intro h
    have hnormal : P.Normal := by
      constructor
      intro a ha g
      have hg := mem_stabilizer_iff.mp (show g ∈ M by rw [h]; exact mem_top g)
      change P.map (MulAut.conj g).toMonoidHom = P at hg
      rw [← hg]
      exact ⟨a,ha,rfl⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P hnormal with hbot | htop
    · rw [hbot,card_bot] at hP
      exact hk.ne hP
    · rw [htop,card_top] at hP
      exact hlt.ne hP.symm
  have hf : ∀ H ∈ orbit G P, IsCyclic H ∧ Nat.card H = k := by
    intro H hH
    obtain ⟨g,rfl⟩ := mem_orbit_iff.mp hH
    change IsCyclic (P.map (MulAut.conj g).toMonoidHom) ∧ Nat.card (P.map (MulAut.conj g).toMonoidHom) = k
    constructor
    · dsimp only [P]
      rw [MonoidHom.map_zpowers]
      infer_instance
    · exact (Nat.card_congr (P.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm.trans hP
  refine ⟨M,mt,?_⟩
  rw [Subgroup.index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer G P)]
  exact Nat.card_le_card_of_injective (fun H : orbit G P => ⟨H.val,hf _ H.property⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun H : {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} => H.val) h))

/-- One orbit of cyclic subgroups for each realized nontrivial order
already uses at least the minimum proper index times the sum of the
totients. The identity gives the strict inequality. -/
theorem small_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {h : ℕ}
    (h0 : 0 < h) (hlt : h < Nat.card G) (hr : {x : G | x^h=1}.ncard ≤ h) :
    ∃ M : Subgroup G, M ≠ ⊤ ∧ Nat.card G ∣ M.index.factorial ∧
    ∀ J : Finset ℕ, (∀ k ∈ J, 1 < k ∧ k ∣ h ∧ ∃ x : G, orderOf x = k) →
      M.index * (∑ k ∈ J, k.totient) < h := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hmin : ∃ m, ∃ M : Subgroup G, M ≠ ⊤ ∧ M.index = m :=
    ⟨_,⊥,bot_ne_top,rfl⟩
  obtain ⟨M,hm,he⟩ := Nat.find_spec hmin
  have hindex : Nat.card G ∣ M.index.factorial := by
    have hc : M.normalCore = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore M.normalCore_normal).resolve_right
        (fun heq => hm (top_unique (heq ▸ M.normalCore_le)))
    -- The action on cosets, as in Mathlib.GroupTheory.IndexNormal.
    have hk : M.normalCore.index ∣ M.index.factorial := by
      rw [normalCore_eq_ker,index_ker,index_eq_card,← Nat.card_perm]
      exact card_subgroup_dvd_card (toPermHom G (G ⧸ M)).range
    rwa [hc,index_bot] at hk
  refine ⟨M,hm,hindex,?_⟩
  intro J hJ
  let C (k : ℕ) := Fintype.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k}
  have hcount : ∑ k ∈ h.divisors, C k * k.totient ≤ h := by
    rw [show (∑ k ∈ h.divisors, C k * k.totient) = Fintype.card {x : G // x^h=1}
      from (powCount_eq_sum_cycCount h0).symm,← Nat.card_eq_fintype_card]
    exact hr
  have h1 : 0 < C 1 := by
    have : Nonempty {H : Subgroup G // IsCyclic H ∧ Nat.card H = 1} :=
      ⟨⟨⊥,isCyclic_of_subsingleton,card_bot⟩⟩
    exact Fintype.card_pos
  have hdis : 1 ∉ J := fun hj => (lt_irrefl 1) (hJ 1 hj).1
  have hsubset : insert 1 J ⊆ h.divisors := by
    intro k hk
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h0.ne'⟩
    rcases Finset.mem_insert.mp hk with rfl | hj
    · exact one_dvd _
    · exact (hJ k hj).2.1
  have hbound := (Finset.sum_le_sum_of_subset (f := fun k : ℕ => C k * k.totient) hsubset).trans hcount
  rw [Finset.sum_insert hdis,Nat.totient_one,mul_one] at hbound
  have hle : M.index * (∑ k ∈ J, k.totient) ≤ ∑ k ∈ J, C k * k.totient := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ ?_
    obtain ⟨hk1,hd,hx⟩ := hJ k hk
    obtain ⟨L,hL,hcard⟩ := cyclic_orbit hk1 (lt_of_le_of_lt (Nat.le_of_dvd h0 hd) hlt) hx
    dsimp only [C]
    rw [he,← Nat.card_eq_fintype_card]
    exact (Nat.find_min' hmin ⟨L,hL,rfl⟩).trans hcard
  exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_add_of_pos_left h1) hbound)

/-- Every prime divisor p of h lies strictly below h divided by *any*
prime divisor of the simple group order. In particular even the product
of two distinct primes cannot give equality. -/
theorem prime_restriction {G : Type} [Group G] [Finite G] {h : ℕ}
    (hh : 1 < h) (hd : h ∣ Nat.card G) (hpp : ¬ IsPrimePow h) {M : Subgroup G}
    (hfac : Nat.card G ∣ M.index.factorial)
    (hw : ∀ J : Finset ℕ, (∀ k ∈ J, 1 < k ∧ k ∣ h ∧ ∃ x : G, orderOf x = k) →
      M.index * (∑ k ∈ J, k.totient) < h) :
    ∀ p q : ℕ, p.Prime → p ∣ h → q.Prime → q ∣ Nat.card G → p*q < h := by
  intro p q hp hph hq hqG
  have hpr := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hh).mp hpp
  obtain ⟨r,hr,hrp⟩ := hpr.exists_ne p
  obtain ⟨hr',hrh,_⟩ := Nat.mem_primeFactors.mp hr
  have hJ : ∀ k ∈ ({p,r} : Finset ℕ), 1 < k ∧ k ∣ h ∧ ∃ x : G, orderOf x = k := by
    intro k hk
    obtain ⟨hkprime,hkh⟩ : k.Prime ∧ k ∣ h := by
      rcases Finset.mem_insert.mp hk with rfl | hrk
      · exact ⟨hp,hph⟩
      · rw [Finset.mem_singleton.mp hrk]
        exact ⟨hr',hrh⟩
    let : Fact k.Prime := ⟨hkprime⟩
    exact ⟨hkprime.one_lt,hkh,exists_prime_orderOf_dvd_card' k (hkh.trans hd)⟩
  have w := hw _ hJ
  rw [Finset.sum_pair hrp.symm,Nat.totient_prime hp,Nat.totient_prime hr'] at w
  have hle : q ≤ M.index := hq.dvd_factorial.mp (hqG.trans hfac)
  rw [Nat.mul_comm p q]
  have hr2 := hr'.two_le
  exact lt_of_le_of_lt (Nat.mul_le_mul hle (show p ≤ p-1+(r-1) by omega)) w

theorem strict_hall (hall : H1) {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {h : ℕ} (hh : 1 < h) (hlt : h < Nat.card S)
    (hd : h ∣ Nat.card S) (hc : h.Coprime (Nat.card S / h)) :
    h < {x : S | x^h=1}.ncard := by
  by_contra! hr
  have hm := missed_simple hh hd hr
  have hpp := not_pp hlt hd hm
  obtain ⟨M,ht,hf,hw⟩ := small_index (by omega) hlt hr
  exact (hall S hnc h hh hlt hd hpp hm (prime_restriction hh hd hpp hf hw)
    ⟨M,ht,hf,hw⟩ hc).not_ge hr

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1.H2 := by
  intro hall twisted G _ _ hns _ n hn hlt hd hmiss hprod hnorm
  by_contra! hr
  have hn0 : 0 < n := by omega
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hn.trans hlt)
  obtain ⟨L,hL,hLb,hLt,_⟩ := simple_quotient_of_nonsimple hns
  obtain ⟨N,hN,hb,hNL,hmin⟩ := exists_minimal_normal_le L hLb
  have ht : N ≠ ⊤ := fun h => hLt (top_unique (h ▸ hNL))
  obtain ⟨hnc,hcop,y,hy⟩ := hnorm N hN hb
  let d := n.gcd (Nat.card N)
  have hdn : d ∣ n := Nat.gcd_dvd_left _ _
  have hdN : d ∣ Nat.card N := Nat.gcd_dvd_right _ _
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hn0
  have hd1 : 1 < d := by
    have hne : d ≠ 1 := fun he => hcop (Nat.coprime_iff_gcd_eq_one.mpr he).symm
    omega
  have hy' : y^d ≠ 1 :=
    fun h => hy (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr h).trans hdn))
  have hdlt : d < Nat.card N := by
    refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdN) ?_
    intro he
    exact hy' (he.symm ▸ pow_card_eq_one')
  have hrN : {x : N | x^d=1}.ncard ≤ d := normal_bound N hn0 hd hr
  let : Nontrivial N := (nontrivial_iff_ne_bot N).mpr hb
  by_cases hs : IsSimpleGroup N
  · by_cases hc : d.Coprime (Nat.card N / d)
    · exact (strict_hall hall hnc hd1 hdlt hdN hc).not_ge hrN
    have hdis := disjoint_central N hmin hnc
    have hproper := proper_join_central N hb ht hdis hprod
    obtain ⟨p,hp,hpd,e,houter,hinner,hpow,hwit⟩ :=
      outer_witness N hdis hproper hn0 hd hr hmiss
    have hm := missed_simple hd1 hdN hrN
    have hpp := not_pp hdlt hdN hm
    obtain ⟨M,hmt,hf,hw⟩ := small_index hd0 hdlt hrN
    exact (twisted N hnc d hd1 hdlt hdN hpp hm (prime_restriction hd1 hdN hpp hf hw)
      ⟨M,hmt,hf,hw⟩ hc p hp hpd e houter hinner hpow (fun i _ _ => hwit i)).not_ge hrN
  · have hchar := characteristic_simple_of_minimal N hmin
    obtain ⟨K,hK,hKb,hKt,hsK⟩ := simple_quotient_of_nonsimple hs
    have hqnc := quotient_noncomm hchar hnc hKt
    obtain ⟨h,hh,hsz,hdq,hc,hrq⟩ := hall_quotient hchar hKb hKt hd1 hdN ⟨y,hy'⟩ hrN
    exact (strict_hall hall hqnc hh hsz hdq hc).not_ge hrq

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1
