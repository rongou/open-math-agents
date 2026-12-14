import OMAStatements.S_mo_440527

-- Reduction mo-440527.R2
-- Author: Ethan (@Ethant35)

/- The forward direction reduces to a question about products of
indecomposable orders passing a Sylow sieve, and order recognition.
For the converse, the projective and alternating families, and the
orders 5616, 7920, 95040, 1451520, are proved here. The three further
orders needed for the small degrees and sporadic cases are isolated in
H3. H4 concerns only degrees above 100 for which no arithmetic
certificate from the two infinite families is available. -/

namespace OMA.R_mo_440527_R2
open OMA.S_mo_440527

/-- Classification of the remaining products after taking the longest
possible factorization and imposing the prime-by-prime restrictions. -/
def H1 : Prop :=
  ∀ m ∈ simpleOrders, 3600 ≤ m → m ∉ sporadicOrders →
    (∀ p : ℕ, p.Prime → p ∣ m → 120 * p * (p + 1) ≤ m ∧
      (m / p < p * (p + 1) → 120 ≤ m / p % p ∧ ¬Squarefree (m / p % p) ∧
        m / p % p ∣ m / p ∧ ∃ k ∈ simpleOrders, k ∣ m / p % p ∧ 2 * k ≤ m / p % p)) →
    (∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ b : ℕ, b < p → m ≠ p * (p+1) * b) →
    ∀ l : List ℕ, 2 ≤ l.length → l.prod = m →
      (∀ k ∈ l, k ∈ simpleOrders ∧ 60 ≤ k ∧ k * 60 ≤ m ∧
        ¬IsProductOfSimpleOrders k ∧ k ∉ sporadicOrders ∧
        (∀ n : ℕ, 9 ≤ n → k ≠ n.factorial / 2)) →
      ∃ n : ℕ, 9 ≤ n ∧ m = n.factorial / 2

/-- Recognize the alternating group by its order among simple groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
    ∀ n : ℕ, 9 ≤ n → Nat.card G = n.factorial / 2 → Nonempty (G ≃* alternatingGroup (Fin n))

/-- The three outstanding simple orders, for J3, PSp(6,3) and F4(2). -/
def H3 : Prop :=
  50232960 ∈ simpleOrders ∧ 4585351680 ∈ simpleOrders ∧ 3311126603366400 ∈ simpleOrders

/-- It suffices to solve a numerical factorization problem in the two
displayed families. For exceptional degrees only, one may instead peel
off a proper simple divisor with quotient in the generated monoid. -/
def H4 : Prop :=
  ∀ n : ℕ, 101 ≤ n → ¬(IsPrimePow (n-1) ∧ 2 ∣ n-1) →
    (¬∃ qs ns : List ℕ, (∀ q ∈ qs, IsPrimePow q ∧ 4 ≤ q) ∧
      (∀ a ∈ ns, 5 ≤ a) ∧ 2 ≤ qs.length + ns.length ∧
      (qs.map fun q => q * (q - 1) * (q + 1) / (if 2 ∣ q - 1 then 2 else 1)).prod *
        (ns.map fun a => a.factorial / 2).prod = n.factorial / 2) →
    ∃ k ∈ simpleOrders, ∃ r : ℕ, 1 < r ∧ k * r = n.factorial / 2 ∧
      r ∈ Submonoid.closure simpleOrders

/-- A proper subgroup of a simple group gives a faithful coset action. -/
lemma card_dvd_index_factorial {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (N : Subgroup G) (hN : N ≠ ⊤) : Nat.card G ∣ N.index.factorial := by
  let f := MulAction.toPermHom G (G ⧸ N)
  have hinj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply (Subgroup.Normal.eq_bot_or_eq_top f.normal_ker).resolve_right
    intro h
    apply hN
    apply top_unique
    rw [← h]
    exact N.normalCore_eq_ker ▸ N.normalCore_le
  have h := Subgroup.card_dvd_of_injective f hinj
  rw [Nat.card_perm] at h
  exact h

/-- The normalizer of a nontrivial Sylow subgroup in a nonabelian simple
group is proper and has order strictly greater than the prime. -/
lemma normalizer_bound {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ∃ a b : G, a * b ≠ b * a) {p : ℕ} [hp : Fact p.Prime]
    (hd : p ∣ Nat.card G) (P : Sylow p G) :
    Subgroup.normalizer (P : Set G) ≠ ⊤ ∧ p < Nat.card (Subgroup.normalizer (P : Set G)) := by
  have hbot := P.ne_bot_of_dvd_card hd
  have htop : (P : Subgroup G) ≠ ⊤ := by
    intro h
    obtain ⟨i, hi⟩ := P.isPGroup'.exists_card_eq
    rw [h, Subgroup.card_top] at hi
    have := (IsPGroup.of_card hi).isNilpotent
    obtain ⟨a, b, hab⟩ := hnc
    exact hab (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance a b)
  refine ⟨fun h => htop ((Subgroup.normalizer_eq_top_iff.mp h).eq_bot_or_eq_top.resolve_left hbot), ?_⟩
  have hpP := Nat.le_of_dvd Nat.card_pos (P.dvd_card_of_dvd_card hd)
  by_contra! hle
  have he : (P : Subgroup G) = Subgroup.normalizer (P : Set G) :=
    Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (hle.trans hpP)
  have hcard : Nat.card P = p := le_antisymm (by rw [he]; exact hle) hpP
  have := isCyclic_of_prime_card hcard
  have hz : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) :=
    he.ge.trans (Subgroup.le_centralizer _)
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hz
  rcases (MonoidHom.transferSylow P hz).normal_ker.eq_bot_or_eq_top with h | h
  · exact htop (by simpa [h] using hcomp.sup_eq_top)
  · exact hbot (by simpa [h] using hcomp.disjoint)

/-- Each prime in a simple order has a proper Sylow index and a
normalizer with at least twice the prime order, by Burnside transfer. -/
lemma simple_sylow {m p : ℕ} (hm : m ∈ simpleOrders) (hp : p.Prime) (hd : p ∣ m) :
    ∃ d : ℕ, 1 < d ∧ d ≡ 1 [MOD p] ∧ p * d ∣ m ∧ p * d < m ∧ m ∣ d.factorial := by
  obtain ⟨G, g, f, s, hnc, rfl⟩ := hm
  have := Fact.mk hp
  let P : Sylow p G := Classical.arbitrary _
  let N := Subgroup.normalizer (P : Set G)
  obtain ⟨hne, hgt⟩ := normalizer_bound hnc hd P
  have hpos : 0 < N.index := Nat.card_pos (α := G ⧸ N)
  have hone : N.index ≠ 1 := fun h => hne (Subgroup.index_eq_one.mp h)
  have hdiv : p ∣ Nat.card N :=
    (P.dvd_card_of_dvd_card hd).trans (Subgroup.card_dvd_of_le Subgroup.le_normalizer)
  refine ⟨N.index, by omega, ?_, ?_, ?_, card_dvd_index_factorial N hne⟩
  · rw [← P.card_eq_index_normalizer]
    exact card_sylow_modEq_one p G
  · exact (mul_dvd_mul hdiv (dvd_refl N.index)).trans (dvd_of_eq N.card_mul_index)
  · exact (Nat.mul_lt_mul_of_pos_right hgt hpos).trans_eq N.card_mul_index

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma small_order_test :
    ∀ n : Fin 60, 1 < n.val → ∃ p : Fin 60, p.val.Prime ∧ p.val ∣ n.val ∧
      ∀ d : Fin 30, 1 < d.val → d.val % p.val = 1 → p.val * d.val ∣ n.val →
        p.val * d.val < n.val → n.val > d.val.factorial := by
  decide +kernel

lemma simple_lower {m : ℕ} (hm : m ∈ simpleOrders) : 60 ≤ m := by
  by_contra! hs
  have h1 : 1 < m := by
    obtain ⟨G, g, f, s, _, rfl⟩ := hm
    exact Finite.one_lt_card
  obtain ⟨p, hp, hd, hcheck⟩ := small_order_test ⟨m, hs⟩ h1
  obtain ⟨d, hd1, hdmod, hdv, hlt, hfact⟩ := simple_sylow hm hp hd
  have hdlt : d < 30 := by
    have := Nat.mul_le_mul_right d hp.two_le
    omega
  have hr : d % p.val = 1 := (show d % p.val = 1 % p.val from hdmod).trans
    (Nat.mod_eq_of_lt hp.one_lt)
  exact (hcheck ⟨d, hdlt⟩ hd1 hr hdv hlt).not_ge (Nat.le_of_dvd (Nat.factorial_pos d) hfact)

/-- The prime divisor p must occur in one factor. Burnside transfer
leaves a multiplier of at least two in that factor, while at least one
other factor is itself a simple order. -/
lemma product_split {m p : ℕ} (hm : IsProductOfSimpleOrders m)
    (hp : p.Prime) (hd : p ∣ m) :
    ∃ d s k : ℕ, p + 1 ≤ d ∧ d ≡ 1 [MOD p] ∧ 2 ≤ s ∧ k ∈ simpleOrders ∧
      p * d * (s * k) ∣ m := by
  obtain ⟨l, hl, hs, rfl⟩ := hm
  obtain ⟨a, ha, hpa⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
  obtain ⟨d, hd1, hmod, ⟨s, he⟩, hlt, _⟩ := simple_sylow (hs a ha) hp hpa
  have hdlo := Nat.le_of_dvd (show 0 < d-1 by omega)
    ((Nat.modEq_iff_dvd' hd1.le).mp hmod.symm)
  have htwo : 2 ≤ s := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (p*d) (show s ≤ 1 by omega)
    rw [mul_one, ← he] at hle
    exact hlt.not_ge hle
  have hlen := List.length_erase_of_mem ha
  obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos (show 0 < (l.erase a).length by omega)
  refine ⟨d, s, k, by omega, hmod, htwo, hs k (List.mem_of_mem_erase hk),
    ?_⟩
  rw [← mul_assoc, ← he, ← List.prod_erase ha]
  exact mul_dvd_mul (dvd_refl a) (List.dvd_prod hk)

lemma product_lower {m : ℕ} (hm : IsProductOfSimpleOrders m) : 3600 ≤ m := by
  obtain ⟨l, hl, hs, rfl⟩ := hm
  have hpos := List.prod_pos (s := l) (by
    intro k hk
    have := simple_lower (hs k hk)
    omega)
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
  have hlen := List.length_erase_of_mem ha
  obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (show 0 < (l.erase a).length by omega)
  have hd : a*b ∣ l.prod := by
    rw [← List.prod_erase ha]
    exact mul_dvd_mul (dvd_refl a) (List.dvd_prod hb)
  exact (Nat.mul_le_mul (simple_lower (hs a ha))
    (simple_lower (hs b (List.mem_of_mem_erase hb)))).trans (Nat.le_of_dvd hpos hd)

/-- If the cofactor b of p is small, the complementary divisor to the
Sylow count is uniquely fixed by reduction modulo p. -/
lemma product_residue {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hm : IsProductOfSimpleOrders (p * b)) (hsmall : b < p * (p+1)) :
    ∃ k ∈ simpleOrders, k ∣ b % p ∧ 2 * k ≤ b % p ∧ b % p ∣ b := by
  obtain ⟨d, s, k, hd, hmod, hs, hk, ⟨t, ht⟩⟩ :=
    product_split hm hp (dvd_mul_right _ _)
  have he : b = d * (s * k * t) := by
    apply Nat.mul_left_cancel hp.pos
    rw [ht]
    ring
  have hsmall' : s * k * t < p := by
    by_contra! h
    have hh := Nat.mul_le_mul hd h
    rw [← he, mul_comm (p+1)] at hh
    exact hsmall.not_ge hh
  have hr : b % p = s * k * t := by
    rw [he, Nat.mul_mod, show d % p = 1 from
      (show d % p = 1 % p from hmod).trans (Nat.mod_eq_of_lt hp.one_lt),
      Nat.mod_eq_of_lt hsmall', one_mul, Nat.mod_eq_of_lt hsmall']
  have htpos : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero, mul_zero] at he
    omega
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · rw [hr]
    exact dvd_mul_of_dvd_left (dvd_mul_left k s) t
  · rw [hr]
    exact (Nat.mul_le_mul_right k hs).trans (Nat.le_mul_of_pos_right _ htpos)
  · rw [hr, he]
    exact dvd_mul_left _ _

lemma product_prime_lower {m p : ℕ} (hm : IsProductOfSimpleOrders m) (hp : p.Prime)
    (hd : p ∣ m) : 120 * p * (p + 1) ≤ m := by
  have hm0 := product_lower hm
  obtain ⟨d, s, k, hd, _, hs, hk, hdiv⟩ := product_split hm hp hd
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left p hd) (Nat.mul_le_mul hs (simple_lower hk))
  rw [show 120 * p * (p + 1) = p * (p + 1) * (2 * 60) by ring]
  exact h.trans (Nat.le_of_dvd (by omega) hdiv)

lemma simple_not_squarefree {m : ℕ} (hm : m ∈ simpleOrders) : ¬Squarefree m := by
  obtain ⟨G, g, f, s, ⟨a, b, hab⟩, rfl⟩ := hm
  intro h
  have := IsZGroup.of_squarefree h
  exact hab (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance a b)

lemma product_length_bound (l : List ℕ) (hs : ∀ k ∈ l, k ∈ simpleOrders) :
    l.length < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := simple_lower (hs a List.mem_cons_self)
    have hl := ih (fun b hb => hs b (List.mem_cons_of_mem a hb))
    rw [List.length_cons, List.prod_cons]
    have := Nat.mul_le_mul_right l.prod ha
    omega

/-- A maximal length factorization has no decomposable factors. -/
lemma maximal_factors {m : ℕ} (h : IsProductOfSimpleOrders m) :
    ∃ l : List ℕ, 2 ≤ l.length ∧ l.prod = m ∧
      ∀ k ∈ l, k ∈ simpleOrders ∧ 60 ≤ k ∧ k * 60 ≤ m ∧ ¬IsProductOfSimpleOrders k := by
  classical
  let P (n : ℕ) := ∃ l : List ℕ, n = l.length ∧ l.prod = m ∧ ∀ k ∈ l, k ∈ simpleOrders
  have hex : ∃ n, 2 ≤ n ∧ n ≤ m ∧ P n := by
    obtain ⟨l, hl, hs, rfl⟩ := h
    exact ⟨l.length, hl, (product_length_bound l hs).le, l, rfl, rfl, hs⟩
  obtain ⟨n, hn, hle, hgood⟩ := hex
  obtain ⟨l, hlen, he, hs⟩ := Nat.findGreatest_spec hle hgood
  have hl : 2 ≤ l.length := hn.trans ((Nat.le_findGreatest hle hgood).trans_eq hlen)
  refine ⟨l, hl, he, ?_⟩
  intro k hk
  have hr := List.length_erase_of_mem hk
  have hmul := (List.prod_erase hk).trans he
  refine ⟨hs k hk, simple_lower (hs k hk), ?_, ?_⟩
  · obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (show 0 < (l.erase k).length by omega)
    have hpos : 0 < (l.erase k).prod :=
      Nat.zero_le _ |>.trans_lt (product_length_bound _ (fun a ha => hs a (List.mem_of_mem_erase ha)))
    exact (Nat.mul_le_mul_left k ((simple_lower (hs b (List.mem_of_mem_erase hb))).trans
      (Nat.le_of_dvd hpos (List.dvd_prod hb)))).trans_eq hmul
  · rintro ⟨u, hu, hsu, hpu⟩
    have hpu' : (u ++ l.erase k).prod = m := by rw [List.prod_append, hpu, hmul]
    have hsu' : ∀ a ∈ u ++ l.erase k, a ∈ simpleOrders := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hsu a ha
      · exact hs a (List.mem_of_mem_erase ha)
    have hle' := (product_length_bound _ hsu').le.trans_eq hpu'
    have hgood' : P (u ++ l.erase k).length := ⟨_, rfl, hpu', hsu'⟩
    have hmax := (Nat.le_findGreatest hle' hgood').trans_eq hlen
    rw [List.length_append] at hmax
    omega

/-- Numerical sieve for any prime p dividing a product. In particular,
if m = p (p+1) b with 0 < b < p, then b must have a proper simple-order
divisor and cannot be squarefree. -/
lemma necessary_conditions {m : ℕ} (hm : IsProductOfSimpleOrders m)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ m) :
    120 * p * (p + 1) ≤ m ∧
    (m / p < p * (p + 1) → 120 ≤ m / p % p ∧ ¬Squarefree (m / p % p) ∧
      m / p % p ∣ m / p ∧ ∃ k ∈ simpleOrders, k ∣ m / p % p ∧ 2 * k ≤ m / p % p) := by
  refine ⟨product_prime_lower hm hp hd, ?_⟩
  intro hsmall
  have hpos := product_lower hm
  have hb : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have he := Nat.mul_div_cancel' hd
  obtain ⟨k, hk, hdiv, hlo, hr⟩ := product_residue hp hb (he.symm ▸ hm) hsmall
  have hklo := simple_lower hk
  exact ⟨by omega, fun h => simple_not_squarefree hk (h.squarefree_of_dvd hdiv),
    hr, k, hk, hdiv, hlo⟩

open MulAction

lemma sylow_single {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (hd : p ∣ Nat.card G) (hnd : ¬ p*p ∣ Nat.card G) :
    Nat.card P = p := by
  obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
  have hdiv := P.dvd_card_of_dvd_card hd
  rw [hn] at hdiv ⊢
  match n with
  | 0 => exact (hp.out.not_dvd_one hdiv).elim
  | 1 => exact pow_one p
  | n + 2 =>
    exfalso
    apply hnd
    apply dvd_trans _ (Subgroup.card_subgroup_dvd_card (P : Subgroup G))
    rw [hn, pow_add, pow_two]
    exact dvd_mul_left _ _

/-- Burnside transfer also forces the least prime to occur at least twice. -/
lemma simple_min_square {m p : ℕ} (hm : m ∈ simpleOrders)
    (hp : p.Prime) (hmin : m.minFac = p) (hd : p ∣ m) : p*p ∣ m := by
  obtain ⟨G, g, f, s, hnc, rfl⟩ := hm
  have := Fact.mk hp
  let P : Sylow p G := Classical.arbitrary _
  by_contra hnd
  have hcyc := isCyclic_of_prime_card (sylow_single P hd hnd)
  have hz := IsCyclic.normalizer_le_centralizer (P := P) hmin hcyc
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hz
  rcases (MonoidHom.transferSylow P hz).normal_ker.eq_bot_or_eq_top with h | h
  · have ht : (P : Subgroup G) = ⊤ := by simpa [h] using hcomp.sup_eq_top
    exact (normalizer_bound hnc hd P).1
      (top_unique (ht ▸ (Subgroup.le_normalizer (H := (P : Subgroup G)))))
  · exact P.ne_bot_of_dvd_card hd (by simpa [h] using hcomp.disjoint)

section SylowAction
variable {G : Type} [Group G] [Finite G]
variable {p : ℕ} [hp : Fact p.Prime]

lemma sylow_regular (P Q : Sylow p G) (hne : Q ≠ P)
    (hc : Nat.card P = p) (ht : Nat.card (Sylow p G) = p+1) :
    ∀ R : Sylow p G, R ≠ P → ∃! u : P, u.val • Q = R := by
  have hfix : ∀ u : P, u.val • P = P :=
    fun u => Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer u.property)
  let f : P → ↥({P}ᶜ : Set (Sylow p G)) := fun u =>
    ⟨u.val • Q, fun h => hne (MulAction.injective u.val (h.trans (hfix u).symm))⟩
  have hbij : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    refine ⟨?_, by rw [show Nat.card (↥P) = p from hc, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, ht]; omega⟩
    intro u v huv
    by_contra hn
    have hne' : v⁻¹ * u ≠ 1 := fun he => hn (inv_mul_eq_one.mp he).symm
    have hf : Q ∈ MulAction.fixedPoints (↥P) (Sylow p G) := by
      intro w
      have hs : (v⁻¹ * u) • Q = Q := by
        change (v.val⁻¹ * u.val) • Q = Q
        rw [mul_smul, show u.val • Q = v.val • Q from congrArg Subtype.val huv, inv_smul_smul]
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp
        (mem_zpowers_of_prime_card hc hne' (g' := w))
      exact (MulAction.stabilizer (↥P) Q).zpow_mem hs n
    have hle := P.isPGroup'.sylow_mem_fixedPoints_iff.mp hf
    exact hne (Sylow.ext (P.3 Q.2 hle))
  intro R hR
  obtain ⟨u, hu⟩ := hbij.2 ⟨R, hR⟩
  exact ⟨u, congrArg Subtype.val hu, fun v hv => hbij.1 ((Subtype.ext hv).trans hu.symm)⟩

lemma two_stabilizer_card (P Q : Sylow p G) (hne : Q ≠ P)
    (hc : Nat.card P = p) (ht : Nat.card (Sylow p G) = p+1)
    {b : ℕ} (hm : Nat.card G = p * (p+1) * b) :
    Nat.card (MulAction.stabilizer G P ⊓ MulAction.stabilizer G Q : Subgroup G) = b := by
  let N := MulAction.stabilizer G P
  let H := N ⊓ MulAction.stabilizer G Q
  have hcN : Nat.card N = p * b := by
    have h := N.card_mul_index
    have hi : N.index = p+1 :=
      (congrArg Subgroup.index P.stabilizer_eq_normalizer).trans
        (P.card_eq_index_normalizer.symm.trans ht)
    rw [hi, hm, show p * (p + 1) * b = p * b * (p+1) by ring] at h
    exact Nat.mul_right_cancel (by omega : 0 < p+1) h
  have hfix : ∀ a : P, a.val ∈ N :=
    fun a => Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer a.property)
  let f : (↥P) × H → N := fun z =>
    ⟨z.1.val * z.2.val, N.mul_mem (hfix z.1) z.2.property.1⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a, u⟩ ⟨c, v⟩ he
      have h : a.val * u.val = c.val * v.val := congrArg Subtype.val he
      have he' := congrArg (fun y : G => y • Q) h
      change (a.val * u.val) • Q = (c.val * v.val) • Q at he'
      rw [mul_smul, mul_smul, show u.val • Q = Q from u.property.2,
        show v.val • Q = Q from v.property.2] at he'
      have hn : c.val • Q ≠ P :=
        fun h => hne (MulAction.injective c.val (h.trans (show c.val • P = P from hfix c).symm))
      have heq := (sylow_regular P Q hne hc ht _ hn).unique he' rfl
      subst c
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    · intro g
      have hn : g.val • Q ≠ P :=
        fun h => hne (MulAction.injective g.val (h.trans (show g.val • P = P from g.property).symm))
      obtain ⟨c, he, _⟩ := sylow_regular P Q hne hc ht _ hn
      have hv : c.val⁻¹ * g.val ∈ H := by
        refine ⟨N.mul_mem (N.inv_mem (hfix c)) g.property, ?_⟩
        change (c.val⁻¹ * g.val) • Q = Q
        rw [mul_smul, ← he, inv_smul_smul]
      exact ⟨(c, ⟨_, hv⟩), Subtype.ext (mul_inv_cancel_left _ _)⟩
  have he := Nat.card_eq_of_bijective f hbij
  rw [Nat.card_prod, show Nat.card (↥P) = p from hc, hcN] at he
  exact Nat.mul_left_cancel hp.out.pos he

variable [IsSimpleGroup G]

lemma sylow_faithful (P Q : Sylow p G) (hne : Q ≠ P)
    {g : G} (hg : ∀ R : Sylow p G, g • R = R) : g = 1 := by
  let f := MulAction.toPermHom G (Sylow p G)
  have hk : f.ker = ⊥ := by
    apply f.normal_ker.eq_bot_or_eq_top.resolve_right
    intro he
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq G P Q
    have hmem : u ∈ f.ker := he.symm ▸ Subgroup.mem_top u
    exact hne (hu.symm.trans (Equiv.congr_fun (MonoidHom.mem_ker.mp hmem) P))
  exact (MonoidHom.ker_eq_bot_iff f).mp hk
    (by rw [map_one]; exact Equiv.ext hg)

/-- In degree p+1 the Sylow subgroup at P acts regularly off P.
Consequently no nonidentity element can fix three distinct points. -/
lemma sylow_no_three (P Q : Sylow p G) (hne : Q ≠ P)
    (hc : Nat.card P = p) (ht : Nat.card (Sylow p G) = p+1)
    {g : G} (hng : g ≠ 1) (hgP : g • P = P) (hgQ : g • Q = Q)
    (R : Sylow p G) (hgR : g • R = R) : R = P ∨ R = Q := by
  by_contra! hf
  obtain ⟨a, ha, huniq⟩ := sylow_regular P Q hne hc ht R hf.1
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact hf.2 (ha.symm.trans (one_smul G Q))
  have hconj : g * a.val * g⁻¹ ∈ P :=
    (Subgroup.mem_normalizer_iff.mp (Sylow.smul_eq_iff_mem_normalizer.mp hgP) a.val).mp a.property
  let b : P := ⟨_, hconj⟩
  have he : b = a := by
    apply huniq
    change (g * a.val * g⁻¹) • Q = R
    rw [mul_smul, inv_smul_eq_iff.mpr hgQ.symm, mul_smul, ha, hgR]
  have hcomm : Commute g a.val :=
    mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he : g * a.val * g⁻¹ = a.val)
  apply hng
  refine sylow_faithful P Q hne ?_
  intro S
  by_cases hS : S = P
  · exact hS.symm ▸ hgP
  obtain ⟨c, hc', _⟩ := sylow_regular P Q hne hc ht S hS
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card hc ha1 (g' := c))
  have hcg : Commute g c.val := by
    rw [← hn]
    exact hcomm.zpow_right n
  rw [← hc', ← mul_smul, hcg.eq, mul_smul, hgQ]

/- For each x outside P,Q, take an involution fixing precisely Q,x.
Conjugate by an element of P so it interchanges P,Q. Remembering the
image of Q distinguishes the at most two preimages of each swap. -/
set_option maxHeartbeats 800000 in
lemma involution_bound (P Q : Sylow p G) (hne : Q ≠ P)
    (hc : ∀ A : Sylow p G, Nat.card A = p) (ht : Nat.card (Sylow p G) = p+1)
    {b : ℕ} (hm : Nat.card G = p * (p+1) * b) (hb : 2 ∣ b) :
    p-1 ≤ 2*b := by
  classical
  let X := ({P, Q}ᶜ : Set (Sylow p G))
  let H := MulAction.stabilizer G P ⊓ MulAction.stabilizer G Q
  let T := {g : G | g • P = Q ∧ g • Q = P}
  let F : T → Set (Sylow p G) := fun t => {R | t.val • R = R}
  have hx : Nat.card X = p-1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair hne.symm, ht]
    omega
  have hT : Nat.card T ≤ b := by
    by_cases he : Nonempty T
    · obtain ⟨w⟩ := he
      let f : T → H := fun z => ⟨w.val⁻¹ * z.val, by
        constructor
        · change (w.val⁻¹ * z.val) • P = P
          rw [mul_smul, z.property.1, ← w.property.1, inv_smul_smul]
        · change (w.val⁻¹ * z.val) • Q = Q
          rw [mul_smul, z.property.2, ← w.property.2, inv_smul_smul]⟩
      exact (Nat.card_le_card_of_injective f (fun y z heq =>
        Subtype.ext (mul_left_cancel (congrArg Subtype.val heq)))).trans_eq
          (two_stabilizer_card P Q hne (hc P) ht hm)
    · have := not_nonempty_iff.mp he
      simp
  have hF : ∀ t : T, Nat.card (F t) ≤ 2 := by
    intro t
    rw [Nat.card_coe_set_eq]
    by_cases hs : (F t).Subsingleton
    · exact (Set.ncard_le_one_iff_subsingleton.mpr hs).trans (by decide)
    obtain ⟨A, hA, B, hB, hne'⟩ := Set.not_subsingleton_iff.mp hs
    have ht1 : t.val ≠ 1 := by
      intro he
      exact hne (t.property.1.symm.trans (by rw [he, one_smul]))
    have hsub : F t ⊆ {A, B} := fun R hr =>
      sylow_no_three A B hne'.symm (hc A) ht ht1 hA hB R hr
    exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_pair hne')
  have hex : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g * g = 1 ∧ g • Q = Q ∧ g • x.val = x.val := by
    intro x
    have hne' : x.val ≠ Q := fun he => x.property (Or.inr he)
    have hd := hb.trans (dvd_of_eq (two_stabilizer_card Q x.val hne' (hc Q) ht hm).symm)
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 2 hd
    have h1 : y ≠ 1 := fun he => by rw [he, orderOf_one] at hy; contradiction
    have hy2 : y * y = 1 := by rw [← pow_two, ← hy, pow_orderOf_eq_one]
    exact ⟨y.val, fun he => h1 (Subtype.ext he), congrArg Subtype.val hy2, y.property⟩
  choose g hg hgg hgQ hgX using hex
  have hu : ∀ x : X, ∃ u : P, u.val • (g x • P) = Q := by
    intro x
    have hmoved : g x • P ≠ P := by
      intro h
      rcases sylow_no_three Q x.val (fun he => x.property (Or.inr he)) (hc Q) ht
        (hg x) (hgQ x) (hgX x) P h with h | h
      · exact hne h.symm
      · exact x.property (Or.inl h.symm)
    exact (sylow_regular P _ hmoved (hc P) ht Q hne).exists
  choose u hu using hu
  have hpfix (x : X) : (u x).val • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer (u x).property)
  let w : X → T := fun x => ⟨(u x).val * g x * (u x).val⁻¹, by
    constructor
    · rw [mul_smul, inv_smul_eq_iff.mpr (hpfix x).symm, mul_smul, hu]
    · rw [mul_smul, inv_smul_eq_iff.mpr (hu x).symm, mul_smul, ← mul_smul (g x), hgg,
        one_smul, hpfix]⟩
  let f : X → Σ t : T, ↥(F t) := fun x =>
    ⟨w x, (u x).val • Q, by
      change ((u x).val * g x * (u x).val⁻¹) • ((u x).val • Q) = (u x).val • Q
      rw [mul_smul, inv_smul_smul, mul_smul, hgQ]⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hw : (u x).val * g x * (u x).val⁻¹ = (u y).val * g y * (u y).val⁻¹ :=
      congrArg (fun z => z.1.val) h
    have hv : (u x).val • Q = (u y).val • Q := congrArg (fun z => z.2.val) h
    have hne' : (u y).val • Q ≠ P :=
      fun he => hne (MulAction.injective _ (he.trans (hpfix y).symm))
    have he := (sylow_regular P Q hne (hc P) ht _ hne').unique hv rfl
    rw [he] at hw
    have heg : g x = g y := mul_left_cancel (mul_right_cancel hw)
    have hf : g x • y.val = y.val := heg.symm ▸ hgX y
    have hn : x.val ≠ Q := fun e => x.property (Or.inr e)
    exact Subtype.ext ((sylow_no_three Q x.val hn (hc Q) ht (hg x) (hgQ x) (hgX x)
      y.val hf).resolve_left (fun e => y.property (Or.inr e))).symm
  let := Fintype.ofFinite T
  calc
    p-1 = Nat.card X := hx.symm
    _ ≤ Nat.card (Σ t : T, ↥(F t)) := Nat.card_le_card_of_injective f hinj
    _ = ∑ t : T, Nat.card (F t) := Nat.card_sigma
    _ ≤ ∑ _t : T, 2 := Finset.sum_le_sum (fun t _ => hF t)
    _ = 2 * Nat.card T := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ ≤ 2*b := Nat.mul_le_mul_left _ hT

/-- The small cofactor forces the number of Sylow subgroups to be
exactly p+1. The involution count applies if p is 1 modulo 4. -/
lemma sylow_large_factor (hnc : ∃ a b : G, a * b ≠ b * a)
    {b t : ℕ} (hmod : p % 4 = 1) (hb : b < p) (ht : 60 ≤ t)
    (he : Nat.card G * t = p * (p+1) * b) (hd : p ∣ Nat.card G) : False := by
  let P : Sylow p G := Classical.arbitrary _
  let N := Subgroup.normalizer (P : Set G)
  let d := Nat.card (Sylow p G)
  have hdi : d = N.index := P.card_eq_index_normalizer
  have hd1 : 1 < d := by
    have hne : d ≠ 1 := fun h => (normalizer_bound hnc hd P).1
      (Subgroup.index_eq_one.mp (hdi.symm.trans h))
    have hpos : 0 < d := Nat.card_pos
    omega
  have hmod' : d % p = 1 := (show d % p = 1 % p from card_sylow_modEq_one p G).trans
    (Nat.mod_eq_of_lt hp.out.one_lt)
  have hdlo : p+1 ≤ d := by
    by_contra! h
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with heq | h'
    · rw [heq, Nat.mod_self] at hmod'
      contradiction
    · rw [Nat.mod_eq_of_lt h'] at hmod'
      omega
  have hnd : p ∣ Nat.card N :=
    (P.dvd_card_of_dvd_card hd).trans (Subgroup.card_dvd_of_le Subgroup.le_normalizer)
  obtain ⟨s, hs⟩ := hnd
  have ha : Nat.card G = p * d * s := by
    rw [← N.card_mul_index, hs, hdi]
    ring
  have he' : d * (s * t) = (p+1)*b := by
    apply Nat.mul_left_cancel hp.out.pos
    rw [ha] at he
    convert he using 1 <;> ring
  have hst : s*t < p := by
    by_contra! h
    have hm := Nat.mul_le_mul hdlo h
    rw [he'] at hm
    exact (Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < p+1)).not_ge hm
  have hst' : s*t = b := by
    have hr := congrArg (fun x : ℕ => x % p) he'
    have hr' : (p + 1) % p = 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hp.out.one_lt]
    change d * (s * t) % p = (p+1) * b % p at hr
    rwa [Nat.mul_mod, hmod', Nat.mod_eq_of_lt hst, one_mul, Nat.mod_eq_of_lt hst,
      Nat.mul_mod, hr', Nat.mod_eq_of_lt hb, one_mul, Nat.mod_eq_of_lt hb] at hr
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by
    intro h
    have := Nat.card_pos (α := G)
    rw [ha, h, mul_zero] at this
    omega)
  have hslt : s < p := (Nat.le_mul_of_pos_right s (by omega : 0 < t)).trans_lt hst
  have hd' : d = p+1 := Nat.mul_right_cancel (Nat.mul_pos hs0 (by omega : 0 < t))
    (by rw [he', hst'])
  rw [hd'] at ha
  have hn2 : ¬p*p ∣ Nat.card G := by
    rw [ha, mul_assoc, Nat.mul_dvd_mul_iff_left hp.out.pos]
    intro h
    rcases hp.out.dvd_mul.mp h with h | h
    · exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h)
    · exact hslt.not_ge (Nat.le_of_dvd hs0 h)
  have hc : ∀ A : Sylow p G, Nat.card A = p := fun A => sylow_single A hd hn2
  have hs2 : 2 ∣ s := by
    have h2 : 2 ∣ Nat.card G := by
      rw [ha]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 2 ∣ p+1) _) _
    have h4 := simple_min_square (show Nat.card G ∈ simpleOrders from
      ⟨G, inferInstance, inferInstance, inferInstance, hnc, rfl⟩)
      Nat.prime_two ((Nat.minFac_eq_two_iff _).mpr h2) h2
    rw [ha, ← Nat.modEq_zero_iff_dvd] at h4
    have h4' : p * (p+1) * s % 4 = 0 := h4
    rw [Nat.mul_mod, Nat.mul_mod p, hmod, show (p+1)%4 = 2 by omega, one_mul] at h4'
    omega
  have : Nontrivial (Sylow p G) := Finite.one_lt_card_iff_nontrivial.mp hd1
  obtain ⟨Q, hQ⟩ := exists_ne P
  have hi := involution_bound P Q hQ hc hd' ha hs2
  have := Nat.mul_le_mul_left s ht
  omega

end SylowAction

/-- In particular, this rules out the entire PSL(2,p) series with
p congruent to 1 modulo 4, taking b = (p-1)/2. -/
lemma no_small_cofactor {m : ℕ} (hm : IsProductOfSimpleOrders m)
    (p : ℕ) (hprime : p.Prime) (hmod : p % 4 = 1) (b : ℕ) (hb : b < p) :
    m ≠ p * (p+1) * b := by
  have := Fact.mk hprime
  intro he
  obtain ⟨l, hl, hs, hprod⟩ := hm
  have hd : p ∣ l.prod := by rw [hprod, he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨a, ha, hpa⟩ := (Nat.prime_iff.mp hprime).dvd_prod_iff.mp hd
  have he' := (List.prod_erase ha).trans (hprod.trans he)
  have hlen := List.length_erase_of_mem ha
  obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos (show 0 < (l.erase a).length by omega)
  have hpos : 0 < (l.erase a).prod :=
    (Nat.zero_le _).trans_lt (product_length_bound _ (fun x hx => hs x (List.mem_of_mem_erase hx)))
  have ht := (simple_lower (hs k (List.mem_of_mem_erase hk))).trans
    (Nat.le_of_dvd hpos (List.dvd_prod hk))
  obtain ⟨G, g, f, s, hnc, hG⟩ := hs a ha
  rw [← hG] at hpa
  exact sylow_large_factor hnc hmod hb ht (by rw [hG]; exact he') hpa

open scoped MatrixGroups

/-- Count the determinant-one matrices by taking the kernel of the determinant. -/
lemma sl_card (F : Type) [Field F] [Finite F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
    Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) := by
  classical
  let := Fintype.ofFinite F
  let D : Matrix.GeneralLinearGroup (Fin 2) F →* Fˣ := Matrix.GeneralLinearGroup.det
  let e : Matrix.SpecialLinearGroup (Fin 2) F ≃ D.ker :=
    { toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Matrix.SpecialLinearGroup.coeToGL_det A⟩
      invFun := fun B => ⟨B.val.val, congrArg Units.val (show D B.val = 1 from B.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup D.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective D
    Matrix.GeneralLinearGroup.det_surjective).toEquiv, ← Nat.card_congr e] at h
  rw [Matrix.card_GL_field, Fin.prod_univ_two, ← Nat.card_eq_fintype_card] at h
  change (Nat.card F ^ 2 - Nat.card F ^ 0) * (Nat.card F ^ 2 - Nat.card F ^ 1) = _ at h
  have hu := Nat.card_eq_card_units_add_one F
  apply Nat.mul_left_cancel (Nat.card_pos (α := Fˣ))
  rw [← h, hu, pow_zero, pow_one, Nat.add_sub_cancel]
  generalize Nat.card Fˣ = q
  rw [show (q+1)^2 - 1 = q * (q+2) by exact Nat.sub_eq_of_eq_add (by ring),
      show (q+1)^2 - (q+1) = q * (q+1) by exact Nat.sub_eq_of_eq_add (by ring)]
  ring

lemma center_card (F : Type) [Field F] [Finite F] :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) =
      if 2 ∣ Nat.card F - 1 then 2 else 1 := by
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'
    (R := F) (0 : Fin 2)).toEquiv, Fintype.card_fin, Nat.card_eq_card_units_add_one F,
    Nat.add_sub_cancel]
  split
  · rename_i h
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 h
    have hroot : IsPrimitiveRoot a 2 := ha ▸ IsPrimitiveRoot.orderOf a
    exact hroot.card_rootsOfUnity'
  · rename_i h
    have hdiv := (rootsOfUnity 2 F).card_subgroup_dvd_card
    have hlo := Nat.card_pos (α := rootsOfUnity 2 F)
    have hhi := card_rootsOfUnity F 2
    by_contra hne
    have he : Nat.card (rootsOfUnity 2 F) = 2 := by omega
    exact h (he ▸ hdiv)

lemma psl_card (F : Type) [Field F] [Finite F] :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) /
        (if 2 ∣ Nat.card F - 1 then 2 else 1) := by
  rw [← sl_card F, ← center_card F]
  exact (Nat.div_eq_of_eq_mul_left Nat.card_pos
    (Subgroup.card_eq_card_quotient_mul_card_subgroup _)).symm

/-- Simple groups of composite order are noncommutative. -/
lemma simple_of_composite (G : Type) [g : Group G] [Finite G] [IsSimpleGroup G]
    {m : ℕ} (hc : Nat.card G = m) (hm : ¬m.Prime) : m ∈ simpleOrders := by
  refine ⟨G, g, inferInstance, inferInstance, ?_, hc⟩
  by_contra! h
  let : CommGroup G := { g with mul_comm := h }
  exact hm (hc ▸ IsSimpleGroup.prime_card (α := G))

lemma psl_order (q : ℕ) (hq : IsPrimePow q) (h4 : 4 ≤ q) :
    q * (q - 1) * (q + 1) / (if 2 ∣ q - 1 then 2 else 1) ∈ simpleOrders := by
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff q).mp hq
  have := Fact.mk hp
  let F := GaloisField p k
  have hc : Nat.card F = q := (GaloisField.card p k hk.ne').trans he
  have hs : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (hc.symm ▸ h4)
  apply simple_of_composite (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
  · rw [psl_card F, hc]
  · split
    · rename_i h
      obtain ⟨a, ha⟩ := h
      rw [ha, show q * (2 * a) * (q + 1) = (q * a * (q + 1)) * 2 by ring,
        Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hqa : 1 < q * a := by
        have := Nat.mul_le_mul h4 (show 1 ≤ a by omega)
        omega
      exact Nat.not_prime_mul (by omega) (by omega)
    · rw [Nat.div_one]
      have hqa : 1 < q * (q - 1) := by
        have h := Nat.mul_le_mul h4 (show 3 ≤ q-1 by omega)
        omega
      exact Nat.not_prime_mul (by omega) (by omega)

lemma alt_order (n : ℕ) (hn : 5 ≤ n) : n.factorial / 2 ∈ simpleOrders := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have := alternatingGroup.isSimpleGroup (α := Fin n) (by rw [Nat.card_fin]; exact hn)
  apply simple_of_composite (alternatingGroup (Fin n))
  · rw [nat_card_alternatingGroup, Nat.card_fin]
  · have h : 120 ∣ n.factorial := Nat.factorial_dvd_factorial hn
    obtain ⟨r, hr⟩ := h
    have hrp := Nat.factorial_pos n
    rw [hr, show 120 * r / 2 = 2 * (30 * r) by omega]
    exact Nat.not_prime_mul (by decide) (by omega)

/-- The last three factors of (q+1)! make one projective simple
group order when q is a power of two. -/
lemma alt_even_neighbor (q : ℕ) (hq : IsPrimePow q) (he : 2 ∣ q) (h7 : 7 ≤ q) :
    IsProductOfSimpleOrders ((q + 1).factorial / 2) := by
  have hp := psl_order q hq (by omega)
  rw [if_neg (by omega : ¬2 ∣ q-1), Nat.div_one] at hp
  have ha := alt_order (q-2) (by omega)
  refine ⟨[q * (q-1) * (q+1), (q-2).factorial / 2], by simp, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · obtain ⟨r, hr⟩ := Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ q-2 by omega)
    have hf : (q+1).factorial = (q+1) * (q * ((q-1) * (q-2).factorial)) := by
      rw [Nat.factorial_succ]
      nth_rw 2 [show q = (q-1)+1 by omega]
      rw [Nat.factorial_succ]
      have h' : (q-1).factorial = (q-1) * (q-2).factorial := by
        have h := Nat.factorial_succ (q-2)
        rwa [show q-2+1 = q-1 by omega] at h
      rw [h', show q-1+1 = q by omega]
    rw [hf, hr, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    apply Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0)
    ring

/-- A pair of lists records field sizes for PSL and degrees for
alternating factors. The two maps compute the associated orders. -/
lemma from_families (qs ns : List ℕ) {m : ℕ}
    (hq : ∀ q ∈ qs, IsPrimePow q ∧ 4 ≤ q)
    (hn : ∀ n ∈ ns, 5 ≤ n)
    (hl : 2 ≤ qs.length + ns.length)
    (he : (qs.map fun q => q * (q - 1) * (q + 1) / (if 2 ∣ q - 1 then 2 else 1)).prod *
      (ns.map fun n => n.factorial / 2).prod = m) : IsProductOfSimpleOrders m := by
  refine ⟨(qs.map fun q => q * (q - 1) * (q + 1) / (if 2 ∣ q - 1 then 2 else 1)) ++
      (ns.map fun n => n.factorial / 2), by simpa, ?_, by rw [List.prod_append, he]⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
    exact psl_order q (hq q hq').1 (hq q hq').2
  · obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hx
    exact alt_order n (hn n hn')

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
lemma alt_9_35 (n : ℕ) (hlo : 9 ≤ n) (hhi : n ≤ 35) (hne : n ∉ [12, 13, 21, 23, 31, 35]) :
    IsProductOfSimpleOrders (n.factorial / 2) := by
  interval_cases n
  · exact from_families [8] [6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [8] [5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [11, 8] [5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact (hne (by decide)).elim
  · exact (hne (by decide)).elim
  · exact from_families [13, 11, 7] [6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [13, 11] [7, 6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [64, 11, 7] [6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [16] [14] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [17, 25, 11, 8, 8] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [19, 17, 13, 11, 7] [5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [19, 16, 64, 11, 8] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact (hne (by decide)).elim
  · exact from_families [19, 16, 13, 11, 11, 8, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact (hne (by decide)).elim
  · exact from_families [23, 19, 16, 13, 7] [11] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [23, 19, 17, 25, 11, 49, 8] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [23, 19, 169, 11, 7, 7] [5, 5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [23, 19, 169, 11] [9, 7, 6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [23, 19, 169, 7] [11, 7, 6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [29, 23, 19, 169, 8] [12, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [29, 23, 19, 169] [12, 7, 6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact (hne (by decide)).elim
  · exact from_families [32, 29, 23, 19, 169, 7] [10, 6, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [32] [30] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [32, 289, 23, 19, 25, 13, 11, 8] [7, 7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact (hne (by decide)).elim

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
lemma alt_36_64 (n : ℕ) (hlo : 36 ≤ n) (hhi : n ≤ 64) :
    IsProductOfSimpleOrders (n.factorial / 2) := by
  interval_cases n
  · exact from_families [32, 289, 23, 19, 27, 49] [15, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [37, 125, 289, 23, 13, 11, 8] [16] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [37, 32, 289, 23, 19, 27, 25, 11, 49, 7] [7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [37, 32, 29, 23, 19, 169, 17, 27, 11, 49] [6, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [37, 32, 289, 23, 19, 64, 27, 25, 11, 49] [7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [81, 37, 32, 29, 23, 19, 169, 17, 25, 11, 49, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [81, 37, 32, 29, 23, 19, 169, 16, 13, 49] [11] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [343, 81, 37, 32, 29, 23, 169, 16, 25] [11, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [343, 1024, 37, 289, 23, 27, 25, 11] [15] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [343, 81, 1331, 31, 29, 23, 17, 17, 25, 25, 13] [6, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [343, 81, 37, 32, 289, 23, 23, 27, 25, 25, 11, 49] [5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [47, 343, 81, 1331, 31, 289, 23, 27, 25, 25, 7] [5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [47, 343, 1024, 37, 289, 23, 27, 27, 25, 11, 11] [7, 5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [47, 343, 81, 1331, 31, 289, 23, 64, 25, 13] [7, 7, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [47, 343, 81, 1331, 125, 289, 23, 64, 64, 25] [8, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [47, 343, 81, 1331, 125, 289, 23, 16, 64, 25, 13, 7] [6, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [47, 343, 81, 1331, 125, 289, 23, 17, 64, 64, 25, 25, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [53, 47, 343, 81, 1331, 31, 289, 23, 169, 25, 49] [8, 5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [53, 47, 343, 81, 1331, 125, 289, 23, 16, 64, 64, 25, 8] [5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [53, 47, 343, 81, 1331, 125, 289, 23, 16, 64, 64, 25, 11] [7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [53, 47, 343, 81, 1331, 125, 289, 23, 16, 64, 25, 25, 11, 7, 7, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [53, 47, 343, 81, 1331, 125, 29, 23, 19, 16, 16, 16, 64, 64, 13, 11] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [53, 47, 343, 1024, 1331, 289, 29, 23, 19, 169, 27, 49] [6, 6, 6, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [59, 53, 47, 343, 1024, 1331, 289, 23, 19, 169, 27, 49] [7, 6, 6, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [] [59, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [243, 59, 53, 47, 343, 41, 37, 32, 289, 23, 19, 16, 25, 25, 13, 11, 49, 49] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [243, 59, 53, 47, 343, 41, 961, 29, 23, 19, 19, 169, 16, 16, 11, 11, 49] [8] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [243, 59, 53, 47, 343, 1024, 37, 125, 289, 23, 19, 169, 13, 11, 49, 7] [7, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [243, 59, 53, 47, 343, 1024, 37, 125, 29, 23, 19, 169, 16, 16, 25, 11, 7, 7, 7, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
lemma alt_65_100 (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 100) :
    IsProductOfSimpleOrders (n.factorial / 2) := by
  interval_cases n
  · exact from_families [64] [62] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [243, 59, 53, 47, 343, 1024, 37, 125, 289, 23, 19, 169, 64, 64, 11, 11, 49, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [67, 243, 59, 53, 47, 343, 1024, 37, 125, 29, 23, 19, 169, 16, 25, 25, 11, 7, 7, 7, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [67, 243, 59, 53, 47, 343, 1024, 37, 32, 289, 23, 19, 169, 25, 25, 49, 49, 8] [7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [67, 243, 59, 529, 47, 343, 1024, 37, 125, 289, 25, 13, 13, 13] [20, 7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [67, 243, 59, 529, 47, 343, 1024, 37, 125, 289, 25, 13, 13, 13, 49] [19, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [71, 67, 243, 59, 529, 47, 343, 1024, 37, 125, 289, 19, 169, 64, 25, 13, 11, 7, 7] [7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [71, 67, 243, 59, 529, 47, 343, 1024, 37, 125, 289, 64, 25, 13, 13] [21] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [729, 71, 67, 243, 59, 529, 47, 343, 1024, 37, 32, 29, 19, 169, 16, 16, 25, 13, 49, 7] [5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [729, 71, 67, 121, 59, 529, 47, 343, 1024, 37, 37, 125, 289, 169, 13] [16, 8] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [729, 71, 67, 243, 59, 529, 47, 43, 1024, 37, 37, 31, 29, 19, 169, 169, 16, 49, 49, 7] [5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [729, 71, 67, 121, 59, 529, 47, 343, 1024, 37, 37, 125, 289, 19, 169, 64, 25, 11, 7, 7, 7] [5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [729, 71, 67, 121, 59, 529, 47, 343, 1024, 37, 37, 125, 29, 19, 169, 16, 16, 13, 13, 11, 11, 7] [8] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [729, 71, 67, 121, 59, 529, 47, 343, 1024, 37, 37, 125, 289, 19, 169, 25, 13, 13, 11, 11, 7, 7] [8] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [79, 729, 71, 67, 121, 59, 529, 47, 343, 1024, 37, 37, 125, 29, 169, 16, 13] [22] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [79, 729, 71, 67, 121, 59, 529, 47, 343, 1024, 37, 37, 125, 29, 19, 169, 16, 16, 64, 13, 11, 11, 7, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [79, 729, 71, 67, 243, 59, 529, 47, 343, 1024, 37, 37, 32, 289, 19, 169, 25, 49, 49] [15] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [79, 729, 71, 67, 243, 59, 529, 47, 343, 1024, 41, 37, 37, 32, 29, 19, 169, 169, 16, 49] [11, 5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [83, 79, 729, 71, 67, 243, 59, 529, 47, 343, 1024, 37, 37, 32, 289, 19, 169, 25, 13, 11, 49, 49] [6, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [83, 79, 729, 71, 67, 243, 59, 529, 47, 343, 1024, 37, 37, 32, 289, 19, 169, 25, 25, 11, 49, 49, 8, 8] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [83, 79, 729, 71, 67, 243, 59, 529, 47, 343, 1024, 37, 37, 32, 289, 19, 169, 169, 11, 49, 49] [7, 5, 5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [83, 79, 729, 71, 67, 243, 59, 529, 47, 1849, 41, 37, 32, 32, 289, 19, 19, 19, 169, 169, 49, 49] [8, 8] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [83, 79, 729, 71, 67, 243, 59, 529, 47, 1849, 1024, 37, 32, 289, 29, 19, 19, 19, 169, 169, 49, 7, 7] [7, 7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [83, 79, 729, 71, 67, 243, 59, 529, 47, 343, 343, 1024, 1331, 37, 31, 289, 289, 64, 25, 25, 25, 7] [7, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [89, 83, 79, 729, 71, 67, 243, 59, 529, 47, 343, 343, 1024, 37, 37, 32, 29, 29, 169, 16, 16, 16, 25, 25, 11] [7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [89, 83, 79, 729, 71, 67, 243, 59, 529, 47, 1849, 41, 37, 32, 32, 29, 29, 19, 19, 19, 169, 16, 16, 16, 13, 13, 49, 7] [5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [89, 83, 79, 729, 71, 67, 243, 59, 529, 47, 1849, 41, 37, 32, 32, 289, 29, 19, 19, 19, 169, 16, 64, 13, 13, 49, 49] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [89, 83, 12167, 729, 71, 67, 121, 59, 53, 47, 1849, 1024, 37, 32, 289, 289, 19, 19, 19, 25, 13, 13, 49, 49, 7, 7] [7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [89, 83, 12167, 729, 71, 67, 121, 59, 53, 47, 1849, 1024, 961, 289, 289, 19, 19, 19, 19, 27, 13, 11, 49, 49, 7, 7, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [89, 83, 12167, 729, 71, 67, 121, 59, 53, 2209, 1849, 1024, 37, 125, 32, 289, 29, 19, 19, 19, 169, 7, 7, 7, 7, 7, 7] [5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [89, 83, 12167, 729, 71, 67, 121, 59, 53, 2209, 1849, 1024, 37, 125, 32, 29, 29, 19, 19, 19, 19, 169, 16, 16, 7, 7, 7, 7, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [89, 83, 12167, 729, 71, 67, 121, 59, 53, 2209, 1849, 1024, 37, 32, 31, 289, 29, 19, 19, 19, 19, 169, 49, 7, 7, 7] [8, 7] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [97, 89, 83, 12167, 729, 71, 67, 121, 59, 53, 2209, 1849, 1024, 961, 289, 29, 19, 19, 19, 19, 19, 17, 13, 11, 49, 7, 7] [8] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [97, 89, 83, 12167, 729, 71, 67, 121, 59, 53, 2209, 1849, 41, 37, 32, 32, 31, 289, 29, 19, 19, 19, 19, 16, 64, 13, 49, 49, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [97, 89, 83, 12167, 729, 71, 67, 243, 59, 53, 2209, 1849, 1024, 37, 32, 32, 29, 29, 19, 19, 19, 19, 169, 16, 16, 49, 49, 7, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact from_families [97, 89, 83, 12167, 729, 71, 67, 121, 59, 53, 2209, 1849, 1024, 961, 289, 29, 19, 19, 19, 19, 19, 17, 13, 11, 11, 49, 49, 8, 7, 7] [] (by decide +kernel) (by decide) (by decide) (by decide +kernel)

lemma sporadic_1 : IsProductOfSimpleOrders 604800 := by
  exact from_families [7] [5, 5] (by decide +kernel) (by decide) (by decide) (by decide +kernel)

lemma sporadic_4 : IsProductOfSimpleOrders 90745943887872000 := by
  exact from_families [31, 19, 27] [9] (by decide +kernel) (by decide) (by decide) (by decide +kernel)

lemma sporadic_6 : IsProductOfSimpleOrders 4157776806543360000 := by
  exact from_families [23, 64] [8, 6, 6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)

lemma sporadic_8 : IsProductOfSimpleOrders 808017424794512875886459904961710757005754368000000000 := by
  exact from_families [71, 59, 47, 1024, 27, 13, 7] [20, 6] (by decide +kernel) (by decide) (by decide) (by decide +kernel)

open Equiv Subgroup

lemma word_mem {X : Type} {d : ℕ} (s : Fin d → Perm X) (w : List (Fin d)) :
    (w.map s).prod ∈ closure (Set.range s) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact subset_closure ⟨i, rfl⟩

/-- A single stabilizer-chain step. Words w express the next generators,
u are coset representatives, and r certifies each Schreier relation. -/
lemma chain_step {m d e k : ℕ} (s : Fin d → Perm (Fin m)) (t : Fin e → Perm (Fin m))
    (a : Fin m) (w : Fin e → List (Fin d)) (u : Fin k → List (Fin d))
    (r : Fin d → Fin k → Fin k × List (Fin e))
    (ht : ∀ i x, t i x = ((w i).map s).prod x) (hfix : ∀ i, t i a = a)
    (hf : ∀ i j, ((u i).map s).prod a = ((u j).map s).prod a → i = j)
    (hu : ∃ i, u i = [])
    (hr : ∀ i j x, s i (((u j).map s).prod x) =
      ((u (r i j).1).map s).prod (((r i j).2.map t).prod x)) :
    Nat.card (closure (Set.range s)) = k * Nat.card (closure (Set.range t)) ∧
    (∀ g ∈ closure (Set.range s), g a = a ↔ g ∈ closure (Set.range t)) := by
  let G := closure (Set.range s)
  let H := closure (Set.range t)
  let v (i : Fin k) := ((u i).map s).prod
  have hsub : H ≤ G := by
    refine (closure_le G).mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [show t i = ((w i).map s).prod from Equiv.ext (ht i)]
    exact word_mem s _
  have hstab : H ≤ MulAction.stabilizer (Perm (Fin m)) a := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hfix i
  have hdecomp : ∀ g ∈ G, ∃ i, ∃ h ∈ H, g = v i * h := by
    intro g hg
    change g ∈ (closure (Set.range s)).toSubmonoid at hg
    rw [Subgroup.closure_toSubmonoid_of_finite] at hg
    induction hg using Submonoid.closure_induction_left with
    | one =>
      obtain ⟨i, hi⟩ := hu
      exact ⟨i, 1, H.one_mem, by simp [v, hi]⟩
    | mul_left x hx y _ ih =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, h, hh, rfl⟩ := ih
      have hre : s i * v j = v (r i j).1 * ((r i j).2.map t).prod := Equiv.ext (hr i j)
      refine ⟨(r i j).1, _, H.mul_mem (word_mem t (r i j).2) hh, ?_⟩
      rw [← mul_assoc, hre, mul_assoc]
  let f : Fin k × H → G := fun z => ⟨v z.1 * z.2.val, G.mul_mem (word_mem s _) (hsub z.2.property)⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨i, g⟩ ⟨j, h⟩ he
      have hmul : v i * g.val = v j * h.val := congrArg Subtype.val he
      have hpt := DFunLike.congr_fun hmul a
      rw [Perm.mul_apply, Perm.mul_apply, show g.val a = a from hstab g.property,
        show h.val a = a from hstab h.property] at hpt
      have hij := hf i j hpt
      subst j
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
    · rintro ⟨g, hg⟩
      obtain ⟨i, h, hh, he⟩ := hdecomp g hg
      exact ⟨⟨i, ⟨h, hh⟩⟩, Subtype.ext he.symm⟩
  refine ⟨?_, ?_⟩
  · simpa only [Nat.card_prod, Nat.card_fin] using (Nat.card_eq_of_bijective f hbij).symm
  · intro g hg
    refine ⟨?_, fun h => hstab h⟩
    intro ha
    obtain ⟨i, h, hh, rfl⟩ := hdecomp g hg
    obtain ⟨j, hj⟩ := hu
    have hv : v j = 1 := by simp [v, hj]
    rw [Perm.mul_apply, show h a = a from hstab hh] at ha
    have hij := hf i j (show v i a = v j a by rw [ha, hv]; rfl)
    rw [hij, hv, one_mul]
    exact hh

/- The first two generators of the point stabilizer are obtained from
the degree eleven generating pair described at
https://en.wikipedia.org/wiki/Mathieu_group_M11 . All permutations,
orders, and simplicity claims are checked below. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma mathieu_data :
    ∃ (s : Fin 2 → Perm (Fin 12)) (t : Fin 3 → Perm (Fin 12)),
      Nat.card (closure (Set.range s)) = 7920 ∧ Nat.card (closure (Set.range t)) = 95040 ∧
      (∀ i x, (s i ^ 11) x = x) ∧ (∀ i x, (t i ^ 11) x = x) ∧
      (∀ i, s i 11 = 11) ∧ (∀ x : Fin 12, x ≠ 11 → ∃ j : Fin 11, (s 0 ^ j.val) 0 = x) ∧
      (∃ K : Subgroup (Perm (Fin 12)), K ≤ closure (Set.range s) ∧ Nat.card K = 720 ∧
        ∀ g ∈ K, g 0 = 0) ∧
      closure (Set.range s) ≤ closure (Set.range t) ∧
      (∀ g ∈ closure (Set.range t), g 11 = 11 ↔ g ∈ closure (Set.range s)) := by
  let s0 : Fin 3 → Perm (Fin 12) :=
    ![⟨![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11], ![10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![1, 2, 7, 10, 6, 4, 0, 3, 9, 5, 8, 11], ![6, 0, 1, 7, 5, 9, 4, 2, 10, 8, 3, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![11, 8, 4, 3, 9, 7, 5, 10, 6, 0, 2, 1], ![9, 11, 10, 3, 2, 6, 8, 5, 1, 4, 7, 0],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s1 : Fin 2 → Perm (Fin 12) :=
    ![⟨![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11], ![10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![1, 2, 7, 10, 6, 4, 0, 3, 9, 5, 8, 11], ![6, 0, 1, 7, 5, 9, 4, 2, 10, 8, 3, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s2 : Fin 2 → Perm (Fin 12) :=
    ![⟨![0, 7, 5, 1, 4, 10, 6, 9, 2, 3, 8, 11], ![0, 3, 8, 9, 4, 2, 6, 1, 10, 7, 5, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 10, 2, 4, 5, 3, 7, 9, 1, 6, 8, 11], ![0, 8, 2, 5, 3, 4, 9, 6, 10, 7, 1, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s3 : Fin 2 → Perm (Fin 12) :=
    ![⟨![0, 1, 3, 5, 8, 10, 6, 4, 9, 7, 2, 11], ![0, 1, 10, 2, 7, 3, 6, 9, 4, 8, 5, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 7, 2, 8, 5, 3, 6, 10, 4, 9, 11], ![0, 1, 3, 6, 9, 5, 7, 2, 4, 10, 8, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s4 : Fin 2 → Perm (Fin 12) :=
    ![⟨![0, 1, 2, 5, 10, 9, 3, 8, 4, 6, 7, 11], ![0, 1, 2, 6, 8, 3, 9, 10, 7, 5, 4, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 2, 4, 9, 8, 10, 3, 6, 7, 5, 11], ![0, 1, 2, 7, 3, 10, 8, 9, 5, 4, 6, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s5 : Fin 0 → Perm (Fin 12) :=
    ![]
  -- Index 8, base point 3.
  let w4 : Fin 0 → List (Fin 2) := ![]
  let u4 : Fin 8 → List (Fin 2) := ![[], [0], [1], [0, 0], [1, 0], [0, 1], [0, 0, 0], [1, 0, 0]]
  let r4 : Fin 2 → Fin 8 → Fin 8 × List (Fin 0) :=
    ![![(1, []), (3, []), (5, []), (6, []), (2, []), (7, []), (0, []), (4, [])],
      ![(2, []), (4, []), (3, []), (7, []), (6, []), (1, []), (5, []), (0, [])]]
  have h4 := chain_step s4 s5 3 w4 u4 r4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 9, base point 2.
  let w3 : Fin 2 → List (Fin 2) := ![[1, 0], [0, 0, 1, 0, 0]]
  let u3 : Fin 9 → List (Fin 2) := ![[], [0], [1], [0, 0], [0, 1], [1, 1], [0, 0, 0], [0, 0, 1], [1, 0, 0, 0]]
  let r3 : Fin 2 → Fin 9 → Fin 9 × List (Fin 2) :=
    ![![(1, []), (3, []), (4, []), (6, []), (7, []), (5, [0, 1]), (0, []), (8, [0, 0]), (2, [0, 0])],
      ![(2, []), (0, [0]), (5, []), (3, [1]), (7, [0]), (1, [0, 0, 0]), (8, []), (6, [0, 1]), (4, [1, 0, 0])]]
  have h3 := chain_step s3 s4 2 w3 u3 r3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 10, base point 1.
  let w2 : Fin 2 → List (Fin 2) := ![[1, 0, 1], [0, 0, 1, 0]]
  let u2 : Fin 10 → List (Fin 2) := ![[], [0], [1], [0, 0], [0, 1], [0, 0, 0], [1, 0, 0], [0, 0, 1], [1, 0, 0, 0], [0, 0, 0, 1]]
  let r2 : Fin 2 → Fin 10 → Fin 10 × List (Fin 2) :=
    ![![(1, []), (3, []), (4, []), (5, []), (7, []), (0, []), (6, [0, 1, 1, 0, 0]), (9, []), (8, [1, 0, 1, 0, 1, 0, 0]), (2, [])],
      ![(2, []), (3, [1]), (4, [0, 0, 0]), (6, []), (0, [0]), (8, []), (1, [1, 1, 1]), (7, [0, 1, 1, 0]), (9, [0, 1, 0, 0]), (5, [0, 1, 1, 0, 0, 1])]]
  have h2 := chain_step s2 s3 1 w2 u2 r2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 11, base point 0.
  let w1 : Fin 2 → List (Fin 2) := ![[0, 1, 0, 0, 0], [0, 1, 0, 1, 0]]
  let u1 : Fin 11 → List (Fin 2) := ![[], [0], [0, 0], [0, 0, 0], [1, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0]]
  let r1 : Fin 2 → Fin 11 → Fin 11 × List (Fin 2) :=
    ![![(1, []), (2, []), (3, []), (5, []), (7, []), (8, []), (0, [0]), (10, []), (9, [0, 0, 1, 1, 0, 0, 1, 0, 1, 1]), (4, [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0]), (6, [1, 0, 1, 0, 1, 0, 0, 1, 0])],
      ![(1, [0, 0, 1, 0, 0, 1, 0, 0, 0, 1]), (2, [0, 0, 0, 1]), (4, []), (6, []), (3, [1, 1, 0, 1, 1, 0, 0, 1, 1, 0]), (9, []), (7, [0, 0, 1, 1, 0, 0, 1, 1, 0]), (10, [1, 0, 1, 0, 1, 0, 1, 0, 1, 1]), (5, [0, 0, 1, 0, 1, 0, 0, 1]), (0, [0, 1, 0, 1, 0, 1, 0, 0]), (8, [1, 0, 1, 0, 1, 0, 0, 0])]]
  have h1 := chain_step s1 s2 0 w1 u1 r1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 12, base point 11.
  let w0 : Fin 2 → List (Fin 3) := ![[0], [1]]
  let u0 : Fin 12 → List (Fin 3) := ![[], [2], [0, 2], [2, 2], [0, 0, 2], [1, 0, 2], [2, 0, 2], [0, 2, 2], [2, 2, 2], [1, 0, 0, 2], [0, 2, 0, 2], [2, 0, 2, 2]]
  let r0 : Fin 3 → Fin 12 → Fin 12 × List (Fin 2) :=
    ![![(0, [0]), (2, []), (4, []), (7, []), (6, [1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]), (3, [0, 0, 1, 0, 0]), (10, []), (9, [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0]), (5, [1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0]), (11, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]), (8, [0, 1, 0, 1, 1, 0, 1, 1, 0, 0]), (1, [1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1])],
      ![(0, [1]), (2, [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1]), (5, []), (7, [1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1]), (9, []), (4, [0, 1, 0, 1, 0]), (8, [1, 0, 0, 0, 1, 0, 0, 1, 1]), (10, [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0]), (11, [1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0]), (3, [0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0]), (6, [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0])],
      ![(1, []), (3, []), (6, []), (8, []), (4, [1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0]), (9, [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0]), (7, [1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0]), (11, []), (10, [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0]), (2, [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0]), (5, [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]), (0, [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1])]]
  have h0 := chain_step s0 s1 11 w0 u0 r0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have h5 : Nat.card (closure (Set.range s5)) = 1 := by
    rw [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.card_bot]
  have h720 : Nat.card (closure (Set.range s2)) = 720 := by
    rw [h2.1, h3.1, h4.1, h5]
  have h7920 : Nat.card (closure (Set.range s1)) = 7920 := by rw [h1.1, h720]
  have h95040 : Nat.card (closure (Set.range s0)) = 95040 := by rw [h0.1, h7920]
  refine ⟨s1, s0, h7920, h95040, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨closure (Set.range s2), ?_, h720, ?_⟩, ?_, h0.2⟩
  · refine (closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    have hw : ∀ i x, s2 i x = ((w1 i).map s1).prod x := by decide +kernel
    rw [show s2 i = ((w1 i).map s1).prod from Equiv.ext (hw i)]
    exact word_mem s1 _
  · intro g hg
    have hle : closure (Set.range s2) ≤ MulAction.stabilizer (Perm (Fin 12)) (0 : Fin 12) := by
      refine (closure_le _).mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (show ∀ i, s2 i 0 = 0 by decide +kernel) i
    exact hle hg
  · refine (closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    exact ⟨i.castSucc, by fin_cases i <;> rfl⟩


/-- If a proper normal subgroup fails to contain some generator of
order p, its index is a multiple of p. -/
lemma prime_index {m d p : ℕ} (s : Fin d → Perm (Fin m))
    (hp : p.Prime) (hs : ∀ i x, (s i ^ p) x = x)
    (N : Subgroup (closure (Set.range s))) [N.Normal] (hne : N ≠ ⊤) :
    p ∣ N.index := by
  let G := closure (Set.range s)
  by_contra hnd
  have hsub : G ≤ N.map G.subtype := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    let g : G := ⟨s i, Subgroup.subset_closure ⟨i, rfl⟩⟩
    have hgp : g ^ p = 1 := by exact Subtype.ext (Equiv.ext (hs i))
    have hp' : orderOf (QuotientGroup.mk' N g) ∣ p :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hgp, map_one])
    have hi : orderOf (QuotientGroup.mk' N g) ∣ N.index :=
      orderOf_dvd_natCard (QuotientGroup.mk' N g)
    have h1 := Nat.eq_one_of_dvd_coprimes (hp.coprime_iff_not_dvd.mpr hnd) hp' hi
    exact ⟨g, (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp h1), rfl⟩
  apply hne
  refine top_unique ?_
  intro g _
  obtain ⟨a, ha, he⟩ := hsub g.property
  exact (show a = g from Subtype.ext he) ▸ ha

/-- For generators of prime order p, a faithful orbit of size p with
point stabilizer of order prime to p forces simplicity. -/
lemma prime_degree_simple {m d p k : ℕ} (s : Fin d → Perm (Fin m)) (a : Fin m)
    (hp : p.Prime) (hk : ¬p ∣ k)
    (hcard : Nat.card (closure (Set.range s)) = k * p)
    (hpow : ∀ i x, (s i ^ p) x = x)
    (horb : ∀ x : Fin m, (∃ g ∈ closure (Set.range s), g a = x) ∨ (∀ i, s i x = x))
    (hK : ∃ K : Subgroup (Perm (Fin m)), K ≤ closure (Set.range s) ∧ Nat.card K = k ∧
      ∀ g ∈ K, g a = a) : IsSimpleGroup (closure (Set.range s)) := by
  let G := closure (Set.range s)
  obtain ⟨K, hKG, hc, hk0⟩ := hK
  let H := K.subgroupOf G
  have hH : Nat.card H = k := (Nat.card_congr (subgroupOfEquivOfLe hKG).toEquiv).trans hc
  have hkpos : 0 < k := hH ▸ Nat.card_pos (α := H)
  have hidx : H.index = p := by
    have hm := H.card_mul_index
    rw [hH, hcard] at hm
    exact Nat.mul_left_cancel hkpos hm
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hcard]; exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hkpos))
  refine IsSimpleGroup.mk ?_
  intro N hN
  by_cases hn : N = ⊤
  · exact Or.inr hn
  left
  have hdiv := prime_index s hp hpow N hn
  have hm := Subgroup.relIndex_mul_index (show N ≤ H ⊔ N from le_sup_right)
  rw [Subgroup.relIndex_sup_right] at hm
  have hd : p ∣ (H ⊔ N).index := by
    rw [← hm] at hdiv
    refine (hp.dvd_mul.mp hdiv).resolve_left ?_
    intro h
    exact hk (hH ▸ h.trans (N.relIndex_dvd_card H))
  have hNH : N ≤ H := by
    have hle : H ≤ H ⊔ N := le_sup_left
    have hi : (H ⊔ N).index = p :=
      Nat.dvd_antisymm ((Subgroup.index_dvd_of_le hle).trans (dvd_of_eq hidx)) hd
    have hmul := Subgroup.relIndex_mul_index hle
    rw [hi, hidx] at hmul
    have h1 : H.relIndex (H ⊔ N) = 1 := Nat.mul_right_cancel hp.pos (hmul.trans (one_mul p).symm)
    exact le_trans le_sup_right (Subgroup.relIndex_eq_one.mp h1)
  apply N.eq_bot_iff_forall.mpr
  intro g hg
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rcases horb x with ⟨y, hy, rfl⟩ | hfix
  · let b : G := ⟨y, hy⟩
    have hf := hk0 _ (hNH (hN.conj_mem g hg b⁻¹))
    change (b.val⁻¹ * g.val * (b.val⁻¹)⁻¹) a = a at hf
    rw [inv_inv, Perm.mul_apply, Perm.mul_apply] at hf
    have he := congrArg b.val hf
    rw [Perm.inv_def, Equiv.apply_symm_apply] at he
    exact he
  · have hst : G ≤ MulAction.stabilizer (Perm (Fin m)) x := by
      refine (closure_le _).mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hfix i
    exact hst g.property

lemma m11_simple (s : Fin 2 → Perm (Fin 12))
    (hcard : Nat.card (closure (Set.range s)) = 7920)
    (hpow : ∀ i x, (s i ^ 11) x = x) (hfix : ∀ i, s i 11 = 11)
    (horb : ∀ x : Fin 12, x ≠ 11 → ∃ j : Fin 11, (s 0 ^ j.val) 0 = x)
    (hK : ∃ K : Subgroup (Perm (Fin 12)), K ≤ closure (Set.range s) ∧ Nat.card K = 720 ∧
      ∀ g ∈ K, g 0 = 0) : IsSimpleGroup (closure (Set.range s)) := by
  refine prime_degree_simple s 0 (p := 11) (k := 720) (by decide) (by decide) hcard hpow ?_ hK
  intro x
  by_cases hx : x = 11
  · exact Or.inr (hx.symm ▸ hfix)
  obtain ⟨j, hj⟩ := horb x hx
  exact Or.inl ⟨_, Subgroup.pow_mem (closure (Set.range s)) (Subgroup.subset_closure ⟨0, rfl⟩) j.val, hj⟩

/-- The point stabilizer is simple and transitive on the other eleven
points. A proper nontrivial normal subgroup would have to act regularly,
with all its nonidentity elements conjugate. This is impossible at order
twelve by Cauchy's theorem. -/
lemma m12_simple (s : Fin 2 → Perm (Fin 12)) (t : Fin 3 → Perm (Fin 12))
    (hs : IsSimpleGroup (closure (Set.range s)))
    (hs_card : Nat.card (closure (Set.range s)) = 7920)
    (ht_card : Nat.card (closure (Set.range t)) = 95040)
    (hpow : ∀ i x, (t i ^ 11) x = x)
    (horb : ∀ x : Fin 12, x ≠ 11 → ∃ j : Fin 11, (s 0 ^ j.val) 0 = x)
    (hsub : closure (Set.range s) ≤ closure (Set.range t))
    (hstab : ∀ g ∈ closure (Set.range t), g 11 = 11 ↔ g ∈ closure (Set.range s)) :
    IsSimpleGroup (closure (Set.range t)) := by
  let G := closure (Set.range t)
  let A := closure (Set.range s)
  let H := A.subgroupOf G
  have hH : IsSimpleGroup H := (subgroupOfEquivOfLe hsub).isSimpleGroup
  have hcard : Nat.card H = 7920 :=
    (Nat.card_congr (subgroupOfEquivOfLe hsub).toEquiv).trans hs_card
  have htrans : ∀ x y : Fin 12, x ≠ 11 → y ≠ 11 → ∃ g : G, g.val 11 = 11 ∧ g.val x = y := by
    intro x y hx hy
    obtain ⟨i, hi⟩ := horb x hx
    obtain ⟨j, hj⟩ := horb y hy
    have ha : s 0 ∈ A := Subgroup.subset_closure ⟨0, rfl⟩
    have hg := A.mul_mem (A.pow_mem ha j.val) (A.inv_mem (A.pow_mem ha i.val))
    refine ⟨⟨_, hsub hg⟩, (hstab _ (hsub hg)).mpr hg, ?_⟩
    change ((s 0 ^ j.val) * (s 0 ^ i.val)⁻¹) x = y
    rw [← hi, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, hj]
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [ht_card]; decide)
  refine IsSimpleGroup.mk ?_
  intro N hN
  by_cases hn : N = ⊤
  · exact Or.inr hn
  left
  have hi := prime_index t (by decide : Nat.Prime 11) hpow N hn
  have hbot : N.subgroupOf H = ⊥ := by
    have hnormal : (N.subgroupOf H).Normal := inferInstance
    refine hnormal.eq_bot_or_eq_top.resolve_right ?_
    intro htop
    have hd := Subgroup.card_dvd_of_le (Subgroup.subgroupOf_eq_top.mp htop)
    have hd' := mul_dvd_mul hd hi
    rw [hcard, N.card_mul_index, ht_card] at hd'
    exact (by decide : ¬7920 * 11 ∣ 95040) hd'
  let f : N → Fin 12 := fun z => z.val.val 11
  have hinj : Function.Injective f := by
    intro g h he
    have hh : (g.val⁻¹ * h.val).val 11 = 11 := by
      change (g.val.val⁻¹ * h.val.val) 11 = 11
      change g.val.val 11 = h.val.val 11 at he
      rw [Perm.mul_apply, ← he, Perm.inv_def, Equiv.symm_apply_apply]
    let z : H := ⟨g.val⁻¹ * h.val, (hstab _ (g.val⁻¹ * h.val).property).mp hh⟩
    have hz : z ∈ N.subgroupOf H := N.mul_mem (N.inv_mem g.property) h.property
    rw [hbot, Subgroup.mem_bot] at hz
    exact Subtype.ext (inv_mul_eq_one.mp (show g.val⁻¹ * h.val = 1 from congrArg Subtype.val hz))
  have hconj : ∀ z : N, z ≠ 1 → ∀ x : Fin 12, x ≠ 11 →
      ∃ y : N, f y = x ∧ orderOf y = orderOf z := by
    intro z hz x hx
    have hz11 : f z ≠ 11 := fun h => hz (hinj (show f z = f 1 from h))
    obtain ⟨g, hg, hmove⟩ := htrans (f z) x hz11 hx
    refine ⟨⟨g * z.val * g⁻¹, hN.conj_mem _ z.property g⟩, ?_, ?_⟩
    · change (g.val * z.val.val * g.val⁻¹) 11 = x
      have hginv : g.val⁻¹ 11 = 11 := by
        rw [Perm.inv_def, Equiv.symm_apply_eq]
        exact hg.symm
      rw [Perm.mul_apply, hginv, Perm.mul_apply]
      exact hmove
    · rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe z]
      exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective z.val
  by_contra hne
  have hnon : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨z, hz⟩ := exists_ne (1 : N)
  have hsurj : Function.Surjective f := by
    intro x
    by_cases hx : x = 11
    · exact ⟨1, hx.symm⟩
    obtain ⟨y, hy, _⟩ := hconj z hz x hx
    exact ⟨y, hy⟩
  have h12 : Nat.card N = 12 := (Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩).trans (Nat.card_fin 12)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card N by rw [h12]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card N by rw [h12]; decide)
  have hx1 : x ≠ 1 := fun he => by rw [he, orderOf_one] at hx; contradiction
  have hy1 : f y ≠ 11 := by
    intro h
    have he := hinj (show f y = f 1 from h)
    rw [he, orderOf_one] at hy
    contradiction
  obtain ⟨u, hu, heu⟩ := hconj x hx1 _ hy1
  rw [hinj hu, hy, hx] at heu
  contradiction

lemma mathieu_orders : 7920 ∈ simpleOrders ∧ 95040 ∈ simpleOrders := by
  obtain ⟨s, t, hs, ht, hps, hpt, hfix, horb, hK, hsub, hstab⟩ := mathieu_data
  have hs' := m11_simple s hs hps hfix horb hK
  have ht' := m12_simple s t hs' hs ht hpt horb hsub hstab
  exact ⟨simple_of_composite (closure (Set.range s)) hs (Nat.not_prime_mul (a := 2) (b := 3960) (by decide) (by decide)),
    simple_of_composite (closure (Set.range t)) ht (Nat.not_prime_mul (a := 2) (b := 47520) (by decide) (by decide))⟩


/- The action on the thirteen projective points of the plane over the
field with three elements. The proof uses only the displayed permutations. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma order5616 : 5616 ∈ simpleOrders := by
  let s0 : Fin 2 → Perm (Fin 13) :=
    ![⟨![7, 0, 8, 9, 1, 10, 4, 2, 11, 6, 3, 12, 5], ![1, 4, 7, 10, 6, 12, 9, 0, 2, 3, 5, 8, 11],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![10, 0, 12, 11, 7, 1, 4, 8, 3, 6, 9, 2, 5], ![1, 5, 11, 8, 6, 12, 9, 4, 7, 10, 0, 3, 2],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s1 : Fin 2 → Perm (Fin 13) :=
    ![⟨![0, 8, 9, 7, 12, 10, 11, 4, 6, 5, 2, 3, 1], ![0, 12, 10, 11, 7, 9, 8, 3, 1, 2, 5, 6, 4],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 12, 11, 10, 2, 1, 3, 4, 6, 5, 8, 9, 7], ![0, 5, 4, 6, 7, 9, 8, 12, 10, 11, 3, 2, 1],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s2 : Fin 2 → Perm (Fin 13) :=
    ![⟨![0, 1, 3, 2, 9, 8, 7, 12, 11, 10, 6, 5, 4], ![0, 1, 3, 2, 12, 11, 10, 6, 5, 4, 9, 8, 7],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 2, 3, 4, 6, 5, 10, 12, 11, 7, 9, 8], ![0, 1, 2, 3, 4, 6, 5, 10, 12, 11, 7, 9, 8],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s3 : Fin 3 → Perm (Fin 13) :=
    ![⟨![0, 1, 2, 3, 4, 6, 5, 10, 12, 11, 7, 9, 8], ![0, 1, 2, 3, 4, 6, 5, 10, 12, 11, 7, 9, 8],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 2, 3, 10, 11, 12, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 4, 5, 6],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 2, 3, 5, 4, 6, 11, 10, 12, 8, 7, 9], ![0, 1, 2, 3, 5, 4, 6, 11, 10, 12, 8, 7, 9],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s4 : Fin 1 → Perm (Fin 13) :=
    ![⟨![0, 1, 2, 3, 4, 6, 5, 10, 12, 11, 7, 9, 8], ![0, 1, 2, 3, 4, 6, 5, 10, 12, 11, 7, 9, 8],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s5 : Fin 0 → Perm (Fin 13) :=
    ![]
  -- Index 2, base point 5.
  let w4 : Fin 0 → List (Fin 1) := ![]
  let u4 : Fin 2 → List (Fin 1) := ![[], [0]]
  let r4 : Fin 1 → Fin 2 → Fin 2 × List (Fin 0) :=
    ![![(1, []), (0, [])]]
  have h4 := chain_step s4 s5 5 w4 u4 r4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 9, base point 4.
  let w3 : Fin 1 → List (Fin 3) := ![[0]]
  let u3 : Fin 9 → List (Fin 3) := ![[], [1], [2], [0, 1], [2, 1], [0, 2], [1, 2], [0, 2, 1], [0, 1, 2]]
  let r3 : Fin 3 → Fin 9 → Fin 9 × List (Fin 1) :=
    ![![(0, [0]), (3, []), (5, []), (1, []), (7, []), (2, []), (8, []), (4, []), (6, [])],
      ![(1, []), (3, [0]), (6, []), (0, [0]), (2, []), (7, []), (4, []), (8, []), (5, [])],
      ![(2, []), (4, []), (0, []), (6, [0]), (1, []), (5, [0]), (3, [0]), (8, [0]), (7, [0])]]
  have h3 := chain_step s3 s4 4 w3 u3 r3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 2, base point 2.
  let w2 : Fin 3 → List (Fin 2) := ![[1], [0, 0], [0, 1, 0]]
  let u2 : Fin 2 → List (Fin 2) := ![[], [0]]
  let r2 : Fin 2 → Fin 2 → Fin 2 × List (Fin 3) :=
    ![![(1, []), (0, [1])],
      ![(0, [0]), (1, [2, 1])]]
  have h2 := chain_step s2 s3 2 w2 u2 r2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 12, base point 1.
  let w1 : Fin 2 → List (Fin 2) := ![[0, 1], [0, 0, 0, 1, 1]]
  let u1 : Fin 12 → List (Fin 2) := ![[], [0], [1], [0, 0], [1, 1], [0, 0, 0], [1, 0, 0], [0, 1, 1], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 1], [0, 1, 0, 0, 0]]
  let r1 : Fin 2 → Fin 12 → Fin 12 × List (Fin 2) :=
    ![![(1, []), (3, []), (0, [0]), (5, []), (7, []), (6, [0, 1, 0, 0]), (4, [0]), (2, [0, 1, 0, 0]), (11, []), (10, [0, 1, 0, 0, 0]), (8, [0, 0, 0, 1, 0]), (9, [0, 0, 0, 0, 0])],
      ![(2, []), (3, [0, 1, 0, 1, 0, 0]), (4, []), (6, []), (7, [0, 0, 0, 0]), (8, []), (9, []), (10, []), (11, [1, 0, 0, 0, 1, 0]), (1, [0, 1, 0, 1, 0]), (5, [0, 1, 0, 1, 0, 0, 0]), (0, [0])]]
  have h1 := chain_step s1 s2 1 w1 u1 r1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 13, base point 0.
  let w0 : Fin 2 → List (Fin 2) := ![[0, 1, 0, 1, 0, 0], [1, 1, 0, 1, 0, 0]]
  let u0 : Fin 13 → List (Fin 2) := ![[], [0], [1], [0, 0], [1, 0], [0, 1], [1, 1], [1, 0, 0], [0, 1, 0], [0, 1, 1], [0, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0, 0]]
  let r0 : Fin 2 → Fin 13 → Fin 13 × List (Fin 2) :=
    ![![(1, []), (3, []), (5, []), (4, [0, 0, 0, 1, 0, 1, 0, 0]), (8, []), (6, [1, 1, 0]), (9, []), (10, []), (7, [0, 1, 1, 0, 0, 0, 1, 0, 0]), (11, []), (2, [0, 0, 0, 1, 0, 1, 0]), (12, [0, 0, 1, 0, 1, 1, 0, 0]), (0, [0])],
      ![(2, []), (4, []), (6, []), (7, []), (5, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (8, [1, 0, 0, 1, 0, 0, 0]), (9, [0, 1, 1, 0, 0, 1]), (10, [0, 1, 0, 0, 0, 1, 0, 0]), (3, [0, 0, 0, 1, 0, 0, 0]), (11, [0, 0, 1, 1, 1, 1, 0, 0]), (12, []), (1, [1, 0, 0, 1, 1, 0, 0, 1, 0]), (0, [1])]]
  have h0 := chain_step s0 s1 0 w0 u0 r0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have h5 : Nat.card (closure (Set.range s5)) = 1 := by
    rw [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.card_bot]
  have h432 : Nat.card (closure (Set.range s1)) = 432 := by
    rw [h1.1, h2.1, h3.1, h4.1, h5]
  have h5616 : Nat.card (closure (Set.range s0)) = 5616 := by rw [h0.1, h432]
  have hs : IsSimpleGroup (closure (Set.range s0)) := by
    refine prime_degree_simple s0 0 (p := 13) (k := 432) (by decide) (by decide)
      h5616 (by decide +kernel) ?_ ⟨closure (Set.range s1), ?_, h432, ?_⟩
    · intro x
      left
      obtain ⟨j, hj⟩ := (show ∀ y : Fin 13, ∃ i : Fin 13, (s0 0 ^ i.val) 0 = y by decide +kernel) x
      exact ⟨_, Subgroup.pow_mem (closure (Set.range s0)) (Subgroup.subset_closure ⟨0, rfl⟩) j.val, hj⟩
    · refine (closure_le _).mpr ?_
      rintro _ ⟨i, rfl⟩
      have hw : ∀ i x, s1 i x = ((w0 i).map s0).prod x := by decide +kernel
      rw [show s1 i = ((w0 i).map s0).prod from Equiv.ext (hw i)]
      exact word_mem s0 _
    · intro g hg
      have hle : closure (Set.range s1) ≤ MulAction.stabilizer (Perm (Fin 13)) (0 : Fin 13) := by
        refine (closure_le _).mpr ?_
        rintro _ ⟨i, rfl⟩
        exact (show ∀ i, s1 i 0 = 0 by decide +kernel) i
      exact hle hg
  exact simple_of_composite (closure (Set.range s0)) h5616
    (Nat.not_prime_mul (a := 2) (b := 2808) (by decide) (by decide))

/-- A doubly transitive group generated by p-elements is simple if p
does not divide the order of a point stabilizer. -/
lemma double_simple {m d p : ℕ} (s : Fin d → Perm (Fin m)) (a b : Fin m)
    (hp : p.Prime) (hs : ∀ i x, (s i ^ p) x = x)
    (hcard : 1 < Nat.card (closure (Set.range s)))
    (horb : ∀ x : Fin m, ∃ g ∈ closure (Set.range s), g a = x)
    (K : Subgroup (Perm (Fin m))) (hKG : K ≤ closure (Set.range s))
    (hk : ¬p ∣ Nat.card K)
    (hstab : ∀ g ∈ closure (Set.range s), g a = a ↔ g ∈ K)
    (htrans : ∀ x : Fin m, x ≠ a → ∃ g ∈ K, g b = x) :
    IsSimpleGroup (closure (Set.range s)) := by
  let G := closure (Set.range s)
  let H := K.subgroupOf G
  have hH := Nat.card_congr (subgroupOfEquivOfLe hKG).toEquiv
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hcard
  refine IsSimpleGroup.mk ?_
  intro N hN
  by_cases hn : N = ⊤
  · exact Or.inr hn
  left
  have hdiv := prime_index s hp hs N hn
  have hm := Subgroup.relIndex_mul_index (show N ≤ H ⊔ N from le_sup_right)
  rw [Subgroup.relIndex_sup_right] at hm
  have hd : p ∣ (H ⊔ N).index := by
    rw [← hm] at hdiv
    refine (hp.dvd_mul.mp hdiv).resolve_left ?_
    intro h
    apply hk
    rw [← hH]
    exact h.trans (N.relIndex_dvd_card H)
  have hf : ∀ g ∈ N, g.val a = a := by
    intro g hg
    by_contra hmove
    obtain ⟨u, hu, heu⟩ := htrans _ hmove
    have ht : H ⊔ N = ⊤ := by
      refine top_unique ?_
      intro y _
      by_cases hy : y.val a = a
      · exact (show H ≤ H ⊔ N from le_sup_left) ((hstab _ y.property).mp hy)
      obtain ⟨v, hv, hev⟩ := htrans _ hy
      let z : G := ⟨v * u⁻¹, hKG (K.mul_mem hv (K.inv_mem hu))⟩
      have hz : z ∈ H := K.mul_mem hv (K.inv_mem hu)
      let w : G := z * g
      have hw : w ∈ H ⊔ N :=
        (H ⊔ N).mul_mem ((show H ≤ H ⊔ N from le_sup_left) hz)
          ((show N ≤ H ⊔ N from le_sup_right) hg)
      have he : w.val a = y.val a := by
        change (v * u⁻¹ * g.val) a = y.val a
        rw [Perm.mul_apply, ← heu, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, hev]
      have he' : (w⁻¹ * y).val a = a := by
        change (w.val⁻¹ * y.val) a = a
        rw [Perm.mul_apply, ← he, Perm.inv_def, Equiv.symm_apply_apply]
      have hmem : w⁻¹ * y ∈ H := (hstab _ (w⁻¹ * y).property).mp he'
      simpa using (H ⊔ N).mul_mem hw ((show H ≤ H ⊔ N from le_sup_left) hmem)
    rw [ht, Subgroup.index_top] at hd
    exact hp.not_dvd_one hd
  apply N.eq_bot_iff_forall.mpr
  intro g hg
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨y, hy, rfl⟩ := horb x
  let z : G := ⟨y, hy⟩
  have he := hf _ (hN.conj_mem g hg z⁻¹)
  change (z.val⁻¹ * g.val * (z.val⁻¹)⁻¹) a = a at he
  rw [inv_inv, Perm.mul_apply, Perm.mul_apply] at he
  have he' := congrArg z.val he
  rw [Perm.inv_def, Equiv.apply_symm_apply] at he'
  exact he'

/- Degree 28 action from the odd quadratic forms over the binary field in
six variables. Only the permutations and the verified chain are needed. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma order1451520 : 1451520 ∈ simpleOrders := by
  let s0 : Fin 2 → Perm (Fin 28) :=
    ![⟨![8, 2, 21, 15, 3, 6, 13, 26, 5, 11, 24, 22, 27, 14, 17, 20, 10, 0, 19, 25, 1, 4, 23, 18, 7, 9, 12, 16], ![17, 20, 1, 4, 21, 8, 5, 24, 0, 25, 16, 9, 26, 6, 13, 3, 27, 14, 23, 18, 15, 2, 11, 22, 10, 19, 7, 12],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![5, 27, 13, 0, 24, 17, 3, 10, 4, 18, 12, 9, 15, 23, 1, 8, 6, 25, 20, 11, 26, 19, 14, 22, 7, 16, 21, 2], ![3, 14, 27, 6, 8, 0, 16, 24, 15, 11, 7, 19, 10, 2, 22, 12, 25, 5, 9, 21, 18, 26, 23, 13, 4, 17, 20, 1],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s1 : Fin 2 → Perm (Fin 28) :=
    ![⟨![0, 3, 22, 20, 12, 5, 8, 19, 17, 9, 6, 15, 1, 26, 2, 25, 27, 24, 23, 21, 4, 13, 16, 11, 10, 18, 7, 14], ![0, 12, 14, 1, 20, 5, 10, 26, 6, 9, 24, 23, 4, 21, 27, 11, 22, 8, 25, 7, 3, 19, 2, 18, 17, 15, 13, 16],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 26, 5, 14, 16, 13, 21, 27, 2, 22, 7, 19, 4, 11, 15, 17, 8, 18, 3, 25, 24, 23, 6, 9, 10, 12, 1, 20], ![0, 26, 8, 18, 12, 2, 22, 10, 16, 23, 24, 13, 25, 5, 3, 14, 4, 15, 17, 11, 27, 6, 9, 21, 20, 19, 1, 7],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s2 : Fin 2 → Perm (Fin 28) :=
    ![⟨![0, 1, 13, 15, 8, 11, 23, 20, 5, 6, 27, 25, 16, 19, 17, 18, 2, 3, 14, 12, 10, 9, 21, 22, 7, 4, 26, 24], ![0, 1, 16, 17, 25, 8, 9, 24, 4, 21, 20, 5, 19, 2, 18, 3, 12, 14, 15, 13, 7, 22, 23, 6, 27, 11, 26, 10],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 15, 13, 4, 24, 26, 7, 10, 22, 21, 9, 2, 14, 3, 12, 19, 18, 17, 16, 23, 11, 8, 20, 25, 5, 27, 6], ![0, 1, 12, 14, 4, 25, 27, 7, 22, 11, 8, 21, 15, 3, 13, 2, 19, 18, 17, 16, 23, 10, 9, 20, 5, 24, 6, 26],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s3 : Fin 2 → Perm (Fin 28) :=
    ![⟨![0, 1, 2, 3, 9, 4, 11, 6, 5, 8, 7, 10, 14, 19, 12, 18, 16, 17, 13, 15, 25, 20, 26, 22, 21, 24, 27, 23], ![0, 1, 2, 3, 5, 8, 7, 10, 9, 4, 11, 6, 14, 18, 12, 19, 16, 17, 15, 13, 21, 24, 23, 27, 25, 20, 22, 26],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 2, 3, 4, 7, 6, 5, 11, 8, 9, 10, 19, 17, 18, 16, 12, 14, 13, 15, 27, 25, 24, 26, 21, 22, 20, 23], ![0, 1, 2, 3, 4, 7, 6, 5, 9, 10, 11, 8, 16, 18, 17, 19, 15, 13, 14, 12, 26, 24, 25, 27, 22, 21, 23, 20],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s4 : Fin 2 → Perm (Fin 28) :=
    ![⟨![0, 1, 2, 3, 4, 7, 6, 5, 11, 8, 9, 10, 19, 17, 18, 16, 12, 14, 13, 15, 27, 25, 24, 26, 21, 22, 20, 23], ![0, 1, 2, 3, 4, 7, 6, 5, 9, 10, 11, 8, 16, 18, 17, 19, 15, 13, 14, 12, 26, 24, 25, 27, 22, 21, 23, 20],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 2, 3, 4, 8, 6, 10, 11, 7, 9, 5, 19, 13, 18, 15, 12, 14, 17, 16, 27, 22, 24, 20, 21, 25, 26, 23], ![0, 1, 2, 3, 4, 11, 6, 9, 5, 10, 7, 8, 16, 13, 17, 15, 19, 18, 14, 12, 23, 24, 21, 27, 22, 25, 26, 20],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s5 : Fin 2 → Perm (Fin 28) :=
    ![⟨![0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 15, 14, 13, 12, 19, 18, 17, 16, 23, 22, 21, 20, 25, 24, 27, 26], ![0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 15, 14, 13, 12, 19, 18, 17, 16, 23, 22, 21, 20, 25, 24, 27, 26],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩,
      ⟨![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 15, 14, 13, 12, 16, 17, 18, 19, 20, 21, 22, 23, 25, 24, 27, 26], ![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 15, 14, 13, 12, 16, 17, 18, 19, 20, 21, 22, 23, 25, 24, 27, 26],
        by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩]
  let s6 : Fin 0 → Perm (Fin 28) :=
    ![]
  -- Index 4, base point 8.
  let w5 : Fin 0 → List (Fin 2) := ![]
  let u5 : Fin 4 → List (Fin 2) := ![[], [0], [1], [1, 0]]
  let r5 : Fin 2 → Fin 4 → Fin 4 × List (Fin 0) :=
    ![![(1, []), (0, []), (3, []), (2, [])],
      ![(2, []), (3, []), (0, []), (1, [])]]
  have h5 := chain_step s5 s6 8 w5 u5 r5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 6, base point 5.
  let w4 : Fin 2 → List (Fin 2) := ![[0, 0], [1, 0, 1]]
  let u4 : Fin 6 → List (Fin 2) := ![[], [0], [1], [1, 0], [0, 1], [0, 1, 0]]
  let r4 : Fin 2 → Fin 6 → Fin 6 × List (Fin 2) :=
    ![![(1, []), (0, [0]), (4, []), (5, []), (3, [1, 0]), (2, [1, 0])],
      ![(2, []), (3, []), (4, [1]), (5, [1, 0]), (0, [1]), (1, [1, 0])]]
  have h4 := chain_step s4 s5 5 w4 u4 r4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 8, base point 4.
  let w3 : Fin 2 → List (Fin 2) := ![[1], [0, 0, 1, 0]]
  let u3 : Fin 8 → List (Fin 2) := ![[], [0], [0, 0], [0, 0, 0], [1, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 1, 0, 0, 0]]
  let r3 : Fin 2 → Fin 8 → Fin 8 × List (Fin 2) :=
    ![![(1, []), (2, []), (3, []), (0, []), (6, []), (7, []), (5, [1, 1, 0]), (4, [1, 1, 0])],
      ![(0, [0]), (2, [1]), (4, []), (5, []), (6, [0, 0, 1, 0, 0]), (3, [1, 0, 1, 0]), (1, [0, 0, 1]), (7, [1, 0, 1, 1])]]
  have h3 := chain_step s3 s4 4 w3 u3 r3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 10, base point 2.
  let w2 : Fin 2 → List (Fin 2) := ![[1, 0, 0, 0], [1, 0, 1, 1, 0, 0]]
  let u2 : Fin 10 → List (Fin 2) := ![[], [0], [1], [0, 0], [1, 0], [0, 1], [1, 1], [1, 0, 0], [0, 1, 0], [1, 1, 0]]
  let r2 : Fin 2 → Fin 10 → Fin 10 × List (Fin 2) :=
    ![![(1, []), (3, []), (5, []), (6, [1, 1, 1, 0, 1, 1]), (8, []), (4, [1, 1, 0, 1]), (7, [0, 0, 0, 1, 0, 0, 1]), (0, [1, 1, 0, 1, 1, 1, 0]), (9, [1, 0, 1, 0, 1, 0, 0]), (2, [1, 1, 1, 0, 1, 1, 0])],
      ![(2, []), (4, []), (6, []), (7, []), (9, []), (8, [1, 1, 0, 1, 0, 0, 0]), (0, [0, 1, 0, 1, 1, 1, 0]), (3, [0, 0, 0, 1]), (5, [0, 0, 0, 1, 1, 0, 0]), (1, [0, 0, 1, 0, 1, 1, 0])]]
  have h2 := chain_step s2 s3 2 w2 u2 r2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 27, base point 1.
  let w1 : Fin 2 → List (Fin 2) := ![[1, 1], [0, 1, 0, 1, 1, 0]]
  let u1 : Fin 27 → List (Fin 2) := ![[], [0], [1], [0, 0], [1, 0], [0, 1], [0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0], [0, 0, 1], [1, 0, 1], [0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 1, 0], [0, 1, 1, 0], [1, 1, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 1, 0, 1, 0], [0, 0, 1, 1, 0], [1, 0, 0, 0, 1], [1, 1, 1, 0, 1, 0], [1, 1, 0, 0, 0, 1]]
  let r1 : Fin 2 → Fin 27 → Fin 27 × List (Fin 2) :=
    ![![(1, []), (3, []), (5, []), (6, []), (8, []), (10, []), (12, []), (14, []), (15, []), (17, []), (19, []), (4, [1, 1, 1, 1, 1]), (0, []), (11, [1, 1, 0, 0, 1, 1, 1, 0, 0, 0]), (21, []), (13, [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1]), (16, [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0]), (23, []), (7, [1, 0, 1, 0, 1, 0, 0, 1]), (22, [0, 0, 1, 1, 0, 0, 1, 1]), (18, [0, 1, 0, 1, 1, 0]), (20, [1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0]), (2, [1, 1, 0, 1, 0, 0, 1]), (24, [1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0]), (25, [0, 0, 0, 0, 1, 0, 1, 0]), (9, [1, 1, 0, 1, 0, 0, 0, 1]), (26, [1, 1, 1, 0, 0, 1, 1, 0, 0, 1])],
      ![(2, []), (4, []), (0, [0]), (7, []), (9, []), (11, []), (13, []), (14, [1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1]), (16, []), (18, []), (17, [0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0]), (3, [0, 1, 1, 0, 0, 1, 1, 1, 0]), (6, [1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0]), (20, []), (5, [0, 0, 0, 0, 1, 1, 1, 0, 0, 0]), (21, [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0]), (22, []), (12, [1]), (23, [1, 1, 1, 1, 0, 0]), (24, []), (8, [0, 1, 1, 0, 0, 1, 0, 0, 0, 1]), (19, [0, 1, 1, 0, 1, 1, 1, 0, 0]), (25, []), (1, [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1]), (26, []), (10, [0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1]), (15, [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0])]]
  have h1 := chain_step s1 s2 1 w1 u1 r1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- Index 28, base point 0.
  let w0 : Fin 2 → List (Fin 2) := ![[1, 1, 0, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
  let u0 : Fin 28 → List (Fin 2) := ![[], [0], [1], [1, 0], [0, 1], [1, 1], [0, 1, 0], [1, 1, 0], [0, 0, 1], [1, 1, 1], [0, 0, 1, 0], [0, 1, 1, 0], [0, 0, 0, 1], [1, 0, 0, 1], [0, 1, 1, 1], [1, 1, 1, 1], [0, 0, 0, 1, 0], [0, 0, 1, 1, 0], [1, 0, 1, 1, 0], [1, 0, 0, 0, 1], [0, 1, 0, 0, 1], [1, 1, 0, 0, 1], [0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0], [1, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 1]]
  let r0 : Fin 2 → Fin 28 → Fin 28 × List (Fin 2) :=
    ![![(1, []), (2, [0, 1, 0, 1, 0, 1, 0]), (4, []), (6, []), (8, []), (0, [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1]), (10, []), (11, []), (12, []), (14, []), (16, []), (17, []), (5, [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0]), (20, []), (22, []), (18, [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0]), (19, [0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1]), (23, []), (7, [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1]), (25, []), (27, []), (13, [1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1]), (21, [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0]), (26, [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0]), (3, [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1]), (24, [1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0]), (15, [1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1]), (9, [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0])],
      ![(2, []), (3, []), (5, []), (7, []), (6, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0]), (9, []), (0, [1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1]), (11, [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]), (13, []), (15, []), (1, [1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0]), (18, []), (19, []), (21, []), (20, [0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0]), (4, [1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1]), (17, [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1]), (24, []), (23, [0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0]), (26, []), (16, [0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0]), (12, [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]), (14, [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1]), (10, [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0]), (27, [1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0]), (8, [0, 1, 0, 1]), (25, [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0]), (22, [1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1])]]
  have h0 := chain_step s0 s1 0 w0 u0 r0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have h6 : Nat.card (closure (Set.range s6)) = 1 := by
    rw [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.card_bot]
  have h51840 : Nat.card (closure (Set.range s1)) = 51840 := by
    rw [h1.1, h2.1, h3.1, h4.1, h5.1, h6]
  have h1451520 : Nat.card (closure (Set.range s0)) = 1451520 := by rw [h0.1, h51840]
  have hsimple : IsSimpleGroup (closure (Set.range s0)) := by
    refine double_simple s0 0 1 (by decide : Nat.Prime 7) (by decide +kernel)
      (by rw [h1451520]; decide) ?_ (closure (Set.range s1)) ?_
      (by rw [h51840]; decide) h0.2 ?_
    · have horb : ∀ x : Fin 28, ∃ j : Fin 28, ((u0 j).map s0).prod 0 = x := by decide +kernel
      intro x
      obtain ⟨j, hj⟩ := horb x
      exact ⟨_, word_mem s0 _, hj⟩
    · refine (closure_le _).mpr ?_
      rintro _ ⟨i, rfl⟩
      have hw : ∀ i x, s1 i x = ((w0 i).map s0).prod x := by decide +kernel
      rw [show s1 i = ((w0 i).map s0).prod from Equiv.ext (hw i)]
      exact word_mem s0 _
    · have horb : ∀ x : Fin 28, x ≠ 0 → ∃ j : Fin 27, ((u1 j).map s1).prod 1 = x := by
        decide +kernel
      intro x hx
      obtain ⟨j, hj⟩ := horb x hx
      exact ⟨_, word_mem s1 _, hj⟩
  exact simple_of_composite (closure (Set.range s0)) h1451520 (Nat.not_prime_mul (by decide : 2 ≠ 1) (by decide : 725760 ≠ 1))

lemma alt_12 :
    IsProductOfSimpleOrders ((Nat.factorial 12) / 2) := by
  refine ⟨[95040, 2520], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨mathieu_orders.2,
    alt_order 7 (by decide), by simp⟩

lemma alt_13 :
    IsProductOfSimpleOrders ((Nat.factorial 13) / 2) := by
  refine ⟨[1092, 7920, 360], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨psl_order 13 (by decide +kernel) (by decide),
    mathieu_orders.1,
    alt_order 6 (by decide), by simp⟩

lemma alt_21 (hj : 50232960 ∈ simpleOrders) :
    IsProductOfSimpleOrders ((Nat.factorial 21) / 2) := by
  refine ⟨[50232960, 1092, 7920, 58800], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨hj,
    psl_order 13 (by decide +kernel) (by decide),
    mathieu_orders.1,
    psl_order 49 (by decide +kernel) (by decide), by simp⟩

lemma alt_23 (hj : 50232960 ∈ simpleOrders) :
    IsProductOfSimpleOrders ((Nat.factorial 23) / 2) := by
  refine ⟨[6072, 50232960, 1092, 660, 58800], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨psl_order 23 (by decide +kernel) (by decide),
    hj,
    psl_order 13 (by decide +kernel) (by decide),
    psl_order 11 (by decide +kernel) (by decide),
    psl_order 49 (by decide +kernel) (by decide), by simp⟩

lemma alt_31 :
    IsProductOfSimpleOrders ((Nat.factorial 31) / 2) := by
  refine ⟨[976500, 12180, 6072, 3420, 2448, 1092, 1092, 95040, 60], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨psl_order 125 (by decide +kernel) (by decide),
    psl_order 29 (by decide +kernel) (by decide),
    psl_order 23 (by decide +kernel) (by decide),
    psl_order 19 (by decide +kernel) (by decide),
    psl_order 17 (by decide +kernel) (by decide),
    psl_order 13 (by decide +kernel) (by decide),
    psl_order 13 (by decide +kernel) (by decide),
    mathieu_orders.2,
    alt_order 5 (by decide), by simp⟩

lemma alt_35 :
    IsProductOfSimpleOrders ((Nat.factorial 35) / 2) := by
  refine ⟨[976500, 12068640, 6072, 3420, 1092, 1092, 660, 7920, 20160, 168], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨psl_order 125 (by decide +kernel) (by decide),
    psl_order 289 (by decide +kernel) (by decide),
    psl_order 23 (by decide +kernel) (by decide),
    psl_order 19 (by decide +kernel) (by decide),
    psl_order 13 (by decide +kernel) (by decide),
    psl_order 13 (by decide +kernel) (by decide),
    psl_order 11 (by decide +kernel) (by decide),
    mathieu_orders.1,
    alt_order 8 (by decide),
    psl_order 7 (by decide +kernel) (by decide), by simp⟩

lemma sporadic_2 :
    IsProductOfSimpleOrders 448345497600 := by
  refine ⟨[5616, 7920, 168, 60], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨order5616,
    mathieu_orders.1,
    psl_order 7 (by decide +kernel) (by decide),
    alt_order 5 (by decide), by simp⟩

lemma sporadic_3 :
    IsProductOfSimpleOrders 64561751654400 := by
  refine ⟨[5616, 7920, 1451520], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨order5616,
    mathieu_orders.1,
    order1451520, by simp⟩

lemma sporadic_5 (hp : 4585351680 ∈ simpleOrders) :
    IsProductOfSimpleOrders 4089470473293004800 := by
  refine ⟨[6072, 2448, 4585351680, 60], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨psl_order 23 (by decide +kernel) (by decide),
    psl_order 17 (by decide +kernel) (by decide),
    hp,
    alt_order 5 (by decide), by simp⟩

lemma sporadic_7 (hf : 3311126603366400 ∈ simpleOrders) :
    IsProductOfSimpleOrders 4154781481226426191177580544000000 := by
  refine ⟨[51888, 32736, 3420, 3311126603366400, 60, 60, 60], by decide, ?_, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨psl_order 47 (by decide +kernel) (by decide),
    psl_order 32 (by decide +kernel) (by decide),
    psl_order 19 (by decide +kernel) (by decide),
    hf,
    alt_order 5 (by decide),
    alt_order 5 (by decide),
    alt_order 5 (by decide), by simp⟩

lemma alt_through_100 (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 100)
    (hne : n ≠ 21 ∧ n ≠ 23) : IsProductOfSimpleOrders (n.factorial / 2) := by
  by_cases h : n ≤ 35
  · by_cases hem : n ∈ [12, 13, 21, 23, 31, 35]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hem
      rcases hem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact alt_12
      · exact alt_13
      · exact (hne.1 rfl).elim
      · exact (hne.2 rfl).elim
      · exact alt_31
      · exact alt_35
    exact alt_9_35 n hn h hem
  by_cases h' : n ≤ 64
  · exact alt_36_64 n (by omega) h'
  exact alt_65_100 n (by omega) hn'

lemma positive_alt (h3 : H3) (h4 : H4) (n : ℕ) (hn : 9 ≤ n) :
    IsProductOfSimpleOrders (n.factorial / 2) := by
  by_cases hi : n ≤ 100
  · by_cases he : n = 21
    · exact he.symm ▸ alt_21 h3.1
    by_cases he' : n = 23
    · exact he'.symm ▸ alt_23 h3.1
    exact alt_through_100 n hn hi ⟨he, he'⟩
  by_cases h : IsPrimePow (n-1) ∧ 2 ∣ n-1
  · have h' := alt_even_neighbor (n-1) h.1 h.2 (by omega)
    rwa [show n-1+1 = n by omega] at h'
  by_cases hnum : ∃ qs ns : List ℕ, (∀ q ∈ qs, IsPrimePow q ∧ 4 ≤ q) ∧
      (∀ a ∈ ns, 5 ≤ a) ∧ 2 ≤ qs.length + ns.length ∧
      (qs.map fun q => q * (q - 1) * (q + 1) / (if 2 ∣ q - 1 then 2 else 1)).prod *
        (ns.map fun a => a.factorial / 2).prod = n.factorial / 2
  · obtain ⟨qs, ns, hq, ha, hl, he⟩ := hnum
    exact from_families qs ns hq ha hl he
  obtain ⟨k, hk, r, hr, he, hmem⟩ := h4 n (by omega) h hnum
  obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hmem
  refine ⟨k :: l, ?_, List.forall_mem_cons.mpr ⟨hk, hl⟩, by rw [List.prod_cons, hprod, he]⟩
  cases l with
  | nil => simp at hprod; omega
  | cons => simp

lemma positive_sporadic (h3 : H3) {m : ℕ} (hm : m ∈ sporadicOrders) :
    IsProductOfSimpleOrders m := by
  simp only [sporadicOrders, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sporadic_1
  · exact sporadic_2
  · exact sporadic_3
  · exact sporadic_4
  · exact sporadic_5 h3.2.1
  · exact sporadic_6
  · exact sporadic_7 h3.2.2
  · exact sporadic_8

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_440527.main := by
  intro h1 h2 h3 h4 G g f hs hnc
  constructor
  · intro h
    by_cases hm : Nat.card G ∈ sporadicOrders
    · exact Or.inr hm
    have hsimple : Nat.card G ∈ simpleOrders := ⟨G, g, f, hs, hnc, rfl⟩
    obtain ⟨l, hl, he, hmem⟩ := maximal_factors h
    have hlist : ∀ k ∈ l, k ∈ simpleOrders ∧ 60 ≤ k ∧ k * 60 ≤ Nat.card G ∧
        ¬IsProductOfSimpleOrders k ∧ k ∉ sporadicOrders ∧
        (∀ n : ℕ, 9 ≤ n → k ≠ n.factorial / 2) := by
      intro k hk
      obtain ⟨hk', hklo, hkhi, ha⟩ := hmem k hk
      refine ⟨hk', hklo, hkhi, ha, fun hsp => ha (positive_sporadic h3 hsp), ?_⟩
      rintro n hn rfl
      exact ha (positive_alt h3 h4 n hn)
    obtain ⟨n, hn, hc⟩ := h1 _ hsimple (product_lower h) hm (necessary_conditions h)
      (no_small_cofactor h) l hl he hlist
    exact Or.inl ⟨n, hn, h2 G hs hnc n hn hc⟩
  · rintro (⟨n, hn, ⟨e⟩⟩ | hm)
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      exact positive_alt h3 h4 n hn
    · exact positive_sporadic h3 hm

end OMA.R_mo_440527_R2
