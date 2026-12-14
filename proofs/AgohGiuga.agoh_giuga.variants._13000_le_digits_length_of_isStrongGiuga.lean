import FormalConjectures.Wikipedia.AgohGiuga

/-!
The elementary Giuga characterization and four-way coverage trie are adapted from
the main-branch proof by futurum-dev (Claude Opus 5.5), commit
a6a75ed9276d3755c5db35fb188a00679e21c22f, and Minimisthupper's original PR #1338. The greedy assignment below computes edge capacities in Lean.
-/

namespace AgohGiugaGreedy

open scoped Nat

/- ### Part 1: Giuga's elementary characterization of strong Giuga numbers -/

private lemma sum_pow_zmod_eq_zero_of_not_dvd {p k : ℕ} [Fact p.Prime] (hk : ¬ (p - 1 ∣ k)) :
    ∑ x : ZMod p, x ^ k = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
    intro h
    have h1 : g ^ k = 1 := by
      ext
      simpa [Units.val_pow_eq_pow_val] using h
    rw [← orderOf_dvd_iff_pow_eq_one, hord] at h1
    exact hk h1
  have hmul : (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
    rw [Finset.mul_sum]
    have hbij : ∑ x : ZMod p, ((g : ZMod p) * x) ^ k = ∑ x : ZMod p, x ^ k := by
      refine Fintype.sum_bijective (fun x : ZMod p => (g : ZMod p) * x) ?_ _ _ (fun _ => rfl)
      exact (Units.mulLeft g).bijective
    simpa [mul_pow] using hbij
  have hsub : ((g : ZMod p) ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk_ne)

private lemma sum_pow_zmod_eq_neg_one_of_dvd {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k)
    (hk : p - 1 ∣ k) :
    ∑ x : ZMod p, x ^ k = -1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ := hk
  have hterm : ∀ x : ZMod p, x ^ ((p - 1) * m) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · subst hx
      exact zero_pow (Nat.ne_of_gt hk0)
    · rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hcard : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    have h1 : Finset.univ.filter (fun x : ZMod p => ¬ x = 0) = Finset.univ.erase (0 : ZMod p) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hcard, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

private lemma sum_Ioo_zmod_eq {a p : ℕ} (ha : 1 < a) (hp : p ∣ a) :
    ((∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) =
      ((a / p : ℕ) : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
  have ha1 : a - 1 ≠ 0 := by omega
  have hIoo : ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) = ∑ i ∈ Finset.range a, i ^ (a - 1) := by
    rw [Finset.range_eq_Ico]
    have hsub : Finset.Ioo 0 a = (Finset.Ico 0 a).erase 0 := by
      ext x
      simp [Finset.mem_Ioo, Finset.mem_erase]
      omega
    rw [hsub]
    have h0 : (0 : ℕ) ∈ Finset.Ico 0 a := by simp; omega
    rw [← Finset.add_sum_erase _ _ h0, zero_pow ha1, zero_add]
  rw [hIoo, Nat.cast_sum]
  obtain ⟨m, hm⟩ := hp
  have hm_eq : a / p = m := by
    by_cases hp0 : p = 0
    · subst hp0; simp at hm; omega
    · rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp0)]
  rw [hm_eq]
  have hsum : ∀ n : ℕ,
      ∑ i ∈ Finset.range (p * n), ((i : ℕ) : ZMod p) ^ (a - 1) =
        (n : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Nat.cast_add, Nat.cast_mul]
  simpa [hm] using hsum m

private lemma sum_range_zmod_eq_univ (p k : ℕ) [NeZero p] :
    ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
  refine Finset.sum_bij (fun r _ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_range] at hr₁ hr₂
    have := congr_arg ZMod.val h
    simpa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] using this
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

private lemma strongGiuga_props {a : ℕ} (ha : AgohGiuga.IsStrongGiuga a) :
    (1 < a) ∧
    (Squarefree a) ∧
    (∀ p ∈ a.primeFactors, p % 2 = 1 ∧ 3 ≤ p) ∧
    (∀ p ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ (p ∣ q - 1)) ∧
    (a + 1 ≤ ∑ p ∈ a.primeFactors, a / p) := by
  obtain ⟨hcomp, hdvd_sum⟩ := ha
  have ha1 : 1 < a := hcomp.1
  have ha_not_prime : ¬ a.Prime := hcomp.2
  have ha0 : a ≠ 0 := by omega
  have h1 : ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) ∧ p ∣ (a / p - 1) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hzero : ((1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hdvd_sum)
    rw [Nat.cast_add, Nat.cast_one, sum_Ioo_zmod_eq ha1 hpa, sum_range_zmod_eq_univ] at hzero
    have hpm1 : (p - 1) ∣ (a - 1) := by
      by_contra hnot
      rw [sum_pow_zmod_eq_zero_of_not_dvd hnot, mul_zero, add_zero] at hzero
      exact one_ne_zero hzero
    refine ⟨hpm1, ?_⟩
    rw [sum_pow_zmod_eq_neg_one_of_dvd (by omega) hpm1] at hzero
    have hap_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    have hcast : ((a / p - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hap_pos, Nat.cast_one]
      linear_combination -hzero
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hpm1 : ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) := fun p hp => (h1 p hp).1
  have hgiuga : ∀ p ∈ a.primeFactors, p ∣ (a / p - 1) := fun p hp => (h1 p hp).2
  have hsq : Squarefree a := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    have hpa : p ∣ a := (dvd_mul_left p p).trans (by simpa [sq] using hp2)
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    have hdiv1 : p ∣ a / p - 1 := hgiuga p hmem
    have hdiv2 : p ∣ a / p := by
      obtain ⟨k, hk⟩ := hp2
      have : a / p = p * k := by
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨k, this⟩
    have hap_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    have : p ∣ 1 := by
      have hsub := Nat.dvd_sub hdiv2 hdiv1
      rwa [Nat.sub_sub_self hap_pos] at hsub
    exact hp.not_dvd_one this
  have hprod : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
  have hcard2 : 2 ≤ a.primeFactors.card := by
    by_contra hlt
    have hlt' : a.primeFactors.card < 2 := Nat.lt_of_not_ge hlt
    interval_cases hc : a.primeFactors.card
    · rw [Finset.card_eq_zero] at hc
      rw [hc, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hmem : p ∈ a.primeFactors := by rw [hp]; simp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
      rw [hp, Finset.prod_singleton] at hprod
      exact ha_not_prime (hprod ▸ hprime)
  have hodd_all : ∀ p ∈ a.primeFactors, p % 2 = 1 ∧ 3 ≤ p := by
    have h2not : 2 ∉ a.primeFactors := by
      intro h2
      obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_mem_ne (by omega : 1 < a.primeFactors.card) 2
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_odd : 2 ∣ p - 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp_ne
        · omega
      have h2_am1 : 2 ∣ a - 1 := hp_odd.trans (hpm1 p hp_mem)
      have h2_a : 2 ∣ a := Nat.dvd_of_mem_primeFactors h2
      have : 2 ∣ 1 := by
        have := Nat.dvd_sub h2_a h2_am1
        rwa [Nat.sub_sub_self (by omega)] at this
      omega
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := fun h => h2not (h ▸ hp_mem)
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp_ne2
    · exact ⟨hodd, by have := hp.two_le; omega⟩
  have hnorm : ∀ p ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ (p ∣ q - 1) := by
    intro p hp q hq hpq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_a : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp_am1 : p ∣ a - 1 := hpq.trans (hpm1 q hq)
    have : p ∣ 1 := by
      have := Nat.dvd_sub hp_a hp_am1
      rwa [Nat.sub_sub_self (by omega)] at this
    exact hp_prime.not_dvd_one this
  have hsum_ge : a + 1 ≤ ∑ p ∈ a.primeFactors, a / p := by
    have hge2 : 2 ≤ ∑ p ∈ a.primeFactors, a / p := by
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < a.primeFactors.card)
      have hpair : ({p₁, p₂} : Finset ℕ) ⊆ a.primeFactors := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun p => a / p) hpair
      rw [Finset.sum_pair hne] at hle
      have hp1_le : 1 ≤ a / p₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp₁))
        (Nat.prime_of_mem_primeFactors hp₁).pos
      have hp2_le : 1 ≤ a / p₂ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp₂))
        (Nat.prime_of_mem_primeFactors hp₂).pos
      omega
    set M := (∑ p ∈ a.primeFactors, a / p) - 1
    have hM_pos : 0 < M := by omega
    have hM_dvd : a ∣ M := by
      rw [← hprod, Nat.prod_primeFactors_dvd_iff hM_pos.ne']
      intro q hq
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_of_mem_primeFactors hq, ?_, hM_pos.ne'⟩
      have hsplit : ∑ p ∈ a.primeFactors, a / p = a / q + ∑ p ∈ a.primeFactors.erase q, a / p :=
        (Finset.add_sum_erase _ _ hq).symm
      have haq_pos : 1 ≤ a / q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq))
        (Nat.prime_of_mem_primeFactors hq).pos
      have hM_eq : M = (a / q - 1) + ∑ p ∈ a.primeFactors.erase q, a / p := by
        dsimp [M]; rw [hsplit]; omega
      rw [hM_eq]
      refine dvd_add (hgiuga q hq) (Finset.dvd_sum fun p hp => ?_)
      have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ a.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hp_ne
      have hpq : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hq)
      obtain ⟨k, hk⟩ := hpq
      refine ⟨k, ?_⟩
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp_prime.pos]
    have ha_le_M : a ≤ M := Nat.le_of_dvd hM_pos hM_dvd
    omega
  exact ⟨ha1, hsq, hodd_all, hnorm, hsum_ge⟩

private def chkDiv (n d : ℕ) (k : Bool) : Bool :=
  match Nat.beq (Nat.mod n d) 0 with
  | true => Nat.beq n d
  | false => k

private lemma chkDiv_eq_true_of_prime {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) {k : Bool}
    (hk : k = true) : chkDiv p d k = true := by
  unfold chkDiv
  cases h : Nat.beq (Nat.mod p d) 0 with
  | false => exact hk
  | true =>
    have hmod : p % d = 0 := Nat.beq_eq.mp h
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have heq : p = d := ((hp.eq_one_or_self_of_dvd d hdvd).resolve_left (by omega)).symm
    exact Nat.beq_eq.mpr heq

private def isCandOdd (n : ℕ) : Bool :=
  chkDiv n 3 (chkDiv n 5 (chkDiv n 7 (chkDiv n 11 (chkDiv n 13 (chkDiv n 17 (chkDiv n 19
  (chkDiv n 23 (chkDiv n 29 (chkDiv n 31 (chkDiv n 37 (chkDiv n 41 (chkDiv n 43 (chkDiv n 47
  (chkDiv n 53 (chkDiv n 59 (chkDiv n 61 (chkDiv n 67 (chkDiv n 71 (chkDiv n 73 (chkDiv n 79
  (chkDiv n 83 (chkDiv n 89 (chkDiv n 97 (chkDiv n 101 true))))))))))))))))))))))))

private lemma isCandOdd_of_prime {p : ℕ} (hp : p.Prime) : isCandOdd p = true := by
  unfold isCandOdd
  repeat apply chkDiv_eq_true_of_prime hp (by omega)
  rfl

-- 4-ary MSB-first trie of depth d covering [0, 4^d)
inductive Trie
  | empty : Trie
  | leaf (val : ℕ) : Trie
  | node (c0 c1 c2 c3 : Trie) : Trie

def Trie.WF : ℕ → Trie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | d + 1, .node c0 c1 c2 c3 => c0.WF d ∧ c1.WF d ∧ c2.WF d ∧ c3.WF d
  | _, _ => False

def Trie.single : ℕ → ℕ → ℕ → Trie
  | 0, _, v => .leaf v
  | d + 1, k, v =>
    let s := Nat.pow 4 d
    let q := Nat.div k s
    let r := Nat.mod k s
    let sub := Trie.single d r v
    match q with
    | 0 => .node sub .empty .empty .empty
    | 1 => .node .empty sub .empty .empty
    | 2 => .node .empty .empty sub .empty
    | _ => .node .empty .empty .empty sub

def Trie.add : Trie → Trie → Trie
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (Nat.add a b)
  | .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    .node (a0.add b0) (a1.add b1) (a2.add b2) (a3.add b3)
  | t, _ => t

def Trie.lookup : ℕ → ℕ → Trie → ℕ
  | _, _, .empty => 0
  | 0, _, .leaf v => v
  | d + 1, r, .node c0 c1 c2 c3 =>
    let s := Nat.pow 4 d
    let q := Nat.div r s
    let rem := Nat.mod r s
    match q with
    | 0 => c0.lookup d rem
    | 1 => c1.lookup d rem
    | 2 => c2.lookup d rem
    | _ => c3.lookup d rem
  | _, _, _ => 0

private lemma Trie.wf_single (d k v : ℕ) : (Trie.single d k v).WF d := by
  induction d generalizing k with
  | zero => trivial
  | succ d ih =>
    simp only [single]
    cases hq : Nat.div k (Nat.pow 4 d) with
    | zero => exact ⟨ih _, by simp [WF], by simp [WF], by simp [WF]⟩
    | succ q1 =>
      cases q1 with
      | zero => exact ⟨by simp [WF], ih _, by simp [WF], by simp [WF]⟩
      | succ q2 =>
        cases q2 with
        | zero => exact ⟨by simp [WF], by simp [WF], ih _, by simp [WF]⟩
        | succ _ => exact ⟨by simp [WF], by simp [WF], by simp [WF], ih _⟩

private lemma Trie.wf_add {d : ℕ} {t1 t2 : Trie} (h1 : t1.WF d) (h2 : t2.WF d) :
    (t1.add t2).WF d := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> simp_all [WF, add]
  | succ d ih =>
    cases t1 <;> cases t2 <;> simp_all [WF, add]

private lemma nat_div (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
private lemma nat_add (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul (a b : ℕ) : Nat.mul a b = a * b := rfl

private lemma Trie.lookup_single {d k r v : ℕ} (hk : k < 4 ^ d) (hr : r < 4 ^ d) :
    (Trie.single d k v).lookup d r = if r = k then v else 0 := by
  induction d generalizing k r with
  | zero =>
    have hk0 : k = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hk0; subst hr0; rfl
  | succ d ih =>
    have hs : 0 < 4 ^ d := by positivity
    have hqk : k / 4 ^ d < 4 := by
      rw [Nat.div_lt_iff_lt_mul hs]; simpa [pow_succ'] using hk
    have hqr : r / 4 ^ d < 4 := by
      rw [Nat.div_lt_iff_lt_mul hs]; simpa [pow_succ'] using hr
    have hrk_iff : r = k ↔ r / 4 ^ d = k / 4 ^ d ∧ r % 4 ^ d = k % 4 ^ d := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hq, hrem⟩
        have h1 := Nat.div_add_mod r (4 ^ d)
        have h2 := Nat.div_add_mod k (4 ^ d)
        rw [hq, hrem] at h1
        omega
    have hrm : r % 4 ^ d < 4 ^ d := Nat.mod_lt r hs
    have hkm : k % 4 ^ d < 4 ^ d := Nat.mod_lt k hs
    simp only [single, nat_div, nat_mod, nat_pow]
    have hqk0 : 0 ≤ k / 4 ^ d := Nat.zero_le _
    have hqr0 : 0 ≤ r / 4 ^ d := Nat.zero_le _
    rcases (by omega : k / 4 ^ d = 0 ∨ k / 4 ^ d = 1 ∨ k / 4 ^ d = 2 ∨ k / 4 ^ d = 3) with
      hkv | hkv | hkv | hkv <;>
    rcases (by omega : r / 4 ^ d = 0 ∨ r / 4 ^ d = 1 ∨ r / 4 ^ d = 2 ∨ r / 4 ^ d = 3) with
      hrv | hrv | hrv | hrv <;>
    simp [hkv, hrv, lookup, nat_div, nat_mod, ih hkm hrm, hrk_iff]

private lemma Trie.lookup_add {d r : ℕ} {t1 t2 : Trie} (h1 : t1.WF d) (h2 : t2.WF d) :
    (t1.add t2).lookup d r = t1.lookup d r + t2.lookup d r := by
  induction d generalizing r t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> simp_all [WF, add, lookup]
  | succ d ih =>
    cases t1 <;> cases t2 <;> simp_all [WF, add, lookup]
    cases Nat.div r (Nat.pow 4 d) with
    | zero => rfl
    | succ q1 =>
      cases q1 with
      | zero => rfl
      | succ q2 =>
        cases q2 with
        | zero => rfl
        | succ _ => rfl

-- Simultaneous trie walk summing step (base + r) (t.lookup d r) over r < 4^d
def sumTrieEmpty (step : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => step base 0
  | d + 1, base =>
    match Nat.ble 20000 base with
    | true => 0
    | false =>
      let s := Nat.pow 4 d
      Nat.add (Nat.add (sumTrieEmpty step d base) (sumTrieEmpty step d (Nat.add base s)))
              (Nat.add (sumTrieEmpty step d (Nat.add base (Nat.mul 2 s)))
                       (sumTrieEmpty step d (Nat.add base (Nat.mul 3 s))))

def sumTrie (step : ℕ → ℕ → ℕ) : ℕ → ℕ → Trie → ℕ
  | 0, base, .empty => step base 0
  | 0, base, .leaf cov => step base cov
  | 0, base, _ => step base 0
  | d + 1, base, .empty => sumTrieEmpty step (d + 1) base
  | d + 1, base, .node c0 c1 c2 c3 =>
    match Nat.ble 20000 base with
    | true => 0
    | false =>
      let s := Nat.pow 4 d
      Nat.add (Nat.add (sumTrie step d base c0) (sumTrie step d (Nat.add base s) c1))
              (Nat.add (sumTrie step d (Nat.add base (Nat.mul 2 s)) c2)
                       (sumTrie step d (Nat.add base (Nat.mul 3 s)) c3))
  | d + 1, base, _ => sumTrieEmpty step (d + 1) base

private lemma sum_range_four_mul (f : ℕ → ℕ) (s : ℕ) :
    ∑ r ∈ Finset.range (4 * s), f r =
      (∑ r ∈ Finset.range s, f r + ∑ r ∈ Finset.range s, f (s + r)) +
      (∑ r ∈ Finset.range s, f (2 * s + r) + ∑ r ∈ Finset.range s, f (3 * s + r)) := by
  have h4 : 4 * s = (s + s) + (s + s) := by omega
  rw [h4, Finset.sum_range_add]
  congr 1
  · exact Finset.sum_range_add f s s
  · rw [Finset.sum_range_add]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_ <;> congr 1 <;> omega

private lemma sumTrieEmpty_eq (step : ℕ → ℕ → ℕ)
    (hzero : ∀ k cov, 20000 ≤ k → step k cov = 0)
    (d base : ℕ) :
    sumTrieEmpty step d base = ∑ r ∈ Finset.range (4 ^ d), step (base + r) 0 := by
  induction d generalizing base with
  | zero => simp [sumTrieEmpty]
  | succ d ih =>
    simp only [sumTrieEmpty]
    cases hb : Nat.ble 20000 base with
    | true =>
      have hge : 20000 ≤ base := Nat.ble_eq.mp hb
      symm
      exact Finset.sum_eq_zero fun r _ => hzero _ _ (by omega)
    | false =>
      have hpow : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [pow_succ']
      rw [hpow, sum_range_four_mul]
      simp only [nat_add, nat_mul, nat_pow, ih]
      congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_ <;>
        congr 1 <;> omega

private lemma sumTrie_eq (step : ℕ → ℕ → ℕ)
    (hzero : ∀ k cov, 20000 ≤ k → step k cov = 0)
    (d base : ℕ) (t : Trie) (ht : t.WF d) :
    sumTrie step d base t =
      ∑ r ∈ Finset.range (4 ^ d), step (base + r) (t.lookup d r) := by
  induction d generalizing base t with
  | zero =>
    cases t with
    | empty => simp [sumTrie, Trie.lookup]
    | leaf v => simp [sumTrie, Trie.lookup]
    | node => exact False.elim ht
  | succ d ih =>
    cases t with
    | empty =>
      simp only [sumTrie, Trie.lookup]
      exact sumTrieEmpty_eq step hzero (d + 1) base
    | leaf _ => exact False.elim ht
    | node c0 c1 c2 c3 =>
      simp only [sumTrie]
      cases hb : Nat.ble 20000 base with
      | true =>
        have hge : 20000 ≤ base := Nat.ble_eq.mp hb
        symm
        exact Finset.sum_eq_zero fun r _ => hzero _ _ (by omega)
      | false =>
        have hpow : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [pow_succ']
        rw [hpow, sum_range_four_mul]
        simp only [nat_add, nat_mul, nat_pow]
        rw [ih base c0 ht.1, ih (base + 4 ^ d) c1 ht.2.1,
            ih (base + 2 * 4 ^ d) c2 ht.2.2.1, ih (base + 3 * 4 ^ d) c3 ht.2.2.2]
        have hs : 0 < 4 ^ d := by positivity
        have h0 : ∀ r ∈ Finset.range (4 ^ d),
            Trie.lookup (d + 1) r (.node c0 c1 c2 c3) = c0.lookup d r := by
          intro r hr
          rw [Finset.mem_range] at hr
          simp [Trie.lookup, nat_div, nat_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
        have h1 : ∀ r ∈ Finset.range (4 ^ d),
            Trie.lookup (d + 1) (4 ^ d + r) (.node c0 c1 c2 c3) = c1.lookup d r := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hd1 : (4 ^ d + r) / 4 ^ d = 1 := by
            rw [Nat.add_div_left r hs, Nat.div_eq_of_lt hr]
          have hm1 : (4 ^ d + r) % 4 ^ d = r := by
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
          simp [Trie.lookup, nat_div, nat_mod, hd1, hm1]
        have h2 : ∀ r ∈ Finset.range (4 ^ d),
            Trie.lookup (d + 1) (2 * 4 ^ d + r) (.node c0 c1 c2 c3) = c2.lookup d r := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hd2 : (2 * 4 ^ d + r) / 4 ^ d = 2 := by
            rw [mul_comm 2, Nat.mul_add_div hs, Nat.div_eq_of_lt hr]
          have hm2 : (2 * 4 ^ d + r) % 4 ^ d = r := by
            rw [mul_comm 2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          simp [Trie.lookup, nat_div, nat_mod, hd2, hm2]
        have h3 : ∀ r ∈ Finset.range (4 ^ d),
            Trie.lookup (d + 1) (3 * 4 ^ d + r) (.node c0 c1 c2 c3) = c3.lookup d r := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hd3 : (3 * 4 ^ d + r) / 4 ^ d = 3 := by
            rw [mul_comm 3, Nat.mul_add_div hs, Nat.div_eq_of_lt hr]
          have hm3 : (3 * 4 ^ d + r) % 4 ^ d = r := by
            rw [mul_comm 3, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          simp [Trie.lookup, nat_div, nat_mod, hd3, hm3]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun r hr => by rw [h0 r hr]
          · refine Finset.sum_congr rfl fun r hr => by rw [h1 r hr, add_assoc]
        · congr 1
          · refine Finset.sum_congr rfl fun r hr => by rw [h2 r hr, add_assoc]
          · refine Finset.sum_congr rfl fun r hr => by rw [h3 r hr, add_assoc]


private def LAM : ℕ := 9600000
private def TARGET_L : ℕ := 693440
private def BUDGET : ℕ := 8906560

private def logWeight (p : ℕ) : ℕ := 16 * Nat.log 2 p

private lemma two_pow_eval_le (p : ℕ) (hp : 1 ≤ p) : 2 ^ logWeight p ≤ p ^ 16 := by
  rw [logWeight, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

private def weightOf (n : ℕ) : ℕ :=
  Nat.sub (Nat.div (Nat.add LAM (Nat.sub n 1)) n) (logWeight n)

private lemma weightOf_eq_zero_of_ge {p : ℕ} (hp : 40000 ≤ p) : weightOf p = 0 := by
  have hlog : 15 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
  have hc : (LAM + (p - 1)) / p < 241 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    unfold LAM
    omega
  unfold weightOf logWeight
  rw [nat_add, nat_sub, nat_div, nat_sub]
  omega


private structure Cover where
  t : Trie
  cost : ℕ

private def Cover.Safe (st : Cover) (S : Finset ℕ) : Prop :=
  st.t.WF 8 ∧ ∑ p ∈ S, st.t.lookup 8 ((p - 1) / 2) ≤ st.cost

private def edgeOK (p q : ℕ) : Bool :=
  (3 ≤ p) && (p < q) && (q < 40000) && (p % 2 == 1) && (q % 2 == 1) && ((q - 1) % p == 0)

private def advance (filt : ℕ → Bool) (st : Cover) (p q : ℕ) : Cover :=
  if edgeOK p q && filt q && isCandOdd q then
    let x := (p - 1) / 2
    let y := (q - 1) / 2
    let c := min (weightOf p - st.t.lookup 8 x) (weightOf q - st.t.lookup 8 y)
    if c == 0 then st else
      ⟨st.t.add ((Trie.single 8 x c).add (Trie.single 8 y c)), st.cost + c⟩
  else st

private def walk (filt : ℕ → Bool) (p : ℕ) : List ℕ → Cover → Cover
  | [], st => st
  | j :: js, st =>
    if weightOf p ≤ st.t.lookup 8 ((p - 1) / 2) then st
    else walk filt p js (advance filt st p (2*p*(j+1)+1))

private def process (filt : ℕ → Bool) (qMax : ℕ) (st : Cover) (k : ℕ) : Cover :=
  let p := 2*k+1
  if filt p && isCandOdd p then
    walk filt p (List.range ((qMax - 2) / (2*p))) st
  else st

private def greedy (filt : ℕ → Bool) (pMax qMax : ℕ) : Cover :=
  (List.range ((pMax - 1) / 2)).foldl (fun st k => process filt qMax st (k + 1)) ⟨.empty, 0⟩

private lemma advance_safe (S : Finset ℕ)
    (hodd : ∀ p ∈ S, p % 2 = 1)
    (hnorm : ∀ p ∈ S, ∀ q ∈ S, ¬ (p ∣ q - 1))
    (hlt : ∀ p ∈ S, p < 40000)
    (filt : ℕ → Bool) (st : Cover) (p q : ℕ) (hs : st.Safe S) :
    (advance filt st p q).Safe S := by
  unfold advance
  split
  next ok =>
    simp [edgeOK, and_assoc] at ok
    obtain ⟨hp, hpq, hq, hpo, hqo, hd, _, _⟩ := ok
    dsimp only
    split
    · exact hs
    · rename_i hne
      dsimp only [Cover.Safe]
      set c := min (weightOf p - st.t.lookup 8 ((p - 1) / 2))
        (weightOf q - st.t.lookup 8 ((q - 1) / 2))
      set e := (Trie.single 8 ((p - 1) / 2) c).add (Trie.single 8 ((q - 1) / 2) c)
      have he : e.WF 8 := Trie.wf_add (Trie.wf_single _ _ _) (Trie.wf_single _ _ _)
      refine ⟨Trie.wf_add hs.1 he, ?_⟩
      have hw : ∀ r ∈ S, e.lookup 8 ((r - 1) / 2) =
          (if r = p then c else 0) + (if r = q then c else 0) := by
        intro r hr
        have hro := hodd r hr
        have hrl := hlt r hr
        unfold e
        rw [Trie.lookup_add (Trie.wf_single _ _ _) (Trie.wf_single _ _ _),
            Trie.lookup_single (by omega) (by omega),
            Trie.lookup_single (by omega) (by omega)]
        have hkp : (r - 1) / 2 = (p - 1) / 2 ↔ r = p := by omega
        have hkq : (r - 1) / 2 = (q - 1) / 2 ↔ r = q := by omega
        simp [hkp, hkq]
      have hterm : ∀ r ∈ S, (st.t.add e).lookup 8 ((r - 1) / 2) =
          st.t.lookup 8 ((r - 1) / 2) + e.lookup 8 ((r - 1) / 2) :=
        fun _ _ => Trie.lookup_add hs.1 he
      have hsum : ∑ r ∈ S, e.lookup 8 ((r - 1) / 2) ≤ c := by
        rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
        · exact absurd (Nat.dvd_of_mod_eq_zero hd) (hnorm p hpS q hqS)
        · simp [hpS, hqS]
        · simp [hpS, hqS]
        · simp [hpS, hqS]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      exact Nat.add_le_add hs.2 hsum
  next => exact hs

private lemma fold_safe {α : Type} (P : Cover → Prop)
    (f : Cover → α → Cover) (hf : ∀ st k, P st → P (f st k))
    (xs : List α) (st : Cover) (hs : P st) : P (xs.foldl f st) := by
  induction xs generalizing st with
  | nil => exact hs
  | cons k ks ih => exact ih _ (hf st k hs)

private lemma greedy_safe (filt : ℕ → Bool) (pMax qMax : ℕ) (S : Finset ℕ)
    (hodd : ∀ p ∈ S, p % 2 = 1)
    (hnorm : ∀ p ∈ S, ∀ q ∈ S, ¬ (p ∣ q - 1))
    (hlt : ∀ p ∈ S, p < 40000) :
    (greedy filt pMax qMax).Safe S := by
  have hw (p : ℕ) (js : List ℕ) (st : Cover) (hs : st.Safe S) :
      (walk filt p js st).Safe S := by
    induction js generalizing st with
    | nil => exact hs
    | cons j js ih =>
      rw [walk]
      split
      · exact hs
      · exact ih _ (advance_safe S hodd hnorm hlt filt st _ _ hs)
  unfold greedy
  refine fold_safe (fun st => st.Safe S) (fun st k => process filt qMax st (k + 1)) ?_ _ _
    ⟨trivial, by simp [Trie.lookup]⟩
  intro st k hs
  unfold process
  dsimp only
  split
  · exact hw _ _ _ hs
  · exact hs

private lemma lam_le_mul_eval_add_weight {p : ℕ} (hp : 1 ≤ p) :
    LAM ≤ p * (logWeight p + weightOf p) := by
  have hceil : LAM ≤ p * ((LAM + (p - 1)) / p) := by
    have hmod := Nat.div_add_mod (LAM + (p - 1)) p
    have hlt := Nat.mod_lt (LAM + (p - 1)) (by omega : 0 < p)
    omega
  have hw : (LAM + (p - 1)) / p ≤ logWeight p + weightOf p := by
    unfold weightOf
    rw [nat_sub, nat_div, nat_add, nat_sub]
    omega
  exact hceil.trans (Nat.mul_le_mul_left p hw)

private lemma digits_ge_13000_of_weight_bound {a : ℕ}
    (ha : AgohGiuga.IsStrongGiuga a)
    (hw : ∑ p ∈ a.primeFactors.filter (· < 40000), weightOf p ≤ BUDGET) :
    13001 ≤ (Nat.digits 10 a).length := by
  obtain ⟨ha1, hsq, hodd, _, hsum_ge⟩ := strongGiuga_props ha
  set S := a.primeFactors
  have hprod : ∏ p ∈ S, p = a := Nat.prod_primeFactors_of_squarefree hsq
  have hw_all : ∑ p ∈ S, weightOf p ≤ BUDGET := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (· < 40000) weightOf).symm
    have hzero : ∑ p ∈ S.filter (fun x => ¬ x < 40000), weightOf p = 0 :=
      Finset.sum_eq_zero fun p hp => weightOf_eq_zero_of_ge (by
        have := (Finset.mem_filter.mp hp).2; omega)
    rw [hsplit, hzero, add_zero]
    exact hw
  have hterm : ∀ p ∈ S, LAM * (a / p) ≤ a * (logWeight p + weightOf p) := by
    intro p hp
    have hp3 : 3 ≤ p := (hodd p hp).2
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hmul : p * (a / p) = a := Nat.mul_div_cancel' hpa
    calc
      LAM * (a / p) ≤ (p * (logWeight p + weightOf p)) * (a / p) :=
        Nat.mul_le_mul_right _ (lam_le_mul_eval_add_weight (by omega))
      _ = (p * (a / p)) * (logWeight p + weightOf p) := by ring
      _ = a * (logWeight p + weightOf p) := by rw [hmul]
  have hsum_ineq : LAM * (a + 1) ≤ a * (∑ p ∈ S, logWeight p + ∑ p ∈ S, weightOf p) := by
    calc
      LAM * (a + 1) ≤ LAM * ∑ p ∈ S, a / p := Nat.mul_le_mul_left _ hsum_ge
      _ = ∑ p ∈ S, LAM * (a / p) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ S, a * (logWeight p + weightOf p) := Finset.sum_le_sum hterm
      _ = a * ∑ p ∈ S, (logWeight p + weightOf p) := (Finset.mul_sum _ _ _).symm
      _ = a * (∑ p ∈ S, logWeight p + ∑ p ∈ S, weightOf p) := by rw [Finset.sum_add_distrib]
  have hlam_lt : LAM < ∑ p ∈ S, logWeight p + ∑ p ∈ S, weightOf p := by
    have h1 : a * LAM < a * (∑ p ∈ S, logWeight p + ∑ p ∈ S, weightOf p) := by
      have : LAM * (a + 1) = a * LAM + LAM := by ring
      have : 0 < LAM := by decide
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hL_ge : TARGET_L ≤ ∑ p ∈ S, logWeight p := by
    have : LAM - BUDGET = TARGET_L := by decide
    omega
  have hpow2 : 2 ^ TARGET_L ≤ a ^ 16 := by
    calc
      2 ^ TARGET_L ≤ 2 ^ (∑ p ∈ S, logWeight p) := Nat.pow_le_pow_right (by norm_num) hL_ge
      _ = ∏ p ∈ S, 2 ^ logWeight p := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ S, p ^ 16 := Finset.prod_le_prod' fun p hp =>
        two_pow_eval_le p (by have := (hodd p hp).2; omega)
      _ = (∏ p ∈ S, p) ^ 16 := Finset.prod_pow S 16 (fun p => p)
      _ = a ^ 16 := by rw [hprod]
  have h10 : (10 ^ 13000) ^ 16 ≤ 2 ^ TARGET_L := by
    have hstep : 10 ^ 13000 ≤ 2 ^ 43340 := by
      calc
        10 ^ 13000 ≤ 10 ^ 13002 := Nat.pow_le_pow_right (by decide) (by decide)
        _ = (10 ^ 3) ^ 4334 := pow_mul 10 3 4334
        _ ≤ (2 ^ 10) ^ 4334 := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ 43340 := (pow_mul 2 10 4334).symm
    rw [show TARGET_L = 43340 * 16 by rfl, pow_mul]
    exact Nat.pow_le_pow_left hstep _
  have ha_ge : 10 ^ 13000 ≤ a :=
    (Nat.pow_le_pow_iff_left (by norm_num : 16 ≠ 0)).mp (h10.trans hpow2)
  have hlt_dig : 13000 < (Nat.digits 10 a).length :=
    (Nat.lt_digits_length_iff (by norm_num : 1 < 10) a).mpr ha_ge
  omega

private def stepCase (filt : ℕ → Bool) (k cov : ℕ) : ℕ :=
  match Nat.ble 20000 k with
  | true => 0
  | false =>
    match Nat.beq k 0 with
    | true => 0
    | false =>
      let n := Nat.add (Nat.mul 2 k) 1
      match filt n with
      | false => 0
      | true =>
        match isCandOdd n with
        | false => 0
        | true => Nat.sub (weightOf n) cov

private lemma stepCase_zero_ge (filt : ℕ → Bool) (k cov : ℕ) (hk : 20000 ≤ k) :
    stepCase filt k cov = 0 := by
  simp only [stepCase, Nat.ble_eq.mpr hk]

private lemma sum_weight_filter_le (S : Finset ℕ) (filt : ℕ → Bool) (st : Cover)
    (hprime : ∀ p ∈ S, p.Prime)
    (hodd : ∀ p ∈ S, p % 2 = 1 ∧ 3 ≤ p)
    (hlt : ∀ p ∈ S, p < 40000)
    (hfilt : ∀ p ∈ S, filt p = true)
    (hv : st.Safe S) :
    ∑ p ∈ S, weightOf p ≤ st.cost + sumTrie (stepCase filt) 8 0 st.t := by
  have hpoint : ∀ p ∈ S,
      weightOf p ≤ st.t.lookup 8 ((p - 1) / 2) +
        stepCase filt ((p - 1) / 2) (st.t.lookup 8 ((p - 1) / 2)) := by
    intro p hp
    have hpo := hodd p hp
    have hplt := hlt p hp
    have hk_lt : (p - 1) / 2 < 20000 := by omega
    have hk_ne0 : (p - 1) / 2 ≠ 0 := by omega
    have hble : Nat.ble 20000 ((p - 1) / 2) = false := by
      cases h : Nat.ble 20000 ((p - 1) / 2) with
      | false => rfl
      | true => have := Nat.ble_eq.mp h; omega
    have hbeq : Nat.beq ((p - 1) / 2) 0 = false := by
      cases h : Nat.beq ((p - 1) / 2) 0 with
      | false => rfl
      | true => exact absurd (Nat.beq_eq.mp h) hk_ne0
    have hn_eq : Nat.add (Nat.mul 2 ((p - 1) / 2)) 1 = p := by
      rw [nat_add, nat_mul]; omega
    have hstep : stepCase filt ((p - 1) / 2) (st.t.lookup 8 ((p - 1) / 2)) =
        weightOf p - st.t.lookup 8 ((p - 1) / 2) := by
      unfold stepCase
      rw [hble, hbeq]
      dsimp only
      rw [hn_eq, hfilt p hp, isCandOdd_of_prime (hprime p hp), nat_sub]
    rw [hstep]
    omega
  have h1 : ∑ p ∈ S, weightOf p ≤
      ∑ p ∈ S, st.t.lookup 8 ((p - 1) / 2) +
      ∑ p ∈ S, stepCase filt ((p - 1) / 2) (st.t.lookup 8 ((p - 1) / 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpoint
  have h2 : ∑ p ∈ S, st.t.lookup 8 ((p - 1) / 2) ≤ st.cost :=
    hv.2
  have h3 : ∑ p ∈ S, stepCase filt ((p - 1) / 2) (st.t.lookup 8 ((p - 1) / 2)) ≤
      sumTrie (stepCase filt) 8 0 st.t := by
    rw [sumTrie_eq (stepCase filt) (stepCase_zero_ge filt) 8 0 st.t hv.1]
    have hinj : Set.InjOn (fun p => (p - 1) / 2) (S : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 := (hodd p₁ hp₁).1
      have h2 := (hodd p₂ hp₂).1
      omega
    have himg : S.image (fun p => (p - 1) / 2) ⊆ Finset.range (4 ^ 8) := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have := hlt p hp
      rw [Finset.mem_range]
      omega
    calc
      ∑ p ∈ S, stepCase filt ((p - 1) / 2) (st.t.lookup 8 ((p - 1) / 2))
          = ∑ r ∈ S.image (fun p => (p - 1) / 2), stepCase filt r (st.t.lookup 8 r) :=
        (Finset.sum_image (f := fun r => stepCase filt r (st.t.lookup 8 r))
          (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)).symm
      _ ≤ ∑ r ∈ Finset.range (4 ^ 8), stepCase filt r (st.t.lookup 8 r) :=
        Finset.sum_le_sum_of_subset himg
      _ = ∑ r ∈ Finset.range (4 ^ 8), stepCase filt (0 + r) (st.t.lookup 8 r) := by
        simp_rw [zero_add]
  exact h1.trans (Nat.add_le_add h2 h3)

private def filt1 (n : ℕ) : Bool :=
  Nat.beq (Nat.mod n 3) 2

private def filt2 (n : ℕ) : Bool :=
  match Nat.beq n 3 with
  | true => false
  | false =>
    match Nat.beq n 5 with
    | true => false
    | false =>
      match Nat.beq (Nat.mod n 5) 1 with
      | true => false
      | false => true

private def filt3 (n : ℕ) : Bool :=
  match Nat.beq n 3 with
  | true => false
  | false =>
    match Nat.beq n 5 with
    | true => false
    | false => true

private def boundFor (filt : ℕ → Bool) : Cover → ℕ
  | ⟨t, cost⟩ => cost + sumTrie (stepCase filt) 8 0 t

private lemma boundFor_eq (filt : ℕ → Bool) (st : Cover) :
    boundFor filt st = st.cost + sumTrie (stepCase filt) 8 0 st.t := by
  cases st
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma case1_bound :
    weightOf 3 + (boundFor filt1 (greedy filt1 419 20000)) ≤ BUDGET := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma case2_bound :
    weightOf 5 + (boundFor filt2 (greedy filt2 6173 28000)) ≤ BUDGET := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma case3_bound :
     boundFor filt3 (greedy filt3 3803 28000) ≤ BUDGET := by
  decide +kernel
private theorem digits_ge_13000 (a : ℕ) (ha : AgohGiuga.IsStrongGiuga a) :
    13001 ≤ (Nat.digits 10 a).length := by
  obtain ⟨_, _, hodd, hnorm, _⟩ := strongGiuga_props ha
  apply digits_ge_13000_of_weight_bound ha
  set S := a.primeFactors
  set Slt := S.filter (· < 40000)
  by_cases h3 : 3 ∈ S
  · have h3lt : 3 ∈ Slt := Finset.mem_filter.mpr ⟨h3, by norm_num⟩
    have hsplit : ∑ p ∈ Slt, weightOf p = weightOf 3 + ∑ p ∈ Slt.erase 3, weightOf p :=
      (Finset.add_sum_erase _ _ h3lt).symm
    rw [hsplit]
    have hfilt1 : ∀ p ∈ Slt.erase 3, filt1 p = true := by
      intro p hp
      have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      have hp_S : p ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_S
      have hndvd3 : ¬ (3 ∣ p) := fun h => hp_ne3 (((hp_prime.eq_one_or_self_of_dvd 3 h).resolve_left (by omega)).symm)
      have hndvd_pm1 : ¬ (3 ∣ p - 1) := hnorm 3 h3 p hp_S
      have hmod2 : p % 3 = 2 := by
        have h3p : 3 ≤ p := (hodd p hp_S).2
        have h0 : p % 3 ≠ 0 := fun h => hndvd3 (Nat.dvd_of_mod_eq_zero h)
        have h1 : p % 3 ≠ 1 := fun h => hndvd_pm1 (Nat.dvd_of_mod_eq_zero (by omega))
        omega
      exact Nat.beq_eq.mpr hmod2
    have hle := sum_weight_filter_le (Slt.erase 3) filt1 (greedy filt1 419 20000)
      (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1)
      (fun p hp => hodd p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2)
      hfilt1 (greedy_safe filt1 419 20000 _
          (fun p hp => (hodd p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1).1)
          (fun p hp q hq => hnorm p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1 q (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1)
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2))
    have hbnd := case1_bound
    rw [boundFor_eq] at hbnd
    omega
  · by_cases h5 : 5 ∈ S
    · have h5lt : 5 ∈ Slt := Finset.mem_filter.mpr ⟨h5, by norm_num⟩
      have hsplit : ∑ p ∈ Slt, weightOf p = weightOf 5 + ∑ p ∈ Slt.erase 5, weightOf p :=
        (Finset.add_sum_erase _ _ h5lt).symm
      rw [hsplit]
      have hfilt2 : ∀ p ∈ Slt.erase 5, filt2 p = true := by
        intro p hp
        have hp_ne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
        have hp_S : p ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
        have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hp_S)
        have hndvd_pm1 : ¬ (5 ∣ p - 1) := hnorm 5 h5 p hp_S
        have h3p : 3 ≤ p := (hodd p hp_S).2
        have hmod1 : p % 5 ≠ 1 := fun h => hndvd_pm1 (Nat.dvd_of_mod_eq_zero (by omega))
        unfold filt2
        have hb3 : Nat.beq p 3 = false := by
          cases h : Nat.beq p 3 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) hp_ne3
        have hb5 : Nat.beq p 5 = false := by
          cases h : Nat.beq p 5 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) hp_ne5
        have hbm : Nat.beq (Nat.mod p 5) 1 = false := by
          cases h : Nat.beq (Nat.mod p 5) 1 with
          | false => rfl
          | true => exact absurd (Nat.beq_eq.mp h) hmod1
        rw [hb3, hb5, hbm]
      have hle := sum_weight_filter_le (Slt.erase 5) filt2 (greedy filt2 6173 28000)
        (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1)
        (fun p hp => hodd p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1)
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2)
        hfilt2 (greedy_safe filt2 6173 28000 _
          (fun p hp => (hodd p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1).1)
          (fun p hp q hq => hnorm p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1 q (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1)
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2))
      have hbnd := case2_bound
      rw [boundFor_eq] at hbnd
      omega
    · have hfilt3 : ∀ p ∈ Slt, filt3 p = true := by
        intro p hp
        have hp_S : p ∈ S := (Finset.mem_filter.mp hp).1
        have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hp_S)
        have hp_ne5 : p ≠ 5 := fun h => h5 (h ▸ hp_S)
        unfold filt3
        have hb3 : Nat.beq p 3 = false := by
          cases h : Nat.beq p 3 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) hp_ne3
        have hb5 : Nat.beq p 5 = false := by
          cases h : Nat.beq p 5 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) hp_ne5
        rw [hb3, hb5]
      have hle := sum_weight_filter_le Slt filt3 (greedy filt3 3803 28000)
        (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        (fun p hp => hodd p (Finset.mem_filter.mp hp).1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        hfilt3 (greedy_safe filt3 3803 28000 _
          (fun p hp => (hodd p (Finset.mem_filter.mp hp).1).1)
          (fun p hp q hq => hnorm p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
          (fun p hp => (Finset.mem_filter.mp hp).2))
      have hbnd := case3_bound
      rw [boundFor_eq] at hbnd
      omega


end AgohGiugaGreedy

theorem OMA.solution : type_of% @AgohGiuga.agoh_giuga.variants._13000_le_digits_length_of_isStrongGiuga := by
  intro a ha
  have h := AgohGiugaGreedy.digits_ge_13000 a ha
  omega
