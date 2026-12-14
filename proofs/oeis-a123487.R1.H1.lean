import OMAReductions.R_oeis_a123487_R1
import Mathlib.Tactic

/-!
# Proof of reduction step oeis-a123487.R1.H1

Certifies `∀ p : ℕ, p.Prime → p ≤ 53 → ∃ q : ℕ, q.Prime ∧ ((q ^ p - 1) / (q - 1)).Prime`
using a verified recursive Pocklington primality checker (`q7`) evaluated on all
16 primes `p ≤ 53` via `decide +kernel`.
-/

namespace OMA.Proof.oeis_a123487_R1_H1

private def q0 (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := q0 b (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * (b % m)) % m

private lemma q1 (b e m : ℕ) : q0 b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [q0]
    split_ifs with he0 hmod
    · subst he0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      simp [Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_add, pow_one]
      simp [Nat.mul_mod]

private def q2 (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n ≤ 1000000) &&
    (List.range 1001).all (fun d => decide (d < 2) || decide (n < d * d) || n % d != 0)

private lemma q3 {n : ℕ} (h : q2 n = true) : Nat.Prime n := by
  simp only [q2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hn2, hnM⟩, hall⟩
  by_contra hnp
  let m := n.minFac
  have hm_pr : m.Prime := Nat.minFac_prime (by omega)
  have hm_sq : m * m ≤ n := by simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : m < 1001 := by nlinarith
  have hm2 : ¬ m < 2 := by have := hm_pr.two_le; omega
  rcases hall m hm_lt with (hlt | hgt) | hmod
  · exact hm2 hlt
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private inductive PockCert where
  | small (p : ℕ)
  | node (n a : ℕ) (facs : List (PockCert × ℕ))

private def PockCert.val : PockCert → ℕ
  | .small p => p
  | .node n _ _ => n

mutual
  private def PockCert.weight : PockCert → ℕ
    | .small _ => 1
    | .node _ _ facs => 1 + q4 facs

  private def q4 : List (PockCert × ℕ) → ℕ
    | [] => 0
    | (c, _) :: rest => c.weight + q4 rest
end

private lemma q5 {c : PockCert} {e : ℕ} {l : List (PockCert × ℕ)}
    (hmem : (c, e) ∈ l) : c.weight ≤ q4 l := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rcases x with ⟨c', e'⟩
    rcases List.mem_cons.mp hmem with h | h
    · cases h; simp [q4]
    · have := ih h; simp [q4]; omega

private def q6 : List (PockCert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.val ^ e * q6 rest

mutual
  private def q7 : PockCert → Bool
    | .small p => q2 p
    | .node n a facs =>
      let F := q6 facs
      decide (2 ≤ n) && decide (1 < a) && decide (a < n) &&
        (q0 a (n - 1) n == 1) &&
        decide (n < F * F) && ((n - 1) % F == 0) &&
        q8 0 n a facs

  private def q8 (prev n a : ℕ) : List (PockCert × ℕ) → Bool
    | [] => true
    | (c, e) :: rest =>
      decide (prev < c.val) && decide (0 < e) && q7 c &&
        (Nat.gcd (q0 a ((n - 1) / c.val) n - 1) n == 1) &&
        q8 c.val n a rest
end

private lemma q9 {q e ord k : ℕ} (hq : q.Prime)
    (hdvd : q ^ e ∣ ord * k) (hndvd : ¬ q ^ e ∣ ord) : q ∣ k := by
  induction e generalizing ord with
  | zero => simp at hndvd
  | succ e ih =>
    by_cases hq_ord : q ∣ ord
    · rcases hq_ord with ⟨ord', rfl⟩
      have h1 : q ^ e ∣ ord' * k := by
        rw [pow_succ', mul_assoc] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hq.pos hdvd
      have h2 : ¬ q ^ e ∣ ord' := by
        intro h
        apply hndvd
        rw [pow_succ']
        exact Nat.mul_dvd_mul_left q h
      exact ih h1 h2
    · have hcop : Nat.Coprime q ord := hq.coprime_iff_not_dvd.mpr hq_ord
      have hq_pow : q ∣ q ^ (e + 1) := dvd_pow_self q (Nat.succ_ne_zero e)
      exact hcop.dvd_of_dvd_mul_left (dvd_trans hq_pow hdvd)

private lemma q10 {n p : ℕ} (hpn : p ∣ n) (x : ℕ) :
    (x : ZMod p) = ((x % n : ℕ) : ZMod p) := by
  conv_lhs => rw [← Nat.div_add_mod x n]
  push_cast
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
  simp [hn0]

private lemma q11 {n a p q e : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) (hn2 : 2 ≤ n) (hpa : a ^ (n - 1) % n = 1)
    (hq : q.Prime) (he : 0 < e) (hqe : q ^ e ∣ n - 1)
    (hgcd : Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1) :
    q ^ e ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hapow : (a : ZMod p) ^ (n - 1) = 1 := by
    calc (a : ZMod p) ^ (n - 1)
        = ((a ^ (n - 1) : ℕ) : ZMod p) := by push_cast; rfl
      _ = ((a ^ (n - 1) % n : ℕ) : ZMod p) := q10 hpn _
      _ = 1 := by rw [hpa]; simp
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hpow0 : (a : ZMod p) ^ (n - 1) = 0 := by rw [h0]; exact zero_pow (by omega)
    rw [hapow] at hpow0
    exact one_ne_zero hpow0
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha0
  have hu : u ^ (n - 1) = 1 := by
    ext
    simpa [u] using hapow
  have hord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu
  have hqe_ord : q ^ e ∣ orderOf u := by
    by_contra hndvd
    rcases hord_dvd with ⟨k, hk⟩
    have hqk : q ∣ k := q9 hq (hk ▸ hqe) hndvd
    rcases hqk with ⟨k', rfl⟩
    have hq_dvd_nm1 : q ∣ n - 1 := dvd_trans (dvd_pow_self q (by omega)) hqe
    have hdiv : (n - 1) / q = orderOf u * k' := by
      have hmul : q * ((n - 1) / q) = q * (orderOf u * k') := by
        rw [Nat.mul_div_cancel' hq_dvd_nm1, hk]; ring
      exact Nat.mul_left_cancel hq.pos hmul
    have hu_div : u ^ ((n - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have ha_div : (a : ZMod p) ^ ((n - 1) / q) = 1 := by
      simpa [u] using congrArg Units.val hu_div
    set x := a ^ ((n - 1) / q) % n
    have hx_zmod : (x : ZMod p) = 1 := by
      rw [← q10 hpn, Nat.cast_pow, ha_div]
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      rw [hx0, Nat.cast_zero] at hx_zmod
      exact zero_ne_one hx_zmod
    have hpx1 : p ∣ x - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hx_ne0),
        hx_zmod, Nat.cast_one, sub_self]
    have hp_dvd_gcd : p ∣ Nat.gcd (x - 1) n := Nat.dvd_gcd hpx1 hpn
    rw [hgcd] at hp_dvd_gcd
    exact hp.not_dvd_one hp_dvd_gcd
  have hord_p1 : orderOf u ∣ p - 1 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] using
      orderOf_dvd_card (x := u)
  exact dvd_trans hqe_ord hord_p1

private lemma q12 {prev n a : ℕ} {l : List (PockCert × ℕ)}
    (h : q8 prev n a l = true) : ∀ y ∈ l, prev < y.1.val := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [q8, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hprev, _⟩, _⟩, _⟩, hrest⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hprev
    · exact Nat.lt_trans hprev (ih hrest y hy')

private lemma q13 {prev n a : ℕ} {l : List (PockCert × ℕ)}
    (IH : ∀ y ∈ l, q7 y.1 = true → y.1.val.Prime)
    (h : q8 prev n a l = true) : ∀ y ∈ l, y.1.val.Prime := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [q8, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨_, _⟩, hchk⟩, _⟩, hrest⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact IH (c, e) List.mem_cons_self hchk
    · exact ih (fun z hz => IH z (List.mem_cons_of_mem _ hz)) hrest y hy'

private lemma q14 {q : ℕ} (hq : q.Prime) {l : List (PockCert × ℕ)}
    (hpr : ∀ y ∈ l, y.1.val.Prime)
    (hlt : ∀ y ∈ l, q < y.1.val) : Nat.Coprime q (q6 l) := by
  induction l with
  | nil => simp [q6]
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    dsimp [q6]
    have hc_pr : c.val.Prime := hpr (c, e) List.mem_cons_self
    have hqc : Nat.Coprime q c.val := by
      refine hq.coprime_iff_not_dvd.mpr fun hd => ?_
      have hqlt : q < c.val := hlt (c, e) List.mem_cons_self
      rcases hc_pr.eq_one_or_self_of_dvd q hd with h1 | h2
      · exact hq.ne_one h1
      · omega
    exact (hqc.pow_right e).mul_right
      (ih (fun y hy => hpr y (List.mem_cons_of_mem _ hy))
        (fun y hy => hlt y (List.mem_cons_of_mem _ hy)))

private lemma q15 {n a p prev : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) (hn2 : 2 ≤ n) (hpa : a ^ (n - 1) % n = 1) :
    ∀ l : List (PockCert × ℕ),
      (∀ y ∈ l, q7 y.1 = true → y.1.val.Prime) →
      q8 prev n a l = true →
      q6 l ∣ n - 1 →
      q6 l ∣ p - 1 := by
  intro l
  induction l generalizing prev with
  | nil =>
    intro _ _ _
    simp [q6]
  | cons x xs ih =>
    intro IH hcf hdvd
    rcases x with ⟨c, e⟩
    have hcf' := hcf
    simp only [q8, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcf'
    rcases hcf' with ⟨⟨⟨⟨_, he⟩, hchk⟩, hgcd⟩, hrest⟩
    have hc_pr : c.val.Prime := IH (c, e) List.mem_cons_self hchk
    have hdvd_split : c.val ^ e ∣ n - 1 ∧ q6 xs ∣ n - 1 := by
      dsimp [q6] at hdvd
      exact ⟨dvd_trans (dvd_mul_right _ _) hdvd, dvd_trans (dvd_mul_left _ _) hdvd⟩
    rw [q1] at hgcd
    have hce_p1 : c.val ^ e ∣ p - 1 :=
      q11 hp hpn hn2 hpa hc_pr he hdvd_split.1 hgcd
    have hxs_p1 : q6 xs ∣ p - 1 :=
      ih (fun y hy => IH y (List.mem_cons_of_mem _ hy)) hrest hdvd_split.2
    have hcop : Nat.Coprime (c.val ^ e) (q6 xs) :=
      (q14 hc_pr
        (q13 (fun y hy => IH y (List.mem_cons_of_mem _ hy)) hrest)
        (q12 hrest)).pow_left e
    dsimp [q6]
    exact hcop.mul_dvd_of_dvd_of_dvd hce_p1 hxs_p1

private lemma q16 :
    ∀ m (c : PockCert), c.weight ≤ m → q7 c = true → c.val.Prime := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c hw hchk
    cases c with
    | small p =>
      rw [PockCert.weight] at hw
      dsimp [PockCert.val]
      exact q3 hchk
    | node n a facs =>
      simp only [q7, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hn2, ha1⟩, han⟩, hpa⟩, hFF⟩, hFdvd⟩, hcf⟩
      rw [q1] at hpa
      have hFdvd' : q6 facs ∣ n - 1 := Nat.dvd_of_mod_eq_zero hFdvd
      by_contra hnp
      dsimp [PockCert.val] at hnp
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp_sq : p * p ≤ n := by
        simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
      have IH_facs : ∀ y ∈ facs, q7 y.1 = true → y.1.val.Prime := by
        intro y hy hy_chk
        have hlt : y.1.weight < (PockCert.node n a facs).weight := by
          have := q5 hy
          rw [PockCert.weight]
          omega
        exact ih y.1.weight (Nat.lt_of_lt_of_le hlt hw) y.1 le_rfl hy_chk
      have hFp1 : q6 facs ∣ p - 1 :=
        q15 hp hpn hn2 hpa facs IH_facs hcf hFdvd'
      have hp2 : 2 ≤ p := hp.two_le
      have hF_le : q6 facs ≤ p - 1 := Nat.le_of_dvd (by omega) hFp1
      have hFp : q6 facs < p := by omega
      nlinarith

private lemma q17 {c : PockCert} (h : q7 c = true) : c.val.Prime :=
  q16 c.weight c le_rfl h

private def q18 : List (ℕ × ℕ × PockCert) :=
[
  (2, 2, (.small 3)),
  (3, 2, (.small 7)),
  (5, 2, (.small 31)),
  (7, 2, (.small 127)),
  (11, 5, (.node 12207031 6 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 11), 1), ((.small 71), 1)])),
  (13, 2, (.small 8191)),
  (17, 2, (.small 131071)),
  (19, 2, (.small 524287)),
  (23, 113, (.node 1484520425576434196455942238665054573307722183 5 [((.small 2), 1), ((.small 3), 1), ((.small 19), 1), ((.small 23), 1), ((.small 113), 1), ((.small 617), 1), ((.node 555085255645420259 2 [((.small 2), 1), ((.small 11), 1), ((.small 2837), 1), ((.node 8893601686247 5 [((.small 2), 1), ((.small 100411), 1), ((.node 44285993 3 [((.small 2), 3), ((.node 5535749 2 [((.small 2), 2), ((.node 1383937 5 [((.small 2), 9), ((.small 3), 1)]), 1)]), 1)]), 1)]), 1)]), 1)])),
  (29, 151, (.node 10333327940128053377465393536117755205850522803739374960650929 3 [((.small 2), 4), ((.small 13), 1), ((.small 19), 1), ((.small 29), 1), ((.small 43), 1), ((.small 151), 1), ((.small 701), 1), ((.small 743), 1), ((.small 877), 1), ((.small 1499), 1), ((.small 18131), 1), ((.node 7960598843 2 [((.small 2), 1), ((.small 7), 1), ((.node 568614203 2 [((.small 2), 1), ((.small 13), 1), ((.node 21869777 3 [((.small 2), 4), ((.node 1366861 6 [((.small 2), 2), ((.small 3), 1), ((.small 5), 1), ((.small 11), 1), ((.small 19), 1)]), 1)]), 1)]), 1)]), 1)])),
  (31, 2, (.node 2147483647 7 [((.small 2), 1), ((.small 3), 2), ((.small 7), 1), ((.small 11), 1), ((.small 31), 1), ((.small 151), 1)])),
  (37, 61, (.node 19013087418896543607659206142267856546797091624826498592389251997 6 [((.small 2), 2), ((.small 3), 2), ((.small 7), 1), ((.small 13), 1), ((.small 19), 1), ((.small 31), 1), ((.small 37), 1), ((.small 61), 1), ((.small 73), 1), ((.small 97), 1), ((.small 181), 1), ((.small 523), 1), ((.small 1861), 1), ((.small 8677), 1), ((.small 45289), 1), ((.small 145477), 1)])),
  (41, 53, (.node 953470608251114628059528312260750980775135610852327164630237682734201 13 [((.small 2), 3), ((.small 3), 3), ((.small 5), 2), ((.small 11), 1), ((.small 17), 1), ((.small 41), 1), ((.small 53), 1), ((.small 61), 1), ((.small 131), 1), ((.small 281), 1), ((.small 2011), 1), ((.small 3851), 1), ((.small 5581), 1), ((.small 232073), 1), ((.node 45110321 3 [((.small 2), 4), ((.small 5), 1), ((.small 569), 1)]), 1)])),
  (43, 89, (.node 7573342771994130615522569017449106969771683171811814657814243611224093474194720211 15 [((.small 2), 1), ((.small 3), 3), ((.small 5), 1), ((.small 7), 2), ((.small 43), 1), ((.small 89), 1), ((.small 127), 1), ((.small 373), 1), ((.small 4327), 1), ((.small 8011), 1), ((.small 8443), 1), ((.small 31333), 1), ((.small 329617), 1), ((.node 1491001 11 [((.small 2), 3), ((.small 3), 1), ((.small 5), 3)]), 1), ((.node 6815459113 5 [((.small 2), 3), ((.small 3), 1), ((.small 7), 1), ((.small 11), 1), ((.small 191), 1)]), 1)])),
  (47, 5, (.node 177635683940025046467781066894531 3 [((.small 2), 1), ((.small 3), 1), ((.small 5), 1), ((.small 47), 1), ((.small 8971), 1), ((.node 332207361361 13 [((.small 2), 4), ((.small 3), 2), ((.small 5), 1), ((.small 7), 1), ((.small 23), 1), ((.small 293), 1)]), 1)])),
  (53, 307, (.node 2150861638474746717256814575971127873852220918080306308066957202841960887902013065901173841231460262440029802115429045163170739001 3 [((.small 2), 3), ((.small 7), 1), ((.small 11), 1), ((.small 53), 1), ((.small 131), 1), ((.small 307), 1), ((.small 4967), 1), ((.small 237901), 1), ((.node 174275219 6 [((.small 2), 1), ((.small 13), 1), ((.node 6702893 2 [((.small 2), 2), ((.small 7), 1), ((.small 239389), 1)]), 1)]), 1), ((.node 4008782810908082357879 7 [((.small 2), 1), ((.small 7), 1), ((.small 13), 2), ((.small 19), 1), ((.node 89175219355520807 5 [((.small 2), 1), ((.small 971), 1), ((.node 2755661 2 [((.small 2), 2), ((.small 5), 1), ((.small 211), 1)]), 1)]), 1)]), 1), ((.node 20390887542170848365521 31 [((.small 2), 4), ((.small 5), 1), ((.small 11), 1), ((.small 13), 1), ((.small 199), 1), ((.node 8956885626634417 5 [((.small 2), 4), ((.small 3), 1), ((.small 1949), 1), ((.small 206203), 1)]), 1)]), 1)]))
]

private def q19 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private lemma q20 :
    (List.range 54).all (fun k =>
      decide (k ∈ q19) || decide (k < 2) ||
        ([2, 3, 5, 7].any (fun d => decide (d < k) && (k % d == 0)))) = true := by
  decide +kernel

private lemma q21 :
    (q19.all (fun p => q18.any (fun e => e.1 == p))) &&
    (q18.all (fun e =>
      q2 e.2.1 &&
        decide (e.2.2.val = (e.2.1 ^ e.1 - 1) / (e.2.1 - 1)) &&
        q7 e.2.2)) = true := by
  decide +kernel

private lemma q22 : ∀ p : ℕ, p.Prime → p ≤ 53 → ∃ q : ℕ, q.Prime ∧ ((q ^ p - 1) / (q - 1)).Prime := by
  intro p hp hp53
  have hp_mem : p ∈ q19 := by
    have h1 := q20
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 p (by omega) with (hmem | hlt) | ⟨d, _, hd_lt, hd_dvd⟩
    · exact hmem
    · have := hp.two_le; omega
    · exfalso
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_dvd) with rfl | rfl
      · simp_all
      · omega
  have h2 := q21
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h2
  rcases h2.1 p hp_mem with ⟨⟨p', q, c⟩, hmem, hp_eq⟩
  dsimp at hp_eq
  subst hp_eq
  rcases h2.2 ⟨p', q, c⟩ hmem with ⟨⟨hq, hval⟩, hchk⟩
  refine ⟨q, q3 hq, ?_⟩
  rw [← hval]
  exact q17 hchk

end OMA.Proof.oeis_a123487_R1_H1

theorem OMA.solution : OMA.R_oeis_a123487_R1.H1 := OMA.Proof.oeis_a123487_R1_H1.q22
