import OMAReductions.R_oeis_a380386_R1

namespace A380386H1

/-- Trial division by odd numbers `d, d + 2, ...` with structural fuel. -/
def noOddDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (p < d * d)
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d = 0 then false
    else noOddDiv p fuel (d + 2)

/-- Fast deterministic primality checker for `p < 10^6`. -/
def isPrimeSmall (p : ℕ) : Bool :=
  decide (p = 2) || (decide (3 ≤ p) && decide (p % 2 = 1) && noOddDiv p 500 3)

lemma noOddDiv_sound (p fuel d : ℕ) (hd : Odd d) (hd3 : 3 ≤ d)
    (h : noOddDiv p fuel d = true) :
    ∀ k : ℕ, d ≤ k → Odd k → k * k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero =>
    simp only [noOddDiv, decide_eq_true_eq] at h
    intro k hdk _ hkp _
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | succ fuel ih =>
    simp only [noOddDiv] at h
    by_cases h1 : p < d * d
    · intro k hdk _ hkp _
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h
        intro k hdk hko hkp hkd
        by_cases heq : k = d
        · subst heq
          exact h2 (Nat.mod_eq_zero_of_dvd hkd)
        · have h2le : d + 2 ≤ k := by
            obtain ⟨a, ha⟩ := hd
            obtain ⟨b, hb⟩ := hko
            omega
          exact ih (d + 2) (by obtain ⟨a, ha⟩ := hd; exact ⟨a + 1, by omega⟩) (by omega) h k h2le hko hkp hkd

lemma isPrimeSmall_sound {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  simp only [isPrimeSmall, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨hp3, hpodd⟩, hnod⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hpos : 0 < p := by omega
    have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hmf_sq : p.minFac * p.minFac ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self hpos hnp
    have hmf_ne2 : p.minFac ≠ 2 := by
      intro h2
      rw [h2] at hmf_dvd
      omega
    have hmf_odd : Odd p.minFac := by
      rcases hmf_prime.eq_two_or_odd with h2 | ho
      · exact absurd h2 hmf_ne2
      · exact Nat.odd_iff.mpr ho
    have hmf_ge3 : 3 ≤ p.minFac := by
      have := hmf_prime.two_le
      omega
    exact noOddDiv_sound p 500 3 ⟨1, rfl⟩ (by omega) hnod p.minFac hmf_ge3 hmf_odd hmf_sq hmf_dvd

/-- Structural-fuel tail-recursive modular exponentiation `a ^ e % m`. -/
def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, _, acc => if e == 0 then some acc else none
  | fuel + 1, a, e, m, acc =>
    if e == 0 then some acc
    else
      let acc' := if e % 2 == 1 then (acc * a) % m else acc
      modPowAux fuel ((a * a) % m) (e / 2) m acc'

def modPowOpt (a e m : ℕ) : Option ℕ :=
  modPowAux 700 (a % m) e m (1 % m)

lemma modPowAux_sound (fuel a e m acc r : ℕ) (hacc : acc = acc % m)
    (h : modPowAux fuel a e m acc = some r) :
    r = (acc * a ^ e) % m := by
  induction fuel generalizing a e acc with
  | zero =>
    simp only [modPowAux, beq_iff_eq] at h
    by_cases he : e = 0
    · rw [if_pos he] at h
      simp only [Option.some.injEq] at h
      subst he; subst h
      simpa using hacc
    · rw [if_neg he] at h; cases h
  | succ fuel ih =>
    simp only [modPowAux, beq_iff_eq] at h
    by_cases he : e = 0
    · rw [if_pos he] at h
      simp only [Option.some.injEq] at h
      subst he; subst h
      simpa using hacc
    · rw [if_neg he] at h
      set acc' := if e % 2 = 1 then (acc * a) % m else acc with hacc'_def
      have hacc' : acc' = acc' % m := by
        rw [hacc'_def]
        split_ifs
        · exact (Nat.mod_mod _ _).symm
        · exact hacc
      have hr := ih ((a * a) % m) (e / 2) acc' hacc' h
      rw [hr]
      have hpow_sq : ((a * a) % m) ^ (e / 2) % m = (a ^ (2 * (e / 2))) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · have hacc_eq : acc' = acc := by simp [hacc'_def, h0]
        rw [hacc_eq, Nat.mul_mod, hpow_sq, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h0, add_zero]
      · have hacc_eq : acc' = (acc * a) % m := by simp [hacc'_def, h1]
        rw [hacc_eq, Nat.mul_mod, Nat.mod_mod, hpow_sq, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h1, pow_add, pow_one, mul_comm (a ^ (2 * (e / 2))) a, ← mul_assoc]

lemma modPowOpt_sound {a e m r : ℕ} (h : modPowOpt a e m = some r) :
    r = a ^ e % m := by
  have hr := modPowAux_sound 700 (a % m) e m (1 % m) r (Nat.mod_mod 1 m).symm h
  rw [hr, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

private lemma coprime_prod_of_forall {x : ℕ} :
    ∀ {l : List ℕ}, (∀ y ∈ l, Nat.Coprime x y) → Nat.Coprime x l.prod
  | [], _ => Nat.coprime_one_right x
  | y :: ys, h =>
    Nat.Coprime.mul_right (h y (by simp)) (coprime_prod_of_forall fun z hz => h z (by simp [hz]))

private lemma prod_dvd_of_nodup_primes {d : ℕ} :
    ∀ {qs : List (ℕ × ℕ)},
      (qs.map Prod.fst).Nodup →
      (∀ qe ∈ qs, qe.1.Prime) →
      (∀ qe ∈ qs, qe.1 ^ qe.2 ∣ d) →
      (qs.map fun qe => qe.1 ^ qe.2).prod ∣ d
  | [], _, _, _ => one_dvd d
  | (q, e) :: tl, hnd, hpr, hdvd => by
    simp only [List.map_cons, List.nodup_cons, List.prod_cons] at hnd ⊢
    have hq : q.Prime := hpr (q, e) (by simp)
    have hqe : q ^ e ∣ d := hdvd (q, e) (by simp)
    have htl : (tl.map fun qe => qe.1 ^ qe.2).prod ∣ d :=
      prod_dvd_of_nodup_primes hnd.2
        (fun x hx => hpr x (by simp [hx]))
        (fun x hx => hdvd x (by simp [hx]))
    have hcop : Nat.Coprime (q ^ e) (tl.map fun qe => qe.1 ^ qe.2).prod := by
      apply coprime_prod_of_forall
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨⟨q', e'⟩, hmem, rfl⟩ := hy
      have hq' : q'.Prime := hpr (q', e') (by simp [hmem])
      have hne : q ≠ q' := by
        intro heq
        subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(q, e'), hmem, rfl⟩)
      exact ((Nat.coprime_primes hq hq').mpr hne).pow e e'
    exact hcop.mul_dvd_of_dvd_of_dvd hqe htl

private lemma mem_pow_dvd_prod :
    ∀ {qs : List (ℕ × ℕ)} {qe : ℕ × ℕ}, qe ∈ qs →
      qe.1 ^ qe.2 ∣ (qs.map fun x => x.1 ^ x.2).prod
  | [], _, h => by simp at h
  | x :: tl, qe, h => by
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.prod_cons]
    rcases h with rfl | htl
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (mem_pow_dvd_prod htl) _

/-- Pocklington's primality criterion. -/
lemma prime_of_pocklington (p a F : ℕ) (qs : List (ℕ × ℕ))
    (hp : 1 < p)
    (hF_eq : F = (qs.map fun qe => qe.1 ^ qe.2).prod)
    (hF_dvd : (p - 1) % F = 0)
    (hF_sq : p < F * F)
    (hnd : (qs.map Prod.fst).Nodup)
    (hprimes : ∀ qe ∈ qs, qe.1.Prime)
    (hfermat : a ^ (p - 1) % p = 1)
    (hgcd : ∀ qe ∈ qs, Nat.gcd (a ^ ((p - 1) / qe.1) % p - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  have hp_pos : 0 < p := by omega
  set r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self hp_pos hnp
  have : Fact r.Prime := ⟨hr⟩
  have hfermat_r : (a : ZMod r) ^ (p - 1) = 1 := by
    have hmodp : a ^ (p - 1) ≡ 1 [MOD p] := by
      change a ^ (p - 1) % p = 1 % p
      rw [hfermat, Nat.mod_eq_of_lt hp]
    have hmodr : a ^ (p - 1) ≡ 1 [MOD r] := hmodp.of_dvd hrp
    have hz := (ZMod.natCast_eq_natCast_iff (a ^ (p - 1)) 1 r).mpr hmodr
    simpa using hz
  set d := orderOf (a : ZMod r)
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat_r
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hfermat_r
    exact zero_ne_one hfermat_r
  have hd_dvd_r : d ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hFdvd_p1 : F ∣ p - 1 := Nat.dvd_of_mod_eq_zero hF_dvd
  have hqe_dvd_d : ∀ qe ∈ qs, qe.1 ^ qe.2 ∣ d := by
    intro qe hqe
    have hq : qe.1.Prime := hprimes qe hqe
    have hqe_dvd_p1 : qe.1 ^ qe.2 ∣ p - 1 :=
      dvd_trans (mem_pow_dvd_prod hqe) (hF_eq ▸ hFdvd_p1)
    obtain ⟨k, hk⟩ := hd_dvd
    have hqk : ¬ qe.1 ∣ k := by
      intro ⟨k', hk'⟩
      have hdiv_eq : (p - 1) / qe.1 = d * k' := by
        have : p - 1 = qe.1 * (d * k') := by rw [hk, hk']; ring
        rw [this, Nat.mul_div_cancel_left _ hq.pos]
      have hpow1 : (a : ZMod r) ^ ((p - 1) / qe.1) = 1 := by
        rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
      set m := a ^ ((p - 1) / qe.1) % p
      have hgm : Nat.gcd (m - 1) p = 1 := hgcd qe hqe
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0] at hgm
        simp at hgm
        omega
      have hmodr : a ^ ((p - 1) / qe.1) ≡ m [MOD r] :=
        (Nat.mod_modEq (a ^ ((p - 1) / qe.1)) p).symm.of_dvd hrp
      have hmz : (m : ZMod r) = 1 := by
        have hz := (ZMod.natCast_eq_natCast_iff (a ^ ((p - 1) / qe.1)) m r).mpr hmodr
        push_cast at hz
        rw [← hz, hpow1]
      have hm1 : 1 ≡ m [MOD r] :=
        (ZMod.natCast_eq_natCast_iff 1 m r).mp (by simpa using hmz.symm)
      have hrdvd1 : r ∣ m - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hm1
      have hrdvd_gcd : r ∣ Nat.gcd (m - 1) p := Nat.dvd_gcd hrdvd1 hrp
      rw [hgm] at hrdvd_gcd
      exact hr.not_dvd_one hrdvd_gcd
    have hcop : Nat.Coprime (qe.1 ^ qe.2) k :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqk).pow_left qe.2
    exact hcop.dvd_of_dvd_mul_right (hk ▸ hqe_dvd_p1)
  have hFd : F ∣ d := by
    rw [hF_eq]
    exact prod_dvd_of_nodup_primes hnd hprimes hqe_dvd_d
  have hFr : F ∣ r - 1 := dvd_trans hFd hd_dvd_r
  have hFr_le : F ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hFr
  have hF_lt_r : F < r := by have := hr.two_le; omega
  have : F * F < r * r := Nat.mul_lt_mul_of_lt_of_lt hF_lt_r hF_lt_r
  omega

/-- Two-level immutable lookup table (chunks of 32) for fast kernel indexing. -/
def lookup (tbl : List (List ℕ)) (idx : ℕ) : ℕ :=
  (tbl.getD (idx / 32) []).getD (idx % 32) 0

inductive DagStep where
  | small
  | pock (a : ℕ) (qs : List (ℕ × ℕ))

def checkPock (tbl : List (List ℕ)) (bound p a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  let resolved := qs.map fun qe => (lookup tbl qe.1, qe.2)
  let F := (resolved.map fun qe => qe.1 ^ qe.2).prod
  decide (1 < p) &&
  qs.all (fun qe => decide (qe.1 < bound)) &&
  decide (resolved.map Prod.fst).Nodup &&
  decide (0 < F) &&
  decide ((p - 1) % F = 0) &&
  decide (p < F * F) &&
  (match modPowOpt a (p - 1) p with | some r => decide (r = 1) | none => false) &&
  resolved.all (fun qe =>
    match modPowOpt a ((p - 1) / qe.1) p with
    | some r => decide (Nat.gcd (r - 1) p = 1)
    | none => false)

lemma checkPock_sound (tbl : List (List ℕ)) (bound p a : ℕ) (qs : List (ℕ × ℕ))
    (hprev : ∀ i < bound, (lookup tbl i).Prime)
    (h : checkPock tbl bound p a qs = true) : p.Prime := by
  unfold checkPock at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp1, hlt⟩, hnd⟩, _hFpos⟩, hFdvd⟩, hFsq⟩, hferm⟩, hgcd⟩
  have hprimes : ∀ x ∈ qs.map (fun qe => (lookup tbl qe.1, qe.2)), x.1.Prime := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨qe, hqe, rfl⟩ := hx
    exact hprev qe.1 (hlt qe hqe)
  have hferm' : a ^ (p - 1) % p = 1 := by
    cases hm : modPowOpt a (p - 1) p with
    | none => simp [hm] at hferm
    | some r =>
      simp only [hm, decide_eq_true_eq] at hferm
      have := modPowOpt_sound hm
      omega
  have hgcd' : ∀ x ∈ qs.map (fun qe => (lookup tbl qe.1, qe.2)),
      Nat.gcd (a ^ ((p - 1) / x.1) % p - 1) p = 1 := by
    intro x hx
    have hx' := hgcd x hx
    cases hm : modPowOpt a ((p - 1) / x.1) p with
    | none => simp [hm] at hx'
    | some r =>
      simp only [hm, decide_eq_true_eq] at hx'
      rw [← modPowOpt_sound hm]
      exact hx'
  exact prime_of_pocklington p a _ _ hp1 rfl hFdvd hFsq hnd hprimes hferm' hgcd'

def checkStep (tbl : List (List ℕ)) (bound p : ℕ) : DagStep → Bool
  | DagStep.small => isPrimeSmall p
  | DagStep.pock a qs => checkPock tbl bound p a qs

lemma checkStep_sound (tbl : List (List ℕ)) (bound p : ℕ) (st : DagStep)
    (hprev : ∀ i < bound, (lookup tbl i).Prime)
    (h : checkStep tbl bound p st = true) : p.Prime := by
  cases st with
  | small => exact isPrimeSmall_sound h
  | pock a qs => exact checkPock_sound tbl bound p a qs hprev h

def checkDagAux (tbl : List (List ℕ)) : ℕ → List DagStep → Bool
  | _, [] => true
  | i, st :: rest =>
    checkStep tbl i (lookup tbl i) st && checkDagAux tbl (i + 1) rest

lemma checkDagAux_sound (tbl : List (List ℕ)) (steps : List DagStep) (start : ℕ)
    (hinit : ∀ j < start, (lookup tbl j).Prime)
    (h : checkDagAux tbl start steps = true) :
    ∀ j < start + steps.length, (lookup tbl j).Prime := by
  induction steps generalizing start with
  | nil =>
    simpa using hinit
  | cons st rest ih =>
    simp only [checkDagAux, Bool.and_eq_true] at h
    have hcur : (lookup tbl start).Prime := checkStep_sound tbl start (lookup tbl start) st hinit h.1
    have hnext : ∀ j < start + 1, (lookup tbl j).Prime := by
      intro j hj
      by_cases hjeq : j = start
      · subst hjeq; exact hcur
      · exact hinit j (by omega)
    have hres := ih (start + 1) hnext h.2
    intro j hj
    exact hres j (by simp only [List.length_cons] at hj; omega)

def checkPandigital (n : ℕ) (L : List ℕ) : Bool :=
  decide (L.length = n) && decide L.Nodup && L.all (fun d => decide (d < n)) &&
  match L.getLast? with
  | some d => decide (d ≠ 0)
  | none => false

lemma checkPandigital_sound {n : ℕ} {L : List ℕ} (hn : 1 < n) (h : checkPandigital n L = true) :
    OMA.S_oeis_a380386.IsPandigital n (Nat.ofDigits n L) := by
  unfold checkPandigital at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hlen, hnd⟩, hlt⟩, hlast⟩
  have hlast' : ∀ hne : L ≠ [], L.getLast hne ≠ 0 := by
    intro hne
    rw [List.getLast?_eq_some_getLast hne] at hlast
    simpa using hlast
  unfold OMA.S_oeis_a380386.IsPandigital
  rw [Nat.digits_ofDigits n hn L hlt hlast']
  have hsub : L.toFinset ⊆ Finset.range n := by
    intro d hd
    rw [List.mem_toFinset] at hd
    exact Finset.mem_range.mpr (hlt d hd)
  have hcard : (Finset.range n).card ≤ L.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
  have heq : L.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le hsub hcard
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun d => ?_
  rw [← List.mem_toFinset, heq, Finset.mem_range, List.mem_range]

def checkWitness (tbl : List (List ℕ)) (bound : ℕ) (w : ℕ × List ℕ × DagStep) : Bool :=
  let n := w.1
  let L := w.2.1
  let st := w.2.2
  let k := Nat.ofDigits n L
  decide (2 ≤ n) && checkPandigital n L &&
  if n % 2 == 0 then
    decide (k % (n - 1) = 0) && checkStep tbl bound (k / (n - 1)) st
  else
    decide ((2 * k) % (n - 1) = 0) && checkStep tbl bound ((2 * k) / (n - 1)) st

lemma checkWitness_sound (tbl : List (List ℕ)) (bound : ℕ) (w : ℕ × List ℕ × DagStep)
    (htbl : ∀ i < bound, (lookup tbl i).Prime)
    (h : checkWitness tbl bound w = true) :
    OMA.S_oeis_a380386.Good w.1 (Nat.ofDigits w.1 w.2.1) := by
  unfold checkWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hn2, hpan⟩, hq⟩
  refine ⟨checkPandigital_sound (by omega) hpan, ?_⟩
  unfold OMA.S_oeis_a380386.QuotientPrime
  by_cases he : Even w.1
  · rw [if_pos he]
    have hm : (w.1 % 2 == 0) = true := by
      simp only [beq_iff_eq]
      obtain ⟨m, hm'⟩ := he; omega
    simp only [hm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact ⟨Nat.dvd_of_mod_eq_zero hq.1, checkStep_sound tbl bound _ w.2.2 htbl hq.2⟩
  · rw [if_neg he]
    have hm : (w.1 % 2 == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h0
      exact he (Nat.even_iff.mpr h0)
    simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact ⟨Nat.dvd_of_mod_eq_zero hq.1, checkStep_sound tbl bound _ w.2.2 htbl hq.2⟩


def dagTable : List (List ℕ) := [
  [75329, 6473, 14913793, 702407, 222647, 4099, 157, 19, 61, 31, 7, 2, 211, 8108731, 409, 137, 101, 1743463, 15493, 65537, 257, 3, 41761, 29, 5, 34327, 5501, 991, 29989, 523, 127, 152381],
  [251, 229, 11, 185641, 40841, 53, 4111, 271, 1176469537, 353, 67, 30187, 619256119, 3937230404603, 661, 601, 577, 349, 79, 73, 390001, 313, 13, 425641, 3574533119, 14051, 27764777, 797161, 7639, 7333, 6553, 1019],
  [4422461, 35771, 13007, 1511, 113, 574995877, 3109, 337, 88009573, 131, 647, 223, 51941161, 837931, 12211, 2857, 191, 327412201, 18311, 17351, 2521, 331, 4278255361, 61681, 13487, 41, 6113, 109, 703204309121, 97, 23, 17],
  [139, 9957683, 72277, 3566889966970597, 232846577043840572161, 9133, 3089, 821, 7532124931, 172507579403449211, 277, 1780003, 55117, 46441, 2467, 541, 43, 37, 2549, 281, 12892843, 92251, 199, 71, 10853, 20577939181, 471487, 29604281041250521291043, 946961, 4261, 469253, 5631037],
  [150213543013, 332989, 106808885663, 146681, 1601, 2625641, 20641, 18493, 17581, 241, 1009, 103826101, 579281, 761, 233, 5881, 4091341129, 169639, 7124839, 52147, 1460117, 3851, 3457, 2199253519, 84110461, 158341, 12821, 5839, 631, 1879, 4391645526973, 181],
  [4316489, 18979, 6337, 3037, 89, 87881, 3396249127, 7532880563687, 497170117203343, 571, 179, 1839763, 269481125189, 35571508524949, 167, 6421, 6202687, 148864489, 46557071205773, 128497516527933481, 26849, 14820649, 24767, 9114257, 224251, 8863, 7127, 521, 407853641651286197, 40948079822587250236010333, 5011, 47],
  [48045469, 6630274723, 12347, 644593, 3155927329, 5308417, 5306113, 9227, 8929, 461, 33232924804801, 169553, 1201, 193, 83, 46447, 13283843, 10042585309, 303227829337007801, 389204401, 6377551, 535151, 3391, 389, 731537626051, 563, 379, 10668851, 4804201, 751, 401, 859],
  [4328028093013, 4801, 2938213, 152787077, 52963, 21841, 4759, 4057, 3709, 1157209, 77560776017, 20165801764421, 877531, 877531001, 1755062003, 11681692691969, 91961, 23909861, 3297113, 3951127, 23706763, 237067631, 15773, 21388189, 756192586517314789488787, 3137, 20158363, 84691, 2971, 811, 11597, 4091],
  [29142368480569303, 21881, 1575433, 63017321, 34029353341, 1087, 6652441, 7129, 103, 31401724537, 15468601, 17191, 1925393, 39761, 15737, 10993, 701, 673, 28297, 135995383, 2880170603124053, 297809, 113177, 72577, 68713, 3613, 9403, 13792549970953951, 1249, 4563847, 423746628825757810583848581127700861565685607, 57073],
  [3907, 2126053459843, 750663263212036913027239, 77759706109608479746665633533, 4421, 409305023, 213657222007, 66491, 80986039, 107, 45299521, 7925851, 8681, 3646021, 773, 1198151, 411211, 13291, 3541, 1621, 1861, 188565401138641, 7229, 32096761, 2099, 1238411, 28771, 21491, 2039, 769, 214819392573451, 6397],
  [38190091, 15018571, 2003, 1321981, 17551, 547, 16871, 2349489203, 53069, 3297680477954028312589, 2017, 31824227, 12329914860427, 92657, 1194904673, 43321, 1299631, 644616977, 18446744069414584321, 115903, 22253377, 17449, 6700417, 641, 19192199272577, 217979, 1011422561, 2113, 8925313, 6863, 8455217, 2615329],
  [479, 149, 54384703, 99931565454283, 6542719453422816577, 7673, 1319, 9715859521, 343393, 57697, 37057, 4357, 2729, 289021, 107971, 238662619118369, 52273153, 28097, 10753, 2593, 2417, 1153, 937, 449, 1307, 40679069, 699842703076001, 5227, 280036765431547, 137911, 25577, 719579327989],
  [1240559, 309469, 5669, 1973, 825287, 52361, 55256533905686543, 857, 443, 379421690797, 1213, 308077741, 189823, 22679, 3673, 953, 727, 269449093, 3360467775037033, 13441871100148133, 955458155214035376973371209, 1910916310428070753946742419, 1798860177984568684935305443549841, 5767847, 227, 1032851, 101641, 20693, 1171, 11909, 1289, 13596996771196629406141],
  [173, 27341958001, 5953, 185435951, 13171, 21020917, 12263, 2221, 883, 1279, 7332299803, 827, 148681369, 1747, 20754361, 17909, 5157793, 27073, 6133, 5113, 467, 7487, 1003259, 291448746019, 2914487460191, 314764645700629, 151333837273, 14668471, 15193, 9349, 4789, 3863],
  [1801, 151, 2007697, 62401, 5762985822863, 4356817282084429, 18199, 4258567, 833491, 14293, 12853, 12613, 10369, 5477, 2377, 739, 433, 1231, 406222488439, 5540156540948399849, 3049735135321559366588777991499343, 61623425557, 6581, 20453749, 839, 10057933, 10139, 34499, 4208879, 505065481, 18367, 5510101],
  [356597594732639975017, 1016891, 2033783, 12983670673, 112687, 12846319, 1753, 1332281, 678871, 15923, 12541, 2887, 1217, 419, 293, 817962241, 9815546893, 6517796460670782479, 367781, 2942249, 133601642593, 4059281499675137711, 3637, 163, 23713241, 25793, 1371287071503347, 388133, 66083, 11587, 4637, 1481],
  [19004452657, 49943701582597, 189061, 4167282563, 147707020473928815894343703369, 6403618168573, 457, 5085497, 30512983, 71888587949, 787333, 66135973, 661359731, 25131669779, 76343, 1013, 4729, 1129, 53390411, 24697, 43417327, 13773963625205942289941961589, 37520276915060986797801903368437, 2926581599374756970228548462738087, 2129, 551604349222681, 390067, 943182007, 7643, 8346157, 1993, 853],
  [2219645893, 1598145042961, 1126223781314339980867121, 13513, 2918809, 350431, 40913646267161, 40960001, 40454321, 5021, 2081, 557, 597747428754241, 128653413121, 32941, 700984481, 42521761, 21523361, 51217, 8194721, 14401, 1181, 181603, 20702743, 408767379437801, 134917, 108037, 437280837871, 52473700544521, 12781, 303676561, 45212177],
  [36131245185867635814784593015648683957307663236864868592149169629717865084751, 378239, 44773, 1803553521644860763, 216426422597383291561, 1259, 450393067843421, 48037081, 26605001, 19121, 10631, 881, 135841, 1358411, 2659768739, 1251825476547829, 367, 347165113597, 3557, 1283, 211798114711, 12671, 9579277, 1637, 3643963, 296017, 60103, 2269, 3041, 2437, 143914955231593824825961, 439],
  [72116287, 54519912973, 431, 7986511891, 1693, 3298796957, 1514101, 9157, 3739, 3659, 26172416842386831031, 3307, 344053136881, 7485220045983037, 1069, 399917037031, 1794793457558728068881896380589101991122424128407905197767108407160765177758155523, 3373, 1531, 2592514547891, 2613254664274129, 438668366137, 428698630543, 1429548667, 231923, 594186727, 10397143, 9839, 1723, 381223, 189251, 1197268485042862079],
  [42433, 37693, 32794195186634267, 16879, 22449071, 47751239331533, 433633, 1734533, 457916713, 18749, 10724429, 3433, 1549, 925181, 9009412579, 36037650317, 2666786123459, 3432959, 6865919, 19989080728210540401054547861, 48635399341, 23903412677, 4937, 16912503169, 509879, 56086691, 2347, 2530067, 2053, 6286177, 25144709, 5280388891],
  [686450555831, 7321, 7408853, 177812473, 5334374191, 6135281817629522091709243712520268351, 7253, 14363289973, 206369, 4127381, 13001250151, 499, 1901191, 266521, 236111, 8191, 2791, 997, 709, 347, 103990301985771101185373023587315582110640236881, 14939, 1195121, 2390243, 4780487, 388510178491, 189290001871, 11971, 5231, 113891, 17766997, 592027],
  [750751884516031314661, 5076410591206501, 724121, 718328033, 17002824541111, 322769, 31913462107, 101963, 3459604591, 160591, 13337, 3061, 3677, 1223, 26981827, 138587837293181, 32312585791928909237, 594342819879724594049783437801, 58093513, 41827329361, 149151091, 256757, 2054057, 110919079, 37114411, 2797, 7048441, 7873, 6301, 1091, 307, 2107837],
  [25850512969, 25162941025050539, 4076396446058187319, 15542273886349195044883094616221, 159589, 138251, 119009649697567, 5474443886088083, 1187, 7985026183489, 6469, 1667028890311, 4316774873, 967, 4513, 1303, 291988683777146415621243587818039063487848752001, 61282211, 5515398991, 86311, 3583, 15121, 52040292466647262388141225410561, 1433, 5718266129, 2719, 726299281, 74209, 29473, 11833, 7177, 1321],
  [61425365346268562608764173218561, 4353691, 106747, 230512752775793, 1484081330401, 189977, 5281, 3169, 941, 13901, 2613389, 259729052377, 80032910199448781, 5003, 89963947, 55417791353, 194053856748798830785061912717028105467594899, 99045291697335068365230465298281793023410927805429306291798893503, 59, 6293648994977, 1567, 2873879, 686687, 263, 239, 2833, 279141157, 1116564629, 323432924597321327, 1723736799654334111656095852139683, 17589913541755844146413309869459846525893, 1677717829130493942322264591397763099667479730690068199331562893],
  [2579, 10867907, 7789, 10468417, 6088153, 843781, 12979, 1321601, 681946117, 2727784469, 1680588011350901, 517241, 59999957, 78875943472201, 15329, 14103673319201, 8887, 26074459, 182521213001, 35099, 7019801, 60101, 27961, 25601, 21401, 9091, 5051]
]

def dagChunk0 : List DagStep := [
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(1, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(12, 1), (8, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(15, 1), (16, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(38, 1), (39, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(43, 1)],
  DagStep.pock 2 [(44, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(55, 1)],
  DagStep.small,
  DagStep.pock 2 [(57, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(63, 1), (9, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(39, 1), (42, 1), (23, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(70, 1), (71, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(74, 1), (75, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(79, 1), (80, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 3 [(19, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 3 [(90, 1), (11, 7), (91, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(96, 1), (10, 2)],
  DagStep.small,
  DagStep.pock 2 [(97, 1), (98, 1)],
  DagStep.pock 2 [(99, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(102, 1), (103, 1)],
  DagStep.pock 2 [(104, 1)],
  DagStep.small,
  DagStep.pock 2 [(106, 1), (21, 3)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(114, 1), (115, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(120, 1), (24, 1), (11, 2)],
  DagStep.small,
  DagStep.pock 2 [(121, 1), (122, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(126, 1)],
  DagStep.pock 2 [(127, 1)],
  DagStep.small,
  DagStep.pock 2 [(129, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(132, 1), (89, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(138, 1), (10, 3)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(143, 1), (16, 1)],
  DagStep.small,
  DagStep.pock 2 [(145, 1)],
  DagStep.small,
  DagStep.pock 2 [(147, 1)],
  DagStep.small
]

lemma dagChunk0_ok : checkDagAux dagTable 0 dagChunk0 = true := by decide +kernel

def dagChunk1 : List DagStep := [
  DagStep.small,
  DagStep.pock 2 [(150, 1), (21, 5)],
  DagStep.pock 2 [(10, 3), (42, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 3 [(157, 1), (34, 2), (21, 4)],
  DagStep.small,
  DagStep.pock 2 [(39, 1), (159, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(165, 1)],
  DagStep.pock 2 [(166, 1)],
  DagStep.pock 2 [(167, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(169, 1), (170, 1)],
  DagStep.pock 2 [(171, 1)],
  DagStep.pock 2 [(172, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(175, 1)],
  DagStep.pock 2 [(176, 1)],
  DagStep.pock 2 [(177, 1)],
  DagStep.pock 2 [(178, 1)],
  DagStep.small,
  DagStep.pock 2 [(180, 1)],
  DagStep.small,
  DagStep.pock 2 [(182, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(185, 1), (186, 1), (187, 1)],
  DagStep.pock 2 [(188, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(190, 1), (191, 1)],
  DagStep.pock 2 [(192, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(195, 1)],
  DagStep.pock 5 [(11, 16)],
  DagStep.pock 10 [(11, 8), (10, 2)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(10, 8)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(207, 1)],
  DagStep.pock 2 [(208, 1)],
  DagStep.pock 2 [(209, 1)],
  DagStep.pock 2 [(14, 1), (8, 1)],
  DagStep.pock 6 [(8, 1), (89, 1), (24, 2)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(215, 1), (33, 1), (50, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(217, 1), (218, 1)],
  DagStep.pock 2 [(6, 1), (24, 2)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 5 [(223, 1), (9, 1), (54, 1), (11, 2), (21, 1)],
  DagStep.small,
  DagStep.pock 2 [(225, 1)],
  DagStep.pock 2 [(226, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(232, 1)],
  DagStep.pock 2 [(233, 1)],
  DagStep.pock 2 [(234, 1)],
  DagStep.small,
  DagStep.pock 2 [(236, 1)],
  DagStep.pock 2 [(237, 1)],
  DagStep.pock 2 [(238, 1)],
  DagStep.small,
  DagStep.pock 2 [(240, 1)],
  DagStep.pock 3 [(74, 1), (10, 2)],
  DagStep.pock 2 [(149, 1)],
  DagStep.pock 2 [(243, 1)],
  DagStep.pock 2 [(244, 1)],
  DagStep.small,
  DagStep.pock 2 [(246, 1)],
  DagStep.pock 2 [(245, 1), (247, 1)],
  DagStep.small,
  DagStep.pock 2 [(249, 1), (21, 3)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(254, 1), (255, 1), (21, 3)],
  DagStep.small,
  DagStep.pock 2 [(257, 1)],
  DagStep.pock 2 [(258, 1)],
  DagStep.pock 2 [(259, 1)],
  DagStep.small,
  DagStep.pock 2 [(261, 1), (95, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(264, 1), (50, 1), (9, 1)],
  DagStep.pock 2 [(30, 1), (23, 1), (24, 2)],
  DagStep.small,
  DagStep.pock 2 [(267, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(274, 1)],
  DagStep.pock 2 [(275, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(282, 1), (215, 1), (24, 2), (94, 1)],
  DagStep.small,
  DagStep.pock 2 [(284, 1), (23, 1)],
  DagStep.pock 2 [(283, 1), (285, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(288, 1), (7, 1), (95, 1), (54, 1)],
  DagStep.pock 2 [(289, 1)],
  DagStep.pock 2 [(290, 1)],
  DagStep.small,
  DagStep.pock 2 [(292, 1), (215, 1)],
  DagStep.pock 2 [(293, 1)],
  DagStep.small,
  DagStep.pock 2 [(295, 1)],
  DagStep.small,
  DagStep.pock 13 [(297, 1), (11, 6)],
  DagStep.pock 2 [(264, 1), (21, 4)]
]

lemma dagChunk1_ok : checkDagAux dagTable 150 dagChunk1 = true := by decide +kernel

def dagChunk2 : List DagStep := [
  DagStep.small,
  DagStep.pock 2 [(300, 1)],
  DagStep.small,
  DagStep.pock 2 [(302, 1), (9, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(308, 1), (169, 1), (8, 1)],
  DagStep.small,
  DagStep.pock 2 [(310, 1)],
  DagStep.small,
  DagStep.pock 2 [(312, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(316, 1), (317, 1), (8, 1)],
  DagStep.small,
  DagStep.pock 2 [(319, 1)],
  DagStep.pock 2 [(317, 1), (9, 1)],
  DagStep.small,
  DagStep.pock 2 [(322, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(326, 1), (215, 1)],
  DagStep.small,
  DagStep.pock 2 [(327, 1), (328, 1)],
  DagStep.small,
  DagStep.pock 2 [(330, 1), (10, 3)],
  DagStep.pock 2 [(331, 1)],
  DagStep.small,
  DagStep.pock 2 [(333, 1)],
  DagStep.small,
  DagStep.pock 2 [(335, 1)],
  DagStep.pock 2 [(336, 1)],
  DagStep.pock 7 [(11, 32)],
  DagStep.small,
  DagStep.pock 3 [(339, 1)],
  DagStep.small,
  DagStep.pock 3 [(341, 1)],
  DagStep.small,
  DagStep.pock 3 [(11, 7), (16, 1), (113, 1), (34, 1)],
  DagStep.small,
  DagStep.pock 2 [(345, 1)],
  DagStep.small,
  DagStep.pock 5 [(347, 1), (11, 7)],
  DagStep.small,
  DagStep.pock 2 [(349, 1)],
  DagStep.pock 2 [(138, 1), (21, 4)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(352, 1), (353, 1)],
  DagStep.pock 2 [(354, 1)],
  DagStep.pock 2 [(355, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(357, 1), (358, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(365, 1), (366, 1)],
  DagStep.pock 5 [(11, 13)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(376, 1), (32, 1)],
  DagStep.pock 2 [(377, 1)],
  DagStep.small,
  DagStep.pock 2 [(379, 2)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(381, 1), (382, 1)],
  DagStep.pock 2 [(297, 1), (9, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(388, 1), (389, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(391, 1), (392, 1), (119, 1)],
  DagStep.small,
  DagStep.pock 2 [(394, 1), (206, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(21, 5), (34, 2)],
  DagStep.pock 2 [(401, 1)],
  DagStep.pock 2 [(402, 1)],
  DagStep.pock 2 [(403, 1)],
  DagStep.pock 2 [(404, 1)],
  DagStep.pock 2 [(405, 1)],
  DagStep.pock 2 [(110, 1)],
  DagStep.small,
  DagStep.pock 2 [(408, 1), (24, 2)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(413, 1), (414, 1), (164, 1), (10, 1), (24, 1), (11, 2)],
  DagStep.small,
  DagStep.pock 2 [(416, 1), (24, 3), (119, 1)],
  DagStep.small,
  DagStep.pock 2 [(418, 1), (164, 1)],
  DagStep.small,
  DagStep.pock 2 [(420, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(425, 1), (261, 1)],
  DagStep.small,
  DagStep.pock 2 [(427, 1), (408, 1)],
  DagStep.small,
  DagStep.pock 5 [(429, 1), (21, 3)],
  DagStep.small,
  DagStep.pock 2 [(431, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(437, 1)],
  DagStep.pock 2 [(438, 1)],
  DagStep.pock 2 [(439, 1)],
  DagStep.pock 2 [(440, 1)],
  DagStep.pock 2 [(51, 3)],
  DagStep.pock 2 [(436, 1), (49, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small
]

lemma dagChunk2_ok : checkDagAux dagTable 300 dagChunk2 = true := by decide +kernel

def dagChunk3 : List DagStep := [
  DagStep.pock 2 [(106, 1), (449, 1)],
  DagStep.small,
  DagStep.pock 2 [(450, 1), (451, 1)],
  DagStep.pock 2 [(452, 1)],
  DagStep.small,
  DagStep.pock 2 [(454, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(465, 1), (113, 1), (54, 1), (21, 1)],
  DagStep.pock 2 [(466, 1)],
  DagStep.pock 2 [(467, 1)],
  DagStep.pock 2 [(416, 1), (449, 1), (113, 1)],
  DagStep.small,
  DagStep.pock 2 [(470, 1)],
  DagStep.small,
  DagStep.pock 2 [(472, 1), (21, 4)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(475, 1)],
  DagStep.pock 2 [(476, 1)],
  DagStep.small,
  DagStep.pock 2 [(478, 1)],
  DagStep.pock 2 [(477, 1), (479, 1)],
  DagStep.pock 2 [(118, 1), (51, 1)],
  DagStep.pock 2 [(481, 1)],
  DagStep.pock 2 [(482, 1)],
  DagStep.small,
  DagStep.pock 2 [(484, 1)],
  DagStep.small,
  DagStep.pock 2 [(486, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(400, 1), (494, 1)],
  DagStep.pock 2 [(495, 1)],
  DagStep.pock 2 [(496, 1)],
  DagStep.small,
  DagStep.pock 2 [(498, 1)],
  DagStep.pock 2 [(499, 1)],
  DagStep.pock 2 [(500, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(502, 1), (503, 1)],
  DagStep.small,
  DagStep.pock 2 [(504, 1), (505, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 3 [(511, 1), (12, 1)],
  DagStep.pock 2 [(512, 1)],
  DagStep.small,
  DagStep.pock 2 [(514, 1)],
  DagStep.pock 2 [(513, 1), (515, 1)],
  DagStep.pock 2 [(347, 1), (191, 1), (7, 1), (11, 2)],
  DagStep.small,
  DagStep.pock 2 [(518, 1), (297, 1)],
  DagStep.pock 2 [(519, 1)],
  DagStep.pock 2 [(520, 1)],
  DagStep.small,
  DagStep.pock 2 [(522, 1)],
  DagStep.pock 2 [(523, 1)],
  DagStep.pock 2 [(524, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(528, 1), (529, 1)],
  DagStep.small,
  DagStep.pock 2 [(531, 1)],
  DagStep.pock 2 [(530, 1), (532, 1)],
  DagStep.pock 2 [(533, 1)],
  DagStep.pock 2 [(534, 1)],
  DagStep.small,
  DagStep.pock 7 [(536, 1), (14, 1), (54, 1), (11, 3)],
  DagStep.small,
  DagStep.pock 2 [(538, 1)],
  DagStep.small,
  DagStep.pock 2 [(540, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(543, 1), (68, 1)],
  DagStep.pock 2 [(544, 1)],
  DagStep.pock 2 [(545, 1)],
  DagStep.small,
  DagStep.pock 2 [(547, 1)],
  DagStep.small,
  DagStep.pock 2 [(548, 1), (549, 1)],
  DagStep.pock 3 [(11, 16)],
  DagStep.pock 2 [(416, 1), (50, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 7 [(555, 1), (353, 1), (11, 6), (24, 1)],
  DagStep.pock 17 [(11, 8), (112, 1), (21, 2), (24, 1)],
  DagStep.small,
  DagStep.pock 2 [(558, 1)],
  DagStep.pock 2 [(205, 1), (21, 4)],
  DagStep.pock 2 [(205, 1), (89, 1)],
  DagStep.small,
  DagStep.pock 2 [(562, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(566, 1)],
  DagStep.pock 2 [(567, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(569, 1), (570, 1)],
  DagStep.pock 2 [(571, 1)],
  DagStep.small,
  DagStep.pock 2 [(573, 1), (21, 3)],
  DagStep.pock 2 [(89, 4)],
  DagStep.pock 2 [(568, 1), (572, 1), (574, 1), (575, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(577, 1), (578, 1)],
  DagStep.pock 2 [(579, 1)],
  DagStep.small,
  DagStep.pock 5 [(581, 1), (37, 1), (94, 1), (54, 1), (24, 1)],
  DagStep.pock 2 [(206, 1), (37, 1), (54, 1)],
  DagStep.pock 2 [(24, 4), (53, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(588, 1)],
  DagStep.pock 2 [(589, 1)],
  DagStep.pock 2 [(590, 1)],
  DagStep.small,
  DagStep.pock 2 [(592, 1), (205, 1), (206, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(594, 1), (595, 1)],
  DagStep.small,
  DagStep.pock 2 [(597, 1)],
  DagStep.small
]

lemma dagChunk3_ok : checkDagAux dagTable 450 dagChunk3 = true := by decide +kernel

def dagChunk4 : List DagStep := [
  DagStep.pock 2 [(599, 1), (37, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 11 [(604, 1), (605, 1), (112, 1), (95, 1), (21, 2), (11, 3)],
  DagStep.small,
  DagStep.pock 2 [(607, 1), (73, 1)],
  DagStep.pock 2 [(608, 1)],
  DagStep.small,
  DagStep.pock 2 [(607, 1), (610, 1)],
  DagStep.small,
  DagStep.pock 2 [(612, 1), (16, 1)],
  DagStep.pock 2 [(264, 1), (10, 2)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(174, 2), (617, 1), (89, 1), (10, 1)],
  DagStep.small,
  DagStep.pock 7 [(619, 1), (11, 4), (21, 2), (24, 1)],
  DagStep.pock 2 [(620, 1)],
  DagStep.small,
  DagStep.pock 2 [(605, 1), (622, 1)],
  DagStep.pock 2 [(618, 1), (621, 1), (623, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(625, 1), (626, 1)],
  DagStep.pock 2 [(627, 1)],
  DagStep.pock 2 [(622, 1), (9, 1), (23, 1)],
  DagStep.pock 2 [(622, 1), (112, 1), (9, 1)],
  DagStep.pock 2 [(46, 1), (142, 1)],
  DagStep.small,
  DagStep.pock 2 [(632, 1)],
  DagStep.pock 2 [(16, 1), (112, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(637, 1), (638, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(640, 1), (641, 1)],
  DagStep.small,
  DagStep.pock 2 [(643, 1)],
  DagStep.pock 2 [(644, 1)],
  DagStep.small,
  DagStep.pock 2 [(646, 1)],
  DagStep.pock 2 [(647, 1)],
  DagStep.small,
  DagStep.pock 2 [(649, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(653, 1)],
  DagStep.pock 2 [(654, 1)],
  DagStep.pock 2 [(655, 1)],
  DagStep.pock 2 [(511, 1), (8, 1)],
  DagStep.pock 2 [(657, 1)],
  DagStep.pock 2 [(656, 1), (658, 1)],
  DagStep.pock 6 [(94, 1), (7, 1), (34, 1), (21, 2), (24, 1), (11, 2)],
  DagStep.pock 2 [(12, 1), (91, 1), (50, 1)],
  DagStep.small,
  DagStep.pock 2 [(662, 1), (253, 1)],
  DagStep.small,
  DagStep.pock 2 [(664, 1)],
  DagStep.small,
  DagStep.pock 2 [(666, 1)],
  DagStep.small,
  DagStep.pock 5 [(51, 1), (11, 5), (94, 1)],
  DagStep.pock 2 [(669, 1)],
  DagStep.pock 2 [(670, 1)],
  DagStep.pock 2 [(671, 1)],
  DagStep.small,
  DagStep.pock 2 [(673, 1)],
  DagStep.pock 2 [(674, 1)],
  DagStep.pock 2 [(675, 1)],
  DagStep.pock 2 [(672, 1), (676, 1)],
  DagStep.small,
  DagStep.pock 2 [(678, 1), (21, 2), (11, 2)],
  DagStep.small,
  DagStep.pock 2 [(680, 1)],
  DagStep.pock 2 [(681, 1)],
  DagStep.small,
  DagStep.pock 2 [(683, 1), (30, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 3 [(687, 1), (688, 1), (54, 3), (689, 1), (690, 1), (691, 1), (10, 3), (264, 1)],
  DagStep.small,
  DagStep.pock 2 [(693, 1)],
  DagStep.pock 2 [(694, 1)],
  DagStep.pock 2 [(695, 1)],
  DagStep.pock 2 [(696, 1)],
  DagStep.pock 11 [(688, 1), (21, 3), (24, 1), (11, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(701, 1)],
  DagStep.small,
  DagStep.pock 2 [(702, 1), (703, 1)],
  DagStep.pock 3 [(612, 1), (24, 3), (9, 1), (94, 1)],
  DagStep.small,
  DagStep.pock 2 [(706, 1)],
  DagStep.pock 2 [(707, 1)],
  DagStep.small,
  DagStep.pock 2 [(709, 1)],
  DagStep.small,
  DagStep.pock 2 [(711, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(716, 1), (717, 1)],
  DagStep.pock 2 [(718, 1)],
  DagStep.pock 2 [(719, 1)],
  DagStep.pock 2 [(720, 1)],
  DagStep.pock 2 [(493, 1), (91, 1)],
  DagStep.pock 2 [(722, 1)],
  DagStep.pock 2 [(518, 1), (112, 1)],
  DagStep.small,
  DagStep.pock 2 [(725, 1)],
  DagStep.pock 2 [(726, 1)],
  DagStep.pock 2 [(7, 2), (353, 1)],
  DagStep.small,
  DagStep.pock 2 [(729, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(273, 1), (23, 1)],
  DagStep.pock 2 [(735, 1)],
  DagStep.pock 2 [(736, 1)],
  DagStep.pock 2 [(737, 1)],
  DagStep.pock 2 [(738, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(740, 1), (741, 1)],
  DagStep.pock 2 [(742, 1)],
  DagStep.small,
  DagStep.pock 7 [(744, 1), (11, 6), (94, 1), (21, 1)],
  DagStep.small,
  DagStep.pock 2 [(746, 1), (94, 1), (10, 1), (24, 1)],
  DagStep.pock 2 [(307, 1), (41, 1)],
  DagStep.small
]

lemma dagChunk4_ok : checkDagAux dagTable 600 dagChunk4 = true := by decide +kernel

def dagChunk5 : List DagStep := [
  DagStep.small,
  DagStep.small,
  DagStep.pock 43 [(7, 3), (750, 1), (751, 1), (106, 1), (33, 1), (11, 7), (24, 3), (191, 1), (54, 1), (21, 2), (10, 1)],
  DagStep.pock 2 [(616, 1), (353, 1)],
  DagStep.pock 2 [(753, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 7 [(11, 40), (757, 1)],
  DagStep.small,
  DagStep.pock 2 [(759, 1), (111, 1)],
  DagStep.small,
  DagStep.pock 2 [(761, 1), (37, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(93, 8)],
  DagStep.pock 2 [(174, 1), (50, 1)],
  DagStep.small,
  DagStep.pock 2 [(769, 1), (770, 1)],
  DagStep.pock 7 [(416, 1), (11, 5), (21, 3), (24, 2)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(777, 1)],
  DagStep.pock 2 [(778, 1)],
  DagStep.pock 2 [(779, 1)],
  DagStep.small,
  DagStep.pock 2 [(781, 1), (21, 5)],
  DagStep.pock 2 [(782, 1)],
  DagStep.pock 2 [(780, 1), (783, 1)],
  DagStep.pock 2 [(784, 1)],
  DagStep.small,
  DagStep.pock 3 [(174, 1), (786, 1), (10, 2), (11, 5)],
  DagStep.small,
  DagStep.pock 2 [(788, 1), (73, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.pock 2 [(793, 1), (94, 1)],
  DagStep.pock 2 [(794, 1)],
  DagStep.pock 2 [(795, 1)],
  DagStep.pock 2 [(796, 1)],
  DagStep.pock 2 [(797, 1)],
  DagStep.pock 2 [(798, 1)],
  DagStep.small,
  DagStep.pock 2 [(800, 1), (10, 2)],
  DagStep.small,
  DagStep.pock 2 [(802, 1)],
  DagStep.pock 2 [(174, 1), (10, 2)],
  DagStep.small,
  DagStep.small,
  DagStep.pock 3 [(11, 7), (786, 1)],
  DagStep.pock 2 [(807, 1)],
  DagStep.pock 2 [(808, 1)],
  DagStep.pock 2 [(809, 1)],
  DagStep.small,
  DagStep.pock 2 [(811, 1)],
  DagStep.pock 2 [(812, 1)],
  DagStep.small,
  DagStep.pock 3 [(814, 1), (11, 5), (24, 2)],
  DagStep.small,
  DagStep.pock 2 [(816, 1)],
  DagStep.pock 2 [(817, 1)],
  DagStep.small,
  DagStep.pock 2 [(819, 1)],
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small,
  DagStep.small
]

lemma dagChunk5_ok : checkDagAux dagTable 750 dagChunk5 = true := by decide +kernel

lemma dag_primes_ok : ∀ i < 827, (lookup dagTable i).Prime := by
  have h0 : ∀ i < 0, (lookup dagTable i).Prime := fun _ h => by omega
  have h1 : ∀ i < 150, (lookup dagTable i).Prime := by
    simpa [dagChunk0] using checkDagAux_sound dagTable dagChunk0 0 h0 dagChunk0_ok
  have h2 : ∀ i < 300, (lookup dagTable i).Prime := by
    simpa [dagChunk1] using checkDagAux_sound dagTable dagChunk1 150 h1 dagChunk1_ok
  have h3 : ∀ i < 450, (lookup dagTable i).Prime := by
    simpa [dagChunk2] using checkDagAux_sound dagTable dagChunk2 300 h2 dagChunk2_ok
  have h4 : ∀ i < 600, (lookup dagTable i).Prime := by
    simpa [dagChunk3] using checkDagAux_sound dagTable dagChunk3 450 h3 dagChunk3_ok
  have h5 : ∀ i < 750, (lookup dagTable i).Prime := by
    simpa [dagChunk4] using checkDagAux_sound dagTable dagChunk4 600 h4 dagChunk4_ok
  have h6 : ∀ i < 827, (lookup dagTable i).Prime := by
    simpa [dagChunk5] using checkDagAux_sound dagTable dagChunk5 750 h5 dagChunk5_ok
  exact h6

def witChunk0 : List (ℕ × List ℕ × DagStep) := [
  (2, [0, 1], DagStep.small),
  (3, [1, 0, 2], DagStep.small),
  (4, [1, 2, 0, 3], DagStep.small),
  (5, [1, 3, 0, 4, 2], DagStep.small),
  (6, [5, 3, 4, 1, 0, 2], DagStep.small),
  (7, [6, 3, 4, 0, 2, 5, 1], DagStep.small),
  (8, [1, 3, 5, 0, 6, 2, 4, 7], DagStep.pock 2 [(0, 1)]),
  (9, [1, 6, 0, 3, 5, 4, 7, 2, 8], DagStep.pock 2 [(2, 1)]),
  (10, [7, 0, 9, 6, 2, 1, 8, 4, 3, 5], DagStep.pock 2 [(3, 1)]),
  (11, [8, 1, 6, 9, 5, 4, 3, 0, 10, 7, 2], DagStep.pock 2 [(4, 1)])
]

lemma witChunk0_ok : witChunk0.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk1 : List (ℕ × List ℕ × DagStep) := [
  (12, [1, 10, 0, 3, 6, 4, 9, 2, 11, 8, 5, 7], DagStep.pock 2 [(5, 1), (6, 1), (7, 1)]),
  (13, [12, 7, 8, 3, 1, 10, 0, 5, 4, 9, 11, 2, 6], DagStep.pock 5 [(6, 1), (8, 1), (9, 1), (10, 1), (11, 2)]),
  (14, [11, 2, 6, 4, 13, 3, 8, 1, 12, 7, 9, 0, 10, 5], DagStep.pock 2 [(13, 1), (14, 1)]),
  (15, [14, 11, 6, 1, 5, 10, 12, 0, 3, 8, 13, 9, 4, 2, 7], DagStep.pock 2 [(17, 1), (18, 1)]),
  (16, [1, 2, 15, 5, 12, 4, 6, 7, 13, 14, 0, 10, 3, 11, 9, 8], DagStep.pock 2 [(19, 1), (20, 1), (21, 4)]),
  (17, [16, 12, 11, 14, 7, 1, 10, 3, 0, 4, 5, 2, 9, 15, 6, 13, 8], DagStep.pock 7 [(22, 1), (23, 1), (7, 1), (11, 4), (21, 2), (24, 1)]),
  (18, [1, 16, 0, 11, 7, 9, 5, 3, 13, 15, 2, 17, 6, 10, 8, 12, 14, 4], DagStep.pock 2 [(25, 1), (26, 1), (27, 1)]),
  (19, [18, 1, 2, 11, 6, 15, 8, 4, 13, 0, 17, 16, 7, 12, 3, 10, 14, 5, 9], DagStep.pock 5 [(28, 1), (29, 1), (30, 1), (16, 1), (21, 2)]),
  (20, [1, 2, 11, 14, 9, 7, 4, 6, 16, 0, 17, 18, 8, 5, 10, 12, 15, 13, 3, 19], DagStep.pock 2 [(31, 1), (32, 1), (33, 1), (8, 1), (34, 1)]),
  (21, [20, 5, 19, 7, 6, 4, 11, 18, 17, 8, 0, 15, 1, 13, 14, 16, 9, 2, 3, 12, 10], DagStep.pock 2 [(35, 1), (36, 1), (37, 1), (34, 1), (24, 1)])
]

lemma witChunk1_ok : witChunk1.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk2 : List (ℕ × List ℕ × DagStep) := [
  (22, [19, 2, 4, 18, 8, 7, 15, 12, 0, 5, 10, 1, 20, 17, 3, 13, 14, 6, 9, 21, 16, 11], DagStep.pock 5 [(40, 1), (41, 1), (42, 1), (21, 2)]),
  (23, [22, 8, 13, 17, 7, 3, 20, 6, 18, 1, 12, 0, 14, 9, 5, 15, 19, 2, 16, 4, 21, 10, 11], DagStep.pock 2 [(45, 1), (10, 2), (34, 1)]),
  (24, [1, 22, 8, 19, 0, 6, 18, 14, 7, 20, 12, 13, 21, 2, 15, 4, 23, 17, 5, 9, 16, 3, 11, 10], DagStep.pock 2 [(46, 1), (47, 1), (48, 1), (49, 1), (50, 1), (51, 1), (24, 2)]),
  (25, [24, 3, 7, 6, 4, 10, 1, 2, 15, 13, 16, 19, 0, 21, 17, 18, 20, 14, 23, 22, 9, 11, 8, 5, 12], DagStep.pock 5 [(52, 1), (9, 3), (47, 1), (53, 1), (54, 1), (11, 3)]),
  (26, [23, 24, 3, 15, 9, 13, 19, 14, 18, 17, 0, 21, 20, 1, 2, 22, 10, 16, 12, 6, 11, 7, 8, 25, 4, 5], DagStep.pock 2 [(56, 1), (58, 1), (8, 1)]),
  (27, [26, 1, 19, 11, 6, 5, 3, 12, 18, 2, 9, 22, 16, 0, 25, 7, 15, 20, 21, 23, 14, 8, 24, 17, 4, 10, 13], DagStep.pock 2 [(59, 1), (60, 1), (61, 1), (62, 1), (53, 1)]),
  (28, [1, 26, 24, 20, 14, 22, 12, 23, 21, 11, 0, 8, 17, 9, 25, 2, 3, 7, 13, 5, 15, 4, 6, 16, 27, 19, 10, 18], DagStep.pock 2 [(64, 1), (65, 1), (66, 1), (67, 1), (68, 1)]),
  (29, [28, 1, 7, 17, 4, 15, 25, 12, 10, 22, 19, 23, 26, 8, 0, 27, 21, 11, 24, 13, 3, 16, 18, 6, 9, 5, 2, 20, 14], DagStep.pock 11 [(69, 1), (72, 1), (73, 1), (10, 1), (24, 1), (11, 2)]),
  (30, [1, 28, 17, 8, 0, 4, 5, 7, 18, 9, 15, 13, 23, 19, 3, 27, 2, 12, 21, 29, 25, 24, 22, 11, 20, 14, 16, 6, 10, 26], DagStep.pock 3 [(76, 1), (77, 1), (78, 1), (10, 2), (7, 1), (11, 4)]),
  (31, [30, 23, 28, 10, 9, 17, 18, 19, 24, 27, 26, 29, 25, 22, 16, 0, 7, 2, 20, 21, 13, 12, 11, 6, 3, 4, 1, 5, 8, 14, 15], DagStep.pock 2 [(81, 1), (82, 1), (83, 1), (84, 1), (85, 1)])
]

lemma witChunk2_ok : witChunk2.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk3 : List (ℕ × List ℕ × DagStep) := [
  (32, [29, 30, 8, 0, 9, 5, 12, 25, 3, 17, 7, 27, 13, 16, 10, 11, 1, 2, 23, 31, 22, 26, 19, 6, 28, 14, 24, 4, 18, 15, 21, 20], DagStep.pock 2 [(86, 1), (87, 1), (88, 1), (20, 1), (89, 1), (24, 2)]),
  (33, [32, 26, 7, 20, 4, 8, 27, 15, 23, 3, 22, 30, 21, 13, 31, 18, 0, 6, 25, 12, 28, 24, 5, 17, 9, 29, 10, 2, 11, 19, 1, 14, 16], DagStep.pock 3 [(92, 1), (90, 1), (91, 1), (93, 1), (11, 5), (94, 1), (95, 1), (24, 1)]),
  (34, [1, 2, 19, 12, 10, 15, 26, 27, 16, 24, 4, 11, 5, 33, 3, 20, 25, 31, 32, 14, 21, 23, 18, 7, 6, 17, 9, 29, 22, 28, 0, 30, 13, 8], DagStep.pock 2 [(100, 1), (101, 1), (15, 1)]),
  (35, [34, 23, 22, 4, 24, 21, 19, 33, 3, 26, 9, 5, 16, 2, 7, 20, 6, 0, 11, 12, 30, 10, 13, 15, 1, 31, 8, 25, 29, 18, 32, 27, 14, 28, 17], DagStep.pock 2 [(105, 1), (107, 1), (34, 2), (95, 1)]),
  (36, [1, 34, 16, 7, 11, 6, 12, 4, 26, 22, 18, 10, 0, 27, 14, 30, 15, 32, 33, 2, 19, 28, 24, 29, 23, 31, 9, 13, 17, 25, 35, 8, 21, 5, 20, 3], DagStep.pock 2 [(108, 1), (109, 1), (110, 1), (111, 1), (93, 1), (51, 1), (112, 1), (89, 1), (113, 1), (9, 1), (7, 1)]),
  (37, [36, 13, 21, 32, 22, 10, 2, 16, 27, 5, 6, 1, 33, 24, 29, 17, 28, 11, 0, 23, 15, 4, 14, 26, 34, 20, 9, 31, 30, 35, 3, 12, 7, 19, 8, 25, 18], DagStep.pock 10 [(116, 1), (117, 1), (118, 1), (30, 1), (51, 1), (119, 1), (42, 1), (112, 1), (9, 1), (7, 1), (21, 2), (10, 1), (11, 2)]),
  (38, [35, 2, 12, 28, 17, 27, 4, 37, 30, 21, 6, 14, 15, 24, 8, 32, 19, 3, 11, 1, 36, 25, 9, 20, 10, 33, 0, 7, 16, 31, 23, 22, 13, 29, 5, 18, 34, 26], DagStep.pock 2 [(123, 1), (124, 1), (125, 1)]),
  (39, [38, 16, 3, 37, 25, 26, 17, 4, 8, 11, 7, 6, 5, 28, 20, 9, 15, 24, 2, 0, 22, 35, 1, 13, 12, 21, 34, 30, 27, 31, 32, 33, 10, 18, 29, 23, 14, 36, 19], DagStep.pock 6 [(128, 1), (130, 1), (131, 1), (7, 1), (10, 1), (24, 1), (11, 1)]),
  (40, [37, 2, 21, 8, 20, 0, 4, 3, 23, 22, 27, 26, 11, 29, 25, 30, 24, 32, 5, 6, 1, 38, 18, 31, 19, 39, 35, 36, 16, 17, 12, 13, 28, 10, 14, 9, 15, 7, 34, 33], DagStep.pock 2 [(133, 1), (134, 1), (135, 1), (136, 1), (26, 1), (132, 1), (115, 1), (137, 1), (34, 2)]),
  (41, [40, 26, 19, 36, 25, 11, 35, 27, 3, 24, 38, 17, 18, 33, 32, 39, 6, 28, 30, 31, 0, 14, 21, 4, 15, 29, 5, 13, 37, 16, 2, 23, 22, 7, 8, 1, 34, 12, 10, 9, 20], DagStep.pock 13 [(139, 1), (140, 1), (38, 1), (23, 2), (141, 1), (142, 1), (16, 1), (8, 1), (34, 1), (11, 3), (10, 1), (24, 1)])
]

lemma witChunk3_ok : witChunk3.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk4 : List (ℕ × List ℕ × DagStep) := [
  (42, [1, 2, 41, 31, 9, 11, 18, 5, 29, 3, 35, 20, 14, 19, 17, 8, 26, 34, 37, 16, 13, 39, 40, 0, 10, 32, 30, 23, 36, 12, 38, 6, 21, 27, 22, 24, 33, 15, 7, 4, 25, 28], DagStep.pock 3 [(144, 1), (146, 1), (148, 1), (149, 1), (138, 1), (96, 1), (54, 1), (11, 3)]),
  (43, [42, 23, 31, 36, 30, 7, 4, 9, 16, 27, 37, 25, 22, 2, 34, 24, 3, 29, 28, 32, 1, 0, 19, 11, 6, 12, 35, 38, 33, 26, 15, 5, 17, 20, 40, 8, 18, 39, 13, 14, 10, 41, 21], DagStep.pock 2 [(151, 1), (152, 1), (153, 1), (154, 1), (155, 1), (156, 1), (12, 1)]),
  (44, [1, 2, 0, 5, 16, 10, 9, 6, 36, 30, 3, 32, 12, 25, 15, 35, 21, 39, 14, 24, 26, 23, 41, 42, 43, 38, 27, 33, 34, 37, 7, 13, 40, 11, 31, 18, 28, 8, 22, 4, 29, 19, 17, 20], DagStep.pock 2 [(158, 1), (160, 1), (161, 1), (162, 1), (163, 1), (27, 1), (164, 1)]),
  (45, [44, 9, 21, 14, 12, 11, 38, 34, 17, 1, 19, 41, 29, 36, 7, 42, 20, 5, 13, 16, 4, 26, 0, 35, 23, 30, 32, 33, 6, 10, 27, 43, 25, 3, 15, 8, 37, 2, 24, 39, 31, 28, 40, 18, 22], DagStep.pock 2 [(168, 1), (173, 1), (174, 1), (164, 1), (42, 1), (94, 1), (34, 1)]),
  (46, [43, 44, 26, 27, 37, 35, 9, 12, 41, 3, 17, 14, 21, 11, 38, 45, 20, 39, 13, 23, 30, 5, 16, 1, 2, 19, 18, 8, 10, 36, 33, 4, 42, 28, 31, 24, 34, 7, 0, 25, 6, 32, 22, 15, 40, 29], DagStep.pock 2 [(179, 1), (181, 1), (183, 1), (184, 1), (113, 1)]),
  (47, [46, 3, 37, 18, 15, 29, 20, 30, 10, 5, 44, 45, 40, 24, 8, 21, 39, 33, 42, 32, 12, 19, 35, 0, 43, 9, 28, 31, 17, 26, 16, 36, 41, 2, 1, 6, 22, 38, 25, 7, 13, 4, 14, 34, 27, 11, 23], DagStep.pock 2 [(189, 1), (193, 1), (194, 1)]),
  (48, [1, 2, 33, 21, 32, 27, 9, 34, 28, 36, 47, 41, 23, 29, 4, 17, 35, 39, 7, 31, 44, 25, 5, 37, 45, 46, 14, 26, 15, 20, 38, 13, 19, 11, 0, 6, 24, 18, 43, 30, 12, 8, 40, 16, 3, 22, 42, 10], DagStep.pock 2 [(196, 1), (197, 1), (198, 1), (199, 1), (200, 1), (201, 1), (159, 1), (8, 1), (10, 2)]),
  (49, [48, 29, 26, 38, 13, 11, 39, 8, 20, 17, 42, 18, 43, 21, 4, 2, 15, 3, 12, 1, 25, 41, 32, 14, 0, 19, 22, 10, 35, 37, 9, 40, 28, 31, 6, 30, 5, 27, 44, 46, 33, 45, 36, 47, 23, 7, 16, 34, 24], DagStep.pock 37 [(202, 1), (203, 1), (204, 1), (14, 1), (205, 1), (159, 1), (206, 1), (51, 1), (112, 1), (24, 2), (7, 1), (95, 1), (11, 4), (54, 1)]),
  (50, [1, 48, 6, 15, 13, 28, 40, 27, 41, 17, 23, 16, 14, 18, 7, 3, 30, 29, 4, 25, 38, 10, 12, 44, 0, 47, 2, 43, 34, 36, 21, 9, 22, 8, 32, 26, 33, 35, 31, 42, 46, 19, 20, 45, 24, 11, 39, 37, 5, 49], DagStep.pock 2 [(210, 1), (211, 1), (212, 1), (213, 1), (214, 1)]),
  (51, [50, 43, 13, 22, 42, 2, 44, 17, 24, 32, 41, 38, 40, 4, 16, 1, 36, 30, 11, 21, 3, 45, 31, 35, 27, 0, 7, 37, 28, 8, 48, 6, 33, 26, 18, 9, 12, 10, 46, 34, 49, 14, 20, 39, 29, 47, 5, 19, 15, 23, 25], DagStep.pock 2 [(216, 1), (219, 1), (220, 1), (89, 2), (103, 1), (221, 1), (222, 1), (32, 1), (75, 1), (24, 2)])
]

lemma witChunk4_ok : witChunk4.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk5 : List (ℕ × List ℕ × DagStep) := [
  (52, [1, 50, 18, 46, 34, 24, 29, 25, 47, 38, 12, 44, 51, 45, 28, 20, 42, 21, 15, 3, 14, 40, 35, 43, 19, 10, 49, 2, 33, 5, 17, 27, 22, 26, 4, 13, 39, 7, 0, 6, 23, 31, 9, 30, 36, 48, 37, 11, 16, 8, 32, 41], DagStep.pock 3 [(224, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (73, 1), (50, 1), (37, 1), (21, 2)]),
  (53, [52, 25, 15, 5, 13, 34, 30, 7, 33, 20, 3, 6, 11, 35, 29, 14, 16, 48, 40, 21, 28, 50, 44, 10, 51, 9, 0, 27, 37, 47, 39, 18, 22, 45, 19, 32, 49, 46, 41, 17, 23, 38, 36, 4, 12, 31, 24, 2, 8, 42, 1, 43, 26], DagStep.pock 3 [(235, 1), (239, 1), (241, 1), (242, 1), (39, 1), (21, 3), (54, 1)]),
  (54, [1, 52, 6, 44, 38, 20, 25, 37, 49, 22, 17, 30, 26, 10, 46, 42, 3, 39, 53, 45, 34, 32, 18, 12, 5, 24, 13, 51, 2, 47, 9, 15, 33, 28, 16, 4, 31, 36, 23, 27, 43, 7, 11, 50, 14, 0, 8, 19, 21, 35, 41, 48, 29, 40], DagStep.pock 2 [(248, 1), (250, 1), (251, 1), (252, 1), (253, 1), (7, 2), (37, 1)]),
  (55, [54, 2, 13, 50, 16, 37, 39, 5, 14, 28, 47, 24, 8, 18, 44, 33, 34, 6, 51, 42, 29, 1, 11, 23, 35, 22, 45, 0, 52, 41, 4, 38, 17, 15, 49, 40, 26, 7, 30, 46, 36, 10, 21, 20, 48, 3, 12, 25, 53, 43, 31, 19, 32, 9, 27], DagStep.pock 5 [(256, 1), (260, 1), (262, 1), (263, 1), (50, 1), (51, 1), (21, 3), (94, 1), (7, 1), (54, 1), (11, 2)]),
  (56, [1, 54, 18, 39, 7, 38, 44, 31, 33, 9, 14, 45, 43, 6, 55, 35, 52, 50, 40, 19, 28, 25, 23, 13, 29, 47, 21, 51, 53, 2, 37, 16, 48, 17, 11, 24, 22, 46, 41, 10, 12, 49, 0, 20, 3, 5, 15, 36, 27, 30, 32, 42, 26, 8, 34, 4], DagStep.pock 2 [(265, 1), (266, 1), (268, 1), (269, 1), (270, 1), (271, 1), (249, 1), (272, 1), (273, 1), (68, 1)]),
  (57, [56, 10, 15, 39, 37, 16, 22, 27, 21, 42, 52, 55, 33, 9, 5, 36, 38, 26, 54, 44, 32, 11, 50, 43, 8, 7, 53, 25, 0, 46, 41, 17, 19, 40, 34, 29, 35, 14, 4, 1, 23, 47, 51, 20, 18, 30, 2, 12, 24, 45, 6, 13, 48, 49, 3, 31, 28], DagStep.pock 3 [(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (23, 2), (24, 3), (68, 1), (54, 1), (11, 3), (10, 1)]),
  (58, [1, 2, 36, 9, 23, 45, 51, 38, 11, 26, 42, 13, 22, 17, 49, 37, 24, 5, 41, 28, 47, 25, 0, 54, 39, 30, 53, 50, 14, 55, 56, 21, 48, 34, 12, 6, 19, 46, 31, 15, 44, 35, 40, 8, 20, 33, 52, 16, 29, 10, 32, 57, 3, 18, 27, 4, 7, 43], DagStep.pock 2 [(286, 1), (287, 1), (53, 1)]),
  (59, [58, 1, 27, 20, 52, 26, 10, 21, 55, 36, 56, 41, 9, 51, 14, 11, 46, 15, 25, 42, 50, 53, 28, 45, 34, 4, 18, 19, 23, 0, 57, 31, 38, 6, 32, 48, 37, 3, 22, 2, 17, 49, 7, 44, 47, 12, 43, 33, 16, 8, 5, 30, 13, 24, 54, 40, 39, 35, 29], DagStep.pock 2 [(291, 1), (294, 1), (296, 1), (297, 1), (23, 1)]),
  (60, [1, 58, 39, 13, 17, 38, 35, 55, 31, 27, 29, 51, 7, 26, 9, 14, 3, 59, 48, 6, 12, 19, 49, 16, 5, 23, 34, 22, 41, 44, 57, 2, 20, 46, 42, 21, 24, 4, 28, 32, 30, 8, 52, 33, 50, 45, 56, 0, 11, 53, 47, 40, 10, 43, 54, 36, 25, 37, 18, 15], DagStep.pock 2 [(298, 1), (299, 1), (301, 1), (303, 1), (304, 1), (305, 1), (306, 1), (307, 1), (29, 1), (12, 1), (8, 1), (9, 1), (34, 1)]),
  (61, [60, 48, 23, 4, 58, 19, 53, 55, 31, 49, 43, 24, 45, 14, 1, 20, 10, 42, 21, 22, 33, 34, 25, 9, 8, 44, 57, 28, 6, 13, 0, 12, 37, 56, 2, 41, 7, 5, 29, 11, 17, 36, 15, 46, 59, 40, 50, 18, 39, 38, 27, 26, 35, 51, 52, 16, 3, 32, 54, 47, 30], DagStep.pock 41 [(309, 1), (311, 1), (313, 1), (314, 1), (315, 1), (93, 2), (29, 1), (12, 1), (73, 1), (9, 1), (54, 1), (34, 1), (10, 1), (24, 1), (11, 2)])
]

lemma witChunk5_ok : witChunk5.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk6 : List (ℕ × List ℕ × DagStep) := [
  (62, [3, 58, 29, 46, 5, 51, 42, 11, 16, 18, 12, 52, 33, 39, 61, 44, 36, 40, 8, 30, 6, 26, 13, 14, 54, 41, 57, 23, 24, 34, 59, 2, 32, 15, 56, 10, 19, 50, 45, 43, 49, 9, 28, 22, 0, 17, 25, 21, 53, 31, 55, 35, 48, 47, 7, 20, 4, 38, 37, 27, 60, 1], DagStep.pock 3 [(318, 1), (320, 1), (321, 1), (323, 1), (324, 1), (288, 1), (325, 1), (85, 1), (93, 1), (21, 3), (54, 1), (34, 1), (10, 1)]),
  (63, [62, 27, 5, 30, 52, 14, 61, 60, 39, 43, 49, 47, 37, 45, 34, 42, 22, 8, 51, 3, 50, 6, 16, 24, 9, 21, 26, 29, 7, 18, 58, 0, 35, 57, 32, 10, 48, 1, 2, 23, 19, 13, 15, 25, 17, 28, 20, 40, 54, 11, 59, 12, 56, 46, 38, 53, 41, 36, 33, 55, 44, 4, 31], DagStep.pock 2 [(329, 1), (332, 1), (334, 1), (337, 1), (9, 1), (7, 1), (11, 2)]),
  (64, [61, 2, 5, 9, 55, 53, 16, 4, 17, 15, 40, 41, 25, 33, 63, 6, 45, 50, 28, 29, 60, 26, 19, 21, 51, 27, 39, 49, 32, 7, 52, 20, 1, 62, 58, 54, 8, 10, 47, 59, 46, 48, 23, 22, 38, 30, 0, 57, 18, 13, 35, 34, 3, 37, 44, 42, 12, 36, 24, 14, 31, 56, 11, 43], DagStep.pock 2 [(338, 1), (340, 1), (342, 1), (19, 1), (273, 1), (343, 1), (20, 1), (137, 1), (205, 1), (93, 1), (95, 1), (54, 1), (21, 2), (24, 1)]),
  (65, [64, 12, 11, 45, 35, 30, 25, 22, 10, 3, 20, 37, 56, 62, 38, 1, 43, 49, 7, 24, 51, 60, 48, 18, 23, 36, 59, 9, 47, 6, 33, 14, 0, 52, 53, 19, 29, 34, 39, 42, 54, 61, 44, 27, 8, 2, 26, 63, 21, 15, 57, 40, 13, 4, 16, 46, 41, 28, 5, 55, 17, 58, 31, 50, 32], DagStep.pock 10 [(344, 1), (346, 1), (348, 1), (350, 1), (351, 1), (347, 1), (48, 1), (95, 2), (68, 1), (11, 6), (191, 1), (34, 1), (21, 1)]),
  (66, [5, 4, 33, 65, 28, 2, 26, 9, 21, 36, 13, 50, 48, 16, 7, 23, 31, 38, 18, 19, 6, 54, 43, 40, 8, 55, 35, 62, 53, 51, 20, 24, 61, 60, 32, 0, 37, 63, 39, 56, 44, 29, 52, 15, 17, 49, 58, 42, 34, 27, 47, 46, 59, 11, 22, 25, 57, 10, 30, 3, 12, 14, 45, 41, 64, 1], DagStep.pock 2 [(356, 1), (359, 1), (360, 1), (361, 1), (362, 1), (363, 1), (364, 1), (14, 1), (68, 1), (42, 1), (95, 1)]),
  (67, [64, 65, 0, 6, 5, 39, 30, 25, 50, 37, 43, 9, 21, 49, 62, 51, 18, 12, 7, 38, 3, 53, 44, 20, 19, 26, 11, 35, 56, 24, 58, 14, 1, 66, 32, 60, 61, 27, 36, 41, 16, 29, 23, 57, 45, 17, 4, 15, 48, 54, 59, 28, 63, 13, 22, 46, 47, 40, 55, 31, 10, 42, 8, 52, 34, 2, 33], DagStep.pock 14 [(367, 1), (368, 1), (369, 1), (370, 1), (371, 1), (372, 1), (373, 1), (374, 1), (375, 1), (41, 1), (118, 1), (205, 1), (11, 7), (93, 1), (95, 1), (34, 1), (24, 1), (21, 1)]),
  (68, [65, 2, 3, 41, 51, 58, 37, 18, 34, 36, 20, 67, 8, 43, 45, 5, 15, 50, 53, 27, 55, 19, 46, 39, 4, 57, 56, 29, 42, 61, 32, 23, 60, 13, 1, 66, 64, 26, 16, 9, 30, 49, 33, 31, 47, 0, 59, 24, 22, 62, 52, 17, 14, 40, 12, 48, 21, 28, 63, 10, 11, 38, 25, 6, 35, 44, 7, 54], DagStep.pock 2 [(378, 1), (380, 1), (383, 1), (384, 1), (385, 1), (386, 1), (387, 1), (14, 1)]),
  (69, [68, 37, 2, 22, 12, 63, 16, 7, 53, 11, 14, 13, 39, 20, 50, 51, 42, 40, 43, 41, 33, 58, 65, 1, 4, 45, 38, 8, 47, 19, 24, 9, 6, 36, 0, 31, 66, 46, 56, 5, 52, 61, 15, 57, 54, 55, 29, 48, 18, 17, 26, 28, 25, 27, 35, 10, 3, 67, 64, 23, 30, 60, 21, 49, 44, 59, 62, 32, 34], DagStep.pock 2 [(390, 1), (393, 1), (395, 1), (396, 1), (397, 1), (398, 1), (399, 1), (400, 1), (14, 1), (264, 1), (95, 1), (10, 1)]),
  (70, [67, 2, 42, 56, 45, 17, 25, 12, 29, 50, 60, 3, 51, 34, 26, 62, 14, 33, 32, 20, 23, 15, 6, 5, 8, 48, 69, 10, 28, 30, 31, 47, 58, 65, 16, 1, 68, 27, 13, 24, 52, 44, 57, 40, 19, 9, 66, 18, 35, 43, 7, 55, 36, 37, 49, 46, 54, 63, 64, 61, 21, 0, 59, 41, 39, 38, 22, 11, 4, 53], DagStep.pock 2 [(406, 1), (407, 1), (409, 1), (410, 1), (411, 1), (412, 1), (6, 1), (8, 1), (9, 1)]),
  (71, [70, 15, 36, 22, 47, 38, 27, 41, 31, 26, 14, 20, 10, 49, 3, 58, 30, 53, 59, 65, 24, 51, 61, 28, 68, 16, 13, 33, 45, 18, 66, 7, 6, 69, 8, 0, 55, 34, 48, 23, 32, 43, 29, 39, 44, 56, 50, 60, 21, 67, 12, 40, 17, 11, 5, 46, 19, 9, 42, 2, 54, 57, 37, 25, 52, 4, 63, 64, 1, 62, 35], DagStep.pock 2 [(415, 1), (417, 1), (419, 1), (421, 1), (422, 1), (149, 1), (423, 1), (424, 1), (12, 1), (34, 1)])
]

lemma witChunk6_ok : witChunk6.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk7 : List (ℕ × List ℕ × DagStep) := [
  (72, [1, 70, 71, 14, 25, 18, 12, 33, 19, 28, 35, 55, 62, 42, 20, 61, 66, 44, 68, 13, 37, 30, 47, 64, 49, 63, 15, 45, 50, 60, 17, 4, 48, 31, 39, 6, 69, 2, 0, 57, 46, 53, 59, 38, 52, 43, 36, 16, 9, 29, 51, 10, 5, 27, 3, 58, 34, 41, 24, 7, 22, 8, 56, 26, 21, 11, 54, 67, 23, 40, 32, 65], DagStep.pock 5 [(426, 1), (428, 1), (430, 1), (432, 1), (433, 1), (434, 1), (435, 1), (374, 1), (221, 1), (436, 1), (71, 1), (159, 1), (51, 1), (8, 1), (113, 1), (7, 1), (95, 1), (54, 1)]),
  (73, [72, 17, 51, 69, 6, 45, 35, 67, 63, 52, 54, 57, 11, 53, 31, 70, 7, 43, 25, 58, 44, 24, 8, 40, 26, 68, 1, 50, 42, 10, 12, 16, 34, 13, 49, 39, 0, 55, 21, 3, 66, 27, 37, 5, 9, 20, 18, 15, 61, 19, 41, 2, 65, 29, 47, 14, 28, 48, 64, 32, 46, 4, 71, 22, 30, 62, 60, 56, 38, 59, 23, 33, 36], DagStep.pock 17 [(441, 1), (442, 1), (443, 1), (444, 1), (445, 1), (446, 1), (447, 1), (163, 1), (448, 1), (221, 1), (159, 1), (89, 1), (113, 1), (7, 1), (54, 1), (21, 2), (11, 3)]),
  (74, [3, 70, 10, 19, 73, 56, 60, 22, 58, 21, 61, 40, 29, 49, 50, 20, 9, 27, 7, 14, 36, 32, 55, 16, 65, 26, 30, 42, 28, 35, 39, 4, 62, 48, 6, 5, 71, 2, 63, 54, 0, 17, 13, 51, 15, 52, 12, 33, 44, 24, 23, 53, 64, 46, 66, 59, 37, 41, 18, 57, 8, 47, 43, 31, 45, 38, 34, 69, 11, 25, 67, 68, 72, 1], DagStep.pock 3 [(453, 1), (455, 1), (456, 1), (457, 1), (458, 1), (459, 1), (460, 1), (461, 1), (462, 1), (448, 1), (463, 1), (464, 1), (8, 1), (21, 3), (24, 2), (7, 1), (54, 1)]),
  (75, [74, 43, 19, 40, 64, 58, 48, 47, 69, 39, 52, 38, 53, 24, 72, 62, 30, 73, 41, 45, 42, 61, 60, 68, 20, 7, 9, 46, 18, 8, 3, 15, 57, 49, 51, 11, 70, 0, 31, 55, 34, 10, 16, 26, 27, 5, 35, 22, 36, 21, 50, 2, 12, 44, 1, 33, 29, 32, 13, 14, 6, 54, 67, 65, 28, 56, 66, 71, 59, 17, 25, 23, 63, 4, 37], DagStep.pock 2 [(468, 1), (469, 1), (471, 1), (473, 1), (474, 1), (423, 1), (191, 1), (113, 1), (11, 1)]),
  (76, [1, 2, 25, 11, 34, 13, 36, 24, 26, 12, 52, 22, 60, 72, 48, 17, 20, 10, 61, 67, 54, 31, 28, 68, 59, 56, 69, 18, 0, 71, 30, 9, 35, 43, 70, 38, 33, 29, 73, 74, 50, 64, 41, 62, 39, 51, 49, 63, 23, 53, 15, 3, 27, 58, 55, 65, 14, 8, 21, 44, 47, 7, 16, 19, 6, 57, 75, 4, 45, 66, 40, 32, 5, 37, 42, 46], DagStep.pock 2 [(480, 1), (483, 1), (485, 1), (487, 1), (488, 1), (489, 1), (490, 1), (445, 1), (491, 1), (492, 1), (493, 1)]),
  (77, [76, 26, 17, 7, 46, 20, 60, 35, 9, 55, 58, 75, 42, 52, 8, 43, 15, 23, 31, 3, 48, 2, 19, 37, 51, 62, 70, 32, 11, 47, 66, 63, 54, 36, 71, 27, 64, 72, 0, 50, 59, 69, 30, 56, 16, 41, 67, 21, 18, 1, 34, 24, 68, 33, 61, 53, 45, 73, 28, 74, 57, 39, 25, 14, 6, 44, 65, 29, 10, 13, 22, 40, 5, 49, 12, 4, 38], DagStep.pock 2 [(497, 1), (501, 1), (506, 1), (507, 1), (508, 1), (509, 1), (510, 1), (7, 1)]),
  (78, [73, 4, 42, 17, 58, 48, 27, 2, 54, 55, 11, 65, 70, 33, 57, 8, 43, 16, 32, 13, 0, 39, 24, 14, 15, 67, 40, 51, 74, 31, 71, 21, 18, 28, 41, 30, 9, 52, 5, 72, 35, 60, 19, 29, 50, 75, 23, 22, 66, 12, 7, 44, 20, 69, 34, 61, 45, 64, 77, 38, 53, 63, 62, 10, 37, 26, 3, 46, 6, 56, 59, 49, 36, 47, 68, 25, 76, 1], DagStep.pock 2 [(516, 1), (517, 1), (521, 1), (525, 1), (526, 1), (527, 1), (50, 1)]),
  (79, [78, 35, 58, 40, 3, 67, 7, 57, 13, 6, 45, 62, 25, 26, 9, 70, 48, 14, 29, 15, 23, 27, 4, 44, 50, 36, 10, 73, 31, 41, 66, 22, 77, 32, 61, 18, 19, 2, 54, 0, 43, 20, 38, 75, 11, 71, 21, 65, 72, 33, 16, 53, 52, 69, 8, 30, 64, 49, 63, 55, 51, 74, 34, 28, 42, 68, 5, 47, 37, 12, 56, 1, 46, 17, 60, 59, 76, 24, 39], DagStep.pock 2 [(535, 1), (537, 1), (539, 1), (541, 1), (542, 1), (284, 1), (10, 2), (112, 1), (54, 1)]),
  (80, [1, 2, 75, 72, 73, 31, 56, 21, 35, 36, 12, 8, 59, 5, 27, 70, 25, 22, 32, 66, 62, 55, 18, 37, 40, 14, 46, 30, 29, 53, 28, 11, 64, 3, 60, 45, 0, 10, 38, 16, 77, 78, 4, 7, 6, 48, 23, 58, 44, 43, 67, 71, 20, 74, 52, 9, 54, 57, 47, 13, 17, 24, 61, 42, 39, 65, 33, 49, 50, 26, 51, 68, 15, 76, 19, 34, 79, 69, 41, 63], DagStep.pock 3 [(546, 1), (550, 1), (551, 1), (552, 1), (553, 1), (554, 1), (204, 1), (221, 1), (12, 1), (416, 1), (21, 4), (89, 1), (113, 1)]),
  (81, [80, 1, 12, 74, 44, 32, 34, 15, 38, 71, 57, 17, 28, 47, 50, 75, 21, 39, 69, 29, 60, 49, 16, 14, 78, 27, 70, 61, 35, 58, 37, 77, 25, 67, 4, 73, 8, 54, 18, 56, 0, 79, 68, 6, 36, 48, 46, 65, 42, 9, 23, 63, 52, 33, 30, 5, 59, 41, 11, 51, 20, 31, 64, 66, 2, 53, 10, 19, 45, 22, 43, 3, 55, 13, 76, 7, 72, 26, 62, 24, 40], DagStep.pock 6 [(556, 1), (557, 1), (559, 1), (560, 1), (561, 1), (563, 1), (564, 1), (565, 1), (205, 1), (34, 2), (206, 1), (8, 1), (89, 1), (95, 1), (11, 4), (24, 1)])
]

lemma witChunk7_ok : witChunk7.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk8 : List (ℕ × List ℕ × DagStep) := [
  (82, [1, 80, 56, 29, 35, 6, 11, 72, 53, 26, 20, 45, 18, 68, 12, 71, 62, 81, 5, 74, 77, 60, 67, 38, 47, 48, 41, 24, 73, 22, 51, 42, 31, 66, 58, 32, 17, 78, 44, 16, 27, 79, 2, 25, 52, 46, 75, 70, 9, 28, 55, 61, 36, 63, 13, 69, 10, 19, 0, 76, 7, 4, 21, 14, 43, 34, 33, 40, 57, 8, 59, 30, 39, 50, 15, 23, 49, 64, 3, 37, 65, 54], DagStep.pock 3 [(576, 1), (11, 3)]),
  (83, [80, 81, 0, 71, 36, 43, 21, 3, 66, 33, 14, 8, 44, 45, 70, 10, 26, 27, 17, 15, 22, 24, 32, 48, 75, 62, 47, 77, 30, 54, 51, 63, 76, 9, 29, 23, 64, 25, 13, 4, 1, 82, 40, 11, 46, 39, 61, 79, 16, 49, 68, 74, 38, 37, 12, 72, 56, 55, 65, 67, 60, 58, 50, 34, 7, 20, 35, 5, 52, 28, 31, 19, 6, 73, 53, 59, 18, 57, 69, 78, 42, 2, 41], DagStep.pock 37 [(580, 1), (582, 1), (583, 1), (584, 1), (585, 1), (586, 1), (149, 1), (587, 1), (222, 1), (51, 1), (37, 1), (11, 5), (24, 2), (95, 1), (54, 1), (34, 1), (10, 1), (21, 1)]),
  (84, [1, 82, 26, 76, 34, 3, 20, 27, 21, 43, 32, 39, 17, 6, 70, 35, 50, 36, 60, 71, 59, 46, 10, 16, 18, 42, 29, 14, 0, 38, 78, 19, 52, 30, 58, 15, 28, 75, 11, 9, 4, 22, 81, 2, 57, 7, 49, 80, 63, 56, 62, 40, 51, 44, 66, 77, 13, 48, 33, 47, 23, 12, 24, 37, 73, 67, 65, 41, 54, 69, 83, 45, 5, 64, 31, 53, 25, 68, 55, 8, 72, 74, 79, 61], DagStep.pock 2 [(591, 1), (593, 1), (596, 1), (598, 1), (600, 1), (601, 1), (602, 1), (603, 1), (592, 1), (71, 1), (205, 1), (112, 1), (113, 1), (24, 2), (7, 1), (95, 1), (11, 1)]),
  (85, [84, 73, 61, 70, 5, 53, 19, 69, 41, 75, 71, 62, 57, 4, 54, 10, 24, 77, 47, 82, 56, 39, 17, 63, 72, 26, 50, 25, 18, 6, 68, 1, 33, 46, 32, 3, 64, 29, 49, 44, 8, 48, 0, 11, 23, 14, 79, 31, 65, 15, 43, 9, 13, 22, 27, 80, 30, 74, 60, 7, 37, 2, 28, 45, 67, 21, 12, 58, 34, 59, 66, 78, 16, 83, 51, 38, 52, 81, 20, 55, 35, 40, 76, 36, 42], DagStep.pock 2 [(606, 1), (609, 1), (611, 1), (613, 1), (614, 1), (615, 1), (616, 1), (70, 1), (605, 1), (205, 1), (68, 1), (112, 1), (113, 1)]),
  (86, [83, 2, 57, 51, 18, 22, 16, 3, 45, 12, 41, 42, 60, 4, 9, 78, 0, 11, 58, 32, 79, 72, 65, 66, 24, 48, 64, 75, 39, 30, 70, 33, 77, 59, 47, 68, 14, 49, 80, 54, 56, 23, 35, 1, 84, 28, 34, 67, 63, 69, 82, 40, 73, 44, 43, 25, 81, 76, 7, 85, 74, 27, 53, 6, 13, 20, 19, 61, 37, 21, 10, 46, 55, 15, 52, 8, 26, 38, 17, 71, 36, 5, 31, 29, 62, 50], DagStep.pock 2 [(624, 1), (297, 1)]),
  (87, [1, 86, 42, 33, 4, 46, 19, 79, 51, 74, 56, 9, 28, 41, 22, 75, 13, 39, 15, 29, 24, 16, 21, 36, 31, 26, 27, 32, 63, 83, 14, 81, 66, 78, 68, 69, 25, 34, 80, 48, 37, 76, 84, 85, 0, 53, 82, 40, 67, 7, 35, 12, 30, 77, 58, 45, 64, 11, 73, 47, 71, 57, 62, 70, 65, 50, 55, 60, 59, 54, 23, 3, 72, 5, 20, 8, 18, 17, 61, 52, 6, 38, 49, 10, 44, 2, 43], DagStep.pock 5 [(628, 1), (629, 1), (630, 1), (631, 1), (633, 1), (634, 1), (635, 1), (636, 1), (622, 1), (30, 1), (10, 2), (9, 1), (7, 1), (11, 4), (54, 1), (34, 1)]),
  (88, [1, 2, 32, 65, 54, 64, 47, 10, 18, 83, 27, 5, 75, 68, 57, 7, 63, 87, 52, 8, 28, 37, 72, 66, 44, 34, 51, 11, 61, 48, 20, 6, 25, 46, 74, 56, 73, 3, 58, 16, 38, 78, 70, 45, 85, 86, 55, 22, 33, 23, 40, 77, 69, 4, 60, 82, 12, 19, 30, 80, 24, 0, 35, 79, 59, 50, 15, 21, 43, 53, 36, 76, 26, 39, 67, 81, 62, 41, 13, 31, 14, 84, 29, 71, 49, 9, 17, 42], DagStep.pock 2 [(639, 1), (642, 1), (645, 1), (648, 1), (650, 1), (651, 1), (364, 1), (652, 1), (223, 1), (41, 1), (33, 1), (164, 1), (94, 1)]),
  (89, [88, 7, 35, 73, 65, 47, 71, 40, 39, 30, 21, 43, 52, 22, 10, 4, 24, 29, 57, 72, 12, 77, 8, 38, 5, 26, 2, 37, 33, 85, 9, 32, 68, 70, 63, 69, 46, 74, 75, 28, 34, 61, 6, 87, 0, 81, 53, 15, 23, 41, 17, 48, 49, 58, 67, 45, 36, 66, 78, 84, 64, 59, 31, 16, 76, 11, 80, 50, 83, 62, 86, 51, 55, 3, 79, 56, 20, 18, 25, 19, 42, 14, 13, 60, 54, 27, 82, 1, 44], DagStep.pock 2 [(659, 1), (660, 1), (661, 1), (663, 1), (665, 1), (667, 1), (668, 1), (142, 1), (42, 1), (94, 1), (95, 1), (34, 1), (21, 2)]),
  (90, [1, 2, 50, 71, 28, 34, 47, 51, 78, 54, 6, 37, 32, 73, 17, 8, 75, 24, 30, 15, 13, 53, 46, 58, 22, 63, 80, 33, 49, 12, 45, 23, 10, 68, 85, 19, 69, 7, 62, 25, 29, 89, 86, 5, 41, 87, 88, 39, 18, 61, 55, 42, 38, 11, 35, 83, 52, 57, 16, 72, 81, 14, 65, 59, 74, 76, 36, 43, 31, 67, 26, 9, 56, 40, 77, 44, 66, 79, 21, 4, 70, 20, 82, 27, 64, 60, 0, 3, 84, 48], DagStep.pock 2 [(677, 1), (679, 1), (682, 1), (684, 1), (685, 1), (686, 1), (687, 1), (115, 1), (39, 1), (113, 1), (9, 1), (34, 1)]),
  (91, [90, 85, 74, 44, 19, 8, 10, 61, 20, 77, 41, 12, 3, 38, 9, 88, 39, 66, 69, 7, 14, 23, 48, 89, 15, 26, 65, 33, 86, 28, 40, 31, 63, 56, 68, 17, 32, 11, 35, 30, 18, 47, 36, 84, 53, 0, 5, 16, 46, 71, 82, 80, 29, 70, 13, 49, 78, 87, 52, 81, 2, 51, 24, 21, 83, 76, 67, 42, 1, 75, 64, 25, 57, 4, 62, 50, 59, 27, 34, 22, 73, 58, 79, 55, 60, 72, 43, 54, 6, 37, 45], DagStep.pock 2 [(692, 1), (697, 1), (698, 1), (699, 1), (700, 1), (306, 1), (688, 1), (137, 1), (34, 1), (21, 2)])
]

lemma witChunk8_ok : witChunk8.all (checkWitness dagTable 827) = true := by decide +kernel

def witChunk9 : List (ℕ × List ℕ × DagStep) := [
  (92, [89, 2, 5, 51, 81, 50, 0, 27, 25, 72, 48, 30, 23, 17, 42, 85, 13, 55, 73, 7, 69, 8, 11, 39, 26, 20, 38, 4, 77, 37, 15, 59, 21, 45, 58, 60, 9, 29, 24, 63, 75, 57, 35, 44, 79, 3, 88, 86, 40, 10, 41, 91, 64, 66, 19, 43, 61, 68, 74, 49, 6, 78, 36, 18, 84, 22, 83, 80, 52, 65, 71, 53, 87, 14, 54, 76, 32, 70, 46, 33, 31, 82, 62, 67, 28, 16, 34, 56, 47, 12, 90, 1], DagStep.pock 2 [(704, 1), (705, 1), (708, 1), (710, 1), (712, 1), (713, 1), (714, 1), (715, 1), (118, 1), (112, 1), (89, 1), (7, 1)]),
  (93, [1, 91, 0, 14, 72, 60, 80, 17, 52, 85, 51, 29, 62, 21, 58, 11, 6, 4, 38, 15, 87, 56, 16, 82, 33, 89, 24, 73, 26, 23, 43, 8, 9, 55, 67, 74, 13, 64, 22, 31, 57, 53, 48, 50, 65, 90, 92, 45, 78, 20, 32, 12, 75, 40, 7, 41, 63, 30, 71, 34, 81, 86, 88, 54, 77, 5, 36, 76, 10, 59, 3, 68, 19, 66, 69, 49, 84, 83, 37, 25, 18, 79, 28, 70, 61, 35, 39, 44, 42, 27, 47, 2, 46], DagStep.pock 3 [(721, 1), (723, 1), (724, 1), (727, 1), (728, 1), (730, 1), (731, 1), (732, 1), (284, 1), (733, 1), (734, 1), (7, 1), (34, 1), (10, 1), (11, 1)]),
  (94, [91, 90, 76, 62, 27, 53, 56, 58, 11, 24, 25, 70, 89, 59, 30, 46, 57, 77, 52, 19, 38, 43, 8, 83, 0, 20, 67, 80, 39, 48, 86, 29, 28, 71, 42, 33, 14, 21, 12, 88, 32, 75, 15, 44, 6, 84, 3, 2, 17, 31, 66, 40, 37, 35, 82, 69, 68, 23, 4, 34, 63, 47, 36, 16, 41, 74, 55, 50, 85, 10, 93, 73, 26, 13, 54, 45, 7, 64, 65, 22, 51, 60, 79, 72, 81, 5, 61, 18, 78, 49, 87, 9, 92, 1], DagStep.pock 2 [(739, 1), (743, 1), (745, 1), (747, 1), (748, 1), (749, 1), (54, 2), (96, 1), (7, 1), (24, 1)]),
  (95, [4, 94, 2, 91, 0, 19, 36, 51, 7, 66, 35, 68, 69, 53, 37, 70, 20, 29, 54, 84, 61, 23, 44, 72, 83, 27, 31, 45, 79, 85, 12, 76, 64, 62, 16, 73, 80, 34, 88, 38, 17, 52, 8, 55, 13, 89, 92, 1, 93, 46, 75, 58, 43, 87, 28, 59, 26, 25, 41, 57, 24, 74, 65, 40, 10, 33, 71, 50, 22, 11, 67, 63, 49, 15, 9, 82, 18, 30, 32, 78, 21, 14, 60, 6, 56, 77, 42, 86, 39, 81, 48, 3, 90, 5, 47], DagStep.pock 5 [(752, 1), (754, 1), (755, 1), (756, 1), (462, 1), (751, 1), (204, 1), (27, 1), (9, 2), (610, 1), (16, 1), (8, 1), (89, 1), (21, 3), (95, 1), (10, 1), (11, 1)]),
  (96, [1, 2, 61, 91, 22, 53, 92, 50, 41, 24, 84, 16, 38, 83, 90, 30, 72, 88, 31, 21, 10, 70, 20, 59, 13, 40, 44, 89, 19, 9, 26, 29, 46, 48, 43, 80, 33, 87, 68, 67, 32, 37, 56, 95, 35, 78, 77, 81, 93, 94, 34, 4, 73, 42, 3, 45, 54, 71, 11, 79, 57, 12, 5, 65, 23, 7, 64, 74, 85, 25, 75, 36, 82, 55, 51, 6, 76, 86, 69, 66, 49, 47, 52, 15, 62, 8, 27, 28, 63, 58, 39, 0, 60, 17, 18, 14], DagStep.pock 2 [(758, 1), (760, 1), (762, 1), (763, 1), (764, 1), (757, 1), (765, 1), (766, 1), (767, 1), (751, 1), (690, 1), (71, 1), (96, 1), (15, 1), (93, 1), (42, 1), (89, 1), (95, 1)]),
  (97, [96, 93, 75, 56, 55, 14, 81, 30, 43, 29, 7, 18, 36, 17, 32, 88, 35, 45, 92, 90, 77, 76, 63, 65, 72, 57, 27, 59, 86, 94, 34, 38, 73, 83, 70, 84, 71, 87, 44, 85, 1, 28, 91, 80, 49, 54, 74, 50, 0, 3, 21, 40, 41, 82, 15, 66, 53, 67, 89, 78, 60, 79, 64, 8, 61, 51, 4, 6, 19, 20, 33, 31, 24, 39, 69, 37, 10, 2, 62, 58, 23, 13, 26, 12, 25, 9, 52, 11, 95, 68, 5, 16, 47, 42, 22, 46, 48], DagStep.pock 11 [(768, 1), (771, 1), (772, 1), (773, 1), (774, 1), (775, 1), (84, 1), (776, 1), (10, 3), (142, 1), (96, 1), (24, 3), (51, 1), (42, 1), (113, 1), (11, 5), (95, 1), (54, 1)]),
  (98, [95, 96, 25, 10, 91, 92, 84, 35, 36, 30, 28, 53, 58, 90, 27, 78, 16, 29, 26, 89, 42, 32, 93, 9, 49, 56, 75, 83, 66, 18, 82, 34, 54, 51, 97, 24, 38, 20, 17, 50, 94, 37, 11, 33, 45, 74, 12, 57, 21, 1, 2, 72, 87, 6, 5, 13, 62, 61, 67, 69, 44, 39, 7, 70, 19, 81, 68, 71, 8, 55, 65, 4, 88, 48, 41, 22, 14, 31, 79, 15, 63, 43, 46, 0, 73, 59, 77, 80, 47, 3, 60, 86, 64, 52, 23, 85, 40, 76], DagStep.pock 2 [(785, 1), (787, 1), (789, 1), (790, 1), (751, 1), (791, 1), (792, 1)]),
  (99, [98, 42, 78, 33, 83, 4, 74, 1, 30, 7, 79, 8, 6, 82, 67, 80, 57, 17, 14, 23, 43, 51, 34, 60, 26, 29, 11, 13, 37, 5, 9, 52, 40, 32, 88, 48, 22, 12, 62, 35, 77, 3, 25, 45, 28, 2, 39, 44, 27, 0, 56, 20, 65, 15, 94, 24, 97, 68, 91, 19, 90, 92, 16, 31, 18, 41, 81, 84, 75, 55, 47, 64, 38, 72, 69, 87, 85, 61, 93, 89, 46, 58, 66, 10, 50, 76, 86, 36, 63, 21, 95, 73, 53, 70, 96, 59, 54, 71, 49], DagStep.pock 2 [(799, 1), (801, 1), (803, 1), (804, 1), (805, 1), (806, 1), (54, 2), (10, 2)]),
  (100, [97, 2, 47, 0, 60, 73, 25, 41, 28, 75, 88, 82, 18, 85, 29, 9, 77, 55, 67, 51, 50, 78, 38, 69, 79, 65, 36, 53, 54, 31, 87, 93, 15, 4, 62, 40, 76, 64, 27, 86, 56, 3, 66, 83, 42, 92, 8, 80, 89, 94, 1, 98, 52, 99, 39, 26, 74, 58, 71, 24, 11, 17, 81, 14, 70, 90, 22, 44, 32, 48, 49, 21, 61, 30, 20, 34, 63, 46, 45, 68, 12, 6, 84, 95, 37, 59, 23, 35, 72, 13, 43, 96, 33, 16, 57, 7, 91, 19, 10, 5], DagStep.pock 2 [(810, 1), (813, 1), (815, 1), (818, 1), (820, 1), (821, 1), (822, 1), (823, 1), (824, 1), (825, 1), (826, 1), (306, 1), (39, 1), (32, 1), (137, 1), (16, 1)])
]

lemma witChunk9_ok : witChunk9.all (checkWitness dagTable 827) = true := by decide +kernel

def allWitnesses : List (ℕ × List ℕ × DagStep) := witChunk0 ++ witChunk1 ++ witChunk2 ++ witChunk3 ++ witChunk4 ++ witChunk5 ++ witChunk6 ++ witChunk7 ++ witChunk8 ++ witChunk9

lemma allWitnesses_ok : allWitnesses.all (checkWitness dagTable 827) = true := by
  simp only [allWitnesses, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨witChunk0_ok, witChunk1_ok⟩, witChunk2_ok⟩, witChunk3_ok⟩, witChunk4_ok⟩, witChunk5_ok⟩, witChunk6_ok⟩, witChunk7_ok⟩, witChunk8_ok⟩, witChunk9_ok⟩

lemma allWitnesses_covers : (List.range' 2 99).all (fun n => allWitnesses.any (fun w => w.1 == n)) = true := by decide +kernel

end A380386H1

theorem OMA.solution : OMA.R_oeis_a380386_R1.H1 := by
  intro n hn100 hn2
  have hmem_range : n ∈ List.range' 2 99 := by
    rw [List.mem_range']
    exact ⟨n - 2, by omega, by omega⟩
  have hcov := List.all_eq_true.mp A380386H1.allWitnesses_covers n hmem_range
  rw [List.any_eq_true] at hcov
  obtain ⟨w, hw_mem, hw_eq⟩ := hcov
  simp only [beq_iff_eq] at hw_eq
  have hok := List.all_eq_true.mp A380386H1.allWitnesses_ok w hw_mem
  have hgood := A380386H1.checkWitness_sound A380386H1.dagTable 827 w A380386H1.dag_primes_ok hok
  rw [hw_eq] at hgood
  exact ⟨Nat.ofDigits n w.2.1, hgood⟩
