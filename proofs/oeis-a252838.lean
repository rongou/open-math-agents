import OMAStatements.S_oeis_a252838

-- Problem: oeis-a252838 (statement written in this run, statements/oeis-a252838.lean)
-- Credit: @julianibarz

namespace OMA.YellowstoneProof

open OMA.S_oeis_a252838

private lemma prefix_length (i : ℕ) : (yellowstonePrefix i).length = i + 3 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [yellowstonePrefix, ih]

private lemma prefix_getD_le {k m i : ℕ} (hkm : k ≤ m)
    (hi : i < (yellowstonePrefix k).length) :
    (yellowstonePrefix k).getD i 0 = (yellowstonePrefix m).getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [ih, yellowstonePrefix, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [prefix_length] at hi ⊢; omega)]

private lemma yellowstone_eq_getD {j i : ℕ} (hj : 1 ≤ j) (hi : j ≤ i + 3) :
    yellowstone j = (yellowstonePrefix i).getD (j - 1) 0 := by
  rw [yellowstone, if_neg (by omega)]
  exact prefix_getD_le (by omega) (by rw [prefix_length]; omega)

private lemma prefix_mem {m i : ℕ} :
    m ∈ yellowstonePrefix i ↔ ∃ j, 1 ≤ j ∧ j ≤ i + 3 ∧ yellowstone j = m := by
  constructor
  · intro hm
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hm
    refine ⟨j + 1, by omega, by rw [prefix_length] at hj; omega, ?_⟩
    rw [yellowstone_eq_getD (j := j + 1) (i := i) (by omega)
      (by rw [prefix_length] at hj; omega)]
    simpa [List.getD_eq_getElem?_getD, hj] using heq
  · rintro ⟨j, hj, hji, rfl⟩
    have hlt : j - 1 < (yellowstonePrefix i).length := by rw [prefix_length]; omega
    rw [yellowstone_eq_getD hj hji, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt

private lemma step_eq (i : ℕ) :
    yellowstone (i + 4) = nextYellowstone (yellowstonePrefix i) := by
  rw [yellowstone_eq_getD (i := i + 1) (by omega) (by omega),
    yellowstonePrefix, List.getD_eq_getElem?_getD]
  have heq : i + 4 - 1 = (yellowstonePrefix i).length := by rw [prefix_length]; omega
  rw [heq, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

private lemma yellowstone_zero : yellowstone 0 = 0 := rfl
private lemma yellowstone_one : yellowstone 1 = 1 := rfl
private lemma yellowstone_two : yellowstone 2 = 2 := rfl
private lemma yellowstone_three : yellowstone 3 = 3 := rfl

private def eligible (i m : ℕ) : Prop :=
  0 < m ∧ m ∉ yellowstonePrefix i ∧
    1 < Nat.gcd m (yellowstone (i + 2)) ∧ Nat.Coprime m (yellowstone (i + 3))

private lemma step_inf (i : ℕ) : yellowstone (i + 4) = sInf {m | eligible i m} := by
  rw [step_eq, nextYellowstone]
  unfold eligible Nat.Coprime
  rw [yellowstone_eq_getD (i := i) (by omega : 1 ≤ i + 2) (by omega),
    yellowstone_eq_getD (i := i) (by omega : 1 ≤ i + 3) (by omega), prefix_length]
  simp only [show i + 3 - 2 = i + 2 - 1 by omega]

private lemma step_min {i m : ℕ} (hm : eligible i m) : yellowstone (i + 4) ≤ m := by
  rw [step_inf]
  exact Nat.sInf_le hm

private lemma eligible_exists (i : ℕ) (hx : 1 < yellowstone (i + 2))
    (hz : 1 < yellowstone (i + 3))
    (hcop : Nat.Coprime (yellowstone (i + 2)) (yellowstone (i + 3))) :
    ∃ m, eligible i m := by
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes ((yellowstonePrefix i).sum + 1)
  let x := yellowstone (i + 2)
  let z := yellowstone (i + 3)
  have hxpos : 0 < x := by exact lt_trans Nat.zero_lt_one hx
  have hzpos : 0 < z := by exact lt_trans Nat.zero_lt_one hz
  have hzmem : z ∈ yellowstonePrefix i :=
    prefix_mem.mpr ⟨i + 3, by omega, le_rfl, rfl⟩
  have hzlt : z < p := (List.le_sum_of_mem hzmem).trans_lt (by omega)
  have hpcop : Nat.Coprime p z :=
    hp.coprime_iff_not_dvd.mpr fun hd => (not_le_of_gt hzlt) (Nat.le_of_dvd hzpos hd)
  refine ⟨x * p, Nat.mul_pos hxpos hp.pos, ?_, ?_, hcop.mul_left hpcop⟩
  · intro hmem
    have hsum := List.le_sum_of_mem hmem
    have hle := Nat.le_mul_of_pos_left p hxpos
    omega
  · exact hx.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hxpos)
      (Nat.dvd_gcd (dvd_mul_right x p) dvd_rfl))

private lemma step_state (i : ℕ) :
    (1 < yellowstone (i + 2) ∧ 1 < yellowstone (i + 3) ∧
      Nat.Coprime (yellowstone (i + 2)) (yellowstone (i + 3))) ∧
    eligible i (yellowstone (i + 4)) := by
  have aux : ∀ j, 1 < yellowstone (j + 2) → 1 < yellowstone (j + 3) →
      Nat.Coprime (yellowstone (j + 2)) (yellowstone (j + 3)) →
      eligible j (yellowstone (j + 4)) := by
    intro j hx hz hcop
    rw [step_inf]
    exact Nat.sInf_mem (eligible_exists j hx hz hcop)
  induction i with
  | zero =>
    have hbase : 1 < yellowstone (0 + 2) ∧ 1 < yellowstone (0 + 3) ∧
        Nat.Coprime (yellowstone (0 + 2)) (yellowstone (0 + 3)) := by
      change 1 < yellowstone 2 ∧ 1 < yellowstone 3 ∧ Nat.Coprime (yellowstone 2) (yellowstone 3)
      rw [yellowstone_two, yellowstone_three]
      decide
    exact ⟨hbase, aux 0 hbase.1 hbase.2.1 hbase.2.2⟩
  | succ i ih =>
    obtain ⟨hprev, hpos, _, hgcd, hcop⟩ := ih
    have hnew : 1 < yellowstone (i + 4) :=
      hgcd.trans_le (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))
    exact ⟨⟨hprev.2.1, hnew, hcop.symm⟩, aux (i + 1) hprev.2.1 hnew hcop.symm⟩

private lemma yellowstone_inj : Function.Injective yellowstone := by
  suffices h : ∀ j k, j < k → yellowstone j ≠ yellowstone k by
    intro j k he
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact (h j k hjk he).elim
    · rfl
    · exact (h k j hkj he.symm).elim
  intro j k hjk he
  by_cases hk : k < 4
  · interval_cases k <;> interval_cases j <;>
      simp [yellowstone_zero, yellowstone_one, yellowstone_two, yellowstone_three] at he
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 4 := ⟨k - 4, by omega⟩
    have hs := (step_state i).2
    by_cases hj : j = 0
    · subst j
      rw [yellowstone_zero] at he
      exact hs.1.ne' he.symm
    · exact hs.2.1 (prefix_mem.mpr ⟨j, by omega, by omega, he⟩)

private lemma sInf_eq_of_least {P : ℕ → Prop} (m : ℕ)
    (hm : P m) (hmin : ∀ j < m, ¬ P j) : sInf {x : ℕ | P x} = m :=
  le_antisymm (Nat.sInf_le hm)
    (le_csInf ⟨m, hm⟩ fun x hx => not_lt.mp fun hlt => hmin x hlt hx)

private lemma run_length {k r : ℕ} (hr : isEvenRunLen k r) : evenRunLen k = r := by
  apply sInf_eq_of_least r hr.2
  intro j hj hodd
  exact (Nat.not_even_iff_odd.mpr hodd) (hr.1 j hj)

private lemma run_value {k r q : ℕ} (hr : isEvenRunLen k r)
    (hpos : 0 < r) (hval : yellowstone (k + (2 * r - 1)) = 2 * q) :
    a252838At k = q := by
  simp [a252838At, run_length hr, Nat.ne_of_gt hpos, hval]

private def primeIndex (k : ℕ) : Prop :=
  1 ≤ k ∧ Nat.Prime (yellowstone k)

private def primeState (k p : ℕ) : Prop :=
  4 ≤ k ∧ yellowstone k = p ∧
    ∀ t, Nat.Prime t → ((∃ j ≤ k, yellowstone j = t) ↔ t ≤ p)

private lemma prime_index_nth {m k : ℕ}
    (hs : primeState k (Nat.nth Nat.Prime m)) : Nat.nth primeIndex m = k := by
  classical
  let p := Nat.nth Nat.Prime m
  have hp : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m
  have hkp : primeIndex k := ⟨by have := hs.1; omega, hs.2.1 ▸ hp⟩
  have hc : Nat.count primeIndex k = Nat.count Nat.Prime p := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun j _ => yellowstone j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hle : yellowstone j ≤ p :=
        (hs.2.2 _ hj.2.2).mp ⟨j, hj.1.le, rfl⟩
      refine ⟨lt_of_le_of_ne hle ?_, hj.2.2⟩
      intro he
      exact hj.1.ne (yellowstone_inj (he.trans hs.2.1.symm))
    · intro j _ l _ h
      exact yellowstone_inj h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨j, hj, hjt⟩ := (hs.2.2 t ht.2).mpr ht.1.le
      have hjlt : j < k := by
        refine lt_of_le_of_ne hj ?_
        rintro rfl
        exact ht.1.ne (hjt.symm.trans hs.2.1)
      have hjpos : 1 ≤ j := by
        by_contra! hn
        have : j = 0 := by omega
        subst j
        rw [yellowstone_zero] at hjt
        exact ht.2.ne_zero hjt.symm
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hjpos, hjt ▸ ht.2⟩, hjt⟩
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hc
  rw [← hc]
  exact Nat.nth_count hkp

private lemma run_pos {k r : ℕ} (hf : Even (yellowstone (k + 1)))
    (hr : isEvenRunLen k r) : 0 < r := by
  by_contra! hn
  have : r = 0 := by omega
  subst r
  exact (Nat.not_even_iff_odd.mpr (by simpa using hr.2)) hf

private lemma run_suffix {k r s : ℕ} (hr : isEvenRunLen k r) (hs : s ≤ r) :
    isEvenRunLen (k + 2 * s) (r - s) := by
  constructor
  · intro j hj
    rw [show k + 2 * s + 2 * j + 1 = k + 2 * (s + j) + 1 by omega]
    exact hr.1 (s + j) (by omega)
  · rw [show k + 2 * s + 2 * (r - s) + 1 = k + 2 * r + 1 by omega]
    exact hr.2

private lemma odd_term_eq_prime {i q : ℕ} (hq : Nat.Prime q)
    (hnew : q ∉ yellowstonePrefix i)
    (hdbl : yellowstone (i + 2) = 2 * q)
    (hodd : Odd (yellowstone (i + 4))) : yellowstone (i + 4) = q := by
  obtain ⟨hprev, hpos, _, hgcd, _⟩ := step_state i
  have hd : q ∣ yellowstone (i + 4) := by
    obtain ⟨d, hd, hdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hgcd)
    have hdlast : d ∣ 2 * q := by
      rw [← hdbl]
      exact dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    rcases hd.dvd_mul.mp hdlast with htwo | hq'
    · have hdeq := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp htwo
      have htwo' : 2 ∣ yellowstone (i + 4) :=
        hdeq ▸ dvd_trans hdvd (Nat.gcd_dvd_left _ _)
      exact ((Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr htwo')).elim
    · have hdeq := (Nat.prime_dvd_prime_iff_eq hd hq).mp hq'
      exact hdeq ▸ dvd_trans hdvd (Nat.gcd_dvd_left _ _)
  have hcop := hprev.2.2
  rw [hdbl, Nat.coprime_mul_iff_left] at hcop
  have heligible : eligible i q := by
    refine ⟨hq.pos, hnew, ?_, hcop.2⟩
    rw [hdbl, Nat.gcd_eq_left_iff_dvd.mpr (dvd_mul_left q 2)]
    exact hq.one_lt
  exact (step_min heligible).antisymm (Nat.le_of_dvd hpos hd)

-- A later prime before the terminator would have the same final even term.
private lemma run_no_prime (hc : conjectureA252837) {k p r q : ℕ}
    (hs : primeState k p) (hp97 : 97 ≤ p)
    (hr : isEvenRunLen k r) (hrpos : 0 < r)
    (hdbl : yellowstone (k + (2 * r - 1)) = 2 * q)
    (hqmin : ∀ t, Nat.Prime t → p < t → q ≤ t) :
    ∀ j, k < j → j < k + 2 * r + 1 → ¬ Nat.Prime (yellowstone j) := by
  intro j hkj hjend hjprime
  have hpj : p < yellowstone j := by
    by_contra! hle
    obtain ⟨l, hl, hlj⟩ := (hs.2.2 _ hjprime).mpr hle
    have := yellowstone_inj hlj
    omega
  by_cases hjodd : (j - k) % 2 = 1
  · have hi : j = k + 2 * ((j - k) / 2) + 1 := by omega
    have he : Even (yellowstone j) := hi ▸ hr.1 ((j - k) / 2) (by omega)
    have := hjprime.even_iff.mp he
    omega
  · let s := (j - k) / 2
    have hi : j = k + 2 * s := by dsimp [s]; omega
    have hsle : s ≤ r := by omega
    obtain ⟨he, rj, qj, hrj, _, hqj, hdblj, _⟩ := hc j (by omega) hjprime (by omega)
    have hrs : isEvenRunLen j (r - s) := hi ▸ run_suffix hr hsle
    have hreq : rj = r - s := (run_length hrj).symm.trans (run_length hrs)
    have hrjpos := run_pos he hrj
    rw [show j + (2 * rj - 1) = k + (2 * r - 1) by omega, hdbl] at hdblj
    have := hqmin _ hjprime hpj
    omega

private lemma prime_state_step (hc : conjectureA252837) {k p q : ℕ}
    (hs : primeState k p) (hp97 : 97 ≤ p)
    (hq : Nat.Prime q) (hpq : p < q)
    (hqmin : ∀ t, Nat.Prime t → p < t → q ≤ t)
    {r : ℕ} (hr : isEvenRunLen k r) (hrpos : 0 < r)
    (hdbl : yellowstone (k + (2 * r - 1)) = 2 * q) :
    primeState (k + 2 * r + 1) q := by
  let l := k + 2 * r + 1
  have hkl : k < l := by dsimp [l]; omega
  have hl : 4 ≤ l := hs.1.trans hkl.le
  have hend : ∀ j, k < j → j < l → ¬ Nat.Prime (yellowstone j) :=
    run_no_prime hc hs hp97 hr hrpos hdbl hqmin
  have hnew : q ∉ yellowstonePrefix (l - 4) := by
    intro hmem
    obtain ⟨j, _, hj, hjq⟩ := prefix_mem.mp hmem
    have hjp : Nat.Prime (yellowstone j) := hjq ▸ hq
    by_cases hjk : j ≤ k
    · have := (hs.2.2 q hq).mp ⟨j, hjk, hjq⟩
      omega
    · exact hend j (by omega) (by omega) hjp
  have hlast : yellowstone l = q := by
    have heq : l - 4 + 4 = l := by omega
    rw [← heq]
    apply odd_term_eq_prime hq hnew
    · rw [show l - 4 + 2 = k + (2 * r - 1) by dsimp [l]; omega]
      exact hdbl
    · rw [heq]
      exact hr.2
  refine ⟨hl, hlast, ?_⟩
  intro t ht
  constructor
  · rintro ⟨j, hjl, hjt⟩
    by_cases hjk : j ≤ k
    · exact ((hs.2.2 t ht).mp ⟨j, hjk, hjt⟩).trans hpq.le
    · have hj : j = l := by
        by_contra hn
        exact hend j (by omega) (by omega) (hjt ▸ ht)
      rw [hj, hlast] at hjt
      exact hjt.symm.le
  · intro htq
    by_cases htp : t ≤ p
    · obtain ⟨j, hj, hjt⟩ := (hs.2.2 t ht).mpr htp
      exact ⟨j, hj.trans hkl.le, hjt⟩
    · have htq' : t = q := htq.antisymm (hqmin t ht (by omega))
      exact ⟨l, le_rfl, hlast.trans htq'.symm⟩

private lemma successor_prime {m q : ℕ} (hq : Nat.Prime q)
    (hgt : Nat.nth Nat.Prime m < q)
    (hmin : ∀ t, Nat.Prime t → Nat.nth Nat.Prime m < t → q ≤ t) :
    q = Nat.nth Nat.Prime (m + 1) := by
  refine (hmin _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) ?_).antisymm ?_
  · exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)
  · by_contra! hlt
    exact hgt.not_ge (Nat.le_nth_of_lt_nth_succ hlt hq)

private def gcdFast : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdFast fuel b (a % b)

private lemma gcdFast_eq (fuel a b : ℕ) (h : b ≤ fuel) : gcdFast fuel a b = Nat.gcd a b := by
  induction fuel generalizing a b with
  | zero =>
    have hb : b = 0 := by omega
    subst hb
    simp [gcdFast]
  | succ fuel ih =>
    cases b with
    | zero => simp [gcdFast]
    | succ b =>
      simp only [gcdFast]
      rw [ih (b + 1) (a % (b + 1)) (by have := Nat.mod_lt a (by omega : 0 < b + 1); omega)]
      rw [Nat.gcd_comm (b + 1) (a % (b + 1)), ← Nat.gcd_rec, Nat.gcd_comm]

private def candidateB (L : List ℕ) (x z m : ℕ) : Bool :=
  (0 < m) && (1 < gcdFast x m x) && (gcdFast z m z == 1) && !(L.elem m)

private def leastCandidateB (L : List ℕ) (x z m : ℕ) : Bool :=
  (L.getD (L.length - 2) 0 == x) && (L.getD (L.length - 1) 0 == z) &&
    candidateB L x z m && (List.range m).all (fun j => !(candidateB L x z j))

private def checkSteps : List ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | L, x, z, m :: ms => leastCandidateB L x z m && checkSteps (L ++ [m]) z m ms

private lemma candidateB_iff (L : List ℕ) (x z m : ℕ) :
    candidateB L x z m = true ↔ 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m x ∧ Nat.gcd m z = 1 := by
  simp only [candidateB, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq,
    gcdFast_eq _ _ _ (le_refl _), and_left_comm, and_comm]

private lemma next_of_check {L : List ℕ} {x z m : ℕ}
    (h : leastCandidateB L x z m = true) : nextYellowstone L = m := by
  simp only [leastCandidateB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hx, hz⟩, hm⟩, hmin⟩ := h
  unfold nextYellowstone
  rw [hx, hz]
  apply sInf_eq_of_least m
  · exact (candidateB_iff L x z m).mp hm
  · intro j hj hP
    have hfalse := hmin j hj
    rw [(candidateB_iff L x z j).mpr hP] at hfalse
    exact Bool.noConfusion hfalse

private lemma prefix_append_of_check {k x z : ℕ} {L ms : List ℕ}
    (hL : yellowstonePrefix k = L) (h : checkSteps L x z ms = true) :
    yellowstonePrefix (k + ms.length) = L ++ ms := by
  subst L
  induction ms generalizing k x z with
  | nil => simp
  | cons m ms ih =>
    simp only [checkSteps, Bool.and_eq_true] at h
    have hstep : yellowstonePrefix (k + 1) = yellowstonePrefix k ++ [m] := by
      rw [yellowstonePrefix, next_of_check h.1]
    have htail : checkSteps (yellowstonePrefix (k + 1)) z m ms = true := hstep ▸ h.2
    rw [List.length_cons, show k + (ms.length + 1) = (k + 1) + ms.length by omega,
      ih htail, hstep, List.append_assoc, List.singleton_append]

-- The certificate checks each greedy choice through the first appearance of 97.
private def prefix3 : List ℕ := [1, 2, 3]
private lemma prefix_eq_3 : yellowstonePrefix 0 = prefix3 := rfl

private def block13 : List ℕ := [4, 9, 8, 15, 14, 5, 6, 25, 12, 35]
private def prefix13 : List ℕ := prefix3 ++ block13
set_option maxRecDepth 2500 in
private lemma prefix_eq_13 : yellowstonePrefix 10 = prefix13 :=
  prefix_append_of_check prefix_eq_3 (ms := block13) (x := 2) (z := 3) rfl

private def block23 : List ℕ := [16, 7, 10, 21, 20, 27, 22, 39, 11, 13]
private def prefix23 : List ℕ := prefix13 ++ block23
set_option maxRecDepth 2500 in
private lemma prefix_eq_23 : yellowstonePrefix 20 = prefix23 :=
  prefix_append_of_check prefix_eq_13 (ms := block23) (x := 12) (z := 35) rfl

private def block33 : List ℕ := [33, 26, 45, 28, 51, 32, 17, 18, 85, 24]
private def prefix33 : List ℕ := prefix23 ++ block33
set_option maxRecDepth 2500 in
private lemma prefix_eq_33 : yellowstonePrefix 30 = prefix33 :=
  prefix_append_of_check prefix_eq_23 (ms := block33) (x := 11) (z := 13) rfl

private def block43 : List ℕ := [55, 34, 65, 36, 91, 30, 49, 38, 63, 19]
private def prefix43 : List ℕ := prefix33 ++ block43
set_option maxRecDepth 2500 in
private lemma prefix_eq_43 : yellowstonePrefix 40 = prefix43 :=
  prefix_append_of_check prefix_eq_33 (ms := block43) (x := 85) (z := 24) rfl

private def block53 : List ℕ := [42, 95, 44, 57, 40, 69, 50, 23, 48, 115]
private def prefix53 : List ℕ := prefix43 ++ block53
set_option maxRecDepth 2500 in
private lemma prefix_eq_53 : yellowstonePrefix 50 = prefix53 :=
  prefix_append_of_check prefix_eq_43 (ms := block53) (x := 63) (z := 19) rfl

private def block63 : List ℕ := [52, 75, 46, 81, 56, 87, 62, 29, 31, 58]
private def prefix63 : List ℕ := prefix53 ++ block63
set_option maxRecDepth 2500 in
private lemma prefix_eq_63 : yellowstonePrefix 60 = prefix63 :=
  prefix_append_of_check prefix_eq_53 (ms := block63) (x := 48) (z := 115) rfl

private def block73 : List ℕ := [93, 64, 99, 68, 77, 54, 119, 60, 133, 66]
private def prefix73 : List ℕ := prefix63 ++ block73
set_option maxRecDepth 2500 in
private lemma prefix_eq_73 : yellowstonePrefix 70 = prefix73 :=
  prefix_append_of_check prefix_eq_63 (ms := block73) (x := 31) (z := 58) rfl

private def block83 : List ℕ := [161, 72, 175, 74, 105, 37, 70, 111, 76, 117]
private def prefix83 : List ℕ := prefix73 ++ block83
set_option maxRecDepth 2500 in
private lemma prefix_eq_83 : yellowstonePrefix 80 = prefix83 :=
  prefix_append_of_check prefix_eq_73 (ms := block83) (x := 133) (z := 66) rfl

private def block93 : List ℕ := [80, 123, 86, 41, 43, 82, 129, 88, 135, 92]
private def prefix93 : List ℕ := prefix83 ++ block93
set_option maxRecDepth 2500 in
private lemma prefix_eq_93 : yellowstonePrefix 90 = prefix93 :=
  prefix_append_of_check prefix_eq_83 (ms := block93) (x := 76) (z := 117) rfl

private def block103 : List ℕ := [125, 78, 145, 84, 155, 94, 165, 47, 90, 329]
private def prefix103 : List ℕ := prefix93 ++ block103
set_option maxRecDepth 2500 in
private lemma prefix_eq_103 : yellowstonePrefix 100 = prefix103 :=
  prefix_append_of_check prefix_eq_93 (ms := block103) (x := 135) (z := 92) rfl

private def block113 : List ℕ := [96, 203, 100, 147, 104, 141, 98, 153, 106, 171]
private def prefix113 : List ℕ := prefix103 ++ block113
set_option maxRecDepth 2500 in
private lemma prefix_eq_113 : yellowstonePrefix 110 = prefix113 :=
  prefix_append_of_check prefix_eq_103 (ms := block113) (x := 90) (z := 329) rfl

private def block123 : List ℕ := [53, 102, 265, 108, 185, 112, 195, 116, 143, 114]
private def prefix123 : List ℕ := prefix113 ++ block123
set_option maxRecDepth 2500 in
private lemma prefix_eq_123 : yellowstonePrefix 120 = prefix123 :=
  prefix_append_of_check prefix_eq_113 (ms := block123) (x := 106) (z := 171) rfl

private def block133 : List ℕ := [121, 118, 187, 59, 110, 177, 122, 159, 61, 120]
private def prefix133 : List ℕ := prefix123 ++ block133
set_option maxRecDepth 2500 in
private lemma prefix_eq_133 : yellowstonePrefix 130 = prefix133 :=
  prefix_append_of_check prefix_eq_123 (ms := block133) (x := 143) (z := 114) rfl

private def block143 : List ℕ := [427, 124, 183, 128, 189, 130, 201, 136, 67, 126]
private def prefix143 : List ℕ := prefix133 ++ block143
set_option maxRecDepth 2500 in
private lemma prefix_eq_143 : yellowstonePrefix 140 = prefix143 :=
  prefix_append_of_check prefix_eq_133 (ms := block143) (x := 61) (z := 120) rfl

private def block153 : List ℕ := [335, 132, 205, 134, 215, 138, 235, 142, 225, 71]
private def prefix153 : List ℕ := prefix143 ++ block153
set_option maxRecDepth 2500 in
private lemma prefix_eq_153 : yellowstonePrefix 150 = prefix153 :=
  prefix_append_of_check prefix_eq_143 (ms := block153) (x := 67) (z := 126) rfl

private def block163 : List ℕ := [140, 213, 146, 207, 73, 144, 365, 148, 219, 152]
private def prefix163 : List ℕ := prefix153 ++ block163
set_option maxRecDepth 2500 in
private lemma prefix_eq_163 : yellowstonePrefix 160 = prefix163 :=
  prefix_append_of_check prefix_eq_153 (ms := block163) (x := 225) (z := 71) rfl

private def block173 : List ℕ := [231, 158, 209, 79, 154, 237, 160, 243, 164, 249]
private def prefix173 : List ℕ := prefix163 ++ block173
set_option maxRecDepth 2500 in
private lemma prefix_eq_173 : yellowstonePrefix 170 = prefix173 :=
  prefix_append_of_check prefix_eq_163 (ms := block173) (x := 219) (z := 152) rfl

private def block183 : List ℕ := [170, 83, 150, 581, 156, 217, 162, 245, 166, 255]
private def prefix183 : List ℕ := prefix173 ++ block183
set_option maxRecDepth 2500 in
private lemma prefix_eq_183 : yellowstonePrefix 180 = prefix183 :=
  prefix_append_of_check prefix_eq_173 (ms := block183) (x := 164) (z := 249) rfl

private def block193 : List ℕ := [172, 221, 168, 169, 174, 247, 176, 273, 178, 259]
private def prefix193 : List ℕ := prefix183 ++ block193
set_option maxRecDepth 2500 in
private lemma prefix_eq_193 : yellowstonePrefix 190 = prefix193 :=
  prefix_append_of_check prefix_eq_183 (ms := block193) (x := 166) (z := 255) rfl

private def block203 : List ℕ := [89, 182, 267, 184, 261, 188, 279, 190, 291, 196]
private def prefix203 : List ℕ := prefix193 ++ block203
set_option maxRecDepth 2500 in
private lemma prefix_eq_203 : yellowstonePrefix 200 = prefix203 :=
  prefix_append_of_check prefix_eq_193 (ms := block203) (x := 178) (z := 259) rfl

private def block204 : List ℕ := [97]
private def prefix204 : List ℕ := prefix203 ++ block204
set_option maxRecDepth 2500 in
private lemma prefix_eq_204 : yellowstonePrefix 201 = prefix204 :=
  prefix_append_of_check prefix_eq_203 (ms := block204) (x := 291) (z := 196) rfl

private def primeB (m : ℕ) : Bool :=
  (2 ≤ m) && (List.range m).all (fun d => !(2 ≤ d && (m % d == 0)))

private lemma primeB_iff (m : ℕ) : primeB m = true ↔ Nat.Prime m := by
  rw [Nat.prime_def_lt']
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
    Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun d hd hdm => (h d hdm).resolve_left (not_not_intro hd)⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun d hdm => ?_⟩
    by_cases hd : 2 ≤ d
    · exact Or.inr (h d hd hdm)
    · exact Or.inl hd

private lemma filter_primeB_mem {t : ℕ} {xs : List ℕ} (ht : Nat.Prime t) :
    t ∈ xs.filter primeB ↔ t ∈ xs := by
  simp [List.mem_filter, (primeB_iff t).mpr ht]

set_option maxRecDepth 2500 in
private lemma prefix_prime_values :
    prefix204.filter primeB = (List.range 98).filter primeB := rfl

private lemma nth_prime_24 : Nat.nth Nat.Prime 24 = 97 := by
  have hcount : Nat.count Nat.Prime 97 = 24 := by
    rw [Nat.count, List.countP_eq_length_filter]
    have hfilter : (List.range 97).filter (fun m => decide (Nat.Prime m)) =
        (List.range 97).filter primeB := by
      apply List.filter_congr
      intro m _
      exact Bool.eq_iff_iff.mpr (by simp [primeB_iff])
    rw [hfilter]
    rfl
  rw [← hcount]
  exact Nat.nth_count (by norm_num)

private lemma initial_state : primeState 204 (Nat.nth Nat.Prime 24) := by
  rw [nth_prime_24]
  refine ⟨by omega, ?_, ?_⟩
  · rw [yellowstone_eq_getD (i := 201) (by omega) (by omega), prefix_eq_204]
    rfl
  · intro t ht
    have hm : (∃ j ≤ 204, yellowstone j = t) ↔ t ∈ prefix204 := by
      rw [← prefix_eq_204, prefix_mem]
      constructor
      · rintro ⟨j, hj, hjt⟩
        have hjpos : 1 ≤ j := by
          by_contra! hn
          have : j = 0 := by omega
          subst j
          rw [yellowstone_zero] at hjt
          exact ht.ne_zero hjt.symm
        exact ⟨j, hjpos, hj, hjt⟩
      · rintro ⟨j, _, hj, hjt⟩
        exact ⟨j, hj, hjt⟩
    rw [hm, ← filter_primeB_mem ht (xs := prefix204), prefix_prime_values,
      filter_primeB_mem ht, List.mem_range]
    omega

private lemma state_and_value (hc : conjectureA252837) {m : ℕ} (hm : 24 ≤ m) {k : ℕ}
    (hs : primeState k (Nat.nth Nat.Prime m)) :
    a252838At k = Nat.nth Nat.Prime (m + 1) ∧
      ∃ l, primeState l (Nat.nth Nat.Prime (m + 1)) := by
  have hk : 1 ≤ k := by have := hs.1; omega
  have hp : Nat.Prime (yellowstone k) := hs.2.1 ▸
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m
  have hp97 : 97 ≤ Nat.nth Nat.Prime m := by
    rw [← nth_prime_24]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime hm
  have hp97' : 97 ≤ yellowstone k := hs.2.1 ▸ hp97
  obtain ⟨he, r, q, hr, hq, hpq, hdbl, hqmin⟩ := hc k hk hp (by omega)
  specialize hqmin hp97'
  rw [hs.2.1] at hpq hqmin
  have hrpos := run_pos he hr
  have hsucc := successor_prime hq hpq hqmin
  refine ⟨(run_value hr hrpos hdbl).trans hsucc, k + 2 * r + 1, ?_⟩
  rw [← hsucc]
  exact prime_state_step hc hs hp97 hq hpq hqmin hr hrpos hdbl

private lemma exists_prime_state (hc : conjectureA252837) {m : ℕ} (hm : 24 ≤ m) :
    ∃ k, primeState k (Nat.nth Nat.Prime m) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨204, initial_state⟩
  | succ m hm ih =>
    obtain ⟨k, hk⟩ := ih
    exact (state_and_value hc hm hk).2

private lemma result (hc : conjectureA252837) (n : ℕ) (hn : 25 ≤ n) :
    a n = prime (n + 1) := by
  obtain ⟨k, hk⟩ := exists_prime_state hc (m := n - 1) (by omega)
  rw [a, if_neg (by omega), primePos, show
    (fun k => 1 ≤ k ∧ Nat.Prime (yellowstone k)) = primeIndex by rfl, prime_index_nth hk]
  simpa [prime, show n - 1 + 1 = n by omega] using
    (state_and_value hc (by omega) hk).1

end OMA.YellowstoneProof

theorem OMA.solution : type_of% @OMA.S_oeis_a252838.main := by
  exact OMA.YellowstoneProof.result
