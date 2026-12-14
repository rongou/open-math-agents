import OMAReductions.R_oeis_a229607_R1

open OMA.S_oeis_a229607

namespace A229607Lower

/-- Binary powering with reduction at each multiplication. -/
private def residue (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, e =>
    let x := residue n a d (e / 2)
    (x * x * (if e % 2 = 0 then 1 else a)) % n

private theorem residue_cast (n a d e : ℕ) (h : e < 2 ^ d) :
    ((residue n a d e : ℕ) : ZMod n) = (a : ZMod n) ^ e := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, residue]
  | succ d ih =>
    rw [pow_succ] at h
    have he := ih (e / 2) (by omega)
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, he]
    split_ifs with hp
    · have hh : e = e / 2 + e / 2 := by omega
      simp only [Nat.cast_one, mul_one, ← pow_add, ← hh]
    · have hh : e = (e / 2 + e / 2) + 1 := by omega
      rw [← pow_add, ← pow_succ, ← hh]

private def powRem (n a e : ℕ) := residue n a (e.log2 + 1) e

private theorem powRem_cast (n a e : ℕ) :
    ((powRem n a e : ℕ) : ZMod n) = (a : ZMod n) ^ e :=
  residue_cast _ _ _ _ (Nat.lt_log2_self)

/-- A prime divisor of a composite candidate would be at most its square root.
The certified power of two divides the order of a unit modulo every such divisor. -/
private theorem proth {n c j a : ℕ} (hn : 2 < n) (ho : n % 2 = 1)
    (hs : n ≤ (2 ^ (j + 1)) ^ 2)
    (hr : powRem n a (c * 2 ^ j) + 1 = n) : n.Prime := by
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hp2 : 2 < p := by
    have h2 := hp.two_le
    by_contra! h
    have he : p = 2 := by omega
    rw [he] at hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨hp2⟩
  have hzero : (n : ZMod n) = 0 := ZMod.natCast_self n
  have hres : (a : ZMod n) ^ (c * 2 ^ j) + 1 = 0 := by
    rw [← powRem_cast, ← Nat.cast_one, ← Nat.cast_add, hr, hzero]
  have hmap := congrArg (ZMod.castHom hd (ZMod p)) hres
  have hpow : ((a : ZMod p) ^ c) ^ (2 ^ j) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [map_add, map_pow, map_natCast, map_one, map_zero, ← pow_mul] using hmap
  have hfull : ((a : ZMod p) ^ c) ^ (2 ^ (j+1)) = 1 := by
    rw [pow_succ, pow_mul, hpow]
    norm_num
  have hunit : (a : ZMod p) ^ c ≠ 0 := by
    intro hx
    simp [hx] at hfull
  have horder := orderOf_eq_prime_pow (x := (a : ZMod p) ^ c)
    (p := 2) (hpow ▸ ZMod.neg_one_ne_one) hfull
  have hdiv := ZMod.orderOf_dvd_card_sub_one hunit
  rw [horder] at hdiv
  have hle := Nat.le_of_dvd (show 0 < p-1 by omega) hdiv
  have hmin : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  have hlt : 2 ^ (j+1) < p := by omega
  exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).not_ge (hmin.trans hs)

private abbrev Factors := List ({p : ℕ // p.Prime} × ℕ)

private def factorProduct (fs : Factors) : ℕ :=
  (fs.map fun f ↦ f.1.val ^ f.2).prod

private theorem factor_mem (fs : Factors) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ factorProduct fs) : ∃ f ∈ fs, f.1.val = q := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    change q ∣ f.1.val ^ f.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hf | ht
    · exact ⟨f, List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hq f.1.property).mp
        (hq.dvd_of_dvd_pow hf)).symm⟩
    · obtain ⟨g, hg, he⟩ := ih ht
      exact ⟨g, List.mem_cons_of_mem _ hg, he⟩

private theorem lucas (n a : ℕ) (fs : Factors) (cert : factorProduct fs = n-1 ∧
    powRem n a (n-1) = 1 ∧
    fs.all (fun f ↦ powRem n a ((n-1)/f.1.val) % n != 1 % n) = true) :
    n.Prime := by
  obtain ⟨hf, h1, h2⟩ := cert
  apply lucas_primality n (a : ZMod n)
  · rw [← powRem_cast, h1, Nat.cast_one]
  · intro q hq hd he
    rw [← hf] at hd
    obtain ⟨f, hmem, rfl⟩ := factor_mem fs hq hd
    have hne := List.all_eq_true.mp h2 f hmem
    rw [← powRem_cast] at he
    have he' := (ZMod.natCast_eq_natCast_iff' (powRem n a ((n-1)/f.1.val)) 1 n).mp
      (by simpa only [Nat.cast_one] using he)
    simp [he'] at hne

private noncomputable def nextStart (ss : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, p ≠ step^[k] s}

private theorem orbit_mono (s : ℕ) (hs : s ≤ step s) :
    Monotone (fun k : ℕ ↦ step^[k] s) := by
  have hm : Monotone step := fun _ _ h ↦ Nat.findGreatest_mono_right Nat.Prime (by omega)
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply]
  exact hm.iterate k hs

private theorem next_eq (ss : List ℕ) (p cut : ℕ) (hp : p.Prime)
    (hl : ∀ x : Fin p, x.val.Prime →
      ss.any (fun s ↦ (List.range cut).any (fun k ↦ x.val == step^[k] s)) = true)
    (hu : ss.all (fun s ↦ decide (s ≤ step s ∧ p < step^[cut] s) &&
      (List.range cut).all (fun k ↦ p != step^[k] s)) = true) :
    nextStart ss = p := by
  let S : Set ℕ := {x | x.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, x ≠ step^[k] s}
  have hpS : p ∈ S := by
    refine ⟨hp, ?_⟩
    intro s hs k
    have h := List.all_eq_true.mp hu s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
    by_cases hk : k < cut
    · exact h.2 k (List.mem_range.mpr hk)
    · exact (h.1.2.trans_le (orbit_mono s h.1.1 (by omega : cut ≤ k))).ne
  change sInf S = p
  apply le_antisymm (Nat.sInf_le hpS)
  by_contra! hx
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨p, hpS⟩
  have h := hl ⟨sInf S, hx⟩ hm.1
  simp only [List.any_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs, k, _, he⟩ := h
  exact hm.2 s hs k he

private theorem starts_one : starts 1 = [2] := by
  change [] ++ [nextStart []] = _
  rw [next_eq [] 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

private theorem starts_two : starts 2 = [2, 11] := by
  change starts 1 ++ [nextStart (starts 1)] = _
  rw [starts_one, next_eq [2] 11 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 20000 in
private theorem starts_three : starts 3 = [2, 11, 17] := by
  change starts 2 ++ [nextStart (starts 2)] = _
  rw [starts_two, next_eq [2, 11] 17 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 20000 in
private theorem starts_four : starts 4 = [2, 11, 17, 29] := by
  change starts 3 ++ [nextStart (starts 3)] = _
  rw [starts_three, next_eq [2, 11, 17] 29 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

private theorem advance {r k x y : ℕ} (hx : x ≤ T r k) (hy : y.Prime)
    (hg : y < 2*x) : y ≤ T r (k+1) := by
  change y ≤ step^[k+1] (start r)
  rw [Function.iterate_succ_apply']
  apply Nat.le_findGreatest _ hy
  change y ≤ 2 * T r k - 1
  omega

/-- Short primes come with Lucas certificates. Only the gaps need checking here. -/
private def shortChain (x z : ℕ) : List {p : ℕ // p.Prime} → Bool
  | [] => x == z
  | p :: rest => decide (p.val < 2*x) && shortChain p.val z rest

private theorem short_bound {r k x z : ℕ} (ps : List {p : ℕ // p.Prime})
    (h : shortChain x z ps = true) (hx : x ≤ T r k) : z ≤ T r (k+ps.length) := by
  induction ps generalizing k x with
  | nil =>
    simp [shortChain] at h
    simpa [h] using hx
  | cons p ps ih =>
    simp only [shortChain, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih h.2 (advance hx p.property h.1)

/-- Each pair encodes the candidate c * 2^(j+1) + 1 and a Proth witness.
The exponent increases by one along the list. -/
private def longChain (j x z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => x == z
  | (c,a) :: rest =>
    let n := c * 2^(j+1) + 1
    decide (n < 2*x ∧ 2 < n ∧ n % 2 = 1 ∧ n ≤ (2^(j+1))^2 ∧
      powRem n a (c*2^j) + 1 = n) && longChain (j+1) n z rest

private theorem long_bound {r k x z j : ℕ} (ps : List (ℕ × ℕ))
    (h : longChain j x z ps = true) (hx : x ≤ T r k) : z ≤ T r (k+ps.length) := by
  induction ps generalizing j k x with
  | nil =>
    simp [longChain] at h
    simpa [h] using hx
  | cons pair ps ih =>
    obtain ⟨c,a⟩ := pair
    simp only [longChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hn, ho, hs, hr⟩, ht⟩ := h
    simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih ht (advance hx (proth hn ho hs hr) hg)

private abbrev CertifiedPrime := {p : ℕ // p.Prime}

private def small (p : ℕ) (h : p.Prime := by decide +kernel) : CertifiedPrime := ⟨p, h⟩

private def certified (p a : ℕ) (fs : Factors) (h : factorProduct fs = p-1 ∧
    powRem p a (p-1) = 1 ∧ fs.all (fun f ↦ powRem p a ((p-1)/f.1.val) % p != 1 % p) = true
    := by decide +kernel) : CertifiedPrime := ⟨p, lucas p a fs h⟩

/- Lucas certificates for the first 100 steps of each chain, in increasing order
so that each factor has already been certified. -/
private def p2 := small 2
private def p3 := small 3
private def p5 := small 5
private def p7 := small 7
private def p11 := small 11
private def p13 := small 13
private def p17 := small 17
private def p19 := small 19
private def p23 := small 23
private def p29 := small 29
private def p31 := small 31
private def p37 := small 37
private def p41 := small 41
private def p43 := small 43
private def p47 := small 47
private def p53 := small 53
private def p59 := small 59
private def p61 := small 61
private def p67 := small 67
private def p71 := small 71
private def p73 := small 73
private def p79 := small 79
private def p83 := small 83
private def p89 := small 89
private def p97 := small 97
private def p101 := small 101
private def p103 := small 103
private def p107 := small 107
private def p109 := small 109
private def p113 := small 113
private def p127 := small 127
private def p131 := small 131
private def p137 := small 137
private def p139 := small 139
private def p149 := small 149
private def p151 := small 151
private def p157 := small 157
private def p163 := small 163
private def p167 := small 167
private def p173 := small 173
private def p179 := small 179
private def p181 := small 181
private def p191 := small 191
private def p193 := small 193
private def p197 := small 197
private def p199 := small 199
private def p211 := small 211
private def p223 := small 223
private def p227 := small 227
private def p229 := small 229
private def p233 := small 233
private def p239 := small 239
private def p241 := small 241
private def p251 := certified 251 6
  [(p2, 1), (p5, 3)]
private def p257 := certified 257 3
  [(p2, 8)]
private def p263 := certified 263 5
  [(p2, 1), (p131, 1)]
private def p269 := certified 269 2
  [(p2, 2), (p67, 1)]
private def p271 := certified 271 6
  [(p2, 1), (p3, 3), (p5, 1)]
private def p277 := certified 277 5
  [(p2, 2), (p3, 1), (p23, 1)]
private def p281 := certified 281 3
  [(p2, 3), (p5, 1), (p7, 1)]
private def p283 := certified 283 3
  [(p2, 1), (p3, 1), (p47, 1)]
private def p293 := certified 293 2
  [(p2, 2), (p73, 1)]
private def p307 := certified 307 5
  [(p2, 1), (p3, 2), (p17, 1)]
private def p311 := certified 311 17
  [(p2, 1), (p5, 1), (p31, 1)]
private def p313 := certified 313 10
  [(p2, 3), (p3, 1), (p13, 1)]
private def p317 := certified 317 2
  [(p2, 2), (p79, 1)]
private def p331 := certified 331 3
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1)]
private def p337 := certified 337 10
  [(p2, 4), (p3, 1), (p7, 1)]
private def p347 := certified 347 2
  [(p2, 1), (p173, 1)]
private def p349 := certified 349 2
  [(p2, 2), (p3, 1), (p29, 1)]
private def p353 := certified 353 3
  [(p2, 5), (p11, 1)]
private def p359 := certified 359 7
  [(p2, 1), (p179, 1)]
private def p367 := certified 367 6
  [(p2, 1), (p3, 1), (p61, 1)]
private def p373 := certified 373 2
  [(p2, 2), (p3, 1), (p31, 1)]
private def p379 := certified 379 2
  [(p2, 1), (p3, 3), (p7, 1)]
private def p383 := certified 383 5
  [(p2, 1), (p191, 1)]
private def p389 := certified 389 2
  [(p2, 2), (p97, 1)]
private def p397 := certified 397 5
  [(p2, 2), (p3, 2), (p11, 1)]
private def p401 := certified 401 3
  [(p2, 4), (p5, 2)]
private def p409 := certified 409 21
  [(p2, 3), (p3, 1), (p17, 1)]
private def p419 := certified 419 2
  [(p2, 1), (p11, 1), (p19, 1)]
private def p421 := certified 421 2
  [(p2, 2), (p3, 1), (p5, 1), (p7, 1)]
private def p431 := certified 431 7
  [(p2, 1), (p5, 1), (p43, 1)]
private def p433 := certified 433 5
  [(p2, 4), (p3, 3)]
private def p439 := certified 439 15
  [(p2, 1), (p3, 1), (p73, 1)]
private def p443 := certified 443 2
  [(p2, 1), (p13, 1), (p17, 1)]
private def p449 := certified 449 3
  [(p2, 6), (p7, 1)]
private def p461 := certified 461 2
  [(p2, 2), (p5, 1), (p23, 1)]
private def p463 := certified 463 3
  [(p2, 1), (p3, 1), (p7, 1), (p11, 1)]
private def p467 := certified 467 2
  [(p2, 1), (p233, 1)]
private def p479 := certified 479 13
  [(p2, 1), (p239, 1)]
private def p487 := certified 487 3
  [(p2, 1), (p3, 5)]
private def p491 := certified 491 2
  [(p2, 1), (p5, 1), (p7, 2)]
private def p499 := certified 499 7
  [(p2, 1), (p3, 1), (p83, 1)]
private def p503 := certified 503 5
  [(p2, 1), (p251, 1)]
private def p509 := certified 509 2
  [(p2, 2), (p127, 1)]
private def p521 := certified 521 3
  [(p2, 3), (p5, 1), (p13, 1)]
private def p523 := certified 523 2
  [(p2, 1), (p3, 2), (p29, 1)]
private def p541 := certified 541 2
  [(p2, 2), (p3, 3), (p5, 1)]
private def p547 := certified 547 2
  [(p2, 1), (p3, 1), (p7, 1), (p13, 1)]
private def p557 := certified 557 2
  [(p2, 2), (p139, 1)]
private def p563 := certified 563 2
  [(p2, 1), (p281, 1)]
private def p571 := certified 571 3
  [(p2, 1), (p3, 1), (p5, 1), (p19, 1)]
private def p577 := certified 577 5
  [(p2, 6), (p3, 2)]
private def p587 := certified 587 2
  [(p2, 1), (p293, 1)]
private def p593 := certified 593 3
  [(p2, 4), (p37, 1)]
private def p599 := certified 599 7
  [(p2, 1), (p13, 1), (p23, 1)]
private def p601 := certified 601 7
  [(p2, 3), (p3, 1), (p5, 2)]
private def p607 := certified 607 3
  [(p2, 1), (p3, 1), (p101, 1)]
private def p613 := certified 613 2
  [(p2, 2), (p3, 2), (p17, 1)]
private def p617 := certified 617 3
  [(p2, 3), (p7, 1), (p11, 1)]
private def p619 := certified 619 2
  [(p2, 1), (p3, 1), (p103, 1)]
private def p631 := certified 631 3
  [(p2, 1), (p3, 2), (p5, 1), (p7, 1)]
private def p641 := certified 641 3
  [(p2, 7), (p5, 1)]
private def p643 := certified 643 11
  [(p2, 1), (p3, 1), (p107, 1)]
private def p647 := certified 647 5
  [(p2, 1), (p17, 1), (p19, 1)]
private def p653 := certified 653 2
  [(p2, 2), (p163, 1)]
private def p659 := certified 659 2
  [(p2, 1), (p7, 1), (p47, 1)]
private def p673 := certified 673 5
  [(p2, 5), (p3, 1), (p7, 1)]
private def p677 := certified 677 2
  [(p2, 2), (p13, 2)]
private def p683 := certified 683 5
  [(p2, 1), (p11, 1), (p31, 1)]
private def p691 := certified 691 3
  [(p2, 1), (p3, 1), (p5, 1), (p23, 1)]
private def p701 := certified 701 2
  [(p2, 2), (p5, 2), (p7, 1)]
private def p719 := certified 719 11
  [(p2, 1), (p359, 1)]
private def p727 := certified 727 5
  [(p2, 1), (p3, 1), (p11, 2)]
private def p733 := certified 733 6
  [(p2, 2), (p3, 1), (p61, 1)]
private def p739 := certified 739 3
  [(p2, 1), (p3, 2), (p41, 1)]
private def p743 := certified 743 5
  [(p2, 1), (p7, 1), (p53, 1)]
private def p751 := certified 751 3
  [(p2, 1), (p3, 1), (p5, 3)]
private def p757 := certified 757 2
  [(p2, 2), (p3, 3), (p7, 1)]
private def p761 := certified 761 6
  [(p2, 3), (p5, 1), (p19, 1)]
private def p773 := certified 773 2
  [(p2, 2), (p193, 1)]
private def p787 := certified 787 2
  [(p2, 1), (p3, 1), (p131, 1)]
private def p797 := certified 797 2
  [(p2, 2), (p199, 1)]
private def p809 := certified 809 3
  [(p2, 3), (p101, 1)]
private def p821 := certified 821 2
  [(p2, 2), (p5, 1), (p41, 1)]
private def p827 := certified 827 2
  [(p2, 1), (p7, 1), (p59, 1)]
private def p829 := certified 829 2
  [(p2, 2), (p3, 2), (p23, 1)]
private def p839 := certified 839 11
  [(p2, 1), (p419, 1)]
private def p853 := certified 853 2
  [(p2, 2), (p3, 1), (p71, 1)]
private def p857 := certified 857 3
  [(p2, 3), (p107, 1)]
private def p859 := certified 859 2
  [(p2, 1), (p3, 1), (p11, 1), (p13, 1)]
private def p863 := certified 863 5
  [(p2, 1), (p431, 1)]
private def p877 := certified 877 2
  [(p2, 2), (p3, 1), (p73, 1)]
private def p881 := certified 881 3
  [(p2, 4), (p5, 1), (p11, 1)]
private def p883 := certified 883 2
  [(p2, 1), (p3, 2), (p7, 2)]
private def p907 := certified 907 2
  [(p2, 1), (p3, 1), (p151, 1)]
private def p911 := certified 911 17
  [(p2, 1), (p5, 1), (p7, 1), (p13, 1)]
private def p919 := certified 919 7
  [(p2, 1), (p3, 3), (p17, 1)]
private def p937 := certified 937 5
  [(p2, 3), (p3, 2), (p13, 1)]
private def p941 := certified 941 2
  [(p2, 2), (p5, 1), (p47, 1)]
private def p947 := certified 947 2
  [(p2, 1), (p11, 1), (p43, 1)]
private def p953 := certified 953 3
  [(p2, 3), (p7, 1), (p17, 1)]
private def p971 := certified 971 6
  [(p2, 1), (p5, 1), (p97, 1)]
private def p977 := certified 977 3
  [(p2, 4), (p61, 1)]
private def p991 := certified 991 6
  [(p2, 1), (p3, 2), (p5, 1), (p11, 1)]
private def p997 := certified 997 7
  [(p2, 2), (p3, 1), (p83, 1)]
private def p1009 := certified 1009 11
  [(p2, 4), (p3, 2), (p7, 1)]
private def p1013 := certified 1013 3
  [(p2, 2), (p11, 1), (p23, 1)]
private def p1019 := certified 1019 2
  [(p2, 1), (p509, 1)]
private def p1021 := certified 1021 10
  [(p2, 2), (p3, 1), (p5, 1), (p17, 1)]
private def p1033 := certified 1033 5
  [(p2, 3), (p3, 1), (p43, 1)]
private def p1039 := certified 1039 3
  [(p2, 1), (p3, 1), (p173, 1)]
private def p1049 := certified 1049 3
  [(p2, 3), (p131, 1)]
private def p1061 := certified 1061 2
  [(p2, 2), (p5, 1), (p53, 1)]
private def p1063 := certified 1063 3
  [(p2, 1), (p3, 2), (p59, 1)]
private def p1069 := certified 1069 6
  [(p2, 2), (p3, 1), (p89, 1)]
private def p1087 := certified 1087 3
  [(p2, 1), (p3, 1), (p181, 1)]
private def p1093 := certified 1093 5
  [(p2, 2), (p3, 1), (p7, 1), (p13, 1)]
private def p1097 := certified 1097 3
  [(p2, 3), (p137, 1)]
private def p1103 := certified 1103 5
  [(p2, 1), (p19, 1), (p29, 1)]
private def p1117 := certified 1117 2
  [(p2, 2), (p3, 2), (p31, 1)]
private def p1123 := certified 1123 2
  [(p2, 1), (p3, 1), (p11, 1), (p17, 1)]
private def p1151 := certified 1151 17
  [(p2, 1), (p5, 2), (p23, 1)]
private def p1171 := certified 1171 2
  [(p2, 1), (p3, 2), (p5, 1), (p13, 1)]
private def p1181 := certified 1181 7
  [(p2, 2), (p5, 1), (p59, 1)]
private def p1201 := certified 1201 11
  [(p2, 4), (p3, 1), (p5, 2)]
private def p1217 := certified 1217 3
  [(p2, 6), (p19, 1)]
private def p1223 := certified 1223 5
  [(p2, 1), (p13, 1), (p47, 1)]
private def p1229 := certified 1229 2
  [(p2, 2), (p307, 1)]
private def p1231 := certified 1231 3
  [(p2, 1), (p3, 1), (p5, 1), (p41, 1)]
private def p1249 := certified 1249 7
  [(p2, 5), (p3, 1), (p13, 1)]
private def p1259 := certified 1259 2
  [(p2, 1), (p17, 1), (p37, 1)]
private def p1277 := certified 1277 2
  [(p2, 2), (p11, 1), (p29, 1)]
private def p1283 := certified 1283 2
  [(p2, 1), (p641, 1)]
private def p1297 := certified 1297 10
  [(p2, 4), (p3, 4)]
private def p1303 := certified 1303 6
  [(p2, 1), (p3, 1), (p7, 1), (p31, 1)]
private def p1319 := certified 1319 13
  [(p2, 1), (p659, 1)]
private def p1321 := certified 1321 13
  [(p2, 3), (p3, 1), (p5, 1), (p11, 1)]
private def p1367 := certified 1367 5
  [(p2, 1), (p683, 1)]
private def p1373 := certified 1373 2
  [(p2, 2), (p7, 3)]
private def p1399 := certified 1399 13
  [(p2, 1), (p3, 1), (p233, 1)]
private def p1409 := certified 1409 3
  [(p2, 7), (p11, 1)]
private def p1429 := certified 1429 6
  [(p2, 2), (p3, 1), (p7, 1), (p17, 1)]
private def p1433 := certified 1433 3
  [(p2, 3), (p179, 1)]
private def p1439 := certified 1439 7
  [(p2, 1), (p719, 1)]
private def p1447 := certified 1447 3
  [(p2, 1), (p3, 1), (p241, 1)]
private def p1451 := certified 1451 2
  [(p2, 1), (p5, 2), (p29, 1)]
private def p1459 := certified 1459 3
  [(p2, 1), (p3, 6)]
private def p1481 := certified 1481 3
  [(p2, 3), (p5, 1), (p37, 1)]
private def p1511 := certified 1511 11
  [(p2, 1), (p5, 1), (p151, 1)]
private def p1523 := certified 1523 2
  [(p2, 1), (p761, 1)]
private def p1531 := certified 1531 2
  [(p2, 1), (p3, 2), (p5, 1), (p17, 1)]
private def p1543 := certified 1543 5
  [(p2, 1), (p3, 1), (p257, 1)]
private def p1549 := certified 1549 2
  [(p2, 2), (p3, 2), (p43, 1)]
private def p1559 := certified 1559 19
  [(p2, 1), (p19, 1), (p41, 1)]
private def p1567 := certified 1567 3
  [(p2, 1), (p3, 3), (p29, 1)]
private def p1571 := certified 1571 2
  [(p2, 1), (p5, 1), (p157, 1)]
private def p1583 := certified 1583 5
  [(p2, 1), (p7, 1), (p113, 1)]
private def p1597 := certified 1597 11
  [(p2, 2), (p3, 1), (p7, 1), (p19, 1)]
private def p1619 := certified 1619 2
  [(p2, 1), (p809, 1)]
private def p1637 := certified 1637 2
  [(p2, 2), (p409, 1)]
private def p1693 := certified 1693 2
  [(p2, 2), (p3, 2), (p47, 1)]
private def p1709 := certified 1709 3
  [(p2, 2), (p7, 1), (p61, 1)]
private def p1723 := certified 1723 3
  [(p2, 1), (p3, 1), (p7, 1), (p41, 1)]
private def p1733 := certified 1733 2
  [(p2, 2), (p433, 1)]
private def p1759 := certified 1759 6
  [(p2, 1), (p3, 1), (p293, 1)]
private def p1777 := certified 1777 5
  [(p2, 4), (p3, 1), (p37, 1)]
private def p1787 := certified 1787 2
  [(p2, 1), (p19, 1), (p47, 1)]
private def p1811 := certified 1811 6
  [(p2, 1), (p5, 1), (p181, 1)]
private def p1823 := certified 1823 5
  [(p2, 1), (p911, 1)]
private def p1831 := certified 1831 3
  [(p2, 1), (p3, 1), (p5, 1), (p61, 1)]
private def p1847 := certified 1847 5
  [(p2, 1), (p13, 1), (p71, 1)]
private def p1871 := certified 1871 14
  [(p2, 1), (p5, 1), (p11, 1), (p17, 1)]
private def p1877 := certified 1877 2
  [(p2, 2), (p7, 1), (p67, 1)]
private def p1879 := certified 1879 6
  [(p2, 1), (p3, 1), (p313, 1)]
private def p1889 := certified 1889 3
  [(p2, 5), (p59, 1)]
private def p1913 := certified 1913 3
  [(p2, 3), (p239, 1)]
private def p1931 := certified 1931 2
  [(p2, 1), (p5, 1), (p193, 1)]
private def p1979 := certified 1979 2
  [(p2, 1), (p23, 1), (p43, 1)]
private def p2003 := certified 2003 5
  [(p2, 1), (p7, 1), (p11, 1), (p13, 1)]
private def p2017 := certified 2017 5
  [(p2, 5), (p3, 2), (p7, 1)]
private def p2027 := certified 2027 2
  [(p2, 1), (p1013, 1)]
private def p2029 := certified 2029 2
  [(p2, 2), (p3, 1), (p13, 2)]
private def p2087 := certified 2087 5
  [(p2, 1), (p7, 1), (p149, 1)]
private def p2113 := certified 2113 5
  [(p2, 6), (p3, 1), (p11, 1)]
private def p2137 := certified 2137 10
  [(p2, 3), (p3, 1), (p89, 1)]
private def p2141 := certified 2141 2
  [(p2, 2), (p5, 1), (p107, 1)]
private def p2179 := certified 2179 7
  [(p2, 1), (p3, 2), (p11, 2)]
private def p2203 := certified 2203 5
  [(p2, 1), (p3, 1), (p367, 1)]
private def p2207 := certified 2207 5
  [(p2, 1), (p1103, 1)]
private def p2237 := certified 2237 2
  [(p2, 2), (p13, 1), (p43, 1)]
private def p2251 := certified 2251 7
  [(p2, 1), (p3, 2), (p5, 3)]
private def p2269 := certified 2269 2
  [(p2, 2), (p3, 4), (p7, 1)]
private def p2273 := certified 2273 3
  [(p2, 5), (p71, 1)]
private def p2287 := certified 2287 19
  [(p2, 1), (p3, 2), (p127, 1)]
private def p2293 := certified 2293 2
  [(p2, 2), (p3, 1), (p191, 1)]
private def p2297 := certified 2297 5
  [(p2, 3), (p7, 1), (p41, 1)]
private def p2309 := certified 2309 2
  [(p2, 2), (p577, 1)]
private def p2341 := certified 2341 7
  [(p2, 2), (p3, 2), (p5, 1), (p13, 1)]
private def p2347 := certified 2347 3
  [(p2, 1), (p3, 1), (p17, 1), (p23, 1)]
private def p2357 := certified 2357 2
  [(p2, 2), (p19, 1), (p31, 1)]
private def p2371 := certified 2371 2
  [(p2, 1), (p3, 1), (p5, 1), (p79, 1)]
private def p2381 := certified 2381 3
  [(p2, 2), (p5, 1), (p7, 1), (p17, 1)]
private def p2399 := certified 2399 11
  [(p2, 1), (p11, 1), (p109, 1)]
private def p2447 := certified 2447 5
  [(p2, 1), (p1223, 1)]
private def p2477 := certified 2477 2
  [(p2, 2), (p619, 1)]
private def p2503 := certified 2503 3
  [(p2, 1), (p3, 2), (p139, 1)]
private def p2521 := certified 2521 17
  [(p2, 3), (p3, 2), (p5, 1), (p7, 1)]
private def p2531 := certified 2531 2
  [(p2, 1), (p5, 1), (p11, 1), (p23, 1)]
private def p2543 := certified 2543 5
  [(p2, 1), (p31, 1), (p41, 1)]
private def p2549 := certified 2549 2
  [(p2, 2), (p7, 2), (p13, 1)]
private def p2591 := certified 2591 7
  [(p2, 1), (p5, 1), (p7, 1), (p37, 1)]
private def p2593 := certified 2593 7
  [(p2, 5), (p3, 4)]
private def p2609 := certified 2609 3
  [(p2, 4), (p163, 1)]
private def p2633 := certified 2633 3
  [(p2, 3), (p7, 1), (p47, 1)]
private def p2671 := certified 2671 7
  [(p2, 1), (p3, 1), (p5, 1), (p89, 1)]
private def p2699 := certified 2699 2
  [(p2, 1), (p19, 1), (p71, 1)]
private def p2729 := certified 2729 3
  [(p2, 3), (p11, 1), (p31, 1)]
private def p2731 := certified 2731 3
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p13, 1)]
private def p2749 := certified 2749 6
  [(p2, 2), (p3, 1), (p229, 1)]
private def p2797 := certified 2797 2
  [(p2, 2), (p3, 1), (p233, 1)]
private def p2801 := certified 2801 3
  [(p2, 4), (p5, 2), (p7, 1)]
private def p2819 := certified 2819 2
  [(p2, 1), (p1409, 1)]
private def p2879 := certified 2879 7
  [(p2, 1), (p1439, 1)]
private def p2903 := certified 2903 5
  [(p2, 1), (p1451, 1)]
private def p2909 := certified 2909 2
  [(p2, 2), (p727, 1)]
private def p2927 := certified 2927 5
  [(p2, 1), (p7, 1), (p11, 1), (p19, 1)]
private def p2939 := certified 2939 2
  [(p2, 1), (p13, 1), (p113, 1)]
private def p2969 := certified 2969 3
  [(p2, 3), (p7, 1), (p53, 1)]
private def p3023 := certified 3023 5
  [(p2, 1), (p1511, 1)]
private def p3037 := certified 3037 2
  [(p2, 2), (p3, 1), (p11, 1), (p23, 1)]
private def p3049 := certified 3049 11
  [(p2, 3), (p3, 1), (p127, 1)]
private def p3089 := certified 3089 3
  [(p2, 4), (p193, 1)]
private def p3119 := certified 3119 7
  [(p2, 1), (p1559, 1)]
private def p3121 := certified 3121 7
  [(p2, 4), (p3, 1), (p5, 1), (p13, 1)]
private def p3137 := certified 3137 3
  [(p2, 6), (p7, 2)]
private def p3167 := certified 3167 5
  [(p2, 1), (p1583, 1)]
private def p3187 := certified 3187 2
  [(p2, 1), (p3, 3), (p59, 1)]
private def p3191 := certified 3191 11
  [(p2, 1), (p5, 1), (p11, 1), (p29, 1)]
private def p3257 := certified 3257 3
  [(p2, 3), (p11, 1), (p37, 1)]
private def p3271 := certified 3271 3
  [(p2, 1), (p3, 1), (p5, 1), (p109, 1)]
private def p3331 := certified 3331 3
  [(p2, 1), (p3, 2), (p5, 1), (p37, 1)]
private def p3347 := certified 3347 2
  [(p2, 1), (p7, 1), (p239, 1)]
private def p3371 := certified 3371 2
  [(p2, 1), (p5, 1), (p337, 1)]
private def p3389 := certified 3389 3
  [(p2, 2), (p7, 1), (p11, 2)]
private def p3391 := certified 3391 3
  [(p2, 1), (p3, 1), (p5, 1), (p113, 1)]
private def p3407 := certified 3407 5
  [(p2, 1), (p13, 1), (p131, 1)]
private def p3413 := certified 3413 2
  [(p2, 2), (p853, 1)]
private def p3433 := certified 3433 5
  [(p2, 3), (p3, 1), (p11, 1), (p13, 1)]
private def p3449 := certified 3449 3
  [(p2, 3), (p431, 1)]
private def p3457 := certified 3457 7
  [(p2, 7), (p3, 3)]
private def p3463 := certified 3463 3
  [(p2, 1), (p3, 1), (p577, 1)]
private def p3499 := certified 3499 2
  [(p2, 1), (p3, 1), (p11, 1), (p53, 1)]
private def p3517 := certified 3517 2
  [(p2, 2), (p3, 1), (p293, 1)]
private def p3527 := certified 3527 5
  [(p2, 1), (p41, 1), (p43, 1)]
private def p3539 := certified 3539 2
  [(p2, 1), (p29, 1), (p61, 1)]
private def p3559 := certified 3559 3
  [(p2, 1), (p3, 1), (p593, 1)]
private def p3583 := certified 3583 3
  [(p2, 1), (p3, 2), (p199, 1)]
private def p3593 := certified 3593 3
  [(p2, 3), (p449, 1)]
private def p3613 := certified 3613 2
  [(p2, 2), (p3, 1), (p7, 1), (p43, 1)]
private def p3623 := certified 3623 5
  [(p2, 1), (p1811, 1)]
private def p3631 := certified 3631 15
  [(p2, 1), (p3, 1), (p5, 1), (p11, 2)]
private def p3637 := certified 3637 2
  [(p2, 2), (p3, 2), (p101, 1)]
private def p3709 := certified 3709 2
  [(p2, 2), (p3, 2), (p103, 1)]
private def p3719 := certified 3719 7
  [(p2, 1), (p11, 1), (p13, 2)]
private def p3727 := certified 3727 3
  [(p2, 1), (p3, 4), (p23, 1)]
private def p3739 := certified 3739 7
  [(p2, 1), (p3, 1), (p7, 1), (p89, 1)]
private def p3761 := certified 3761 3
  [(p2, 4), (p5, 1), (p47, 1)]
private def p3823 := certified 3823 3
  [(p2, 1), (p3, 1), (p7, 2), (p13, 1)]
private def p3863 := certified 3863 5
  [(p2, 1), (p1931, 1)]
private def p3877 := certified 3877 2
  [(p2, 2), (p3, 1), (p17, 1), (p19, 1)]
private def p3911 := certified 3911 13
  [(p2, 1), (p5, 1), (p17, 1), (p23, 1)]
private def p3923 := certified 3923 2
  [(p2, 1), (p37, 1), (p53, 1)]
private def p3929 := certified 3929 3
  [(p2, 3), (p491, 1)]
private def p4007 := certified 4007 5
  [(p2, 1), (p2003, 1)]
private def p4013 := certified 4013 2
  [(p2, 2), (p17, 1), (p59, 1)]
private def p4051 := certified 4051 10
  [(p2, 1), (p3, 4), (p5, 2)]
private def p4093 := certified 4093 2
  [(p2, 2), (p3, 1), (p11, 1), (p31, 1)]
private def p4111 := certified 4111 12
  [(p2, 1), (p3, 1), (p5, 1), (p137, 1)]
private def p4159 := certified 4159 3
  [(p2, 1), (p3, 3), (p7, 1), (p11, 1)]
private def p4219 := certified 4219 2
  [(p2, 1), (p3, 1), (p19, 1), (p37, 1)]
private def p4229 := certified 4229 2
  [(p2, 2), (p7, 1), (p151, 1)]
private def p4241 := certified 4241 3
  [(p2, 4), (p5, 1), (p53, 1)]
private def p4243 := certified 4243 2
  [(p2, 1), (p3, 1), (p7, 1), (p101, 1)]
private def p4271 := certified 4271 7
  [(p2, 1), (p5, 1), (p7, 1), (p61, 1)]
private def p4327 := certified 4327 3
  [(p2, 1), (p3, 1), (p7, 1), (p103, 1)]
private def p4357 := certified 4357 2
  [(p2, 2), (p3, 2), (p11, 2)]
private def p4447 := certified 4447 3
  [(p2, 1), (p3, 2), (p13, 1), (p19, 1)]
private def p4547 := certified 4547 2
  [(p2, 1), (p2273, 1)]
private def p4567 := certified 4567 3
  [(p2, 1), (p3, 1), (p761, 1)]
private def p4621 := certified 4621 2
  [(p2, 2), (p3, 1), (p5, 1), (p7, 1), (p11, 1)]
private def p4639 := certified 4639 3
  [(p2, 1), (p3, 1), (p773, 1)]
private def p4691 := certified 4691 2
  [(p2, 1), (p5, 1), (p7, 1), (p67, 1)]
private def p4789 := certified 4789 2
  [(p2, 2), (p3, 2), (p7, 1), (p19, 1)]
private def p4831 := certified 4831 3
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p23, 1)]
private def p4889 := certified 4889 3
  [(p2, 3), (p13, 1), (p47, 1)]
private def p4931 := certified 4931 6
  [(p2, 1), (p5, 1), (p17, 1), (p29, 1)]
private def p4969 := certified 4969 11
  [(p2, 3), (p3, 3), (p23, 1)]
private def p4973 := certified 4973 2
  [(p2, 2), (p11, 1), (p113, 1)]
private def p4993 := certified 4993 5
  [(p2, 7), (p3, 1), (p13, 1)]
private def p5003 := certified 5003 2
  [(p2, 1), (p41, 1), (p61, 1)]
private def p5059 := certified 5059 2
  [(p2, 1), (p3, 2), (p281, 1)]
private def p5081 := certified 5081 3
  [(p2, 3), (p5, 1), (p127, 1)]
private def p5107 := certified 5107 2
  [(p2, 1), (p3, 1), (p23, 1), (p37, 1)]
private def p5113 := certified 5113 19
  [(p2, 3), (p3, 2), (p71, 1)]
private def p5171 := certified 5171 2
  [(p2, 1), (p5, 1), (p11, 1), (p47, 1)]
private def p5189 := certified 5189 2
  [(p2, 2), (p1297, 1)]
private def p5231 := certified 5231 7
  [(p2, 1), (p5, 1), (p523, 1)]
private def p5333 := certified 5333 2
  [(p2, 2), (p31, 1), (p43, 1)]
private def p5407 := certified 5407 3
  [(p2, 1), (p3, 1), (p17, 1), (p53, 1)]
private def p5417 := certified 5417 3
  [(p2, 3), (p677, 1)]
private def p5431 := certified 5431 3
  [(p2, 1), (p3, 1), (p5, 1), (p181, 1)]
private def p5501 := certified 5501 2
  [(p2, 2), (p5, 3), (p11, 1)]
private def p5581 := certified 5581 6
  [(p2, 2), (p3, 2), (p5, 1), (p31, 1)]
private def p5651 := certified 5651 2
  [(p2, 1), (p5, 2), (p113, 1)]
private def p5717 := certified 5717 2
  [(p2, 2), (p1429, 1)]
private def p5743 := certified 5743 10
  [(p2, 1), (p3, 2), (p11, 1), (p29, 1)]
private def p5801 := certified 5801 3
  [(p2, 3), (p5, 2), (p29, 1)]
private def p5839 := certified 5839 6
  [(p2, 1), (p3, 1), (p7, 1), (p139, 1)]
private def p6073 := certified 6073 10
  [(p2, 3), (p3, 1), (p11, 1), (p23, 1)]
private def p6163 := certified 6163 3
  [(p2, 1), (p3, 1), (p13, 1), (p79, 1)]
private def p6229 := certified 6229 2
  [(p2, 2), (p3, 2), (p173, 1)]
private def p6271 := certified 6271 11
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p19, 1)]
private def p6323 := certified 6323 2
  [(p2, 1), (p29, 1), (p109, 1)]
private def p6563 := certified 6563 5
  [(p2, 1), (p17, 1), (p193, 1)]
private def p6703 := certified 6703 5
  [(p2, 1), (p3, 1), (p1117, 1)]
private def p6709 := certified 6709 2
  [(p2, 2), (p3, 1), (p13, 1), (p43, 1)]
private def p6827 := certified 6827 2
  [(p2, 1), (p3413, 1)]
private def p6871 := certified 6871 3
  [(p2, 1), (p3, 1), (p5, 1), (p229, 1)]
private def p6977 := certified 6977 3
  [(p2, 6), (p109, 1)]
private def p6991 := certified 6991 6
  [(p2, 1), (p3, 1), (p5, 1), (p233, 1)]
private def p7027 := certified 7027 2
  [(p2, 1), (p3, 1), (p1171, 1)]
private def p7069 := certified 7069 2
  [(p2, 2), (p3, 1), (p19, 1), (p31, 1)]
private def p7103 := certified 7103 5
  [(p2, 1), (p53, 1), (p67, 1)]
private def p7207 := certified 7207 3
  [(p2, 1), (p3, 1), (p1201, 1)]
private def p7333 := certified 7333 6
  [(p2, 2), (p3, 1), (p13, 1), (p47, 1)]
private def p7489 := certified 7489 7
  [(p2, 6), (p3, 2), (p13, 1)]
private def p7523 := certified 7523 2
  [(p2, 1), (p3761, 1)]
private def p7753 := certified 7753 10
  [(p2, 3), (p3, 1), (p17, 1), (p19, 1)]
private def p7759 := certified 7759 3
  [(p2, 1), (p3, 2), (p431, 1)]
private def p7793 := certified 7793 3
  [(p2, 4), (p487, 1)]
private def p7823 := certified 7823 5
  [(p2, 1), (p3911, 1)]
private def p7841 := certified 7841 12
  [(p2, 5), (p5, 1), (p7, 2)]
private def p7853 := certified 7853 2
  [(p2, 2), (p13, 1), (p151, 1)]
private def p7883 := certified 7883 2
  [(p2, 1), (p7, 1), (p563, 1)]
private def p8069 := certified 8069 2
  [(p2, 2), (p2017, 1)]
private def p8291 := certified 8291 2
  [(p2, 1), (p5, 1), (p829, 1)]
private def p8353 := certified 8353 5
  [(p2, 5), (p3, 2), (p29, 1)]
private def p8363 := certified 8363 2
  [(p2, 1), (p37, 1), (p113, 1)]
private def p8623 := certified 8623 3
  [(p2, 1), (p3, 2), (p479, 1)]
private def p8663 := certified 8663 5
  [(p2, 1), (p61, 1), (p71, 1)]
private def p8713 := certified 8713 5
  [(p2, 3), (p3, 2), (p11, 2)]
private def p8737 := certified 8737 5
  [(p2, 5), (p3, 1), (p7, 1), (p13, 1)]
private def p8753 := certified 8753 3
  [(p2, 4), (p547, 1)]
private def p8849 := certified 8849 3
  [(p2, 4), (p7, 1), (p79, 1)]
private def p8929 := certified 8929 11
  [(p2, 5), (p3, 2), (p31, 1)]
private def p9067 := certified 9067 3
  [(p2, 1), (p3, 1), (p1511, 1)]
private def p9239 := certified 9239 19
  [(p2, 1), (p31, 1), (p149, 1)]
private def p9311 := certified 9311 7
  [(p2, 1), (p5, 1), (p7, 2), (p19, 1)]
private def p9619 := certified 9619 2
  [(p2, 1), (p3, 1), (p7, 1), (p229, 1)]
private def p9631 := certified 9631 3
  [(p2, 1), (p3, 2), (p5, 1), (p107, 1)]
private def p9811 := certified 9811 3
  [(p2, 1), (p3, 2), (p5, 1), (p109, 1)]
private def p9829 := certified 9829 10
  [(p2, 2), (p3, 3), (p7, 1), (p13, 1)]
private def p9967 := certified 9967 3
  [(p2, 1), (p3, 1), (p11, 1), (p151, 1)]
private def p9973 := certified 9973 11
  [(p2, 2), (p3, 2), (p277, 1)]
private def p10037 := certified 10037 2
  [(p2, 2), (p13, 1), (p193, 1)]
private def p10163 := certified 10163 2
  [(p2, 1), (p5081, 1)]
private def p10247 := certified 10247 5
  [(p2, 1), (p47, 1), (p109, 1)]
private def p10343 := certified 10343 5
  [(p2, 1), (p5171, 1)]
private def p10613 := certified 10613 2
  [(p2, 2), (p7, 1), (p379, 1)]
private def p10667 := certified 10667 2
  [(p2, 1), (p5333, 1)]
private def p10861 := certified 10861 2
  [(p2, 2), (p3, 1), (p5, 1), (p181, 1)]
private def p10937 := certified 10937 3
  [(p2, 3), (p1367, 1)]
private def p10939 := certified 10939 3
  [(p2, 1), (p3, 1), (p1823, 1)]
private def p11003 := certified 11003 2
  [(p2, 1), (p5501, 1)]
private def p11173 := certified 11173 5
  [(p2, 2), (p3, 1), (p7, 2), (p19, 1)]
private def p11177 := certified 11177 3
  [(p2, 3), (p11, 1), (p127, 1)]
private def p11321 := certified 11321 3
  [(p2, 3), (p5, 1), (p283, 1)]
private def p11369 := certified 11369 3
  [(p2, 3), (p7, 2), (p29, 1)]
private def p11393 := certified 11393 3
  [(p2, 7), (p89, 1)]
private def p11447 := certified 11447 5
  [(p2, 1), (p59, 1), (p97, 1)]
private def p11471 := certified 11471 11
  [(p2, 1), (p5, 1), (p31, 1), (p37, 1)]
private def p11579 := certified 11579 2
  [(p2, 1), (p7, 1), (p827, 1)]
private def p11593 := certified 11593 5
  [(p2, 3), (p3, 2), (p7, 1), (p23, 1)]
private def p11621 := certified 11621 2
  [(p2, 2), (p5, 1), (p7, 1), (p83, 1)]
private def p11783 := certified 11783 5
  [(p2, 1), (p43, 1), (p137, 1)]
private def p11933 := certified 11933 2
  [(p2, 2), (p19, 1), (p157, 1)]
private def p12073 := certified 12073 7
  [(p2, 3), (p3, 1), (p503, 1)]
private def p12101 := certified 12101 3
  [(p2, 2), (p5, 2), (p11, 2)]
private def p12197 := certified 12197 2
  [(p2, 2), (p3049, 1)]
private def p12281 := certified 12281 3
  [(p2, 3), (p5, 1), (p307, 1)]
private def p12541 := certified 12541 14
  [(p2, 2), (p3, 1), (p5, 1), (p11, 1), (p19, 1)]
private def p12583 := certified 12583 5
  [(p2, 1), (p3, 3), (p233, 1)]
private def p12619 := certified 12619 2
  [(p2, 1), (p3, 2), (p701, 1)]
private def p12647 := certified 12647 5
  [(p2, 1), (p6323, 1)]
private def p12697 := certified 12697 7
  [(p2, 3), (p3, 1), (p23, 2)]
private def p12821 := certified 12821 2
  [(p2, 2), (p5, 1), (p641, 1)]
private def p13001 := certified 13001 3
  [(p2, 3), (p5, 3), (p13, 1)]
private def p13127 := certified 13127 5
  [(p2, 1), (p6563, 1)]
private def p13613 := certified 13613 2
  [(p2, 2), (p41, 1), (p83, 1)]
private def p14011 := certified 14011 2
  [(p2, 1), (p3, 1), (p5, 1), (p467, 1)]
private def p14051 := certified 14051 2
  [(p2, 1), (p5, 2), (p281, 1)]
private def p14143 := certified 14143 3
  [(p2, 1), (p3, 1), (p2357, 1)]
private def p14153 := certified 14153 3
  [(p2, 3), (p29, 1), (p61, 1)]
private def p14197 := certified 14197 11
  [(p2, 2), (p3, 1), (p7, 1), (p13, 2)]
private def p14321 := certified 14321 3
  [(p2, 4), (p5, 1), (p179, 1)]
private def p14347 := certified 14347 3
  [(p2, 1), (p3, 2), (p797, 1)]
private def p14489 := certified 14489 3
  [(p2, 3), (p1811, 1)]
private def p14759 := certified 14759 17
  [(p2, 1), (p47, 1), (p157, 1)]
private def p14797 := certified 14797 2
  [(p2, 2), (p3, 3), (p137, 1)]
private def p14887 := certified 14887 3
  [(p2, 1), (p3, 2), (p827, 1)]
private def p14923 := certified 14923 2
  [(p2, 1), (p3, 2), (p829, 1)]
private def p15461 := certified 15461 2
  [(p2, 2), (p5, 1), (p773, 1)]
private def p15583 := certified 15583 5
  [(p2, 1), (p3, 1), (p7, 2), (p53, 1)]
private def p15647 := certified 15647 5
  [(p2, 1), (p7823, 1)]
private def p15683 := certified 15683 2
  [(p2, 1), (p7841, 1)]
private def p15767 := certified 15767 5
  [(p2, 1), (p7883, 1)]
private def p15907 := certified 15907 2
  [(p2, 1), (p3, 1), (p11, 1), (p241, 1)]
private def p16139 := certified 16139 2
  [(p2, 1), (p8069, 1)]
private def p16141 := certified 16141 6
  [(p2, 2), (p3, 1), (p5, 1), (p269, 1)]
private def p16217 := certified 16217 3
  [(p2, 3), (p2027, 1)]
private def p16633 := certified 16633 15
  [(p2, 3), (p3, 3), (p7, 1), (p11, 1)]
private def p16823 := certified 16823 5
  [(p2, 1), (p13, 1), (p647, 1)]
private def p16871 := certified 16871 17
  [(p2, 1), (p5, 1), (p7, 1), (p241, 1)]
private def p16931 := certified 16931 2
  [(p2, 1), (p5, 1), (p1693, 1)]
private def p17021 := certified 17021 2
  [(p2, 2), (p5, 1), (p23, 1), (p37, 1)]
private def p17053 := certified 17053 2
  [(p2, 2), (p3, 1), (p7, 2), (p29, 1)]
private def p17321 := certified 17321 3
  [(p2, 3), (p5, 1), (p433, 1)]
private def p17419 := certified 17419 3
  [(p2, 1), (p3, 1), (p2903, 1)]
private def p17789 := certified 17789 2
  [(p2, 2), (p4447, 1)]
private def p18041 := certified 18041 3
  [(p2, 3), (p5, 1), (p11, 1), (p41, 1)]
private def p18143 := certified 18143 5
  [(p2, 1), (p47, 1), (p193, 1)]
private def p18223 := certified 18223 3
  [(p2, 1), (p3, 1), (p3037, 1)]
private def p18523 := certified 18523 3
  [(p2, 1), (p3, 3), (p7, 3)]
private def p19001 := certified 19001 3
  [(p2, 3), (p5, 3), (p19, 1)]
private def p19717 := certified 19717 2
  [(p2, 2), (p3, 1), (p31, 1), (p53, 1)]
private def p19919 := certified 19919 7
  [(p2, 1), (p23, 1), (p433, 1)]
private def p19927 := certified 19927 6
  [(p2, 1), (p3, 5), (p41, 1)]
private def p19937 := certified 19937 3
  [(p2, 5), (p7, 1), (p89, 1)]
private def p19993 := certified 19993 10
  [(p2, 3), (p3, 1), (p7, 2), (p17, 1)]
private def p20483 := certified 20483 5
  [(p2, 1), (p7, 2), (p11, 1), (p19, 1)]
private def p20747 := certified 20747 5
  [(p2, 1), (p11, 1), (p23, 1), (p41, 1)]
private def p21589 := certified 21589 2
  [(p2, 2), (p3, 1), (p7, 1), (p257, 1)]
private def p21701 := certified 21701 2
  [(p2, 2), (p5, 2), (p7, 1), (p31, 1)]
private def p22067 := certified 22067 2
  [(p2, 1), (p11, 1), (p17, 1), (p59, 1)]
private def p22447 := certified 22447 3
  [(p2, 1), (p3, 2), (p29, 1), (p43, 1)]
private def p22639 := certified 22639 6
  [(p2, 1), (p3, 1), (p7, 3), (p11, 1)]
private def p22699 := certified 22699 12
  [(p2, 1), (p3, 2), (p13, 1), (p97, 1)]
private def p22727 := certified 22727 5
  [(p2, 1), (p11, 1), (p1033, 1)]
private def p22787 := certified 22787 2
  [(p2, 1), (p11393, 1)]
private def p22943 := certified 22943 5
  [(p2, 1), (p11471, 1)]
private def p23417 := certified 23417 3
  [(p2, 3), (p2927, 1)]
private def p24203 := certified 24203 2
  [(p2, 1), (p12101, 1)]
private def p24391 := certified 24391 3
  [(p2, 1), (p3, 2), (p5, 1), (p271, 1)]
private def p24847 := certified 24847 3
  [(p2, 1), (p3, 1), (p41, 1), (p101, 1)]
private def p24917 := certified 24917 2
  [(p2, 2), (p6229, 1)]
private def p25031 := certified 25031 13
  [(p2, 1), (p5, 1), (p2503, 1)]
private def p25073 := certified 25073 3
  [(p2, 4), (p1567, 1)]
private def p25219 := certified 25219 2
  [(p2, 1), (p3, 3), (p467, 1)]
private def p25357 := certified 25357 2
  [(p2, 2), (p3, 1), (p2113, 1)]
private def p25447 := certified 25447 3
  [(p2, 1), (p3, 1), (p4241, 1)]
private def p25541 := certified 25541 2
  [(p2, 2), (p5, 1), (p1277, 1)]
private def p25609 := certified 25609 7
  [(p2, 3), (p3, 1), (p11, 1), (p97, 1)]
private def p25643 := certified 25643 2
  [(p2, 1), (p12821, 1)]
private def p26029 := certified 26029 6
  [(p2, 2), (p3, 3), (p241, 1)]
private def p26203 := certified 26203 3
  [(p2, 1), (p3, 1), (p11, 1), (p397, 1)]
private def p26711 := certified 26711 11
  [(p2, 1), (p5, 1), (p2671, 1)]
private def p27427 := certified 27427 5
  [(p2, 1), (p3, 1), (p7, 1), (p653, 1)]
private def p27431 := certified 27431 17
  [(p2, 1), (p5, 1), (p13, 1), (p211, 1)]
private def p27697 := certified 27697 5
  [(p2, 4), (p3, 1), (p577, 1)]
private def p28099 := certified 28099 2
  [(p2, 1), (p3, 2), (p7, 1), (p223, 1)]
private def p28109 := certified 28109 2
  [(p2, 2), (p7027, 1)]
private def p28687 := certified 28687 6
  [(p2, 1), (p3, 1), (p7, 1), (p683, 1)]
private def p29009 := certified 29009 3
  [(p2, 4), (p7, 2), (p37, 1)]
private def p29207 := certified 29207 5
  [(p2, 1), (p17, 1), (p859, 1)]
private def p29453 := certified 29453 2
  [(p2, 2), (p37, 1), (p199, 1)]
private def p30271 := certified 30271 3
  [(p2, 1), (p3, 1), (p5, 1), (p1009, 1)]
private def p30389 := certified 30389 2
  [(p2, 2), (p71, 1), (p107, 1)]
private def p30431 := certified 30431 11
  [(p2, 1), (p5, 1), (p17, 1), (p179, 1)]
private def p31321 := certified 31321 7
  [(p2, 3), (p3, 3), (p5, 1), (p29, 1)]
private def p32467 := certified 32467 2
  [(p2, 1), (p3, 1), (p7, 1), (p773, 1)]
private def p32503 := certified 32503 3
  [(p2, 1), (p3, 1), (p5417, 1)]
private def p32713 := certified 32713 5
  [(p2, 3), (p3, 1), (p29, 1), (p47, 1)]
private def p32803 := certified 32803 5
  [(p2, 1), (p3, 1), (p7, 1), (p11, 1), (p71, 1)]
private def p33487 := certified 33487 6
  [(p2, 1), (p3, 1), (p5581, 1)]
private def p33829 := certified 33829 2
  [(p2, 2), (p3, 1), (p2819, 1)]
private def p33911 := certified 33911 11
  [(p2, 1), (p5, 1), (p3391, 1)]
private def p34549 := certified 34549 2
  [(p2, 2), (p3, 1), (p2879, 1)]
private def p34603 := certified 34603 2
  [(p2, 1), (p3, 1), (p73, 1), (p79, 1)]
private def p34819 := certified 34819 2
  [(p2, 1), (p3, 1), (p7, 1), (p829, 1)]
private def p35747 := certified 35747 2
  [(p2, 1), (p61, 1), (p293, 1)]
private def p37489 := certified 37489 19
  [(p2, 4), (p3, 1), (p11, 1), (p71, 1)]
private def p39041 := certified 39041 3
  [(p2, 7), (p5, 1), (p61, 1)]
private def p39079 := certified 39079 3
  [(p2, 1), (p3, 2), (p13, 1), (p167, 1)]
private def p39839 := certified 39839 7
  [(p2, 1), (p19919, 1)]
private def p39847 := certified 39847 5
  [(p2, 1), (p3, 1), (p29, 1), (p229, 1)]
private def p39869 := certified 39869 2
  [(p2, 2), (p9967, 1)]
private def p40093 := certified 40093 2
  [(p2, 2), (p3, 1), (p13, 1), (p257, 1)]
private def p40591 := certified 40591 13
  [(p2, 1), (p3, 2), (p5, 1), (p11, 1), (p41, 1)]
private def p41183 := certified 41183 5
  [(p2, 1), (p59, 1), (p349, 1)]
private def p41681 := certified 41681 3
  [(p2, 4), (p5, 1), (p521, 1)]
private def p42499 := certified 42499 2
  [(p2, 1), (p3, 3), (p787, 1)]
private def p45139 := certified 45139 2
  [(p2, 1), (p3, 1), (p7523, 1)]
private def p46771 := certified 46771 2
  [(p2, 1), (p3, 1), (p5, 1), (p1559, 1)]
private def p47119 := certified 47119 3
  [(p2, 1), (p3, 1), (p7853, 1)]
private def p49363 := certified 49363 2
  [(p2, 1), (p3, 1), (p19, 1), (p433, 1)]
private def p50131 := certified 50131 2
  [(p2, 1), (p3, 2), (p5, 1), (p557, 1)]
private def p51157 := certified 51157 5
  [(p2, 2), (p3, 2), (p7, 2), (p29, 1)]
private def p51361 := certified 51361 37
  [(p2, 5), (p3, 1), (p5, 1), (p107, 1)]
private def p52051 := certified 52051 2
  [(p2, 1), (p3, 1), (p5, 2), (p347, 1)]
private def p53299 := certified 53299 2
  [(p2, 1), (p3, 4), (p7, 1), (p47, 1)]
private def p54163 := certified 54163 2
  [(p2, 1), (p3, 3), (p17, 1), (p59, 1)]
private def p54437 := certified 54437 2
  [(p2, 2), (p31, 1), (p439, 1)]
private def p55343 := certified 55343 7
  [(p2, 1), (p7, 1), (p59, 1), (p67, 1)]
private def p56131 := certified 56131 2
  [(p2, 1), (p3, 1), (p5, 1), (p1871, 1)]
private def p56179 := certified 56179 3
  [(p2, 1), (p3, 2), (p3121, 1)]
private def p56197 := certified 56197 13
  [(p2, 2), (p3, 2), (p7, 1), (p223, 1)]
private def p57329 := certified 57329 3
  [(p2, 4), (p3583, 1)]
private def p57943 := certified 57943 5
  [(p2, 1), (p3, 3), (p29, 1), (p37, 1)]
private def p58109 := certified 58109 2
  [(p2, 2), (p73, 1), (p199, 1)]
private def p59833 := certified 59833 5
  [(p2, 3), (p3, 3), (p277, 1)]
private def p59921 := certified 59921 3
  [(p2, 4), (p5, 1), (p7, 1), (p107, 1)]
private def p60161 := certified 60161 3
  [(p2, 8), (p5, 1), (p47, 1)]
private def p60779 := certified 60779 2
  [(p2, 1), (p30389, 1)]
private def p61283 := certified 61283 2
  [(p2, 1), (p13, 1), (p2357, 1)]
private def p63629 := certified 63629 2
  [(p2, 2), (p15907, 1)]
private def p65719 := certified 65719 3
  [(p2, 1), (p3, 3), (p1217, 1)]
private def p67927 := certified 67927 3
  [(p2, 1), (p3, 1), (p11321, 1)]
private def p68819 := certified 68819 2
  [(p2, 1), (p19, 1), (p1811, 1)]
private def p68917 := certified 68917 5
  [(p2, 2), (p3, 1), (p5743, 1)]
private def p69623 := certified 69623 5
  [(p2, 1), (p7, 1), (p4973, 1)]
private def p71143 := certified 71143 6
  [(p2, 1), (p3, 1), (p71, 1), (p167, 1)]
private def p72461 := certified 72461 2
  [(p2, 2), (p5, 1), (p3623, 1)]
private def p74203 := certified 74203 2
  [(p2, 1), (p3, 1), (p83, 1), (p149, 1)]
private def p74903 := certified 74903 5
  [(p2, 1), (p17, 1), (p2203, 1)]
private def p76163 := certified 76163 2
  [(p2, 1), (p113, 1), (p337, 1)]
private def p77849 := certified 77849 3
  [(p2, 3), (p37, 1), (p263, 1)]
private def p77951 := certified 77951 11
  [(p2, 1), (p5, 2), (p1559, 1)]
private def p78007 := certified 78007 3
  [(p2, 1), (p3, 1), (p13001, 1)]
private def p78101 := certified 78101 2
  [(p2, 2), (p5, 2), (p11, 1), (p71, 1)]
private def p79687 := certified 79687 3
  [(p2, 1), (p3, 2), (p19, 1), (p233, 1)]
private def p79699 := certified 79699 2
  [(p2, 1), (p3, 1), (p37, 1), (p359, 1)]
private def p80209 := certified 80209 14
  [(p2, 4), (p3, 2), (p557, 1)]
private def p82913 := certified 82913 3
  [(p2, 5), (p2591, 1)]
private def p84067 := certified 84067 2
  [(p2, 1), (p3, 1), (p14011, 1)]
private def p84649 := certified 84649 13
  [(p2, 3), (p3, 1), (p3527, 1)]
private def p85193 := certified 85193 3
  [(p2, 3), (p23, 1), (p463, 1)]
private def p85691 := certified 85691 2
  [(p2, 1), (p5, 1), (p11, 1), (p19, 1), (p41, 1)]
private def p86357 := certified 86357 2
  [(p2, 2), (p21589, 1)]
private def p88903 := certified 88903 3
  [(p2, 1), (p3, 2), (p11, 1), (p449, 1)]
private def p94777 := certified 94777 10
  [(p2, 3), (p3, 1), (p11, 1), (p359, 1)]
private def p96661 := certified 96661 7
  [(p2, 2), (p3, 3), (p5, 1), (p179, 1)]
private def p98081 := certified 98081 6
  [(p2, 5), (p5, 1), (p613, 1)]
private def p98213 := certified 98213 2
  [(p2, 2), (p43, 1), (p571, 1)]
private def p98993 := certified 98993 3
  [(p2, 4), (p23, 1), (p269, 1)]
private def p100237 := certified 100237 5
  [(p2, 2), (p3, 1), (p8353, 1)]
private def p101429 := certified 101429 2
  [(p2, 2), (p25357, 1)]
private def p101839 := certified 101839 15
  [(p2, 1), (p3, 1), (p11, 1), (p1543, 1)]
private def p104971 := certified 104971 2
  [(p2, 1), (p3, 1), (p5, 1), (p3499, 1)]
private def p108421 := certified 108421 17
  [(p2, 2), (p3, 1), (p5, 1), (p13, 1), (p139, 1)]
private def p111431 := certified 111431 13
  [(p2, 1), (p5, 1), (p11, 1), (p1013, 1)]
private def p112363 := certified 112363 2
  [(p2, 1), (p3, 1), (p61, 1), (p307, 1)]
private def p114883 := certified 114883 2
  [(p2, 1), (p3, 1), (p41, 1), (p467, 1)]
private def p118171 := certified 118171 7
  [(p2, 1), (p3, 2), (p5, 1), (p13, 1), (p101, 1)]
private def p127529 := certified 127529 3
  [(p2, 3), (p19, 1), (p839, 1)]
private def p130069 := certified 130069 2
  [(p2, 2), (p3, 2), (p3613, 1)]
private def p131023 := certified 131023 6
  [(p2, 1), (p3, 2), (p29, 1), (p251, 1)]
private def p132403 := certified 132403 3
  [(p2, 1), (p3, 1), (p22067, 1)]
private def p132949 := certified 132949 2
  [(p2, 2), (p3, 3), (p1231, 1)]
private def p137639 := certified 137639 13
  [(p2, 1), (p68819, 1)]
private def p139241 := certified 139241 3
  [(p2, 3), (p5, 1), (p59, 2)]
private def p141971 := certified 141971 2
  [(p2, 1), (p5, 1), (p14197, 1)]
private def p143593 := certified 143593 5
  [(p2, 3), (p3, 1), (p31, 1), (p193, 1)]
private def p151397 := certified 151397 2
  [(p2, 2), (p7, 1), (p5407, 1)]
private def p159389 := certified 159389 2
  [(p2, 2), (p39847, 1)]
private def p163409 := certified 163409 3
  [(p2, 4), (p7, 1), (p1459, 1)]
private def p168029 := certified 168029 2
  [(p2, 2), (p7, 1), (p17, 1), (p353, 1)]
private def p173219 := certified 173219 2
  [(p2, 1), (p257, 1), (p337, 1)]
private def p180361 := certified 180361 21
  [(p2, 3), (p3, 3), (p5, 1), (p167, 1)]
private def p193603 := certified 193603 2
  [(p2, 1), (p3, 1), (p41, 1), (p787, 1)]
private def p195791 := certified 195791 7
  [(p2, 1), (p5, 1), (p7, 1), (p2797, 1)]
private def p197933 := certified 197933 2
  [(p2, 2), (p7, 1), (p7069, 1)]
private def p200467 := certified 200467 3
  [(p2, 1), (p3, 2), (p7, 1), (p37, 1), (p43, 1)]
private def p202121 := certified 202121 3
  [(p2, 3), (p5, 1), (p31, 1), (p163, 1)]
private def p202859 := certified 202859 2
  [(p2, 1), (p101429, 1)]
private def p207619 := certified 207619 3
  [(p2, 1), (p3, 1), (p34603, 1)]
private def p209431 := certified 209431 6
  [(p2, 1), (p3, 2), (p5, 1), (p13, 1), (p179, 1)]
private def p215843 := certified 215843 2
  [(p2, 1), (p11, 1), (p9811, 1)]
private def p218677 := certified 218677 2
  [(p2, 2), (p3, 1), (p18223, 1)]
private def p221909 := certified 221909 2
  [(p2, 2), (p29, 1), (p1913, 1)]
private def p224717 := certified 224717 2
  [(p2, 2), (p56179, 1)]
private def p227653 := certified 227653 2
  [(p2, 2), (p3, 1), (p61, 1), (p311, 1)]
private def p232103 := certified 232103 5
  [(p2, 1), (p13, 1), (p79, 1), (p113, 1)]
private def p241463 := certified 241463 5
  [(p2, 1), (p13, 1), (p37, 1), (p251, 1)]
private def p249377 := certified 249377 3
  [(p2, 5), (p7793, 1)]
private def p253447 := certified 253447 3
  [(p2, 1), (p3, 1), (p53, 1), (p797, 1)]
private def p258241 := certified 258241 17
  [(p2, 6), (p3, 1), (p5, 1), (p269, 1)]
private def p261721 := certified 261721 7
  [(p2, 3), (p3, 2), (p5, 1), (p727, 1)]
private def p263849 := certified 263849 3
  [(p2, 3), (p13, 1), (p43, 1), (p59, 1)]
private def p271289 := certified 271289 3
  [(p2, 3), (p33911, 1)]
private def p273149 := certified 273149 2
  [(p2, 2), (p23, 1), (p2969, 1)]
private def p278479 := certified 278479 3
  [(p2, 1), (p3, 6), (p191, 1)]
private def p286547 := certified 286547 2
  [(p2, 1), (p13, 1), (p103, 1), (p107, 1)]
private def p286673 := certified 286673 3
  [(p2, 4), (p19, 1), (p23, 1), (p41, 1)]
private def p290539 := certified 290539 3
  [(p2, 1), (p3, 2), (p16141, 1)]
private def p300191 := certified 300191 11
  [(p2, 1), (p5, 1), (p11, 1), (p2729, 1)]
private def p314917 := certified 314917 5
  [(p2, 2), (p3, 1), (p7, 1), (p23, 1), (p163, 1)]
private def p316067 := certified 316067 2
  [(p2, 1), (p23, 1), (p6871, 1)]
private def p318749 := certified 318749 2
  [(p2, 2), (p79687, 1)]
private def p318751 := certified 318751 3
  [(p2, 1), (p3, 1), (p5, 5), (p17, 1)]
private def p321661 := certified 321661 2
  [(p2, 2), (p3, 2), (p5, 1), (p1787, 1)]
private def p326309 := certified 326309 2
  [(p2, 2), (p29, 2), (p97, 1)]
private def p341951 := certified 341951 7
  [(p2, 1), (p5, 2), (p7, 1), (p977, 1)]
private def p342143 := certified 342143 5
  [(p2, 1), (p17, 1), (p29, 1), (p347, 1)]
private def p346439 := certified 346439 7
  [(p2, 1), (p173219, 1)]
private def p359003 := certified 359003 2
  [(p2, 1), (p7, 1), (p25643, 1)]
private def p367121 := certified 367121 3
  [(p2, 4), (p5, 1), (p13, 1), (p353, 1)]
private def p373231 := certified 373231 11
  [(p2, 1), (p3, 2), (p5, 1), (p11, 1), (p13, 1), (p29, 1)]
private def p386263 := certified 386263 5
  [(p2, 1), (p3, 3), (p23, 1), (p311, 1)]
private def p400931 := certified 400931 2
  [(p2, 1), (p5, 1), (p40093, 1)]
private def p407287 := certified 407287 5
  [(p2, 1), (p3, 2), (p11, 3), (p17, 1)]
private def p411821 := certified 411821 2
  [(p2, 2), (p5, 1), (p59, 1), (p349, 1)]
private def p412619 := certified 412619 2
  [(p2, 1), (p103, 1), (p2003, 1)]
private def p414653 := certified 414653 3
  [(p2, 2), (p7, 1), (p59, 1), (p251, 1)]
private def p417239 := certified 417239 7
  [(p2, 1), (p229, 1), (p911, 1)]
private def p444553 := certified 444553 5
  [(p2, 3), (p3, 1), (p18523, 1)]
private def p447701 := certified 447701 2
  [(p2, 2), (p5, 2), (p11, 2), (p37, 1)]
private def p449411 := certified 449411 7
  [(p2, 1), (p5, 1), (p13, 1), (p3457, 1)]
private def p449419 := certified 449419 2
  [(p2, 1), (p3, 1), (p74903, 1)]
private def p452953 := certified 452953 10
  [(p2, 3), (p3, 5), (p233, 1)]
private def p456979 := certified 456979 2
  [(p2, 1), (p3, 1), (p76163, 1)]
private def p458929 := certified 458929 17
  [(p2, 4), (p3, 2), (p3187, 1)]
private def p478069 := certified 478069 2
  [(p2, 2), (p3, 1), (p39839, 1)]
private def p483239 := certified 483239 7
  [(p2, 1), (p7, 2), (p4931, 1)]
private def p493393 := certified 493393 5
  [(p2, 4), (p3, 1), (p19, 1), (p541, 1)]
private def p497141 := certified 497141 3
  [(p2, 2), (p5, 1), (p7, 1), (p53, 1), (p67, 1)]
private def p498857 := certified 498857 3
  [(p2, 3), (p127, 1), (p491, 1)]
private def p501043 := certified 501043 2
  [(p2, 1), (p3, 1), (p113, 1), (p739, 1)]
private def p509027 := certified 509027 2
  [(p2, 1), (p7, 1), (p103, 1), (p353, 1)]
private def p524353 := certified 524353 10
  [(p2, 6), (p3, 1), (p2731, 1)]
private def p530501 := certified 530501 2
  [(p2, 2), (p5, 3), (p1061, 1)]
private def p541669 := certified 541669 6
  [(p2, 2), (p3, 1), (p45139, 1)]
private def p542579 := certified 542579 2
  [(p2, 1), (p271289, 1)]
private def p556943 := certified 556943 5
  [(p2, 1), (p281, 1), (p991, 1)]
private def p556957 := certified 556957 2
  [(p2, 2), (p3, 6), (p191, 1)]
private def p605257 := certified 605257 10
  [(p2, 3), (p3, 1), (p25219, 1)]
private def p626011 := certified 626011 15
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p11, 1), (p271, 1)]
private def p627071 := certified 627071 7
  [(p2, 1), (p5, 1), (p73, 1), (p859, 1)]
private def p637499 := certified 637499 2
  [(p2, 1), (p318749, 1)]
private def p662443 := certified 662443 3
  [(p2, 1), (p3, 1), (p11, 1), (p10037, 1)]
private def p700459 := certified 700459 2
  [(p2, 1), (p3, 1), (p11, 1), (p10613, 1)]
private def p700949 := certified 700949 2
  [(p2, 2), (p19, 1), (p23, 1), (p401, 1)]
private def p715417 := certified 715417 5
  [(p2, 3), (p3, 1), (p13, 1), (p2293, 1)]
private def p718007 := certified 718007 5
  [(p2, 1), (p359003, 1)]
private def p728843 := certified 728843 5
  [(p2, 1), (p373, 1), (p977, 1)]
private def p762001 := certified 762001 17
  [(p2, 4), (p3, 1), (p5, 3), (p127, 1)]
private def p788387 := certified 788387 2
  [(p2, 1), (p19, 1), (p20747, 1)]
private def p789001 := certified 789001 13
  [(p2, 3), (p3, 1), (p5, 3), (p263, 1)]
private def p801859 := certified 801859 2
  [(p2, 1), (p3, 1), (p107, 1), (p1249, 1)]
private def p803939 := certified 803939 2
  [(p2, 1), (p29, 1), (p83, 1), (p167, 1)]
private def p826289 := certified 826289 3
  [(p2, 4), (p43, 1), (p1201, 1)]
private def p852239 := certified 852239 11
  [(p2, 1), (p101, 1), (p4219, 1)]
private def p897497 := certified 897497 3
  [(p2, 3), (p43, 1), (p2609, 1)]
private def p898823 := certified 898823 5
  [(p2, 1), (p449411, 1)]
private def p911773 := certified 911773 5
  [(p2, 2), (p3, 2), (p19, 1), (p31, 1), (p43, 1)]
private def p981319 := certified 981319 6
  [(p2, 1), (p3, 1), (p13, 1), (p23, 1), (p547, 1)]
private def p1005931 := certified 1005931 2
  [(p2, 1), (p3, 2), (p5, 1), (p11177, 1)]
private def p1016689 := certified 1016689 13
  [(p2, 4), (p3, 1), (p59, 1), (p359, 1)]
private def p1062121 := certified 1062121 19
  [(p2, 3), (p3, 1), (p5, 1), (p53, 1), (p167, 1)]
private def p1068941 := certified 1068941 7
  [(p2, 2), (p5, 1), (p19, 1), (p29, 1), (p97, 1)]
private def p1085159 := certified 1085159 11
  [(p2, 1), (p542579, 1)]
private def p1104409 := certified 1104409 7
  [(p2, 3), (p3, 3), (p5113, 1)]
private def p1113899 := certified 1113899 2
  [(p2, 1), (p521, 1), (p1069, 1)]
private def p1137553 := certified 1137553 10
  [(p2, 4), (p3, 1), (p13, 1), (p1823, 1)]
private def p1166323 := certified 1166323 2
  [(p2, 1), (p3, 1), (p29, 1), (p6703, 1)]
private def p1235833 := certified 1235833 5
  [(p2, 3), (p3, 1), (p13, 1), (p17, 1), (p233, 1)]
private def p1274989 := certified 1274989 14
  [(p2, 2), (p3, 1), (p11, 1), (p13, 1), (p743, 1)]
private def p1337173 := certified 1337173 6
  [(p2, 2), (p3, 1), (p111431, 1)]
private def p1351061 := certified 1351061 2
  [(p2, 2), (p5, 1), (p43, 1), (p1571, 1)]
private def p1368803 := certified 1368803 2
  [(p2, 1), (p439, 1), (p1559, 1)]
private def p1372471 := certified 1372471 3
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p4159, 1)]
private def p1436063 := certified 1436063 5
  [(p2, 1), (p61, 1), (p79, 1), (p149, 1)]
private def p1474313 := certified 1474313 3
  [(p2, 3), (p7, 2), (p3761, 1)]
private def p1504117 := certified 1504117 7
  [(p2, 2), (p3, 3), (p19, 1), (p733, 1)]
private def p1591267 := certified 1591267 2
  [(p2, 1), (p3, 1), (p113, 1), (p2347, 1)]
private def p1595389 := certified 1595389 6
  [(p2, 2), (p3, 1), (p132949, 1)]
private def p1603711 := certified 1603711 3
  [(p2, 1), (p3, 2), (p5, 1), (p103, 1), (p173, 1)]
private def p1621093 := certified 1621093 6
  [(p2, 2), (p3, 1), (p11, 1), (p12281, 1)]
private def p1629149 := certified 1629149 2
  [(p2, 2), (p407287, 1)]
private def p1726943 := certified 1726943 5
  [(p2, 1), (p7, 1), (p293, 1), (p421, 1)]
private def p1749089 := certified 1749089 7
  [(p2, 5), (p11, 1), (p4969, 1)]
private def p1755937 := certified 1755937 5
  [(p2, 5), (p3, 2), (p7, 1), (p13, 1), (p67, 1)]
private def p1778213 := certified 1778213 2
  [(p2, 2), (p444553, 1)]
private def p1797641 := certified 1797641 3
  [(p2, 3), (p5, 1), (p13, 1), (p3457, 1)]
private def p1826501 := certified 1826501 2
  [(p2, 2), (p5, 3), (p13, 1), (p281, 1)]
private def p1866877 := certified 1866877 2
  [(p2, 2), (p3, 1), (p11, 1), (p14143, 1)]
private def p1878641 := certified 1878641 3
  [(p2, 4), (p5, 1), (p23, 1), (p1021, 1)]
private def p1912277 := certified 1912277 2
  [(p2, 2), (p478069, 1)]
private def p1936133 := certified 1936133 2
  [(p2, 2), (p11, 1), (p79, 1), (p557, 1)]
private def p2005489 := certified 2005489 7
  [(p2, 4), (p3, 2), (p19, 1), (p733, 1)]
private def p2145421 := certified 2145421 2
  [(p2, 2), (p3, 3), (p5, 1), (p29, 1), (p137, 1)]
private def p2227789 := certified 2227789 2
  [(p2, 2), (p3, 2), (p19, 1), (p3257, 1)]
private def p2329331 := certified 2329331 2
  [(p2, 1), (p5, 1), (p109, 1), (p2137, 1)]
private def p2339287 := certified 2339287 11
  [(p2, 1), (p3, 1), (p43, 1), (p9067, 1)]
private def p2341243 := certified 2341243 2
  [(p2, 1), (p3, 2), (p130069, 1)]
private def p2501327 := certified 2501327 5
  [(p2, 1), (p167, 1), (p7489, 1)]
private def p2549951 := certified 2549951 37
  [(p2, 1), (p5, 2), (p13, 1), (p3923, 1)]
private def p2564719 := certified 2564719 6
  [(p2, 1), (p3, 1), (p13, 1), (p131, 1), (p251, 1)]
private def p2585971 := certified 2585971 2
  [(p2, 1), (p3, 2), (p5, 1), (p59, 1), (p487, 1)]
private def p2617301 := certified 2617301 2
  [(p2, 2), (p5, 2), (p7, 1), (p3739, 1)]
private def p2624753 := certified 2624753 3
  [(p2, 4), (p13, 1), (p12619, 1)]
private def p2800639 := certified 2800639 3
  [(p2, 1), (p3, 2), (p19, 2), (p431, 1)]
private def p2916737 := certified 2916737 3
  [(p2, 7), (p22787, 1)]
private def p2922553 := certified 2922553 5
  [(p2, 3), (p3, 2), (p40591, 1)]
private def p2929699 := certified 2929699 2
  [(p2, 1), (p3, 2), (p47, 1), (p3463, 1)]
private def p2951801 := certified 2951801 3
  [(p2, 3), (p5, 2), (p14759, 1)]
private def p2976097 := certified 2976097 5
  [(p2, 5), (p3, 1), (p29, 1), (p1069, 1)]
private def p2991041 := certified 2991041 3
  [(p2, 6), (p5, 1), (p13, 1), (p719, 1)]
private def p3043783 := certified 3043783 3
  [(p2, 1), (p3, 2), (p7, 3), (p17, 1), (p29, 1)]
private def p3101509 := certified 3101509 2
  [(p2, 2), (p3, 2), (p101, 1), (p853, 1)]
private def p3109411 := certified 3109411 13
  [(p2, 1), (p3, 2), (p5, 1), (p34549, 1)]
private def p3180787 := certified 3180787 2
  [(p2, 1), (p3, 1), (p7, 2), (p31, 1), (p349, 1)]
private def p3201047 := certified 3201047 5
  [(p2, 1), (p1097, 1), (p1459, 1)]
private def p3207397 := certified 3207397 5
  [(p2, 2), (p3, 1), (p23, 1), (p11621, 1)]
private def p3245401 := certified 3245401 21
  [(p2, 3), (p3, 3), (p5, 2), (p601, 1)]
private def p3294659 := certified 3294659 2
  [(p2, 1), (p23, 1), (p67, 1), (p1069, 1)]
private def p3436357 := certified 3436357 2
  [(p2, 2), (p3, 1), (p7, 1), (p11, 1), (p3719, 1)]
private def p3474547 := certified 3474547 2
  [(p2, 1), (p3, 1), (p83, 1), (p6977, 1)]
private def p3595271 := certified 3595271 7
  [(p2, 1), (p5, 1), (p7, 1), (p51361, 1)]
private def p3602441 := certified 3602441 3
  [(p2, 3), (p5, 1), (p113, 1), (p797, 1)]
private def p3677239 := certified 3677239 3
  [(p2, 1), (p3, 4), (p22699, 1)]
private def p3757283 := certified 3757283 2
  [(p2, 1), (p1878641, 1)]
private def p3863759 := certified 3863759 7
  [(p2, 1), (p41, 1), (p47119, 1)]
private def p3865913 := certified 3865913 3
  [(p2, 3), (p483239, 1)]
private def p3972091 := certified 3972091 7
  [(p2, 1), (p3, 1), (p5, 1), (p132403, 1)]
private def p4013423 := certified 4013423 5
  [(p2, 1), (p7, 1), (p286673, 1)]
private def p4045501 := certified 4045501 6
  [(p2, 2), (p3, 2), (p5, 3), (p29, 1), (p31, 1)]
private def p4308043 := certified 4308043 2
  [(p2, 1), (p3, 1), (p718007, 1)]
private def p4424939 := certified 4424939 2
  [(p2, 1), (p7, 1), (p316067, 1)]
private def p4455569 := certified 4455569 3
  [(p2, 4), (p13, 1), (p31, 1), (p691, 1)]
private def p4568327 := certified 4568327 5
  [(p2, 1), (p7, 1), (p326309, 1)]
private def p4691887 := certified 4691887 3
  [(p2, 1), (p3, 1), (p757, 1), (p1033, 1)]
private def p4731299 := certified 4731299 2
  [(p2, 1), (p11, 1), (p13, 1), (p71, 1), (p233, 1)]
private def p4928977 := certified 4928977 10
  [(p2, 4), (p3, 2), (p13, 1), (p2633, 1)]
private def p4943333 := certified 4943333 2
  [(p2, 2), (p1235833, 1)]
private def p5010431 := certified 5010431 19
  [(p2, 1), (p5, 1), (p501043, 1)]
private def p5099879 := certified 5099879 7
  [(p2, 1), (p7, 1), (p89, 1), (p4093, 1)]
private def p5099893 := certified 5099893 2
  [(p2, 2), (p3, 1), (p7, 1), (p109, 1), (p557, 1)]
private def p5414033 := certified 5414033 3
  [(p2, 4), (p13, 1), (p26029, 1)]
private def p5428289 := certified 5428289 3
  [(p2, 6), (p89, 1), (p953, 1)]
private def p5562643 := certified 5562643 5
  [(p2, 1), (p3, 1), (p23, 1), (p173, 1), (p233, 1)]
private def p5844149 := certified 5844149 2
  [(p2, 2), (p547, 1), (p2671, 1)]
private def p6012719 := certified 6012719 11
  [(p2, 1), (p73, 1), (p41183, 1)]
private def p6055169 := certified 6055169 3
  [(p2, 8), (p7, 1), (p31, 1), (p109, 1)]
private def p6214597 := certified 6214597 2
  [(p2, 2), (p3, 1), (p19, 1), (p97, 1), (p281, 1)]
private def p6364763 := certified 6364763 2
  [(p2, 1), (p1723, 1), (p1847, 1)]
private def p6403979 := certified 6403979 6
  [(p2, 1), (p7, 1), (p59, 1), (p7753, 1)]
private def p6414787 := certified 6414787 2
  [(p2, 1), (p3, 2), (p7, 3), (p1039, 1)]
private def p6789941 := certified 6789941 2
  [(p2, 2), (p5, 1), (p257, 1), (p1321, 1)]
private def p7190537 := certified 7190537 3
  [(p2, 3), (p23, 1), (p39079, 1)]
private def p7234093 := certified 7234093 5
  [(p2, 2), (p3, 2), (p37, 1), (p5431, 1)]
private def p7762739 := certified 7762739 2
  [(p2, 1), (p61, 1), (p63629, 1)]
private def p7935071 := certified 7935071 7
  [(p2, 1), (p5, 1), (p11, 1), (p13, 1), (p31, 1), (p179, 1)]
private def p8023039 := certified 8023039 3
  [(p2, 1), (p3, 1), (p1337173, 1)]
private def p8063411 := certified 8063411 2
  [(p2, 1), (p5, 1), (p19, 1), (p31, 1), (p37, 2)]
private def p8135093 := certified 8135093 3
  [(p2, 2), (p7, 1), (p290539, 1)]
private def p8176769 := certified 8176769 3
  [(p2, 7), (p127, 1), (p503, 1)]
private def p8241113 := certified 8241113 3
  [(p2, 3), (p11, 1), (p71, 1), (p1319, 1)]
private def p8310293 := certified 8310293 2
  [(p2, 2), (p83, 1), (p25031, 1)]
private def p8616379 := certified 8616379 2
  [(p2, 1), (p3, 1), (p1436063, 1)]
private def p8685857 := certified 8685857 3
  [(p2, 5), (p71, 1), (p3823, 1)]
private def p8798431 := certified 8798431 51
  [(p2, 1), (p3, 1), (p5, 1), (p313, 1), (p937, 1)]
private def p8849861 := certified 8849861 3
  [(p2, 2), (p5, 1), (p17, 1), (p26029, 1)]
private def p8849879 := certified 8849879 11
  [(p2, 1), (p4424939, 1)]
private def p8911103 := certified 8911103 5
  [(p2, 1), (p53, 1), (p84067, 1)]
private def p8922937 := certified 8922937 5
  [(p2, 3), (p3, 1), (p11, 1), (p73, 1), (p463, 1)]
private def p8943229 := certified 8943229 2
  [(p2, 2), (p3, 2), (p7, 1), (p23, 1), (p1543, 1)]
private def p9389459 := certified 9389459 2
  [(p2, 1), (p13, 1), (p19, 1), (p83, 1), (p229, 1)]
private def p9462599 := certified 9462599 11
  [(p2, 1), (p4731299, 1)]
private def p9722611 := certified 9722611 17
  [(p2, 1), (p3, 2), (p5, 1), (p59, 1), (p1831, 1)]
private def p9877643 := certified 9877643 2
  [(p2, 1), (p463, 1), (p10667, 1)]
private def p10199767 := certified 10199767 3
  [(p2, 1), (p3, 1), (p859, 1), (p1979, 1)]
private def p11009171 := certified 11009171 2
  [(p2, 1), (p5, 1), (p19, 1), (p57943, 1)]
private def p11379521 := certified 11379521 3
  [(p2, 6), (p5, 1), (p43, 1), (p827, 1)]
private def p11448839 := certified 11448839 19
  [(p2, 1), (p79, 1), (p72461, 1)]
private def p11774627 := certified 11774627 2
  [(p2, 1), (p41, 1), (p143593, 1)]
private def p12136219 := certified 12136219 2
  [(p2, 1), (p3, 1), (p89, 1), (p22727, 1)]
private def p12829573 := certified 12829573 6
  [(p2, 2), (p3, 2), (p7, 3), (p1039, 1)]
private def p12958807 := certified 12958807 3
  [(p2, 1), (p3, 1), (p7, 1), (p31, 1), (p37, 1), (p269, 1)]
private def p12971573 := certified 12971573 2
  [(p2, 2), (p83, 1), (p89, 1), (p439, 1)]
private def p13021909 := certified 13021909 2
  [(p2, 2), (p3, 1), (p1085159, 1)]
private def p13521929 := certified 13521929 3
  [(p2, 3), (p7, 1), (p241463, 1)]
private def p13707437 := certified 13707437 2
  [(p2, 2), (p19, 1), (p180361, 1)]
private def p14047459 := certified 14047459 2
  [(p2, 1), (p3, 1), (p2341243, 1)]
private def p14262869 := certified 14262869 2
  [(p2, 2), (p109, 1), (p32713, 1)]
private def p14381041 := certified 14381041 23
  [(p2, 4), (p3, 1), (p5, 1), (p59921, 1)]
private def p14894801 := certified 14894801 3
  [(p2, 4), (p5, 2), (p23, 1), (p1619, 1)]
private def p16505677 := certified 16505677 7
  [(p2, 2), (p3, 2), (p11, 1), (p41681, 1)]
private def p16914253 := certified 16914253 2
  [(p2, 2), (p3, 1), (p17, 1), (p82913, 1)]
private def p17690521 := certified 17690521 11
  [(p2, 3), (p3, 1), (p5, 1), (p19, 1), (p7759, 1)]
private def p17699723 := certified 17699723 2
  [(p2, 1), (p8849861, 1)]
private def p17822183 := certified 17822183 5
  [(p2, 1), (p7, 2), (p29, 1), (p6271, 1)]
private def p17903987 := certified 17903987 2
  [(p2, 1), (p2309, 1), (p3877, 1)]
private def p19715909 := certified 19715909 2
  [(p2, 2), (p4928977, 1)]
private def p19853279 := certified 19853279 23
  [(p2, 1), (p23, 1), (p157, 1), (p2749, 1)]
private def p20299073 := certified 20299073 3
  [(p2, 6), (p29, 1), (p10937, 1)]
private def p20399531 := certified 20399531 2
  [(p2, 1), (p5, 1), (p331, 1), (p6163, 1)]
private def p20683937 := certified 20683937 5
  [(p2, 5), (p7, 1), (p13, 1), (p7103, 1)]
private def p21173623 := certified 21173623 3
  [(p2, 1), (p3, 1), (p691, 1), (p5107, 1)]
private def p22522693 := certified 22522693 2
  [(p2, 2), (p3, 1), (p1367, 1), (p1373, 1)]
private def p22759043 := certified 22759043 2
  [(p2, 1), (p11379521, 1)]
private def p23150021 := certified 23150021 2
  [(p2, 2), (p5, 1), (p97, 1), (p11933, 1)]
private def p23233597 := certified 23233597 2
  [(p2, 2), (p3, 1), (p1936133, 1)]
private def p24882173 := certified 24882173 3
  [(p2, 2), (p7, 1), (p19, 1), (p46771, 1)]
private def p25659107 := certified 25659107 2
  [(p2, 1), (p11, 1), (p1166323, 1)]
private def p27454391 := certified 27454391 17
  [(p2, 1), (p5, 1), (p233, 1), (p11783, 1)]
private def p28079899 := certified 28079899 11
  [(p2, 1), (p3, 1), (p7, 1), (p11, 1), (p60779, 1)]
private def p28762081 := certified 28762081 7
  [(p2, 5), (p3, 1), (p5, 1), (p59921, 1)]
private def p29115881 := certified 29115881 6
  [(p2, 3), (p5, 1), (p307, 1), (p2371, 1)]
private def p29291989 := certified 29291989 6
  [(p2, 2), (p3, 1), (p11, 1), (p221909, 1)]
private def p30760439 := certified 30760439 13
  [(p2, 1), (p173, 1), (p88903, 1)]
private def p31978103 := certified 31978103 5
  [(p2, 1), (p13, 1), (p19, 2), (p3407, 1)]
private def p33550327 := certified 33550327 3
  [(p2, 1), (p3, 2), (p683, 1), (p2729, 1)]
private def p33645553 := certified 33645553 5
  [(p2, 4), (p3, 1), (p700949, 1)]
private def p35399447 := certified 35399447 5
  [(p2, 1), (p17699723, 1)]
private def p35644363 := certified 35644363 14
  [(p2, 1), (p3, 1), (p13, 1), (p456979, 1)]
private def p36328447 := certified 36328447 5
  [(p2, 1), (p3, 3), (p7, 1), (p11, 1), (p8737, 1)]
private def p37428593 := certified 37428593 3
  [(p2, 4), (p2339287, 1)]
private def p37807261 := certified 37807261 6
  [(p2, 2), (p3, 1), (p5, 1), (p149, 1), (p4229, 1)]
private def p37842577 := certified 37842577 5
  [(p2, 4), (p3, 1), (p788387, 1)]
private def p38076421 := certified 38076421 2
  [(p2, 2), (p3, 1), (p5, 1), (p29, 1), (p79, 1), (p277, 1)]
private def p40799041 := certified 40799041 7
  [(p2, 6), (p3, 1), (p5, 1), (p42499, 1)]
private def p42798001 := certified 42798001 23
  [(p2, 4), (p3, 1), (p5, 3), (p7, 1), (p1019, 1)]
private def p46223699 := certified 46223699 2
  [(p2, 1), (p23, 1), (p71, 1), (p14153, 1)]
private def p46521983 := certified 46521983 5
  [(p2, 1), (p13, 2), (p137639, 1)]
private def p48327373 := certified 48327373 2
  [(p2, 2), (p3, 2), (p59, 1), (p61, 1), (p373, 1)]
private def p49676819 := certified 49676819 2
  [(p2, 1), (p31, 1), (p223, 1), (p3593, 1)]
private def p51318209 := certified 51318209 3
  [(p2, 6), (p607, 1), (p1321, 1)]
private def p55339663 := certified 55339663 3
  [(p2, 1), (p3, 1), (p7, 1), (p193, 1), (p6827, 1)]
private def p55395761 := certified 55395761 3
  [(p2, 4), (p5, 1), (p7, 1), (p31, 1), (p3191, 1)]
private def p56423819 := certified 56423819 2
  [(p2, 1), (p11, 1), (p2564719, 1)]
private def p57524111 := certified 57524111 21
  [(p2, 1), (p5, 1), (p7, 1), (p29, 1), (p43, 1), (p659, 1)]
private def p62460451 := certified 62460451 11
  [(p2, 1), (p3, 3), (p5, 2), (p13, 1), (p3559, 1)]
private def p66190303 := certified 66190303 3
  [(p2, 1), (p3, 2), (p3677239, 1)]
private def p71288717 := certified 71288717 2
  [(p2, 2), (p31, 1), (p257, 1), (p2237, 1)]
private def p78417893 := certified 78417893 2
  [(p2, 2), (p7, 1), (p2800639, 1)]
private def p80033531 := certified 80033531 2
  [(p2, 1), (p5, 1), (p263, 1), (p30431, 1)]
private def p81598067 := certified 81598067 2
  [(p2, 1), (p11, 1), (p23, 1), (p131, 1), (p1231, 1)]
private def p87338239 := certified 87338239 3
  [(p2, 1), (p3, 1), (p13, 1), (p359, 1), (p3119, 1)]
private def p95296073 := certified 95296073 3
  [(p2, 3), (p47, 1), (p253447, 1)]
private def p95504741 := certified 95504741 3
  [(p2, 2), (p5, 1), (p23, 1), (p207619, 1)]
private def p97642301 := certified 97642301 3
  [(p2, 2), (p5, 2), (p7, 2), (p19927, 1)]
private def p102636403 := certified 102636403 2
  [(p2, 1), (p3, 1), (p11, 1), (p89, 1), (p101, 1), (p173, 1)]
private def p102833749 := certified 102833749 2
  [(p2, 2), (p3, 2), (p17, 1), (p168029, 1)]
private def p104055811 := certified 104055811 2
  [(p2, 1), (p3, 1), (p5, 1), (p17, 1), (p373, 1), (p547, 1)]
private def p107700907 := certified 107700907 2
  [(p2, 1), (p3, 1), (p137, 1), (p131023, 1)]
private def p110948921 := certified 110948921 6
  [(p2, 3), (p5, 1), (p109, 1), (p25447, 1)]
private def p115048217 := certified 115048217 3
  [(p2, 3), (p137, 1), (p104971, 1)]
private def p117608983 := certified 117608983 5
  [(p2, 1), (p3, 1), (p23, 1), (p852239, 1)]
private def p126345829 := certified 126345829 14
  [(p2, 2), (p3, 1), (p7, 1), (p1504117, 1)]
private def p133928917 := certified 133928917 6
  [(p2, 2), (p3, 1), (p11, 1), (p61, 1), (p16633, 1)]
private def p139578643 := certified 139578643 3
  [(p2, 1), (p3, 2), (p7, 1), (p109, 1), (p10163, 1)]
private def p142467079 := certified 142467079 3
  [(p2, 1), (p3, 1), (p13, 1), (p1826501, 1)]
private def p142577423 := certified 142577423 5
  [(p2, 1), (p13, 1), (p43, 1), (p127529, 1)]
private def p143231897 := certified 143231897 3
  [(p2, 3), (p17903987, 1)]
private def p147456773 := certified 147456773 2
  [(p2, 2), (p23, 1), (p379, 1), (p4229, 1)]
private def p152428343 := certified 152428343 5
  [(p2, 1), (p11, 1), (p89, 1), (p77849, 1)]
private def p156835787 := certified 156835787 2
  [(p2, 1), (p78417893, 1)]
private def p160146449 := certified 160146449 3
  [(p2, 4), (p7, 1), (p11, 1), (p43, 1), (p3023, 1)]
private def p163196129 := certified 163196129 3
  [(p2, 5), (p5099879, 1)]
private def p166709071 := certified 166709071 3
  [(p2, 1), (p3, 3), (p5, 1), (p11, 1), (p56131, 1)]
private def p169652599 := certified 169652599 3
  [(p2, 1), (p3, 1), (p131, 1), (p215843, 1)]
private def p184527613 := certified 184527613 5
  [(p2, 2), (p3, 3), (p233, 1), (p7333, 1)]
private def p190302181 := certified 190302181 2
  [(p2, 2), (p3, 1), (p5, 1), (p31, 1), (p101, 1), (p1013, 1)]
private def p190895051 := certified 190895051 2
  [(p2, 1), (p5, 2), (p101, 1), (p103, 1), (p367, 1)]
private def p193333703 := certified 193333703 5
  [(p2, 1), (p19, 1), (p181, 1), (p28109, 1)]
private def p199396147 := certified 199396147 2
  [(p2, 1), (p3, 1), (p19, 1), (p1749089, 1)]
private def p205272803 := certified 205272803 2
  [(p2, 1), (p7, 1), (p3433, 1), (p4271, 1)]
private def p207683017 := certified 207683017 7
  [(p2, 3), (p3, 1), (p17, 1), (p509027, 1)]
private def p229708343 := certified 229708343 5
  [(p2, 1), (p139, 1), (p826289, 1)]
private def p230096423 := certified 230096423 5
  [(p2, 1), (p19, 1), (p6055169, 1)]
private def p231954781 := certified 231954781 2
  [(p2, 2), (p3, 1), (p5, 1), (p3865913, 1)]
private def p257166451 := certified 257166451 2
  [(p2, 1), (p3, 2), (p5, 2), (p23, 1), (p24847, 1)]
private def p273498761 := certified 273498761 6
  [(p2, 3), (p5, 1), (p1171, 1), (p5839, 1)]
private def p285154817 := certified 285154817 3
  [(p2, 9), (p556943, 1)]
private def p286481999 := certified 286481999 11
  [(p2, 1), (p11, 1), (p13021909, 1)]
private def p298586077 := certified 298586077 2
  [(p2, 2), (p3, 1), (p24882173, 1)]
private def p311169259 := certified 311169259 10
  [(p2, 1), (p3, 2), (p17, 1), (p31, 1), (p32803, 1)]
private def p316239659 := certified 316239659 2
  [(p2, 1), (p7, 1), (p53, 1), (p179, 1), (p2381, 1)]
private def p319995469 := certified 319995469 6
  [(p2, 2), (p3, 3), (p13, 1), (p59, 1), (p3863, 1)]
private def p326392249 := certified 326392249 11
  [(p2, 3), (p3, 1), (p7, 1), (p13, 1), (p17, 1), (p59, 1), (p149, 1)]
private def p351949601 := certified 351949601 3
  [(p2, 5), (p5, 2), (p163, 1), (p2699, 1)]
private def p365193743 := certified 365193743 5
  [(p2, 1), (p73, 1), (p2501327, 1)]
private def p369125269 := certified 369125269 2
  [(p2, 2), (p3, 1), (p30760439, 1)]
private def p397414553 := certified 397414553 3
  [(p2, 3), (p49676819, 1)]
private def p405981461 := certified 405981461 2
  [(p2, 2), (p5, 1), (p20299073, 1)]
private def p410545549 := certified 410545549 2
  [(p2, 2), (p3, 2), (p7, 1), (p1629149, 1)]
private def p412667641 := certified 412667641 37
  [(p2, 3), (p3, 2), (p5, 1), (p7, 1), (p11, 1), (p14887, 1)]
private def p433601009 := certified 433601009 3
  [(p2, 4), (p179, 1), (p151397, 1)]
private def p460192829 := certified 460192829 2
  [(p2, 2), (p37, 1), (p3109411, 1)]
private def p501715673 := certified 501715673 3
  [(p2, 3), (p19, 1), (p631, 1), (p5231, 1)]
private def p558314573 := certified 558314573 2
  [(p2, 2), (p139578643, 1)]
private def p570309617 := certified 570309617 3
  [(p2, 4), (p163, 1), (p218677, 1)]
private def p572963999 := certified 572963999 11
  [(p2, 1), (p286481999, 1)]
private def p580026197 := certified 580026197 2
  [(p2, 2), (p17, 1), (p311, 1), (p27427, 1)]
private def p581029433 := certified 581029433 3
  [(p2, 3), (p2237, 1), (p32467, 1)]
private def p613590407 := certified 613590407 5
  [(p2, 1), (p11, 1), (p13, 1), (p2145421, 1)]
private def p630688787 := certified 630688787 2
  [(p2, 1), (p7, 1), (p13, 1), (p1399, 1), (p2477, 1)]
private def p642589399 := certified 642589399 3
  [(p2, 1), (p3, 2), (p11, 1), (p3245401, 1)]
private def p652784471 := certified 652784471 11
  [(p2, 1), (p5, 1), (p13, 2), (p386263, 1)]
private def p707136929 := certified 707136929 3
  [(p2, 5), (p29, 1), (p762001, 1)]
private def p714968399 := certified 714968399 13
  [(p2, 1), (p14347, 1), (p24917, 1)]
private def p773670461 := certified 773670461 2
  [(p2, 2), (p5, 1), (p643, 1), (p60161, 1)]
private def p802403633 := certified 802403633 3
  [(p2, 4), (p79, 1), (p139, 1), (p4567, 1)]
private def p803573503 := certified 803573503 3
  [(p2, 1), (p3, 1), (p133928917, 1)]
private def p821091083 := certified 821091083 2
  [(p2, 1), (p7, 1), (p59, 1), (p79, 1), (p12583, 1)]
private def p826204747 := certified 826204747 2
  [(p2, 1), (p3, 1), (p31, 1), (p37, 1), (p271, 1), (p443, 1)]
private def p851558153 := certified 851558153 3
  [(p2, 3), (p17, 2), (p439, 1), (p839, 1)]
private def p874560619 := certified 874560619 2
  [(p2, 1), (p3, 3), (p197, 1), (p229, 1), (p359, 1)]
private def p918807509 := certified 918807509 2
  [(p2, 2), (p1009, 1), (p227653, 1)]
private def p920385611 := certified 920385611 2
  [(p2, 1), (p5, 1), (p17, 1), (p5414033, 1)]
private def p920385623 := certified 920385623 10
  [(p2, 1), (p13, 1), (p35399447, 1)]
private def p928404553 := certified 928404553 5
  [(p2, 3), (p3, 1), (p643, 1), (p60161, 1)]
private def p1096487687 := certified 1096487687 5
  [(p2, 1), (p7, 1), (p157, 1), (p498857, 1)]
private def p1140619231 := certified 1140619231 6
  [(p2, 1), (p3, 2), (p5, 1), (p229, 1), (p55343, 1)]
private def p1305568919 := certified 1305568919 7
  [(p2, 1), (p23, 1), (p83, 1), (p341951, 1)]
private def p1363396499 := certified 1363396499 2
  [(p2, 1), (p17, 1), (p37, 1), (p97, 1), (p11173, 1)]
private def p1429936799 := certified 1429936799 7
  [(p2, 1), (p714968399, 1)]
private def p1642182151 := certified 1642182151 3
  [(p2, 1), (p3, 1), (p5, 2), (p7, 1), (p17, 1), (p197, 1), (p467, 1)]
private def p1747824049 := certified 1747824049 7
  [(p2, 4), (p3, 3), (p223, 1), (p18143, 1)]
private def p1840771223 := certified 1840771223 5
  [(p2, 1), (p920385611, 1)]
private def p2003903749 := certified 2003903749 6
  [(p2, 2), (p3, 2), (p7, 1), (p11, 2), (p65719, 1)]
private def p2047772231 := certified 2047772231 13
  [(p2, 1), (p5, 1), (p7, 2), (p17, 1), (p43, 1), (p5717, 1)]
private def p2103738529 := certified 2103738529 11
  [(p2, 5), (p3, 1), (p73, 1), (p300191, 1)]
private def p2281238461 := certified 2281238461 6
  [(p2, 2), (p3, 2), (p5, 1), (p229, 1), (p55343, 1)]
private def p2411951917 := certified 2411951917 2
  [(p2, 2), (p3, 1), (p11, 1), (p269, 1), (p67927, 1)]
private def p2549126467 := certified 2549126467 5
  [(p2, 1), (p3, 2), (p31, 1), (p4568327, 1)]
private def p2611137817 := certified 2611137817 10
  [(p2, 3), (p3, 3), (p7, 1), (p1726943, 1)]
private def p3141582869 := certified 3141582869 2
  [(p2, 2), (p83, 1), (p9462599, 1)]
private def p3147412549 := certified 3147412549 10
  [(p2, 2), (p3, 1), (p7, 1), (p19, 1), (p37, 1), (p53299, 1)]
private def p3284364271 := certified 3284364271 3
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p1733, 1), (p5743, 1)]
private def p3312923111 := certified 3312923111 7
  [(p2, 1), (p5, 1), (p7, 1), (p17, 1), (p109, 1), (p25541, 1)]
private def p3411672067 := certified 3411672067 3
  [(p2, 1), (p3, 2), (p11, 1), (p89, 1), (p193603, 1)]
private def p3569833261 := certified 3569833261 2
  [(p2, 2), (p3, 2), (p5, 1), (p7, 2), (p37, 1), (p10939, 1)]
private def p3661220977 := certified 3661220977 5
  [(p2, 4), (p3, 1), (p7, 1), (p61, 1), (p73, 1), (p2447, 1)]
private def p3681542443 := certified 3681542443 2
  [(p2, 1), (p3, 1), (p613590407, 1)]
private def p4396404217 := certified 4396404217 5
  [(p2, 3), (p3, 1), (p113, 1), (p1621093, 1)]
private def p4562476909 := certified 4562476909 17
  [(p2, 2), (p3, 1), (p11, 1), (p131, 1), (p263849, 1)]
private def p4897961111 := certified 4897961111 19
  [(p2, 1), (p5, 1), (p7, 3), (p59, 1), (p24203, 1)]
private def p4908723233 := certified 4908723233 3
  [(p2, 5), (p7, 1), (p73, 1), (p300191, 1)]
private def p4949810527 := certified 4949810527 3
  [(p2, 1), (p3, 1), (p41, 1), (p233, 1), (p86357, 1)]
private def p5211514201 := certified 5211514201 7
  [(p2, 3), (p3, 1), (p5, 2), (p8685857, 1)]
private def p5222275627 := certified 5222275627 2
  [(p2, 1), (p3, 1), (p23, 1), (p37842577, 1)]
private def p5258223043 := certified 5258223043 2
  [(p2, 1), (p3, 1), (p47, 1), (p3727, 1), (p5003, 1)]
private def p5952687833 := certified 5952687833 3
  [(p2, 3), (p7, 1), (p13, 1), (p8176769, 1)]
private def p6120148609 := certified 6120148609 17
  [(p2, 7), (p3, 2), (p7, 2), (p108421, 1)]
private def p6262291433 := certified 6262291433 3
  [(p2, 3), (p11003, 1), (p71143, 1)]
private def p6278873539 := certified 6278873539 3
  [(p2, 1), (p3, 1), (p7, 1), (p47, 1), (p3180787, 1)]
private def p6568728541 := certified 6568728541 6
  [(p2, 2), (p3, 1), (p5, 1), (p11, 1), (p1733, 1), (p5743, 1)]
private def p7136423687 := certified 7136423687 5
  [(p2, 1), (p7, 1), (p15683, 1), (p32503, 1)]
private def p7363084853 := certified 7363084853 2
  [(p2, 2), (p23, 1), (p80033531, 1)]
private def p7363084867 := certified 7363084867 2
  [(p2, 1), (p3, 1), (p14321, 1), (p85691, 1)]
private def p7735792439 := certified 7735792439 7
  [(p2, 1), (p11, 1), (p17, 1), (p20683937, 1)]
private def p8676398603 := certified 8676398603 2
  [(p2, 1), (p19, 1), (p53, 1), (p4308043, 1)]
private def p8941121837 := certified 8941121837 2
  [(p2, 2), (p53, 1), (p113, 1), (p373231, 1)]
private def p8980033963 := certified 8980033963 2
  [(p2, 1), (p3, 1), (p89, 1), (p821, 1), (p20483, 1)]
private def p9124953811 := certified 9124953811 3
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p127, 1), (p342143, 1)]
private def p9151905673 := certified 9151905673 15
  [(p2, 3), (p3, 2), (p7, 1), (p13, 2), (p139, 1), (p773, 1)]
private def p9266329649 := certified 9266329649 3
  [(p2, 4), (p79, 1), (p251, 1), (p29207, 1)]
private def p9716235677 := certified 9716235677 2
  [(p2, 2), (p7, 2), (p173, 1), (p286547, 1)]
private def p9985402891 := certified 9985402891 3
  [(p2, 1), (p3, 2), (p5, 1), (p110948921, 1)]
private def p10444551233 := certified 10444551233 3
  [(p2, 6), (p41, 1), (p269, 1), (p14797, 1)]
private def p12642713101 := certified 12642713101 2
  [(p2, 2), (p3, 2), (p5, 2), (p14047459, 1)]
private def p12857176049 := certified 12857176049 3
  [(p2, 4), (p803573503, 1)]
private def p12910470043 := certified 12910470043 2
  [(p2, 1), (p3, 1), (p73, 1), (p1151, 1), (p25609, 1)]
private def p13042166779 := certified 13042166779 2
  [(p2, 1), (p3, 3), (p37, 1), (p757, 1), (p8623, 1)]
private def p13137457079 := certified 13137457079 13
  [(p2, 1), (p23, 1), (p31, 1), (p2909, 1), (p3167, 1)]
private def p14726169707 := certified 14726169707 2
  [(p2, 1), (p7363084853, 1)]
private def p16059097349 := certified 16059097349 2
  [(p2, 2), (p7, 1), (p19993, 1), (p28687, 1)]
private def p16364638163 := certified 16364638163 2
  [(p2, 1), (p131, 1), (p62460451, 1)]
private def p17516609423 := certified 17516609423 5
  [(p2, 1), (p13, 1), (p23, 1), (p29291989, 1)]
private def p18249907619 := certified 18249907619 2
  [(p2, 1), (p41, 2), (p5428289, 1)]
private def p18534354857 := certified 18534354857 3
  [(p2, 3), (p17, 1), (p73, 1), (p1866877, 1)]
private def p18614699447 := certified 18614699447 5
  [(p2, 1), (p7, 1), (p97, 1), (p13707437, 1)]
private def p19440398893 := certified 19440398893 2
  [(p2, 2), (p3, 1), (p17, 1), (p95296073, 1)]
private def p20342269517 := certified 20342269517 2
  [(p2, 2), (p19, 1), (p37, 1), (p7234093, 1)]
private def p20742225269 := certified 20742225269 2
  [(p2, 2), (p1049, 1), (p4943333, 1)]
private def p20886773521 := certified 20886773521 7
  [(p2, 4), (p3, 1), (p5, 1), (p613, 1), (p141971, 1)]
private def p20889102457 := certified 20889102457 5
  [(p2, 3), (p3, 2), (p59, 1), (p157, 1), (p31321, 1)]
private def p21552081511 := certified 21552081511 3
  [(p2, 1), (p3, 1), (p5, 1), (p179, 1), (p4013423, 1)]
private def p21831137131 := certified 21831137131 2
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p31, 1), (p239, 1), (p8929, 1)]
private def p22948423669 := certified 22948423669 2
  [(p2, 2), (p3, 2), (p19, 1), (p33550327, 1)]
private def p25725556639 := certified 25725556639 3
  [(p2, 1), (p3, 3), (p2357, 1), (p202121, 1)]
private def p26274914143 := certified 26274914143 5
  [(p2, 1), (p3, 1), (p19, 1), (p13613, 1), (p16931, 1)]
private def p27852136591 := certified 27852136591 6
  [(p2, 1), (p3, 1), (p5, 1), (p928404553, 1)]
private def p29452339409 := certified 29452339409 3
  [(p2, 4), (p23, 1), (p80033531, 1)]
private def p33953080793 := certified 33953080793 3
  [(p2, 3), (p23, 1), (p184527613, 1)]
private def p36499815229 := certified 36499815229 2
  [(p2, 2), (p3, 1), (p12197, 1), (p249377, 1)]
private def p41778204911 := certified 41778204911 14
  [(p2, 1), (p5, 1), (p13, 1), (p19, 1), (p16914253, 1)]
private def p44332519999 := certified 44332519999 11
  [(p2, 1), (p3, 1), (p13, 1), (p17, 1), (p4639, 1), (p7207, 1)]
private def p49101976549 := certified 49101976549 2
  [(p2, 2), (p3, 3), (p17021, 1), (p26711, 1)]
private def p52171807073 := certified 52171807073 3
  [(p2, 5), (p7, 1), (p11, 1), (p21173623, 1)]
private def p52549828271 := certified 52549828271 13
  [(p2, 1), (p5, 1), (p433, 1), (p12136219, 1)]
private def p57678720331 := certified 57678720331 3
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p11, 1), (p461, 1), (p54163, 1)]
private def p58904678813 := certified 58904678813 2
  [(p2, 2), (p7, 1), (p2103738529, 1)]
private def p61412774077 := certified 61412774077 2
  [(p2, 2), (p3, 4), (p23, 1), (p8241113, 1)]
private def p63816323303 := certified 63816323303 5
  [(p2, 1), (p19, 1), (p241, 1), (p2371, 1), (p2939, 1)]
private def p65918537521 := certified 65918537521 23
  [(p2, 4), (p3, 1), (p5, 1), (p11, 1), (p461, 1), (p54163, 1)]
private def p72999630437 := certified 72999630437 2
  [(p2, 2), (p17, 1), (p409, 1), (p2624753, 1)]
private def p78386473141 := certified 78386473141 2
  [(p2, 2), (p3, 1), (p5, 1), (p5059, 1), (p258241, 1)]
private def p83556409789 := certified 83556409789 2
  [(p2, 2), (p3, 3), (p773670461, 1)]
private def p84214334251 := certified 84214334251 2
  [(p2, 1), (p3, 2), (p5, 3), (p37428593, 1)]
private def p93308929451 := certified 93308929451 2
  [(p2, 1), (p5, 2), (p11, 1), (p169652599, 1)]
private def p105099656539 := certified 105099656539 11
  [(p2, 1), (p3, 1), (p17516609423, 1)]
private def p111237532067 := certified 111237532067 2
  [(p2, 1), (p31, 1), (p307, 1), (p5844149, 1)]
private def p117809357593 := certified 117809357593 10
  [(p2, 3), (p3, 1), (p4908723233, 1)]
private def p132362322353 := certified 132362322353 3
  [(p2, 4), (p13, 2), (p1447, 1), (p33829, 1)]
private def p134643269399 := certified 134643269399 7
  [(p2, 1), (p11, 1), (p6120148609, 1)]
private def p145999260863 := certified 145999260863 5
  [(p2, 1), (p7, 1), (p13, 1), (p41, 1), (p251, 1), (p77951, 1)]
private def p146076753677 := certified 146076753677 3
  [(p2, 2), (p7, 1), (p647, 1), (p8063411, 1)]
private def p147112582003 := certified 147112582003 2
  [(p2, 1), (p3, 1), (p977, 1), (p2609, 1), (p9619, 1)]
private def p147621074399 := certified 147621074399 7
  [(p2, 1), (p7, 1), (p1123, 1), (p9389459, 1)]
private def p150443515067 := certified 150443515067 2
  [(p2, 1), (p13, 2), (p41, 1), (p67, 1), (p311, 1), (p521, 1)]
private def p160048798891 := certified 160048798891 3
  [(p2, 1), (p3, 1), (p5, 1), (p23, 1), (p231954781, 1)]
private def p167112819547 := certified 167112819547 2
  [(p2, 1), (p3, 1), (p27852136591, 1)]
private def p171724956817 := certified 171724956817 10
  [(p2, 4), (p3, 1), (p7, 1), (p17, 1), (p31, 1), (p139, 1), (p6977, 1)]
private def p175331482787 := certified 175331482787 2
  [(p2, 1), (p139, 1), (p630688787, 1)]
private def p180510049789 := certified 180510049789 10
  [(p2, 2), (p3, 1), (p53, 1), (p16823, 1), (p16871, 1)]
private def p182783003279 := certified 182783003279 7
  [(p2, 1), (p29, 1), (p317, 1), (p643, 1), (p15461, 1)]
private def p184838210857 := certified 184838210857 10
  [(p2, 3), (p3, 2), (p13, 2), (p877, 1), (p17321, 1)]
private def p198059637959 := certified 198059637959 7
  [(p2, 1), (p7, 1), (p13, 1), (p269, 1), (p4045501, 1)]
private def p210199313069 := certified 210199313069 2
  [(p2, 2), (p26203, 1), (p2005489, 1)]
private def p213904408999 := certified 213904408999 6
  [(p2, 1), (p3, 1), (p7, 2), (p17, 1), (p42798001, 1)]
private def p233775310381 := certified 233775310381 6
  [(p2, 2), (p3, 1), (p5, 1), (p10613, 1), (p367121, 1)]
private def p235618715173 := certified 235618715173 2
  [(p2, 2), (p3, 1), (p23, 1), (p43, 1), (p19853279, 1)]
private def p235618715179 := certified 235618715179 2
  [(p2, 1), (p3, 2), (p7, 1), (p11, 1), (p29, 1), (p79, 1), (p74203, 1)]
private def p290866261999 := certified 290866261999 3
  [(p2, 1), (p3, 1), (p13, 2), (p577, 1), (p497141, 1)]
private def p291998521691 := certified 291998521691 6
  [(p2, 1), (p5, 1), (p1283, 1), (p22759043, 1)]
private def p299167005593 := certified 299167005593 5
  [(p2, 3), (p7, 1), (p13, 2), (p1777, 1), (p17789, 1)]
private def p314158286887 := certified 314158286887 3
  [(p2, 1), (p3, 1), (p52051, 1), (p1005931, 1)]
private def p334225639093 := certified 334225639093 6
  [(p2, 2), (p3, 1), (p27852136591, 1)]
private def p396119275919 := certified 396119275919 11
  [(p2, 1), (p198059637959, 1)]
private def p420398626129 := certified 420398626129 7
  [(p2, 4), (p3, 1), (p13, 1), (p23, 1), (p29291989, 1)]
private def p445634185417 := certified 445634185417 5
  [(p2, 3), (p3, 1), (p7, 1), (p22447, 1), (p118171, 1)]
private def p450325071577 := certified 450325071577 7
  [(p2, 3), (p3, 2), (p29, 1), (p83, 1), (p227, 1), (p11447, 1)]
private def p452668972751 := certified 452668972751 7
  [(p2, 1), (p5, 3), (p313, 1), (p499, 1), (p11593, 1)]
private def p471237430351 := certified 471237430351 3
  [(p2, 1), (p3, 1), (p5, 2), (p3141582869, 1)]
private def p490979451881 := certified 490979451881 3
  [(p2, 3), (p5, 1), (p12073, 1), (p1016689, 1)]
private def p583997043373 := certified 583997043373 2
  [(p2, 2), (p3, 1), (p97, 1), (p501715673, 1)]
private def p668451278147 := certified 668451278147 2
  [(p2, 1), (p29, 2), (p397414553, 1)]
private def p840797252159 := certified 840797252159 7
  [(p2, 1), (p2251, 1), (p9829, 1), (p19001, 1)]
private def p930019169561 := certified 930019169561 3
  [(p2, 3), (p5, 1), (p13, 1), (p281, 1), (p6364763, 1)]
private def p942474860693 := certified 942474860693 2
  [(p2, 2), (p235618715173, 1)]
private def p1032837603439 := certified 1032837603439 6
  [(p2, 1), (p3, 1), (p397, 1), (p433601009, 1)]
private def p1113142165297 := certified 1113142165297 10
  [(p2, 4), (p3, 1), (p7, 1), (p3312923111, 1)]
private def p1167994086703 := certified 1167994086703 3
  [(p2, 1), (p3, 1), (p107, 1), (p2543, 1), (p715417, 1)]
private def p1167994086739 := certified 1167994086739 2
  [(p2, 1), (p3, 1), (p17, 1), (p173, 1), (p66190303, 1)]
private def p1188357827753 := certified 1188357827753 3
  [(p2, 3), (p3929, 1), (p37807261, 1)]
private def p1215473521121 := certified 1215473521121 3
  [(p2, 5), (p5, 1), (p2593, 1), (p2929699, 1)]
private def p1336902556279 := certified 1336902556279 3
  [(p2, 1), (p3, 1), (p139, 1), (p3539, 1), (p452953, 1)]
private def p1340408690711 := certified 1340408690711 17
  [(p2, 1), (p5, 1), (p131, 1), (p1889, 1), (p541669, 1)]
private def p1418412497813 := certified 1418412497813 2
  [(p2, 2), (p971, 1), (p365193743, 1)]
private def p1681594504267 := certified 1681594504267 3
  [(p2, 1), (p3, 1), (p447701, 1), (p626011, 1)]
private def p1782536741651 := certified 1782536741651 6
  [(p2, 1), (p5, 2), (p7, 2), (p17, 1), (p42798001, 1)]
private def p1782536741669 := certified 1782536741669 2
  [(p2, 2), (p445634185417, 1)]
private def p1826036874173 := certified 1826036874173 2
  [(p2, 2), (p7, 1), (p25219, 1), (p2585971, 1)]
private def p1884949721323 := certified 1884949721323 2
  [(p2, 1), (p3, 1), (p314158286887, 1)]
private def p1884949721339 := certified 1884949721339 2
  [(p2, 1), (p97, 1), (p9716235677, 1)]
private def p2076433931917 := certified 2076433931917 2
  [(p2, 2), (p3, 2), (p57678720331, 1)]
private def p2088948608899 := certified 2088948608899 10
  [(p2, 1), (p3, 1), (p195791, 1), (p1778213, 1)]
private def p2139044089991 := certified 2139044089991 7
  [(p2, 1), (p5, 1), (p213904408999, 1)]
private def p2335988173433 := certified 2335988173433 3
  [(p2, 3), (p523, 1), (p558314573, 1)]
private def p2376715655507 := certified 2376715655507 2
  [(p2, 1), (p1188357827753, 1)]
private def p2516522458799 := certified 2516522458799 13
  [(p2, 1), (p541, 1), (p3709, 1), (p627071, 1)]
private def p2601332229949 := certified 2601332229949 2
  [(p2, 2), (p3, 1), (p353, 1), (p1481, 1), (p414653, 1)]
private def p2673805112521 := certified 2673805112521 19
  [(p2, 3), (p3, 1), (p5, 1), (p97, 1), (p229708343, 1)]
private def p2680817381423 := certified 2680817381423 5
  [(p2, 1), (p1340408690711, 1)]
private def p2989501340879 := certified 2989501340879 7
  [(p2, 1), (p13, 1), (p167, 1), (p503, 1), (p1368803, 1)]
private def p3197930333641 := certified 3197930333641 11
  [(p2, 3), (p3, 1), (p5, 1), (p7, 2), (p821, 1), (p662443, 1)]
private def p3363189008519 := certified 3363189008519 7
  [(p2, 1), (p23, 1), (p383, 1), (p190895051, 1)]
private def p3628173899671 := certified 3628173899671 6
  [(p2, 1), (p3, 1), (p5, 1), (p23, 1), (p5258223043, 1)]
private def p3769899442667 := certified 3769899442667 2
  [(p2, 1), (p7, 1), (p43, 1), (p6262291433, 1)]
private def p3939160233923 := certified 3939160233923 2
  [(p2, 1), (p19, 2), (p37, 1), (p147456773, 1)]
private def p3986001787837 := certified 3986001787837 2
  [(p2, 2), (p3, 1), (p101, 1), (p439, 1), (p1597, 1), (p4691, 1)]
private def p4666538678441 := certified 4666538678441 3
  [(p2, 3), (p5, 1), (p137, 1), (p851558153, 1)]
private def p4671976346861 := certified 4671976346861 2
  [(p2, 2), (p5, 1), (p19, 1), (p39041, 1), (p314917, 1)]
private def p4850571189701 := certified 4850571189701 2
  [(p2, 2), (p5, 2), (p16217, 1), (p2991041, 1)]
private def p5249856013247 := certified 5249856013247 5
  [(p2, 1), (p13, 1), (p37, 1), (p59, 1), (p211, 1), (p283, 1), (p1549, 1)]
private def p5347610225021 := certified 5347610225021 10
  [(p2, 2), (p5, 1), (p7, 1), (p239, 1), (p251, 1), (p599, 1), (p1063, 1)]
private def p6186501649441 := certified 6186501649441 34
  [(p2, 5), (p3, 3), (p5, 1), (p7, 1), (p59, 1), (p97, 1), (p35747, 1)]
private def p6391352697427 := certified 6391352697427 3
  [(p2, 1), (p3, 2), (p17, 1), (p20886773521, 1)]
private def p6726378016999 := certified 6726378016999 3
  [(p2, 1), (p3, 2), (p307, 1), (p409, 1), (p2976097, 1)]
private def p7454341005823 := certified 7454341005823 3
  [(p2, 1), (p3, 2), (p491, 1), (p1069, 1), (p789001, 1)]
private def p7539798885293 := certified 7539798885293 2
  [(p2, 2), (p1884949721323, 1)]
private def p9343952693639 := certified 9343952693639 7
  [(p2, 1), (p15647, 1), (p298586077, 1)]
private def p9783822570143 := certified 9783822570143 5
  [(p2, 1), (p31, 1), (p499, 1), (p316239659, 1)]
private def p10695220450027 := certified 10695220450027 2
  [(p2, 1), (p3, 1), (p7, 1), (p181, 1), (p751, 1), (p997, 1), (p1879, 1)]
private def p12126427974253 := certified 12126427974253 2
  [(p2, 2), (p3, 2), (p3527, 1), (p95504741, 1)]
private def p13452756033971 := certified 13452756033971 2
  [(p2, 1), (p5, 1), (p11, 1), (p311, 1), (p541, 1), (p659, 1), (p1103, 1)]
private def p13775622178751 := certified 13775622178751 11
  [(p2, 1), (p5, 4), (p19, 1), (p580026197, 1)]
private def p14260293933209 := certified 14260293933209 3
  [(p2, 3), (p1782536741651, 1)]
private def p15079597770577 := certified 15079597770577 5
  [(p2, 4), (p3, 1), (p314158286887, 1)]
private def p18687905387257 := certified 18687905387257 11
  [(p2, 3), (p3, 1), (p7, 1), (p111237532067, 1)]
private def p19567645140287 := certified 19567645140287 5
  [(p2, 1), (p9783822570143, 1)]
private def p21390440900033 := certified 21390440900033 3
  [(p2, 6), (p2087, 1), (p160146449, 1)]
private def p21796870536011 := certified 21796870536011 2
  [(p2, 1), (p5, 1), (p107, 1), (p1277, 1), (p3331, 1), (p4789, 1)]
private def p26090193520367 := certified 26090193520367 5
  [(p2, 1), (p1459, 1), (p8941121837, 1)]
private def p26905512067913 := certified 26905512067913 3
  [(p2, 3), (p173, 1), (p19440398893, 1)]
private def p30159195541127 := certified 30159195541127 5
  [(p2, 1), (p727, 1), (p20742225269, 1)]
private def p30749156649023 := certified 30749156649023 7
  [(p2, 1), (p7, 1), (p19, 1), (p29, 1), (p1523, 1), (p2617301, 1)]
private def p35744231752297 := certified 35744231752297 5
  [(p2, 3), (p3, 1), (p19, 1), (p78386473141, 1)]
private def p37375810774451 := certified 37375810774451 2
  [(p2, 1), (p5, 2), (p89, 1), (p97, 1), (p317, 1), (p273149, 1)]
private def p37375810774507 := certified 37375810774507 5
  [(p2, 1), (p3, 2), (p2076433931917, 1)]
private def p42780881799233 := certified 42780881799233 3
  [(p2, 6), (p605257, 1), (p1104409, 1)]
private def p42780881799841 := certified 42780881799841 14
  [(p2, 5), (p3, 1), (p5, 1), (p461, 1), (p193333703, 1)]
private def p42780881799907 := certified 42780881799907 2
  [(p2, 1), (p3, 1), (p17, 1), (p61, 1), (p857, 1), (p8023039, 1)]
private def p42780881800057 := certified 42780881800057 5
  [(p2, 3), (p3, 1), (p1782536741669, 1)]
private def p43048819308601 := certified 43048819308601 19
  [(p2, 3), (p3, 2), (p5, 2), (p7, 1), (p31, 1), (p79, 1), (p151, 1), (p9239, 1)]
private def p48254712865631 := certified 48254712865631 17
  [(p2, 1), (p5, 1), (p19, 1), (p6991, 1), (p36328447, 1)]
private def p53811024135823 := certified 53811024135823 5
  [(p2, 1), (p3, 2), (p2989501340879, 1)]
private def p60318391082071 := certified 60318391082071 11
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p182783003279, 1)]
private def p74751621548887 := certified 74751621548887 6
  [(p2, 1), (p3, 2), (p17, 1), (p19, 1), (p12857176049, 1)]
private def p74751621548993 := certified 74751621548993 3
  [(p2, 6), (p1167994086703, 1)]
private def p85561763600057 := certified 85561763600057 3
  [(p2, 3), (p61, 1), (p175331482787, 1)]
private def p107622048271613 := certified 107622048271613 2
  [(p2, 2), (p7, 1), (p443, 1), (p8676398603, 1)]
private def p120636782164109 := certified 120636782164109 2
  [(p2, 2), (p7, 1), (p23, 1), (p31, 1), (p41, 1), (p43, 1), (p67, 1), (p51157, 1)]
private def p149503243097941 := certified 149503243097941 2
  [(p2, 2), (p3, 1), (p5, 1), (p193, 1), (p12910470043, 1)]
private def p171123527200081 := certified 171123527200081 37
  [(p2, 4), (p3, 1), (p5, 1), (p7, 1), (p13, 1), (p47, 1), (p166709071, 1)]
private def p172195277234389 := certified 172195277234389 2
  [(p2, 2), (p3, 1), (p17, 1), (p89, 1), (p131, 1), (p4013, 1), (p18041, 1)]
private def p215244096543199 := certified 215244096543199 6
  [(p2, 1), (p3, 3), (p3986001787837, 1)]
private def p241273564328201 := certified 241273564328201 3
  [(p2, 3), (p5, 2), (p4691, 1), (p257166451, 1)]
private def p299006486195789 := certified 299006486195789 2
  [(p2, 2), (p7, 1), (p73, 2), (p2003903749, 1)]
private def p321698085770557 := certified 321698085770557 2
  [(p2, 2), (p3, 3), (p11, 1), (p23, 1), (p29, 1), (p405981461, 1)]
private def p321698085770603 := certified 321698085770603 2
  [(p2, 1), (p23, 1), (p4327, 1), (p17053, 1), (p94777, 1)]
private def p342247054400129 := certified 342247054400129 3
  [(p2, 7), (p127, 1), (p15583, 1), (p1351061, 1)]
private def p430488193086323 := certified 430488193086323 2
  [(p2, 1), (p7, 1), (p30749156649023, 1)]
private def p482547128656213 := certified 482547128656213 2
  [(p2, 2), (p3, 3), (p96661, 1), (p46223699, 1)]
private def p482547128656399 := certified 482547128656399 6
  [(p2, 1), (p3, 1), (p13, 1), (p6186501649441, 1)]
private def p573984257447959 := certified 573984257447959 3
  [(p2, 1), (p3, 1), (p7, 1), (p23, 1), (p37, 1), (p16059097349, 1)]
private def p573984257448269 := certified 573984257448269 2
  [(p2, 2), (p317, 1), (p452668972751, 1)]
private def p598012972391189 := certified 598012972391189 2
  [(p2, 2), (p829, 1), (p21701, 1), (p8310293, 1)]
private def p598012972391339 := certified 598012972391339 2
  [(p2, 1), (p7, 1), (p373, 1), (p232103, 1), (p493393, 1)]
private def p598012972391533 := certified 598012972391533 7
  [(p2, 2), (p3, 1), (p41, 1), (p1215473521121, 1)]
private def p684494108799953 := certified 684494108799953 3
  [(p2, 4), (p11, 1), (p557, 1), (p593, 1), (p11774627, 1)]
private def p860976386172547 := certified 860976386172547 3
  [(p2, 1), (p3, 1), (p7, 1), (p3201047, 1), (p6403979, 1)]
private def p860976386172629 := certified 860976386172629 2
  [(p2, 2), (p11, 1), (p19567645140287, 1)]
private def p965094257312621 := certified 965094257312621 2
  [(p2, 2), (p5, 1), (p48254712865631, 1)]
private def p965094257312753 := certified 965094257312753 3
  [(p2, 4), (p7, 2), (p19, 1), (p157, 1), (p412667641, 1)]
private def p1196025944783051 := certified 1196025944783051 2
  [(p2, 1), (p5, 2), (p19, 1), (p1433, 1), (p16139, 1), (p54437, 1)]
private def p1368988217599777 := certified 1368988217599777 5
  [(p2, 5), (p3, 1), (p79, 1), (p180510049789, 1)]
private def p1721952772345193 := certified 1721952772345193 3
  [(p2, 3), (p61, 1), (p6073, 1), (p581029433, 1)]
private def p1930188514625467 := certified 1930188514625467 3
  [(p2, 1), (p3, 1), (p19, 1), (p3043783, 1), (p5562643, 1)]
private def p2392051889566021 := certified 2392051889566021 6
  [(p2, 2), (p3, 1), (p5, 1), (p11, 1), (p223, 1), (p587, 1), (p1223, 1), (p22639, 1)]
private def p2737976435197889 := certified 2737976435197889 3
  [(p2, 6), (p19, 1), (p23, 1), (p61, 1), (p1511, 1), (p1062121, 1)]
private def p3443905544690279 := certified 3443905544690279 7
  [(p2, 1), (p23, 1), (p41, 1), (p1826036874173, 1)]
private def p3860377029250921 := certified 3860377029250921 23
  [(p2, 3), (p3, 2), (p5, 1), (p67, 1), (p160048798891, 1)]
private def p4784103779132017 := certified 4784103779132017 5
  [(p2, 4), (p3, 2), (p2329331, 1), (p14262869, 1)]
private def p5475952870394113 := certified 5475952870394113 11
  [(p2, 8), (p3, 3), (p2251, 1), (p351949601, 1)]
private def p6887811089380477 := certified 6887811089380477 2
  [(p2, 2), (p3, 1), (p3271, 1), (p3631, 1), (p48327373, 1)]
private def p7720754058501833 := certified 7720754058501833 3
  [(p2, 3), (p389, 1), (p412619, 1), (p6012719, 1)]
private def p9568207558263649 := certified 9568207558263649 43
  [(p2, 5), (p3, 1), (p7, 1), (p149, 1), (p10861, 1), (p8798431, 1)]
private def p10951905740778241 := certified 10951905740778241 17
  [(p2, 8), (p3, 1), (p5, 1), (p7, 1), (p43, 1), (p53, 1), (p337, 1), (p530501, 1)]
private def p13775622178760921 := certified 13775622178760921 3
  [(p2, 3), (p5, 1), (p2341, 1), (p147112582003, 1)]
private def p15441508117003601 := certified 15441508117003601 3
  [(p2, 4), (p5, 2), (p383, 1), (p29009, 1), (p3474547, 1)]
private def p19136415116527201 := certified 19136415116527201 14
  [(p2, 5), (p3, 2), (p5, 2), (p199, 1), (p593, 1), (p22522693, 1)]
private def p21903811481556481 := certified 21903811481556481 19
  [(p2, 9), (p3, 1), (p5, 1), (p7, 1), (p43, 1), (p53, 1), (p337, 1), (p530501, 1)]
private def p27551244357521809 := certified 27551244357521809 23
  [(p2, 4), (p3, 1), (p7, 1), (p11, 1), (p7454341005823, 1)]
private def p30883016234007169 := certified 30883016234007169 26
  [(p2, 7), (p3, 1), (p7, 1), (p11, 1), (p27431, 1), (p38076421, 1)]
private def p38272830233048321 := certified 38272830233048321 3
  [(p2, 8), (p5, 1), (p7, 1), (p13, 1), (p241, 1), (p1363396499, 1)]
private def p43807622963104769 := certified 43807622963104769 3
  [(p2, 10), (p42780881799907, 1)]
private def p55102488715043009 := certified 55102488715043009 3
  [(p2, 6), (p860976386172547, 1)]
private def p61766032468013953 := certified 61766032468013953 5
  [(p2, 7), (p3, 1), (p13, 1), (p114883, 1), (p107700907, 1)]
private def p76545660466095361 := certified 76545660466095361 11
  [(p2, 8), (p3, 1), (p5, 1), (p67, 1), (p463, 1), (p642589399, 1)]
private def p87615245926113281 := certified 87615245926113281 3
  [(p2, 13), (p5, 1), (p41, 1), (p52171807073, 1)]
private def p110204977430084161 := certified 110204977430084161 19
  [(p2, 6), (p3, 1), (p5, 1), (p13, 1), (p1137553, 1), (p7762739, 1)]
private def p123532064936027521 := certified 123532064936027521 13
  [(p2, 7), (p3, 1), (p5, 1), (p1912277, 1), (p33645553, 1)]
private def p153091320932183297 := certified 153091320932183297 3
  [(p2, 8), (p13, 1), (p57329, 1), (p802403633, 1)]
private def p175230491852148737 := certified 175230491852148737 3
  [(p2, 12), (p42780881799841, 1)]
private def p220409954860162049 := certified 220409954860162049 3
  [(p2, 10), (p41, 1), (p5249856013247, 1)]
private def p247064129872046593 := certified 247064129872046593 5
  [(p2, 9), (p3, 1), (p7, 1), (p79, 1), (p290866261999, 1)]
private def p306182641864365569 := certified 306182641864365569 3
  [(p2, 9), (p598012972391339, 1)]
private def p350460983704158209 := certified 350460983704158209 3
  [(p2, 17), (p7, 1), (p107, 1), (p3569833261, 1)]
private def p440819909720321281 := certified 440819909720321281 7
  [(p2, 8), (p3, 1), (p5, 1), (p8849879, 1), (p12971573, 1)]
private def p494128259744091649 := certified 494128259744091649 11
  [(p2, 9), (p3, 1), (p13, 1), (p1068941, 1), (p23150021, 1)]
private def p612365283728716801 := certified 612365283728716801 11
  [(p2, 10), (p3, 1), (p5, 2), (p53, 1), (p150443515067, 1)]
private def p700921967408250881 := certified 700921967408250881 3
  [(p2, 16), (p5, 1), (p2139044089991, 1)]
private def p881639819440642049 := certified 881639819440642049 3
  [(p2, 11), (p19, 2), (p107, 1), (p1249, 1), (p8922937, 1)]
private def p988256519488161793 := certified 988256519488161793 19
  [(p2, 11), (p3, 2), (p11, 1), (p109, 1), (p673, 1), (p2399, 1), (p27697, 1)]
private def p1224730567457433601 := certified 1224730567457433601 7
  [(p2, 11), (p3, 1), (p5, 2), (p53, 1), (p150443515067, 1)]
private def p1401843934816337921 := certified 1401843934816337921 3
  [(p2, 15), (p5, 1), (p19, 1), (p450325071577, 1)]
private def p1763279638881283073 := certified 1763279638881283073 3
  [(p2, 10), (p11, 1), (p2549, 1), (p61412774077, 1)]
private def p1976513038976247809 := certified 1976513038976247809 3
  [(p2, 11), (p965094257312621, 1)]
private def p2449461134914846721 := certified 2449461134914846721 3
  [(p2, 15), (p5, 1), (p98081, 1), (p152428343, 1)]
private def p2803687869632348161 := certified 2803687869632348161 19
  [(p2, 17), (p3, 2), (p5, 1), (p7, 1), (p11, 2), (p11369, 1), (p49363, 1)]
private def p3526559277762527233 := certified 3526559277762527233 5
  [(p2, 14), (p3, 1), (p37, 1), (p109, 1), (p173, 1), (p102833749, 1)]
private def p3953026077952376833 := certified 3953026077952376833 5
  [(p2, 16), (p3, 1), (p11, 1), (p37, 1), (p139, 1), (p863, 1), (p411821, 1)]
private def p4898922269829431297 := certified 4898922269829431297 3
  [(p2, 16), (p6789941, 1), (p11009171, 1)]
private def p5607375739264172033 := certified 5607375739264172033 3
  [(p2, 18), (p23, 1), (p930019169561, 1)]
private def p7053118555525046273 := certified 7053118555525046273 3
  [(p2, 13), (p607, 1), (p1418412497813, 1)]
private def p7906052155904524289 := certified 7906052155904524289 3
  [(p2, 15), (p557, 1), (p9311, 1), (p46521983, 1)]
private def p9797844539658649601 := certified 9797844539658649601 3
  [(p2, 14), (p5, 2), (p7, 1), (p17, 1), (p68917, 1), (p2916737, 1)]
private def p11214751478526509057 := certified 11214751478526509057 3
  [(p2, 18), (p11, 1), (p13, 1), (p299167005593, 1)]
private def p14106237111049420801 := certified 14106237111049420801 11
  [(p2, 15), (p3, 2), (p5, 2), (p17, 1), (p829, 1), (p2269, 1), (p59833, 1)]
private def p15812104311807983617 := certified 15812104311807983617 10
  [(p2, 14), (p3, 1), (p17, 2), (p1113142165297, 1)]
private def p19595689079316971521 := certified 19595689079316971521 7
  [(p2, 15), (p3, 1), (p5, 1), (p541, 1), (p2531, 1), (p29115881, 1)]
private def p22429502957017890817 := certified 22429502957017890817 5
  [(p2, 21), (p3, 1), (p397, 1), (p8980033963, 1)]
private def p28212474222098546689 := certified 28212474222098546689 17
  [(p2, 15), (p3, 3), (p7, 1), (p11, 1), (p491, 1), (p1069, 1), (p789001, 1)]
private def p31624208623615541249 := certified 31624208623615541249 3
  [(p2, 16), (p7, 1), (p19, 1), (p3628173899671, 1)]
private def p39191378158631059457 := certified 39191378158631059457 3
  [(p2, 16), (p19, 1), (p47, 1), (p2297, 1), (p9631, 1), (p30271, 1)]
private def p44859005914029490177 := certified 44859005914029490177 5
  [(p2, 21), (p3, 1), (p7, 1), (p101, 1), (p1021, 1), (p9877643, 1)]
private def p56424948444196667393 := certified 56424948444196667393 3
  [(p2, 15), (p79, 1), (p21796870536011, 1)]
private def p63248417247228198913 := certified 63248417247228198913 10
  [(p2, 17), (p3, 2), (p4111, 1), (p13042166779, 1)]
private def p78382756317261463553 := certified 78382756317261463553 3
  [(p2, 21), (p37375810774451, 1)]
private def p89718011828052688897 := certified 89718011828052688897 5
  [(p2, 21), (p3, 1), (p61, 1), (p233775310381, 1)]
private def p112849896888389271553 := certified 112849896888389271553 5
  [(p2, 16), (p3, 1), (p573984257448269, 1)]
private def p126496834494454300673 := certified 126496834494454300673 3
  [(p2, 18), (p482547128656213, 1)]
private def p156765512634520043521 := certified 156765512634520043521 26
  [(p2, 18), (p3, 2), (p5, 1), (p7, 1), (p353, 1), (p3371, 1), (p1595389, 1)]
private def p179436023656059240449 := certified 179436023656059240449 3
  [(p2, 27), (p7, 1), (p31, 1), (p229, 1), (p439, 1), (p61283, 1)]
private def p225699793776771858433 := certified 225699793776771858433 5
  [(p2, 19), (p3, 2), (p7, 1), (p313, 1), (p21831137131, 1)]
private def p252993668988906766337 := certified 252993668988906766337 3
  [(p2, 18), (p13, 1), (p103, 1), (p229, 1), (p3147412549, 1)]
private def p313531025269031698433 := certified 313531025269031698433 3
  [(p2, 19), (p598012972391189, 1)]
private def p358872047312059760641 := certified 358872047312059760641 11
  [(p2, 23), (p3, 1), (p5, 1), (p7, 1), (p2141, 1), (p190302181, 1)]
private def p451399587553541357569 := certified 451399587553541357569 7
  [(p2, 18), (p3, 4), (p17, 1), (p59, 1), (p383, 1), (p55339663, 1)]
private def p505987337977786269697 := certified 505987337977786269697 5
  [(p2, 19), (p3, 1), (p7, 1), (p13, 1), (p981319, 1), (p3602441, 1)]
private def p627062050538055008257 := certified 627062050538055008257 7
  [(p2, 20), (p3, 1), (p193, 1), (p1032837603439, 1)]
private def p717744094624035635201 := certified 717744094624035635201 7
  [(p2, 26), (p5, 2), (p11, 1), (p43, 1), (p659, 1), (p1372471, 1)]
private def p902799175107076423681 := certified 902799175107076423681 13
  [(p2, 19), (p3, 1), (p5, 1), (p7, 1), (p881, 1), (p18614699447, 1)]
private def p1011974675955556810753 := certified 1011974675955556810753 15
  [(p2, 25), (p3, 2), (p677, 1), (p4949810527, 1)]
private def p1254124101076110016513 := certified 1254124101076110016513 7
  [(p2, 21), (p3, 1), (p193, 1), (p1032837603439, 1)]
private def p1435488189247198855169 := certified 1435488189247198855169 3
  [(p2, 26), (p199, 1), (p1033, 1), (p104055811, 1)]
private def p1805598350214149701633 := certified 1805598350214149701633 5
  [(p2, 22), (p3, 1), (p4243, 1), (p8753, 1), (p3863759, 1)]
private def p2023949351911080067073 := certified 2023949351911080067073 3
  [(p2, 25), (p163409, 1), (p369125269, 1)]
private def p2508248202152173895681 := certified 2508248202152173895681 3
  [(p2, 23), (p5, 1), (p7, 2), (p131, 1), (p907, 1), (p1303, 1), (p7883, 1)]
private def p2870976378493458186241 := certified 2870976378493458186241 21
  [(p2, 28), (p3, 1), (p5, 1), (p863, 1), (p826204747, 1)]
private def p3611196700428293111809 := certified 3611196700428293111809 17
  [(p2, 21), (p3, 2), (p41, 1), (p4666538678441, 1)]
private def p4047898703822105608193 := certified 4047898703822105608193 3
  [(p2, 22), (p73, 1), (p1709, 1), (p7735792439, 1)]
private def p5016496404304339402753 := certified 5016496404304339402753 5
  [(p2, 23), (p3, 2), (p67, 1), (p197933, 1), (p5010431, 1)]
private def p5741952756983560929281 := certified 5741952756983560929281 3
  [(p2, 27), (p5, 1), (p7, 1), (p127, 1), (p1117, 1), (p8616379, 1)]
private def p7222393400856414257153 := certified 7222393400856414257153 3
  [(p2, 26), (p13, 1), (p37, 1), (p41, 1), (p59, 1), (p211, 1), (p283, 1), (p1549, 1)]
private def p8095797407643900837889 := certified 8095797407643900837889 7
  [(p2, 24), (p3, 1), (p59, 1), (p13127, 1), (p207683017, 1)]
private def p10032992808608544587777 := certified 10032992808608544587777 3
  [(p2, 24), (p23, 1), (p12697, 1), (p2047772231, 1)]
private def p11483905513964974374913 := certified 11483905513964974374913 5
  [(p2, 28), (p3, 1), (p14260293933209, 1)]
private def p14444786801712610410497 := certified 14444786801712610410497 3
  [(p2, 24), (p11, 1), (p13, 1), (p17, 2), (p19, 1), (p1096487687, 1)]
private def p16191594815287717789697 := certified 16191594815287717789697 3
  [(p2, 24), (p157, 1), (p3517, 1), (p1747824049, 1)]
private def p20065985617216149651457 := certified 20065985617216149651457 5
  [(p2, 25), (p3, 3), (p13, 1), (p209431, 1), (p8135093, 1)]
private def p22967811027927801266177 := certified 22967811027927801266177 3
  [(p2, 29), (p11, 1), (p4447, 1), (p874560619, 1)]
private def p28889573603425187266561 := certified 28889573603425187266561 11
  [(p2, 26), (p3, 1), (p5, 1), (p2951801, 1), (p9722611, 1)]
private def p32383189630575402024961 := certified 32383189630575402024961 23
  [(p2, 28), (p3, 2), (p5, 1), (p2680817381423, 1)]
private def p40131971234431695323137 := certified 40131971234431695323137 10
  [(p2, 28), (p3, 2), (p101, 1), (p2969, 1), (p55395761, 1)]
private def p45935622055812652859393 := certified 45935622055812652859393 3
  [(p2, 30), (p17, 1), (p2516522458799, 1)]
private def p57779147206849065910273 := certified 57779147206849065910273 5
  [(p2, 25), (p3, 2), (p3347, 1), (p4993, 1), (p11448839, 1)]
private def p64766379261150602723329 := certified 64766379261150602723329 7
  [(p2, 26), (p3, 1), (p19, 1), (p29, 1), (p4621, 1), (p126345829, 1)]
private def p80263942468859632549889 := certified 80263942468859632549889 3
  [(p2, 30), (p74751621548887, 1)]
private def p91871244111575913594881 := certified 91871244111575913594881 3
  [(p2, 34), (p5, 1), (p2801, 1), (p4889, 1), (p78101, 1)]
private def p115558294413696319881217 := certified 115558294413696319881217 5
  [(p2, 27), (p3, 2), (p17, 1), (p29, 1), (p53, 1), (p3661220977, 1)]
private def p129532758522289394286593 := certified 129532758522289394286593 3
  [(p2, 27), (p293, 1), (p761, 1), (p1481, 1), (p2922553, 1)]
private def p160527884937709064552449 := certified 160527884937709064552449 11
  [(p2, 29), (p3, 1), (p7, 1), (p29, 1), (p490979451881, 1)]
private def p183742488222928488890369 := certified 183742488222928488890369 3
  [(p2, 34), (p127, 1), (p84214334251, 1)]
private def p231116588827391297585153 := certified 231116588827391297585153 3
  [(p2, 30), (p13, 1), (p11579, 1), (p1429936799, 1)]
private def p259065517044577714831361 := certified 259065517044577714831361 3
  [(p2, 28), (p5, 1), (p7, 1), (p11, 1), (p13, 1), (p37, 1), (p5211514201, 1)]
private def p321055769875393969913857 := certified 321055769875393969913857 5
  [(p2, 29), (p3, 1), (p33487, 1), (p5952687833, 1)]
private def p367484976445685179088897 := certified 367484976445685179088897 3
  [(p2, 39), (p7, 1), (p29, 1), (p829, 1), (p3972091, 1)]
private def p462233177654774273671169 := certified 462233177654774273671169 3
  [(p2, 28), (p7, 1), (p79, 1), (p3389, 1), (p918807509, 1)]
private def p518131034089151671566337 := certified 518131034089151671566337 13
  [(p2, 30), (p3, 1), (p7, 1), (p181, 1), (p197, 1), (p1229, 1), (p524353, 1)]
private def p642111539750749285122049 := certified 642111539750749285122049 34
  [(p2, 30), (p3, 1), (p11, 1), (p13, 1), (p23, 1), (p179, 1), (p313, 1), (p757, 1), (p1429, 1)]
private def p734969952890270846550017 := certified 734969952890270846550017 3
  [(p2, 42), (p67, 1), (p941, 1), (p1201, 1), (p2207, 1)]
private def p924466355309537809924097 := certified 924466355309537809924097 3
  [(p2, 29), (p84649, 1), (p20342269517, 1)]
private def p1036262068178275425845249 := certified 1036262068178275425845249 3
  [(p2, 33), (p11, 1), (p12647, 1), (p14923, 1), (p58109, 1)]
private def p1284223079501492127793153 := certified 1284223079501492127793153 11
  [(p2, 32), (p3, 1), (p7, 4), (p19, 1), (p1373, 1), (p1591267, 1)]
private def p1469939905779579620425729 := certified 1469939905779579620425729 11
  [(p2, 37), (p3, 2), (p13, 1), (p17, 1), (p107, 1), (p5801, 1), (p8663, 1)]
private def p1848932710619048776302593 := certified 1848932710619048776302593 3
  [(p2, 32), (p11, 1), (p11471, 1), (p3411672067, 1)]
private def p2072524136356406970286081 := certified 2072524136356406970286081 11
  [(p2, 31), (p3, 1), (p5, 1), (p41, 1), (p61, 1), (p25725556639, 1)]
private def p2568446159002894061273089 := certified 2568446159002894061273089 37
  [(p2, 32), (p3, 2), (p7, 1), (p5651, 1), (p19717, 1), (p85193, 1)]
private def p2939879811556685339688961 := certified 2939879811556685339688961 7
  [(p2, 42), (p3, 5), (p5, 1), (p613, 1), (p897497, 1)]
private def p3697865421238028833128449 := certified 3697865421238028833128449 17
  [(p2, 33), (p7, 1), (p421, 1), (p146076753677, 1)]
private def p4145048272712599192207361 := certified 4145048272712599192207361 3
  [(p2, 32), (p5, 1), (p12958807, 1), (p14894801, 1)]
private def p5136892318005762352742401 := certified 5136892318005762352742401 14
  [(p2, 34), (p3, 1), (p5, 2), (p113, 1), (p101839, 1), (p346439, 1)]
private def p5879759623109934705541121 := certified 5879759623109934705541121 6
  [(p2, 37), (p5, 1), (p397, 1), (p21552081511, 1)]
private def p7395730842475911637368833 := certified 7395730842475911637368833 3
  [(p2, 33), (p11, 1), (p41, 1), (p103, 1), (p18534354857, 1)]
private def p8290096545425060945461249 := certified 8290096545425060945461249 14
  [(p2, 33), (p3, 3), (p35744231752297, 1)]
private def p10273784636011421626269697 := certified 10273784636011421626269697 5
  [(p2, 39), (p3, 3), (p11, 1), (p683, 1), (p1181, 1), (p78007, 1)]
private def p11759519246201452591316993 := certified 11759519246201452591316993 3
  [(p2, 40), (p47, 1), (p443, 1), (p5189, 1), (p98993, 1)]
private def p14791461684951496857223169 := certified 14791461684951496857223169 3
  [(p2, 35), (p131, 1), (p22943, 1), (p143231897, 1)]
private def p16580193090849709574062081 := certified 16580193090849709574062081 7
  [(p2, 34), (p3, 1), (p5, 1), (p10247, 1), (p6278873539, 1)]
private def p20547569272021709381173249 := certified 20547569272021709381173249 37
  [(p2, 35), (p3, 1), (p7, 1), (p11, 1), (p1474313, 1), (p1755937, 1)]
private def p23519038492395208601239553 := certified 23519038492395208601239553 3
  [(p2, 40), (p23, 1), (p127, 1), (p229, 1), (p31978103, 1)]
private def p29582923369902650117062657 := certified 29582923369902650117062657 5
  [(p2, 40), (p3, 1), (p1531, 1), (p8363, 1), (p700459, 1)]
private def p33160386181697254484606977 := certified 33160386181697254484606977 5
  [(p2, 37), (p3, 1), (p11, 1), (p59, 1), (p421, 1), (p1451, 1), (p202859, 1)]
private def p41095138544040395105370113 := certified 41095138544040395105370113 3
  [(p2, 36), (p11, 1), (p17, 1), (p3197930333641, 1)]
private def p47038076984788218179223553 := certified 47038076984788218179223553 5
  [(p2, 42), (p3, 3), (p396119275919, 1)]
private def p59165846739804475600404481 := certified 59165846739804475600404481 13
  [(p2, 38), (p3, 2), (p5, 1), (p41, 1), (p137, 1), (p851558153, 1)]
private def p66320772363387568302063617 := certified 66320772363387568302063617 3
  [(p2, 36), (p3101509, 1), (p311169259, 1)]
private def p82190277088079003504345089 := certified 82190277088079003504345089 13
  [(p2, 38), (p3, 2), (p251, 1), (p132362322353, 1)]
private def p94076153969534654916591617 := certified 94076153969534654916591617 3
  [(p2, 41), (p42780881799233, 1)]
private def p118331693479603247484239873 := certified 118331693479603247484239873 3
  [(p2, 36), (p11, 1), (p61, 1), (p257, 1), (p9985402891, 1)]
private def p132641544726774861726220289 := certified 132641544726774861726220289 3
  [(p2, 37), (p23, 1), (p4691887, 1), (p8943229, 1)]
private def p164380554176155533107527681 := certified 164380554176155533107527681 13
  [(p2, 38), (p3, 2), (p5, 1), (p11, 1), (p47, 1), (p98213, 1), (p261721, 1)]
private def p188152307938902184065761281 := certified 188152307938902184065761281 19
  [(p2, 42), (p3, 1), (p5, 1), (p458929, 1), (p6214597, 1)]
private def p236663386959202921555689473 := certified 236663386959202921555689473 3
  [(p2, 37), (p19715909, 1), (p87338239, 1)]
private def p265283089453544225894301697 := certified 265283089453544225894301697 5
  [(p2, 38), (p3, 1), (p321698085770603, 1)]
private def p328761108352307767680172033 := certified 328761108352307767680172033 5
  [(p2, 39), (p3, 1), (p23, 1), (p947, 1), (p9151905673, 1)]
private def p376304615877751591573389313 := certified 376304615877751591573389313 7
  [(p2, 43), (p3, 2), (p109, 1), (p1877, 1), (p23233597, 1)]
private def p473326773918398696285798401 := certified 473326773918398696285798401 7
  [(p2, 38), (p3, 2), (p5, 2), (p19, 1), (p167, 1), (p2411951917, 1)]
private def p530566178907045570835120129 := certified 530566178907045570835120129 19
  [(p2, 39), (p3, 2), (p911773, 1), (p117608983, 1)]
private def p657522216704440713011527681 := certified 657522216704440713011527681 13
  [(p2, 43), (p3, 1), (p5, 1), (p7, 2), (p11, 1), (p17, 1), (p821, 1), (p662443, 1)]
private def p752609231755344853472378881 := certified 752609231755344853472378881 11
  [(p2, 46), (p3, 2), (p5, 1), (p7, 1), (p33953080793, 1)]
private def p946653547836795743304155137 := certified 946653547836795743304155137 5
  [(p2, 40), (p3, 1), (p11, 1), (p26090193520367, 1)]
private def p1061132357814049360228384769 := certified 1061132357814049360228384769 3
  [(p2, 40), (p10343, 1), (p93308929451, 1)]
private def p1315044433408793465092833281 := certified 1315044433408793465092833281 3
  [(p2, 45), (p5, 1), (p37489, 1), (p199396147, 1)]
private def p1505218463509106410200760321 := certified 1505218463509106410200760321 7
  [(p2, 45), (p3, 2), (p5, 1), (p167, 1), (p421, 1), (p13521929, 1)]
private def p1893307095673539809561804801 := certified 1893307095673539809561804801 6
  [(p2, 40), (p5, 2), (p7, 1), (p139, 1), (p2521, 1), (p28079899, 1)]
private def p2122264715628050341945147393 := certified 2122264715628050341945147393 5
  [(p2, 41), (p3, 1), (p321698085770557, 1)]
private def p2630088866817446192697311233 := certified 2630088866817446192697311233 11
  [(p2, 46), (p3, 1), (p157, 1), (p557, 1), (p142467079, 1)]
private def p3010436927018212820401520641 := certified 3010436927018212820401520641 19
  [(p2, 46), (p3, 2), (p5, 1), (p167, 1), (p421, 1), (p13521929, 1)]
private def p3786614191346846522658521089 := certified 3786614191346846522658521089 13
  [(p2, 41), (p3, 1), (p3089, 1), (p23417, 1), (p7935071, 1)]
private def p4244529431255889577657761793 := certified 4244529431255889577657761793 5
  [(p2, 42), (p3, 2), (p24391, 1), (p4396404217, 1)]
private def p5260177733634707667441156097 := certified 5260177733634707667441156097 5
  [(p2, 43), (p3, 1), (p13, 1), (p379, 1), (p2287, 1), (p17690521, 1)]
private def p6020873854035159003407843329 := certified 6020873854035159003407843329 29
  [(p2, 48), (p3, 2), (p2376715655507, 1)]
private def p7573228382693565501968220161 := certified 7573228382693565501968220161 3
  [(p2, 45), (p5, 1), (p43048819308601, 1)]
private def p8489058862511673602199257089 := certified 8489058862511673602199257089 17
  [(p2, 43), (p3, 1), (p7, 1), (p80209, 1), (p572963999, 1)]
private def p10520355467269257005207912449 := certified 10520355467269257005207912449 7
  [(p2, 45), (p3, 1), (p17, 1), (p8291, 1), (p707136929, 1)]
private def p12041747708046111158818570241 := certified 12041747708046111158818570241 3
  [(p2, 55), (p5, 1), (p7, 1), (p11, 1), (p41, 1), (p21173623, 1)]
private def p15146456765386963878169018369 := certified 15146456765386963878169018369 17
  [(p2, 43), (p3, 1), (p7, 1), (p8849, 1), (p9266329649, 1)]
private def p16978117725022098159189360641 := certified 16978117725022098159189360641 3
  [(p2, 46), (p5, 1), (p281, 1), (p171724956817, 1)]
private def p21040710934538197351067025409 := certified 21040710934538197351067025409 11
  [(p2, 45), (p3, 1), (p728843, 1), (p273498761, 1)]
private def p24083495416089407567870033921 := certified 24083495416089407567870033921 3
  [(p2, 49), (p5, 1), (p193, 1), (p44332519999, 1)]
private def p30292913530772256498663817217 := certified 30292913530772256498663817217 3
  [(p2, 45), (p71, 1), (p12126427974253, 1)]
private def p33956235450042050071681302529 := certified 33956235450042050071681302529 31
  [(p2, 45), (p3, 3), (p17, 1), (p19, 1), (p29453, 1), (p3757283, 1)]
private def p42081421869072383683715923969 := certified 42081421869072383683715923969 13
  [(p2, 50), (p3, 4), (p7, 1), (p65918537521, 1)]
private def p48166990832068476944869490689 := certified 48166990832068476944869490689 11
  [(p2, 50), (p3, 2), (p17, 1), (p29, 1), (p31, 2), (p2909, 1), (p3449, 1)]
private def p60585827061543527834909147137 := certified 60585827061543527834909147137 5
  [(p2, 46), (p3, 1), (p29, 1), (p1637, 1), (p14489, 1), (p417239, 1)]
private def p67912470900083959405874249729 := certified 67912470900083959405874249729 3
  [(p2, 46), (p151, 1), (p6391352697427, 1)]
private def p84162843738144345154966781953 := certified 84162843738144345154966781953 5
  [(p2, 47), (p3, 1), (p13, 1), (p937, 1), (p16364638163, 1)]
private def p96333981664109932291974758401 := certified 96333981664109932291974758401 7
  [(p2, 51), (p3, 1), (p5, 2), (p3637, 1), (p156835787, 1)]
private def p121171654123086492719864872961 := certified 121171654123086492719864872961 3
  [(p2, 47), (p5, 1), (p172195277234389, 1)]
private def p135824941800163415212121128961 := certified 135824941800163415212121128961 3
  [(p2, 47), (p5, 1), (p17, 1), (p37, 1), (p43, 1), (p7136423687, 1)]
private def p168325687476277994260818558977 := certified 168325687476277994260818558977 3
  [(p2, 48), (p11, 1), (p23, 1), (p103, 1), (p22948423669, 1)]
private def p192667963328219864583949516801 := certified 192667963328219864583949516801 13
  [(p2, 52), (p3, 1), (p5, 2), (p3637, 1), (p156835787, 1)]
private def p242343308246171155852381126657 := certified 242343308246171155852381126657 5
  [(p2, 47), (p3, 1), (p573984257447959, 1)]
private def p271649883600325423049358704641 := certified 271649883600325423049358704641 11
  [(p2, 52), (p3, 1), (p5, 1), (p821, 1), (p4897961111, 1)]
private def p336651374952516582024897626113 := certified 336651374952516582024897626113 5
  [(p2, 49), (p3, 1), (p15767, 1), (p12642713101, 1)]
private def p385335926656061426799199911937 := certified 385335926656061426799199911937 5
  [(p2, 53), (p3, 2), (p43, 1), (p557, 1), (p617, 1), (p321661, 1)]
private def p484686616492341748754808832001 := certified 484686616492341748754808832001 15
  [(p2, 48), (p5, 3), (p13775622178751, 1)]
private def p543299767200593425203468435457 := certified 543299767200593425203468435457 5
  [(p2, 50), (p3, 1), (p7, 1), (p11, 1), (p2088948608899, 1)]
private def p673302749905002764752310501377 := certified 673302749905002764752310501377 10
  [(p2, 51), (p3, 1), (p17, 1), (p1087, 1), (p6709, 1), (p803939, 1)]
private def p770671853311690508034172256257 := certified 770671853311690508034172256257 13
  [(p2, 54), (p3, 1), (p859, 1), (p4831, 1), (p3436357, 1)]
private def p969373232984672238510549237761 := certified 969373232984672238510549237761 3
  [(p2, 49), (p5, 1), (p71, 1), (p4850571189701, 1)]
private def p1086599534401109163313364729857 := certified 1086599534401109163313364729857 5
  [(p2, 50), (p3, 1), (p71, 2), (p63816323303, 1)]
private def p1346605499809949234509278871553 := certified 1346605499809949234509278871553 3
  [(p2, 51), (p4051, 1), (p147621074399, 1)]
private def p1938746465969296063325104242689 := certified 1938746465969296063325104242689 6
  [(p2, 52), (p17, 1), (p137, 1), (p184838210857, 1)]
private def p2173199068802218326626729459713 := certified 2173199068802218326626729459713 5
  [(p2, 51), (p3, 1), (p71, 2), (p63816323303, 1)]
private def p2693210999619821907824892444673 := certified 2693210999619821907824892444673 7
  [(p2, 54), (p3, 2), (p151, 1), (p4007, 1), (p27454391, 1)]
private def p3877492931938589874850394800129 := certified 3877492931938589874850394800129 13
  [(p2, 51), (p3, 2), (p7, 2), (p29, 1), (p134643269399, 1)]
private def p4346398137603833170903391272961 := certified 4346398137603833170903391272961 3
  [(p2, 52), (p5, 1), (p7, 2), (p3939160233923, 1)]
private def p5386421999239094376495245688833 := certified 5386421999239094376495245688833 3
  [(p2, 53), (p19, 1), (p641, 1), (p49101976549, 1)]
private def p7754985863877089677708242190337 := certified 7754985863877089677708242190337 5
  [(p2, 52), (p13, 2), (p89, 1), (p2029, 1), (p56423819, 1)]
private def p8692796275207161938648517050369 := certified 8692796275207161938648517050369 6
  [(p2, 53), (p7, 1), (p53, 1), (p2601332229949, 1)]
private def p10772843998476423341936562143233 := certified 10772843998476423341936562143233 5
  [(p2, 54), (p3, 1), (p137, 1), (p4547, 1), (p319995469, 1)]
private def p15509971727753981197032880078849 := certified 15509971727753981197032880078849 23
  [(p2, 53), (p3, 1), (p7, 1), (p19, 1), (p1693, 1), (p2549126467, 1)]
private def p17385592550414287848500015136769 := certified 17385592550414287848500015136769 7
  [(p2, 54), (p3, 1), (p3294659, 1), (p97642301, 1)]
private def p31019943455507800264479174819841 := certified 31019943455507800264479174819841 7
  [(p2, 58), (p3, 1), (p5, 1), (p11, 1), (p43, 1), (p919, 1), (p16505677, 1)]

private theorem row0_0 : 2 ≤ T 0 0 := by
  unfold T start
  rw [starts_one]
  decide

set_option maxRecDepth 20000 in
private theorem row0_20 :
    637499 ≤ T 0 20 :=
  short_bound
    [p3, p5, p7,
     p13, p23, p43,
     p83, p163, p317,
     p631, p1259, p2503,
     p5003, p9973, p19937,
     p39869, p79699, p159389,
     p318751, p637499]
    (by decide +kernel) row0_0

set_option maxRecDepth 20000 in
private theorem row0_40 :
    668451278147 ≤ T 0 40 :=
  short_bound
    [p1274989, p2549951, p5099893,
     p10199767, p20399531, p40799041,
     p81598067, p163196129, p326392249,
     p652784471, p1305568919, p2611137817,
     p5222275627, p10444551233, p20889102457,
     p41778204911, p83556409789, p167112819547,
     p334225639093, p668451278147]
    (by decide +kernel) row0_20

set_option maxRecDepth 20000 in
private theorem row0_60 :
    700921967408250881 ≤ T 0 60 :=
  short_bound
    [p1336902556279, p2673805112521, p5347610225021,
     p10695220450027, p21390440900033, p42780881800057,
     p85561763600057, p171123527200081, p342247054400129,
     p684494108799953, p1368988217599777, p2737976435197889,
     p5475952870394113, p10951905740778241, p21903811481556481,
     p43807622963104769, p87615245926113281, p175230491852148737,
     p350460983704158209, p700921967408250881]
    (by decide +kernel) row0_40

set_option maxRecDepth 20000 in
private theorem row0_80 :
    734969952890270846550017 ≤ T 0 80 :=
  short_bound
    [p1401843934816337921, p2803687869632348161, p5607375739264172033,
     p11214751478526509057, p22429502957017890817, p44859005914029490177,
     p89718011828052688897, p179436023656059240449, p358872047312059760641,
     p717744094624035635201, p1435488189247198855169, p2870976378493458186241,
     p5741952756983560929281, p11483905513964974374913, p22967811027927801266177,
     p45935622055812652859393, p91871244111575913594881, p183742488222928488890369,
     p367484976445685179088897, p734969952890270846550017]
    (by decide +kernel) row0_60

set_option maxRecDepth 20000 in
private theorem row0_100 :
    770671853311690508034172256257 ≤ T 0 100 :=
  short_bound
    [p1469939905779579620425729, p2939879811556685339688961, p5879759623109934705541121,
     p11759519246201452591316993, p23519038492395208601239553, p47038076984788218179223553,
     p94076153969534654916591617, p188152307938902184065761281, p376304615877751591573389313,
     p752609231755344853472378881, p1505218463509106410200760321, p3010436927018212820401520641,
     p6020873854035159003407843329, p12041747708046111158818570241, p24083495416089407567870033921,
     p48166990832068476944869490689, p96333981664109932291974758401, p192667963328219864583949516801,
     p385335926656061426799199911937, p770671853311690508034172256257]
    (by decide +kernel) row0_80

set_option maxRecDepth 20000 in
private theorem row0_125 :
    25859456295694712210388632880478683137 ≤ T 0 125 :=
  long_bound (j := 54)
    [(42780881798804, 3), (42780881798787, 5), (42780881798753, 3),
     (42780881798733, 5), (42780881798732, 3), (42780881798718, 23),
     (42780881798685, 7), (42780881798662, 3), (42780881798564, 3),
     (42780881798515, 3), (42780881798466, 5), (42780881798433, 5),
     (42780881798381, 3), (42780881798323, 3), (42780881798294, 3),
     (42780881798244, 5), (42780881798234, 3), (42780881798170, 3),
     (42780881798124, 7), (42780881798113, 3), (42780881798082, 5),
     (42780881798062, 3), (42780881798000, 3), (42780881797965, 11),
     (42780881797922, 3)]
    (by decide +kernel) row0_100

set_option maxRecDepth 20000 in
private theorem row0_150 :
    867699367805993879448978127621226770659803137 ≤ T 0 150 :=
  long_bound (j := 79)
    [(42780881797908, 11), (42780881797869, 7), (42780881797848, 5),
     (42780881797814, 3), (42780881797698, 7), (42780881797691, 3),
     (42780881797654, 3), (42780881797640, 3), (42780881797443, 7),
     (42780881797353, 5), (42780881797297, 3), (42780881797242, 5),
     (42780881797168, 3), (42780881797158, 5), (42780881797135, 3),
     (42780881797130, 3), (42780881797113, 7), (42780881797073, 3),
     (42780881796999, 5), (42780881796996, 11), (42780881796955, 3),
     (42780881796920, 3), (42780881796747, 13), (42780881796717, 5),
     (42780881796696, 5)]
    (by decide +kernel) row0_125

set_option maxRecDepth 20000 in
private theorem row0_175 :
    29115159432770534461449912017919128261788064997703681 ≤ T 0 175 :=
  long_bound (j := 104)
    [(42780881796651, 5), (42780881796624, 5), (42780881796617, 3),
     (42780881796595, 3), (42780881796569, 3), (42780881796558, 5),
     (42780881796509, 3), (42780881796400, 3), (42780881796323, 3),
     (42780881796234, 5), (42780881796221, 3), (42780881796183, 11),
     (42780881796146, 3), (42780881796127, 3), (42780881796111, 7),
     (42780881796088, 3), (42780881796084, 11), (42780881795899, 3),
     (42780881795859, 5), (42780881795772, 5), (42780881795759, 3),
     (42780881795733, 5), (42780881795717, 3), (42780881795640, 19),
     (42780881795640, 7)]
    (by decide +kernel) row0_150

set_option maxRecDepth 20000 in
private theorem row0_200 :
    976942637310385544023786978017385019737061981012780394741761 ≤ T 0 200 :=
  long_bound (j := 129)
    [(42780881795602, 3), (42780881795574, 5), (42780881795565, 7),
     (42780881795423, 3), (42780881795323, 3), (42780881795300, 3),
     (42780881795260, 3), (42780881795141, 3), (42780881795130, 11),
     (42780881795066, 3), (42780881794911, 5), (42780881794803, 5),
     (42780881794720, 3), (42780881794641, 7), (42780881794542, 5),
     (42780881794484, 3), (42780881794434, 5), (42780881794284, 5),
     (42780881794138, 3), (42780881794119, 11), (42780881794114, 3),
     (42780881793980, 3), (42780881793810, 13), (42780881793713, 3),
     (42780881793640, 3)]
    (by decide +kernel) row0_175

set_option maxRecDepth 20000 in
private theorem row0_225 :
    32780755290215580961125368007040020366263788532950133980339829211137 ≤ T 0 225 :=
  long_bound (j := 154)
    [(42780881793566, 3), (42780881793487, 3), (42780881793416, 3),
     (42780881793400, 3), (42780881793330, 7), (42780881793013, 3),
     (42780881792931, 5), (42780881792659, 3), (42780881792627, 3),
     (42780881792608, 3), (42780881792580, 13), (42780881792562, 11),
     (42780881792537, 3), (42780881792523, 11), (42780881792516, 3),
     (42780881792370, 7), (42780881792369, 3), (42780881792340, 7),
     (42780881792328, 5), (42780881792209, 3), (42780881792156, 3),
     (42780881792121, 5), (42780881792114, 3), (42780881792044, 3),
     (42780881791922, 3)]
    (by decide +kernel) row0_200

set_option maxRecDepth 20000 in
private theorem row0_250 :
    1099939624261114619501902820357648472646401624681758181234127390777515442177 ≤ T 0 250 :=
  long_bound (j := 179)
    [(42780881791860, 7), (42780881791811, 3), (42780881791710, 11),
     (42780881791700, 3), (42780881791641, 5), (42780881791628, 3),
     (42780881791602, 13), (42780881791589, 3), (42780881791531, 3),
     (42780881791499, 3), (42780881791435, 3), (42780881791416, 11),
     (42780881791362, 5), (42780881791188, 5), (42780881791179, 5),
     (42780881791167, 5), (42780881791141, 3), (42780881791113, 5),
     (42780881791084, 3), (42780881790995, 3), (42780881790990, 13),
     (42780881790969, 11), (42780881790939, 5), (42780881790759, 5),
     (42780881790636, 5)]
    (by decide +kernel) row0_225

set_option maxRecDepth 20000 in
private theorem row0_275 :
    36907849324340831008565953379952537064911390107963612163116982176047415018479681537 ≤ T 0 275 :=
  long_bound (j := 204)
    [(42780881790213, 5), (42780881790172, 3), (42780881790131, 3),
     (42780881790120, 13), (42780881790060, 7), (42780881790040, 3),
     (42780881789976, 7), (42780881789946, 5), (42780881789901, 5),
     (42780881789832, 11), (42780881789829, 5), (42780881789826, 5),
     (42780881789688, 5), (42780881789205, 13), (42780881789205, 11),
     (42780881789085, 7), (42780881788995, 11), (42780881788888, 3),
     (42780881788575, 11), (42780881788542, 5), (42780881788491, 5),
     (42780881788450, 3), (42780881788446, 7), (42780881788327, 3),
     (42780881788278, 5)]
    (by decide +kernel) row0_250

set_option maxRecDepth 20000 in
private theorem row0_300 :
    1238421920366025985427374998379682952889261120228330457428325234334057103845677590481207297 ≤ T 0 300 :=
  long_bound (j := 229)
    [(42780881788252, 3), (42780881788206, 7), (42780881788195, 3),
     (42780881788163, 3), (42780881788114, 3), (42780881788026, 19),
     (42780881787853, 3), (42780881787843, 5), (42780881787793, 3),
     (42780881787776, 3), (42780881787756, 5), (42780881787639, 7),
     (42780881787535, 3), (42780881787479, 3), (42780881787387, 5),
     (42780881787195, 11), (42780881787180, 7), (42780881787116, 3),
     (42780881786943, 11), (42780881786918, 3), (42780881786749, 3),
     (42780881786559, 5), (42780881786542, 3), (42780881786531, 3),
     (42780881786419, 3)]
    (by decide +kernel) row0_275

set_option maxRecDepth 20000 in
private theorem row0_325 :
    41554544111144333168509161827940156854339344246290554340053784250077054456031608294534441187934209 ≤ T 0 325 :=
  long_bound (j := 254)
    [(42780881786364, 5), (42780881785947, 5), (42780881785835, 3),
     (42780881785777, 3), (42780881785691, 3), (42780881785506, 5),
     (42780881785430, 3), (42780881785228, 3), (42780881784974, 3),
     (42780881784922, 3), (42780881784789, 7), (42780881784652, 3),
     (42780881784579, 5), (42780881784526, 3), (42780881784080, 3),
     (42780881784033, 5), (42780881783996, 3), (42780881783935, 3),
     (42780881783630, 3), (42780881783599, 3), (42780881783514, 5),
     (42780881783491, 3), (42780881783330, 3), (42780881783269, 3),
     (42780881783241, 13)]
    (by decide +kernel) row0_300

set_option maxRecDepth 20000 in
private theorem row0_350 :
    1394339124562206358113721121227612156392859366657456713420621655088720789161264401975528662678609464393729 ≤ T 0 350 :=
  long_bound (j := 279)
    [(42780881783151, 5), (42780881783108, 3), (42780881782957, 3),
     (42780881782842, 5), (42780881782836, 5), (42780881782686, 5),
     (42780881782512, 7), (42780881782439, 3), (42780881782335, 7),
     (42780881782284, 7), (42780881782248, 5), (42780881782016, 3),
     (42780881781973, 3), (42780881781969, 13), (42780881781753, 5),
     (42780881781497, 3), (42780881781366, 5), (42780881781324, 23),
     (42780881781135, 7), (42780881781026, 3), (42780881780826, 5),
     (42780881780439, 13), (42780881780223, 5), (42780881780075, 3),
     (42780881779983, 13)]
    (by decide +kernel) row0_325

set_option maxRecDepth 20000 in
private theorem row0_375 :
    46786257335639462047783253518114469120825734503326589994149661176949027520737058445727404059142395483615152570369 ≤ T 0 375 :=
  long_bound (j := 304)
    [(42780881779845, 13), (42780881779668, 5), (42780881779556, 3),
     (42780881779546, 3), (42780881779409, 3), (42780881779362, 7),
     (42780881779362, 5), (42780881778960, 19), (42780881778455, 3),
     (42780881778364, 3), (42780881778345, 7), (42780881778207, 5),
     (42780881778105, 13), (42780881778084, 5), (42780881778032, 3),
     (42780881777460, 7), (42780881777420, 3), (42780881777272, 3),
     (42780881776572, 5), (42780881776531, 3), (42780881776485, 7),
     (42780881776390, 3), (42780881776374, 5), (42780881776050, 13),
     (42780881775939, 11)]
    (by decide +kernel) row0_350

set_option maxRecDepth 20000 in
private theorem row0_400 :
    1569886290204466629388855411908417217862720236918988935576945691721330486342056866144320068142754768749362179531742380033 ≤ T 0 400 :=
  long_bound (j := 329)
    [(42780881775777, 7), (42780881775512, 3), (42780881775436, 3),
     (42780881775431, 3), (42780881775328, 3), (42780881775257, 3),
     (42780881775147, 5), (42780881775056, 3), (42780881774962, 3),
     (42780881774927, 3), (42780881774836, 3), (42780881774693, 3),
     (42780881774667, 11), (42780881774561, 3), (42780881774367, 5),
     (42780881774360, 3), (42780881774344, 3), (42780881774220, 11),
     (42780881774193, 11), (42780881774136, 5), (42780881774103, 5),
     (42780881773730, 3), (42780881773641, 5), (42780881773473, 5),
     (42780881773248, 5)]
    (by decide +kernel) row0_375

set_option maxRecDepth 20000 in
private theorem row0_425 :
    52676642770159515135064889126465372798714422465421011060265686791733534334462765787029504634870458179070549026626314979602595841 ≤ T 0 425 :=
  long_bound (j := 354)
    [(42780881773179, 5), (42780881772915, 29), (42780881772849, 23),
     (42780881772825, 11), (42780881772761, 3), (42780881772730, 3),
     (42780881772666, 5), (42780881772498, 5), (42780881772420, 13),
     (42780881772382, 3), (42780881772365, 3), (42780881772358, 3),
     (42780881772270, 11), (42780881772181, 3), (42780881772158, 3),
     (42780881772129, 5), (42780881772047, 3), (42780881772028, 3),
     (42780881771930, 3), (42780881771895, 7), (42780881771589, 5),
     (42780881771563, 3), (42780881771481, 5), (42780881771455, 3),
     (42780881771430, 13)]
    (by decide +kernel) row0_400

set_option maxRecDepth 20000 in
private theorem row0_450 :
    1767534827676118618526972301271521635379249412202488575496998597225546960821145424072576163761265484787395861499368607933475056424845313 ≤ T 0 450 :=
  long_bound (j := 379)
    [(42780881771343, 11), (42780881771286, 5), (42780881771205, 19),
     (42780881770791, 7), (42780881770608, 7), (42780881770431, 5),
     (42780881770140, 7), (42780881770121, 3), (42780881770060, 3),
     (42780881769906, 5), (42780881769840, 7), (42780881769816, 7),
     (42780881769717, 5), (42780881769666, 5), (42780881769634, 3),
     (42780881769441, 7), (42780881769327, 5), (42780881769219, 7),
     (42780881769139, 3), (42780881769105, 7), (42780881768938, 3),
     (42780881768858, 3), (42780881768482, 3), (42780881768399, 3),
     (42780881767957, 3)]
    (by decide +kernel) row0_425

private theorem row1_0 : 11 ≤ T 1 0 := by
  unfold T start
  rw [starts_two]
  decide

set_option maxRecDepth 20000 in
private theorem row1_20 :
    8911103 ≤ T 1 20 :=
  short_bound
    [p19, p37, p73,
     p139, p277, p547,
     p1093, p2179, p4357,
     p8713, p17419, p34819,
     p69623, p139241, p278479,
     p556957, p1113899, p2227789,
     p4455569, p8911103]
    (by decide +kernel) row1_0

set_option maxRecDepth 20000 in
private theorem row1_40 :
    9343952693639 ≤ T 1 40 :=
  short_bound
    [p17822183, p35644363, p71288717,
     p142577423, p285154817, p570309617,
     p1140619231, p2281238461, p4562476909,
     p9124953811, p18249907619, p36499815229,
     p72999630437, p145999260863, p291998521691,
     p583997043373, p1167994086739, p2335988173433,
     p4671976346861, p9343952693639]
    (by decide +kernel) row1_20

set_option maxRecDepth 20000 in
private theorem row1_60 :
    9797844539658649601 ≤ T 1 60 :=
  short_bound
    [p18687905387257, p37375810774507, p74751621548993,
     p149503243097941, p299006486195789, p598012972391533,
     p1196025944783051, p2392051889566021, p4784103779132017,
     p9568207558263649, p19136415116527201, p38272830233048321,
     p76545660466095361, p153091320932183297, p306182641864365569,
     p612365283728716801, p1224730567457433601, p2449461134914846721,
     p4898922269829431297, p9797844539658649601]
    (by decide +kernel) row1_40

set_option maxRecDepth 20000 in
private theorem row1_80 :
    10273784636011421626269697 ≤ T 1 80 :=
  short_bound
    [p19595689079316971521, p39191378158631059457, p78382756317261463553,
     p156765512634520043521, p313531025269031698433, p627062050538055008257,
     p1254124101076110016513, p2508248202152173895681, p5016496404304339402753,
     p10032992808608544587777, p20065985617216149651457, p40131971234431695323137,
     p80263942468859632549889, p160527884937709064552449, p321055769875393969913857,
     p642111539750749285122049, p1284223079501492127793153, p2568446159002894061273089,
     p5136892318005762352742401, p10273784636011421626269697]
    (by decide +kernel) row1_60

set_option maxRecDepth 20000 in
private theorem row1_100 :
    10772843998476423341936562143233 ≤ T 1 100 :=
  short_bound
    [p20547569272021709381173249, p41095138544040395105370113, p82190277088079003504345089,
     p164380554176155533107527681, p328761108352307767680172033, p657522216704440713011527681,
     p1315044433408793465092833281, p2630088866817446192697311233, p5260177733634707667441156097,
     p10520355467269257005207912449, p21040710934538197351067025409, p42081421869072383683715923969,
     p84162843738144345154966781953, p168325687476277994260818558977, p336651374952516582024897626113,
     p673302749905002764752310501377, p1346605499809949234509278871553, p2693210999619821907824892444673,
     p5386421999239094376495245688833, p10772843998476423341936562143233]
    (by decide +kernel) row1_80

set_option maxRecDepth 20000 in
private theorem row1_125 :
    361476661393169116528393897219666739201 ≤ T 1 125 :=
  long_bound (j := 54)
    [(598012972390145, 3), (598012972390138, 3), (598012972390109, 3),
     (598012972390105, 3), (598012972390089, 5), (598012972390065, 11),
     (598012972390040, 3), (598012972390023, 5), (598012972390016, 3),
     (598012972389975, 7), (598012972389960, 7), (598012972389948, 5),
     (598012972389947, 3), (598012972389927, 5), (598012972389915, 7),
     (598012972389904, 3), (598012972389902, 3), (598012972389865, 3),
     (598012972389833, 3), (598012972389832, 3), (598012972389824, 3),
     (598012972389813, 7), (598012972389776, 3), (598012972389655, 3),
     (598012972389650, 3)]
    (by decide +kernel) row1_100

set_option maxRecDepth 20000 in
private theorem row1_150 :
    12129144054279333280516406752214233122076622849 ≤ T 1 150 :=
  long_bound (j := 79)
    [(598012972389633, 7), (598012972389579, 7), (598012972389565, 3),
     (598012972389564, 5), (598012972389492, 5), (598012972389435, 7),
     (598012972389328, 3), (598012972389320, 3), (598012972389145, 3),
     (598012972389024, 7), (598012972389010, 3), (598012972388964, 5),
     (598012972388958, 11), (598012972388940, 11), (598012972388917, 3),
     (598012972388754, 5), (598012972388752, 3), (598012972388676, 5),
     (598012972388673, 5), (598012972388661, 7), (598012972388532, 5),
     (598012972388523, 5), (598012972388448, 5), (598012972388435, 3),
     (598012972388428, 3)]
    (by decide +kernel) row1_125

set_option maxRecDepth 20000 in
private theorem row1_175 :
    406986539386637505106631780877289340995189733402345473 ≤ T 1 175 :=
  long_bound (j := 104)
    [(598012972388414, 3), (598012972388122, 3), (598012972388049, 5),
     (598012972388023, 3), (598012972388015, 3), (598012972387978, 3),
     (598012972387964, 3), (598012972387846, 3), (598012972387826, 3),
     (598012972387803, 5), (598012972387794, 5), (598012972387788, 11),
     (598012972387700, 3), (598012972387612, 3), (598012972387602, 5),
     (598012972387573, 3), (598012972387500, 11), (598012972387473, 5),
     (598012972387434, 5), (598012972387377, 5), (598012972387301, 3),
     (598012972387264, 3), (598012972387254, 5), (598012972387251, 5),
     (598012972387131, 5)]
    (by decide +kernel) row1_150

set_option maxRecDepth 20000 in
private theorem row1_200 :
    13656202160714056426893045643388847735774306391590821347459073 ≤ T 1 200 :=
  long_bound (j := 129)
    [(598012972387084, 3), (598012972387074, 5), (598012972386960, 7),
     (598012972386926, 3), (598012972386903, 5), (598012972386816, 13),
     (598012972386615, 7), (598012972386524, 3), (598012972386354, 5),
     (598012972386290, 3), (598012972386238, 3), (598012972386236, 3),
     (598012972386208, 3), (598012972386137, 3), (598012972386048, 7),
     (598012972385990, 3), (598012972385979, 5), (598012972385696, 3),
     (598012972385488, 3), (598012972385439, 17), (598012972385295, 7),
     (598012972385252, 3), (598012972385128, 3), (598012972385084, 3),
     (598012972384933, 3)]
    (by decide +kernel) row1_175

set_option maxRecDepth 20000 in
private theorem row1_225 :
    458226106778796532376793614725514626587760976904146291668364663193601 ≤ T 1 225 :=
  long_bound (j := 154)
    [(598012972384926, 11), (598012972384822, 3), (598012972384746, 5),
     (598012972384687, 3), (598012972384662, 5), (598012972384612, 3),
     (598012972384428, 5), (598012972384423, 3), (598012972384401, 11),
     (598012972384332, 5), (598012972384220, 3), (598012972384179, 5),
     (598012972384170, 17), (598012972384108, 3), (598012972384098, 5),
     (598012972383945, 13), (598012972383902, 3), (598012972383666, 5),
     (598012972383641, 3), (598012972383640, 3), (598012972383590, 3),
     (598012972383565, 3), (598012972383549, 7), (598012972383457, 3),
     (598012972383450, 7)]
    (by decide +kernel) row1_200

set_option maxRecDepth 20000 in
private theorem row1_250 :
    15375516740479565637081319923950365219820025165119316978272400506842049937409 ≤ T 1 250 :=
  long_bound (j := 179)
    [(598012972383292, 3), (598012972383255, 7), (598012972383238, 3),
     (598012972383179, 3), (598012972382868, 11), (598012972382855, 3),
     (598012972382805, 11), (598012972382582, 3), (598012972382562, 5),
     (598012972382541, 5), (598012972382478, 5), (598012972382289, 5),
     (598012972382142, 5), (598012972382133, 5), (598012972382097, 11),
     (598012972381949, 3), (598012972381938, 7), (598012972381721, 3),
     (598012972381680, 7), (598012972381664, 3), (598012972381645, 3),
     (598012972381574, 3), (598012972381533, 5), (598012972381481, 3),
     (598012972381338, 11)]
    (by decide +kernel) row1_225

set_option maxRecDepth 20000 in
private theorem row1_275 :
    515916730931541404324710559322583854632873922342722544807035238976737957314379644929 ≤ T 1 275 :=
  long_bound (j := 204)
    [(598012972380879, 7), (598012972380823, 3), (598012972380755, 3),
     (598012972380678, 7), (598012972380665, 3), (598012972380540, 17),
     (598012972380509, 3), (598012972380426, 5), (598012972380381, 5),
     (598012972380354, 5), (598012972380347, 3), (598012972380325, 3),
     (598012972380230, 3), (598012972380187, 3), (598012972380077, 3),
     (598012972379991, 5), (598012972379901, 5), (598012972379874, 5),
     (598012972379571, 13), (598012972379565, 7), (598012972379495, 3),
     (598012972379463, 5), (598012972379385, 7), (598012972379361, 5),
     (598012972379319, 11)]
    (by decide +kernel) row1_250

set_option maxRecDepth 20000 in
private theorem row1_300 :
    17311292865631840534445425166501323972259936125805494186743762722926874685787275081094791169 ≤ T 1 300 :=
  long_bound (j := 229)
    [(598012972379307, 11), (598012972379282, 3), (598012972379250, 7),
     (598012972379246, 3), (598012972378983, 5), (598012972378890, 11),
     (598012972378846, 3), (598012972378689, 19), (598012972378309, 3),
     (598012972378172, 3), (598012972378111, 3), (598012972377975, 17),
     (598012972377775, 3), (598012972377752, 3), (598012972377660, 11),
     (598012972377629, 3), (598012972377564, 5), (598012972377375, 7),
     (598012972377361, 3), (598012972377336, 5), (598012972377042, 13),
     (598012972376964, 5), (598012972376947, 3), (598012972376925, 17),
     (598012972376802, 7)]
    (by decide +kernel) row1_275

set_option maxRecDepth 20000 in
private theorem row1_325 :
    580870599289393547343538100022907455348761220884515558990525845635351042422061218081696858710736897 ≤ T 1 325 :=
  long_bound (j := 254)
    [(598012972376577, 5), (598012972376442, 5), (598012972376348, 3),
     (598012972376073, 5), (598012972376022, 5), (598012972375995, 7),
     (598012972375823, 3), (598012972375768, 3), (598012972375755, 11),
     (598012972375726, 3), (598012972375673, 3), (598012972375557, 7),
     (598012972375452, 5), (598012972375335, 7), (598012972375074, 7),
     (598012972375060, 3), (598012972374984, 5), (598012972374855, 11),
     (598012972374681, 5), (598012972374624, 5), (598012972374542, 3),
     (598012972374510, 13), (598012972374363, 5), (598012972374324, 5),
     (598012972374192, 5)]
    (by decide +kernel) row1_300

set_option maxRecDepth 20000 in
private theorem row1_350 :
    19490783024562804153690997527754709956366795277021162570752901263285028018297453706202202737230549941747713 ≤ T 1 350 :=
  long_bound (j := 279)
    [(598012972374127, 3), (598012972373849, 3), (598012972373845, 3),
     (598012972373762, 3), (598012972373757, 5), (598012972373489, 3),
     (598012972373457, 11), (598012972373442, 5), (598012972373388, 7),
     (598012972373220, 29), (598012972373019, 5), (598012972372929, 5),
     (598012972372636, 3), (598012972372563, 5), (598012972372365, 7),
     (598012972372254, 5), (598012972372222, 3), (598012972372095, 17),
     (598012972372030, 3), (598012972371755, 3), (598012972371703, 3),
     (598012972371549, 11), (598012972371549, 5), (598012972371501, 11),
     (598012972371357, 5)]
    (by decide +kernel) row1_325

set_option maxRecDepth 20000 in
private theorem row1_375 :
    654002153621037017824405409967116796938556227472142170898510896053223792882663549432157962932310899299998622547969 ≤ T 1 375 :=
  long_bound (j := 304)
    [(598012972371270, 7), (598012972371210, 7), (598012972371119, 3),
     (598012972371088, 3), (598012972370664, 7), (598012972370559, 5),
     (598012972370480, 3), (598012972370452, 3), (598012972370189, 3),
     (598012972369813, 3), (598012972369677, 5), (598012972369470, 17),
     (598012972369341, 5), (598012972369254, 5), (598012972369191, 7),
     (598012972369135, 3), (598012972369079, 3), (598012972369000, 3),
     (598012972368779, 3), (598012972368618, 7), (598012972368533, 3),
     (598012972368504, 5), (598012972368492, 5), (598012972368471, 5),
     (598012972368239, 3)]
    (by decide +kernel) row1_350

set_option maxRecDepth 20000 in
private theorem row1_400 :
    21944670791391232364197458762411990661632551060281147961444857963051700539050123328199820519897018665688405500647922728961 ≤ T 1 400 :=
  long_bound (j := 329)
    [(598012972367934, 5), (598012972367465, 3), (598012972367443, 3),
     (598012972367349, 13), (598012972367337, 7), (598012972367294, 3),
     (598012972367172, 5), (598012972367073, 5), (598012972367002, 3),
     (598012972366824, 5), (598012972366153, 3), (598012972366103, 3),
     (598012972365768, 5), (598012972365741, 7), (598012972365738, 41),
     (598012972365665, 3), (598012972365283, 3), (598012972365041, 3),
     (598012972365016, 3), (598012972365011, 3), (598012972364907, 7),
     (598012972364867, 3), (598012972364793, 7), (598012972364541, 5),
     (598012972364440, 3)]
    (by decide +kernel) row1_375

set_option maxRecDepth 20000 in
private theorem row1_425 :
    736340963827536651976863819770352939628727100994234116754787489869685942192832729257731212874354217889339638348604032610646097921 ≤ T 1 425 :=
  long_bound (j := 354)
    [(598012972364439, 5), (598012972364355, 13), (598012972364123, 3),
     (598012972364010, 17), (598012972363556, 3), (598012972363473, 7),
     (598012972363469, 3), (598012972363360, 3), (598012972363356, 7),
     (598012972363191, 5), (598012972363158, 5), (598012972362888, 5),
     (598012972362825, 11), (598012972362690, 7), (598012972362549, 7),
     (598012972362414, 5), (598012972362290, 3), (598012972362241, 3),
     (598012972362135, 7), (598012972361898, 5), (598012972361889, 5),
     (598012972361737, 3), (598012972361241, 5), (598012972360905, 11),
     (598012972360715, 3)]
    (by decide +kernel) row1_400

set_option maxRecDepth 20000 in
private theorem row1_450 :
    24707502799407835151710818932357097033099660815679097270548911164907471780442686269681139931231621447065505842231372828640987333806522369 ≤ T 1 450 :=
  long_bound (j := 379)
    [(598012972360698, 17), (598012972360496, 3), (598012972360459, 3),
     (598012972360344, 5), (598012972360336, 3), (598012972360215, 7),
     (598012972359909, 5), (598012972359846, 13), (598012972359747, 5),
     (598012972359516, 5), (598012972359267, 17), (598012972359237, 5),
     (598012972359058, 3), (598012972358805, 19), (598012972358458, 3),
     (598012972358312, 3), (598012972358118, 7), (598012972358114, 3),
     (598012972358010, 13), (598012972357781, 3), (598012972357687, 3),
     (598012972357671, 5), (598012972357440, 13), (598012972357019, 3),
     (598012972356898, 3)]
    (by decide +kernel) row1_425

private theorem row2_0 : 17 ≤ T 2 0 := by
  unfold T start
  rw [starts_three]
  decide

set_option maxRecDepth 20000 in
private theorem row2_20 :
    14381041 ≤ T 2 20 :=
  short_bound
    [p31, p61, p113,
     p223, p443, p883,
     p1759, p3517, p7027,
     p14051, p28099, p56197,
     p112363, p224717, p449419,
     p898823, p1797641, p3595271,
     p7190537, p14381041]
    (by decide +kernel) row2_0

set_option maxRecDepth 20000 in
private theorem row2_40 :
    15079597770577 ≤ T 2 40 :=
  short_bound
    [p28762081, p57524111, p115048217,
     p230096423, p460192829, p920385623,
     p1840771223, p3681542443, p7363084867,
     p14726169707, p29452339409, p58904678813,
     p117809357593, p235618715179, p471237430351,
     p942474860693, p1884949721339, p3769899442667,
     p7539798885293, p15079597770577]
    (by decide +kernel) row2_20

set_option maxRecDepth 20000 in
private theorem row2_60 :
    15812104311807983617 ≤ T 2 60 :=
  short_bound
    [p30159195541127, p60318391082071, p120636782164109,
     p241273564328201, p482547128656399, p965094257312753,
     p1930188514625467, p3860377029250921, p7720754058501833,
     p15441508117003601, p30883016234007169, p61766032468013953,
     p123532064936027521, p247064129872046593, p494128259744091649,
     p988256519488161793, p1976513038976247809, p3953026077952376833,
     p7906052155904524289, p15812104311807983617]
    (by decide +kernel) row2_40

set_option maxRecDepth 20000 in
private theorem row2_80 :
    16580193090849709574062081 ≤ T 2 80 :=
  short_bound
    [p31624208623615541249, p63248417247228198913, p126496834494454300673,
     p252993668988906766337, p505987337977786269697, p1011974675955556810753,
     p2023949351911080067073, p4047898703822105608193, p8095797407643900837889,
     p16191594815287717789697, p32383189630575402024961, p64766379261150602723329,
     p129532758522289394286593, p259065517044577714831361, p518131034089151671566337,
     p1036262068178275425845249, p2072524136356406970286081, p4145048272712599192207361,
     p8290096545425060945461249, p16580193090849709574062081]
    (by decide +kernel) row2_60

set_option maxRecDepth 20000 in
private theorem row2_100 :
    17385592550414287848500015136769 ≤ T 2 100 :=
  short_bound
    [p33160386181697254484606977, p66320772363387568302063617, p132641544726774861726220289,
     p265283089453544225894301697, p530566178907045570835120129, p1061132357814049360228384769,
     p2122264715628050341945147393, p4244529431255889577657761793, p8489058862511673602199257089,
     p16978117725022098159189360641, p33956235450042050071681302529, p67912470900083959405874249729,
     p135824941800163415212121128961, p271649883600325423049358704641, p543299767200593425203468435457,
     p1086599534401109163313364729857, p2173199068802218326626729459713, p4346398137603833170903391272961,
     p8692796275207161938648517050369, p17385592550414287848500015136769]
    (by decide +kernel) row2_80

set_option maxRecDepth 20000 in
private theorem row2_125 :
    583363683012116752537458620358803324929 ≤ T 2 125 :=
  long_bound (j := 54)
    [(965094257311049, 3), (965094257311048, 3), (965094257311038, 5),
     (965094257311003, 3), (965094257310981, 17), (965094257310957, 5),
     (965094257310945, 7), (965094257310943, 3), (965094257310920, 3),
     (965094257310838, 3), (965094257310821, 3), (965094257310790, 3),
     (965094257310786, 7), (965094257310775, 3), (965094257310666, 5),
     (965094257310657, 11), (965094257310620, 3), (965094257310540, 11),
     (965094257310476, 3), (965094257310457, 3), (965094257310456, 17),
     (965094257310433, 3), (965094257310378, 5), (965094257310363, 5),
     (965094257310306, 11)]
    (by decide +kernel) row2_100

set_option maxRecDepth 20000 in
private theorem row2_150 :
    19574437032881392862845299877932153188764352513 ≤ T 2 150 :=
  long_bound (j := 79)
    [(965094257310298, 3), (965094257310293, 3), (965094257310264, 5),
     (965094257310260, 3), (965094257310148, 3), (965094257310143, 3),
     (965094257310124, 3), (965094257310114, 5), (965094257309986, 3),
     (965094257309924, 3), (965094257309917, 3), (965094257309912, 3),
     (965094257309890, 3), (965094257309886, 5), (965094257309874, 5),
     (965094257309834, 3), (965094257309697, 5), (965094257309615, 3),
     (965094257309608, 3), (965094257309592, 5), (965094257309530, 3),
     (965094257309510, 3), (965094257309502, 7), (965094257309441, 3),
     (965094257309407, 3)]
    (by decide +kernel) row2_125

set_option maxRecDepth 20000 in
private theorem row2_175 :
    656809116357038099332100771390750079261574650031767553 ≤ T 2 175 :=
  long_bound (j := 104)
    [(965094257309208, 5), (965094257309194, 3), (965094257309175, 11),
     (965094257308900, 3), (965094257308880, 3), (965094257308839, 5),
     (965094257308746, 7), (965094257308677, 5), (965094257308488, 5),
     (965094257308378, 3), (965094257308290, 11), (965094257308248, 7),
     (965094257308245, 23), (965094257308173, 5), (965094257308139, 3),
     (965094257308021, 3), (965094257307980, 3), (965094257307957, 11),
     (965094257307944, 3), (965094257307940, 3), (965094257307909, 7),
     (965094257307885, 7), (965094257307851, 3), (965094257307846, 5),
     (965094257307846, 5)]
    (by decide +kernel) row2_150

set_option maxRecDepth 20000 in
private theorem row2_200 :
    22038856831740624156858123426893470080693680357510183838023681 ≤ T 2 200 :=
  long_bound (j := 129)
    [(965094257307829, 3), (965094257307819, 5), (965094257307817, 3),
     (965094257307735, 7), (965094257307588, 5), (965094257307405, 11),
     (965094257307352, 3), (965094257307335, 3), (965094257307054, 5),
     (965094257307011, 3), (965094257306955, 11), (965094257306814, 7),
     (965094257306533, 3), (965094257306459, 3), (965094257306455, 3),
     (965094257306366, 3), (965094257306335, 3), (965094257306334, 5),
     (965094257306320, 3), (965094257306264, 3), (965094257306242, 3),
     (965094257306111, 3), (965094257306091, 5), (965094257306090, 3),
     (965094257306020, 3)]
    (by decide +kernel) row2_175

set_option maxRecDepth 20000 in
private theorem row2_225 :
    739501322916453699252836978602493366721110547514961444671685256019969 ≤ T 2 225 :=
  long_bound (j := 154)
    [(965094257305877, 3), (965094257305860, 13), (965094257305838, 3),
     (965094257305803, 5), (965094257305679, 3), (965094257305653, 7),
     (965094257305614, 23), (965094257305605, 23), (965094257305515, 7),
     (965094257305297, 3), (965094257305173, 5), (965094257305150, 3),
     (965094257304989, 3), (965094257304975, 11), (965094257304765, 13),
     (965094257304709, 3), (965094257304702, 5), (965094257304645, 7),
     (965094257304551, 3), (965094257304549, 5), (965094257304510, 13),
     (965094257304145, 3), (965094257304045, 29), (965094257303878, 3),
     (965094257303511, 13)]
    (by decide +kernel) row2_200

set_option maxRecDepth 20000 in
private theorem row2_250 :
    24813546853670078159143064808325291330269731412514588591133006739355484553217 ≤ T 2 250 :=
  long_bound (j := 179)
    [(965094257303506, 3), (965094257303441, 3), (965094257303364, 5),
     (965094257303264, 3), (965094257303142, 5), (965094257302961, 3),
     (965094257302873, 3), (965094257302865, 3), (965094257302821, 5),
     (965094257302788, 5), (965094257302594, 3), (965094257302505, 3),
     (965094257302441, 3), (965094257302401, 5), (965094257302323, 5),
     (965094257302317, 5), (965094257302197, 5), (965094257302185, 7),
     (965094257302177, 3), (965094257302175, 3), (965094257302171, 3),
     (965094257302080, 13), (965094257302074, 5), (965094257302055, 3),
     (965094257301951, 5)]
    (by decide +kernel) row2_225

set_option maxRecDepth 20000 in
private theorem row2_275 :
    832604470578806163434264570450139266689266822379933949014617729675162968821931704321 ≤ T 2 275 :=
  long_bound (j := 204)
    [(965094257301938, 3), (965094257301930, 11), (965094257301930, 11),
     (965094257301903, 7), (965094257301815, 3), (965094257301738, 5),
     (965094257301666, 7), (965094257301658, 3), (965094257301539, 3),
     (965094257301505, 3), (965094257301374, 3), (965094257301331, 3),
     (965094257301308, 3), (965094257301282, 7), (965094257301149, 3),
     (965094257301148, 3), (965094257301120, 13), (965094257300982, 7),
     (965094257300915, 3), (965094257300688, 7), (965094257300664, 17),
     (965094257300475, 7), (965094257300466, 11), (965094257300377, 3),
     (965094257300235, 7)]
    (by decide +kernel) row2_250

set_option maxRecDepth 20000 in
private theorem row2_300 :
    27937570090844405324204010045412214002317005051550270080875738737004600840427603611311144961 ≤ T 2 300 :=
  long_bound (j := 229)
    [(965094257300214, 5), (965094257300157, 5), (965094257300118, 7),
     (965094257299934, 3), (965094257299890, 7), (965094257299776, 7),
     (965094257299740, 7), (965094257299221, 5), (965094257299045, 3),
     (965094257299025, 3), (965094257298867, 5), (965094257298731, 3),
     (965094257298654, 5), (965094257298539, 3), (965094257298511, 3),
     (965094257298390, 11), (965094257298162, 7), (965094257297946, 7),
     (965094257297932, 3), (965094257297879, 3), (965094257297707, 3),
     (965094257297424, 5), (965094257297203, 3), (965094257297198, 3),
     (965094257297190, 11)]
    (by decide +kernel) row2_275

set_option maxRecDepth 20000 in
private theorem row2_325 :
    937429295856272348510995771023284756100716153284127506265152927892769085033241567195699345778278401 ≤ T 2 325 :=
  long_bound (j := 254)
    [(965094257297096, 3), (965094257297002, 3), (965094257296988, 3),
     (965094257296543, 3), (965094257296496, 3), (965094257296428, 11),
     (965094257296281, 5), (965094257296257, 17), (965094257296124, 3),
     (965094257296020, 7), (965094257295971, 3), (965094257295954, 5),
     (965094257295932, 3), (965094257295735, 11), (965094257295455, 3),
     (965094257295435, 13), (965094257295336, 11), (965094257295336, 5),
     (965094257295234, 13), (965094257295208, 3), (965094257295207, 5),
     (965094257295088, 3), (965094257295053, 3), (965094257295024, 5),
     (965094257294925, 7)]
    (by decide +kernel) row2_300

set_option maxRecDepth 20000 in
private theorem row2_350 :
    31454907562530247892410363660815131650802260331785444829009135056891678170195271747218023286435471717040129 ≤ T 2 350 :=
  long_bound (j := 279)
    [(965094257294878, 3), (965094257294805, 7), (965094257294622, 11),
     (965094257294606, 3), (965094257294490, 7), (965094257294456, 3),
     (965094257294323, 3), (965094257294195, 3), (965094257293878, 7),
     (965094257293524, 7), (965094257293503, 5), (965094257293316, 3),
     (965094257293303, 3), (965094257293289, 3), (965094257293092, 17),
     (965094257292927, 5), (965094257292910, 3), (965094257292888, 5),
     (965094257292844, 3), (965094257292759, 5), (965094257292631, 3),
     (965094257292449, 3), (965094257292354, 5), (965094257292285, 19),
     (965094257292258, 7)]
    (by decide +kernel) row2_325

set_option maxRecDepth 20000 in
private theorem row2_375 :
    1055451556869577208271249455263596232101990497093388562434171363607039380206364355561376987194526138000076458426369 ≤ T 2 375 :=
  long_bound (j := 304)
    [(965094257292236, 3), (965094257292225, 7), (965094257292164, 3),
     (965094257292096, 5), (965094257291990, 3), (965094257291932, 3),
     (965094257291889, 5), (965094257291805, 7), (965094257291763, 5),
     (965094257291698, 3), (965094257291637, 5), (965094257291568, 11),
     (965094257291223, 5), (965094257290867, 3), (965094257290842, 5),
     (965094257290513, 3), (965094257290325, 3), (965094257290095, 7),
     (965094257290004, 3), (965094257289817, 3), (965094257289705, 11),
     (965094257289625, 3), (965094257289444, 5), (965094257289141, 5),
     (965094257288939, 3)]
    (by decide +kernel) row2_350

set_option maxRecDepth 20000 in
private theorem row2_400 :
    35415077494153668232519615878452374006728080176193825731785165870644110729372701306476765518643721413407314264939141529601 ≤ T 2 400 :=
  long_bound (j := 329)
    [(965094257288844, 5), (965094257288811, 7), (965094257288668, 3),
     (965094257288415, 7), (965094257288194, 3), (965094257288039, 3),
     (965094257287788, 7), (965094257287745, 3), (965094257287465, 3),
     (965094257287304, 3), (965094257287267, 3), (965094257287238, 3),
     (965094257287164, 5), (965094257286956, 3), (965094257286732, 5),
     (965094257286555, 7), (965094257286387, 11), (965094257286314, 3),
     (965094257286238, 3), (965094257285958, 5), (965094257285913, 5),
     (965094257285721, 13), (965094257285715, 11), (965094257285703, 5),
     (965094257285650, 3)]
    (by decide +kernel) row2_375

set_option maxRecDepth 20000 in
private theorem row2_425 :
    1188332809547519851880390435780407778035151200709463738531969630954676145252253088091638158510325435651510167247944852878267514881 ≤ T 2 425 :=
  long_bound (j := 354)
    [(965094257285570, 3), (965094257285565, 7), (965094257285538, 5),
     (965094257285500, 3), (965094257285040, 7), (965094257284998, 11),
     (965094257284989, 7), (965094257284720, 3), (965094257284314, 5),
     (965094257284248, 19), (965094257284164, 17), (965094257284159, 3),
     (965094257284080, 17), (965094257284051, 3), (965094257283909, 7),
     (965094257283813, 5), (965094257283806, 3), (965094257283642, 5),
     (965094257283296, 3), (965094257282922, 7), (965094257282825, 3),
     (965094257282580, 13), (965094257282423, 3), (965094257282197, 3),
     (965094257281760, 3)]
    (by decide +kernel) row2_400

set_option maxRecDepth 20000 in
private theorem row2_450 :
    39873832451193210205085668615812847399799733619359873293467961103408105361875316882240302364898927880759683038517858040143607979803934721 ≤ T 2 450 :=
  long_bound (j := 379)
    [(965094257281665, 11), (965094257281583, 3), (965094257281573, 3),
     (965094257281211, 3), (965094257281138, 3), (965094257280923, 3),
     (965094257280873, 5), (965094257280611, 3), (965094257280328, 3),
     (965094257280299, 3), (965094257280109, 3), (965094257279909, 3),
     (965094257279806, 3), (965094257279804, 3), (965094257279709, 5),
     (965094257279366, 3), (965094257279272, 3), (965094257279268, 5),
     (965094257279254, 3), (965094257279187, 5), (965094257279007, 5),
     (965094257278836, 5), (965094257278705, 3), (965094257278421, 3),
     (965094257278420, 3)]
    (by decide +kernel) row2_425

private theorem row3_0 : 29 ≤ T 3 0 := by
  unfold T start
  rw [starts_four]
  decide

set_option maxRecDepth 20000 in
private theorem row3_20 :
    25659107 ≤ T 3 20 :=
  short_bound
    [p53, p103, p199,
     p397, p787, p1571,
     p3137, p6271, p12541,
     p25073, p50131, p100237,
     p200467, p400931, p801859,
     p1603711, p3207397, p6414787,
     p12829573, p25659107]
    (by decide +kernel) row3_0

set_option maxRecDepth 20000 in
private theorem row3_40 :
    26905512067913 ≤ T 3 40 :=
  short_bound
    [p51318209, p102636403, p205272803,
     p410545549, p821091083, p1642182151,
     p3284364271, p6568728541, p13137457079,
     p26274914143, p52549828271, p105099656539,
     p210199313069, p420398626129, p840797252159,
     p1681594504267, p3363189008519, p6726378016999,
     p13452756033971, p26905512067913]
    (by decide +kernel) row3_20

set_option maxRecDepth 20000 in
private theorem row3_60 :
    28212474222098546689 ≤ T 3 60 :=
  short_bound
    [p53811024135823, p107622048271613, p215244096543199,
     p430488193086323, p860976386172629, p1721952772345193,
     p3443905544690279, p6887811089380477, p13775622178760921,
     p27551244357521809, p55102488715043009, p110204977430084161,
     p220409954860162049, p440819909720321281, p881639819440642049,
     p1763279638881283073, p3526559277762527233, p7053118555525046273,
     p14106237111049420801, p28212474222098546689]
    (by decide +kernel) row3_40

set_option maxRecDepth 20000 in
private theorem row3_80 :
    29582923369902650117062657 ≤ T 3 80 :=
  short_bound
    [p56424948444196667393, p112849896888389271553, p225699793776771858433,
     p451399587553541357569, p902799175107076423681, p1805598350214149701633,
     p3611196700428293111809, p7222393400856414257153, p14444786801712610410497,
     p28889573603425187266561, p57779147206849065910273, p115558294413696319881217,
     p231116588827391297585153, p462233177654774273671169, p924466355309537809924097,
     p1848932710619048776302593, p3697865421238028833128449, p7395730842475911637368833,
     p14791461684951496857223169, p29582923369902650117062657]
    (by decide +kernel) row3_60

set_option maxRecDepth 20000 in
private theorem row3_100 :
    31019943455507800264479174819841 ≤ T 3 100 :=
  short_bound
    [p59165846739804475600404481, p118331693479603247484239873, p236663386959202921555689473,
     p473326773918398696285798401, p946653547836795743304155137, p1893307095673539809561804801,
     p3786614191346846522658521089, p7573228382693565501968220161, p15146456765386963878169018369,
     p30292913530772256498663817217, p60585827061543527834909147137, p121171654123086492719864872961,
     p242343308246171155852381126657, p484686616492341748754808832001, p969373232984672238510549237761,
     p1938746465969296063325104242689, p3877492931938589874850394800129, p7754985863877089677708242190337,
     p15509971727753981197032880078849, p31019943455507800264479174819841]
    (by decide +kernel) row3_80

set_option maxRecDepth 20000 in
private theorem row3_125 :
    1040856583321158649027065159790373109761 ≤ T 3 125 :=
  long_bound (j := 54)
    [(1721952772343732, 3), (1721952772343713, 3), (1721952772343685, 19),
     (1721952772343662, 3), (1721952772343514, 5), (1721952772343475, 11),
     (1721952772343466, 5), (1721952772343463, 5), (1721952772343415, 11),
     (1721952772343407, 3), (1721952772343400, 13), (1721952772343338, 3),
     (1721952772343336, 3), (1721952772343328, 13), (1721952772343325, 7),
     (1721952772343269, 3), (1721952772343114, 3), (1721952772343107, 3),
     (1721952772343091, 5), (1721952772343064, 5), (1721952772343064, 5),
     (1721952772343011, 3), (1721952772343009, 3), (1721952772342897, 3),
     (1721952772342895, 3)]
    (by decide +kernel) row3_100

set_option maxRecDepth 20000 in
private theorem row3_150 :
    34925351446781626251471628573286174147769008129 ≤ T 3 150 :=
  long_bound (j := 79)
    [(1721952772342812, 5), (1721952772342790, 3), (1721952772342768, 3),
     (1721952772342722, 5), (1721952772342663, 3), (1721952772342643, 3),
     (1721952772342623, 5), (1721952772342505, 3), (1721952772342440, 7),
     (1721952772342334, 3), (1721952772342254, 5), (1721952772342245, 7),
     (1721952772342167, 5), (1721952772342143, 5), (1721952772342132, 3),
     (1721952772342124, 3), (1721952772342108, 3), (1721952772341993, 5),
     (1721952772341993, 5), (1721952772341986, 3), (1721952772341978, 7),
     (1721952772341953, 3), (1721952772341912, 7), (1721952772341909, 5),
     (1721952772341883, 3)]
    (by decide +kernel) row3_125

set_option maxRecDepth 20000 in
private theorem row3_175 :
    1171900330196154322558219674362959574613639915416584193 ≤ T 3 175 :=
  long_bound (j := 104)
    [(1721952772341875, 3), (1721952772341757, 3), (1721952772341725, 3),
     (1721952772341693, 17), (1721952772341684, 7), (1721952772341679, 3),
     (1721952772341674, 3), (1721952772341433, 3), (1721952772341419, 3),
     (1721952772341337, 3), (1721952772341320, 3), (1721952772341270, 17),
     (1721952772341263, 3), (1721952772341097, 3), (1721952772341027, 5),
     (1721952772340862, 5), (1721952772340843, 3), (1721952772340839, 3),
     (1721952772340799, 5), (1721952772340745, 11), (1721952772340745, 11),
     (1721952772340673, 5), (1721952772340619, 5), (1721952772340587, 3),
     (1721952772340441, 3)]
    (by decide +kernel) row3_150

set_option maxRecDepth 20000 in
private theorem row3_200 :
    39322449940314446094220564594650894826051623012428579325607937 ≤ T 3 200 :=
  long_bound (j := 129)
    [(1721952772340385, 17), (1721952772340325, 11), (1721952772340227, 3),
     (1721952772340226, 5), (1721952772340157, 19), (1721952772340082, 5),
     (1721952772340032, 3), (1721952772340019, 13), (1721952772339968, 5),
     (1721952772339847, 3), (1721952772339762, 3), (1721952772339718, 3),
     (1721952772339662, 7), (1721952772339554, 5), (1721952772339546, 3),
     (1721952772339499, 3), (1721952772339477, 3), (1721952772339469, 3),
     (1721952772339458, 7), (1721952772339404, 7), (1721952772339339, 3),
     (1721952772339319, 3), (1721952772339263, 19), (1721952772339140, 7),
     (1721952772339129, 3)]
    (by decide +kernel) row3_175

set_option maxRecDepth 20000 in
private theorem row3_225 :
    1319442472594231568065678232110668122024648944599507545780326200508417 ≤ T 3 225 :=
  long_bound (j := 154)
    [(1721952772339034, 3), (1721952772338957, 5), (1721952772338929, 3),
     (1721952772338922, 3), (1721952772338722, 3), (1721952772338640, 3),
     (1721952772338488, 3), (1721952772338408, 5), (1721952772338402, 5),
     (1721952772338400, 3), (1721952772338366, 5), (1721952772338304, 3),
     (1721952772338182, 3), (1721952772338136, 3), (1721952772338086, 3),
     (1721952772338057, 11), (1721952772338009, 5), (1721952772337992, 3),
     (1721952772337921, 3), (1721952772337893, 3), (1721952772337874, 5),
     (1721952772337763, 13), (1721952772337760, 7), (1721952772337292, 13),
     (1721952772337232, 5)]
    (by decide +kernel) row3_200

set_option maxRecDepth 20000 in
private theorem row3_250 :
    44273142724507078257906255736309920153476339709902124613419656214044150333441 ≤ T 3 250 :=
  long_bound (j := 179)
    [(1721952772337196, 5), (1721952772337061, 5), (1721952772337020, 3),
     (1721952772336931, 3), (1721952772336846, 3), (1721952772336839, 13),
     (1721952772336680, 7), (1721952772336617, 5), (1721952772336572, 5),
     (1721952772336556, 3), (1721952772336270, 3), (1721952772336154, 3),
     (1721952772336032, 5), (1721952772335858, 5), (1721952772335613, 3),
     (1721952772335521, 3), (1721952772335387, 5), (1721952772335384, 7),
     (1721952772335255, 7), (1721952772335240, 13), (1721952772335153, 7),
     (1721952772334978, 3), (1721952772334820, 11), (1721952772334652, 5),
     (1721952772334590, 3)]
    (by decide +kernel) row3_225

set_option maxRecDepth 20000 in
private theorem row3_275 :
    1485560156973861746213586376052815724752780160751752504531575593909977635359893225473 ≤ T 3 275 :=
  long_bound (j := 204)
    [(1721952772334529, 13), (1721952772334455, 3), (1721952772334450, 3),
     (1721952772334421, 5), (1721952772334346, 5), (1721952772334235, 11),
     (1721952772334144, 3), (1721952772334131, 3), (1721952772334118, 5),
     (1721952772333960, 3), (1721952772333859, 3), (1721952772333638, 7),
     (1721952772333589, 3), (1721952772333483, 3), (1721952772333337, 3),
     (1721952772333263, 7), (1721952772333209, 7), (1721952772332934, 3),
     (1721952772332662, 3), (1721952772332606, 5), (1721952772332588, 5),
     (1721952772332574, 3), (1721952772332566, 3), (1721952772332517, 3),
     (1721952772332381, 5)]
    (by decide +kernel) row3_250

set_option maxRecDepth 20000 in
private theorem row3_300 :
    49847127269030178943570959536506306726333482633519993681893630993307993149696328717763084289 ≤ T 3 300 :=
  long_bound (j := 229)
    [(1721952772332108, 5), (1721952772332045, 19), (1721952772332018, 7),
     (1721952772332008, 3), (1721952772332004, 3), (1721952772332000, 11),
     (1721952772331980, 3), (1721952772331954, 3), (1721952772331815, 3),
     (1721952772331787, 5), (1721952772331773, 3), (1721952772331723, 3),
     (1721952772331682, 19), (1721952772331492, 3), (1721952772331478, 7),
     (1721952772331439, 7), (1721952772331430, 7), (1721952772331369, 3),
     (1721952772331331, 5), (1721952772331034, 7), (1721952772330909, 3),
     (1721952772330797, 5), (1721952772330780, 3), (1721952772330583, 3),
     (1721952772330357, 3)]
    (by decide +kernel) row3_275

set_option maxRecDepth 20000 in
private theorem row3_325 :
    1672592042341992641655292163521483387851082522129999518306398090877379870854593605440359571388366849 ≤ T 3 325 :=
  long_bound (j := 254)
    [(1721952772330340, 3), (1721952772330312, 3), (1721952772330269, 7),
     (1721952772330183, 3), (1721952772330149, 5), (1721952772330116, 5),
     (1721952772330086, 5), (1721952772329810, 7), (1721952772329780, 7),
     (1721952772329771, 5), (1721952772329675, 11), (1721952772329618, 5),
     (1721952772329599, 3), (1721952772329441, 5), (1721952772329330, 11),
     (1721952772329319, 3), (1721952772329227, 3), (1721952772329117, 5),
     (1721952772329083, 3), (1721952772328944, 3), (1721952772328664, 5),
     (1721952772328647, 3), (1721952772328559, 7), (1721952772328380, 3),
     (1721952772328271, 11)]
    (by decide +kernel) row3_300

set_option maxRecDepth 20000 in
private theorem row3_350 :
    56122875948344016626719070284095132502601679114591403582794954479324429999934427671938137959633881248301057 ≤ T 3 350 :=
  long_bound (j := 279)
    [(1721952772328023, 3), (1721952772327950, 7), (1721952772327662, 19),
     (1721952772327601, 3), (1721952772327390, 3), (1721952772327215, 11),
     (1721952772327075, 3), (1721952772326879, 5), (1721952772326382, 3),
     (1721952772326129, 11), (1721952772325902, 3), (1721952772325886, 7),
     (1721952772325760, 7), (1721952772325696, 3), (1721952772325422, 3),
     (1721952772325157, 5), (1721952772325092, 3), (1721952772324800, 11),
     (1721952772324479, 5), (1721952772324325, 3), (1721952772324086, 5),
     (1721952772323869, 3), (1721952772323864, 5), (1721952772323620, 3),
     (1721952772323316, 3)]
    (by decide +kernel) row3_325

set_option maxRecDepth 20000 in
private theorem row3_375 :
    1883171224648332866913591800717271300189879097932600486555484602659450297037457861178727931342062084252742180667393 ≤ T 3 375 :=
  long_bound (j := 304)
    [(1721952772323153, 5), (1721952772322980, 3), (1721952772322739, 5),
     (1721952772322497, 3), (1721952772322340, 7), (1721952772322214, 5),
     (1721952772322000, 3), (1721952772321740, 13), (1721952772321670, 3),
     (1721952772321632, 7), (1721952772321602, 5), (1721952772321432, 3),
     (1721952772321266, 5), (1721952772321258, 3), (1721952772320981, 11),
     (1721952772320970, 3), (1721952772320585, 19), (1721952772320552, 7),
     (1721952772320140, 3), (1721952772319833, 3), (1721952772319703, 5),
     (1721952772319394, 5), (1721952772319322, 5), (1721952772318942, 3),
     (1721952772318916, 3)]
    (by decide +kernel) row3_350

set_option maxRecDepth 20000 in
private theorem row3_400 :
    63188740801675140687155133620851885742413589386527706582933327579914843768788252308402691957014164660404742659609104220161 ≤ T 3 400 :=
  long_bound (j := 329)
    [(1721952772318567, 3), (1721952772318304, 3), (1721952772318255, 3),
     (1721952772318161, 5), (1721952772318137, 7), (1721952772318121, 3),
     (1721952772317870, 13), (1721952772317843, 5), (1721952772317445, 3),
     (1721952772317165, 11), (1721952772317133, 3), (1721952772317036, 5),
     (1721952772316875, 3), (1721952772316664, 5), (1721952772316401, 3),
     (1721952772316270, 3), (1721952772316268, 5), (1721952772316039, 3),
     (1721952772315753, 3), (1721952772315661, 3), (1721952772315255, 3),
     (1721952772315104, 5), (1721952772315075, 3), (1721952772315049, 3),
     (1721952772314990, 7)]
    (by decide +kernel) row3_375

set_option maxRecDepth 20000 in
private theorem row3_425 :
    2120262306391136712976785931642699199404664388065549137588803563036754080281028585450437241356271342720930643937277361271078912001 ≤ T 3 425 :=
  long_bound (j := 354)
    [(1721952772314884, 3), (1721952772314852, 5), (1721952772314825, 11),
     (1721952772314489, 5), (1721952772314365, 3), (1721952772314328, 3),
     (1721952772314185, 3), (1721952772314120, 7), (1721952772313930, 3),
     (1721952772313832, 5), (1721952772313768, 3), (1721952772313743, 3),
     (1721952772313576, 3), (1721952772313487, 5), (1721952772313469, 11),
     (1721952772312945, 3), (1721952772312791, 7), (1721952772312546, 3),
     (1721952772312533, 5), (1721952772312417, 3), (1721952772312187, 3),
     (1721952772312026, 5), (1721952772311998, 3), (1721952772311993, 5),
     (1721952772311500, 3)]
    (by decide +kernel) row3_400

set_option maxRecDepth 20000 in
private theorem row3_450 :
    71144197381792687686397616486134100602789731221811694862311440000260469600740969054831444835442045348163836294649211768783344846178877441 ≤ T 3 450 :=
  long_bound (j := 379)
    [(1721952772311450, 13), (1721952772310561, 3), (1721952772310478, 5),
     (1721952772310397, 5), (1721952772310358, 17), (1721952772310334, 13),
     (1721952772310220, 13), (1721952772310166, 7), (1721952772309861, 3),
     (1721952772309605, 7), (1721952772309513, 3), (1721952772309392, 5),
     (1721952772309372, 3), (1721952772309278, 5), (1721952772309212, 7),
     (1721952772308800, 3), (1721952772308451, 3), (1721952772308314, 3),
     (1721952772308238, 3), (1721952772308029, 3), (1721952772307898, 11),
     (1721952772307469, 11), (1721952772307458, 3), (1721952772307439, 5),
     (1721952772307340, 11)]
    (by decide +kernel) row3_425

end A229607Lower

open A229607Lower in
theorem OMA.solution : OMA.R_oeis_a229607_R1.H1 := by
  intro i
  fin_cases i
  · change (0.303976 : ℝ) ≤ (T 0 450 : ℝ) / 2^451 * (1 - 201/10000000000)
    calc
      _ ≤ (1767534827676118618526972301271521635379249412202488575496998597225546960821145424072576163761265484787395861499368607933475056424845313 : ℝ) / 2^451 * (1 - 201/10000000000) := by
        rw [show (451 : ℕ) = 11 * 41 by decide, pow_mul]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_right (by exact_mod_cast row0_450) (by positivity)
  · change (4.249137 : ℝ) ≤ (T 1 450 : ℝ) / 2^451 * (1 - 201/10000000000)
    calc
      _ ≤ (24707502799407835151710818932357097033099660815679097270548911164907471780442686269681139931231621447065505842231372828640987333806522369 : ℝ) / 2^451 * (1 - 201/10000000000) := by
        rw [show (451 : ℕ) = 11 * 41 by decide, pow_mul]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_right (by exact_mod_cast row1_450) (by positivity)
  · change (6.857407 : ℝ) ≤ (T 2 450 : ℝ) / 2^451 * (1 - 201/10000000000)
    calc
      _ ≤ (39873832451193210205085668615812847399799733619359873293467961103408105361875316882240302364898927880759683038517858040143607979803934721 : ℝ) / 2^451 * (1 - 201/10000000000) := by
        rw [show (451 : ℕ) = 11 * 41 by decide, pow_mul]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_right (by exact_mod_cast row2_450) (by positivity)
  · change (12.235210 : ℝ) ≤ (T 3 450 : ℝ) / 2^451 * (1 - 201/10000000000)
    calc
      _ ≤ (71144197381792687686397616486134100602789731221811694862311440000260469600740969054831444835442045348163836294649211768783344846178877441 : ℝ) / 2^451 * (1 - 201/10000000000) := by
        rw [show (451 : ℕ) = 11 * 41 by decide, pow_mul]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_right (by exact_mod_cast row3_450) (by positivity)

