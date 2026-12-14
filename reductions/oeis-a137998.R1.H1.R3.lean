import OMAReductions.R_oeis_a137998_R1

-- Reduction oeis-a137998.R1.H1.R3 of step oeis-a137998.R1.H1
-- Credit: @Eloitor

/-!
# A137998, exponents congruent to 4 modulo 625

* `finite_range` proves that every such exponent below 5^15, except 4, has
  a witness in the last 38 digits. The kernel tests a tree of residues,
  starting at 4 and extending by one base-five digit at each level.
* `sparse` bounds the number surviving a suffix test at any scale.
  In positions 5 through d+5 the only possible pairs are {0,6}, {3,5}
  and {7,9}. The first pair is forced by the suffix 65536. A word of
  length d over {0,1,2} describes the remaining pairs. Each pair has
  one digit of each possible residue modulo 4 for its parity. Knowing
  the next parity therefore recovers the current digit by `carry`.
* `exceptional_count` gives an unconditional sublinear bound on possible
  exceptions through any N. The final reduction asks for a digit above
  the reconstructed suffix in each of two families, indexed by the last
  parity bit. The discrete logarithm determines at most one exponent in
  the interval for each word and bit.

The suffix approach builds on the parent reduction and the growing
suffix sieve in oeis-a137998.R2. The pairing and counting arguments
apply at arbitrary precision.
-/

namespace OMA.R_oeis_a137998_R1_H1_R3

-- Adapted from @IvanWest33's exponent_unique.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a137998.R2.lean#L33-L41 (via LTS Wiki)
lemma order16 (k : ℕ) : orderOf (16 : ZMod (5^(k+1))) = 5^k := by
  convert ZMod.orderOf_one_add_mul_prime (p:=5) (by decide) (by decide) 3 (by decide) k using 2
  norm_num

lemma unique_exponent (k : ℕ) {n m : ℕ} (hn : n < 5^k) (hm : m < 5^k)
    (eq : 16^n ≡ 16^m [MOD 5^(k+1)]) : n = m := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  push_cast at h
  exact pow_injOn_Iio_orderOf (x := (16 : ZMod (5^(k+1))))
    (by simpa [order16] using hn) (by simpa [order16] using hm) h

lemma two_dvd {n w : ℕ} (hw : w ≤ 4*n) : 2^w ∣ 16^n := by
  rw [show 16 = 2^4 by decide, ← pow_mul]
  exact pow_dvd_pow 2 hw

lemma periodic (j r q : ℕ) (h : j+1 ≤ 4*r) :
    16^(r + 5^j*q) ≡ 16^r [MOD 10^(j+1)] := by
  rw [show 10 = 2*5 by decide, mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide))).mp
  constructor
  · exact (Nat.modEq_zero_iff_dvd.mpr (two_dvd (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr (two_dvd h)).symm
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hz := pow_orderOf_eq_one (16 : ZMod (5^(j+1)))
    rw [order16] at hz
    push_cast
    rw [pow_add _ r (5^j*q), pow_mul, hz, one_pow, mul_one]

lemma digit_mod (x i w : ℕ) (hi : i < w) :
    x % 10^w / 10^i % 10 = x / 10^i % 10 := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 hi), pow_succ, Nat.mod_mul_right_div_self]

lemma multiplier (i : ℕ) :
    Nat.iterate (fun x : ℕ => x^5 % 10^38) i (16^625 % 10^38) =
    16^(5^(4+i)) % 10^38 := by
  induction i with
  | zero => rw [Function.iterate_zero_apply, show 5^(4+0) = 625 by decide]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ,
      Nat.add_succ 4 i]

lemma hit_sound : ∀ d : ℕ, d < 10 → ((278 >>> d) % 2 == 1) = true →
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  decide +kernel

/- All 5^11 extensions of the starting residue are tested in the kernel.
At depth i, a hit in position 5+i prunes the entire branch. -/
set_option maxHeartbeats 6000000 in
lemma finite_certificate :
    let M : ℕ := 10^38
    let hit := fun (i v : ℕ) => (278 >>> (v / 10^i % 10)) % 2 == 1
    let layer := fun (i : ℕ) (f : ℕ → Bool) (v : ℕ) =>
      let z := Nat.iterate (fun x => x^5 % M) i (16^625 % M)
      let g := fun x => hit (5+i) x || f x
      g v && g (v*z % M) && g (v*(z^2%M) % M) &&
        g (v*(z^3%M) % M) && g (v*(z^4%M) % M)
    let term := fun (v : ℕ) => v == 65536 || (List.range 22).any (fun j => hit (16+j) v)
    (List.range 11).foldr layer term 65536 = true := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem finite_range (n : ℕ) (hn : n % 625 = 4) (hne : n ≠ 4) (lt : n < 5^15) :
    ∃ k < 38, (16^n / 10^k) % 10 = 1 ∨ (16^n / 10^k) % 10 = 2 ∨
      (16^n / 10^k) % 10 = 4 ∨ (16^n / 10^k) % 10 = 8 := by
  by_contra absent
  have miss (k : ℕ) (hk : k < 38) : ¬ ((16^n / 10^k) % 10 = 1 ∨ (16^n / 10^k) % 10 = 2 ∨
      (16^n / 10^k) % 10 = 4 ∨ (16^n / 10^k) % 10 = 8) :=
    fun h => absent ⟨k, hk, h⟩
  let M : ℕ := 10^38
  let hit := fun (i v : ℕ) => (278 >>> (v / 10^i % 10)) % 2 == 1
  let layer := fun (i : ℕ) (f : ℕ → Bool) (v : ℕ) =>
    let z := Nat.iterate (fun x => x^5 % M) i (16^625 % M)
    let g := fun x => hit (5+i) x || f x
    g v && g (v*z % M) && g (v*(z^2%M) % M) &&
      g (v*(z^3%M) % M) && g (v*(z^4%M) % M)
  let term := fun (v : ℕ) => v == 65536 || (List.range 22).any (fun j => hit (16+j) v)
  have noHit (j r q : ℕ) (hj : j ≤ 15) (hr : 4 ≤ r) (he : n = r + 5^j*q) :
      hit j (16^r % M) ≠ true := by
    intro ht
    have e : 16^n % 10^(j+1) = 16^r % 10^(j+1) := by
      rw [he]
      exact periodic j r q (by omega)
    apply miss j (by omega)
    rw [← digit_mod _ j (j+1) (by omega), e, digit_mod _ j (j+1) (by omega),
      ← digit_mod _ j 38 (by omega)]
    exact hit_sound _ (Nat.mod_lt _ (by decide)) ht
  have descend (k i r q : ℕ) (len : i+k = 11) (hr : 4 ≤ r)
      (he : n = r + 5^(4+i)*q) (hq : q < 5^k)
      (ok : (List.range k).foldr (fun j => layer (i+j)) term (16^r % M) = true) :
      False := by
    induction k generalizing i r q with
    | zero =>
      have : q = 0 := by omega
      rw [this, mul_zero, add_zero] at he
      subst r
      change term (16^n % M) = true at ok
      rcases Bool.or_eq_true_iff.mp ok with eq | top
      · have e : 16^n ≡ 16^4 [MOD 10^38] := by
          exact (beq_iff_eq.mp eq : 16^n % M = 65536).trans (by decide)
        exact hne (unique_exponent 15 lt (by decide)
          (e.of_dvd (dvd_trans (Nat.pow_dvd_pow 5 (show 15+1 ≤ 38 by decide))
            (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _))))
      · obtain ⟨j,hj,h⟩ := List.any_eq_true.mp top
        rw [List.mem_range] at hj
        apply miss (16+j) (by omega)
        rw [← digit_mod _ (16+j) 38 (by omega)]
        exact hit_sound _ (Nat.mod_lt _ (by decide)) h
    | succ k ih =>
      let f := (List.range k).foldr (fun j => layer (i+1+j)) term
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero] at ok
      rw [show (fun j : ℕ => layer (i+j.succ)) = (fun j => layer (i+1+j)) by
        funext j; rw [show i+j.succ = i+1+j by omega]] at ok
      have step : layer i f (16^r % M) = true := ok
      let z := Nat.iterate (fun x : ℕ => x^5 % M) i (16^625 % M)
      let g := fun x => hit (5+i) x || f x
      let v := 16^r % M
      have branch (a : ℕ) (ha : a < 5) : g (v * (z^a % M) % M) = true := by
        change (g v && g (v*z % M) && g (v*(z^2%M) % M) &&
          g (v*(z^3%M) % M) && g (v*(z^4%M) % M)) = true at step
        simp only [Bool.and_eq_true] at step
        interval_cases a
        · rw [pow_zero, Nat.mul_mod_mod, mul_one]
          simpa only [v, Nat.mod_mod] using step.1.1.1.1
        · rw [pow_one, Nat.mul_mod_mod]
          exact step.1.1.1.2
        · exact step.1.1.2
        · exact step.1.2
        · exact step.2
      let r' := r + 5^(4+i)*(q%5)
      have hr' : 4 ≤ r' := hr.trans (Nat.le_add_right _ _)
      have next : n = r' + 5^(4+(i+1))*(q/5) := by
        rw [he, show 4+(i+1) = 4+i+1 by omega, pow_succ]
        dsimp only [r']
        rw [add_assoc, mul_assoc (5^(4+i)) 5, ← mul_add, Nat.mod_add_div]
      have h := branch (q%5) (Nat.mod_lt _ (by decide))
      have val : v * (z^(q%5) % M) % M = 16^r' % M := by
        dsimp only [v, z, M, r']
        rw [multiplier, ← Nat.pow_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_mul, ← pow_add]
      rw [val] at h
      rcases Bool.or_eq_true_iff.mp h with win | cont
      · apply noHit (5+i) r' (q/5) (by omega) hr' _ win
        rwa [show 5+i = 4+(i+1) by omega]
      · rw [pow_succ] at hq
        exact ih (i+1) r' (q/5) (by omega) hr' next (by omega) cont
  apply descend 11 0 4 (n/625) (by decide) (by decide)
  · omega
  · omega
  · simp only [Nat.zero_add]
    exact finite_certificate


/-- The suffix divided by the known power of two determines the next
quotient modulo four, since 5^j is one modulo four. -/
lemma carry (x j : ℕ) (h : 2^(j+2) ∣ x) :
    (x % 10^j / 2^j + x / 10^j) % 4 = 0 := by
  have dv : 2^j ∣ x % 10^j :=
    (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) j)).mpr
      ((Nat.pow_dvd_pow 2 (show j ≤ j+2 by omega)).trans h)
  have e : 2^j * (x % 10^j / 2^j + 5^j * (x / 10^j)) = x := by
    rw [mul_add, Nat.mul_div_cancel' dv, ← mul_assoc, ← mul_pow]
    exact Nat.mod_add_div x (10^j)
  have u : 4 ∣ x % 10^j / 2^j + 5^j * (x / 10^j) := by
    apply (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^j)).mp
    rw [e, show 2^j * 4 = 2^(j+2) by rw [pow_add]; rfl]
    exact h
  have five : 5^j ≡ 1 [MOD 4] := by
    simpa only [one_pow] using (show 5 ≡ 1 [MOD 4] by decide).pow j
  have mod := (five.mul_right (x / 10^j)).add_left (x % 10^j / 2^j)
  rw [one_mul] at mod
  exact mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr u)


lemma selector_table : ∀ c < 4, ∀ y < 20, (c+y)%4 = 0 →
    (y%10 ≠ 1 ∧ y%10 ≠ 2 ∧ y%10 ≠ 4 ∧ y%10 ≠ 8) →
    let t := if y%10%2 = 0 then 0 else if y%10 < 6 then 1 else 2
    let a := if t = 0 then 0 else if t = 1 then 3 else 7
    let b := if t = 0 then 6 else a+2
    (if (c + a + (if y/10%2 = 0 then 0 else 2)) % 4 = 0 then a else b) = y % 10 := by
  intro c hc y hy
  interval_cases c <;> interval_cases y <;> decide +kernel

/-- Once we know the parity of the following digit, the residue modulo
four selects one member of the current pair. -/
lemma select_digit (y c : ℕ) (hc : (c+y)%4 = 0)
    (hy : y%10 ≠ 1 ∧ y%10 ≠ 2 ∧ y%10 ≠ 4 ∧ y%10 ≠ 8) :
    let t := if y%10%2 = 0 then 0 else if y%10 < 6 then 1 else 2
    let a := if t = 0 then 0 else if t = 1 then 3 else 7
    let b := if t = 0 then 6 else a+2
    (if (c + a + (if y/10%10%2 = 0 then 0 else 2)) % 4 = 0 then a else b) = y % 10 := by
  have h := selector_table (c%4) (Nat.mod_lt _ (by decide)) (y%20) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod_of_dvd _ (show 4 ∣ 20 by decide),
    ← Nat.add_mod] at h
  simp only [Nat.mod_mod_of_dvd _ (show 10 ∣ 20 by decide),
    show y%20/10 = y/10%2 from Nat.mod_mul_right_div_self y 10 2, Nat.mod_mod] at h
  simpa only [add_assoc, Nat.mod_add_mod, Nat.mod_mod_of_dvd (y/10) (show 2 ∣ 10 by decide)]
    using h hc hy


lemma encode (x d : ℕ) (init : x % 10^5 = 65536) (hd : 2^(d+7) ∣ x)
    (miss : ∀ k < d+6, ¬ ((x / 10^k) % 10 = 1 ∨ (x / 10^k) % 10 = 2 ∨
      (x / 10^k) % 10 = 4 ∨ (x / 10^k) % 10 = 8)) :
    ∃ w : List ℕ, w.length = d ∧ (∀ a ∈ w, a < 3) ∧ ∃ B : ℕ, (B = 0 ∨ B = 1) ∧
    let t := fun i : ℕ => ((0 :: w)[i]?).getD B
    let step := fun (s i : ℕ) =>
      let j := 5+i
      let a := if t i = 0 then 0 else if t i = 1 then 3 else 7
      let b := if t i = 0 then 6 else a+2
      let p := if t (i+1) = 0 then 0 else 2
      s + 10^j * (if (s / 2^j + a + p) % 4 = 0 then a else b)
    let suffix := (List.range (d+1)).foldl step 65536
    suffix = x % 10^(d+6) := by
  let digit := fun i : ℕ => x / 10^(5+i) % 10
  let code := fun i => if digit i % 2 = 0 then 0 else if digit i < 6 then 1 else 2
  let w := (List.range d).map (fun i => code (i+1))
  let B := if digit (d+1) % 2 = 0 then 0 else 1
  have hw : w.length = d := by simp [w]
  refine ⟨w, hw, ?_, B, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    dsimp only [code]
    split_ifs <;> decide
  · dsimp only [B]
    split <;> simp
  let t := fun i : ℕ => ((0 :: w)[i]?).getD B
  let step := fun (s i : ℕ) =>
    let j := 5+i
    let a := if t i = 0 then 0 else if t i = 1 then 3 else 7
    let b := if t i = 0 then 6 else a+2
    let p := if t (i+1) = 0 then 0 else 2
    s + 10^j * (if (s / 2^j + a + p) % 4 = 0 then a else b)
  have hc (j : ℕ) (hj : j ≤ 5+d) : (x % 10^j / 2^j + x / 10^j) % 4 = 0 :=
    carry x j ((Nat.pow_dvd_pow 2 (show j+2 ≤ d+7 by omega)).trans hd)
  have ht (i : ℕ) (hi : i ≤ d) : t i = code i := by
    cases i with
    | zero =>
      have c := hc 5 (by omega)
      rw [init] at c
      have even : digit 0 % 2 = 0 := by
        dsimp only [digit, Nat.add_zero]
        omega
      change 0 = code 0
      simp only [code, even, if_true]
    | succ i =>
      dsimp only [t, w]
      rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
  have hp (i : ℕ) (hi : i ≤ d) : t (i+1) = 0 ↔ digit (i+1) % 2 = 0 := by
    rcases hi.eq_or_lt with rfl | lt
    · dsimp only [t]
      rw [List.getElem?_cons_succ, List.getElem?_eq_none (by omega)]
      change B = 0 ↔ _
      simp [B]
    · rw [ht (i+1) lt]
      by_cases h : digit (i+1) % 2 = 0
      · simp [code, h]
      · simp [code, h]
        split <;> decide
  have loop (m : ℕ) (hm : m ≤ d+1) :
      (List.range m).foldl step 65536 = x % 10^(5+m) := by
    induction m with
    | zero => exact init.symm
    | succ i ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        Nat.add_succ 5 i, pow_succ 10 (5+i), Nat.mod_mul]
      have h := select_digit _ _ (hc (5+i) (by omega)) (by
        have := miss (5+i) (by omega)
        tauto)
      have nxt : digit (i+1) = x / 10^(5+i) / 10 % 10 := by
        dsimp only [digit]
        rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.add_succ]
      dsimp only [step]
      rw [ht i (by omega), if_congr (hp i (by omega)) rfl rfl, nxt]
      exact congrArg (fun u => x % 10^(5+i) + 10^(5+i)*u) h
  rw [show d+6 = 5+(d+1) by omega]
  exact loop (d+1) le_rfl


lemma ternary_words (d : ℕ) :
    ∃ W : Finset (List ℕ), W.card ≤ 3^d ∧
      ∀ w : List ℕ, w.length = d → (∀ a ∈ w, a < 3) → w ∈ W := by
  induction d with
  | zero =>
    refine ⟨{[]}, by simp, ?_⟩
    intro w hw _
    simp [List.length_eq_zero_iff.mp hw]
  | succ d ih =>
    obtain ⟨W, size, mem⟩ := ih
    refine ⟨((Finset.range 3) ×ˢ W).image (fun p => p.1 :: p.2), ?_, ?_⟩
    · apply Finset.card_image_le.trans
      rw [Finset.card_product, Finset.card_range, pow_succ']
      exact Nat.mul_le_mul_left 3 size
    · rintro (_ | ⟨a,w⟩) hw ha
      · simp at hw
      refine Finset.mem_image.mpr ⟨(a,w), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_range.mpr (ha a (by simp))
      · exact mem w (by simpa using hw) (fun b hb => ha b (List.mem_cons_of_mem _ hb))

/-- Unconditional bound at each scale. Of the 4 * 5^d exponents in this
progression and interval, at most 2 * 3^d avoid all four digits in their
last d+6 positions. This estimate does not need the tail hypotheses. -/
theorem sparse (d : ℕ) (S : Finset ℕ)
    (bounds : ∀ n ∈ S, 5^(d+4) ≤ n ∧ n < 5^(d+5) ∧ n % 625 = 4)
    (miss : ∀ n ∈ S, ∀ k < d+6, ¬ ((16^n / 10^k) % 10 = 1 ∨ (16^n / 10^k) % 10 = 2 ∨
      (16^n / 10^k) % 10 = 4 ∨ (16^n / 10^k) % 10 = 8)) : S.card ≤ 2 * 3^d := by
  obtain ⟨W, size, mem⟩ := ternary_words d
  let suffix := fun n : ℕ => 16^n % 10^(d+6)
  have inj : Set.InjOn suffix (↑S : Set ℕ) := by
    intro n hn m hm he
    apply unique_exponent (d+5) (bounds n hn).2.1 (bounds m hm).2.1
    exact Nat.ModEq.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) (d+6))
      (show 16^n ≡ 16^m [MOD 10^(d+6)] from he)
  let decode := fun p : ℕ × List ℕ =>
    let B := p.1
    let w := p.2
    let t := fun i : ℕ => ((0 :: w)[i]?).getD B
    let step := fun (s i : ℕ) =>
      let j := 5+i
      let a := if t i = 0 then 0 else if t i = 1 then 3 else 7
      let b := if t i = 0 then 6 else a+2
      let p := if t (i+1) = 0 then 0 else 2
      s + 10^j * (if (s / 2^j + a + p) % 4 = 0 then a else b)
    (List.range (d+1)).foldl step 65536
  rw [← Finset.card_image_of_injOn inj]
  refine le_trans (b := ((Finset.range 2) ×ˢ W).card) (Finset.card_le_card_of_surjOn decode ?_) ?_
  · intro s hs
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨lo, _, hn4⟩ := bounds n hn
    have grow : d+4 < 5^(d+4) := Nat.lt_pow_self (by decide : 1 < 5)
    have init : 16^n % 10^5 = 65536 := by
      rw [show n = 4 + 5^4*(n/625) by omega]
      exact Eq.trans (periodic 4 4 (n/625) (by decide)) (by decide)
    obtain ⟨w, hw, hw3, B, hb, he⟩ :=
      encode _ d init (two_dvd (by omega)) (miss n hn)
    exact ⟨(B,w), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), mem w hw hw3⟩, he⟩
  · rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left 2 size


/-- A power saving for every cutoff N. The inequality 3^19 < 5^13
gives the exponent 13/19 without real logarithms. -/
theorem exceptional_count (N : ℕ) (S : Finset ℕ)
    (bounds : ∀ n ∈ S, n ≤ N ∧ n % 625 = 4 ∧ n ≠ 4)
    (miss : ∀ n ∈ S, ∀ k : ℕ, ¬ ((16^n / 10^k) % 10 = 1 ∨ (16^n / 10^k) % 10 = 2 ∨
      (16^n / 10^k) % 10 = 4 ∨ (16^n / 10^k) % 10 = 8)) :
    S.card ^ 19 * 5^39 ≤ N^13 := by
  have large (n : ℕ) (hn : n ∈ S) : 5^15 ≤ n := by
    by_contra! h
    obtain ⟨k, _, hit⟩ := finite_range n (bounds n hn).2.1 (bounds n hn).2.2 h
    exact miss n hn k hit
  rcases S.eq_empty_or_nonempty with h | ⟨n, hn⟩
  · simp [h]
  have low := (large n hn).trans (bounds n hn).1
  have total (d : ℕ) (T : Finset ℕ) (sub : T ⊆ S)
      (lt : ∀ a ∈ T, a < 5^(d+4)) : T.card < 3^d := by
    induction d generalizing T with
    | zero =>
      have : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have := large a (sub ha)
        have := lt a ha
        omega
      simp [this]
    | succ d ih =>
      let P := fun a : ℕ => a < 5^(d+4)
      have left := ih (T.filter P) (fun _ ha => sub (Finset.mem_filter.mp ha).1)
        (fun _ ha => (Finset.mem_filter.mp ha).2)
      have right : (T.filter (fun a => ¬ P a)).card ≤ 2*3^d := by
        apply sparse d
        · intro a ha
          obtain ⟨hat,hp⟩ := Finset.mem_filter.mp ha
          exact ⟨le_of_not_gt hp, by rw [show d+5 = d+1+4 by omega]; exact lt a hat,
            (bounds a (sub hat)).2.1⟩
        · intro a ha k _
          exact miss a (sub (Finset.mem_filter.mp ha).1) k
      rw [pow_succ 3 d, ← Finset.card_filter_add_card_filter_not P]
      omega
  let d := Nat.log 5 N - 3
  have lg : 15 ≤ Nat.log 5 N := Nat.le_log_of_pow_le (by decide) low
  have ct : S.card < 3^d := by
    apply total d S (Finset.Subset.refl _)
    intro a ha
    rw [show d+4 = Nat.log 5 N + 1 by dsimp [d]; omega]
    exact (bounds a ha).1.trans_lt (Nat.lt_pow_succ_log_self (by decide) N)
  have size : 5^(d+3) ≤ N := by
    rw [show d+3 = Nat.log 5 N by dsimp [d]; omega]
    exact Nat.pow_log_le_self _ (by omega)
  calc
    _ ≤ (3^d)^19 * 5^39 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ct.le _)
    _ = (3^19)^d * 5^39 := by rw [← pow_mul, mul_comm d 19, pow_mul]
    _ ≤ (5^13)^d * 5^39 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = (5^(d+3))^13 := by rw [← pow_mul, ← pow_add, ← pow_mul]; ring_nf
    _ ≤ N^13 := Nat.pow_le_pow_left size _

/-- Suffixes for which the next digit is even. -/
def H1 : Prop :=
  ∀ d ≥ 11, ∀ w : List ℕ, w.length = d → (∀ a ∈ w, a < 3) →
    let t := fun i : ℕ => ((0 :: w)[i]?).getD 0
    let step := fun (s i : ℕ) =>
      let j := 5+i
      let a := if t i = 0 then 0 else if t i = 1 then 3 else 7
      let b := if t i = 0 then 6 else a+2
      let p := if t (i+1) = 0 then 0 else 2
      s + 10^j * (if (s / 2^j + a + p) % 4 = 0 then a else b)
    let suffix := (List.range (d+1)).foldl step 65536
    ∀ h : ∃ m : ℕ, 16^m ≡ suffix [MOD 5^(d+6)],
      let n := Nat.find h
      5^(d+4) ≤ n → ∃ k : ℕ, 16^n / 10^(d+6) / 10^k % 10 ∈ ([1,2,4,8] : List ℕ)

/-- Suffixes for which the next digit is odd. -/
def H2 : Prop :=
  ∀ d ≥ 11, ∀ w : List ℕ, w.length = d → (∀ a ∈ w, a < 3) →
    let t := fun i : ℕ => ((0 :: w)[i]?).getD 1
    let step := fun (s i : ℕ) =>
      let j := 5+i
      let a := if t i = 0 then 0 else if t i = 1 then 3 else 7
      let b := if t i = 0 then 6 else a+2
      let p := if t (i+1) = 0 then 0 else 2
      s + 10^j * (if (s / 2^j + a + p) % 4 = 0 then a else b)
    let suffix := (List.range (d+1)).foldl step 65536
    ∀ h : ∃ m : ℕ, 16^m ≡ suffix [MOD 5^(d+6)],
      let n := Nat.find h
      5^(d+4) ≤ n → ∃ k : ℕ, 16^n / 10^(d+6) / 10^k % 10 ∈ ([1,2,4,8] : List ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a137998_R1.H1 := by
  intro even odd n hn hne
  by_contra miss
  rw [not_exists] at miss
  by_cases small : n < 5^15
  · obtain ⟨k, _, hit⟩ := finite_range n hn hne small
    exact miss k hit
  let d := Nat.log 5 n - 4
  have lg : 15 ≤ Nat.log 5 n := Nat.le_log_of_pow_le (by decide) (by omega)
  have hd : 11 ≤ d := by dsimp [d]; omega
  have lo : 5^(d+4) ≤ n := by
    rw [show d+4 = Nat.log 5 n by dsimp [d]; omega]
    exact Nat.pow_log_le_self _ (by omega)
  have hi : n < 5^(d+5) := by
    rw [show d+5 = Nat.log 5 n + 1 by dsimp [d]; omega]
    exact Nat.lt_pow_succ_log_self (by decide) n
  have init : 16^n % 10^5 = 65536 := by
    have e : n = 4 + 5^4*(n/625) := by omega
    rw [e]
    exact Eq.trans (periodic 4 4 (n/625) (by decide)) (by decide)
  have size : d+7 ≤ 4*n := by
    have := Nat.log_le_self 5 n
    dsimp [d]
    omega
  obtain ⟨w, hw, hw3, B, hb, decode⟩ := encode _ d init (two_dvd size) (fun k _ => miss k)
  have tail : ∀ h : ∃ m : ℕ, 16^m ≡ 16^n % 10^(d+6) [MOD 5^(d+6)],
      let a := Nat.find h
      5^(d+4) ≤ a → ∃ k : ℕ, 16^a / 10^(d+6) / 10^k % 10 ∈ ([1,2,4,8] : List ℕ) := by
    rw [← decode]
    rcases hb with rfl | rfl
    · exact even d hd w hw hw3
    · exact odd d hd w hw hw3
  have eq : 16^n ≡ 16^n % 10^(d+6) [MOD 5^(d+6)] :=
    (Nat.mod_modEq _ _).symm.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)
  have h : ∃ m : ℕ, 16^m ≡ 16^n % 10^(d+6) [MOD 5^(d+6)] := ⟨n, eq⟩
  have found : Nat.find h = n :=
    unique_exponent (d+5) ((Nat.find_min' h eq).trans_lt hi) hi
      ((Nat.find_spec h).trans eq.symm)
  have result := tail h
  dsimp only at result
  rw [found] at result
  obtain ⟨k, hit⟩ := result lo
  apply miss (d+6+k)
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  simpa using hit

end OMA.R_oeis_a137998_R1_H1_R3

