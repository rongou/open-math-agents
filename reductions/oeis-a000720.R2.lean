import OMAStatements.S_oeis_a000720
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Finset.Max


-- Credit: @devcharlesan
-- A sieve eliminates widths through 448. A minimal counterexample can be
-- chosen with prime sum, composite summands, and a prime immediately after
-- the smaller summand unless the two summands are adjacent.

namespace OMA.R_oeis_a000720_R2

open Finset

-- Each offset occupies one binary digit out of every ten. Since 2^10 is 1
-- modulo 1023, reducing a packed mask modulo 1023 counts its offsets.
private theorem packed_pow (i : ℕ) : 2 ^ (10 * i) % 1023 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  change 1 ^ i % 1023 = 1
  simp

private theorem sum_packed_mod (bits : List ℕ)
    (hbits : ∀ j ∈ bits, ∃ i : ℕ, j = 10 * i) :
    (bits.map (fun j => 2 ^ j)).sum % 1023 = bits.length % 1023 := by
  induction bits with
  | nil => rfl
  | cons j bits ih =>
    obtain ⟨i, rfl⟩ := hbits j (by simp)
    have htail := ih (fun t ht => hbits t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mod, packed_pow, htail, Nat.add_comm]
    exact Nat.mod_add_mod bits.length 1023 1

private theorem card_le_packed {width mask : ℕ} (offsets : Finset ℕ)
    (hwidth : width < 1023)
    (hmask : ∀ j, mask.testBit j → ∃ i < width, j = 10 * i)
    (hoffsets : ∀ i ∈ offsets, mask.testBit (10 * i)) :
    offsets.card ≤ mask % 1023 := by
  let bits := mask.bitIndices.toFinset
  have hbits : bits ⊆ (range width).image (fun i => 10 * i) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := hmask j (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hj))
    exact mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  have hinj : Function.Injective (fun i : ℕ => 10 * i) := by
    intro i j h
    change 10 * i = 10 * j at h
    omega
  have hlength : mask.bitIndices.length = bits.card :=
    (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
  have hbound : mask.bitIndices.length ≤ width := by
    calc
      mask.bitIndices.length = bits.card := hlength
      _ ≤ ((range width).image (fun i => 10 * i)).card := card_le_card hbits
      _ = width := by rw [card_image_of_injective _ hinj, card_range]
  have hmod := sum_packed_mod mask.bitIndices (fun j hj =>
    let ⟨i, _, hi⟩ := hmask j (Nat.mem_bitIndices.mp hj)
    ⟨i, hi⟩)
  rw [Nat.sum_map_two_pow_bitIndices, Nat.mod_eq_of_lt (hbound.trans_lt hwidth), hlength] at hmod
  rw [hmod, ← card_image_of_injective offsets hinj]
  apply card_le_card
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr (hoffsets i hi))

private theorem avoids_small_divisor {q n : ℕ} (hn : Nat.Prime n) (hq : 2 ≤ q)
    (hqn : q < n) : n % q ≠ 0 := by
  intro h
  rcases hn.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega

private theorem avoids_forbidden_mask {q m width b i : ℕ}
    (hq : 2 ≤ q) (hbq : q < b) (hi : i < width)
    (hp : Nat.Prime (b + i))
    (hm : ∀ j < width, m.testBit (10 * j) ↔ j % q = 0) :
    (m <<< (10 * (q - b % q))).testBit (10 * i) = false := by
  apply Bool.eq_false_iff.mpr
  intro hforbidden
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hforbidden
  have he : q - b % q ≤ i := by
    have := of_decide_eq_true hforbidden.1
    omega
  have hz : (i - (q - b % q)) % q = 0 := by
    apply (hm _ (by omega)).mp
    rw [show 10 * (i - (q - b % q)) = 10 * i - 10 * (q - b % q) by omega]
    exact hforbidden.2
  have hres : b % q < q := Nat.mod_lt _ (by omega)
  have hfirst : (b + (q - b % q)) % q = 0 := by
    rw [← Nat.mod_add_mod, show b % q + (q - b % q) = q by omega, Nat.mod_self]
  have hdiv : q ∣ b + i := by
    rw [show b + i = (b + (q - b % q)) + (i - (q - b % q)) by omega]
    exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero hfirst) (Nat.dvd_of_mod_eq_zero hz)
  exact avoids_small_divisor hp hq (by omega) (Nat.mod_eq_zero_of_dvd hdiv)

-- A leaf bounds the number of surviving offsets. At an internal node we
-- examine every possible nonzero residue omitted modulo the current prime.
private theorem sieve_sound (stages : List (ℕ × ℕ)) (width limit b mask : ℕ)
    (offsets : Finset ℕ) (hb : Nat.Prime b) (hwidth : width < 1023)
    (hstage : ∀ q m, (q, m) ∈ stages →
      2 ≤ q ∧ q < b ∧ (∀ i < width, m.testBit (10 * i) ↔ i % q = 0))
    (hp : ∀ i ∈ offsets, i < width ∧ Nat.Prime (b + i))
    (hmask : ∀ j, mask.testBit j → ∃ i < width, j = 10 * i)
    (hoffsets : ∀ i ∈ offsets, mask.testBit (10 * i))
    (hcheck : (stages.foldr (fun (q, multiples) step value =>
      decide (value % 1023 ≤ limit) ||
        (List.range q).all (fun e => e == 0 ||
          step (value ^^^ (value &&& (multiples <<< (10 * e))))))
      (fun value => decide (value % 1023 ≤ limit)) mask) = true) :
    offsets.card ≤ limit := by
  induction stages generalizing mask with
  | nil =>
    exact (card_le_packed offsets hwidth hmask hoffsets).trans (of_decide_eq_true hcheck)
  | cons head rest ih =>
    rcases head with ⟨q, multiples⟩
    simp only [List.foldr_cons, Bool.or_eq_true] at hcheck
    rcases hcheck with hleaf | hnode
    · exact (card_le_packed offsets hwidth hmask hoffsets).trans (of_decide_eq_true hleaf)
    obtain ⟨hq, hqb, hbits⟩ := hstage q multiples (by simp)
    let e := q - b % q
    have hlt : b % q < q := Nat.mod_lt _ (by omega)
    have hne : b % q ≠ 0 := avoids_small_divisor hb hq hqb
    have he : e < q := by dsimp [e]; omega
    have he0 : e ≠ 0 := by dsimp [e]; omega
    have hbranch := List.all_eq_true.mp hnode e (List.mem_range.mpr he)
    change ((e == 0) || _) = true at hbranch
    rw [beq_eq_false_iff_ne.mpr he0, Bool.false_or] at hbranch
    refine ih _ (fun q m hm => hstage q m (List.mem_cons_of_mem _ hm)) ?_ ?_ hbranch
    · intro j hj
      rw [Nat.testBit_xor, Nat.testBit_and] at hj
      apply hmask j
      cases h : mask.testBit j <;> simp_all
    · intro i hi
      have h := avoids_forbidden_mask hq hqb (hp i hi).1 (hp i hi).2 hbits
      simp [h, e, hoffsets i hi]

private theorem wheel_survivor {n r i : ℕ} (hn : Nat.Prime (n + i)) (hstart : 11 < n)
    (hr : r = n % 2310) :
    (r + i) % 2 ≠ 0 ∧ (r + i) % 3 ≠ 0 ∧ (r + i) % 5 ≠ 0 ∧
      (r + i) % 7 ≠ 0 ∧ (r + i) % 11 ≠ 0 := by
  have avoid (q : ℕ) (hq : 2 ≤ q) (hqsmall : q ≤ 11) (hdiv : q ∣ 2310) :
      (r + i) % q ≠ 0 := by
    rw [hr, Nat.add_mod, Nat.mod_mod_of_dvd _ hdiv, ← Nat.add_mod]
    exact avoids_small_divisor hn hq (by omega)
  exact ⟨avoid 2 (by decide) (by decide) (by decide),
    avoid 3 (by decide) (by decide) (by decide), avoid 5 (by decide) (by decide) (by decide),
    avoid 7 (by decide) (by decide) (by decide), avoid 11 (by decide) (by decide) (by decide)⟩

-- Translate the interval so that its least prime has offset zero.
private theorem window_card_le {width y limit : ℕ}
    (hwindow : ∀ b : ℕ, y < b → Nat.Prime b →
      ((range width).filter (fun i => Nat.Prime (b + i))).card ≤ limit) :
    Nat.primeCounting (width + y) ≤ Nat.primeCounting y + limit := by
  let p := (width + y).primesLE \ y.primesLE
  have hcard : p.card + Nat.primeCounting y = Nat.primeCounting (width + y) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting (width + y)]
    exact card_sdiff_add_card_eq_card (Nat.primesLE_mono (by omega))
  suffices p.card ≤ limit by omega
  by_cases hz : p.Nonempty
  · let b := p.min' hz
    have member {p' : ℕ} (hp' : p' ∈ p) : y < p' ∧ p' ≤ width + y ∧ Nat.Prime p' := by
      have h := mem_sdiff.mp hp'
      have hp := Nat.mem_primesLE.mp h.1
      exact ⟨by
        by_contra hn
        exact h.2 (Nat.mem_primesLE.mpr ⟨by omega, hp.2⟩), hp⟩
    have hb := member (min'_mem p hz)
    let offsets := (range width).filter (fun i => Nat.Prime (b + i))
    have hsub : p ⊆ offsets.image (fun i => b + i) := by
      intro p' hp'
      have hbp : b ≤ p' := min'_le p p' hp'
      obtain ⟨_, ht, hprime⟩ := member hp'
      have he : b + (p' - b) = p' := by omega
      exact mem_image.mpr ⟨p' - b, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [he]⟩, he⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hwindow b hb.1 hb.2.2))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hz]


private theorem packed_digit_bit (mask j : ℕ) :
    ((mask >>> (10 * (j / 10))) % 1024).testBit (j % 10) = mask.testBit j := by
  rw [show (1024 : ℕ) = 2 ^ 10 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rw [show 10 * (j / 10) + j % 10 = j by omega]
  simp [show j % 10 < 10 by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem small_width (x y : ℕ) (hx : 2 ≤ x) (hxy : x ≤ y) (hxcap : x ≤ 448) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  by_cases hy : 19 ≤ y
  · rw [Nat.add_comm (Nat.primeCounting x)]
    apply window_card_le
    intro b hyb hb
    let wheelPredicate := fun n : ℕ =>
      n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 11 ≠ 0
    -- This geometric sum has a set bit at each offset divisible by d.
    let multiplesMask := fun width d : ℕ =>
      (2 ^ (10 * d * ((width + d - 1) / d)) - 1) / (2 ^ (10 * d) - 1)
    -- The extra 448 positions allow a window to cross the end of the wheel.
    let wheel := ([2, 3, 5, 7, 11] : List ℕ).foldl
      (fun mask p => mask ^^^ (mask &&& multiplesMask (2310 + 448) p))
      (multiplesMask (2310 + 448) 1)
    let stages : List (ℕ × ℕ) := [13, 17, 19].map (fun p => (p, multiplesMask 448 p))
    let starts := (List.range 2310).filter (fun r => decide (wheelPredicate r))
    -- Each pair gives a window length and the maximum permitted count.
    let block1 : List (ℕ × ℕ) := [(2, 1), (4, 2), (6, 3), (10, 4), (12, 5), (16, 6), (18, 7), (22, 8), (28, 9), (30, 10), (36, 11), (40, 12), (42, 13), (46, 14), (52, 15), (58, 16)]
    let block2 : List (ℕ × ℕ) := [(60, 17), (66, 18), (70, 19), (72, 20), (78, 21), (82, 22), (88, 23), (96, 24), (100, 25), (102, 26), (106, 27), (108, 28), (112, 29), (126, 30), (130, 31), (136, 32)]
    let block3 : List (ℕ × ℕ) := [(138, 33), (148, 34), (150, 35), (156, 36), (162, 37), (166, 38), (172, 39), (178, 40), (180, 41), (190, 42), (192, 43), (196, 44), (198, 45), (210, 46)]
    let block4 : List (ℕ × ℕ) := [(222, 47), (226, 48), (228, 49), (232, 50), (238, 51), (240, 52)]
    let block5 : List (ℕ × ℕ) := [(250, 53), (256, 54), (262, 55), (268, 56), (270, 57), (276, 58)]
    let block6 : List (ℕ × ℕ) := [(280, 59), (282, 60), (292, 61), (306, 62), (310, 63), (312, 64)]
    let block7 : List (ℕ × ℕ) := [(316, 65)]
    let block8 : List (ℕ × ℕ) := [(330, 66), (336, 67), (346, 68)]
    let block9 : List (ℕ × ℕ) := [(348, 69), (352, 70), (358, 71)]
    let block10 : List (ℕ × ℕ) := [(366, 72), (372, 73), (378, 74)]
    let block11 : List (ℕ × ℕ) := [(382, 75), (388, 76), (396, 77)]
    let block12 : List (ℕ × ℕ) := [(400, 78), (408, 79)]
    let block13 : List (ℕ × ℕ) := [(418, 80)]
    let block14 : List (ℕ × ℕ) := [(420, 81)]
    let block15 : List (ℕ × ℕ) := [(430, 82)]
    let block16 : List (ℕ × ℕ) := [(432, 83)]
    let block17 : List (ℕ × ℕ) := [(438, 84)]
    let block18 : List (ℕ × ℕ) := [(442, 85)]
    let block19 : List (ℕ × ℕ) := [(448, 86)]
    let table := block1 ++ block2 ++ block3 ++ block4 ++ block5 ++
      block6 ++ block7 ++ block8 ++ block9 ++ block10 ++
      block11 ++ block12 ++ block13 ++ block14 ++ block15 ++
      block16 ++ block17 ++ block18 ++ block19
    let check := fun (width, limit) =>
      starts.all (fun r =>
        (stages.foldr (fun (q, multiples) (step : ℕ → Bool) (mask : ℕ) =>
          decide (mask % 1023 ≤ limit) ||
            (List.range q).all (fun e => e == 0 ||
              step (mask ^^^ (mask &&& (multiples <<< (10 * e))))))
          (fun mask => decide (mask % 1023 ≤ limit))
          ((wheel >>> (10 * r)) % (2 ^ (10 * width)))))
    have htable : table.all check = true := by
      have checked1 : block1.all check = true := by decide +kernel
      have checked2 : block2.all check = true := by decide +kernel
      have checked3 : block3.all check = true := by decide +kernel
      have checked4 : block4.all check = true := by decide +kernel
      have checked5 : block5.all check = true := by decide +kernel
      have checked6 : block6.all check = true := by decide +kernel
      have checked7 : block7.all check = true := by decide +kernel
      have checked8 : block8.all check = true := by decide +kernel
      have checked9 : block9.all check = true := by decide +kernel
      have checked10 : block10.all check = true := by decide +kernel
      have checked11 : block11.all check = true := by decide +kernel
      have checked12 : block12.all check = true := by decide +kernel
      have checked13 : block13.all check = true := by decide +kernel
      have checked14 : block14.all check = true := by decide +kernel
      have checked15 : block15.all check = true := by decide +kernel
      have checked16 : block16.all check = true := by decide +kernel
      have checked17 : block17.all check = true := by decide +kernel
      have checked18 : block18.all check = true := by decide +kernel
      have checked19 : block19.all check = true := by decide +kernel
      simp only [table, List.all_append, Bool.and_self,
        checked1, checked2, checked3, checked4, checked5, checked6, checked7,
        checked8, checked9, checked10, checked11, checked12, checked13, checked14,
        checked15, checked16, checked17, checked18, checked19]
    have hcover : ∀ w : Fin 449, 2 ≤ w.val →
        table.any (fun (width, limit) =>
          decide (w.val ≤ width ∧ limit ≤ Nat.primeCounting w.val)) = true := by
      decide +kernel
    have hwidths : table.all (fun (width, _) => decide (width ≤ 448)) = true := by
      decide +kernel
    have hbase : (List.range (2310 + 448)).all (fun j =>
        ((wheel >>> (10 * j)) % 1024) == (if wheelPredicate j then 1 else 0)) = true := by
      decide +kernel
    have hextra : stages.all (fun (q, multiples) =>
        decide (2 ≤ q ∧ q ≤ 19) &&
        (List.range 448).all (fun i =>
          multiples.testBit (10 * i) == (i % q == 0))) = true := by
      decide +kernel
    obtain ⟨⟨width, limit⟩, hmember, hlimit⟩ :=
      List.any_eq_true.mp (hcover ⟨x, by omega⟩ hx)
    obtain ⟨hxw, hk⟩ : x ≤ width ∧ limit ≤ Nat.primeCounting x :=
      of_decide_eq_true hlimit
    have hw : width ≤ 448 := of_decide_eq_true (List.all_eq_true.mp hwidths _ hmember)
    have digit (j : ℕ) (hj : j < 2310 + 448) :
        (wheel >>> (10 * j)) % 1024 = if wheelPredicate j then 1 else 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp hbase j (List.mem_range.mpr hj))
    have lane (j : ℕ) (hj : j < 2310 + 448) (hp : wheelPredicate j) :
        wheel.testBit (10 * j) = true := by
      have he := congrArg (fun n : ℕ => n.testBit 0) (digit j hj)
      simpa [hp, show (1024 : ℕ) = 2 ^ 10 by decide, Nat.testBit_mod_two_pow] using he
    have wheel_support (j : ℕ) (hj : j < 10 * (2310 + 448))
        (hbit : wheel.testBit j) : j % 10 = 0 := by
      rw [← packed_digit_bit, digit (j / 10) (by omega)] at hbit
      split at hbit
      · change ((2 : ℕ) ^ 0).testBit (j % 10) = true at hbit
        rw [Nat.testBit_two_pow] at hbit
        exact (of_decide_eq_true hbit).symm
      · simp at hbit
    let r := b % 2310
    have hr : r < 2310 := Nat.mod_lt _ (by decide)
    have hstart : r ∈ starts := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hr, decide_eq_true ?_⟩
      have h := wheel_survivor (i := 0) (by simpa using hb) (by omega) (r := r) rfl
      simpa only [Nat.add_zero] using h
    have hcheck := List.all_eq_true.mp (List.all_eq_true.mp htable _ hmember) r hstart
    refine (sieve_sound stages width limit b ((wheel >>> (10 * r)) % (2 ^ (10 * width)))
      ((range x).filter (fun i => Nat.Prime (b + i))) hb (by omega) ?_ ?_ ?_ ?_ hcheck).trans hk
    · intro q m hm
      have h := List.all_eq_true.mp hextra (q, m) hm
      rw [Bool.and_eq_true] at h
      obtain ⟨hq, hq19⟩ : 2 ≤ q ∧ q ≤ 19 := of_decide_eq_true h.1
      refine ⟨hq, by omega, fun i hi => ?_⟩
      have he := beq_iff_eq.mp (List.all_eq_true.mp h.2 i (List.mem_range.mpr (by omega)))
      simp [he]
    · intro i hi
      obtain ⟨hi', hp⟩ := mem_filter.mp hi
      exact ⟨(mem_range.mp hi').trans_le hxw, hp⟩
    · intro j hj
      rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftRight] at hj
      have hsize : j < 10 * width := of_decide_eq_true hj.1
      have hmod := wheel_support (10 * r + j) (by omega) hj.2
      exact ⟨j / 10, by omega, by omega⟩
    · intro i hi
      obtain ⟨hi', hp⟩ := mem_filter.mp hi
      have hib := mem_range.mp hi'
      rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftRight]
      refine ⟨decide_eq_true (by omega), ?_⟩
      rw [show 10 * r + 10 * i = 10 * (r + i) by omega]
      exact lane _ (by omega) (wheel_survivor hp (by omega) rfl)
  · have hsmall : ∀ u v : Fin 19, 2 ≤ u.val → u.val ≤ v.val →
        Nat.primeCounting (u.val + v.val) ≤ Nat.primeCounting u.val + Nat.primeCounting v.val := by
      decide +kernel
    exact hsmall ⟨x, by omega⟩ ⟨y, by omega⟩ hx hxy



private theorem count_pred {n : ℕ} (hn : 0 < n) :
    Nat.primeCounting n = Nat.primeCounting (n - 1) + if Nat.Prime n then 1 else 0 := by
  have h : Nat.primeCounting ((n - 1) + 1) = Nat.primeCounting (n - 1) +
      if Nat.Prime ((n - 1) + 1) then 1 else 0 := Nat.count_succ _ _
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using h

-- The logarithmic cutoff leaves a long-interval step in Dusart's proven
-- range. For y > 448, log(y) * log(log(y)) exceeds (5/7) * log₂(y).
-- See Chahal, Elma, Fellini, Vatwani, and Vo, arXiv:2503.02766, equation (1.3).
def H1 : Prop := ∀ x y : ℕ,
  448 < x → x ≤ y → y ≤ x * Nat.log2 y →
  Nat.Prime (x + y) → ¬Nat.Prime x → ¬Nat.Prime y →
  (Nat.Prime (x + 1) ∨ y ≤ x + 1) →
  Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

-- The remaining step concerns shorter intervals at the same critical pairs.
def H2 : Prop := ∀ x y : ℕ,
  448 < x → x ≤ y → x * Nat.log2 y < y →
  Nat.Prime (x + y) → ¬Nat.Prime x → ¬Nat.Prime y →
  (Nat.Prime (x + 1) ∨ y ≤ x + 1) →
  Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000720.main := by
  intro long short
  suffices allSums : ∀ s x y : ℕ, x + y = s → 2 ≤ x → 2 ≤ y →
      Nat.primeCounting s ≤ Nat.primeCounting x + Nat.primeCounting y by
    exact fun x y hx hy => allSums (x + y) x y rfl hx hy
  intro s
  induction s using Nat.strongRecOn with
  | ind s smallerSum =>
    suffices ordered : ∀ y x : ℕ, x ≤ y → x + y = s → 2 ≤ x →
        Nat.primeCounting s ≤ Nat.primeCounting x + Nat.primeCounting y by
      intro x y hsum hx hy
      rcases le_total x y with h | h
      · exact ordered y x h hsum hx
      · simpa only [Nat.add_comm (Nat.primeCounting y)] using ordered x y h (by omega) hy
    intro y
    induction y using Nat.strongRecOn with
    | ind y smallerY =>
      intro x hxy hsum hx
      by_cases hsmall : x ≤ 448
      · rw [← hsum]
        exact small_width x y hx hxy hsmall
      have hstep := count_pred (n := s) (by omega)
      by_cases hprime : Nat.Prime s
      swap
      · simp only [hprime, if_false, Nat.add_zero] at hstep
        have h := smallerSum (s - 1) (by omega) (x - 1) y (by omega) (by omega) (by omega)
        have hmono := Nat.monotone_primeCounting (Nat.sub_le x 1)
        omega
      simp only [hprime, if_true] at hstep
      have hsprime : Nat.Prime (x + y) := by rw [hsum]; exact hprime
      by_cases hxprime : Nat.Prime x
      · have h := smallerSum (s - 1) (by omega) (x - 1) y (by omega) (by omega) (by omega)
        have hcount := count_pred (n := x) (by omega)
        simp only [hxprime, if_true] at hcount
        omega
      by_cases hyprime : Nat.Prime y
      · have h := smallerSum (s - 1) (by omega) x (y - 1) (by omega) (by omega) (by omega)
        have hcount := count_pred (n := y) (by omega)
        simp only [hyprime, if_true] at hcount
        omega
      by_cases hboundary : Nat.Prime (x + 1) ∨ y ≤ x + 1
      · rw [← hsum]
        by_cases hlog : y ≤ x * Nat.log2 y
        · exact long x y (by omega) hxy hlog hsprime hxprime hyprime hboundary
        · exact short x y (by omega) hxy (by omega) hsprime hxprime hyprime hboundary
      have hsep : x + 1 < y := lt_of_not_ge (fun h => hboundary (Or.inr h))
      have h := smallerY (y - 1) (by omega) (x + 1) (by omega) (by omega) (by omega)
      have hcount := count_pred (n := x + 1) (by omega)
      have hnext : ¬Nat.Prime (x + 1) := fun hc => hboundary (Or.inl hc)
      simp only [hnext, if_false, Nat.add_zero, Nat.add_sub_cancel] at hcount
      have hmono := Nat.monotone_primeCounting (Nat.sub_le y 1)
      omega


end OMA.R_oeis_a000720_R2
