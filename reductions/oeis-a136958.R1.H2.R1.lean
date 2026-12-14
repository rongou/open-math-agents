import OMAReductions.R_oeis_a136958_R1

/-!
Split the square of an integer written in two decimal blocks. Its three
coefficients before carrying are the lower square, twice the product, and
the upper square. The five least significant digits of these coefficients
cannot all be admissible when the lower block ends in 78 and the upper
block has a nonzero units digit.

Consequently at every occupied cut of width at least five, one of the two
carries has a nonzero residue modulo 100000. If the lower square fits below
the cut, the lower block is itself a smaller term ending in 78. Strong
induction identifies it with 878 and fixes the middle multiplier at 1756.
-/

namespace OMA.R_oeis_a136958_R1_H2_R1

open OMA.S_oeis_a136958
open OMA.R_oeis_a136958_R1

/-- A candidate with overlapping lower squares at every occupied decimal cut.
The last premise applies the carry obstruction at every cut of width at least five. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000 ≤ n →
    n % 100000 ∈ ([878, 44078, 70478, 77478, 78078, 80478, 84878, 87078, 87478] : List ℕ) →
    UsesDigits0478 n →
    (∀ t : ℕ, 2 ≤ t → n / 10 ^ t % 10 ≠ 0 → 10 ^ t ≤ (n % 10 ^ t) ^ 2) →
    (∀ t : ℕ, 5 ≤ t → n / 10 ^ t % 10 ≠ 0 →
      let u := 10 ^ t
      let a := n / u
      let b := n % u
      let l := b ^ 2 / u
      l % 100000 ≠ 0 ∨ ((2 * a * b + l) / u) % 100000 ≠ 0) →
    ¬ UsesDigits0478 (n ^ 2)

/-- After an isolated lower square, induction fixes the lower block at 878.
The middle block is the low part of 1756 times the upper block. Its carry
changes the upper square and has a nonzero residue modulo 100000. -/
def H2 : Prop :=
  ∀ t a : ℕ, 6 ≤ t → a % 10 ≠ 0 → UsesDigits0478 a →
    let u := 10 ^ t
    let c := 1756 * a / u
    c % 100000 ≠ 0 → UsesDigits0478 (1756 * a % u) → ¬ UsesDigits0478 (a ^ 2 + c)

lemma split_digits {a b t : ℕ} (hb : b < 10 ^ t)
    (h : UsesDigits0478 (b + 10 ^ t * a)) : UsesDigits0478 b ∧ UsesDigits0478 a := by
  by_cases ha : a = 0
  · subst a
    exact ⟨by simpa using h, by simp [UsesDigits0478]⟩
  have size := (Nat.digits_length_le_iff (by decide : 1 < 10) b).2 hb
  have eqn := Nat.digits_append_zeroes_append_digits (b := 10) (k := t - (Nat.digits 10 b).length)
    (m := a) (n := b) (by decide) (Nat.pos_of_ne_zero ha)
  rw [Nat.add_sub_of_le size] at eqn
  constructor
  · intro d hd
    apply h d
    rw [← eqn]
    simp [hd]
  · intro d hd
    apply h d
    rw [← eqn]
    simp [hd]

lemma parts {a : ℕ} (ha : UsesDigits0478 a) (t : ℕ) :
    UsesDigits0478 (a % 10 ^ t) ∧ UsesDigits0478 (a / 10 ^ t) := by
  apply split_digits (Nat.mod_lt _ (by positivity))
  simpa only [Nat.mod_add_div] using ha

lemma allowed_last {a : ℕ} (ha : UsesDigits0478 a) : a % 10 ∈ ([0, 4, 7, 8] : List ℕ) := by
  by_cases az : a = 0
  · simp [az]
  simpa using uses_last a (Nat.pos_of_ne_zero az) ha

lemma good_digits {v : ℕ} (h : UsesDigits0478 v) :
    (Nat.digits 10 v).all (fun d => ([0, 4, 7, 8] : List ℕ).contains d) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  simpa using h d hd

/-- Lift the pair of block residues through five decimal places. At widths
2, 3, 4 and 5 the lists after filtering have lengths 1, 1, 2 and 0. -/
lemma residue_obstruction {a b : ℕ} (ha : a % 10 ≠ 0) (hb : b % 100 = 78)
    (ht : UsesDigits0478 a) (hu : UsesDigits0478 b)
    (htsq : UsesDigits0478 (a ^ 2 % 100000)) (husq : UsesDigits0478 (b ^ 2 % 100000)) :
    ¬ UsesDigits0478 (2 * a * b % 100000) := by
  intro huv
  let ds : List ℕ := [0, 4, 7, 8]
  let good (v : ℕ) := (Nat.digits 10 v).all (fun d => ds.contains d)
  let valid (m : ℕ) (p : ℕ × ℕ) := good p.1 && good p.2 && good (p.1 ^ 2 % m) &&
    good (p.2 ^ 2 % m) && good (2 * p.1 * p.2 % m)
  let start := ((List.range 100).map (fun x => (x, 78))).filter
    (fun p => p.1 % 10 != 0 && valid 100 p)
  let extend (m : ℕ) (ps : List (ℕ × ℕ)) := (ps.flatMap (fun p => ds.flatMap (fun x =>
    ds.map (fun y => (p.1 + m * x, p.2 + m * y))))).filter (valid (10 * m))
  have sound {v : ℕ} (h : UsesDigits0478 v) : good v = true := good_digits h
  have shorter {v t : ℕ} (h : UsesDigits0478 (v % 100000)) (le : t ≤ 5) :
      UsesDigits0478 (v % 10 ^ t) := by
    have dv : 10 ^ t ∣ 100000 := pow_dvd_pow 10 le
    simpa only [Nat.mod_mod_of_dvd _ dv] using (parts h t).1
  have keep (t : ℕ) (le : t ≤ 5) : valid (10 ^ t) (a % 10 ^ t, b % 10 ^ t) = true := by
    let m := 10 ^ t
    have am : a ≡ a % m [MOD m] := (Nat.mod_modEq _ _).symm
    have bm : b ≡ b % m [MOD m] := (Nat.mod_modEq _ _).symm
    have aa : a ^ 2 % m = (a % m) ^ 2 % m := am.pow 2
    have bb : b ^ 2 % m = (b % m) ^ 2 % m := bm.pow 2
    have ab : 2 * a * b % m = 2 * (a % m) * (b % m) % m := (am.mul_left 2).mul bm
    change (good (a % m) && good (b % m) && good ((a % m) ^ 2 % m) &&
      good ((b % m) ^ 2 % m) && good (2 * (a % m) * (b % m) % m)) = true
    rw [← aa, ← bb, ← ab]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨sound (parts ht t).1, sound (parts hu t).1⟩,
      sound (shorter htsq le)⟩, sound (shorter husq le)⟩, sound (shorter huv le)⟩
  have base : (a % 100, b % 100) ∈ start := by
    apply List.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · exact List.mem_map.mpr ⟨a % 100, List.mem_range.mpr (Nat.mod_lt _ (by decide)), by rw [hb]⟩
    · simpa [Nat.mod_mod_of_dvd a (by decide : 10 ∣ 100), ha] using keep 2 (by decide)
  have liftStep (t : ℕ) (le : t + 1 ≤ 5) (ps : List (ℕ × ℕ)) (h : (a % 10 ^ t, b % 10 ^ t) ∈ ps) :
      (a % 10 ^ (t + 1), b % 10 ^ (t + 1)) ∈ extend (10 ^ t) ps := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨_, h, ?_⟩, by simpa [pow_succ'] using keep (t + 1) le⟩
    apply List.mem_flatMap.mpr
    refine ⟨a / 10 ^ t % 10, allowed_last (parts ht t).2, List.mem_map.mpr ?_⟩
    refine ⟨b / 10 ^ t % 10, allowed_last (parts hu t).2, ?_⟩
    simp only [pow_succ, Nat.mod_mul]
  have h3 := liftStep 2 (by decide) start base
  have h4 := liftStep 3 (by decide) _ h3
  have h5 := liftStep 4 (by decide) _ h4
  have empty : extend 10000 (extend 1000 (extend 100 start)) = [] := by decide
  rw [show 10 ^ 4 = 10000 by decide, show 10 ^ 3 = 1000 by decide, show 10 ^ 2 = 100 by decide, empty] at h5
  exact List.not_mem_nil h5

/-- Decimal division extracts the three blocks of the square after carrying. -/
lemma square_parts {a b t : ℕ} (h : UsesDigits0478 ((b + 10 ^ t * a) ^ 2)) :
    let u := 10 ^ t
    let mid := 2 * a * b + b ^ 2 / u
    UsesDigits0478 (b ^ 2 % u) ∧ UsesDigits0478 (mid % u) ∧ UsesDigits0478 (a ^ 2 + mid / u) := by
  let u := 10 ^ t
  let mid := 2 * a * b + b ^ 2 / u
  have e : (b + u * a) ^ 2 = b ^ 2 % u + u * (mid + u * a ^ 2) := by
    calc (b + u * a) ^ 2 = b ^ 2 + u * (2 * a * b + u * a ^ 2) := by ring
      _ = (b ^ 2 % u + u * (b ^ 2 / u)) + u * (2 * a * b + u * a ^ 2) := by rw [Nat.mod_add_div]
      _ = _ := by dsimp [mid]; ring
  have f : mid + u * a ^ 2 = mid % u + u * (a ^ 2 + mid / u) := by
    calc mid + u * a ^ 2 = (mid % u + u * (mid / u)) + u * a ^ 2 := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [e] at h
  have pair := split_digits (t := t) (Nat.mod_lt _ (by positivity)) h
  have upper := pair.2
  rw [f] at upper
  exact ⟨pair.1, split_digits (t := t) (Nat.mod_lt _ (by positivity)) upper⟩

/-- If both carries vanish modulo 100000, the three squared and mixed
coefficients retain their five low digits, contradicting the residue test. -/
lemma carry_obstruction {a b t : ℕ} (ht : 5 ≤ t) (hlo : b < 10 ^ t) (ha : a % 10 ≠ 0)
    (hb : b % 100 = 78) (h : IsTerm (b + 10 ^ t * a)) :
    let u := 10 ^ t
    let l := b ^ 2 / u
    l % 100000 ≠ 0 ∨ ((2 * a * b + l) / u) % 100000 ≠ 0 := by
  let u := 10 ^ t
  let l := b ^ 2 / u
  let mid := 2 * a * b + l
  change l % 100000 ≠ 0 ∨ (mid / u) % 100000 ≠ 0
  by_contra! hz
  obtain ⟨hl, hc⟩ := hz
  have dv : 100000 ∣ u := pow_dvd_pow 10 ht
  obtain ⟨bv, av⟩ := split_digits hlo h.1
  obtain ⟨low, middle, high⟩ := square_parts h.2
  have shorten {v : ℕ} (hv : UsesDigits0478 (v % u)) : UsesDigits0478 (v % 100000) := by
    have hshort := (parts hv 5).1
    change UsesDigits0478 (v % u % 100000) at hshort
    rwa [Nat.mod_mod_of_dvd v dv] at hshort
  have b2 := shorten (v := b ^ 2) low
  have ab := shorten (v := mid) middle
  have a2 := (parts high 5).1
  change UsesDigits0478 ((a ^ 2 + mid / u) % 100000) at a2
  rw [Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod] at a2
  change UsesDigits0478 ((2 * a * b + l) % 100000) at ab
  rw [Nat.add_mod, hl, Nat.add_zero, Nat.mod_mod] at ab
  exact residue_obstruction ha hb av bv a2 b2 ab

lemma last_five {n : ℕ} (hn : IsTerm n) (he : n % 100 = 78) :
    n % 100000 ∈ ([878, 44078, 70478, 77478, 78078, 80478, 84878, 87078, 87478] : List ℕ) := by
  let ds : List ℕ := [0, 4, 7, 8]
  have table : ∀ x ∈ ds, ∀ y ∈ ds, ∀ z ∈ ds,
      let v := 10000 * x + 1000 * y + 100 * z + 78
      (Nat.digits 10 (v ^ 2 % 100000)).all (fun d => ds.contains d) = true →
        v ∈ ([878, 44078, 70478, 77478, 78078, 80478, 84878, 87078, 87478] : List ℕ) := by decide
  have digit (k : ℕ) : n / 10 ^ k % 10 ∈ ds := allowed_last (parts hn.1 k).2
  have eqn : 10000 * (n / 10000 % 10) + 1000 * (n / 1000 % 10) + 100 * (n / 100 % 10) + 78 = n % 100000 := by omega
  have modEq : n ≡ n % 100000 [MOD 100000] := (Nat.mod_modEq _ _).symm
  have eqsq : n ^ 2 % 100000 = (n % 100000) ^ 2 % 100000 := modEq.pow 2
  have hsq := good_digits (parts hn.2 5).1
  change (Nat.digits 10 (n ^ 2 % 100000)).all (fun d => ds.contains d) = true at hsq
  rw [eqsq] at hsq
  have htab := table _ (digit 4) _ (digit 3) _ (digit 2)
  change (Nat.digits 10 ((10000 * (n / 10000 % 10) + 1000 * (n / 1000 % 10) + 100 * (n / 100 % 10) + 78) ^ 2 % 100000)).all
    (fun d => ds.contains d) = true → _ at htab
  rw [eqn] at htab
  rw [← eqn]
  exact htab hsq

lemma small_case {n : ℕ} (hn : IsTerm n) (he : n % 100 = 78) (bound : n < 100000) : n = 878 := by
  have table : ∀ v ∈ ([878, 44078, 70478, 77478, 78078, 80478, 84878, 87078, 87478] : List ℕ),
    (Nat.digits 10 (v ^ 2)).all (fun d => ([0, 4, 7, 8] : List ℕ).contains d) = true → v = 878 := by decide
  have hv := last_five hn he
  rw [Nat.mod_eq_of_lt bound] at hv
  exact table n hv (good_digits hn.2)

theorem main : H1 → H2 → OMA.R_oeis_a136958_R1.H2 := by
  intro overlap isolated n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn he
    by_cases bound : n < 100000
    · exact small_case hn he bound
    have ending {t : ℕ} (ht : 2 ≤ t) : (n % 10 ^ t) % 100 = 78 := by
      have hd : 100 ∣ 10 ^ t := pow_dvd_pow 10 ht
      rwa [Nat.mod_mod_of_dvd n hd]
    have splitTerm (t : ℕ) : IsTerm (n % 10 ^ t + 10 ^ t * (n / 10 ^ t)) := by
      simpa only [Nat.mod_add_div] using hn
    have carries (t : ℕ) (ht : 5 ≤ t) (ha : n / 10 ^ t % 10 ≠ 0) :=
      carry_obstruction ht (Nat.mod_lt _ (by positivity)) ha (ending (by omega)) (splitTerm t)
    by_cases gap : ∃ t : ℕ, 2 ≤ t ∧ n / 10 ^ t % 10 ≠ 0 ∧ (n % 10 ^ t) ^ 2 < 10 ^ t
    · obtain ⟨t, ht, ha, hb⟩ := gap
      let u := 10 ^ t
      let a := n / u
      let b := n % u
      change a % 10 ≠ 0 at ha
      change b ^ 2 < u at hb
      have pos : 0 < a := Nat.pos_of_ne_zero (fun az => ha (by simp [az]))
      have lt : b < n := by
        have add : b + u * a = n := Nat.mod_add_div n u
        have hpos : 0 < u * a := Nat.mul_pos (by positivity) pos
        omega
      obtain ⟨bd, ad⟩ := parts hn.1 t
      obtain ⟨low, mid, high⟩ := square_parts (splitTerm t).2
      change UsesDigits0478 (b ^ 2 % u) at low
      rw [Nat.mod_eq_of_lt hb] at low
      have beq : b = 878 := ih b lt ⟨bd, low⟩ (ending ht)
      have wide : 6 ≤ t := by
        by_contra! h
        have hu : u ≤ 100000 := Nat.pow_le_pow_right (by decide) (show t ≤ 5 by omega)
        rw [beq] at hb
        omega
      have zero : b ^ 2 / u = 0 := Nat.div_eq_of_lt hb
      have cross : 2 * a * b = 1756 * a := by rw [beq]; ring
      have ch := carries t (by omega) ha
      change (b ^ 2 / u) % 100000 ≠ 0 ∨ ((2 * a * b + b ^ 2 / u) / u) % 100000 ≠ 0 at ch
      change UsesDigits0478 ((2 * a * b + b ^ 2 / u) % u) at mid
      change UsesDigits0478 (a ^ 2 + (2 * a * b + b ^ 2 / u) / u) at high
      simp only [zero, cross, Nat.add_zero, Nat.zero_mod, ne_eq, not_true_eq_false, false_or] at ch mid high
      exact False.elim (isolated t a wide ha ad ch mid high)
    · have dense (t : ℕ) (ht : 2 ≤ t) (ha : n / 10 ^ t % 10 ≠ 0) : 10 ^ t ≤ (n % 10 ^ t) ^ 2 := by
        by_contra! h
        exact gap ⟨t, ht, ha, h⟩
      exact False.elim (overlap n (by omega) (last_five hn he) hn.1 dense carries hn.2)

end OMA.R_oeis_a136958_R1_H2_R1
