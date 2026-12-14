import OMAStatements.S_oeis_a389364
import Mathlib


namespace OMA.Aux389364

def ds (x : ℕ) : ℕ := (Nat.digits 10 x).sum

def ds_zero : ds 0 = 0 := by simp [ds]

def ds_cons (d a : ℕ) (hd : d < 10) : ds (d + 10 * a) = d + ds a := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp [ds]
    · rw [ds, Nat.digits_add 10 (by norm_num) 0 a hd (Or.inr ha.ne')]; simp [ds]
  · rw [ds, Nat.digits_add 10 (by norm_num) d a hd (Or.inl h.ne')]; simp [ds]

def ds_eq (n : ℕ) : ds n = n % 10 + ds (n / 10) := by
  have := ds_cons (n % 10) (n / 10) (Nat.mod_lt _ (by norm_num))
  rw [Nat.mod_add_div] at this; exact this

def ds_mul10 (n : ℕ) : ds (10 * n) = ds n := by
  have := ds_cons 0 n (by norm_num); simpa using this

def ds_mod9 (n : ℕ) : ds n % 9 = n % 9 :=
  (Nat.modEq_nine_digits_sum n).symm

def ds_le (n : ℕ) : ds n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [ds_zero]
    · rw [ds_eq]
      have := ih (n / 10) (Nat.div_lt_self h (by norm_num))
      have := Nat.mod_add_div n 10
      omega

def ds_pos (n : ℕ) (h : 0 < n) : 0 < ds n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [ds_eq]
    rcases Nat.eq_zero_or_pos (n % 10) with h1 | h1
    · have h2 : 0 < n / 10 := by omega
      have := ih (n / 10) (Nat.div_lt_self h (by norm_num)) h2
      omega
    · omega

def ds_div10_le (n : ℕ) : ds (n / 10) ≤ ds n := by
  rw [ds_eq n]; omega

/-- V q = (10 q - ds q)/9 -/
def V (q : ℕ) : ℕ := (10 * q - ds q) / 9

def V_spec (q : ℕ) : 9 * V q = 10 * q - ds q := by
  unfold V
  have h1 := ds_mod9 q
  have h2 := ds_le q
  have : 9 ∣ 10 * q - ds q := by omega
  exact Nat.mul_div_cancel' this

def V_rec (q : ℕ) : V q = 10 * V (q / 10) + ds q := by
  have h1 := V_spec q
  have h2 := V_spec (q / 10)
  have h3 := ds_eq q
  have h4 := Nat.mod_add_div q 10
  have h5 := ds_le (q / 10)
  have h6 := ds_le q
  omega

def ds_V (q : ℕ) (hq : ds q ≤ 9) : (Nat.digits 10 q).length ≤ ds (V q) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp
    · have hlt : q / 10 < q := Nat.div_lt_self h (by norm_num)
      have ih' := ih (q / 10) hlt (le_trans (ds_div10_le q) hq)
      rw [V_rec q, add_comm, ds_cons _ _ (by omega)]
      rw [Nat.digits_def' (by norm_num) h]
      simp only [List.length_cons]
      have := ds_pos q h
      omega

/-- Key: if z = 9 y, ds z = 9 and z not divisible by 10, then the digit count of z is at most ds y. -/
def key (y : ℕ) (hz : ds (9 * y) = 9) (h10 : (9 * y) % 10 ≠ 0) :
    (Nat.digits 10 (9 * y)).length ≤ ds y := by
  have hzq := Nat.mod_add_div (9 * y) 10
  have hdz := ds_eq (9 * y)
  have hdq : ds (9 * y / 10) = 9 - 9 * y % 10 := by omega
  have hVq := V_spec (9 * y / 10)
  have hdql := ds_le (9 * y / 10)
  have hy : y = V (9 * y / 10) + 1 := by omega
  have hlen : (Nat.digits 10 (9 * y)).length = (Nat.digits 10 (9 * y / 10)).length + 1 := by
    have hzpos : 0 < 9 * y := by omega
    rw [Nat.digits_def' (by norm_num) hzpos]; simp
  have hdV := ds_V (9 * y / 10) (by omega)
  have hrec := V_rec (9 * y / 10)
  have key2 : ∀ a d : ℕ, d + 1 < 10 → d < 10 → ds (10 * a + d + 1) = ds (10 * a + d) + 1 := by
    intro a d h1 h2
    rw [show 10 * a + d + 1 = (d + 1) + 10 * a by ring, ds_cons _ _ h1,
      show 10 * a + d = d + 10 * a by ring, ds_cons _ _ h2]
    ring
  have : ds y = ds (V (9 * y / 10)) + 1 := by
    conv_lhs => rw [hy, hrec]
    rw [key2 _ _ (by omega) (by omega), ← hrec]
  omega

def dsf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 10 + dsf f (n / 10)

def dsf_eq (f n : ℕ) (h : n < 10 ^ f) : dsf f n = ds n := by
  induction f generalizing n with
  | zero => simp at h; subst h; simp [dsf, ds_zero]
  | succ f ih =>
    rw [dsf, ds_eq n, ih (n / 10) (by rw [pow_succ] at h; omega)]

def runChk (lo : ℕ) : Bool :=
  (List.range' lo 400).all (fun v => !(dsf 12 (9 * v) == 9 && dsf 12 (81 * v) == 9 &&
    dsf 12 (729 * v) == 9 && dsf 12 (6561 * v) == 9 && dsf 12 (59049 * v) == 9 &&
    dsf 12 (531441 * v) == 9))

def rc0 : runChk 0 = true := by decide +kernel
def rc1 : runChk 400 = true := by decide +kernel
def rc2 : runChk 800 = true := by decide +kernel
def rc3 : runChk 1200 = true := by decide +kernel
def rc4 : runChk 1600 = true := by decide +kernel

def rcAll (v : ℕ) (hv : v < 2000) : ∃ lo, runChk lo = true ∧ v ∈ List.range' lo 400 := by
  rcases Nat.lt_or_ge v 400 with h | h
  · exact ⟨0, rc0, List.mem_range'_1.2 ⟨by omega, by omega⟩⟩
  rcases Nat.lt_or_ge v 800 with h | h
  · exact ⟨400, rc1, List.mem_range'_1.2 ⟨by omega, by omega⟩⟩
  rcases Nat.lt_or_ge v 1200 with h | h
  · exact ⟨800, rc2, List.mem_range'_1.2 ⟨by omega, by omega⟩⟩
  rcases Nat.lt_or_ge v 1600 with h | h
  · exact ⟨1200, rc3, List.mem_range'_1.2 ⟨by omega, by omega⟩⟩
  · exact ⟨1600, rc4, List.mem_range'_1.2 ⟨by omega, by omega⟩⟩

def no_run6 (x : ℕ) (h0 : ds x = 9) (h1 : ds (9 * x) = 9) (h2 : ds (81 * x) = 9)
    (h3 : ds (729 * x) = 9) (h4 : ds (6561 * x) = 9) (h5 : ds (59049 * x) = 9) : False := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have hxpos : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp [ds_zero] at h0
      · exact h
    by_cases hx : x % 10 = 0
    · obtain ⟨x', rfl⟩ : 10 ∣ x := Nat.dvd_of_mod_eq_zero hx
      have e : ∀ c : ℕ, c * (10 * x') = 10 * (c * x') := fun c => by ring
      rw [ds_mul10] at h0
      rw [e, ds_mul10] at h1 h2 h3 h4 h5
      exact ih x' (by omega) h0 h1 h2 h3 h4 h5
    · have hz10 : (9 * (6561 * x)) % 10 ≠ 0 := by
        intro hc
        have : 10 ∣ 59049 * x := by
          have := Nat.dvd_of_mod_eq_zero hc
          rw [show 9 * (6561 * x) = 59049 * x by ring] at this; exact this
        have := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 10 59049) this)
        omega
      have hk := key (6561 * x) (by rw [show 9 * (6561 * x) = 59049 * x by ring]; exact h5) hz10
      rw [h4] at hk
      have hlt : 9 * (6561 * x) < 10 ^ 9 :=
        lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by norm_num))
          (Nat.pow_le_pow_right (by norm_num) hk)
      have h9 : x % 9 = 0 := by have := ds_mod9 x; omega
      obtain ⟨v, rfl⟩ : 9 ∣ x := Nat.dvd_of_mod_eq_zero h9
      have hv : v < 1882 := by omega
      obtain ⟨lo, hc, hmem⟩ := rcAll v (by omega)
      unfold runChk at hc
      rw [List.all_eq_true] at hc
      have := hc v hmem
      have q : ∀ c : ℕ, c * v < 10 ^ 12 → dsf 12 (c * v) = ds (c * v) := fun c hc => dsf_eq 12 _ hc
      rw [q 9 (by omega), q 81 (by omega), q 729 (by omega), q 6561 (by omega),
        q 59049 (by omega), q 531441 (by omega)] at this
      have e : ∀ c : ℕ, c * (9 * v) = (c * 9) * v := fun c => by ring
      rw [e] at h1 h2 h3 h4 h5
      norm_num at h1 h2 h3 h4 h5
      simp [h0, h1, h2, h3, h4, h5] at this

def modTab : ∀ a b : Fin 9, ((a : ℕ) * b) % 9 = a → (a : ℕ) ≠ 0 →
    (b : ℕ) % 3 = 1 ∧ ((a : ℕ) % 3 ≠ 0 → (b : ℕ) = 1) := by decide +kernel

def modl (s y : ℕ) (h : (s * y) % 9 = s % 9) (hs : s % 9 ≠ 0) :
    y % 3 = 1 ∧ (s % 3 ≠ 0 → y % 9 = 1) := by
  have hm := Nat.mul_mod s y 9
  have := modTab ⟨s % 9, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 9, Nat.mod_lt _ (by norm_num)⟩
    (by simp only; rw [← hm, h]) hs
  simp only at this
  constructor
  · have := this.1; omega
  · intro h3; exact this.2 (by omega)

inductive Chain (x0 : ℕ) : ℕ → ℕ → Prop
  | refl : Chain x0 0 x0
  | step {i x : ℕ} : Chain x0 i x → 1 < ds x → ds x ∣ x → Chain x0 (i + 1) (x / ds x)

def Inv (x0 i x : ℕ) : Prop :=
  (∃ r, r ≤ 5 ∧ 9 ^ r * 10 ^ i * x ≤ 10 ^ r * x0 ∧ ∀ a, 1 ≤ a → a ≤ r → ds (9 ^ a * x) = 9)
  ∨ (118098 * 10 ^ i * x ≤ 10 ^ 6 * x0 ∧ x % 3 = 1)
  ∨ (472392 * 10 ^ i * x ≤ 10 ^ 7 * x0 ∧ x % 9 = 1)

def inv_chain {x0 i x : ℕ} (hc : Chain x0 i x) : Inv x0 i x := by
  induction hc with
  | refl => left; exact ⟨0, by norm_num, by simp, fun a h1 h2 => by omega⟩
  | @step i x hc h1 hd ih =>
    obtain ⟨y, hy⟩ := hd
    have hspos : 0 < ds x := by omega
    have hxy : x / ds x = y := Nat.div_eq_of_eq_mul_right hspos hy
    rw [hxy]
    set s := ds x with hsdef
    have hmod : (s * y) % 9 = s % 9 := by rw [← hy, hsdef, ds_mod9]
    have hA : ∀ c : ℕ, c * 10 ^ i * x = c * s * (10 ^ i * y) := fun c => by rw [hy]; ring
    have hB : ∀ c : ℕ, c * 10 ^ (i + 1) * y = c * 10 * (10 ^ i * y) := fun c => by ring
    generalize 10 ^ i * y = A at hA hB
    rcases ih with ⟨r, hr, hb, hrun⟩ | ⟨hb, h3⟩ | ⟨hb, h9⟩
    · by_cases hs9 : s % 9 = 0
      · by_cases hs : s = 9
        · -- run continues
          by_cases hr5 : r = 5
          · subst hr5
            exfalso
            have e : ∀ a, 1 ≤ a → a ≤ 5 → ds (9 ^ a * x) = 9 := hrun
            exact no_run6 x (by rw [← hsdef, hs]) (by simpa using e 1 (by norm_num) (by norm_num))
              (by simpa using e 2 (by norm_num) (by norm_num))
              (by simpa using e 3 (by norm_num) (by norm_num))
              (by simpa using e 4 (by norm_num) (by norm_num))
              (by simpa using e 5 (by norm_num) (by norm_num))
          · left
            refine ⟨r + 1, by omega, ?_, ?_⟩
            · rw [hB, pow_succ, pow_succ]
              rw [hA, hs] at hb
              have : 9 ^ r * 9 * A ≤ 10 ^ r * x0 := by linarith
              nlinarith
            · intro a ha1 ha2
              rcases Nat.lt_or_ge a 2 with ha | ha
              · have : a = 1 := by omega
                subst this
                rw [pow_one, ← (show x = 9 * y by rw [hy, hs]), ← hsdef, hs]
              · have e : 9 ^ a * y = 9 ^ (a - 1) * x := by
                  rw [hy, hs]
                  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
                  simp [pow_succ]; ring
                rw [e]; exact hrun (a - 1) (by omega) (by omega)
        · left
          refine ⟨0, by norm_num, ?_, fun a h1 h2 => by omega⟩
          have hs18 : 18 ≤ s := by omega
          rw [hB]; rw [hA] at hb
          simp only [pow_zero, one_mul]
          have key : 10 ^ r * 10 ≤ 9 ^ r * 18 := by interval_cases r <;> norm_num
          have h2 : 9 ^ r * 18 * A ≤ 9 ^ r * s * A := by
            apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hs18
          have h3 : 10 ^ r * (10 * A) ≤ 10 ^ r * x0 := by nlinarith
          have := Nat.le_of_mul_le_mul_left h3 (by positivity)
          linarith
      · right; left
        have hm := modl s y hmod hs9
        refine ⟨?_, hm.1⟩
        rw [hB]; rw [hA] at hb
        have key : 118098 * 10 * 10 ^ r ≤ 10 ^ 6 * 9 ^ r * 2 := by interval_cases r <;> norm_num
        have h2 : 9 ^ r * 2 * A ≤ 9 ^ r * s * A := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ (by omega)
        have h4 : 10 ^ r * (118098 * 10 * A) ≤ 10 ^ r * (10 ^ 6 * x0) := by
          calc 10 ^ r * (118098 * 10 * A) = (118098 * 10 * 10 ^ r) * A := by ring
            _ ≤ (10 ^ 6 * 9 ^ r * 2) * A := Nat.mul_le_mul_right _ key
            _ = 10 ^ 6 * (9 ^ r * 2 * A) := by ring
            _ ≤ 10 ^ 6 * (9 ^ r * s * A) := Nat.mul_le_mul_left _ h2
            _ ≤ 10 ^ 6 * (10 ^ r * x0) := Nat.mul_le_mul_left _ hb
            _ = 10 ^ r * (10 ^ 6 * x0) := by ring
        exact Nat.le_of_mul_le_mul_left h4 (by positivity)
    · right; right
      have hs3 : s % 3 = 1 := by have := ds_mod9 x; rw [← hsdef] at this; omega
      have hm := modl s y hmod (by omega)
      refine ⟨?_, hm.2 (by omega)⟩
      have hs4 : 4 ≤ s := by omega
      rw [hB]; rw [hA] at hb
      have : 118098 * 4 * A ≤ 118098 * s * A := by
        apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hs4
      nlinarith
    · right; right
      have hs9 : s % 9 = 1 := by have := ds_mod9 x; rw [← hsdef] at this; omega
      have hm := modl s y hmod (by omega)
      refine ⟨?_, hm.2 (by omega)⟩
      have hs10 : 10 ≤ s := by omega
      rw [hB]; rw [hA] at hb
      have : 472392 * 10 * A ≤ 472392 * s * A := by
        apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hs10
      nlinarith

def chain_bound {x0 i x : ℕ} (hc : Chain x0 i x) : 472392 * 10 ^ i * x ≤ 10 ^ 7 * x0 := by
  rcases inv_chain hc with ⟨r, hr, hb, -⟩ | ⟨hb, -⟩ | ⟨hb, -⟩
  · have key : 472392 * 10 ^ r ≤ 10 ^ 7 * 9 ^ r := by interval_cases r <;> norm_num
    have h4 : 10 ^ r * (472392 * 10 ^ i * x) ≤ 10 ^ r * (10 ^ 7 * x0) := by
      calc 10 ^ r * (472392 * 10 ^ i * x) = (472392 * 10 ^ r) * (10 ^ i * x) := by ring
        _ ≤ (10 ^ 7 * 9 ^ r) * (10 ^ i * x) := Nat.mul_le_mul_right _ key
        _ = 10 ^ 7 * (9 ^ r * 10 ^ i * x) := by ring
        _ ≤ 10 ^ 7 * (10 ^ r * x0) := Nat.mul_le_mul_left _ hb
        _ = 10 ^ r * (10 ^ 7 * x0) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
  · nlinarith
  · exact hb


def cnd (t y s : ℕ) : Bool :=
  decide (2 ≤ s) && s != 10 && (s * (y - 1)) % 9 == 0 && dsf (t + 10) (y * s) == s &&
    decide (y * s * 472392 < 10 ^ (t + 10))
def ck0_0 : List ℕ := [19, 28, 37, 46, 55, 64, 73, 82, 91]
def lvC0 : List (List ℕ) := [ck0_0]
def ck1_0 : List ℕ := [114, 133, 152, 171, 209, 228, 247, 266, 285, 399, 112, 140, 224, 252, 308, 336, 364, 392, 448, 476, 588, 111, 222, 333, 407, 444, 481, 518, 555, 592]
def ck1_1 : List ℕ := [629, 666, 777, 888, 999, 230, 322, 414, 506, 552, 644, 690, 736, 782, 828, 874, 966, 110, 220, 330, 440, 605, 660, 715, 770, 825, 880, 935, 990, 320]
def ck1_2 : List ℕ := [512, 704, 832, 960, 1088, 511, 803, 1095, 1168, 1387, 1679, 1898, 410, 902, 1066, 1148, 1394, 1476, 1558, 1886, 1968, 1092, 1183, 1274, 1365, 1456, 1547, 1638, 1729]
def lvC1 : List (List ℕ) := [ck1_0, ck1_1, ck1_2]
def ck2_0 : List ℕ := [1026, 2394, 2793, 2736, 3078, 3762, 2052, 2223, 3705, 4446, 5187, 5928, 6669, 7695, 7182, 1008, 1344, 1680, 2688, 1260, 2016, 4536, 5544, 3024, 6048, 5460, 6552, 7644, 8736, 9828]
def ck2_1 : List ℕ := [7056, 4032, 6720, 8064, 9408, 10584, 15876, 2997, 5994, 8991, 7326, 10989, 11988, 7215, 12987, 9324, 13986, 14985, 7104, 10656, 15984, 16983, 17982, 20979, 23976, 26973, 2070, 4830, 6762, 7728]
def ck2_2 : List ℕ := [8694, 7452, 9108, 11592, 17388, 6210, 13248, 15456, 17664, 19872, 14076, 14904, 11362, 12236, 15732, 16606, 17480, 18354, 19228, 20976, 23598, 27968, 1980, 1320, 2640, 3960, 5940, 7920, 10890, 11880]
def ck2_3 : List ℕ := [10725, 12870, 13860, 14850, 10560, 15840, 18480, 16830, 17820, 5760, 9216, 12672, 12480, 17472, 17280, 29376, 6132, 13797, 14454, 19710, 29565, 10512, 14016, 17520, 24528, 18031, 20805, 22192, 26353, 27740]
def ck2_4 : List ℕ := [29127, 33288, 34675, 37449, 38836, 42997, 15111, 34164, 7380, 16236, 22386, 25584, 28782, 10332, 20664, 30996, 25092, 37638, 39852, 14022, 20254, 21812, 23370, 28044, 29602, 32718, 34276, 35834, 37392, 38950]
def ck2_5 : List ℕ := [48298, 49856, 67896, 35424, 29484, 21294, 24843, 28392, 22932, 34398, 24570, 36855, 13104, 21840, 26208, 30576, 34944, 41769, 58968, 12103, 24206, 32851, 34580, 36309, 38038, 41496, 44954, 46683, 53599, 58786]
def lvC2 : List (List ℕ) := [ck2_0, ck2_1, ck2_2, ck2_3, ck2_4, ck2_5]
def ck3_0 : List ℕ := [43092, 64638, 50274, 73872, 98496, 55404, 20007, 40014, 80028, 106704, 60021, 138510, 207765, 193914, 18144, 24192, 36288, 15120, 72576, 96768, 11340, 22680, 199584, 54432, 81648, 163296, 176904, 206388, 235872, 265356]
def ck3_1 : List ℕ := [127008, 108864, 120960, 145152, 217728, 338688, 190512, 428652, 80919, 161838, 242757, 197802, 296703, 323676, 194805, 350649, 251748, 377622, 404595, 191808, 287712, 431568, 458541, 485514, 566433, 647352, 728271, 37260, 55890, 121716]
def ck3_2 : List ℕ := [182574, 139104, 208656, 234738, 134136, 245916, 327888, 312984, 625968, 111780, 167670, 476928, 536544, 170430, 204516, 238602, 306774, 374946, 110124, 220248, 424764, 282302, 315514, 365332, 431756, 448362, 481574, 498180, 514786, 597816]
def ck3_3 : List ℕ := [314640, 471960, 330372, 346104, 461472, 519156, 576840, 749892, 566352, 637146, 849528, 503424, 755136, 35640, 23760, 47520, 71280, 106920, 142560, 196020, 213840, 193050, 231660, 347490, 498960, 267300, 190080, 285120, 427680, 332640]
def ck3_4 : List ℕ := [302940, 320760, 103680, 248832, 112320, 224640, 336960, 471744, 628992, 466560, 793152, 110376, 165564, 372519, 496692, 260172, 390258, 532170, 283824, 378432, 315360, 441504, 662256, 432744, 561735, 748980, 466032, 532608, 665760, 798912]
def ck3_5 : List ℕ := [865488, 448001, 500707, 527060, 553413, 606119, 632472, 764237, 790590, 816943, 843296, 948708, 998640, 1198368, 416100, 520125, 624150, 936225, 660212, 932064, 970900, 1009736, 1048572, 1087408, 1281588, 1398096, 1475768, 1669948, 1031928, 1160919]
def ck3_6 : List ℕ := [1289910, 1547892, 1676883, 543996, 679995, 922428, 132840, 199260, 438372, 584496, 805896, 460512, 777114, 1354968, 303810, 425334, 668382, 789906, 210330, 420660, 630990, 444030, 503234, 592040, 621642, 651244, 710448, 888060, 917662, 947264]
def ck3_7 : List ℕ := [1177848, 411312, 514140, 822624, 925452, 645012, 1009584, 934800, 1014258, 1159152, 1448940, 1593834, 1738728, 1794816, 1222128, 1833192, 530712, 766584, 670761, 894348, 511056, 619164, 221130, 442260, 663390, 353808, 393120, 707616, 943488, 825552]
def ck3_8 : List ℕ := [1257984, 1127763, 1061424, 1592136, 254163, 290472, 326781, 653562, 657020, 722722, 821275, 854126, 985530, 1149785, 311220, 622440, 933660, 980343, 912912, 1369368, 1597596, 1493856, 1213758, 1680588, 1447173, 1607970, 1929564, 1234506, 1410864, 1587222]
def ck3_9 : List ℕ := [1763580]
def lvC3 : List (List ℕ) := [ck3_0, ck3_1, ck3_2, ck3_3, ck3_4, ck3_5, ck3_6, ck3_7, ck3_8, ck3_9]
def ck4_0 : List ℕ := [1163484, 1745226, 2326968, 1809864, 2659392, 3545856, 1994544, 360126, 540189, 720252, 1080378, 1440504, 2160756, 2881008, 1620567, 4986360, 7479540, 6980904, 653184, 272160, 2612736, 3483648, 102060, 204120, 408240, 1959552, 2204496, 2939328, 6368544, 8491392]
def ck4_1 : List ℕ := [7164612, 9552816, 3429216, 4572288, 4898880, 3265920, 3919104, 7838208, 9797760, 12192768, 5143824, 6858432, 11573604, 2184813, 5826168, 8739252, 5340654, 8010981, 9062928, 13594392, 16992990, 10924065, 6905088, 11652336, 15536448, 12380607, 16507476, 17478504, 20391588, 503010]
def ck4_2 : List ℕ := [3286332, 4381776, 6572664, 9858996, 5633712, 8450568, 3621672, 11803968, 16901136, 1006020, 3018060, 4527090, 17169408, 19315584, 5521932, 7362576, 6442254, 13498056, 3964464, 7622154, 6310280, 8203364, 9465420, 10096448, 10727476, 11989532, 12055956, 14247948, 11657412, 12105774]
def ck4_3 : List ℕ := [13002498, 17336664, 13450860, 17934480, 10810506, 15443580, 18532296, 12742920, 16990560, 8920044, 11893392, 12459744, 16612992, 10383120, 20247084, 15291504, 20388672, 17202942, 641520, 962280, 1283040, 1924560, 3849120, 5292540, 7698240, 6949800, 6254820, 8339760, 9382230, 13471920]
def ck4_4 : List ℕ := [17962560, 4811400, 3421440, 6842880, 5132160, 11547360, 15396480, 8660520, 2021760, 4043520, 6065280, 12597120, 16796160, 2980152, 3973536, 4470228, 13410684, 17880912, 7024644, 9366192, 14049288, 10217664, 8514720, 11920608, 15894144, 19867680, 16777152, 14380416, 12096027, 8011312]
def ck4_5 : List ℕ := [11015554, 11516261, 13018382, 15521917, 17524745, 18526159, 19026866, 19527573, 20528987, 18974160, 14942151, 10910142, 16365213, 14230620, 14979600, 14043375, 11234700, 16852050, 16311120, 2391120, 11836044, 15781392, 12433824, 16578432, 8202870, 11484018, 18046314, 7571880, 11357820, 17036730]
def ck4_6 : List ℕ := [15985080, 19537320, 11610216, 17415324, 14329224, 18110547, 18398016, 5970510, 7960680, 11941020, 17911530, 12737088, 19105632, 6862401, 10456992, 19710600, 8402940, 11203920]
def lvC4 : List (List ℕ) := [ck4_0, ck4_1, ck4_2, ck4_3, ck4_4, ck4_5, ck4_6]
def ck5_0 : List ℕ := [31414068, 41885424, 62828136, 95738112, 127650816, 71803584, 89754480, 9723402, 12964536, 14585103, 19446804, 25929072, 29170206, 51858144, 58340412, 103716288, 134631720, 7348320, 2755620, 14696640, 70543872, 88179840, 105815808, 123451776, 164602368, 141087744, 176359680, 211631616, 98316585, 209742048]
def ck5_1 : List ℕ := [192263544, 13581270, 118307952, 147884940, 197179920, 152110224, 27162540, 162975240, 107040528, 17321040, 34642080, 46189440, 51963120, 69284160, 103926240, 138568320, 72783360, 109175040, 145566720, 80464104, 107285472, 143047296, 160928208, 101112300, 202224600, 43040160, 64560240, 204440760, 161203770]
def lvC5 : List (List ℕ) := [ck5_0, ck5_1]
def ck6_0 : List ℕ := [1130906448, 1696359672, 1884844080, 350042472, 525063708, 656329635, 787595562, 700084944, 264539520, 74401740, 529079040, 623557440, 779446800, 1247114880, 1558893600, 1870672320, 1310100480, 1820021400, 1162084320]
def lvC6 : List (List ℕ) := [ck6_0]
def ck7_0 : List ℕ := [18902293488, 9523422720, 16665989760, 14030042400, 21045063600]
def lvC7 : List (List ℕ) := [ck7_0]

def lvCf : ℕ → List (List ℕ)
  | 0 => lvC0
  | 1 => lvC1
  | 2 => lvC2
  | 3 => lvC3
  | 4 => lvC4
  | 5 => lvC5
  | 6 => lvC6
  | 7 => lvC7
  | _ => []

def LV (t : ℕ) : List ℕ := (lvCf t).flatten

def chunkChk (t : ℕ) (c : List ℕ) : Bool :=
  c.all (fun y => (List.range (9 * t + 46)).all (fun s => !cnd t y s || (LV (t + 1)).contains (y * s))
    && (t == 0 || !(decide (10 ^ (t + 1) ≤ y) && decide (y < 10 ^ (t + 2))) || OMA.S_oeis_a389364.origins.contains y))
def cc0_0 : chunkChk 0 ck0_0 = true := by decide +kernel
def ccL0 : ∀ c ∈ lvC0, chunkChk 0 c = true := by
  intro c hc
  simp only [lvC0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exacts [cc0_0]
def cc1_0 : chunkChk 1 ck1_0 = true := by decide +kernel
def cc1_1 : chunkChk 1 ck1_1 = true := by decide +kernel
def cc1_2 : chunkChk 1 ck1_2 = true := by decide +kernel
def ccL1 : ∀ c ∈ lvC1, chunkChk 1 c = true := by
  intro c hc
  simp only [lvC1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  exacts [cc1_0, cc1_1, cc1_2]
def cc2_0 : chunkChk 2 ck2_0 = true := by decide +kernel
def cc2_1 : chunkChk 2 ck2_1 = true := by decide +kernel
def cc2_2 : chunkChk 2 ck2_2 = true := by decide +kernel
def cc2_3 : chunkChk 2 ck2_3 = true := by decide +kernel
def cc2_4 : chunkChk 2 ck2_4 = true := by decide +kernel
def cc2_5 : chunkChk 2 ck2_5 = true := by decide +kernel
def ccL2 : ∀ c ∈ lvC2, chunkChk 2 c = true := by
  intro c hc
  simp only [lvC2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cc2_0, cc2_1, cc2_2, cc2_3, cc2_4, cc2_5]
def cc3_0 : chunkChk 3 ck3_0 = true := by decide +kernel
def cc3_1 : chunkChk 3 ck3_1 = true := by decide +kernel
def cc3_2 : chunkChk 3 ck3_2 = true := by decide +kernel
def cc3_3 : chunkChk 3 ck3_3 = true := by decide +kernel
def cc3_4 : chunkChk 3 ck3_4 = true := by decide +kernel
def cc3_5 : chunkChk 3 ck3_5 = true := by decide +kernel
def cc3_6 : chunkChk 3 ck3_6 = true := by decide +kernel
def cc3_7 : chunkChk 3 ck3_7 = true := by decide +kernel
def cc3_8 : chunkChk 3 ck3_8 = true := by decide +kernel
def cc3_9 : chunkChk 3 ck3_9 = true := by decide +kernel
def ccL3 : ∀ c ∈ lvC3, chunkChk 3 c = true := by
  intro c hc
  simp only [lvC3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cc3_0, cc3_1, cc3_2, cc3_3, cc3_4, cc3_5, cc3_6, cc3_7, cc3_8, cc3_9]
def cc4_0 : chunkChk 4 ck4_0 = true := by decide +kernel
def cc4_1 : chunkChk 4 ck4_1 = true := by decide +kernel
def cc4_2 : chunkChk 4 ck4_2 = true := by decide +kernel
def cc4_3 : chunkChk 4 ck4_3 = true := by decide +kernel
def cc4_4 : chunkChk 4 ck4_4 = true := by decide +kernel
def cc4_5 : chunkChk 4 ck4_5 = true := by decide +kernel
def cc4_6 : chunkChk 4 ck4_6 = true := by decide +kernel
def ccL4 : ∀ c ∈ lvC4, chunkChk 4 c = true := by
  intro c hc
  simp only [lvC4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cc4_0, cc4_1, cc4_2, cc4_3, cc4_4, cc4_5, cc4_6]
def cc5_0 : chunkChk 5 ck5_0 = true := by decide +kernel
def cc5_1 : chunkChk 5 ck5_1 = true := by decide +kernel
def ccL5 : ∀ c ∈ lvC5, chunkChk 5 c = true := by
  intro c hc
  simp only [lvC5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  exacts [cc5_0, cc5_1]
def cc6_0 : chunkChk 6 ck6_0 = true := by decide +kernel
def ccL6 : ∀ c ∈ lvC6, chunkChk 6 c = true := by
  intro c hc
  simp only [lvC6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exacts [cc6_0]
def cc7_0 : chunkChk 7 ck7_0 = true := by decide +kernel
def ccL7 : ∀ c ∈ lvC7, chunkChk 7 c = true := by
  intro c hc
  simp only [lvC7, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exacts [cc7_0]

def ccAll (t : ℕ) (ht : t ≤ 7) : ∀ c ∈ lvCf t, chunkChk t c = true := by
  interval_cases t
  · exact ccL0
  · exact ccL1
  · exact ccL2
  · exact ccL3
  · exact ccL4
  · exact ccL5
  · exact ccL6
  · exact ccL7


def lvCf_big (k : ℕ) (hk : 8 ≤ k) : lvCf k = [] := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 8 := ⟨k - 8, by omega⟩
  rfl

def LV_big (k : ℕ) (hk : 8 ≤ k) : LV k = [] := by
  unfold LV; rw [lvCf_big k hk]; rfl

def LV_chunk (k y : ℕ) (hy : y ∈ LV k) : ∃ c ∈ lvCf k, y ∈ c ∧ chunkChk k c = true := by
  rcases Nat.lt_or_ge k 8 with h | h
  · unfold LV at hy
    obtain ⟨c, hc, hyc⟩ := List.mem_flatten.1 hy
    exact ⟨c, hc, hyc, ccAll k (by omega) c hc⟩
  · rw [LV_big k h] at hy; simp at hy

def LV_close (k y s : ℕ) (hy : y ∈ LV k) (hs : s < 9 * k + 46) (hc : cnd k y s = true) :
    y * s ∈ LV (k + 1) := by
  obtain ⟨c, -, hyc, hcc⟩ := LV_chunk k y hy
  unfold chunkChk at hcc
  rw [List.all_eq_true] at hcc
  have h1 := hcc y hyc
  rw [Bool.and_eq_true, List.all_eq_true] at h1
  have h2 := h1.1 s (List.mem_range.2 hs)
  rw [hc] at h2
  simpa using h2

def LV_orig (t : ℕ) (ht : 1 ≤ t) (x : ℕ) (hx : x ∈ LV t)
    (h1 : 10 ^ (t + 1) ≤ x) (h2 : x < 10 ^ (t + 2)) : x ∈ OMA.S_oeis_a389364.origins := by
  obtain ⟨c, -, hxc, hcc⟩ := LV_chunk t x hx
  unfold chunkChk at hcc
  rw [List.all_eq_true] at hcc
  have h3 := hcc x hxc
  rw [Bool.and_eq_true] at h3
  have h4 := h3.2
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.contains_iff_mem, beq_iff_eq] at h4
  rcases h4 with (h | h | h) | h
  · omega
  · exact absurd h1 h
  · exact absurd h2 h
  · exact h

inductive Reach : ℕ → ℕ → ℕ → Prop
  | stop (x : ℕ) : ¬ (1 < ds x ∧ ds x ∣ x) → Reach x 0 x
  | step (x k z : ℕ) : 1 < ds x → ds x ∣ x → Reach (x / ds x) k z → Reach x (k + 1) z

def reach_det {x k z k' z' : ℕ} (h : Reach x k z) (h' : Reach x k' z') : k = k' ∧ z = z' := by
  induction h generalizing k' z' with
  | stop x hn =>
    cases h' with
    | stop _ _ => exact ⟨rfl, rfl⟩
    | step _ _ _ a b _ => exact absurd ⟨a, b⟩ hn
  | step x k z a b _ ih =>
    cases h' with
    | stop _ hn => exact absurd ⟨a, b⟩ hn
    | step _ _ _ _ _ r => obtain ⟨h1, h2⟩ := ih r; exact ⟨by rw [h1], h2⟩

def fwd_reach (f x : ℕ) (hx : x ≤ f) :
    Reach x (OMA.S_oeis_a389364.forward f x).1 (OMA.S_oeis_a389364.forward f x).2 := by
  induction f generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst this
    exact Reach.stop 0 (by simp [ds_zero])
  | succ f ih =>
    by_cases hc : 1 < ds x ∧ ds x ∣ x
    · have hc' : 1 < OMA.S_oeis_a389364.ds x ∧ OMA.S_oeis_a389364.ds x ∣ x := hc
      have e : OMA.S_oeis_a389364.forward (f + 1) x =
          ((OMA.S_oeis_a389364.forward f (x / ds x)).1 + 1,
            (OMA.S_oeis_a389364.forward f (x / ds x)).2) := by
        rw [OMA.S_oeis_a389364.forward, if_pos hc']; rfl
      rw [e]
      have hxpos : 0 < x := by
        rcases Nat.eq_zero_or_pos x with h | h
        · subst h; simp [ds_zero] at hc
        · exact h
      have hle : x / ds x ≤ f := by
        have : x / ds x < x := Nat.div_lt_self hxpos hc.1
        omega
      exact Reach.step x _ _ hc.1 hc.2 (ih _ hle)
    · have hc' : ¬ (1 < OMA.S_oeis_a389364.ds x ∧ OMA.S_oeis_a389364.ds x ∣ x) := hc
      have e : OMA.S_oeis_a389364.forward (f + 1) x = (0, x) := by
        rw [OMA.S_oeis_a389364.forward, if_neg hc']
      rw [e]
      exact Reach.stop x hc

def qual_iff (h : ℕ) : OMA.S_oeis_a389364.Qualifies h ↔ ∃ k z, Reach h k z ∧ 0 < k ∧
    (Nat.digits 10 h).length = k + 2 ∧ 10 ≤ z ∧ z < 100 ∧ ds z = 10 := by
  have hr := fwd_reach h h le_rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨_, _, hr, h1, h2, h3, h4, h5⟩
  · rintro ⟨k, z, hR, h1, h2, h3, h4, h5⟩
    obtain ⟨e1, e2⟩ := reach_det hr hR
    show 0 < (OMA.S_oeis_a389364.forward h h).1 ∧
      (Nat.digits 10 h).length = (OMA.S_oeis_a389364.forward h h).1 + 2 ∧
      10 ≤ (OMA.S_oeis_a389364.forward h h).2 ∧ (OMA.S_oeis_a389364.forward h h).2 < 100 ∧
      ds (OMA.S_oeis_a389364.forward h h).2 = 10
    rw [e1, e2]
    exact ⟨h1, h2, h3, h4, h5⟩

def ten_tail {x k z : ℕ} (h : Reach x k z) (hx : ds x = 10) : x = 10 ^ k * z := by
  induction h with
  | stop x _ => simp
  | step x k z a b r ih =>
    have hx' : x / ds x = x / 10 := by rw [hx]
    obtain ⟨x', hx'e⟩ : 10 ∣ x := hx ▸ b
    have e : x / 10 = x' := by omega
    have hd : ds x' = 10 := by rw [hx'e, ds_mul10] at hx; exact hx
    have := ih (by rw [hx', e]; exact hd)
    rw [hx', e] at this
    rw [hx'e, this]; ring

inductive Path : ℕ → ℕ → ℕ → Prop
  | refl (x : ℕ) : Path x 0 x
  | step (x k w : ℕ) : 1 < ds x → ds x ∣ x → ds x ≠ 10 → Path (x / ds x) k w → Path x (k + 1) w

def split_reach {x k z : ℕ} (h : Reach x k z) : ∃ j, j ≤ k ∧ Path x (k - j) (10 ^ j * z) := by
  induction h with
  | stop x _ => exact ⟨0, le_rfl, by simpa using Path.refl x⟩
  | step x k z a b r ih =>
    by_cases hs : ds x = 10
    · have := ten_tail (Reach.step x k z a b r) hs
      refine ⟨k + 1, le_rfl, ?_⟩
      rw [Nat.sub_self, ← this]; exact Path.refl x
    · obtain ⟨j, hj, hp⟩ := ih
      refine ⟨j, by omega, ?_⟩
      rw [show k + 1 - j = (k - j) + 1 by omega]
      exact Path.step x _ _ a b hs hp

def ds_pow10 (j m : ℕ) : ds (10 ^ j * m) = ds m := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_comm (10 ^ j) 10, mul_assoc, ds_mul10, ih]

def scale_path {x n w : ℕ} (hp : Path x n w) (j : ℕ) (hj : 10 ^ j ∣ w) :
    10 ^ j ∣ x ∧ Path (x / 10 ^ j) n (w / 10 ^ j) := by
  induction hp with
  | refl x => exact ⟨hj, Path.refl _⟩
  | step x k w a b c p ih =>
    obtain ⟨h1, h2⟩ := ih hj
    obtain ⟨u, hu⟩ := h1
    obtain ⟨y, hy⟩ := b
    have hspos : 0 < ds x := by omega
    have hxy : x / ds x = y := Nat.div_eq_of_eq_mul_right hspos hy
    rw [hxy] at hu h2
    have hx : x = 10 ^ j * (ds x * u) := by
      calc x = ds x * y := hy
        _ = 10 ^ j * (ds x * u) := by rw [hu]; ring
    have hpos : 0 < 10 ^ j := by positivity
    have hm : x / 10 ^ j = ds x * u := Nat.div_eq_of_eq_mul_right hpos hx
    have hdsm : ds (x / 10 ^ j) = ds x := by
      rw [hm]; exact (ds_pow10 j (ds x * u)).symm.trans (congrArg ds hx.symm)
    refine ⟨⟨ds x * u, hx⟩, ?_⟩
    have e2 : x / 10 ^ j / ds (x / 10 ^ j) = u := by
      rw [hdsm, hm, Nat.mul_div_cancel_left _ hspos]
    have e3 : y / 10 ^ j = u := by rw [hu, Nat.mul_div_cancel_left _ hpos]
    rw [e3] at h2
    have := Path.step (x / 10 ^ j) k (w / 10 ^ j) (by rw [hdsm]; exact a)
      (by rw [hdsm, hm]; exact Dvd.intro u rfl) (by rw [hdsm]; exact c) (by rw [e2]; exact h2)
    exact this

def ds_le_len (x : ℕ) : ds x ≤ 9 * (Nat.digits 10 x).length := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp [ds_zero]
    · rw [ds_eq, Nat.digits_def' (by norm_num) h]
      have := ih (x / 10) (Nat.div_lt_self h (by norm_num))
      simp only [List.length_cons]
      have : x % 10 < 10 := Nat.mod_lt _ (by norm_num)
      omega

def G {x k w : ℕ} (hp : Path x k w) (hw : w ∈ LV 0) :
    ∀ x0 i, Chain x0 i x → x0 < 10 ^ (i + k + 2) → x ∈ LV k := by
  induction hp with
  | refl x => intro _ _ _ _; exact hw
  | step x k w a b c p ih =>
    intro x0 i hc hx0
    have hc' := Chain.step hc a b
    have hx' := ih hw x0 (i + 1) hc' (by rw [show i + 1 + k + 2 = i + (k + 1) + 2 by ring]; exact hx0)
    obtain ⟨y, hy⟩ := b
    have hspos : 0 < ds x := by omega
    have hxy : x / ds x = y := Nat.div_eq_of_eq_mul_right hspos hy
    rw [hxy] at hx'
    have hcb := chain_bound hc
    have hbound : x * 472392 < 10 ^ (k + 10) := by
      have h1 : 472392 * 10 ^ i * x < 10 ^ 7 * 10 ^ (i + (k + 1) + 2) :=
        lt_of_le_of_lt hcb (Nat.mul_lt_mul_of_pos_left hx0 (by positivity))
      have e : 10 ^ 7 * 10 ^ (i + (k + 1) + 2) = 10 ^ i * 10 ^ (k + 10) := by
        rw [← pow_add, ← pow_add]; ring_nf
      rw [e, show 472392 * 10 ^ i * x = 10 ^ i * (x * 472392) by ring] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have hx5 : x < 10 ^ (k + 5) := by
      have e : 10 ^ (k + 10) = 10 ^ 5 * 10 ^ (k + 5) := by rw [← pow_add]; ring_nf
      rw [e] at hbound
      generalize 10 ^ (k + 5) = P at hbound ⊢
      omega
    have hlen : (Nat.digits 10 x).length ≤ k + 5 := (Nat.digits_length_le_iff (by norm_num) x).2 hx5
    have hsl := ds_le_len x
    have hypos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · subst h; simp at hy; subst hy; simp [ds_zero] at a
      · exact h
    have hmod : (ds x * (y - 1)) % 9 = 0 := by
      have h1 := ds_mod9 x
      rw [Nat.mul_sub_one]
      have h2 : ds x ≤ ds x * y := Nat.le_mul_of_pos_right _ hypos
      rw [← hy]
      rw [← hy] at h2
      omega
    have hyx : y * ds x = x := by rw [mul_comm]; exact hy.symm
    have hcnd : cnd k y (ds x) = true := by
      unfold cnd
      rw [hyx, dsf_eq (k + 10) x (lt_of_lt_of_le hx5 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq]
      exact ⟨⟨⟨⟨by omega, c⟩, hmod⟩, trivial⟩, hbound⟩
    have := LV_close k y (ds x) hx' (by omega) hcnd
    rwa [hyx] at this

def runC : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | f + 1, x => if 1 < dsf 40 x ∧ x % dsf 40 x = 0 then
      ((runC f (x / dsf 40 x)).1 + 1, (runC f (x / dsf 40 x)).2) else (0, x)

def runC_reach (f x : ℕ) (hx : x < 10 ^ 40)
    (hstop : ¬ (1 < ds (runC f x).2 ∧ ds (runC f x).2 ∣ (runC f x).2)) :
    Reach x (runC f x).1 (runC f x).2 := by
  induction f generalizing x with
  | zero => exact Reach.stop x hstop
  | succ f ih =>
    have hd := dsf_eq 40 x hx
    by_cases hc : 1 < dsf 40 x ∧ x % dsf 40 x = 0
    · have e : runC (f + 1) x = ((runC f (x / dsf 40 x)).1 + 1, (runC f (x / dsf 40 x)).2) := by
        rw [runC, if_pos hc]
      rw [e] at hstop ⊢
      rw [hd] at hc ⊢ hstop
      have hlt : x / ds x < 10 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) hx
      exact Reach.step x _ _ hc.1 (Nat.dvd_of_mod_eq_zero hc.2) (ih _ hlt hstop)
    · have e : runC (f + 1) x = (0, x) := by rw [runC, if_neg hc]
      rw [e] at hstop ⊢
      exact Reach.stop x hstop

def checkQ (a : ℕ) : Bool :=
  decide (a < 10 ^ 40) && decide (0 < (runC 30 a).1) && decide (10 ^ ((runC 30 a).1 + 1) ≤ a) &&
  decide (a < 10 ^ ((runC 30 a).1 + 2)) && decide (10 ≤ (runC 30 a).2) &&
  decide ((runC 30 a).2 < 100) && dsf 40 (runC 30 a).2 == 10 && (runC 30 a).2 % 10 != 0

def len_eq (a k : ℕ) (h1 : 10 ^ (k + 1) ≤ a) (h2 : a < 10 ^ (k + 2)) :
    (Nat.digits 10 a).length = k + 2 := by
  have u := (Nat.digits_length_le_iff (k := k + 2) (by norm_num) a).2 h2
  have v : ¬ (Nat.digits 10 a).length ≤ k + 1 := by
    rw [Nat.digits_length_le_iff (by norm_num)]; omega
  omega

def checkQ_qual (a : ℕ) (h : checkQ a = true) : OMA.S_oeis_a389364.Qualifies a := by
  unfold checkQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hz : (runC 30 a).2 < 10 ^ 40 := by omega
  rw [dsf_eq 40 _ hz] at h6
  rw [qual_iff]
  refine ⟨_, _, runC_reach 30 a h0 ?_, h1, len_eq a _ h2 h3, h4, h5, h6⟩
  rw [h6]; intro ⟨_, hd⟩; exact h7 (Nat.mod_eq_zero_of_dvd hd)

def reach10 {x k z : ℕ} (h : Reach x k z) (hz : ds z = 10) (hx : 0 < x) :
    Reach (10 * x) (k + 1) z := by
  induction h with
  | stop x hn =>
    have e : 10 * x / ds (10 * x) = x := by rw [ds_mul10, hz]; omega
    exact Reach.step (10 * x) 0 x (by rw [ds_mul10, hz]; norm_num)
      (by rw [ds_mul10, hz]; exact Dvd.intro x rfl) (by rw [e]; exact Reach.stop x hn)
  | step x k z a b r ih =>
    have hpos : 0 < x / ds x := Nat.div_pos (Nat.le_of_dvd hx b) (by omega)
    have e : 10 * x / ds (10 * x) = 10 * (x / ds x) := by
      rw [ds_mul10, Nat.mul_div_assoc 10 b]
    exact Reach.step (10 * x) (k + 1) z (by rw [ds_mul10]; exact a)
      (by rw [ds_mul10]; exact Dvd.dvd.mul_left b 10) (by rw [e]; exact ih hz hpos)

def qual10 (x : ℕ) (h : OMA.S_oeis_a389364.Qualifies x) : OMA.S_oeis_a389364.Qualifies (10 * x) := by
  rw [qual_iff] at h ⊢
  obtain ⟨k, z, hR, h1, h2, h3, h4, h5⟩ := h
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at h2
    · exact h
  refine ⟨k + 1, z, reach10 hR h5 hx, by omega, ?_, h3, h4, h5⟩
  rw [Nat.digits_def' (by norm_num) (by omega)]
  simp only [List.length_cons]
  rw [show 10 * x / 10 = x by omega, h2]

def qual_pow (x e : ℕ) (h : OMA.S_oeis_a389364.Qualifies x) :
    OMA.S_oeis_a389364.Qualifies (x * 10 ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih => rw [pow_succ, ← mul_assoc, mul_comm _ 10]; exact qual10 _ ih

def orig_check : OMA.S_oeis_a389364.origins.all checkQ = true := by decide +kernel

def orig_qual (a : ℕ) (ha : a ∈ OMA.S_oeis_a389364.origins) : OMA.S_oeis_a389364.Qualifies a := by
  have := orig_check
  rw [List.all_eq_true] at this
  exact checkQ_qual a (this a ha)

def endE : ∀ z, z < 100 → 10 ≤ z → dsf 2 z = 10 → z ∈ LV 0 := by decide +kernel

def endE_orig : ∀ z ∈ LV 0, 10 * z ∈ OMA.S_oeis_a389364.origins := by decide +kernel

def comp (h : ℕ) (hq : OMA.S_oeis_a389364.Qualifies h) :
    ∃ a ∈ OMA.S_oeis_a389364.origins, ∃ e : ℕ, h = a * 10 ^ e := by
  obtain ⟨k, z, hR, hk, hD, hz1, hz2, hz3⟩ := (qual_iff h).1 hq
  have hzE : z ∈ LV 0 := endE z hz2 hz1 (by rw [dsf_eq 2 z (by norm_num; omega)]; exact hz3)
  obtain ⟨j, hj, hp⟩ := split_reach hR
  by_cases hn : k - j = 0
  · have hjk : j = k := by omega
    rw [hn] at hp
    cases hp
    refine ⟨10 * z, endE_orig z hzE, k - 1, ?_⟩
    rw [hjk, mul_comm 10 z, mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega, mul_comm]
  · obtain ⟨hdvd, hp'⟩ := scale_path hp j (Dvd.intro z rfl)
    have hpos : 0 < 10 ^ j := by positivity
    rw [Nat.mul_div_cancel_left _ hpos] at hp'
    obtain ⟨g, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left _ hpos] at hp'
    have hg : 0 < g := by
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0; simp at hD
      · exact h0
    rw [Nat.digits_base_pow_mul (by norm_num) hg] at hD
    simp only [List.length_append, List.length_replicate] at hD
    have hgl : (Nat.digits 10 g).length = (k - j) + 2 := by omega
    have hg2 : g < 10 ^ ((k - j) + 2) := by
      rw [← hgl]; exact Nat.lt_base_pow_length_digits (by norm_num)
    have hg1 : 10 ^ ((k - j) + 1) ≤ g := by
      by_contra hc
      have := (Nat.digits_length_le_iff (b := 10) (k := (k - j) + 1) (by norm_num) g).2 (by omega)
      omega
    have hmem := G hp' hzE g 0 Chain.refl (by simpa using hg2)
    rcases Nat.lt_or_ge (k - j) 8 with h8 | h8
    · refine ⟨g, LV_orig (k - j) (by omega) g hmem hg1 hg2, j, by ring⟩
    · rw [LV_big _ h8] at hmem; simp at hmem

def orig_lt : ∀ a ∈ OMA.S_oeis_a389364.origins, 0 < a ∧ a ≤ 74401740 := by decide +kernel

def orig_noshift : ∀ a ∈ OMA.S_oeis_a389364.origins, ∀ g ∈ List.range 9, 1 ≤ g →
    a % 10 ^ g = 0 → a / 10 ^ g ∉ OMA.S_oeis_a389364.origins := by decide +kernel

def noshift (a c g : ℕ) (ha : a ∈ OMA.S_oeis_a389364.origins)
    (hc : c ∈ OMA.S_oeis_a389364.origins) (hg : 1 ≤ g) (h : a = c * 10 ^ g) : False := by
  have h1 := orig_lt a ha
  have h2 := orig_lt c hc
  rcases Nat.lt_or_ge g 9 with h9 | h9
  · have hpos : 0 < 10 ^ g := by positivity
    apply orig_noshift a ha g (List.mem_range.2 h9) hg
    · rw [h]; simp
    · rw [h, Nat.mul_div_cancel _ hpos]; exact hc
  · have : 10 ^ 9 ≤ 10 ^ g := Nat.pow_le_pow_right (by norm_num) h9
    have : 10 ^ 9 ≤ c * 10 ^ g := le_trans this (Nat.le_mul_of_pos_left _ h2.1)
    omega

def prim_iff (h : ℕ) : OMA.S_oeis_a389364.Primitive h ↔ h ∈ OMA.S_oeis_a389364.origins := by
  constructor
  · rintro ⟨hq, hn⟩
    obtain ⟨a, ha, e, rfl⟩ := comp h hq
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simpa using ha
    · exact absurd ⟨a, e, orig_qual a ha, he, rfl⟩ hn
  · intro ha
    refine ⟨orig_qual h ha, ?_⟩
    rintro ⟨b, e, hb, he, rfl⟩
    obtain ⟨c, hc, f, rfl⟩ := comp b hb
    exact noshift _ c (f + e) ha hc (by omega) (by rw [pow_add]; ring)

def orig_max : ∀ a ∈ OMA.S_oeis_a389364.origins, a ≤ 9723402 ∨ a = 74401740 := by decide +kernel

end OMA.Aux389364

theorem OMA.solution : type_of% @OMA.S_oeis_a389364.main := by
  refine ⟨(OMA.Aux389364.prim_iff _).2 (by decide), (OMA.Aux389364.prim_iff _).2 (by decide),
    OMA.Aux389364.prim_iff, ?_, ?_, by rfl⟩
  · intro h
    constructor
    · exact OMA.Aux389364.comp h
    · rintro ⟨a, ha, e, rfl⟩
      exact OMA.Aux389364.qual_pow a e (OMA.Aux389364.orig_qual a ha)
  · intro h hp
    exact OMA.Aux389364.orig_max h ((OMA.Aux389364.prim_iff h).1 hp)
