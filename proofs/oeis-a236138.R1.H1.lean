import OMAReductions.R_oeis_a236138_R1
import Mathlib

/-! The kernel walks `j = 0, 1, 2, ...`, certifying each `j` prime (trial division) or composite
(a divisor), and matches the primes against a list `PL` of the first 300 primes, so that
`Nat.nth Nat.Prime i = PL[i]` and `pr j = PL[j - 1]`. For each `73 < n ≤ 500` a witness `(k, p)` is
checked: `3 (p + 1) = 3 φ(k) + φ(n - k)` and the three primality conditions. -/

namespace OMA.Helpers.A236138H1

/-- Trial division by `d, d + 2, d + 4, ...` with fuel `f`; `true` means no divisor was found
below the square root. -/
def td (n f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (ih (d + 2)))) f

/-- A kernel-friendly primality test. -/
def isP (n : ℕ) : Bool := Nat.beq n 2 || (Nat.ble 2 n && !Nat.beq (n % 2) 0 && td n n 3)

theorem td_zero (n d : ℕ) : td n 0 d = false := rfl

theorem td_succ (n f d : ℕ) : td n (f + 1) d =
    cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (td n f (d + 2))) := rfl

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro e
  rw [e, Nat.beq_refl] at h
  exact Bool.noConfusion h

theorem blt_false_of_not {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hc) h

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m * m ≤ n → m % 2 = d % 2 → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [td_zero] at h
  | succ f ih =>
    intro d h m hdm hmm hpar hdvd
    rw [td_succ] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [blt_false_of_not h1] at h
      by_cases h2 : n % d = 0
      · have hb2 : Nat.beq (n % d) 0 = true := by rw [h2]; rfl
        rw [hb2] at h
        exact Bool.noConfusion h
      · rw [beq_false_of_ne h2] at h
        simp only [cond_false] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 2) h m (by omega) hmm (by omega) hdvd

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨h2, hodd⟩, htd⟩
  · have : n = 2 := Nat.eq_of_beq_eq_true h
    subst this
    exact Nat.prime_two
  · have h2' : 2 ≤ n := Nat.le_of_ble_eq_true h2
    have hodd' : n % 2 ≠ 0 := ne_of_beq_false hodd
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2', fun m hm hms hdvd => ?_⟩
    rw [Nat.le_sqrt] at hms
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact hodd' (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero he).trans hdvd))
    · have hm3 : 3 ≤ m := by omega
      exact td_sound n n 3 htd m hm3 hms (by omega) hdvd


/-- Some `d' ≥ d` with `d' * d' ≤ n` divides `n` (fuel `f`). -/
def hasDiv (n : ℕ) (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt n (d * d)) false (cond (Nat.beq (n % d) 0) true (ih (d + 1)))) f

theorem hasDiv_sound (n : ℕ) : ∀ f d, 2 ≤ d → hasDiv n f d = true → ¬ n.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; exact absurd h (by simp [hasDiv])
  | succ f ih =>
    intro d hd h
    have h' : cond (Nat.blt n (d * d)) false (cond (Nat.beq (n % d) 0) true (hasDiv n f (d + 1)))
      = true := h
    cases hb : Nat.blt n (d * d)
    · rw [hb, cond_false] at h'
      cases hm : Nat.beq (n % d) 0
      · rw [hm, cond_false] at h'
        exact ih (d + 1) (by omega) h'
      · simp only [Nat.beq_eq] at hm
        have hb' : ¬ n < d * d := fun hc => by
          rw [show Nat.blt n (d * d) = true from Nat.blt_eq.mpr hc] at hb
          cases hb
        intro hp
        have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero hm
        rcases (Nat.dvd_prime hp).mp hdv with e | e
        · omega
        · subst e
          have := hp.two_le
          nlinarith
    · rw [hb] at h'
      simp at h'

set_option maxRecDepth 100000 in
/-- The first primes. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]

/-- Walk `j, j + 1, ...` (fuel `f`), matching the primes in order against `L`. -/
def walk (f : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ L => L.isEmpty)
    (fun _ ih j L => match L with
      | [] => true
      | x :: L' => cond (isP j) (Nat.beq x j && ih (j + 1) L')
          ((Nat.blt j 2 || hasDiv j j 2) && ih (j + 1) (x :: L'))) f

theorem walk_sound : ∀ f j L c, walk f j L = true → Nat.count Nat.Prime j = c →
    ∀ i, (hi : i < L.length) → Nat.nth Nat.Prime (c + i) = L[i] := by
  intro f
  induction f with
  | zero =>
    intro j L c h _ i hi
    have : L = [] := by simpa [walk] using h
    subst this; simp at hi
  | succ f ih =>
    intro j L c h hc i hi
    rcases L with _ | ⟨x, L'⟩
    · simp at hi
    have h' : cond (isP j) (Nat.beq x j && walk f (j + 1) L')
        ((Nat.blt j 2 || hasDiv j j 2) && walk f (j + 1) (x :: L')) = true := h
    cases hp : isP j
    · rw [hp, cond_false, Bool.and_eq_true, Bool.or_eq_true] at h'
      have hnp : ¬ j.Prime := by
        rcases h'.1 with h1 | h1
        · simp only [Nat.blt_eq] at h1
          intro hj; have := hj.two_le; omega
        · exact hasDiv_sound j j 2 le_rfl h1
      have hc' : Nat.count Nat.Prime (j + 1) = c := by
        rw [Nat.count_succ, if_neg hnp, hc, add_zero]
      exact ih (j + 1) (x :: L') c h'.2 hc' i hi
    · rw [hp, cond_true, Bool.and_eq_true] at h'
      have hxj : x = j := by simpa using h'.1
      have hjp : j.Prime := isP_sound j hp
      rcases i with _ | i
      · simp only [List.getElem_cons_zero, add_zero]
        rw [hxj, ← hc]
        exact Nat.nth_count hjp
      · have hc' : Nat.count Nat.Prime (j + 1) = c + 1 := by
          rw [Nat.count_succ, if_pos hjp, hc]
        have := ih (j + 1) L' (c + 1) h'.2 hc' i (by simp at hi; omega)
        simp only [List.getElem_cons_succ]
        rw [← this]
        congr 1
        omega

theorem walk_PL : walk 1989 0 PL = true := by decide +kernel

theorem nth_PL (i : ℕ) (hi : i < PL.length) : Nat.nth Nat.Prime i = PL.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi]
  have := walk_sound _ 0 PL 0 walk_PL (by simp) i hi
  simpa using this

/-- The check of a witness `(k, p)` for `n`. -/
def good (n : ℕ) (w : ℕ × ℕ) : Bool :=
  Nat.blt 0 w.1 && Nat.blt w.1 n &&
    Nat.beq (3 * (w.2 + 1)) (3 * Nat.totient w.1 + Nat.totient (n - w.1)) && isP w.2 &&
    Nat.blt (w.2 - 1 - 1) 300 && Nat.blt ((w.2 - 1) / 2 - 1) 300 &&
    isP (PL.getD (w.2 - 1 - 1) 0 - (w.2 - 1)) &&
    isP (PL.getD (w.2 - 1 - 1) 0 - 2 * PL.getD ((w.2 - 1) / 2 - 1) 0)

/-- Witnesses for `n = 74, ..., 500`. -/
def W : List (ℕ × ℕ) := [(13, 31), (5, 11), (27, 31), (5, 11), (8, 11), (58, 31), (8, 11), (38, 31), (10, 11), (5, 11), (12, 11), (23, 31), (7, 31), (26, 31), (9, 31), (5, 11), (12, 11), (35, 31), (8, 11), (14, 31), (10, 11), (5, 11), (12, 11), (18, 31), (8, 11), (25, 31), (10, 11), (25, 31), (12, 11), (26, 31), (52, 31), (19, 31), (13, 31), (16, 31), (46, 31), (33, 31), (15, 31), (16, 31), (13, 31), (27, 31), (21, 31), (20, 31), (77, 67), (19, 31), (44, 31), (24, 31), (21, 31), (17, 31), (17, 31), (39, 31), (38, 31), (26, 31), (15, 31), (16, 31), (49, 67), (17, 31), (52, 31), (20, 31), (15, 31), (16, 31), (5, 31), (13, 31), (32, 31), (8, 31), (34, 31), (10, 31), (54, 31), (12, 31), (52, 31), (21, 31), (32, 31), (11, 31), (34, 31), (17, 31), (26, 31), (77, 67), (15, 31), (16, 31), (5, 31), (48, 31), (57, 67), (8, 31), (22, 31), (10, 31), (36, 31), (12, 31), (36, 31), (15, 31), (16, 31), (15, 31), (16, 31), (7, 31), (20, 31), (9, 31), (16, 31), (99, 67), (19, 67), (74, 67), (14, 31), (17, 31), (17, 67), (21, 31), (18, 31), (5, 31), (27, 67), (81, 67), (8, 31), (47, 67), (10, 31), (53, 67), (12, 31), (17, 31), (17, 67), (65, 67), (32, 31), (32, 67), (34, 31), (34, 67), (48, 31), (53, 67), (122, 67), (76, 67), (15, 67), (15, 31), (5, 67), (13, 31), (32, 31), (5, 31), (3, 67), (4, 67), (8, 31), (6, 67), (10, 31), (21, 31), (12, 31), (40, 67), (20, 31), (13, 31), (26, 31), (41, 67), (24, 31), (69, 67), (13, 67), (48, 67), (33, 67), (21, 31), (30, 31), (53, 67), (36, 31), (126, 67), (15, 67), (16, 67), (5, 67), (17, 31), (13, 67), (8, 67), (116, 67), (10, 67), (15, 67), (12, 67), (36, 31), (50, 67), (20, 31), (15, 31), (16, 31), (30, 67), (24, 31), (24, 67), (20, 31), (15, 31), (16, 31), (37, 67), (24, 31), (30, 67), (20, 31), (15, 31), (16, 31), (36, 67), (24, 31), (52, 67), (17, 67), (138, 67), (98, 67), (42, 67), (13, 67), (52, 67), (29, 67), (37, 67), (106, 67), (5, 31), (30, 31), (57, 67), (8, 31), (15, 31), (10, 31), (32, 67), (12, 31), (26, 67), (20, 31), (28, 67), (13, 67), (37, 67), (24, 31), (29, 67), (82, 67), (72, 67), (156, 67), (36, 67), (21, 67), (58, 67), (76, 67), (15, 31), (16, 31), (26, 67), (149, 193), (28, 67), (20, 31), (69, 67), (157, 179), (267, 179), (15, 67), (16, 67), (5, 67), (36, 67), (25, 67), (5, 31), (30, 31), (10, 67), (8, 31), (12, 67), (10, 31), (157, 179), (12, 31), (39, 67), (92, 67), (30, 67), (25, 67), (187, 179), (15, 67), (16, 67), (76, 67), (29, 67), (106, 67), (20, 67), (33, 67), (179, 193), (52, 67), (19, 67), (114, 67), (50, 67), (46, 67), (33, 67), (92, 67), (30, 67), (130, 67), (25, 67), (64, 67), (17, 67), (108, 67), (17, 67), (68, 67), (41, 67), (44, 67), (29, 67), (70, 67), (29, 67), (25, 67), (187, 179), (50, 67), (37, 67), (58, 67), (57, 67), (32, 67), (157, 179), (32, 67), (37, 67), (34, 67), (63, 67), (84, 67), (245, 179), (40, 67), (17, 67), (40, 67), (13, 67), (66, 67), (44, 67), (138, 67), (39, 67), (5, 67), (57, 67), (48, 67), (8, 67), (58, 67), (10, 67), (58, 67), (12, 67), (26, 67), (163, 193), (28, 67), (37, 67), (52, 67), (51, 67), (60, 67), (15, 67), (16, 67), (29, 67), (36, 67), (66, 67), (20, 67), (237, 179), (101, 193), (157, 179), (24, 67), (149, 179), (64, 67), (25, 67), (132, 67), (5, 67), (30, 67), (5, 67), (8, 67), (25, 67), (8, 67), (33, 67), (10, 67), (63, 67), (12, 67), (3, 67), (4, 67), (33, 67), (6, 67), (13, 67), (64, 67), (316, 179), (44, 67), (149, 179), (68, 67), (157, 197), (76, 67), (21, 67), (44, 67), (257, 281), (335, 281), (57, 67), (26, 67), (13, 67), (28, 67), (5, 67), (80, 67), (63, 67), (8, 67), (29, 67), (10, 67), (21, 67), (12, 67), (51, 67), (50, 67), (314, 179), (26, 67), (15, 67), (16, 67), (274, 179), (66, 67), (35, 67), (20, 67), (169, 179), (73, 193), (39, 67), (24, 67), (13, 67), (71, 193), (251, 281), (66, 67), (5, 67), (30, 67), (15, 67), (8, 67), (21, 67), (10, 67), (5, 67), (12, 67), (149, 179), (8, 67), (25, 67), (10, 67), (45, 67), (12, 67), (149, 179), (41, 179), (25, 67), (30, 67), (33, 67), (36, 67), (243, 193), (59, 193), (25, 67), (37, 179), (33, 67), (42, 67), (142, 179), (72, 67), (163, 193), (44, 67), (33, 67), (69, 179), (29, 67), (59, 197), (5, 67), (44, 67), (63, 67), (8, 67), (118, 179), (10, 67), (163, 197), (12, 67), (33, 67), (57, 179), (17, 67), (53, 197), (25, 67), (50, 67), (134, 179), (63, 179), (201, 179), (66, 67), (163, 193), (43, 193)]

/-- `okW L s` checks `n = s + 1, s + 2, ...` against the witnesses in `L`. -/
def okW (L : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih s => good (s + 1) w && ih (s + 1)) L

theorem okW_sound : ∀ L s, okW L s = true → ∀ n, s < n → n ≤ s + L.length →
    ∃ w, good n w = true := by
  intro L
  induction L with
  | nil => intro s _ n h1 h2; simp at h2; omega
  | cons w L ih =>
    intro s hw n h1 h2
    have hw' : (good (s + 1) w && okW L (s + 1)) = true := hw
    rw [Bool.and_eq_true] at hw'
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h | hlt
    · subst h; exact ⟨w, hw'.1⟩
    · exact ih (s + 1) hw'.2 n (by omega) (by simp at h2; omega)

theorem okW_true : okW W 73 = true := by decide +kernel

theorem W_length : W.length = 427 := by decide +kernel

theorem PL_length : PL.length = 300 := by decide +kernel

theorem pr_eq (j : ℕ) (h : j - 1 < 300) : OMA.S_oeis_a236138.pr j = PL.getD (j - 1) 0 := by
  unfold OMA.S_oeis_a236138.pr
  exact nth_PL _ (by rw [PL_length]; omega)

end OMA.Helpers.A236138H1

open OMA.Helpers.A236138H1 in
theorem OMA.solution : OMA.R_oeis_a236138_R1.H1 := by
  intro n h73 h500
  obtain ⟨w, hw⟩ := okW_sound W 73 okW_true n h73 (by rw [W_length]; omega)
  unfold good at hw
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hk0, hkn⟩, he⟩, hp⟩, hb1⟩, hb2⟩, hq1⟩, hq2⟩ := hw
  refine ⟨w.1, w.2, hk0, hkn, he, isP_sound _ hp, ?_, ?_⟩
  · rw [pr_eq _ hb1]; exact isP_sound _ hq1
  · rw [pr_eq _ hb1, pr_eq _ hb2]; exact isP_sound _ hq2
