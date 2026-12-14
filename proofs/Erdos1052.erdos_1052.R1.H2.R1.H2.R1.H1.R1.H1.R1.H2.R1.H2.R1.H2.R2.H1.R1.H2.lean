import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2
-/

namespace OMA.P_Erdos1052_H2R1H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

-- =========================================================================
-- SECTION 1: Mod-105 Bellman tree weights (depth 5 lookahead)
-- =========================================================================

def isV105 (n : ℕ) : Bool :=
  n % 3 == 1 && (n % 5 == 1 || n % 5 == 2 || n % 5 == 3) &&
    (n % 7 == 1 || n % 7 == 2 || n % 7 == 3 || n % 7 == 4 || n % 7 == 5)

def α0Nat (n : ℕ) : ℕ :=
  match n % 105 with
  | 1 => 1000000
  | 16 => 1000000
  | 22 => 503940
  | 31 => 1000000
  | 37 => 570377
  | 43 => 7877
  | 46 => 196429
  | 52 => 571415
  | 58 => 125987
  | 61 => 1000000
  | 67 => 31499
  | 73 => 140751
  | 82 => 562995
  | 88 => 142596
  | 103 => 142827
  | _ => 1000000

def αge128Nat (n : ℕ) : ℕ :=
  match n % 105 with
  | 1 => 11750
  | 16 => 12277
  | 22 => 124
  | 31 => 12211
  | 37 => 1969
  | 43 => 7875
  | 46 => 3907
  | 52 => 2200
  | 58 => 8913
  | 61 => 12269
  | 67 => 2229
  | 73 => 8929
  | 82 => 2232
  | 88 => 493
  | 103 => 8797
  | _ => 1000000

def α0 (n : ℕ) : ℚ := (α0Nat n : ℚ) / 1000000
def αge128 (n : ℕ) : ℚ := (αge128Nat n : ℚ) / 1000000

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem ceilDiv_spec {a b : ℕ} (hb : 0 < b) : (a : ℚ) / (b : ℚ) ≤ (ceilDiv a b : ℚ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    have h3 : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
    omega
  exact_mod_cast h

lemma isV105_mod (n : ℕ) : isV105 (n % 105) = isV105 n := by
  simp only [isV105]
  have h3 : n % 105 % 3 = n % 3 := by omega
  have h5 : n % 105 % 5 = n % 5 := by omega
  have h7 : n % 105 % 7 = n % 7 := by omega
  rw [h3, h5, h7]

lemma α0Nat_mod (n : ℕ) : α0Nat (n % 105) = α0Nat n := by
  simp only [α0Nat, Nat.mod_mod]

lemma αge128Nat_mod (n : ℕ) : αge128Nat (n % 105) = αge128Nat n := by
  simp only [αge128Nat, Nat.mod_mod]

lemma mod105_mul_sub_one (k c : ℕ) (hc : 1 ≤ c) (hk : 1 ≤ k) :
    (k * c - 1) % 105 = (k * (c % 105) + 104) % 105 := by
  have h1 : 1 ≤ k * c := Nat.mul_le_mul hk hc
  have hdiv : 105 * (c / 105) + c % 105 = c := Nat.div_add_mod c 105
  have heq : (k * c - 1) + 105 = (k * (c % 105) + 104) + 105 * (k * (c / 105)) := by
    have : k * c = 105 * (k * (c / 105)) + k * (c % 105) := by
      calc k * c = k * (105 * (c / 105) + c % 105) := by rw [hdiv]
        _ = 105 * (k * (c / 105)) + k * (c % 105) := by ring
    omega
  have hmod : ((k * c - 1) + 105) % 105 = (k * c - 1) % 105 := by omega
  rw [← hmod, heq, Nat.add_mul_mod_self_left]

def checkAlphaTable : Bool :=
  (List.range 105).all fun r =>
    if isV105 r then
      α0Nat r <= 1000000 &&
      αge128Nat r <= α0Nat r &&
      62 <= αge128Nat r &&
      (let p2 := (2 * r + 104) % 105
       !isV105 p2 || 1000000 + α0Nat p2 <= 2 * α0Nat r) &&
      (let p8 := (8 * r + 104) % 105
       !isV105 p8 || 1000000 + α0Nat p8 <= 8 * α0Nat r) &&
      (let p32 := (32 * r + 104) % 105
       !isV105 p32 || 1000000 + α0Nat p32 <= 32 * α0Nat r) &&
      (let p128 := (128 * r + 104) % 105
       !isV105 p128 || 1000000 + α0Nat p128 <= 128 * αge128Nat r) &&
      (let p512 := (512 * r + 104) % 105
       !isV105 p512 || 1000000 + α0Nat p512 <= 512 * αge128Nat r) &&
      (let p2048 := (2048 * r + 104) % 105
       !isV105 p2048 || 1000000 + α0Nat p2048 <= 2048 * αge128Nat r) &&
      (let p8192 := (8192 * r + 104) % 105
       !isV105 p8192 || 1000000 + α0Nat p8192 <= 8192 * αge128Nat r)
    else true

theorem checkAlphaTable_ok : checkAlphaTable = true := by decide

lemma alphaTable_at (r : ℕ) (hr : r < 105) (hv : isV105 r = true) :
    α0Nat r ≤ 1000000 ∧
    αge128Nat r ≤ α0Nat r ∧
    62 ≤ αge128Nat r ∧
    (isV105 ((2 * r + 104) % 105) = true → 1000000 + α0Nat ((2 * r + 104) % 105) ≤ 2 * α0Nat r) ∧
    (isV105 ((8 * r + 104) % 105) = true → 1000000 + α0Nat ((8 * r + 104) % 105) ≤ 8 * α0Nat r) ∧
    (isV105 ((32 * r + 104) % 105) = true → 1000000 + α0Nat ((32 * r + 104) % 105) ≤ 32 * α0Nat r) ∧
    (isV105 ((128 * r + 104) % 105) = true → 1000000 + α0Nat ((128 * r + 104) % 105) ≤ 128 * αge128Nat r) ∧
    (isV105 ((512 * r + 104) % 105) = true → 1000000 + α0Nat ((512 * r + 104) % 105) ≤ 512 * αge128Nat r) ∧
    (isV105 ((2048 * r + 104) % 105) = true → 1000000 + α0Nat ((2048 * r + 104) % 105) ≤ 2048 * αge128Nat r) ∧
    (isV105 ((8192 * r + 104) % 105) = true → 1000000 + α0Nat ((8192 * r + 104) % 105) ≤ 8192 * αge128Nat r) := by
  have h := List.all_eq_true.mp checkAlphaTable_ok r (List.mem_range.mpr hr)
  simp only [hv, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
    fun hm => h.1.1.1.1.1.1.2.resolve_left (by simp [hm]),
    fun hm => h.1.1.1.1.1.2.resolve_left (by simp [hm]),
    fun hm => h.1.1.1.1.2.resolve_left (by simp [hm]),
    fun hm => h.1.1.1.2.resolve_left (by simp [hm]),
    fun hm => h.1.1.2.resolve_left (by simp [hm]),
    fun hm => h.1.2.resolve_left (by simp [hm]),
    fun hm => h.2.resolve_left (by simp [hm])⟩

noncomputable def stepAlpha (α : ℕ → ℚ) (c : ℕ) : ℚ :=
  max (if (2 * c - 1).Prime ∧ isV105 (2 * c - 1) = true then (1 + α (2 * c - 1)) / 2 else 0)
    (max (if (8 * c - 1).Prime ∧ isV105 (8 * c - 1) = true then (1 + α (8 * c - 1)) / 8 else 0)
      (max (if (32 * c - 1).Prime ∧ isV105 (32 * c - 1) = true then (1 + α (32 * c - 1)) / 32 else 0)
        (αge128 c)))

noncomputable def αN : ℕ → ℕ → ℚ
  | 0, c => α0 c
  | n + 1, c => stepAlpha (αN n) c

noncomputable def β_gen (p : ℕ) : ℚ :=
  if isV105 p = true then 1 + (1 + αN 5 p) / ((p : ℚ) - 1)
  else ((p : ℚ) + 1) / ((p : ℚ) - 1)

lemma α0_nonneg (c : ℕ) : 0 ≤ α0 c := by unfold α0; positivity
lemma αge128_nonneg (c : ℕ) : 0 ≤ αge128 c := by unfold αge128; positivity

lemma α0_le_one (c : ℕ) : α0 c ≤ 1 := by
  by_cases hv : isV105 c = true
  · have h := (alphaTable_at (c % 105) (Nat.mod_lt _ (by decide)) (by rwa [isV105_mod])).1
    rw [α0Nat_mod] at h
    unfold α0
    rw [div_le_one (by norm_num)]
    exact_mod_cast h
  · unfold α0 α0Nat
    have hlt : c % 105 < 105 := Nat.mod_lt _ (by decide)
    have hle : α0Nat c ≤ 1000000 := by
      have : ∀ r < 105, α0Nat r ≤ 1000000 := by decide
      rw [← α0Nat_mod]; exact this _ hlt
    rw [div_le_one (by norm_num)]
    exact_mod_cast hle

lemma stepAlpha_mono {α α' : ℕ → ℚ} (h : ∀ c, isV105 c = true → α c ≤ α' c)
    (c : ℕ) : stepAlpha α c ≤ stepAlpha α' c := by
  unfold stepAlpha
  gcongr
  · split_ifs with hc
    · have := h (2 * c - 1) hc.2; linarith
    · rfl
  · split_ifs with hc
    · have := h (8 * c - 1) hc.2; linarith
    · rfl
  · split_ifs with hc
    · have := h (32 * c - 1) hc.2; linarith
    · rfl

lemma stepAlpha_α0_le (c : ℕ) (hv : isV105 c = true) : stepAlpha α0 c ≤ α0 c := by
  have hc1 : 1 ≤ c := by
    by_contra h0
    have : c = 0 := by omega
    subst this; simp [isV105] at hv
  have htab := alphaTable_at (c % 105) (Nat.mod_lt _ (by decide)) (by rwa [isV105_mod])
  rw [α0Nat_mod, αge128Nat_mod] at htab
  unfold stepAlpha
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · split_ifs with h2
    · have hm : isV105 ((2 * (c % 105) + 104) % 105) = true := by
        rw [← mod105_mul_sub_one 2 c hc1 (by decide), isV105_mod]; exact h2.2
      have hle := htab.2.2.2.1 hm
      rw [← mod105_mul_sub_one 2 c hc1 (by decide), α0Nat_mod] at hle
      unfold α0
      have hq : (1000000 : ℚ) + (α0Nat (2 * c - 1) : ℚ) ≤ 2 * (α0Nat c : ℚ) := by exact_mod_cast hle
      linarith
    · exact α0_nonneg c
  · split_ifs with h8
    · have hm : isV105 ((8 * (c % 105) + 104) % 105) = true := by
        rw [← mod105_mul_sub_one 8 c hc1 (by decide), isV105_mod]; exact h8.2
      have hle := htab.2.2.2.2.1 hm
      rw [← mod105_mul_sub_one 8 c hc1 (by decide), α0Nat_mod] at hle
      unfold α0
      have hq : (1000000 : ℚ) + (α0Nat (8 * c - 1) : ℚ) ≤ 8 * (α0Nat c : ℚ) := by exact_mod_cast hle
      linarith
    · exact α0_nonneg c
  · split_ifs with h32
    · have hm : isV105 ((32 * (c % 105) + 104) % 105) = true := by
        rw [← mod105_mul_sub_one 32 c hc1 (by decide), isV105_mod]; exact h32.2
      have hle := htab.2.2.2.2.2.1 hm
      rw [← mod105_mul_sub_one 32 c hc1 (by decide), α0Nat_mod] at hle
      unfold α0
      have hq : (1000000 : ℚ) + (α0Nat (32 * c - 1) : ℚ) ≤ 32 * (α0Nat c : ℚ) := by exact_mod_cast hle
      linarith
    · exact α0_nonneg c
  · unfold αge128 α0
    have hq : (αge128Nat c : ℚ) ≤ (α0Nat c : ℚ) := by exact_mod_cast htab.2.1
    linarith

lemma αN_succ_le : ∀ n c, isV105 c = true → αN (n + 1) c ≤ αN n c
  | 0, c, hv => stepAlpha_α0_le c hv
  | n + 1, c, _ => stepAlpha_mono (fun x hx => αN_succ_le n x hx) c

lemma αN_le_α0 : ∀ n c, isV105 c = true → αN n c ≤ α0 c
  | 0, _, _ => le_rfl
  | n + 1, c, hv => (αN_succ_le n c hv).trans (αN_le_α0 n c hv)

lemma αN_nonneg : ∀ n c, 0 ≤ αN n c
  | 0, c => α0_nonneg c
  | _n + 1, c => (αge128_nonneg c).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma αN_le_one (n c : ℕ) (hv : isV105 c = true) : αN n c ≤ 1 :=
  (αN_le_α0 n c hv).trans (α0_le_one c)

lemma stepAlpha_α5_le (c : ℕ) (hv : isV105 c = true) : stepAlpha (αN 5) c ≤ αN 5 c :=
  αN_succ_le 5 c hv

lemma β_gen_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ β_gen p ∧ β_gen p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold β_gen
  split_ifs with hv
  · have h0 := αN_nonneg 5 p
    have h1 := αN_le_one 5 p hv
    constructor
    · rw [one_add_div (by positivity), one_add_div (by linarith), div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    · rw [one_add_div (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · exact ⟨one_add_le_B hp, le_rfl⟩

-- Exact algebraic transition lemma: works for ALL M >= 2 and c >= 2!
lemma step_pow2_aux {c p : ℕ} {M ap ac : ℚ} (hc : 2 ≤ c) (hM : 2 ≤ M)
    (hap0 : 0 ≤ ap) (_hap1 : ap ≤ 1) (hac0 : 0 ≤ ac) (hac1 : ac ≤ 1)
    (hge : M * (c : ℚ) - 1 ≤ (p : ℚ)) (hrel : 1 + ap ≤ M * ac) :
    (1 + 1 / (c : ℚ)) * (1 + (1 + ap) / ((p : ℚ) - 1)) ≤ 1 + (1 + ac) / ((c : ℚ) - 1) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hden_p : (0 : ℚ) < (p : ℚ) - 1 := by nlinarith
  have hden_m : (0 : ℚ) < M * (c : ℚ) - 2 := by nlinarith
  have hfrac : (1 + ap) / ((p : ℚ) - 1) ≤ (1 + ap) / (M * (c : ℚ) - 2) :=
    div_le_div_of_nonneg_left (by linarith) hden_m (by linarith)
  have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  refine (mul_le_mul_of_nonneg_left (show 1 + (1 + ap) / ((p : ℚ) - 1) ≤ 1 + (1 + ap) / (M * (c : ℚ) - 2) by linarith) h0).trans ?_
  rw [one_add_div (by positivity), one_add_div hden_m.ne', one_add_div (by linarith),
    div_mul_div_comm, div_le_div_iff₀ (by positivity) (by linarith)]
  have id_eq :
      ((c : ℚ) - 1 + (1 + ac)) * ((c : ℚ) * (M * (c : ℚ) - 2)) -
        ((c : ℚ) + 1) * (M * (c : ℚ) - 2 + (1 + ap)) * ((c : ℚ) - 1) =
      (M * ac - 1 - ap) * ((c : ℚ) ^ 2 - 1) +
        (M - 2) * (c : ℚ) + 2 * (1 - ac) * ((c : ℚ) - 1) + (M - 2) * ac := by ring
  have hnn : 0 ≤ (M * ac - 1 - ap) * ((c : ℚ) ^ 2 - 1) +
      (M - 2) * (c : ℚ) + 2 * (1 - ac) * ((c : ℚ) - 1) + (M - 2) * ac := by
    have t1 : 0 ≤ (M * ac - 1 - ap) * ((c : ℚ) ^ 2 - 1) := mul_nonneg (by linarith) (by nlinarith)
    have t2 : 0 ≤ (M - 2) * (c : ℚ) := mul_nonneg (by linarith) (by linarith)
    have t3 : 0 ≤ 2 * (1 - ac) * ((c : ℚ) - 1) := mul_nonneg (by linarith) (by linarith)
    have t4 : 0 ≤ (M - 2) * ac := mul_nonneg (by linarith) hac0
    linarith
  linarith

-- =========================================================================
-- SECTION 2: Cert evaluator (pure Nat scaled by 10^6) and soundness!
-- =========================================================================

inductive AlphaCert : Type
  | leaf : AlphaCert
  | node : ℕ → ℕ → ℕ → AlphaCert → AlphaCert → AlphaCert → AlphaCert

abbrev L := AlphaCert.leaf
abbrev N := AlphaCert.node

def evalAlphaNat : AlphaCert → ℕ → ℕ → Option ℕ
  | AlphaCert.leaf, _, c => some (if isV105 c then α0Nat c else 1000000)
  | _, 0, c => some (if isV105 c then α0Nat c else 1000000)
  | AlphaCert.node w2 w8 w32 c2 c8 c32, n + 1, c =>
    if !isV105 c then some 1000000
    else
      let b2 : Option ℕ :=
        let p := 2 * c - 1
        if !isV105 p then some 0
        else if w2 > 0 then (if 1 < w2 && w2 < p && p % w2 == 0 then some 0 else none)
        else (evalAlphaNat c2 n p).map (fun s => ceilDiv (1000000 + s) 2)
      let b8 : Option ℕ :=
        let p := 8 * c - 1
        if !isV105 p then some 0
        else if w8 > 0 then (if 1 < w8 && w8 < p && p % w8 == 0 then some 0 else none)
        else (evalAlphaNat c8 n p).map (fun s => ceilDiv (1000000 + s) 8)
      let b32 : Option ℕ :=
        let p := 32 * c - 1
        if !isV105 p then some 0
        else if w32 > 0 then (if 1 < w32 && w32 < p && p % w32 == 0 then some 0 else none)
        else (evalAlphaNat c32 n p).map (fun s => ceilDiv (1000000 + s) 32)
      match b2, b8, b32 with
      | some v2, some v8, some v32 => some (max v2 (max v8 (max v32 (αge128Nat c))))
      | _, _, _ => none

lemma not_prime_of_wit {p w : ℕ} (h1 : 1 < w) (h2 : w < p) (h3 : p % w = 0) : ¬ p.Prime := by
  have hd : w ∣ p := Nat.dvd_of_mod_eq_zero h3
  obtain ⟨k, hk⟩ := hd
  have hk1 : k ≠ 1 := by intro hk1; rw [hk1, mul_one] at hk; omega
  exact not_prime_of_mul (by omega) hk1 hk

lemma evalAlphaNat_sound : ∀ (cert : AlphaCert) (n c v : ℕ),
    isV105 c = true → evalAlphaNat cert n c = some v → αN n c ≤ (v : ℚ) / 1000000
  | AlphaCert.leaf, n, c, v, hv, he => by
    simp only [evalAlphaNat, hv, ↓reduceIte, Option.some.injEq] at he
    subst he
    exact αN_le_α0 n c hv
  | AlphaCert.node _ _ _ _ _ _, 0, c, v, hv, he => by
    simp only [evalAlphaNat, hv, ↓reduceIte, Option.some.injEq] at he
    subst he
    exact le_rfl
  | AlphaCert.node w2 w8 w32 c2 c8 c32, n + 1, c, v, hv, he => by
    simp only [evalAlphaNat, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
    set b2 : Option ℕ :=
      if !isV105 (2 * c - 1) then some 0
      else if w2 > 0 then (if 1 < w2 && w2 < 2 * c - 1 && (2 * c - 1) % w2 == 0 then some 0 else none)
      else (evalAlphaNat c2 n (2 * c - 1)).map (fun s => ceilDiv (1000000 + s) 2)
    set b8 : Option ℕ :=
      if !isV105 (8 * c - 1) then some 0
      else if w8 > 0 then (if 1 < w8 && w8 < 8 * c - 1 && (8 * c - 1) % w8 == 0 then some 0 else none)
      else (evalAlphaNat c8 n (8 * c - 1)).map (fun s => ceilDiv (1000000 + s) 8)
    set b32 : Option ℕ :=
      if !isV105 (32 * c - 1) then some 0
      else if w32 > 0 then (if 1 < w32 && w32 < 32 * c - 1 && (32 * c - 1) % w32 == 0 then some 0 else none)
      else (evalAlphaNat c32 n (32 * c - 1)).map (fun s => ceilDiv (1000000 + s) 32)
    cases hb2 : b2 with
    | none => simp [hb2] at he
    | some v2 =>
      cases hb8 : b8 with
      | none => simp [hb2, hb8] at he
      | some v8 =>
        cases hb32 : b32 with
        | none => simp [hb2, hb8, hb32] at he
        | some v32 =>
          simp only [hb2, hb8, hb32, Option.some.injEq] at he
          subst he
          have branch_ok : ∀ (k w : ℕ) (sub : AlphaCert) (vk : ℕ), 0 < k →
              (if !isV105 (k * c - 1) then some 0
               else if w > 0 then (if 1 < w && w < k * c - 1 && (k * c - 1) % w == 0 then some 0 else none)
               else (evalAlphaNat sub n (k * c - 1)).map (fun s => ceilDiv (1000000 + s) k)) = some vk →
              (∀ s, isV105 (k * c - 1) = true → evalAlphaNat sub n (k * c - 1) = some s →
                αN n (k * c - 1) ≤ (s : ℚ) / 1000000) →
              (if (k * c - 1).Prime ∧ isV105 (k * c - 1) = true then (1 + αN n (k * c - 1)) / (k : ℚ) else 0) ≤
                (vk : ℚ) / 1000000 := by
            intro k w sub vk hk hbk hih
            split_ifs with hp
            · have hnot : (!isV105 (k * c - 1)) = false := by simp [hp.2]
              simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hbk
              by_cases hw : w > 0
              · simp only [hw, ↓reduceIte] at hbk
                split_ifs at hbk with hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
                exact absurd hp.1 (not_prime_of_wit hchk.1.1 hchk.1.2 hchk.2)
              · simp only [hw, ↓reduceIte, Option.map_eq_some_iff] at hbk
                obtain ⟨s, hs, hvk⟩ := hbk
                subst hvk
                have hsa := hih s hp.2 hs
                have hcd := ceilDiv_spec (a := 1000000 + s) (b := k) hk
                have hkq : (0 : ℚ) < k := by exact_mod_cast hk
                have h1 : (1 + αN n (k * c - 1)) / (k : ℚ) ≤ ((1000000 + (s : ℚ)) / (k : ℚ)) / 1000000 := by
                  rw [div_div, div_le_div_iff₀ hkq (by positivity)]
                  have : (1 + αN n (k * c - 1)) * 1000000 ≤ 1000000 + (s : ℚ) := by linarith
                  nlinarith
                have h2 : ((1000000 + (s : ℚ)) / (k : ℚ)) / 1000000 ≤ (ceilDiv (1000000 + s) k : ℚ) / 1000000 := by
                  have hcd' : (1000000 + (s : ℚ)) / (k : ℚ) ≤ (ceilDiv (1000000 + s) k : ℚ) := by
                    simpa [Nat.cast_add] using hcd
                  exact div_le_div_of_nonneg_right hcd' (by norm_num)
                exact h1.trans h2
            · positivity
          have h2ok := branch_ok 2 w2 c2 v2 (by decide) hb2 (fun s hs h => evalAlphaNat_sound c2 n (2 * c - 1) s hs h)
          have h8ok := branch_ok 8 w8 c8 v8 (by decide) hb8 (fun s hs h => evalAlphaNat_sound c8 n (8 * c - 1) s hs h)
          have h32ok := branch_ok 32 w32 c32 v32 (by decide) hb32 (fun s hs h => evalAlphaNat_sound c32 n (32 * c - 1) s hs h)
          change stepAlpha (αN n) c ≤ ((max v2 (max v8 (max v32 (αge128Nat c))) : ℕ) : ℚ) / 1000000
          unfold stepAlpha αge128
          have lift : ∀ x : ℕ, x ≤ max v2 (max v8 (max v32 (αge128Nat c))) →
              (x : ℚ) / 1000000 ≤ ((max v2 (max v8 (max v32 (αge128Nat c))) : ℕ) : ℚ) / 1000000 :=
            fun x hx => div_le_div_of_nonneg_right (by exact_mod_cast hx) (by norm_num)
          exact max_le (h2ok.trans (lift v2 (le_max_left _ _)))
            (max_le (h8ok.trans (lift v8 (le_trans (le_max_left _ _) (le_max_right _ _))))
              (max_le (h32ok.trans (lift v32 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
                (lift (αge128Nat c) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))

def mulTermNat (z a b : ℕ) : ℕ := a + b + ceilDiv (a * b) (1000000 * z)

lemma mulTermNat_sound {z a b : ℕ} (hz : 0 < z) :
    (1 + (a : ℚ) / (1000000 * (z : ℚ))) * (1 + (b : ℚ) / (1000000 * (z : ℚ))) ≤
      1 + (mulTermNat z a b : ℚ) / (1000000 * (z : ℚ)) := by
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz
  have hcd := ceilDiv_spec (a := a * b) (b := 1000000 * z) (by positivity)
  have hcd' : (a : ℚ) * (b : ℚ) / (1000000 * (z : ℚ)) ≤ (ceilDiv (a * b) (1000000 * z) : ℚ) := by
    simpa [Nat.cast_mul] using hcd
  have hmul : (1 + (a : ℚ) / (1000000 * (z : ℚ))) * (1 + (b : ℚ) / (1000000 * (z : ℚ))) =
      1 + ((a : ℚ) + (b : ℚ) + (a : ℚ) * (b : ℚ) / (1000000 * (z : ℚ))) / (1000000 * (z : ℚ)) := by
    field_simp; ring
  rw [hmul]
  unfold mulTermNat
  push_cast
  gcongr

def evalFiberStep (z k w : ℕ) (ac : AlphaCert) (acc : ℕ) : Option ℕ :=
  let q := k * z - 1
  if !isV105 q then some acc
  else if w > 0 then (if 1 < w && w < q && q % w == 0 then some acc else none)
  else (evalAlphaNat ac 5 q).map (fun an =>
    let tk := ceilDiv ((1000000 + an) * z) (q - 1)
    mulTermNat z acc tk)

def evalFiberNat (z : ℕ) (w2 : ℕ) (c2 : AlphaCert) (w8 : ℕ) (c8 : AlphaCert)
    (w32 : ℕ) (c32 : AlphaCert) (w128 : ℕ) (c128 : AlphaCert)
    (w512 : ℕ) (c512 : AlphaCert) : Option ℕ :=
  match evalFiberStep z 2 w2 c2 0 with
  | none => none
  | some a1 => match evalFiberStep z 8 w8 c8 a1 with
    | none => none
    | some a2 => match evalFiberStep z 32 w32 c32 a2 with
      | none => none
      | some a3 => match evalFiberStep z 128 w128 c128 a3 with
        | none => none
        | some a4 => match evalFiberStep z 512 w512 c512 a4 with
          | none => none
          | some a5 =>
            let tt := ceilDiv (8 * 1000000 * z) (6144 * z - 8)
            some (mulTermNat z a5 tt)

-- Test all 198 survivor certs by rfl right now!
structure ExcSpec where
  z : ℕ
  cap : ℕ
  w2 : ℕ
  c2 : AlphaCert
  w8 : ℕ
  c8 : AlphaCert
  w32 : ℕ
  c32 : AlphaCert
  w128 : ℕ
  c128 : AlphaCert
  w512 : ℕ
  c512 : AlphaCert

def checkExcSpec (e : ExcSpec) : Bool :=
  match evalFiberNat e.z e.w2 e.c2 e.w8 e.c8 e.w32 e.c32 e.w128 e.c128 e.w512 e.c512 with
  | some v => v <= e.cap
  | none => false

def allExcSpecs0 : List ExcSpec := [
  ⟨30781, 1084000, 0, (N 0 0 59 (N 0 61 13 (N 11 23 0 L L L) L L) (N 11 0 0 L L L) L), 0, (N 587 0 1307 L L L), 0, L, 53, L, 541, L⟩,
  ⟨35311, 1115218, 0, (N 0 13 0 (N 0 29 0 (N 17 0 23 L (N 839 0 0 L L L) L) L L) L (N 787 3823 37 L L L)), 0, (N 0 0 0 (N 0 383 0 L L L) L L), 0, (N 0 0 31 L (N 67 0 41 L L L) L), 17, L, 31, L⟩,
  ⟨56311, 1084000, 0, (N 0 311 0 (N 0 0 0 (N 19 13 0 L L (N 0 23 0 L L (N 0 0 14939 L L L))) (N 11 0 0 L L (N 0 0 0 L (N 0 31 0 L L L) L)) L) L (N 2213 11 13 L L L)), 0, (N 0 0 0 (N 0 11 0 L L L) L L), 457, L, 409, L, 11, L⟩,
  ⟨85381, 1084000, 0, (N 0 0 79 (N 0 257 13 (N 19 11 0 L L L) L L) (N 0 0 0 (N 0 23 0 L L L) L L) L), 0, (N 0 0 29 (N 0 0 0 L L L) L L), 0, L, 487, L, 263, L⟩,
  ⟨88741, 1084000, 0, (N 0 11 0 (N 0 53 19 (N 223 23 0 L L L) L L) L (N 0 73 101 L L L)), 0, (N 151 0 0 L L (N 0 1901 0 L L L)), 0, L, 0, L, 43, L⟩,
  ⟨115981, 1084000, 0, (N 0 0 0 (N 0 11 17 (N 29 13 0 L L (N 19 647 0 L L (N 23 0 89 L L L))) L L) (N 43 0 0 L L (N 0 9151 0 L L L)) L), 0, (N 0 0 13 L L L), 29, L, 11, L, 13, L⟩,
  ⟨145021, 1084000, 0, (N 0 139 13 (N 0 11 109 (N 0 107 0 (N 23 37 17 L L L) L L) L L) L L), 0, (N 1297 0 263 L L L), 0, L, 11, L, 0, L⟩,
  ⟨185131, 1084000, 0, (N 0 997 0 (N 0 293 53 (N 19 29 0 L L L) L L) L (N 0 79 3137 L L L)), 0, (N 0 0 0 (N 0 0 0 L L L) L (N 0 71 0 L L L)), 0, L, 0, L, 23, L⟩,
  ⟨209431, 1084000, 0, (N 0 17 0 (N 0 881 41 (N 0 131 53 (N 11 599 0 L L L) L L) L L) L L), 0, (N 0 0 59 L L L), 17, L, 23, L, 11, L⟩,
  ⟨212851, 1127566, 0, (N 0 131 29 (N 0 13 0 (N 0 1487 0 (N 29 5011 17 L L L) L L) L (N 31 8527 1877 L L L)) L L), 0, (N 0 0 3701 (N 0 0 0 L L L) L L), 0, L, 3037, L, 3067, L⟩,
  ⟨292801, 1084000, 0, (N 0 43 0 (N 0 13 19 (N 11 3691 0 L L (N 61 1583 14033 L L L)) L L) L L), 0, (N 0 0 23 L L L), 0, (N 61 11 13 L L L), 29, L, 179, L⟩,
  ⟨319681, 1084000, 0, (N 0 59 0 (N 0 17 1567 (N 0 11 19 (N 61 13 0 L L L) L L) L L) L L), 0, (N 0 0 4733 L L L), 11, L, 0, L, 23, L⟩,
  ⟨344671, 1084000, 0, (N 0 29 0 (N 0 11 19 (N 127 31 0 L L (N 17 0 313 L (N 0 0 311 L L L) L)) L L) L L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 61, L, 11, L, 0, L⟩,
  ⟨370081, 1084000, 0, (N 0 17 0 (N 0 11 13 (N 23 373 109 L L L) L L) L L), 0, (N 0 0 23 L L L), 17, L, 11, L, 19, L⟩,
  ⟨451411, 1146907, 0, (N 0 11 61 (N 0 23 0 (N 0 53 0 (N 17 0 113 L (N 11 0 0 L L L) L) L L) L (N 19 23 0 L L (N 83 23 19661 L L L))) L L), 0, (N 0 0 2237 (N 0 0 0 L L L) L L), 0, L, 0, L, 29, L⟩,
  ⟨462481, 1084000, 0, (N 0 0 0 (N 0 11 461 (N 67 4567 4657 L L L) L L) (N 23 0 61 L L L) L), 0, (N 0 0 239 L L L), 3167, L, 11, L, 1657, L⟩,
  ⟨481021, 1084000, 0, (N 0 127 0 (N 0 31 0 (N 0 13 0 (N 11 29 0 L L (N 0 109 37 L L L)) L L) L (N 277 3499 17 L L L)) L (N 0 11 13 L L L)), 0, (N 37 0 13 L L L), 0, L, 0, L, 11, L⟩,
  ⟨481231, 1084000, 0, (N 0 23 103 (N 0 19 13 (N 11 83 0 L L L) L L) L L), 0, (N 19 0 29 L L L), 0, L, 0, L, 19, L⟩,
  ⟨527161, 1084000, 0, (N 0 17 0 (N 0 11 0 (N 41 0 19 L (N 0 0 0 L L (N 0 0 0 L L L)) L) L (N 0 5953 13 L L L)) L L), 0, (N 0 0 379 L L L), 13, L, 11, L, 0, L⟩,
  ⟨588061, 1084000, 0, (N 0 41 0 (N 0 1279 19 (N 151 109 0 L L (N 2477 347 13 L L L)) L L) L L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 61, L, 13, L, 41, L⟩,
  ⟨588871, 1134696, 0, (N 0 17 293 (N 0 11 0 (N 0 491 701 (N 37 0 53 L (N 0 0 1489 L L L) L) L L) L L) L L), 0, (N 0 0 0 (N 0 1429 0 L L L) L L), 17, L, 11, L, 29, L⟩,
  ⟨608011, 1084000, 0, (N 0 0 0 (N 0 11 19 (N 3119 181 23 L L L) L L) (N 13 0 23 L L L) L), 0, (N 0 0 31 L L L), 0, (N 317 13 0 L L (N 0 0 17 L L L)), 11, L, 29, L⟩,
  ⟨727561, 1084000, 0, (N 0 13 37 (N 0 521 193 (N 0 11 0 (N 13 41 19 L L L) L L) L L) L L), 0, (N 53 0 13759 L L L), 0, L, 79, L, 157, L⟩,
  ⟨771181, 1084000, 0, (N 0 11 0 (N 0 31 59 (N 0 13 29 (N 17 4663 0 L L L) L L) L L) L L), 0, (N 0 0 13 L L L), 199, L, 67, L, 13, L⟩,
  ⟨782911, 1084000, 0, (N 0 19 1511 (N 0 11 0 (N 0 0 13 (N 17 29 16829 L L L) (N 773 0 0 L L L) L) L L) L L), 0, (N 31 0 0 L L L), 101, L, 11, L, 0, L⟩,
  ⟨802231, 1084000, 0, (N 0 0 379 (N 0 331 0 (N 61 31 11497 L L L) L L) (N 0 0 0 L L (N 0 0 0 L L L)) L), 0, (N 13 0 0 L L L), 0, (N 0 13 0 L L (N 0 0 86453 L L L)), 0, L, 1889, L⟩,
  ⟨815671, 1084000, 0, (N 0 359 1861 (N 0 307 0 (N 31 11 13 L L L) L L) L L), 0, (N 0 0 0 (N 0 197 0 L L L) L L), 11, L, 29, L, 37, L⟩,
  ⟨852301, 1084000, 0, (N 0 31 29 (N 0 19 0 (N 193 11 0 L L L) L (N 11 23 17 L L L)) L L), 0, (N 19 0 13 L L L), 0, L, 701, L, 13, L⟩,
  ⟨891481, 1138833, 0, (N 0 71 13 (N 0 11 0 (N 0 163 1087 (N 43 0 977 L (N 0 0 0 L L L) L) L L) L L) L L), 0, (N 0 0 0 (N 0 31 0 L L L) L L), 149, L, 11, L, 0, L⟩,
  ⟨991531, 1084000, 0, (N 0 19 73 (N 0 61 191 (N 0 13 0 (N 11 0 0 L (N 29 0 0 L L L) (N 0 0 3271 L L L)) L L) L L) L L), 0, (N 131 0 13 L L L), 0, L, 2131, L, 11, L⟩,
  ⟨1001311, 1084000, 0, (N 0 0 173 (N 0 233 0 (N 11 491 13 L L L) L L) (N 0 0 23 L L L) L), 0, (N 67 0 0 L L L), 41, L, 349, L, 229, L⟩,
  ⟨1021561, 1084000, 0, (N 0 31 41 (N 0 127 0 (N 0 13 0 (N 11 47 29 L L L) L L) L (N 43 109 167 L L L)) L L), 0, (N 17 0 13 L L L), 0, L, 23, L, 11, L⟩,
  ⟨1054441, 1084000, 0, (N 0 631 0 (N 0 0 0 (N 11 947 23 L L L) (N 7687 0 0 L L (N 0 67 0 L L L)) L) L (N 19 41 0 L L (N 151 0 3947 L (N 0 0 13 L L L) L))), 0, (N 0 0 0 (N 0 17 0 L L L) L L), 13, L, 0, L, 0, L⟩,
  ⟨1078681, 1084000, 0, (N 0 0 13 (N 0 0 4283 (N 941 11 0 L L L) (N 0 0 13 L L L) L) (N 59 0 0 L L L) L), 0, (N 17 0 61 L L L), 0, L, 13, L, 23, L⟩,
  ⟨1088251, 1084000, 0, (N 0 257 17 (N 0 17 0 (N 0 11 23 (N 23 0 0 L (N 0 0 193 L L L) (N 7537 1747 0 L L L)) L L) L L) L L), 0, (N 373 0 0 L L L), 11, L, 7687, L, 13, L⟩,
  ⟨1153021, 1084000, 0, (N 0 83 17 (N 0 17 811 (N 29 179 0 L L L) L L) L L), 0, (N 43 0 0 L L (N 0 131 0 L L L)), 0, L, 197, L, 1279, L⟩,
  ⟨1167421, 1084000, 0, (N 0 43 0 (N 0 173 0 (N 373 13 0 L L (N 0 1783 1039 L L L)) L L) L (N 0 11 13 (N 0 0 0 (N 17443 17 37 L L L) (N 0 0 13 (N 0 0 0 L L L) L L) L) L L)), 0, (N 17 0 0 L L L), 0, (N 0 37 0 L L (N 41 0 23 L L L)), 107, L, 11, L⟩,
  ⟨1210921, 1084000, 0, (N 0 0 0 (N 0 11 13 (N 31 0 5323 L (N 0 0 13 L L L) L) L L) (N 1831 0 73 L L L) L), 0, (N 0 0 2593 L L L), 37, L, 11, L, 29, L⟩,
  ⟨1241761, 1084000, 0, (N 0 11 17 (N 0 17 0 (N 29 271 0 L L (N 0 11 37 L L L)) L L) L L), 0, (N 13 0 0 L L L), 29, L, 0, L, 109, L⟩,
  ⟨1263391, 1084000, 0, (N 0 29 1987 (N 0 11 0 (N 17 47 13 L L L) L L) L L), 0, (N 53 0 0 L L L), 59, L, 11, L, 0, L⟩,
  ⟨1267411, 1084000, 0, (N 0 19 0 (N 0 13 151 (N 89 29 0 L L (N 0 773 67 (N 41759 421 0 L L L) L L)) L L) L L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 0, (N 457 2293 13 L L L), 0, L, 11, L⟩,
  ⟨1287541, 1171218, 0, (N 0 31 937 (N 0 0 0 (N 0 13 19 (N 11 89 59 L L L) L L) (N 11 0 0 L L (N 0 71 0 L L L)) L) L L), 0, (N 0 0 0 (N 0 11 0 L L L) L L), 0, (N 0 10039 487 L L L), 0, L, 11, L⟩,
  ⟨1353901, 1084000, 0, (N 0 13 2089 (N 0 19 0 (N 179 11 17 L L L) L L) L L), 0, (N 19 0 0 L L L), 11, L, 97, L, 19, L⟩,
  ⟨1378561, 1084000, 0, (N 0 19 0 (N 0 11 751 (N 199 179 0 L L L) L L) L (N 0 29 19 L L L)), 0, (N 17 0 0 L L (N 0 17 0 L L L)), 0, L, 11, L, 0, L⟩,
  ⟨1499521, 1084000, 0, (N 0 0 0 (N 0 23 13 (N 17 61 0 L L L) L L) (N 0 0 0 (N 0 2879 0 L L L) L L) (N 0 191 5153 L L L)), 0, (N 919 0 0 L L (N 0 13 0 L L L)), 0, L, 17, L, 127, L⟩,
  ⟨1505611, 1084000, 0, (N 0 13 47 (N 0 11 0 (N 43 0 0 L (N 61 0 23 L L L) L) L (N 0 0 17 (N 79 17 0 L L L) (N 0 0 31 L L L) L)) L L), 0, (N 0 0 1051 (N 0 0 0 L L L) L L), 0, L, 11, L, 0, L⟩,
  ⟨1543981, 1084000, 0, (N 0 709 0 (N 0 59 13 (N 0 11 743 (N 881 61 0 L L L) L L) L L) L L), 0, (N 0 0 233 L L L), 11, L, 0, L, 15601, L⟩,
  ⟨1563511, 1084000, 0, (N 0 11 0 (N 0 0 0 (N 61 1777 17 L L L) (N 13 0 0 L L L) (N 0 13 409 L L L)) L L), 0, (N 0 0 29 L L L), 71, L, 0, L, 0, L⟩,
  ⟨1696021, 1084000, 0, (N 0 149 0 (N 0 11 0 (N 2753 43 73 L L L) L (N 0 607 61949 L L L)) L L), 0, (N 0 0 17 L L L), 1831, L, 11, L, 101, L⟩,
  ⟨1696861, 1084000, 0, (N 0 0 0 (N 0 23 13 (N 71 0 29 L (N 0 0 13 L L L) L) L L) (N 97 0 151 L L L) L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 113, L, 0, L, 0, L⟩
]

set_option maxHeartbeats 2000000 in
theorem allExcSpecs0_ok : allExcSpecs0.all checkExcSpec = true := rfl

def allExcSpecs1 : List ExcSpec := [
  ⟨1772101, 1084000, 0, (N 0 503 13 (N 0 2371 10267 (N 2903 1871 0 L L L) L L) L L), 0, (N 1733 0 113 L L L), 0, L, 13, L, 79, L⟩,
  ⟨1878931, 1084000, 0, (N 0 0 0 (N 0 13 37 (N 41 11 53 L L L) L L) (N 0 0 43 (N 0 0 0 L L L) L L) L), 0, (N 0 0 139 L L L), 11, L, 379, L, 1013, L⟩,
  ⟨2012971, 1084000, 0, (N 0 11 0 (N 0 307 23 (N 23 0 0 L (N 107 0 179 L L L) L) L L) L (N 0 0 19 L (N 17 0 0 L L (N 0 17 0 L L L)) L)), 0, (N 1019 0 23 L L L), 0, L, 0, L, 0, L⟩,
  ⟨2054131, 1084000, 0, (N 0 5387 2969 (N 0 0 0 (N 0 41 0 (N 11 17 643 L L L) L L) (N 0 0 0 L L (N 0 0 0 L L L)) (N 0 13 31 (N 25601 461 0 L L L) L L)) L L), 0, (N 13 0 1009 L L L), 0, L, 0, L, 11, L⟩,
  ⟨2117701, 1084000, 0, (N 0 0 0 (N 0 19 1013 (N 11 3623 541 L L L) L L) (N 11 0 0 L L (N 0 0 0 L (N 0 31 0 L L L) L)) L), 0, (N 0 0 29 L L L), 97, L, 293, L, 19, L⟩,
  ⟨2131141, 1136635, 0, (N 0 71 0 (N 0 29 101 (N 0 23 13 (N 0 17 0 (N 97 0 271 L L L) L L) L L) L L) L L), 0, (N 0 0 233 L L L), 0, (N 163 0 17 L (N 0 0 17209 L L L) L), 71, L, 157, L⟩,
  ⟨2162821, 1084000, 0, (N 0 0 17 (N 0 17 0 (N 0 31 557 (N 79 13 19 L L L) L L) L L) (N 0 0 13 L L L) L), 0, (N 23 0 0 L L L), 13, L, 23, L, 53, L⟩,
  ⟨2240941, 1126553, 0, (N 0 0 0 (N 0 1019 0 (N 0 11 37 (N 0 0 18217 (N 0 73 0 L L L) (N 0 0 1069 L L L) L) L L) L L) (N 0 0 21139 L L L) (N 0 13 0 (N 31 0 0 L (N 163 0 0 L L (N 0 101 0 L L L)) L) L (N 101 2713 43 L L L))), 0, (N 13 0 0 L L L), 11, L, 83, L, 47, L⟩,
  ⟨2250181, 1084000, 0, (N 0 37 293 (N 0 367 0 (N 199 11 29 L L L) L L) L L), 0, (N 47 0 0 L L L), 11, L, 97, L, 67, L⟩,
  ⟨2297671, 1084000, 0, (N 0 73 0 (N 0 0 0 (N 17 31 13 L L L) (N 11 0 0 L L L) (N 0 19 0 L L (N 31 0 19 L L L))) L L), 0, (N 0 0 79 L L L), 0, (N 6133 19 167 L L L), 17, L, 11, L⟩,
  ⟨2347201, 1084000, 0, (N 0 223 107 (N 0 37 0 (N 0 11 13 (N 19 15331 17 L L L) L L) L L) L L), 0, (N 1999 0 0 L L L), 11, L, 41, L, 89, L⟩,
  ⟨2384461, 1084000, 0, (N 0 1187 907 (N 0 19 17 (N 41 17 0 L L L) L L) L L), 0, (N 13 0 0 L L (N 0 227 0 L L L)), 0, L, 8867, L, 11, L⟩,
  ⟨2482741, 1084000, 0, (N 0 149 47 (N 0 11 19 (N 0 31 0 (N 17 0 17909 L (N 13 0 0 L L L) L) L L) L L) L L), 0, (N 13 0 89 L L L), 0, L, 11, L, 0, L⟩,
  ⟨2504791, 1084000, 0, (N 0 13 19 (N 0 0 127 (N 11 149 0 L L L) (N 0 0 41 L L L) L) L L), 0, (N 67 0 5261 L L L), 0, L, 283, L, 647, L⟩,
  ⟨2521501, 1084000, 0, (N 0 11 163 (N 0 0 0 (N 23 13 83 L L L) (N 4801 0 181 L L L) L) L L), 0, (N 281 0 0 L L L), 1049, L, 0, L, 13, L⟩,
  ⟨2529361, 1084000, 0, (N 0 13 571 (N 0 113 0 (N 29 11 0 L L L) L (N 11 947 31 L L L)) L L), 0, (N 47 0 17 L L L), 0, L, 0, L, 59, L⟩,
  ⟨2644171, 1084000, 0, (N 0 17 0 (N 0 0 13 (N 47 43 2579 L L L) (N 11 0 0 L L L) L) L L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 17, L, 631, L, 11, L⟩,
  ⟨2680261, 1131540, 0, (N 0 23 31 (N 0 0 0 (N 0 17 13 (N 89 37 31 L L L) L L) (N 29 0 0 L L (N 0 59 0 L L L)) L) L L), 0, (N 0 0 0 (N 0 97 0 L L L) L L), 31, L, 293, L, 0, L⟩,
  ⟨2814541, 1084000, 0, (N 0 11 9769 (N 0 13 0 (N 19 193 0 L L L) L (N 61 26393 25913 L L L)) L L), 0, (N 43 0 18521 L L L), 0, L, 631, L, 1249, L⟩,
  ⟨2826211, 1084000, 0, (N 0 199 4831 (N 0 19 0 (N 11 0 0 L (N 0 0 0 (N 0 18457 0 L L L) L L) (N 0 347 17 L L L)) L L) L L), 0, (N 19 0 0 L L L), 13, L, 89, L, 19, L⟩,
  ⟨3109081, 1084000, 0, (N 0 19 29 (N 0 11 0 (N 17 47 13259 L L L) L L) L L), 0, (N 13 0 0 L L L), 0, (N 0 13 0 L L (N 17 0 23 L L L)), 11, L, 0, L⟩,
  ⟨3328531, 1084000, 0, (N 0 19 9043 (N 0 11 0 (N 31 0 89 L (N 127 0 0 L L L) L) L L) L L), 0, (N 73 0 0 L L L), 13, L, 11, L, 2549, L⟩,
  ⟨3355081, 1084000, 0, (N 0 11 67 (N 0 13 0 (N 61 31 0 L L L) L (N 0 61 0 (N 11491 13 0 L L L) L (N 31 0 167 L (N 0 0 0 L L L) L))) L L), 0, (N 2141 0 71 L L L), 0, L, 0, L, 73, L⟩,
  ⟨3717751, 1084000, 0, (N 0 11 19 (N 0 149 0 (N 863 107 0 L L L) L (N 0 29 13 (N 3413 73 0 L L L) L L)) L L), 0, (N 71 0 127 L L L), 0, L, 419, L, 6299, L⟩,
  ⟨3730561, 1084000, 0, (N 0 13 17 (N 0 17 7643 (N 73 11 0 L L L) L L) L L), 0, (N 113 0 5813 L L L), 0, L, 0, L, 53, L⟩,
  ⟨3923281, 1084000, 0, (N 0 0 0 (N 0 2693 1021 (N 73 11 17 L L L) L L) (N 29 0 13 L L L) L), 0, (N 0 0 41 L L L), 11, L, 251, L, 0, L⟩,
  ⟨3937981, 1084000, 0, (N 0 73 0 (N 0 23 37 (N 11 13 29 L L L) L L) L L), 0, (N 0 0 13 L L L), 19, L, 97, L, 13, L⟩,
  ⟨4007071, 1084000, 0, (N 0 13 0 (N 0 199 23 (N 23 83 4729 L L L) L L) L L), 0, (N 0 0 23 L L L), 149, L, 3931, L, 11, L⟩,
  ⟨4080541, 1084000, 0, (N 0 4957 59 (N 0 6263 0 (N 11 21317 19 L L L) L L) L L), 0, (N 17 0 0 L L L), 3079, L, 4337, L, 523, L⟩,
  ⟨4110781, 1084000, 0, (N 0 11 101 (N 0 433 0 (N 157 0 13 L (N 4231 0 0 L L L) L) L L) L L), 0, (N 29 0 0 L L L), 0, (N 0 0 0 L (N 107 0 29 L L L) (N 163 0 4357 L L L)), 311, L, 41, L⟩,
  ⟨4143571, 1084000, 0, (N 0 13 0 (N 0 89 0 (N 11 73 23 L L L) L (N 0 43 0 L L (N 23 0 47 L L L))) L L), 0, (N 0 0 43 L L L), 17, L, 0, L, 0, L⟩,
  ⟨4278991, 1084000, 0, (N 0 23 1489 (N 0 13 0 (N 31 173 10771 L L L) L L) L L), 0, (N 73 0 0 L L L), 457, L, 0, L, 11, L⟩,
  ⟨4325641, 1084000, 0, (N 0 17 0 (N 0 31 557 (N 79 13 19 L L L) L L) L L), 0, (N 0 0 13 L L L), 17, L, 22307, L, 13, L⟩,
  ⟨4466191, 1084000, 0, (N 0 11 0 (N 0 13 103 (N 17 0 0 L (N 31 0 0 L L (N 0 281 0 L L L)) L) L L) L (N 0 29 131 L L L)), 0, (N 113 0 0 L L (N 0 87151 0 L L L)), 0, L, 17, L, 151, L⟩,
  ⟨4481881, 1145531, 0, (N 0 1019 0 (N 0 11 37 (N 0 0 18217 (N 0 73 0 (N 19 601 101 L L L) L L) (N 0 0 1069 L L L) L) L L) L L), 0, (N 0 0 21139 L L L), 0, (N 0 13 0 (N 31 0 0 L L L) L (N 101 2713 43 L L L)), 11, L, 61, L⟩,
  ⟨4551571, 1084000, 0, (N 0 17 487 (N 0 1583 0 (N 0 2203 0 (N 11 13 0 L L (N 0 3023 0 L L L)) L (N 0 36871 0 L L (N 59 0 17 L L L))) L L) L L), 0, (N 419 0 0 L L L), 13, L, 31817, L, 11, L⟩,
  ⟨4645891, 1084000, 0, (N 0 13 0 (N 0 11 19 (N 2143 0 23 L (N 0 0 0 L L (N 0 0 0 L L L)) L) L L) L L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 67, L, 11, L, 281, L⟩,
  ⟨4650901, 1108406, 0, (N 0 23 71 (N 0 263 0 (N 0 13 0 (N 11 47 2767 L L L) L (N 0 953 7759 L L L)) L L) L L), 0, (N 89 0 0 L L L), 0, (N 0 22699 31 L L L), 0, L, 11, L⟩,
  ⟨4705291, 1084000, 0, (N 0 31 13 (N 0 11 0 (N 0 211 251 (N 19 421 151 L L L) L L) L L) L L), 0, (N 17 0 0 L L L), 191, L, 11, L, 8461, L⟩,
  ⟨4757041, 1084000, 0, (N 0 13 4691 (N 0 281 19 (N 11 8093 0 L L L) L L) L L), 0, (N 1879 0 17 L L L), 0, L, 461, L, 29, L⟩,
  ⟨4786861, 1084000, 0, (N 0 151 0 (N 0 251 0 (N 0 43 0 (N 11 5569 3229 L L L) L L) L (N 0 13 5479 (N 7043 61 0 L L L) L L)) L (N 0 11 0 L L (N 37 0 19 L L L))), 0, (N 13 0 29 L L L), 0, L, 0, L, 11, L⟩,
  ⟨4812481, 1084000, 0, (N 0 0 107 (N 0 29 3671 (N 11 23 0 L L L) L L) (N 11 0 0 L L L) L), 0, (N 0 0 2657 (N 0 0 0 L L L) L L), 0, L, 17, L, 33377, L⟩,
  ⟨4864681, 1084000, 0, (N 0 13 383 (N 0 11 0 (N 269 41 757 L L L) L L) L L), 0, (N 31 0 0 L L L), 8377, L, 11, L, 7103, L⟩,
  ⟨4981231, 1097265, 0, (N 0 443 193 (N 0 37 0 (N 139 13 23 L L L) L L) L L), 0, (N 0 0 0 (N 0 11 0 L L L) L L), 0, (N 0 19 3389 L L L), 29, L, 11, L⟩,
  ⟨5040661, 1084000, 0, (N 0 17 0 (N 0 13 0 (N 31 11 34313 L L L) L L) L (N 1973 167 1117 L L L)), 0, (N 19 0 0 L L L), 11, L, 3881, L, 19, L⟩,
  ⟨5194411, 1084000, 0, (N 0 41 0 (N 0 29 59 (N 149 0 137 L (N 0 0 37 L L L) L) L L) L L), 0, (N 0 0 8929 L L L), 8543, L, 47, L, 11, L⟩,
  ⟨5209951, 1084000, 0, (N 0 7151 0 (N 0 19 2971 (N 823 11 0 L L (N 0 241 13 (N 41 17 0 L L L) L L)) L L) L L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 11, L, 13, L, 19, L⟩,
  ⟨5435251, 1084000, 0, (N 0 13 0 (N 0 11 0 (N 443 0 23 L (N 31 0 0 L L L) L) L L) L (N 11 0 17 L (N 0 0 8663 L L L) L)), 0, (N 2393 0 0 L L L), 0, (N 0 0 37 L (N 7001 0 269 L L L) L), 11, L, 127, L⟩,
  ⟨5465791, 1084000, 0, (N 0 23 13 (N 0 0 0 (N 17 0 0 L (N 97 0 29 L L L) L) (N 0 0 13 L L L) (N 41 0 0 L (N 0 0 13 L L L) (N 59 89 0 L L (N 23 43 17 L L L)))) L L), 0, (N 5741 0 179 L L L), 0, L, 13, L, 59, L⟩,
  ⟨5647861, 1084000, 0, (N 0 19 367 (N 0 317 0 (N 17 11 0 L L L) L (N 11 31 13 L L L)) L L), 0, (N 251 0 433 L L L), 0, L, 17, L, 23, L⟩
]

set_option maxHeartbeats 2000000 in
theorem allExcSpecs1_ok : allExcSpecs1.all checkExcSpec = true := rfl

def allExcSpecs2 : List ExcSpec := [
  ⟨5649481, 1084000, 0, (N 0 5413 0 (N 0 109 17 (N 97 17 15313 L L L) L L) L L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 41, L, 13, L, 11, L⟩,
  ⟨5725081, 1084000, 0, (N 0 17 0 (N 0 23 31 (N 151 11 31 L L L) L L) L L), 0, (N 0 0 197 L L L), 11, L, 29, L, 0, L⟩,
  ⟨6213391, 1084000, 0, (N 0 73 41 (N 0 11 19 (N 31 337 0 L L L) L L) L L), 0, (N 0 0 1481 (N 0 0 0 L L L) L L), 0, L, 11, L, 367, L⟩,
  ⟨6261841, 1084000, 0, (N 0 4391 0 (N 0 0 19 (N 11 37 20407 L L L) (N 13 0 0 L L L) L) L L), 0, (N 0 0 223 L L L), 263, L, 191, L, 53, L⟩,
  ⟨6345481, 1084000, 0, (N 0 43 29 (N 0 0 23 (N 23 11 0 L L L) (N 0 0 11677 L L L) L) L L), 0, (N 197 0 23 L L L), 0, L, 0, L, 59, L⟩,
  ⟨6372511, 1084000, 0, (N 0 353 0 (N 0 13 647 (N 1747 0 19 L (N 0 0 1123 L L L) L) L L) L L), 0, (N 0 0 2141 L L L), 349, L, 23, L, 11, L⟩,
  ⟨6443551, 1084000, 0, (N 0 11 6271 (N 0 131 13 (N 271 17 0 L L L) L L) L L), 0, (N 0 0 41 (N 0 0 0 L L L) L L), 0, L, 389, L, 353, L⟩,
  ⟨6501241, 1084000, 0, (N 0 1399 0 (N 0 0 19 (N 0 11 3083 (N 53 36787 0 L L L) L L) (N 2311 0 0 L L L) L) L L), 0, (N 0 0 17 L L L), 11, L, 13, L, 59, L⟩,
  ⟨6640891, 1084000, 0, (N 0 11 0 (N 0 12703 13 (N 53 0 8707 L (N 0 0 13 L L L) L) L L) L L), 0, (N 0 0 157 L L L), 0, (N 11 6997 0 L L (N 89 43 59 L L L)), 271, L, 41, L⟩,
  ⟨6829681, 1084000, 0, (N 0 0 0 (N 0 971 0 (N 41 409 37 L L L) L (N 0 13 31 L L L)) (N 13 0 89 L L L) L), 0, (N 0 0 17 L L L), 211, L, 1861, L, 79, L⟩,
  ⟨6921511, 1084000, 0, (N 0 71 677 (N 0 37 3673 (N 11 0 0 L (N 419 0 0 L L (N 0 11 0 L L L)) L) L L) L L), 0, (N 47 0 113 L L L), 0, L, 71, L, 0, L⟩,
  ⟨7094671, 1084000, 0, (N 0 281 4013 (N 0 37 0 (N 19 29 13 L L L) L L) L L), 0, (N 7529 0 0 L L L), 241, L, 0, L, 773, L⟩,
  ⟨7096981, 1084000, 0, (N 0 17 0 (N 0 0 0 (N 3343 13 19 L L L) (N 41 0 47 L L L) L) L (N 59 641 13 L L L)), 0, (N 179 0 0 L L L), 17, L, 1877, L, 13, L⟩,
  ⟨7124911, 1084000, 0, (N 0 0 0 (N 0 157 0 (N 59 17 19 L L L) L L) (N 0 0 9901 L L L) (N 0 11 0 (N 47 383 0 L L L) L (N 8237 59 23 L L L))), 0, (N 13 0 0 L L L), 0, (N 0 13 3583 L L L), 29, L, 11, L⟩,
  ⟨7145161, 1087798, 0, (N 0 71 19 (N 0 53 13 (N 739 0 0 L (N 0 0 13 (N 0 0 0 L L L) L L) L) L L) L L), 0, (N 0 0 0 (N 0 0 0 L L L) L (N 0 13 0 L L L)), 0, L, 71, L, 23, L⟩,
  ⟨7205851, 1084000, 0, (N 0 11 571 (N 0 29 0 (N 173 269 0 L L L) L (N 9241 0 137 L (N 0 0 1409 L L L) L)) L L), 0, (N 0 0 0 (N 0 0 0 L L L) L (N 0 0 0 L (N 0 11 0 L L L) L)), 0, L, 0, L, 2399, L⟩,
  ⟨7275721, 1084000, 0, (N 0 47 0 (N 0 1289 349 (N 2969 1063 0 L L (N 829 21751 37 L L L)) L L) L L), 0, (N 0 0 13259 L L L), 13, L, 23, L, 11, L⟩,
  ⟨7286701, 1084000, 0, (N 0 11 13 (N 0 37 19 (N 7741 349 0 L L L) L L) L L), 0, (N 47 0 17539 L L L), 0, L, 13, L, 89, L⟩,
  ⟨7302241, 1084000, 0, (N 0 1787 541 (N 0 37 3313 (N 967 25793 0 L L L) L L) L L), 0, (N 0 0 0 (N 0 0 0 L L L) L (N 0 239 0 L L L)), 0, L, 0, L, 277, L⟩,
  ⟨7400461, 1084000, 0, (N 0 13 0 (N 0 19 43 (N 0 0 17 (N 11 17 0 L L L) (N 0 0 71 L L L) L) L L) L L), 0, (N 0 0 173 L L L), 1109, L, 139, L, 11, L⟩,
  ⟨7448971, 1084000, 0, (N 0 0 0 (N 0 17 13 (N 1319 23 43 L L L) L L) (N 0 0 0 (N 0 0 0 L L L) L (N 0 47 0 L L L)) L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 41, L, 0, L, 11, L⟩,
  ⟨7577701, 1084000, 0, (N 0 109 0 (N 0 61 151 (N 17 11 23 L L L) L L) L L), 0, (N 0 0 311 L L L), 11, L, 17, L, 167, L⟩,
  ⟨7836271, 1084000, 0, (N 0 193 1583 (N 0 4127 0 (N 11 4049 0 L L L) L (N 0 13 38611 (N 0 1433 0 (N 11411 599 3257 L L L) L L) L L)) L L), 0, (N 13 0 1559 L L L), 0, L, 17, L, 61, L⟩,
  ⟨7836481, 1084000, 0, (N 0 11 59 (N 0 23 43 (N 109 4793 0 L L L) L L) L L), 0, (N 311 0 167 L L L), 0, L, 73, L, 43, L⟩,
  ⟨7889521, 1084000, 0, (N 0 13 109 (N 0 19 0 (N 0 7477 29 (N 11 73 23 L L L) L L) L L) L L), 0, (N 19 0 0 L L L), 17, L, 1013, L, 11, L⟩,
  ⟨8247241, 1084000, 0, (N 0 7417 31 (N 0 13 31 (N 0 0 0 (N 11 4133 31 L L L) (N 127 0 2423 L L L) L) L L) L L), 0, (N 17 0 73 L L L), 0, L, 23, L, 11, L⟩,
  ⟨8445271, 1084000, 0, (N 0 13 1117 (N 0 19 0 (N 2069 11 0 L L L) L (N 11 67 19 L L L)) L L), 0, (N 19 0 10597 L L L), 0, L, 23, L, 19, L⟩,
  ⟨8458651, 1084000, 0, (N 0 0 0 (N 0 29 20219 (N 11 53 0 L L (N 23 673 13 L L L)) L L) (N 11 0 0 L L (N 0 19 0 L L L)) L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 19, L, 13, L, 109, L⟩,
  ⟨8506501, 1084000, 0, (N 0 13 0 (N 0 29 0 (N 11 17 277 L L L) L L) L (N 5209 181 34543 L L L)), 0, (N 2437 0 0 L L L), 0, (N 0 11 23 L L L), 31, L, 2663, L⟩,
  ⟨8527741, 1084000, 0, (N 0 127 0 (N 0 47 337 (N 4643 31 0 L L (N 98009 13 181 L L L)) L L) L L), 0, (N 0 0 257 L L L), 0, (N 47 13 0 L L (N 41 28879 0 L L L)), 53, L, 11, L⟩,
  ⟨8594731, 1084000, 0, (N 0 0 0 (N 0 13 17 (N 41 17 113 L L L) L L) (N 83 0 509 L L L) L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 59, L, 0, L, 11, L⟩,
  ⟨8615791, 1084000, 0, (N 0 1319 0 (N 0 11 0 (N 0 1931 0 (N 4751 17 19 L L L) L L) L (N 43 63391 1549 L L L)) L (N 0 0 0 L (N 1229 0 43 L L L) (N 0 0 0 (N 53 0 201211 L L L) L (N 11 6983 19 L L L)))), 0, (N 389 0 2111 L L L), 0, L, 11, L, 62207, L⟩,
  ⟨8646571, 1084000, 0, (N 0 389 0 (N 0 29 0 (N 593 11 0 L L (N 0 0 37 L (N 0 0 819061 L L L) L)) L L) L (N 431 0 1069 L (N 0 0 13 L L L) L)), 0, (N 17 0 0 L L L), 11, L, 1049, L, 47, L⟩,
  ⟨8719021, 1084000, 0, (N 0 19 0 (N 0 131 0 (N 11 2129 13 L L L) L L) L (N 13 0 19 L (N 0 0 179 L L L) L)), 0, (N 97 0 0 L L L), 0, (N 0 11 23 L L L), 10223, L, 29, L⟩,
  ⟨8760061, 1084000, 0, (N 0 19 47 (N 0 223 0 (N 131 43 0 L L L) L (N 443 2393 13 L L L)) L L), 0, (N 29 0 0 L L (N 0 241 0 L L L)), 0, L, 509, L, 11, L⟩,
  ⟨8892721, 1084000, 0, (N 0 149 0 (N 0 19 0 (N 31 53 17 L L L) L (N 0 0 19 L (N 11 0 13 L L L) L)) L L), 0, (N 0 0 17477 L L L), 0, (N 0 569 17 (N 41 17 0 L L L) L L), 13, L, 11, L⟩,
  ⟨9155821, 1084000, 0, (N 0 11 193 (N 0 0 0 (N 389 19423 13 L L L) (N 0 0 1571 (N 0 0 0 L L L) L L) L) L L), 0, (N 3571 0 0 L L L), 59, L, 0, L, 23, L⟩,
  ⟨9199501, 1084000, 0, (N 0 0 0 (N 0 0 0 (N 11 23 13 L L L) (N 37 0 2243 L L L) L) (N 0 0 0 L L (N 0 0 0 L L L)) (N 13 31 283 L L L)), 0, (N 1039 0 0 L L L), 163, L, 17, L, 37, L⟩,
  ⟨9298651, 1084000, 0, (N 0 17 0 (N 0 101 571 (N 491 11 89 L L L) L L) L L), 0, (N 0 0 79 L L L), 11, L, 0, L, 23, L⟩,
  ⟨9324031, 1084000, 0, (N 0 127 0 (N 0 13 0 (N 37 17 0 L L (N 0 128449 43 L L L)) L L) L (N 0 11 0 (N 13 149 0 L L L) L (N 0 383 691 (N 941 97 0 L L L) L L))), 0, (N 31 0 0 L L L), 347, L, 107, L, 11, L⟩,
  ⟨9444601, 1084000, 0, (N 0 419 0 (N 0 17 13 (N 47 0 43 L (N 0 0 13 L L L) L) L L) L L), 0, (N 0 0 2441 L L L), 1021, L, 281, L, 29, L⟩,
  ⟨9476101, 1084000, 0, (N 0 0 0 (N 0 11 0 (N 37 0 523 L (N 0 0 49393 L L L) L) L (N 0 0 13 L (N 0 0 673 (N 0 419 0 L L L) L L) L)) (N 0 0 13 (N 0 0 0 L L L) L L) L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 13, L, 11, L, 89, L⟩,
  ⟨9876331, 1084000, 0, (N 0 7457 41 (N 0 37 0 (N 11 0 59 L (N 263 0 0 L L L) L) L L) L L), 0, (N 23 0 0 L L L), 3847, L, 23, L, 0, L⟩,
  ⟨9938581, 1084000, 0, (N 0 11 29 (N 0 0 17 (N 739 17 0 L L L) (N 0 0 70003 L L L) L) L L), 0, (N 83 0 2549 L L L), 0, L, 0, L, 59, L⟩,
  ⟨10125061, 1084000, 0, (N 0 1381 0 (N 0 19 109 (N 59 0 0 L (N 0 0 43 (N 0 0 0 L L L) L L) L) L L) L (N 0 773 421 L L L)), 0, (N 17 0 113 L L L), 0, L, 137, L, 19, L⟩,
  ⟨10161601, 1084000, 0, (N 0 31 19 (N 0 37 107 (N 0 11 0 (N 89 17 0 L L (N 0 0 1601 L L L)) L L) L L) L L), 0, (N 7993 0 13 L L L), 0, L, 103, L, 13, L⟩,
  ⟨10295161, 1084000, 0, (N 0 337 13 (N 0 11 19 (N 31 43 0 L L L) L L) L L), 0, (N 23 0 89 L L L), 0, L, 11, L, 71, L⟩,
  ⟨10332871, 1084000, 0, (N 0 13 1069 (N 0 0 0 (N 53 11 19 L L L) (N 191 0 53 L L L) L) L L), 0, (N 127 0 0 L L L), 11, L, 509, L, 29, L⟩,
  ⟨10489201, 1084000, 0, (N 0 283 0 (N 0 11 37 (N 6353 13 0 L L L) L L) L (N 0 29 13 L L L)), 0, (N 17 0 13 L L L), 0, L, 11, L, 13, L⟩,
  ⟨10557181, 1084000, 0, (N 0 157 0 (N 0 11 0 (N 0 30119 79 (N 14561 13 0 L L L) L L) L (N 0 337 13 L L L)) L L), 0, (N 0 0 199 L L L), 13, L, 11, L, 331, L⟩
]

set_option maxHeartbeats 2000000 in
theorem allExcSpecs2_ok : allExcSpecs2.all checkExcSpec = true := rfl

def allExcSpecs3 : List ExcSpec := [
  ⟨10638421, 1084000, 0, (N 0 17 0 (N 0 6317 0 (N 313 0 863 L (N 13 0 0 L L L) L) L L) L (N 19 11 1303 L L L)), 0, (N 13 0 0 L L L), 17, L, 47, L, 11, L⟩,
  ⟨10807501, 1084000, 0, (N 0 13 0 (N 0 907 167 (N 41 0 29 L (N 0 0 23 L L L) L) L L) L L), 0, (N 0 0 0 L L (N 0 0 0 L L L)), 3877, L, 157, L, 31, L⟩,
  ⟨10965211, 1084000, 0, (N 0 11 0 (N 0 521 13 (N 0 17 61 (N 673 67 0 L L L) L L) L L) L L), 0, (N 0 0 14657 L L L), 43, L, 53, L, 271, L⟩,
  ⟨11129821, 1084000, 0, (N 0 0 12973 (N 0 71 0 (N 137 11 23 L L L) L L) (N 0 0 23 L L L) L), 0, (N 13 0 0 L L L), 11, L, 4943, L, 151, L⟩,
  ⟨11274091, 1084000, 0, (N 0 11 47 (N 0 0 0 (N 1093 107 1597 L L L) (N 37 0 0 L L (N 0 0 0 L (N 0 9829 0 L L L) L)) L) L L), 0, (N 17 0 0 L L L), 919, L, 89, L, 37, L⟩,
  ⟨11409841, 1084000, 0, (N 0 47 0 (N 0 19 0 (N 11 83 0 L L L) L (N 127 13 19 L L L)) L (N 0 13 0 L L (N 0 0 0 (N 0 0 17 (N 11 0 19 L L L) L L) L (N 1409 0 499 L (N 11 0 0 L L L) L)))), 0, (N 13 0 40507 L L L), 0, L, 17, L, 19, L⟩,
  ⟨11531011, 1134614, 0, (N 0 18143 17 (N 0 11 59 (N 0 23 0 (N 0 13 977 (N 0 0 241 L L L) L L) L L) L L) L L), 0, (N 29 0 0 L L (N 0 0 0 L (N 0 10369 0 L L L) L)), 0, L, 11, L, 0, L⟩,
  ⟨11786911, 1101057, 0, (N 0 11 13 (N 0 0 0 (N 19 9643 163 L L L) (N 37 0 13 L L L) L) L L), 0, (N 0 0 0 (N 0 19 0 L L L) L L), 0, (N 0 0 0 L (N 17729 0 19 L L L) (N 103 0 0 L L L)), 13, L, 37, L⟩,
  ⟨11811361, 1084000, 0, (N 0 13 0 (N 0 157 19 (N 1213 17489 0 L L L) L L) L (N 0 37 131 L L L)), 0, (N 137 0 17 L L L), 0, L, 0, L, 0, L⟩,
  ⟨11869531, 1084000, 0, (N 0 3343 3109 (N 0 23 73 (N 11 41 0 L L L) L L) L L), 0, (N 73 0 29 L L L), 0, L, 0, L, 0, L⟩,
  ⟨11977891, 1084000, 0, (N 0 13 1249 (N 0 0 977 (N 10987 0 0 L (N 397 0 63389 L L L) L) (N 0 0 103 L L L) L) L L), 0, (N 17 0 1999 L L L), 0, L, 59, L, 11, L⟩,
  ⟨12073801, 1084000, 0, (N 0 41 0 (N 0 5171 131 (N 11 37 13 L L L) L L) L L), 0, (N 0 0 349 L L L), 0, (N 67 11 23 L L L), 47, L, 41, L⟩,
  ⟨12154231, 1084000, 0, (N 0 0 0 (N 0 17 73 (N 31 47 113 L L L) L L) (N 71 0 13 L L L) L), 0, (N 0 0 13163 L L L), 13, L, 0, L, 35257, L⟩,
  ⟨12290281, 1084000, 0, (N 0 13 0 (N 0 2797 0 (N 11 227 3529 L L L) L L) L (N 19 0 461 L (N 0 0 19 L L L) L)), 0, (N 107 0 0 L L L), 53, L, 0, L, 41, L⟩,
  ⟨12300181, 1084000, 0, (N 0 0 0 (N 0 19 13 (N 11 61 31 L L L) L L) (N 11 0 113 L L L) L), 0, (N 0 0 23 L L L), 31, L, 0, L, 19, L⟩,
  ⟨12332731, 1084000, 0, (N 0 11 0 (N 0 17 31 (N 109 13 31 L L L) L L) L L), 0, (N 0 0 13 L L L), 31, L, 23, L, 13, L⟩,
  ⟨12491971, 1084000, 0, (N 0 59 173 (N 0 11 1439 (N 37 443 0 L L L) L L) L L), 0, (N 17 0 877 L L L), 0, L, 11, L, 23, L⟩,
  ⟨12633631, 1084000, 0, (N 0 107 17 (N 0 17 0 (N 251 11 29 L L L) L L) L L), 0, (N 19 0 0 L L L), 11, L, 0, L, 19, L⟩,
  ⟨12640561, 1084000, 0, (N 0 71 31 (N 0 83 0 (N 641 11 31 L L L) L L) L L), 0, (N 859 0 0 L L L), 11, L, 71, L, 19717, L⟩,
  ⟨12747121, 1084000, 0, (N 0 61 19 (N 0 43 13 (N 577 97 0 L L L) L L) L L), 0, (N 109 0 83 L L L), 0, L, 0, L, 11, L⟩,
  ⟨12814051, 1084000, 0, (N 0 13 0 (N 0 11 0 (N 19 29 601 L L L) L (N 0 0 59 L (N 13 0 41 L L L) L)) L L), 0, (N 0 0 37 L L L), 83, L, 11, L, 311, L⟩,
  ⟨12913231, 1084000, 0, (N 0 59 13 (N 0 0 12953 (N 19 29 0 L L L) (N 0 0 13 L L L) L) L L), 0, (N 17 0 0 L L (N 0 17 0 L L L)), 0, L, 13, L, 47, L⟩,
  ⟨12950341, 1084000, 0, (N 0 0 0 (N 0 11 109 (N 0 23 211 (N 19 59 0 L L L) L L) L L) (N 13 0 47 L L L) L), 0, (N 0 0 2707 L L L), 10529, L, 11, L, 443, L⟩,
  ⟨12968581, 1084000, 0, (N 0 71 0 (N 0 13 0 (N 1697 11 29 L L L) L L) L (N 19 547 58909 L L L)), 0, (N 0 0 0 (N 0 0 0 L (N 0 17 0 L L L) L) L L), 11, L, 71, L, 0, L⟩,
  ⟨13007851, 1084000, 0, (N 0 0 0 (N 0 113 0 (N 19 11 13 L L L) L L) (N 0 0 0 L L (N 0 0 0 L L L)) (N 13 29 0 L L (N 0 2083 17 (N 23 17 0 L L L) L L))), 0, (N 6917 0 0 L L L), 11, L, 29, L, 61, L⟩,
  ⟨13144141, 1084000, 0, (N 0 47 17 (N 0 17 0 (N 0 11 599 (N 19 0 29 L (N 0 0 19 L L L) L) L L) L L) L L), 0, (N 107 0 0 L L L), 11, L, 41, L, 0, L⟩,
  ⟨13388581, 1084000, 0, (N 0 29 167 (N 0 11 0 (N 293 41 101 L L L) L L) L L), 0, (N 0 0 0 (N 0 89 0 L L L) L L), 13, L, 11, L, 28979, L⟩,
  ⟨13593331, 1084000, 0, (N 0 11 0 (N 0 991 0 (N 0 241 59 (N 79 13 0 L L (N 0 7757 43 L L L)) L L) L L) L (N 211 0 31 L (N 0 0 13 L L L) L)), 0, (N 59 0 0 L L L), 13, L, 43, L, 53, L⟩,
  ⟨13674181, 1084000, 0, (N 0 11 23203 (N 0 103 0 (N 19 101 0 L L (N 0 11 21379 L L L)) L L) L L), 0, (N 13 0 0 L L L), 0, (N 0 13 0 L L (N 0 0 37 L L L)), 0, L, 0, L⟩,
  ⟨13695631, 1084000, 0, (N 0 11 0 (N 0 15607 0 (N 97 89 17159 L L L) L (N 0 13 17 L L L)) L L), 0, (N 0 0 41 L L L), 1297, L, 0, L, 263, L⟩,
  ⟨13824121, 1084000, 0, (N 0 0 2069 (N 0 7817 0 (N 11 29 13 L L L) L L) (N 0 0 71387 L L L) L), 0, (N 3947 0 0 L L L), 0, (N 0 11 9419 L L L), 67, L, 0, L⟩,
  ⟨14018881, 1084000, 0, (N 0 19 13 (N 0 11 21601 (N 31 53 0 L L L) L L) L L), 0, (N 79 0 11059 L L L), 0, L, 11, L, 0, L⟩,
  ⟨14049661, 1084000, 0, (N 0 19 271 (N 0 13 0 (N 47 11 1279 L L L) L L) L L), 0, (N 29 0 0 L L L), 11, L, 0, L, 53, L⟩,
  ⟨14410861, 1084000, 0, (N 0 0 1097 (N 0 6761 0 (N 11 0 157 L (N 0 0 0 (N 0 6143 0 L L L) L L) L) L L) (N 0 0 0 L L (N 0 0 0 L L L)) L), 0, (N 9643 0 0 L L L), 353, L, 73, L, 23, L⟩,
  ⟨15813241, 1096194, 0, (N 0 11 89 (N 0 13 0 (N 0 223 0 (N 41 6203 17 L L L) L (N 0 11 148483 L L L)) L L) L L), 0, (N 239 0 0 L L L), 0, (N 0 3557 13 L L L), 41, L, 61, L⟩,
  ⟨16210351, 1084000, 0, (N 0 6679 59 (N 0 29 0 (N 11 5011 47 L L L) L L) L L), 0, (N 13 0 0 L L L), 37, L, 241, L, 61, L⟩,
  ⟨16253821, 1084000, 0, (N 0 79 1097 (N 0 31 0 (N 17 9403 13 L L L) L L) L L), 0, (N 9349 0 0 L L L), 0, (N 0 0 23 L (N 118171 0 103 L L L) L), 17, L, 107, L⟩,
  ⟨16256341, 1084000, 0, (N 0 0 41 (N 0 0 0 (N 59 1039 83 L L L) (N 11 0 47 L L L) L) (N 0 0 0 L L (N 0 0 0 L L L)) L), 0, (N 37 0 0 L L L), 0, (N 0 41 0 L L (N 0 0 17 L L L)), 0, L, 11, L⟩,
  ⟨16439251, 1084000, 0, (N 0 11 17 (N 0 17 0 (N 19 31 2861 L L L) L L) L L), 0, (N 97 0 0 L L L), 73, L, 317, L, 191, L⟩,
  ⟨16542991, 1084000, 0, (N 0 0 191 (N 0 37 0 (N 11 0 4723 L (N 131 0 0 L L L) L) L L) (N 0 0 37 L L L) L), 0, (N 73 0 0 L L L), 47, L, 17, L, 26731, L⟩,
  ⟨16576381, 1084000, 0, (N 0 13 19 (N 0 11 0 (N 29 0 17 L (N 0 0 0 (N 0 11 0 L L L) L L) L) L L) L L), 0, (N 1187 0 0 L L L), 29, L, 11, L, 86627, L⟩,
  ⟨17054971, 1084000, 0, (N 0 97 691 (N 0 0 0 (N 23 11 29 L L L) (N 37 0 0 L L (N 0 0 0 L (N 0 11 0 L L L) L)) L) L L), 0, (N 0 0 0 (N 0 0 0 L (N 0 13 0 L L L) L) L L), 11, L, 6121, L, 37, L⟩,
  ⟨17230111, 1084000, 0, (N 0 0 31 (N 0 11 0 (N 83 587 23 L L L) L L) (N 0 0 23 L L L) L), 0, (N 19 0 0 L L L), 31, L, 11, L, 19, L⟩,
  ⟨17383411, 1084000, 0, (N 0 11549 13 (N 0 0 0 (N 23 0 89 L (N 36229 0 0 L L L) L) (N 151 0 13 L L L) L) L L), 0, (N 31 0 0 L L L), 167, L, 13, L, 127, L⟩,
  ⟨17690221, 1132750, 0, (N 0 13 0 (N 0 29 0 (N 0 11 17 (N 13 17 0 L L (N 37 31 42853 L L L)) L L) L L) L (N 31 5563 0 L L (N 0 109 79 (N 13 23 0 L L L) L L))), 0, (N 0 0 0 (N 0 463 0 L L L) L L), 11, L, 41, L, 0, L⟩,
  ⟨19272571, 1095687, 0, (N 0 19 13 (N 0 113 0 (N 0 11 0 (N 0 1873 17 (N 353 13 0 L L L) L L) L (N 0 887 13 L L L)) L L) L L), 0, (N 997 0 0 L L L), 11, L, 13, L, 9337, L⟩,
  ⟨19859941, 1084000, 0, (N 0 1171 0 (N 0 59 0 (N 1999 0 997 L (N 101 0 0 L L L) L) L L) L (N 313 11 107 L L L)), 0, (N 17 0 0 L L L), 223, L, 23, L, 11, L⟩,
  ⟨20201191, 1113390, 0, (N 0 47 0 (N 0 0 0 (N 0 11 0 (N 0 0 23 (N 23 0 0 L L L) (N 0 0 29 L L L) L) L (N 0 353 7499 L L L)) (N 29 0 23 L L L) L) L (N 467 1031 199 L L L)), 0, (N 61 0 0 L L L), 11, L, 0, L, 2731, L⟩
]

set_option maxHeartbeats 2000000 in
theorem allExcSpecs3_ok : allExcSpecs3.all checkExcSpec = true := rfl

def allExcSpecs : List ExcSpec := allExcSpecs0 ++ allExcSpecs1 ++ allExcSpecs2 ++ allExcSpecs3

theorem allExcSpecs_ok : allExcSpecs.all checkExcSpec = true := by
  simp [allExcSpecs, allExcSpecs0_ok, allExcSpecs1_ok, allExcSpecs2_ok, allExcSpecs3_ok]


-- Also verify 4194271 and 17326207 certs by rfl!
def cert4194271 : AlphaCert :=
  AlphaCert.node 0 0 229 AlphaCert.leaf
    (AlphaCert.node 17 0 0 AlphaCert.leaf AlphaCert.leaf
      (AlphaCert.node 0 17 0 AlphaCert.leaf AlphaCert.leaf AlphaCert.leaf))
    AlphaCert.leaf

theorem cert4194271_ok : evalAlphaNat cert4194271 3 4194271 = some 128909 := rfl

def cert17326207 : AlphaCert :=
  AlphaCert.node 5821 0 307 AlphaCert.leaf AlphaCert.leaf AlphaCert.leaf

theorem cert17326207_ok : evalAlphaNat cert17326207 2 17326207 = some 2200 := rfl


-- =========================================================================
-- SECTION 3: Generic transition, fiber peeling, mod-105 & kill-case bounds
-- =========================================================================

lemma αge128_le_αN_succ (n c : ℕ) : αge128 c ≤ αN (n + 1) c := by
  change αge128 c ≤ stepAlpha (αN n) c
  unfold stepAlpha
  exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma αN_mono_steps : ∀ {m n : ℕ} (c : ℕ), m ≤ n → isV105 c = true → αN n c ≤ αN m c
  | m, n, c, hmn, hv => by
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact (αN_succ_le k c hv).trans ih

lemma isV105_of_mem_P {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    {p : ℕ} (hp : p ∈ P) (hge : 224 ≤ p) : isV105 p = true := by
  have hpr := (hP p hp).1
  have hn3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp h; omega
  have hn3p : ¬ 3 ∣ p + 1 := fun h => by have := T3 p hp h; omega
  have hn5 : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp h; omega
  have hn5p : ¬ 5 ∣ p + 1 := fun h => by have := T5 p hp h; omega
  have hn7 : ¬ 7 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp h; omega
  have hn7p : ¬ 7 ∣ p + 1 := fun h => by have := T7 p hp h; omega
  have hm3 : p % 3 = 1 := by omega
  have hm5 : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 := by omega
  have hm7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 := by omega
  unfold isV105
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨hm3, ?_⟩, ?_⟩
  · rcases hm5 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rcases hm7 with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

lemma mod3_of_isV105 {n : ℕ} (hv : isV105 n = true) : n % 3 = 1 := by
  unfold isV105 at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.1

lemma αge128_ge_62 {c : ℕ} (hv : isV105 c = true) : (62 : ℚ) / 1000000 ≤ αge128 c := by
  have htab := alphaTable_at (c % 105) (Nat.mod_lt _ (by decide)) (by rwa [isV105_mod])
  rw [αge128Nat_mod] at htab
  unfold αge128
  exact div_le_div_of_nonneg_right (by exact_mod_cast htab.2.2.1) (by norm_num)

lemma β_gen_step_large {c p : ℕ} (hc : 2 ≤ c) (hv_c : isV105 c = true)
    (hp : 2 ≤ p) (hge : 32768 * c - 1 ≤ p) :
    (1 + 1 / (c : ℚ)) * β_gen p ≤ β_gen c := by
  have hβp : β_gen p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := (β_gen_bounds hp).2
  have h1 : β_gen p ≤ 1 + (1 + 1) / ((p : ℚ) - 1) := by
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
    have hden : (p : ℚ) - 1 ≠ 0 := by linarith
    have heq : 1 + (1 + 1 : ℚ) / ((p : ℚ) - 1) = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      field_simp; ring
    linarith
  have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  refine (mul_le_mul_of_nonneg_left h1 h0).trans ?_
  unfold β_gen
  rw [if_pos hv_c]
  have hac : (62 : ℚ) / 1000000 ≤ αN 5 c := (αge128_ge_62 hv_c).trans (αge128_le_αN_succ 4 c)
  have hge_q : (32768 : ℚ) * (c : ℚ) - 1 ≤ (p : ℚ) := by
    have h1' : 1 ≤ 32768 * c := by omega
    have hcast : ((32768 * c - 1 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge
    rw [Nat.cast_sub h1'] at hcast
    push_cast at hcast
    exact hcast
  exact step_pow2_aux hc (M := 32768) (ap := 1) (ac := αN 5 c) (by norm_num)
    (by norm_num) (by norm_num) (αN_nonneg 5 c) (αN_le_one 5 c hv_c) hge_q (by linarith)

lemma β_gen_step_pow {c p k : ℕ} (hc : 2 ≤ c) (hk : 2 ≤ k)
    (hv_c : isV105 c = true) (hv_p : isV105 p = true)
    (hp_eq : p = k * c - 1) (hrel : 1 + αN 5 p ≤ (k : ℚ) * αN 5 c) :
    (1 + 1 / (c : ℚ)) * β_gen p ≤ β_gen c := by
  unfold β_gen
  rw [if_pos hv_p, if_pos hv_c]
  have hge_q : (k : ℚ) * (c : ℚ) - 1 ≤ (p : ℚ) := by
    have h1 : 1 ≤ k * c := Nat.mul_le_mul (by omega : 1 ≤ k) (by omega : 1 ≤ c)
    have hcast : ((k * c - 1 : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast hp_eq.symm
    rw [Nat.cast_sub h1] at hcast
    push_cast at hcast
    linarith
  exact step_pow2_aux hc (M := (k : ℚ)) (ap := αN 5 p) (ac := αN 5 c) (by exact_mod_cast hk)
    (αN_nonneg 5 p) (αN_le_one 5 p hv_p) (αN_nonneg 5 c) (αN_le_one 5 c hv_c) hge_q hrel

lemma β_gen_step {c p : ℕ} (hcP : c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hv_c : isV105 c = true) (hv_p : isV105 p = true) (hc : 20699 ≤ c)
    (hd : c ∣ p + 1) (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 20699 ≤ r) :
    (1 + 1 / (c : ℚ)) * β_gen p ≤ β_gen c := by
  have hcop : Nat.Coprime 2 c := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hcP).mp h; omega
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 hcop hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    by_cases he14 : 14 ≤ e
    · have hpow : 2 ^ 14 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he14
      have hge : 32768 * c - 1 ≤ p := by
        have : 2 ^ 14 = 16384 := by decide
        have : 2 * c * 16384 ≤ 2 * c * 2 ^ e := Nat.mul_le_mul_left _ (by omega)
        omega
      exact β_gen_step_large (by omega) hv_c hp.two_le hge
    · have helt : e < 14 := by omega
      have hc3 : c % 3 = 1 := mod3_of_isV105 hv_c
      have hp3 : p % 3 = 1 := mod3_of_isV105 hv_p
      have hstep := stepAlpha_α5_le c hv_c
      have htab := alphaTable_at (c % 105) (Nat.mod_lt _ (by decide)) (by rwa [isV105_mod])
      rw [α0Nat_mod, αge128Nat_mod] at htab
      have hage := αge128_le_αN_succ 4 c
      have hc1 : 1 ≤ c := by omega
      interval_cases e
      · -- e = 0: p = 2*c - 1
        have hp_eq : p = 2 * c - 1 := by omega
        have hrel : 1 + αN 5 p ≤ 2 * αN 5 c := by
          unfold stepAlpha at hstep
          have h2 : (if (2 * c - 1).Prime ∧ isV105 (2 * c - 1) = true then (1 + αN 5 (2 * c - 1)) / 2 else 0) ≤ αN 5 c :=
            (le_max_left _ _).trans hstep
          rw [← hp_eq, if_pos ⟨hp, hv_p⟩] at h2
          linarith
        exact β_gen_step_pow (by omega) (by decide) hv_c hv_p hp_eq hrel
      · omega
      · -- e = 2: p = 8*c - 1
        have hp_eq : p = 8 * c - 1 := by omega
        have hrel : 1 + αN 5 p ≤ 8 * αN 5 c := by
          unfold stepAlpha at hstep
          have h8 : (if (8 * c - 1).Prime ∧ isV105 (8 * c - 1) = true then (1 + αN 5 (8 * c - 1)) / 8 else 0) ≤ αN 5 c :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans hstep
          rw [← hp_eq, if_pos ⟨hp, hv_p⟩] at h8
          linarith
        exact β_gen_step_pow (by omega) (by decide) hv_c hv_p hp_eq hrel
      · omega
      · -- e = 4: p = 32*c - 1
        have hp_eq : p = 32 * c - 1 := by omega
        have hrel : 1 + αN 5 p ≤ 32 * αN 5 c := by
          unfold stepAlpha at hstep
          have h32 : (if (32 * c - 1).Prime ∧ isV105 (32 * c - 1) = true then (1 + αN 5 (32 * c - 1)) / 32 else 0) ≤ αN 5 c :=
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hstep
          rw [← hp_eq, if_pos ⟨hp, hv_p⟩] at h32
          linarith
        exact β_gen_step_pow (by omega) (by decide) hv_c hv_p hp_eq hrel
      · omega
      · -- e = 6: p = 128*c - 1
        have hp_eq : p = 128 * c - 1 := by omega
        have hm : isV105 ((128 * (c % 105) + 104) % 105) = true := by
          rw [← mod105_mul_sub_one 128 c hc1 (by decide), ← hp_eq, isV105_mod]; exact hv_p
        have hle := htab.2.2.2.2.2.2.1 hm
        rw [← mod105_mul_sub_one 128 c hc1 (by decide), ← hp_eq, α0Nat_mod] at hle
        have hα0 := αN_le_α0 5 p hv_p
        have hrel : 1 + αN 5 p ≤ 128 * αN 5 c := by
          unfold α0 at hα0; unfold αge128 at hage
          have hq : (1000000 : ℚ) + (α0Nat p : ℚ) ≤ 128 * (αge128Nat c : ℚ) := by exact_mod_cast hle
          linarith
        exact β_gen_step_pow (by omega) (by decide) hv_c hv_p hp_eq hrel
      · omega
      · -- e = 8: p = 512*c - 1
        have hp_eq : p = 512 * c - 1 := by omega
        have hm : isV105 ((512 * (c % 105) + 104) % 105) = true := by
          rw [← mod105_mul_sub_one 512 c hc1 (by decide), ← hp_eq, isV105_mod]; exact hv_p
        have hle := htab.2.2.2.2.2.2.2.1 hm
        rw [← mod105_mul_sub_one 512 c hc1 (by decide), ← hp_eq, α0Nat_mod] at hle
        have hα0 := αN_le_α0 5 p hv_p
        have hrel : 1 + αN 5 p ≤ 512 * αN 5 c := by
          unfold α0 at hα0; unfold αge128 at hage
          have hq : (1000000 : ℚ) + (α0Nat p : ℚ) ≤ 512 * (αge128Nat c : ℚ) := by exact_mod_cast hle
          linarith
        exact β_gen_step_pow (by omega) (by decide) hv_c hv_p hp_eq hrel
      · omega
      · -- e = 10: p = 2048*c - 1
        have hp_eq : p = 2048 * c - 1 := by omega
        have hm : isV105 ((2048 * (c % 105) + 104) % 105) = true := by
          rw [← mod105_mul_sub_one 2048 c hc1 (by decide), ← hp_eq, isV105_mod]; exact hv_p
        have hle := htab.2.2.2.2.2.2.2.2.1 hm
        rw [← mod105_mul_sub_one 2048 c hc1 (by decide), ← hp_eq, α0Nat_mod] at hle
        have hα0 := αN_le_α0 5 p hv_p
        have hrel : 1 + αN 5 p ≤ 2048 * αN 5 c := by
          unfold α0 at hα0; unfold αge128 at hage
          have hq : (1000000 : ℚ) + (α0Nat p : ℚ) ≤ 2048 * (αge128Nat c : ℚ) := by exact_mod_cast hle
          linarith
        exact β_gen_step_pow (by omega) (by decide) hv_c hv_p hp_eq hrel
      · omega
      · -- e = 12: p = 8192*c - 1
        have hp_eq : p = 8192 * c - 1 := by omega
        have hm : isV105 ((8192 * (c % 105) + 104) % 105) = true := by
          rw [← mod105_mul_sub_one 8192 c hc1 (by decide), ← hp_eq, isV105_mod]; exact hv_p
        have hle := htab.2.2.2.2.2.2.2.2.2 hm
        rw [← mod105_mul_sub_one 8192 c hc1 (by decide), ← hp_eq, α0Nat_mod] at hle
        have hα0 := αN_le_α0 5 p hv_p
        have hrel : 1 + αN 5 p ≤ 8192 * αN 5 c := by
          unfold α0 at hα0; unfold αge128 at hage
          have hq : (1000000 : ℚ) + (α0Nat p : ℚ) ≤ 8192 * (αge128Nat c : ℚ) := by exact_mod_cast hle
          linarith
        exact β_gen_step_pow (by omega) (by decide) hv_c hv_p hp_eq hrel
      · omega
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * c * 2 ^ e * k, by rw [hj]; ring⟩
    have hrge : 20699 ≤ r := hmin r hr hr2 hrp
    have hmul : 20699 ≤ 2 ^ e * (r * k) :=
      le_trans hrge (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
    have hge : 32768 * c - 1 ≤ p := by
      have : 2 * c * 20699 ≤ 2 * c * (2 ^ e * (r * k)) := Nat.mul_le_mul_left _ hmul
      omega
    exact β_gen_step_large (by omega) hv_c hp.two_le hge

-- Crude upper bounds when 2c-1 or 8u-7 is composite (kills mod-105 classes {31,61,16})
lemma αge128_le_quarter {c : ℕ} (hv : isV105 c = true) : αge128 c ≤ 1 / 4 := by
  have hchk : (List.range 105).all (fun r => !isV105 r || αge128Nat r <= 250000) = true := by decide
  have h := List.all_eq_true.mp hchk (c % 105) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [isV105_mod, αge128Nat_mod] at h
  simp only [hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  unfold αge128
  have hq : (αge128Nat c : ℚ) ≤ 250000 := by exact_mod_cast h
  linarith

lemma stepAlpha_le_quarter_of_not_prime {c : ℕ} (hv : isV105 c = true) (hnp : ¬ (2 * c - 1).Prime) :
    stepAlpha α0 c ≤ 1 / 4 := by
  unfold stepAlpha
  refine max_le ?_ (max_le ?_ (max_le ?_ (αge128_le_quarter hv)))
  · rw [if_neg (fun h => hnp h.1)]; norm_num
  · split_ifs with h8
    · have := α0_le_one (8 * c - 1); linarith
    · norm_num
  · split_ifs with h32
    · have := α0_le_one (32 * c - 1); linarith
    · norm_num

lemma αN5_le_quarter_of_not_prime {c : ℕ} (hv : isV105 c = true) (hnp : ¬ (2 * c - 1).Prime) :
    αN 5 c ≤ 1 / 4 :=
  (αN_mono_steps c (by decide : 1 ≤ 5) hv).trans (stepAlpha_le_quarter_of_not_prime hv hnp)

lemma αN5_le_five_eighths_of_not_prime {u : ℕ} (hu : 1 ≤ u)
    (hv2 : isV105 (2 * u - 1) = true) (hnp : ¬ (8 * u - 7).Prime) :
    αN 5 (2 * u - 1) ≤ 5 / 8 := by
  change stepAlpha (αN 4) (2 * u - 1) ≤ 5 / 8
  unfold stepAlpha
  refine max_le ?_ (max_le ?_ (max_le ?_ ((αge128_le_quarter hv2).trans (by norm_num))))
  · split_ifs with h2
    · have heq : 2 * (2 * u - 1) - 1 = 4 * u - 3 := by omega
      have heq2 : 2 * (4 * u - 3) - 1 = 8 * u - 7 := by omega
      rw [heq] at h2 ⊢
      have h4 : αN 4 (4 * u - 3) ≤ 1 / 4 :=
        (αN_mono_steps (4 * u - 3) (by decide : 1 ≤ 4) h2.2).trans
          (stepAlpha_le_quarter_of_not_prime h2.2 (by rwa [heq2]))
      linarith
    · norm_num
  · split_ifs with h8
    · have := αN_le_one 4 (8 * (2 * u - 1) - 1) h8.2; linarith
    · norm_num
  · split_ifs with h32
    · have := αN_le_one 4 (32 * (2 * u - 1) - 1) h32.2; linarith
    · norm_num

-- General 5-step fiber peeling lemma
lemma fiber_peel5 {u : ℕ} (hu : 25000 ≤ u) (hu3 : u % 3 = 1) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    {b2 b8 b32 b128 b512 : ℚ}
    (hb1 : 1 ≤ b2 ∧ 1 ≤ b8 ∧ 1 ≤ b32 ∧ 1 ≤ b128 ∧ 1 ≤ b512)
    (h2 : 2 * u - 1 ∈ Q → β (2 * u - 1) ≤ b2)
    (h8 : 8 * u - 1 ∈ Q → β (8 * u - 1) ≤ b8)
    (h32 : 32 * u - 1 ∈ Q → β (32 * u - 1) ≤ b32)
    (h128 : 128 * u - 1 ∈ Q → β (128 * u - 1) ≤ b128)
    (h512 : 512 * u - 1 ∈ Q → β (512 * u - 1) ≤ b512) :
    ∏ q ∈ Q, β q ≤ b2 * b8 * b32 * b128 * b512 * (1 + 8 / (6144 * (u : ℚ) - 8)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not Q (fun q => q < 2048 * u - 1) β
  set Qhead := Q.filter (fun q => q < 2048 * u - 1)
  set Qtail := Q.filter (fun q => ¬ q < 2048 * u - 1)
  have hsub : Qhead ⊆ ({2 * u - 1, 8 * u - 1, 32 * u - 1, 128 * u - 1, 512 * u - 1} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqQ, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq3, k, hk1, hkq⟩ := hQ q hqQ
    have hklt : k < 11 := by
      by_contra h
      have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2048 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u (by omega)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr (Or.inl (by omega))
    · omega
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
    · omega
  let g : ℕ → ℚ := fun q =>
    if q = 2 * u - 1 then b2
    else if q = 8 * u - 1 then b8
    else if q = 32 * u - 1 then b32
    else if q = 128 * u - 1 then b128
    else if q = 512 * u - 1 then b512
    else 1
  have hg1 : ∀ q, 1 ≤ g q := fun q => by
    dsimp only [g]
    split_ifs <;> linarith [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2]
  have hhead_le : ∏ q ∈ Qhead, β q ≤ ∏ q ∈ Qhead, g q := by
    refine Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1) (fun q hq => ?_)
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    have hqm := hsub hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    dsimp only [g]
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl]; exact h2 hqQ
    · rw [if_neg (by omega), if_pos rfl]; exact h8 hqQ
    · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; exact h32 hqQ
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact h128 hqQ
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact h512 hqQ
  have hhead_sub : ∏ q ∈ Qhead, g q ≤
      ∏ q ∈ ({2 * u - 1, 8 * u - 1, 32 * u - 1, 128 * u - 1, 512 * u - 1} : Finset ℕ), g q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun i _ => by linarith [hg1 i]) (fun i _ _ => hg1 i)
  have hhead_eval : ∏ q ∈ ({2 * u - 1, 8 * u - 1, 32 * u - 1, 128 * u - 1, 512 * u - 1} : Finset ℕ), g q =
      b2 * b8 * b32 * b128 * b512 := by
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton]
    dsimp only [g]
    rw [if_pos rfl, if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    ring
  have hhead : ∏ q ∈ Qhead, β q ≤ b2 * b8 * b32 * b128 * b512 :=
    hhead_le.trans (hhead_sub.trans hhead_eval.le)
  have htail_le : ∏ q ∈ Qtail, β q ≤ ∏ q ∈ Qtail, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)
  have hq4 : ∀ q ∈ Qtail, ∀ q' ∈ Qtail, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, _, he⟩ := hQ q (Finset.mem_filter.mp hq).1
    obtain ⟨h3', k', _, he'⟩ := hQ q' (Finset.mem_filter.mp hq').1
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul := Nat.mul_le_mul_right u this
      rw [show 2 ^ (k + 2) * u = 4 * (2 ^ k * u) by ring] at hmul
      omega
  have hqt := quad_tail Qtail.card Qtail (2048 * u) rfl (by omega)
    (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega) hq4
  have hqt_eq : 3 * ((2048 * u : ℕ) : ℚ) / (3 * ((2048 * u : ℕ) : ℚ) - 8) =
      1 + 8 / (6144 * (u : ℚ) - 8) := by
    have huq : (25000 : ℚ) ≤ u := by exact_mod_cast hu
    push_cast
    rw [show (3 : ℚ) * (2048 * (u : ℚ)) = 6144 * (u : ℚ) by ring]
    have hden : 6144 * (u : ℚ) - 8 ≠ 0 := by linarith
    field_simp
    ring
  have htail : ∏ q ∈ Qtail, β q ≤ 1 + 8 / (6144 * (u : ℚ) - 8) :=
    htail_le.trans (hqt.trans hqt_eq.le)
  have hnnT : 0 ≤ ∏ q ∈ Qtail, β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1
  have hnnH : 0 ≤ b2 * b8 * b32 * b128 * b512 := by
    have := hb1.1; have := hb1.2.1; have := hb1.2.2.1; have := hb1.2.2.2.1; have := hb1.2.2.2.2
    positivity
  have hmul := mul_le_mul hhead htail hnnT hnnH
  rw [hsplit] at hmul
  exact hmul

-- Soundness of evalFiberStep and evalFiberNat
lemma evalFiberStep_sound {z k w acc next : ℕ} {ac : AlphaCert}
    (hz : 25000 ≤ z) (hk : 2 ≤ k)
    (Q : Finset ℕ) (hQp : ∀ q ∈ Q, q.Prime ∧ isV105 q = true)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, β q ≤ β_gen q)
    (hstep : evalFiberStep z k w ac acc = some next) :
    ∃ bk : ℚ, 1 ≤ bk ∧ (k * z - 1 ∈ Q → β (k * z - 1) ≤ bk) ∧
      (1 + (acc : ℚ) / (1000000 * (z : ℚ))) * bk ≤
        1 + (next : ℚ) / (1000000 * (z : ℚ)) := by
  unfold evalFiberStep at hstep
  dsimp only at hstep
  by_cases hv : isV105 (k * z - 1) = true
  · have hnot : (!isV105 (k * z - 1)) = false := by simp [hv]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hw : w > 0
    · simp only [hw, ↓reduceIte] at hstep
      split_ifs at hstep with hchk
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      refine ⟨1, le_rfl, fun hmem => absurd (hQp _ hmem).1 (not_prime_of_wit hchk.1.1 hchk.1.2 hchk.2), by linarith⟩
    · simp only [hw, ↓reduceIte, Option.map_eq_some_iff] at hstep
      obtain ⟨an, han, hnext⟩ := hstep
      subst hnext
      set tk := ceilDiv ((1000000 + an) * z) (k * z - 1 - 1)
      refine ⟨1 + (tk : ℚ) / (1000000 * (z : ℚ)), le_add_of_nonneg_right (by positivity), fun hmem => ?_, mulTermNat_sound (by omega)⟩
      have hα := evalAlphaNat_sound ac 5 (k * z - 1) an hv han
      have hβq := hβ _ hmem
      unfold β_gen at hβq
      rw [if_pos hv] at hβq
      have hqz : 1 ≤ k * z - 1 - 1 := by
        have : 2 * 25000 ≤ k * z := Nat.mul_le_mul hk hz
        omega
      have hcd := ceilDiv_spec (a := (1000000 + an) * z) (b := k * z - 1 - 1) (by omega)
      have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
      have hqsub : ((k * z - 1 : ℕ) : ℚ) - 1 = ((k * z - 1 - 1 : ℕ) : ℚ) := by
        have h1 : 1 ≤ k * z - 1 := by omega
        rw [Nat.cast_sub h1]; simp
      have hden_pos : (0 : ℚ) < ((k * z - 1 - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < k * z - 1 - 1)
      have h1 : (1 + αN 5 (k * z - 1)) / (((k * z - 1 : ℕ) : ℚ) - 1) ≤
          (tk : ℚ) / (1000000 * (z : ℚ)) := by
        rw [hqsub, div_le_div_iff₀ hden_pos (by positivity)]
        have h2 : (1 + αN 5 (k * z - 1)) * (1000000 * (z : ℚ)) ≤ ((1000000 + (an : ℚ)) * (z : ℚ)) := by
          have : (1 + αN 5 (k * z - 1)) * 1000000 ≤ 1000000 + (an : ℚ) := by linarith
          nlinarith
        have h3 : ((1000000 + (an : ℚ)) * (z : ℚ)) ≤ (tk : ℚ) * ((k * z - 1 - 1 : ℕ) : ℚ) := by
          have hcd' : ((1000000 + (an : ℚ)) * (z : ℚ)) / ((k * z - 1 - 1 : ℕ) : ℚ) ≤ (tk : ℚ) := by
            simpa [Nat.cast_mul, Nat.cast_add] using hcd
          rwa [div_le_iff₀ hden_pos] at hcd'
        linarith
      linarith
  · have hnot : (!isV105 (k * z - 1)) = true := by
      cases h : isV105 (k * z - 1) <;> simp_all
    simp only [hnot, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact ⟨1, le_rfl, fun hmem => absurd (hQp _ hmem).2 hv, by linarith⟩

lemma evalFiberNat_sound {z w2 w8 w32 w128 w512 v : ℕ} {c2 c8 c32 c128 c512 : AlphaCert}
    (hz : 25000 ≤ z) (hz3 : z % 3 = 1)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * z)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q)
    (heval : evalFiberNat z w2 c2 w8 c8 w32 c32 w128 c128 w512 c512 = some v) :
    ∏ q ∈ Q, β q ≤ 1 + (v : ℚ) / (1000000 * (z : ℚ)) := by
  unfold evalFiberNat at heval
  cases h1 : evalFiberStep z 2 w2 c2 0 with
  | none => simp [h1] at heval
  | some a1 =>
    rw [h1] at heval; dsimp only at heval
    cases h2 : evalFiberStep z 8 w8 c8 a1 with
    | none => simp [h2] at heval
    | some a2 =>
      rw [h2] at heval; dsimp only at heval
      cases h3 : evalFiberStep z 32 w32 c32 a2 with
      | none => simp [h3] at heval
      | some a3 =>
        rw [h3] at heval; dsimp only at heval
        cases h4 : evalFiberStep z 128 w128 c128 a3 with
        | none => simp [h4] at heval
        | some a4 =>
          rw [h4] at heval; dsimp only at heval
          cases h5 : evalFiberStep z 512 w512 c512 a4 with
          | none => simp [h5] at heval
          | some a5 =>
            rw [h5] at heval; dsimp only at heval
            simp only [Option.some.injEq] at heval
            subst heval
            have hQp : ∀ q ∈ Q, q.Prime ∧ isV105 q = true := fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩
            have hβg : ∀ q ∈ Q, β q ≤ β_gen q := fun q hq => (hβ q hq).2
            obtain ⟨b2, hb2_1, hb2_q, hb2_m⟩ := evalFiberStep_sound hz (by decide) Q hQp β hβg h1
            obtain ⟨b8, hb8_1, hb8_q, hb8_m⟩ := evalFiberStep_sound hz (by decide) Q hQp β hβg h2
            obtain ⟨b32, hb32_1, hb32_q, hb32_m⟩ := evalFiberStep_sound hz (by decide) Q hQp β hβg h3
            obtain ⟨b128, hb128_1, hb128_q, hb128_m⟩ := evalFiberStep_sound hz (by decide) Q hQp β hβg h4
            obtain ⟨b512, hb512_1, hb512_q, hb512_m⟩ := evalFiberStep_sound hz (by decide) Q hQp β hβg h5
            have hpeel := fiber_peel5 hz hz3 Q
              (fun q hq => ⟨by have := mod3_of_isV105 (hQ q hq).2.1; omega, (hQ q hq).2.2⟩)
              β (fun q hq => ⟨(hβ q hq).1, (hβ q hq).2.trans (β_gen_bounds (hQ q hq).1.two_le).2⟩)
              ⟨hb2_1, hb8_1, hb32_1, hb128_1, hb512_1⟩ hb2_q hb8_q hb32_q hb128_q hb512_q
            have h0 : 1 + (0 : ℚ) / (1000000 * (z : ℚ)) = 1 := by ring
            have hchain1 : b2 ≤ 1 + (a1 : ℚ) / (1000000 * (z : ℚ)) := by
              have : (1 : ℚ) * b2 ≤ 1 + (a1 : ℚ) / (1000000 * (z : ℚ)) := by simpa [h0] using hb2_m
              linarith
            have hchain2 : b2 * b8 ≤ 1 + (a2 : ℚ) / (1000000 * (z : ℚ)) :=
              (mul_le_mul_of_nonneg_right hchain1 (by linarith)).trans hb8_m
            have hchain3 : b2 * b8 * b32 ≤ 1 + (a3 : ℚ) / (1000000 * (z : ℚ)) :=
              (mul_le_mul_of_nonneg_right hchain2 (by linarith)).trans hb32_m
            have hchain4 : b2 * b8 * b32 * b128 ≤ 1 + (a4 : ℚ) / (1000000 * (z : ℚ)) :=
              (mul_le_mul_of_nonneg_right hchain3 (by linarith)).trans hb128_m
            have hchain5 : b2 * b8 * b32 * b128 * b512 ≤ 1 + (a5 : ℚ) / (1000000 * (z : ℚ)) :=
              (mul_le_mul_of_nonneg_right hchain4 (by linarith)).trans hb512_m
            set tt := ceilDiv (8 * 1000000 * z) (6144 * z - 8)
            have htt : 1 + 8 / (6144 * (z : ℚ) - 8) ≤ 1 + (tt : ℚ) / (1000000 * (z : ℚ)) := by
              have hzq : (25000 : ℚ) ≤ z := by exact_mod_cast hz
              have hden_pos : (0 : ℚ) < 6144 * (z : ℚ) - 8 := by linarith
              have hcd := ceilDiv_spec (a := 8 * 1000000 * z) (b := 6144 * z - 8) (by omega)
              have hsub : ((6144 * z - 8 : ℕ) : ℚ) = 6144 * (z : ℚ) - 8 := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              rw [hsub] at hcd
              have hcd' : (8000000 : ℚ) * (z : ℚ) / (6144 * (z : ℚ) - 8) ≤ (tt : ℚ) := by
                simpa [Nat.cast_mul] using hcd
              have hfrac : 8 / (6144 * (z : ℚ) - 8) ≤ (tt : ℚ) / (1000000 * (z : ℚ)) := by
                rw [div_le_div_iff₀ hden_pos (by positivity)]
                rw [div_le_iff₀ hden_pos] at hcd'
                linarith
              linarith
            have hfin := mul_le_mul hchain5 htt (by
              have hzq : (25000 : ℚ) ≤ z := by exact_mod_cast hz
              have : (0 : ℚ) < 6144 * (z : ℚ) - 8 := by linarith
              positivity) (by positivity)
            exact hpeel.trans (hfin.trans (mulTermNat_sound (by omega)))

lemma fiber_of_excSpec {e : ExcSpec} (he : e ∈ allExcSpecs)
    (hz : 25000 ≤ e.z) (hz3 : e.z % 3 = 1)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * e.z)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (e.cap : ℚ) / (1000000 * (e.z : ℚ)) := by
  have hchk := List.all_eq_true.mp allExcSpecs_ok e he
  unfold checkExcSpec at hchk
  cases hv : evalFiberNat e.z e.w2 e.c2 e.w8 e.c8 e.w32 e.c32 e.w128 e.c128 e.w512 e.c512 with
  | none => simp [hv] at hchk
  | some v =>
    rw [hv] at hchk
    simp only [decide_eq_true_eq] at hchk
    have h1 := evalFiberNat_sound hz hz3 Q hQ β hβ hv
    have h2 : (v : ℚ) / (1000000 * (e.z : ℚ)) ≤ (e.cap : ℚ) / (1000000 * (e.z : ℚ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk) (by positivity)
    linarith

-- Uniform mod-105 & kill-case Nat fiber evaluator (using lower bound Umin <= u)
def fiberModStep (Umin r k aCap : ℕ) (kill : Bool) (acc : ℕ) : ℕ :=
  if kill then acc
  else
    let qr := (k * r + 104) % 105
    if !isV105 qr then acc
    else
      let an := min (α0Nat qr) aCap
      let tk := ceilDiv ((1000000 + an) * Umin) (k * Umin - 2)
      mulTermNat Umin acc tk

def fiberMod105Nat (Umin r a2Cap : ℕ) (kill2 kill8 : Bool) : ℕ :=
  let a1 := fiberModStep Umin r 2 a2Cap kill2 0
  let a2 := fiberModStep Umin r 8 1000000 kill8 a1
  let a3 := fiberModStep Umin r 32 1000000 false a2
  let a4 := fiberModStep Umin r 128 1000000 false a3
  let a5 := fiberModStep Umin r 512 1000000 false a4
  let tt := ceilDiv (8 * 1000000 * Umin) (6144 * Umin - 8)
  mulTermNat Umin a5 tt

lemma checkFiberMod105_ok :
    ((List.range 105).all fun r =>
      if r % 3 == 1 && r % 5 != 0 && r % 7 != 0 then
        fiberMod105Nat 25000 r 1000000 false false <= 1251170 &&
        (if r == 31 || r == 61 || r == 16 then
           fiberMod105Nat 25000 r 1000000 true false <= 1084000 &&
           fiberMod105Nat 25000 r 1000000 false true <= 1084000 &&
           fiberMod105Nat 25000 r 250000 false false <= 1084000 &&
           fiberMod105Nat 25000 r 625000 false false <= 1084000
         else
           fiberMod105Nat 25000 r 1000000 false false <= 1084000)
      else true) = true := by decide

lemma checkFiberMod105_10M_ok :
    (fiberMod105Nat 10000000 31 1000000 false false <= 1251114 &&
     fiberMod105Nat 10000000 61 1000000 false false <= 1207354 &&
     fiberMod105Nat 10000000 16 1000000 false false <= 1207354) = true := by decide

lemma mulTermNat_sound_ge {Umin u a b : ℕ} (hU : 0 < Umin) (hUu : Umin ≤ u) :
    (1 + (a : ℚ) / (1000000 * (u : ℚ))) * (1 + (b : ℚ) / (1000000 * (u : ℚ))) ≤
      1 + (mulTermNat Umin a b : ℚ) / (1000000 * (u : ℚ)) := by
  have hu : 0 < u := lt_of_lt_of_le hU hUu
  have h1 := mulTermNat_sound (z := u) (a := a) (b := b) hu
  have hmon : ceilDiv (a * b) (1000000 * u) ≤ ceilDiv (a * b) (1000000 * Umin) := by
    set x := a * b
    unfold ceilDiv
    by_cases hx : x = 0
    · rw [hx, zero_add, zero_add]
      rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    · have hd1 : 1000000 * Umin ≤ 1000000 * u := Nat.mul_le_mul_left _ hUu
      have hpos : 0 < 1000000 * Umin := by omega
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
      set q := (x + 1000000 * Umin - 1) / (1000000 * Umin)
      have hlt : x - 1 < q * (1000000 * Umin) := by
        have hdm : (1000000 * Umin) * q + (x + 1000000 * Umin - 1) % (1000000 * Umin) =
            x + 1000000 * Umin - 1 := Nat.div_add_mod (x + 1000000 * Umin - 1) (1000000 * Umin)
        have hml := Nat.mod_lt (x + 1000000 * Umin - 1) hpos
        have hmc : q * (1000000 * Umin) = (1000000 * Umin) * q := Nat.mul_comm _ _
        omega
      have hlt2 : x + 1000000 * u - 1 < (1000000 * u) * (q + 1) := by
        have hmul : q * (1000000 * Umin) ≤ q * (1000000 * u) := Nat.mul_le_mul_left _ hd1
        have hadd : (1000000 * u) * (q + 1) = q * (1000000 * u) + 1000000 * u := by ring
        omega
      have hdiv := Nat.div_lt_of_lt_mul hlt2
      omega
  have hle : mulTermNat u a b ≤ mulTermNat Umin a b := by
    unfold mulTermNat; omega
  have hq : (mulTermNat u a b : ℚ) / (1000000 * (u : ℚ)) ≤
      (mulTermNat Umin a b : ℚ) / (1000000 * (u : ℚ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  linarith

lemma fiberModStep_sound {Umin u k aCap acc : ℕ} {kill : Bool}
    (hU : 25000 ≤ Umin) (hUu : Umin ≤ u) (hk : 2 ≤ k)
    (Q : Finset ℕ) (hQp : ∀ q ∈ Q, q.Prime ∧ isV105 q = true)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, β q ≤ β_gen q)
    (hkill : kill = true → k * u - 1 ∉ Q)
    (hcap : k * u - 1 ∈ Q → αN 5 (k * u - 1) ≤ (aCap : ℚ) / 1000000) :
    ∃ bk : ℚ, 1 ≤ bk ∧ (k * u - 1 ∈ Q → β (k * u - 1) ≤ bk) ∧
      (1 + (acc : ℚ) / (1000000 * (u : ℚ))) * bk ≤
        1 + (fiberModStep Umin (u % 105) k aCap kill acc : ℚ) / (1000000 * (u : ℚ)) := by
  unfold fiberModStep
  dsimp only
  by_cases hkl : kill = true
  · rw [if_pos hkl]
    exact ⟨1, le_rfl, fun hm => absurd hm (hkill hkl), by linarith⟩
  · have hklf : kill = false := by cases kill <;> simp_all
    rw [if_neg hkl]
    have hmod : (k * (u % 105) + 104) % 105 = (k * u - 1) % 105 :=
      (mod105_mul_sub_one k u (by omega) (by omega)).symm
    by_cases hv : isV105 (k * u - 1) = true
    · have hvr : isV105 ((k * (u % 105) + 104) % 105) = true := by
        rw [hmod, isV105_mod]; exact hv
      have hnot : (!isV105 ((k * (u % 105) + 104) % 105)) = false := by simp [hvr]
      rw [if_neg (by simp [hnot])]
      set an := min (α0Nat ((k * (u % 105) + 104) % 105)) aCap
      set tk := ceilDiv ((1000000 + an) * Umin) (k * Umin - 2)
      refine ⟨1 + (tk : ℚ) / (1000000 * (u : ℚ)), le_add_of_nonneg_right (by positivity), fun hmem => ?_,
        mulTermNat_sound_ge (by omega) hUu⟩
      have hβq := hβ _ hmem
      unfold β_gen at hβq
      rw [if_pos hv] at hβq
      have hα_le : αN 5 (k * u - 1) ≤ (an : ℚ) / 1000000 := by
        have h1 : αN 5 (k * u - 1) ≤ (α0Nat ((k * (u % 105) + 104) % 105) : ℚ) / 1000000 := by
          rw [hmod, α0Nat_mod]; exact αN_le_α0 5 (k * u - 1) hv
        have h2 := hcap hmem
        unfold an
        by_cases hle : α0Nat ((k * (u % 105) + 104) % 105) ≤ aCap
        · rwa [min_eq_left hle]
        · rwa [min_eq_right (le_of_not_ge hle)]
      have hUpos : 0 < k * Umin - 2 := by
        have : 2 * 25000 ≤ k * Umin := Nat.mul_le_mul hk hU
        omega
      have hcd := ceilDiv_spec (a := (1000000 + an) * Umin) (b := k * Umin - 2) hUpos
      have hUq : (25000 : ℚ) ≤ Umin := by exact_mod_cast hU
      have hUuq : (Umin : ℚ) ≤ u := by exact_mod_cast hUu
      have huq_pos : (0 : ℚ) < u := by linarith
      have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
      have hdenU : ((k * Umin - 2 : ℕ) : ℚ) = (k : ℚ) * (Umin : ℚ) - 2 := by
        have : 2 ≤ k * Umin := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      have hdenu : ((k * u - 1 : ℕ) : ℚ) - 1 = (k : ℚ) * (u : ℚ) - 2 := by
        have : 1 ≤ k * u := Nat.mul_le_mul (by omega : 1 ≤ k) (by omega : 1 ≤ u)
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hdenU] at hcd
      have hcd' : (1000000 + (an : ℚ)) * (Umin : ℚ) / ((k : ℚ) * (Umin : ℚ) - 2) ≤ (tk : ℚ) := by
        simpa [Nat.cast_mul, Nat.cast_add] using hcd
      have hmon_frac : (u : ℚ) / ((k : ℚ) * (u : ℚ) - 2) ≤ (Umin : ℚ) / ((k : ℚ) * (Umin : ℚ) - 2) := by
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      have hstep1 : (1 + αN 5 (k * u - 1)) / ((k : ℚ) * (u : ℚ) - 2) ≤
          (tk : ℚ) / (1000000 * (u : ℚ)) := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        have h1' : (1 + αN 5 (k * u - 1)) * 1000000 ≤ 1000000 + (an : ℚ) := by linarith
        have h2' : (1000000 + (an : ℚ)) * (u : ℚ) ≤ (tk : ℚ) * ((k : ℚ) * (u : ℚ) - 2) := by
          have : (1000000 + (an : ℚ)) * ((u : ℚ) / ((k : ℚ) * (u : ℚ) - 2)) ≤
              (1000000 + (an : ℚ)) * ((Umin : ℚ) / ((k : ℚ) * (Umin : ℚ) - 2)) :=
            mul_le_mul_of_nonneg_left hmon_frac (by positivity)
          have h3' : (1000000 + (an : ℚ)) * ((Umin : ℚ) / ((k : ℚ) * (Umin : ℚ) - 2)) ≤ (tk : ℚ) := by
            rwa [← mul_div_assoc]
          have h4' : (1000000 + (an : ℚ)) * (u : ℚ) / ((k : ℚ) * (u : ℚ) - 2) ≤ (tk : ℚ) := by
            rw [mul_div_assoc]; exact this.trans h3'
          rwa [div_le_iff₀ (by nlinarith)] at h4'
        nlinarith
      rw [hdenu] at hβq
      linarith
    · have hvr : isV105 ((k * (u % 105) + 104) % 105) = false := by
        rw [hmod, isV105_mod]; cases h : isV105 (k * u - 1) <;> simp_all
      rw [if_pos (by simp [hvr])]
      exact ⟨1, le_rfl, fun hmem => absurd (hQp _ hmem).2 hv, by linarith⟩

lemma fiberMod105Nat_sound {Umin u a2Cap : ℕ} {kill2 kill8 : Bool}
    (hU : 25000 ≤ Umin) (hUu : Umin ≤ u) (hu3 : u % 3 = 1)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q)
    (hk2 : kill2 = true → 2 * u - 1 ∉ Q)
    (hk8 : kill8 = true → 8 * u - 1 ∉ Q)
    (hcap2 : 2 * u - 1 ∈ Q → αN 5 (2 * u - 1) ≤ (a2Cap : ℚ) / 1000000) :
    ∏ q ∈ Q, β q ≤ 1 + (fiberMod105Nat Umin (u % 105) a2Cap kill2 kill8 : ℚ) / (1000000 * (u : ℚ)) := by
  have hQp : ∀ q ∈ Q, q.Prime ∧ isV105 q = true := fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩
  have hβg : ∀ q ∈ Q, β q ≤ β_gen q := fun q hq => (hβ q hq).2
  have hcap1 : ∀ k, k * u - 1 ∈ Q → αN 5 (k * u - 1) ≤ (1000000 : ℚ) / 1000000 := fun k hm => by
    have := αN_le_one 5 (k * u - 1) (hQp _ hm).2; linarith
  set a1 := fiberModStep Umin (u % 105) 2 a2Cap kill2 0
  set a2 := fiberModStep Umin (u % 105) 8 1000000 kill8 a1
  set a3 := fiberModStep Umin (u % 105) 32 1000000 false a2
  set a4 := fiberModStep Umin (u % 105) 128 1000000 false a3
  set a5 := fiberModStep Umin (u % 105) 512 1000000 false a4
  obtain ⟨b2, hb2_1, hb2_q, hb2_m⟩ := fiberModStep_sound (acc := 0) (kill := kill2) hU hUu (by decide) Q hQp β hβg hk2 hcap2
  obtain ⟨b8, hb8_1, hb8_q, hb8_m⟩ := fiberModStep_sound (acc := a1) (kill := kill8) hU hUu (by decide) Q hQp β hβg hk8 (hcap1 8)
  obtain ⟨b32, hb32_1, hb32_q, hb32_m⟩ := fiberModStep_sound (acc := a2) (kill := false) hU hUu (by decide) Q hQp β hβg (fun h => by cases h) (hcap1 32)
  obtain ⟨b128, hb128_1, hb128_q, hb128_m⟩ := fiberModStep_sound (acc := a3) (kill := false) hU hUu (by decide) Q hQp β hβg (fun h => by cases h) (hcap1 128)
  obtain ⟨b512, hb512_1, hb512_q, hb512_m⟩ := fiberModStep_sound (acc := a4) (kill := false) hU hUu (by decide) Q hQp β hβg (fun h => by cases h) (hcap1 512)
  have hpeel := fiber_peel5 (le_trans hU hUu) hu3 Q
    (fun q hq => ⟨by have := mod3_of_isV105 (hQ q hq).2.1; omega, (hQ q hq).2.2⟩)
    β (fun q hq => ⟨(hβ q hq).1, (hβ q hq).2.trans (β_gen_bounds (hQ q hq).1.two_le).2⟩)
    ⟨hb2_1, hb8_1, hb32_1, hb128_1, hb512_1⟩ hb2_q hb8_q hb32_q hb128_q hb512_q
  have h0 : 1 + ((0 : ℕ) : ℚ) / (1000000 * (u : ℚ)) = 1 := by simp
  have hc1 : b2 ≤ 1 + (a1 : ℚ) / (1000000 * (u : ℚ)) := by
    have : (1 : ℚ) * b2 ≤ 1 + (a1 : ℚ) / (1000000 * (u : ℚ)) := by simpa [h0] using hb2_m
    linarith
  have hc2 : b2 * b8 ≤ 1 + (a2 : ℚ) / (1000000 * (u : ℚ)) :=
    (mul_le_mul_of_nonneg_right hc1 (by linarith)).trans hb8_m
  have hc3 : b2 * b8 * b32 ≤ 1 + (a3 : ℚ) / (1000000 * (u : ℚ)) :=
    (mul_le_mul_of_nonneg_right hc2 (by linarith)).trans hb32_m
  have hc4 : b2 * b8 * b32 * b128 ≤ 1 + (a4 : ℚ) / (1000000 * (u : ℚ)) :=
    (mul_le_mul_of_nonneg_right hc3 (by linarith)).trans hb128_m
  have hc5 : b2 * b8 * b32 * b128 * b512 ≤ 1 + (a5 : ℚ) / (1000000 * (u : ℚ)) :=
    (mul_le_mul_of_nonneg_right hc4 (by linarith)).trans hb512_m
  set tt := ceilDiv (8 * 1000000 * Umin) (6144 * Umin - 8)
  have htt : 1 + 8 / (6144 * (u : ℚ) - 8) ≤ 1 + (tt : ℚ) / (1000000 * (u : ℚ)) := by
    have hUq : (25000 : ℚ) ≤ Umin := by exact_mod_cast hU
    have hUuq : (Umin : ℚ) ≤ u := by exact_mod_cast hUu
    have huq_pos : (0 : ℚ) < u := by linarith
    have hcd := ceilDiv_spec (a := 8 * 1000000 * Umin) (b := 6144 * Umin - 8) (by omega)
    have hsub : ((6144 * Umin - 8 : ℕ) : ℚ) = 6144 * (Umin : ℚ) - 8 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub] at hcd
    have hcd' : (8000000 : ℚ) * (Umin : ℚ) / (6144 * (Umin : ℚ) - 8) ≤ (tt : ℚ) := by
      simpa [Nat.cast_mul] using hcd
    have hmon : (u : ℚ) / (6144 * (u : ℚ) - 8) ≤ (Umin : ℚ) / (6144 * (Umin : ℚ) - 8) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hfrac : 8 / (6144 * (u : ℚ) - 8) ≤ (tt : ℚ) / (1000000 * (u : ℚ)) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have h1 : (8000000 : ℚ) * ((u : ℚ) / (6144 * (u : ℚ) - 8)) ≤ (tt : ℚ) :=
        (mul_le_mul_of_nonneg_left hmon (by norm_num)).trans (by rwa [← mul_div_assoc])
      have h2 : (8000000 : ℚ) * (u : ℚ) / (6144 * (u : ℚ) - 8) ≤ (tt : ℚ) := by
        rwa [mul_div_assoc]
      rw [div_le_iff₀ (by linarith)] at h2
      linarith
    linarith
  have hfin := mul_le_mul hc5 htt (by
    have hUq : (25000 : ℚ) ≤ Umin := by exact_mod_cast hU
    have hUuq : (Umin : ℚ) ≤ u := by exact_mod_cast hUu
    have : (0 : ℚ) < 6144 * (u : ℚ) - 8 := by linarith
    positivity) (by positivity)
  exact hpeel.trans (hfin.trans (mulTermNat_sound_ge (by omega) hUu))

lemma fiber_mod105_all {u : ℕ} (hu : 25000 ≤ u) (hu3 : u % 3 = 1) (hu5 : u % 5 ≠ 0) (hu7 : u % 7 ≠ 0)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (1251170 : ℚ) / (1000000 * (u : ℚ)) := by
  have h1 := fiberMod105Nat_sound (Umin := 25000) (a2Cap := 1000000) (kill2 := false) (kill8 := false)
    le_rfl hu hu3 Q hQ β hβ (by simp) (by simp) (fun hm => by have := αN_le_one 5 _ (hQ _ hm).2.1; linarith)
  have hchk := List.all_eq_true.mp checkFiberMod105_ok (u % 105) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hcond : (u % 105 % 3 == 1 && u % 105 % 5 != 0 && u % 105 % 7 != 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; omega
  rw [if_pos hcond, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hq : (fiberMod105Nat 25000 (u % 105) 1000000 false false : ℚ) / (1000000 * (u : ℚ)) ≤
      (1251170 : ℚ) / (1000000 * (u : ℚ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk.1) (by positivity)
  linarith

lemma fiber_mod105_other {u : ℕ} (hu : 25000 ≤ u) (hu3 : u % 3 = 1) (hu5 : u % 5 ≠ 0) (hu7 : u % 7 ≠ 0)
    (hn31 : u % 105 ≠ 31) (hn61 : u % 105 ≠ 61) (hn16 : u % 105 ≠ 16)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (1084000 : ℚ) / (1000000 * (u : ℚ)) := by
  have h1 := fiberMod105Nat_sound (Umin := 25000) (a2Cap := 1000000) (kill2 := false) (kill8 := false)
    le_rfl hu hu3 Q hQ β hβ (by simp) (by simp) (fun hm => by have := αN_le_one 5 _ (hQ _ hm).2.1; linarith)
  have hchk := List.all_eq_true.mp checkFiberMod105_ok (u % 105) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hcond : (u % 105 % 3 == 1 && u % 105 % 5 != 0 && u % 105 % 7 != 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; omega
  have hbad : (u % 105 == 31 || u % 105 == 61 || u % 105 == 16) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨⟨hn31, hn61⟩, hn16⟩
  rw [if_pos hcond, hbad, Bool.and_eq_true] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  have hq : (fiberMod105Nat 25000 (u % 105) 1000000 false false : ℚ) / (1000000 * (u : ℚ)) ≤
      (1084000 : ℚ) / (1000000 * (u : ℚ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) (by positivity)
  linarith

lemma fiber_mod105_31_10M {u : ℕ} (hu : 10000000 ≤ u) (hr : u % 105 = 31)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (1251114 : ℚ) / (1000000 * (u : ℚ)) := by
  have h1 := fiberMod105Nat_sound (Umin := 10000000) (a2Cap := 1000000) (kill2 := false) (kill8 := false)
    (by decide) hu (by omega) Q hQ β hβ (by simp) (by simp)
    (fun hm => by have := αN_le_one 5 _ (hQ _ hm).2.1; linarith)
  rw [hr] at h1
  have hchk := checkFiberMod105_10M_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hq : (fiberMod105Nat 10000000 31 1000000 false false : ℚ) / (1000000 * (u : ℚ)) ≤
      (1251114 : ℚ) / (1000000 * (u : ℚ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk.1.1) (by positivity)
  linarith

lemma fiber_mod105_61_16_10M {u : ℕ} (hu : 10000000 ≤ u) (hr : u % 105 = 61 ∨ u % 105 = 16)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (1207354 : ℚ) / (1000000 * (u : ℚ)) := by
  have h1 := fiberMod105Nat_sound (Umin := 10000000) (a2Cap := 1000000) (kill2 := false) (kill8 := false)
    (by decide) hu (by omega) Q hQ β hβ (by simp) (by simp)
    (fun hm => by have := αN_le_one 5 _ (hQ _ hm).2.1; linarith)
  have hchk := checkFiberMod105_10M_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hr with hr | hr
  · rw [hr] at h1
    have hq : (fiberMod105Nat 10000000 61 1000000 false false : ℚ) / (1000000 * (u : ℚ)) ≤
        (1207354 : ℚ) / (1000000 * (u : ℚ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.1.2) (by positivity)
    linarith
  · rw [hr] at h1
    have hq : (fiberMod105Nat 10000000 16 1000000 false false : ℚ) / (1000000 * (u : ℚ)) ≤
        (1207354 : ℚ) / (1000000 * (u : ℚ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) (by positivity)
    linarith

lemma fiber_killed {u : ℕ} (hu : 25000 ≤ u) (hr : u % 105 = 31 ∨ u % 105 = 61 ∨ u % 105 = 16)
    (hkill : ¬ (2 * u - 1).Prime ∨ ¬ (8 * u - 1).Prime ∨ ¬ (4 * u - 3).Prime ∨ ¬ (8 * u - 7).Prime)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (1084000 : ℚ) / (1000000 * (u : ℚ)) := by
  have hu3 : u % 3 = 1 := by omega
  have hchk := List.all_eq_true.mp checkFiberMod105_ok (u % 105) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hcond : (u % 105 % 3 == 1 && u % 105 % 5 != 0 && u % 105 % 7 != 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; omega
  have hbad : (u % 105 == 31 || u % 105 == 61 || u % 105 == 16) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]; tauto
  rw [if_pos hcond, hbad] at hchk
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hkill with hnp2 | hnp8 | hnp43 | hnp87
  · have h1 := fiberMod105Nat_sound (Umin := 25000) (a2Cap := 1000000) (kill2 := true) (kill8 := false)
      le_rfl hu hu3 Q hQ β hβ (fun _ hm => hnp2 (hQ _ hm).1) (by simp)
      (fun hm => absurd (hQ _ hm).1 hnp2)
    have hq : (fiberMod105Nat 25000 (u % 105) 1000000 true false : ℚ) / (1000000 * (u : ℚ)) ≤
        (1084000 : ℚ) / (1000000 * (u : ℚ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2.1.1.1) (by positivity)
    linarith
  · have h1 := fiberMod105Nat_sound (Umin := 25000) (a2Cap := 1000000) (kill2 := false) (kill8 := true)
      le_rfl hu hu3 Q hQ β hβ (by simp) (fun _ hm => hnp8 (hQ _ hm).1)
      (fun hm => by have := αN_le_one 5 _ (hQ _ hm).2.1; linarith)
    have hq : (fiberMod105Nat 25000 (u % 105) 1000000 false true : ℚ) / (1000000 * (u : ℚ)) ≤
        (1084000 : ℚ) / (1000000 * (u : ℚ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2.1.1.2) (by positivity)
    linarith
  · have h1 := fiberMod105Nat_sound (Umin := 25000) (a2Cap := 250000) (kill2 := false) (kill8 := false)
      le_rfl hu hu3 Q hQ β hβ (by simp) (by simp) (fun hm => by
        have heq : 2 * (2 * u - 1) - 1 = 4 * u - 3 := by omega
        have hq := αN5_le_quarter_of_not_prime (hQ _ hm).2.1 (by rwa [heq])
        linarith)
    have hq : (fiberMod105Nat 25000 (u % 105) 250000 false false : ℚ) / (1000000 * (u : ℚ)) ≤
        (1084000 : ℚ) / (1000000 * (u : ℚ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2.1.2) (by positivity)
    linarith
  · have h1 := fiberMod105Nat_sound (Umin := 25000) (a2Cap := 625000) (kill2 := false) (kill8 := false)
      le_rfl hu hu3 Q hQ β hβ (by simp) (by simp) (fun hm => by
        have hq := αN5_le_five_eighths_of_not_prime (by omega) (hQ _ hm).2.1 hnp87
        linarith)
    have hq : (fiberMod105Nat 25000 (u % 105) 625000 false false : ℚ) / (1000000 * (u : ℚ)) ≤
        (1084000 : ℚ) / (1000000 * (u : ℚ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2.2) (by positivity)
    linarith

lemma fiber_mod3_eq2 {u : ℕ} (hu : 25000 ≤ u) (hu3 : u % 3 = 2)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) :
    ∏ q ∈ Q, β q ≤ 1 + (670000 : ℚ) / (1000000 * (u : ℚ)) := by
  have h1 : ∏ q ∈ Q, β q ≤ ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_le_prod (fun q hq => (hβ q hq).1) (fun q hq => (hβ q hq).2)
  have h2 := fiber3 (by omega) (by omega) Q hQ
  rw [if_neg (by omega)] at h2
  have huq : (25000 : ℚ) ≤ u := by exact_mod_cast hu
  have h3 : 2 / (3 * (u : ℚ) - 2) ≤ (670000 : ℚ) / (1000000 * (u : ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  linarith

-- General fiberwise leaf product theorem
theorem nleaf_gen (β : ℕ → ℚ) (f : ℕ → ℚ) (D : ℚ) (hD1 : D < 1)
    (L : Finset ℕ) (hβ0 : ∀ q ∈ L, 0 ≤ β q)
    (hfib : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2),
      0 ≤ f u ∧ ∏ q ∈ L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = u), β q ≤ 1 + f u)
    (hsum : ∑ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), f u ≤ D) :
    ∏ q ∈ L, β q ≤ 1 / (1 - D) := by
  set φ : ℕ → ℕ := fun q => (q + 1) / 2 ^ (q + 1).factorization 2
  set U := L.image φ
  have hfw := Finset.prod_fiberwise_of_maps_to (s := L) (t := U) (g := φ)
    (fun q hq => Finset.mem_image_of_mem φ hq) β
  rw [← hfw]
  have hle : ∏ u ∈ U, ∏ q ∈ L.filter (fun q => φ q = u), β q ≤ ∏ u ∈ U, (1 + f u) :=
    Finset.prod_le_prod
      (fun u _ => Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun u hu => (hfib u hu).2)
  have hinv := prod_one_add_le_inv_one_sub U f (fun u hu => (hfib u hu).1) (lt_of_le_of_lt hsum hD1)
  have hmon : 1 / (1 - ∑ u ∈ U, f u) ≤ 1 / (1 - D) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  exact hle.trans (hinv.trans hmon)

-- =========================================================================
-- SECTION 4: m >= 64, fixed-tree parent lower bounds, gap19, and masterU_64
-- =========================================================================

theorem m_ge_64 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hN2 : 2 ∉ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (h16 : 16 ∣ m)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P) : 64 ≤ m := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hdvd : 2 ^ 51 ∣ ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ), (p + 1) := by
    decide
  have h51 := two_pow_le hP hK hN2 E hA hdvd
  obtain ⟨t, rfl⟩ := h16
  omega

theorem T223_20699 {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1) (hsq : ¬ 223 * 223 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 223 ∨ r = 607 ∨ 20699 ≤ r)
    (h1783 : p ≠ 1783) :
    9231753 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 15 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 15 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    by_cases he14 : e < 14
    · exact T223_13947_m1 hp he14 (by omega) h1783
    · have : e = 14 := by omega
      subst this
      obtain rfl : p = 7307263 := by norm_num at hj; omega
      exact absurd hp (not_prime_of_mul (a := 17) (b := 429839) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 223 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · by_cases hk1 : k = 1
      · subst hk1
        have hj' : p + 1 = 2 * 223 * 607 * 2 ^ e := by rw [hj]; ring
        have hlt2 : 2 ^ e < 2 ^ 6 := by generalize 2 ^ e = t at hj'; norm_num; omega
        have he : e < 6 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
        obtain rfl : p = 2 * 223 * 607 * 2 ^ e - 1 := by omega
        clear hj hj' hd hsq hgap hlt hp2 hmo he0 hlt2 hrp hrk hk
        interval_cases e
        · exact absurd hp (not_prime_of_mul (a := 11) (b := 24611) (by decide) (by decide) (by decide))
        · exact absurd hp (not_prime_of_mul (a := 3) (b := 180481) (by decide) (by decide) (by decide))
        · exact absurd hp (not_prime_of_mul (a := 13) (b := 83299) (by decide) (by decide) (by decide))
        · exact absurd hp (not_prime_of_mul (a := 3) (b := 721925) (by decide) (by decide) (by decide))
        · exact absurd hp (not_prime_of_mul (a := 7) (b := 618793) (by decide) (by decide) (by decide))
        · exact absurd hp (not_prime_of_mul (a := 3) (b := 2887701) (by decide) (by decide) (by decide))
      · have hko : Odd k := (Nat.odd_mul.mp hmo).2
        obtain ⟨r', k', hr', hr'2, rfl, hk'⟩ := odd_prime_factor hko hk1
        have hr'p : r' ∣ p + 1 := ⟨2 * 223 * 607 * 2 ^ e * k', by rw [hj]; ring⟩
        have hr'le : r' ≤ 2 ^ e * (r' * k') :=
          le_trans (Nat.le_mul_of_pos_right r' hk') (Nat.le_mul_of_pos_left _ he0)
        have hge607 : 607 ≤ r' := by
          rcases hgap r' hr' hr'2 hr'p with rfl | h' | h'
          · exact absurd ⟨2 * 607 * 2 ^ e * k', by rw [hj]; ring⟩ hsq
          · omega
          · omega
        have hj' : p + 1 = 2 * 223 * 607 * (2 ^ e * (r' * k')) := by rw [hj]; ring
        have hmul : 2 * 223 * 607 * 607 ≤ p + 1 := by
          rw [hj']; exact Nat.mul_le_mul_left _ (le_trans hge607 hr'le)
        exact hlt (by linarith)
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

theorem T607_20699 {p : ℕ} (hp : p.Prime) (hd : 607 ∣ p + 1) (hsq : ¬ 607 * 607 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 607 ∨ 20699 ≤ r)
    (h1213 : p ≠ 1213) (h19423 : p ≠ 19423) :
    25128585 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 15 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 15 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    by_cases he14 : e < 14
    · have hbase := T607_13947 hp hd hsq (fun r hr hr2 hrd => by
        rcases hgap r hr hr2 hrd with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)) h1213 h19423
      have : 2 ^ e ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 * 607 * 2 ^ e ≤ 2 * 607 * 2 ^ 13 := Nat.mul_le_mul_left _ this
      norm_num at this; omega
    · have : e = 14 := by omega
      subst this
      obtain rfl : p = 19890175 := by norm_num at hj; omega
      exact absurd hp (not_prime_of_mul (a := 5) (b := 3978035) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 607 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

theorem T63463_25000 {p : ℕ} (hp : p.Prime) (hd : 63463 ∣ p + 1) (hsq : ¬ 63463 * 63463 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 63463 ∨ 25000 ≤ r) :
    3173149999 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 15 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 15 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    by_cases he14 : e < 14
    · have hbase := T63463_13947 hp hd hsq (fun r hr hr2 hrd => by
        rcases hgap r hr hr2 hrd with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
      have : 2 ^ e ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 * 63463 * 2 ^ e ≤ 2 * 63463 * 2 ^ 13 := Nat.mul_le_mul_left _ this
      norm_num at this; omega
    · have : e = 14 := by omega
      subst this
      obtain rfl : p = 2079555583 := by norm_num at hj; omega
      exact absurd hp (not_prime_of_mul (a := 7) (b := 297079369) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 63463 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

theorem T131071_sharp {p : ℕ} (hp : p.Prime) (hd : 131071 ∣ p + 1) (hsq : ¬ 131071 * 131071 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 131071 ∨ 25000 ≤ r) :
    p = 4194271 ∨ 67108351 ≤ p := by
  by_cases h419 : p = 4194271
  · exact Or.inl h419
  · right
    by_contra hlt
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
    obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
    have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    by_cases hm1 : m = 1
    · subst hm1; rw [mul_one] at hj
      have hlt2 : 2 ^ e < 2 ^ 8 := by generalize 2 ^ e = t at hj; norm_num; omega
      have he : e < 8 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
      obtain rfl : p = 2 * 131071 * 2 ^ e - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
      interval_cases e
      · exact absurd hp (not_prime_of_mul (a := 11) (b := 23831) (by decide) (by decide) (by decide))
      · exact absurd hp (not_prime_of_mul (a := 3) (b := 174761) (by decide) (by decide) (by decide))
      · exact absurd hp (not_prime_of_mul (a := 13) (b := 80659) (by decide) (by decide) (by decide))
      · exact absurd hp (not_prime_of_mul (a := 3) (b := 699045) (by decide) (by decide) (by decide))
      · exact h419 (by decide)
      · exact absurd hp (not_prime_of_mul (a := 3) (b := 2796181) (by decide) (by decide) (by decide))
      · exact absurd hp (not_prime_of_mul (a := 71) (b := 236297) (by decide) (by decide) (by decide))
      · exact absurd hp (not_prime_of_mul (a := 3) (b := 11184725) (by decide) (by decide) (by decide))
    · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
      have hrp : r ∣ p + 1 := ⟨2 * 131071 * 2 ^ e * k, by rw [hj]; ring⟩
      have hrk : r ≤ 2 ^ e * (r * k) :=
        le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
      rcases hgap r hr hr2 hrp with rfl | h
      · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
      · generalize 2 ^ e * (r * k) = t at hj hrk; omega

theorem T1048573_25000 {p : ℕ} (hp : p.Prime) (hd : 1048573 ∣ p + 1) (hsq : ¬ 1048573 * 1048573 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 1048573 ∨ 25000 ≤ r) :
    2147477503 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 1048573 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 419429) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 1398097) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 1198369) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 5592389) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 6710867) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 22369557) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 13) (b := 10324411) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 89478229) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 107373875) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 357912917) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 1048573 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

def P19 : Finset ℕ :=
  {3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287, 1048573,
    70621, 141241, 282481, 282487, 564973, 1129951}

theorem gap19 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hsub : P19 ⊆ P) :
    ∀ q ∈ P, q ∉ P19 → 69078 ≤ q := by
  intro q hq hqA
  have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hsub)
  rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
  have e1 : ∏ p ∈ P19, (p + 1) =
      1224295185699084873337425876411598216133086368959253151259361994541629440 := by decide
  have e2 : ∏ p ∈ P19, p =
      612156454604208576360259821890026997384696118611709607887575926526220285 := by decide
  rw [e1, e2] at h
  omega

theorem T223_69078 {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1) (hsq : ¬ 223 * 223 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r = 223 ∨ r = 607 ∨ r = 35311 ∨ r = 63463 ∨ 69078 ≤ r)
    (h1783 : p ≠ 1783) :
    p = 17326207 ∨ 30808787 ≤ p := by
  by_cases h17 : p = 17326207
  · exact Or.inl h17
  · right
    by_contra hlt
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
    obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
    have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    by_cases hm1 : m = 1
    · subst hm1; rw [mul_one] at hj
      have hlt2 : 2 ^ e < 2 ^ 17 := by generalize 2 ^ e = t at hj; norm_num; omega
      have he : e < 17 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
      by_cases he14 : e < 14
      · exact T223_13947_m1 hp he14 (by omega) h1783
      · obtain rfl : p = 2 * 223 * 2 ^ e - 1 := by omega
        have helo : 14 ≤ e := by omega
        clear hj hd hsq hgap hlt hp2 hmo he0 hlt2 he14
        interval_cases e
        · exact absurd hp (not_prime_of_mul (a := 17) (b := 429839) (by decide) (by decide) (by decide))
        · exact absurd hp (not_prime_of_mul (a := 3) (b := 4871509) (by decide) (by decide) (by decide))
        · exact absurd hp (not_prime_of_mul (a := 5) (b := 5845811) (by decide) (by decide) (by decide))
    · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
      have hrp : r ∣ p + 1 := ⟨2 * 223 * 2 ^ e * k, by rw [hj]; ring⟩
      have hrk : r ≤ 2 ^ e * (r * k) :=
        le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
      rcases hgap r hr hr2 hrp with rfl | rfl | rfl | rfl | h
      · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
      · by_cases hk1 : k = 1
        · subst hk1
          have hj' : p + 1 = 2 * 223 * 607 * 2 ^ e := by rw [hj]; ring
          have hlt2 : 2 ^ e < 2 ^ 7 := by generalize 2 ^ e = t at hj'; norm_num; omega
          have he : e < 7 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
          obtain rfl : p = 2 * 223 * 607 * 2 ^ e - 1 := by omega
          clear hj hj' hd hsq hgap hlt hp2 hmo he0 hlt2 hrp hrk hk
          interval_cases e
          · exact absurd hp (not_prime_of_mul (a := 11) (b := 24611) (by decide) (by decide) (by decide))
          · exact absurd hp (not_prime_of_mul (a := 3) (b := 180481) (by decide) (by decide) (by decide))
          · exact absurd hp (not_prime_of_mul (a := 13) (b := 83299) (by decide) (by decide) (by decide))
          · exact absurd hp (not_prime_of_mul (a := 3) (b := 721925) (by decide) (by decide) (by decide))
          · exact absurd hp (not_prime_of_mul (a := 7) (b := 618793) (by decide) (by decide) (by decide))
          · exact absurd hp (not_prime_of_mul (a := 3) (b := 2887701) (by decide) (by decide) (by decide))
          · exact h17 (by decide)
        · have hko : Odd k := (Nat.odd_mul.mp hmo).2
          obtain ⟨r', k', hr', hr'2, rfl, hk'⟩ := odd_prime_factor hko hk1
          have hr'p : r' ∣ p + 1 := ⟨2 * 223 * 607 * 2 ^ e * k', by rw [hj]; ring⟩
          have hr'le : r' ≤ 2 ^ e * (r' * k') :=
            le_trans (Nat.le_mul_of_pos_right r' hk') (Nat.le_mul_of_pos_left _ he0)
          have hge607 : 607 ≤ r' := by
            rcases hgap r' hr' hr'2 hr'p with rfl | h' | h' | h' | h'
            · exact absurd ⟨2 * 607 * 2 ^ e * k', by rw [hj]; ring⟩ hsq
            · omega
            · omega
            · omega
            · omega
          have hj' : p + 1 = 2 * 223 * 607 * (2 ^ e * (r' * k')) := by rw [hj]; ring
          have hmul : 2 * 223 * 607 * 607 ≤ p + 1 := by
            rw [hj']; exact Nat.mul_le_mul_left _ (le_trans hge607 hr'le)
          exact hlt (by linarith)
      · by_cases hk1 : k = 1
        · subst hk1
          have hj' : p + 1 = 2 * 223 * 35311 * 2 ^ e := by rw [hj]; ring
          have hlt2 : 2 ^ e < 2 ^ 1 := by generalize 2 ^ e = t at hj'; norm_num; omega
          have he : e = 0 := by have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2; omega
          subst he
          obtain rfl : p = 15748705 := by norm_num at hj'; omega
          exact absurd hp (not_prime_of_mul (a := 5) (b := 3149741) (by decide) (by decide) (by decide))
        · have hko : Odd k := (Nat.odd_mul.mp hmo).2
          have hk3 : 3 ≤ k := by obtain ⟨j, rfl⟩ := hko; omega
          have hj' : p + 1 = 2 * 223 * 35311 * (2 ^ e * k) := by rw [hj]; ring
          have htk : 3 ≤ 2 ^ e * k := le_trans hk3 (Nat.le_mul_of_pos_left k he0)
          generalize 2 ^ e * k = t at hj' htk; omega
      · by_cases hk1 : k = 1
        · subst hk1
          have hj' : p + 1 = 2 * 223 * 63463 * 2 ^ e := by rw [hj]; ring
          have hlt2 : 2 ^ e < 2 ^ 1 := by generalize 2 ^ e = t at hj'; norm_num; omega
          have he : e = 0 := by have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2; omega
          subst he
          obtain rfl : p = 28304497 := by norm_num at hj'; omega
          exact absurd hp (not_prime_of_mul (a := 13) (b := 2177269) (by decide) (by decide) (by decide))
        · have hko : Odd k := (Nat.odd_mul.mp hmo).2
          have hk3 : 3 ≤ k := by obtain ⟨j, rfl⟩ := hko; omega
          have hj' : p + 1 = 2 * 223 * 63463 * (2 ^ e * k) := by rw [hj]; ring
          have htk : 3 ≤ 2 ^ e * k := le_trans hk3 (Nat.le_mul_of_pos_left k he0)
          generalize 2 ^ e * k = t at hj' htk; omega
      · generalize 2 ^ e * (r * k) = t at hj hrk; omega

theorem T607_69078 {p : ℕ} (hp : p.Prime) (hd : 607 ∣ p + 1) (hsq : ¬ 607 * 607 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 607 ∨ r = 35311 ∨ 63463 ≤ r)
    (h1213 : p ≠ 1213) (h19423 : p ≠ 19423) :
    77044081 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 16 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 16 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    by_cases he14 : e < 14
    · have hbase := T607_13947 hp hd hsq (fun r hr hr2 hrd => by
        rcases hgap r hr hr2 hrd with h | h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)) h1213 h19423
      have : 2 ^ e ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 * 607 * 2 ^ e ≤ 2 * 607 * 2 ^ 13 := Nat.mul_le_mul_left _ this
      norm_num at this; omega
    · obtain rfl : p = 2 * 607 * 2 ^ e - 1 := by omega
      have helo : 14 ≤ e := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hlt2 he14
      interval_cases e
      · exact absurd hp (not_prime_of_mul (a := 5) (b := 3978035) (by decide) (by decide) (by decide))
      · exact absurd hp (not_prime_of_mul (a := 3) (b := 13260117) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 607 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · by_cases hk1 : k = 1
      · subst hk1
        have hj' : p + 1 = 2 * 607 * 35311 * 2 ^ e := by rw [hj]; ring
        have hlt2 : 2 ^ e < 2 ^ 1 := by generalize 2 ^ e = t at hj'; norm_num; omega
        have he : e = 0 := by have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2; omega
        subst he
        obtain rfl : p = 42867553 := by norm_num at hj'; omega
        exact absurd hp (not_prime_of_mul (a := 19) (b := 2256187) (by decide) (by decide) (by decide))
      · have hko : Odd k := (Nat.odd_mul.mp hmo).2
        have hk3 : 3 ≤ k := by obtain ⟨j, rfl⟩ := hko; omega
        have hj' : p + 1 = 2 * 607 * 35311 * (2 ^ e * k) := by rw [hj]; ring
        have htk : 3 ≤ 2 ^ e * k := le_trans hk3 (Nat.le_mul_of_pos_left k he0)
        generalize 2 ^ e * k = t at hj' htk; omega
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

-- Master tree-weight inequality for m >= 64 with arbitrary S-leaf product bound
theorem masterU_64 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 64 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hSL : ∀ L : Finset ℕ,
        (∀ q ∈ L, q ∈ P ∧ 2 ∣ q + 1 ∧ q % 3 = 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
          ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
        ∏ q ∈ L, β q ≤ 1 / (1 - D))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 18446744073709551617 / 18446744073709551616 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1; rw [h1] at this; exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le; omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine hSL _ fun q hq => ?_
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N; omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne; subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨hLP q hqL, h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h; exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]; field_simp; rw [pow_succ] at hcast; linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 18446744073709551617 / 18446744073709551616 := by
    have h2 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 64 := one_div_le_one_div_of_le (by positivity) h2
    have h64 : (2 : ℚ) ^ 64 = 18446744073709551616 := by norm_num
    rw [h64] at hinv; linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) :=
    hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      18446744073709551617 / 18446744073709551616 * (1 + 1 / (125000 * 5000)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (18446744073709551617 / 18446744073709551616 * (1 + 1 / (125000 * 5000))) *
        ((1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
          (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) :=
    mul_le_mul hstep1 hP_le hP0 (by norm_num)
  linarith


-- =========================================================================
-- SECTION 5: Sieve interface, Case A & Case B leaf sums, and OMA.solution
-- =========================================================================

-- =========================================================================
-- SECTION 5A: 30030-Wheel Witness Sieve for r % 105 in {31, 61, 16}
-- =========================================================================

def smallKill (z : ℕ) : Bool :=
  let r := z % 17; if r == 0 || r == 3 || r == 5 || r == 9 || r == 15 then true else
  let r := z % 19; if r == 0 || r == 8 || r == 10 || r == 12 || r == 15 then true else
  let r := z % 23; if r == 0 || r == 3 || r == 12 || r == 18 || r == 21 then true else
  let r := z % 29; if r == 0 || r == 8 || r == 11 || r == 15 || r == 19 then true else
  let r := z % 31; if r == 0 || r == 4 || r == 16 || r == 24 || r == 28 then true else
  let r := z % 37; if r == 0 || r == 10 || r == 14 || r == 19 || r == 24 then true else
  let r := z % 41; if r == 0 || r == 6 || r == 11 || r == 21 || r == 36 then true else
  let r := z % 43; if r == 0 || r == 17 || r == 22 || r == 27 || r == 33 then true else
  let r := z % 47; if r == 0 || r == 6 || r == 24 || r == 36 || r == 42 then true else
  let r := z % 53; if r == 0 || r == 14 || r == 20 || r == 27 || r == 34 then true else
  false

def mod11or13Kill (r : ℕ) : Bool :=
  r % 11 == 0 || (2 * r - 1) % 11 == 0 || (4 * r - 3) % 11 == 0 || (8 * r - 7) % 11 == 0 || (8 * r - 1) % 11 == 0 ||
  r % 13 == 0 || (2 * r - 1) % 13 == 0 || (4 * r - 3) % 13 == 0 || (8 * r - 7) % 13 == 0 || (8 * r - 1) % 13 == 0

def checkWit (excs : List ℕ) (z code : ℕ) : Bool :=
  if code == 0 then excs.any (fun x => x == z)
  else
    let f := code / 8
    let idx := code % 8
    let v := if idx == 0 then z else if idx == 1 then 2 * z - 1 else if idx == 2 then 4 * z - 3 else if idx == 3 then 8 * z - 7 else 8 * z - 1
    1 < f && f < v && v % f == 0

def checkQ (excs : List ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ws => some ws
  | q + 1, z, ws =>
    if z < 25000 || smallKill z then checkQ excs q (z + 30030) ws
    else match ws with
      | [] => none
      | w :: ws' => if checkWit excs z w then checkQ excs q (z + 30030) ws' else none

def checkWheel (excs : List ℕ) (Q : ℕ) : List ℕ → List ℕ → Bool
  | [], ws => ws.isEmpty
  | r :: rs, ws =>
    match checkQ excs Q r ws with
    | none => false
    | some ws' => checkWheel excs Q rs ws'

def isKilled4 (z : ℕ) : Prop :=
  ¬ (2 * z - 1).Prime ∨ ¬ (8 * z - 1).Prime ∨ ¬ (4 * z - 3).Prime ∨ ¬ (8 * z - 7).Prime

lemma kill_mod_prime {z : ℕ} (p : ℕ) (hz : z.Prime) (hz25 : 25000 ≤ z) (hp1 : 1 < p) (hp53 : p ≤ 53)
    (hd : z % p = 0 ∨ (2 * z - 1) % p = 0 ∨ (4 * z - 3) % p = 0 ∨ (8 * z - 7) % p = 0 ∨ (8 * z - 1) % p = 0) :
    isKilled4 z := by
  rcases hd with h | h | h | h | h
  · exact absurd hz (not_prime_of_wit hp1 (by omega) h)
  · exact Or.inl (not_prime_of_wit hp1 (by omega) h)
  · exact Or.inr (Or.inr (Or.inl (not_prime_of_wit hp1 (by omega) h)))
  · exact Or.inr (Or.inr (Or.inr (not_prime_of_wit hp1 (by omega) h)))
  · exact Or.inr (Or.inl (not_prime_of_wit hp1 (by omega) h))

lemma smallKill_sound {z : ℕ} (hz : z.Prime) (hz25 : 25000 ≤ z) (hk : smallKill z = true) :
    isKilled4 z := by
  unfold smallKill at hk
  dsimp only at hk
  split_ifs at hk with h17 h19 h23 h29 h31 h37 h41 h43 h47 h53
  · simp only [Bool.or_eq_true, beq_iff_eq] at h17
    exact kill_mod_prime 17 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h19
    exact kill_mod_prime 19 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h23
    exact kill_mod_prime 23 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h29
    exact kill_mod_prime 29 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h31
    exact kill_mod_prime 31 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h37
    exact kill_mod_prime 37 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h41
    exact kill_mod_prime 41 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h43
    exact kill_mod_prime 43 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h47
    exact kill_mod_prime 47 hz hz25 (by decide) (by decide) (by omega)
  · simp only [Bool.or_eq_true, beq_iff_eq] at h53
    exact kill_mod_prime 53 hz hz25 (by decide) (by decide) (by omega)

lemma mod11or13Kill_sound {z : ℕ} (hz : z.Prime) (hz25 : 25000 ≤ z)
    (hr1 : 1 ≤ z % 30030) (hk : mod11or13Kill (z % 30030) = true) :
    isKilled4 z := by
  unfold mod11or13Kill at hk
  simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact kill_mod_prime 11 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 11 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 11 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 11 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 11 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 13 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 13 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 13 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 13 hz hz25 (by decide) (by decide) (by omega)
  · exact kill_mod_prime 13 hz hz25 (by decide) (by decide) (by omega)

lemma checkWit_sound {excs : List ℕ} {z code : ℕ} (hz : z.Prime)
    (hchk : checkWit excs z code = true) :
    isKilled4 z ∨ z ∈ excs := by
  unfold checkWit at hchk
  by_cases hc0 : code = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hchk
    obtain ⟨x, hx, hxz⟩ := hchk
    exact Or.inr (hxz ▸ hx)
  · have hcf : (code == 0) = false := beq_false_of_ne hc0
    rw [hcf] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    left
    split_ifs at hchk with h0 h1 h2 h3
    · exact absurd hz (not_prime_of_wit hchk.1.1 hchk.1.2 hchk.2)
    · exact Or.inl (not_prime_of_wit hchk.1.1 hchk.1.2 hchk.2)
    · exact Or.inr (Or.inr (Or.inl (not_prime_of_wit hchk.1.1 hchk.1.2 hchk.2)))
    · exact Or.inr (Or.inr (Or.inr (not_prime_of_wit hchk.1.1 hchk.1.2 hchk.2)))
    · exact Or.inr (Or.inl (not_prime_of_wit hchk.1.1 hchk.1.2 hchk.2))

lemma checkQ_sound (excs : List ℕ) : ∀ (q z0 : ℕ) (ws ws' : List ℕ),
    checkQ excs q z0 ws = some ws' →
    ∀ i < q, (z0 + 30030 * i).Prime → 25000 ≤ z0 + 30030 * i →
      isKilled4 (z0 + 30030 * i) ∨ (z0 + 30030 * i) ∈ excs
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | q + 1, z0, ws, ws', hchk, i, hi => by
    unfold checkQ at hchk
    by_cases hskip : (z0 < 25000 || smallKill z0) = true
    · rw [if_pos hskip] at hchk
      cases i with
      | zero =>
        intro hz hz25
        simp only [Nat.mul_zero, Nat.add_zero] at hz hz25 ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
        rcases hskip with hlt | hsk
        · omega
        · exact Or.inl (smallKill_sound hz hz25 hsk)
      | succ i' =>
        have heq : z0 + 30030 * (i' + 1) = (z0 + 30030) + 30030 * i' := by ring
        rw [heq]
        exact checkQ_sound excs q (z0 + 30030) ws ws' hchk i' (by omega)
    · rw [if_neg hskip] at hchk
      cases ws with
      | nil => simp at hchk
      | cons w ws1 =>
        dsimp only at hchk
        split_ifs at hchk with hw
        cases i with
        | zero =>
          intro hz _
          simp only [Nat.mul_zero, Nat.add_zero] at hz ⊢
          exact checkWit_sound hz hw
        | succ i' =>
          have heq : z0 + 30030 * (i' + 1) = (z0 + 30030) + 30030 * i' := by ring
          rw [heq]
          exact checkQ_sound excs q (z0 + 30030) ws1 ws' hchk i' (by omega)

lemma checkWheel_sound (excs : List ℕ) (Q : ℕ) : ∀ (rs ws : List ℕ),
    checkWheel excs Q rs ws = true →
    ∀ r ∈ rs, ∀ i < Q, (r + 30030 * i).Prime → 25000 ≤ r + 30030 * i →
      isKilled4 (r + 30030 * i) ∨ (r + 30030 * i) ∈ excs
  | [], _, _, _, hr, _, _ => absurd hr List.not_mem_nil
  | r0 :: rs, ws, hchk, r, hr, i, hi => by
    unfold checkWheel at hchk
    cases hq : checkQ excs Q r0 ws with
    | none => simp [hq] at hchk
    | some ws' =>
      rw [hq] at hchk
      rcases List.mem_cons.mp hr with rfl | hrm
      · exact checkQ_sound excs Q r ws ws' hq i hi
      · exact checkWheel_sound excs Q rs ws' hchk r hrm i hi

def excList31 : List ℕ := [35311,56311,588871,782911,802231,815671,891481,1001311,1054441,1088251,1167421,1241761,1263391,1287541,1353901,2162821,2240941,2250181,2347201,2521501,2680261,2826211,3109081,3328531,4080541,4110781,4278991,4551571,4650901,4705291,4864681,4981231,5040661,5435251,7094671,7096981,7124911,7889521,8506501,8646571,8719021,9155821,9199501,9324031,9876331,10332871,10638421,11129821,11274091,11786911,12290281,12633631,12640561,12968581,13007851,13144141,13388581,13593331,13674181,13824121,14049661,14410861,15813241,16210351,16253821,16256341,16439251,16542991,16576381,17054971,17230111,17383411,17690221,19272571,19859941,20201191]
set_option maxRecDepth 8000 in
theorem excList31_in_specs : excList31.all (fun z => allExcSpecs.any (fun e => e.z == z)) = true := rfl

def wheel31_0 : List ℕ := [661,1081,2131,2551,3391,4441,4861,5281]
set_option maxRecDepth 8000 in
def wits31_0 : List ℕ := [636,540,3596,1547,777,568,3835,1259,1112,8396,4744,588,1433,0,1096,569,537,586,666,1258,4028,668,1208,570,473,491,1690,1100,1112,3546,827,1016,588,18858,491,1548,668,569,778,632,584,6090,1050,476,587,588,16652,1192,472,568,490,586,4328,491,824,907,714,666,537,538,1384,492,1097,473,826,777,536,43450,571,474,779,828,824,776,1832,857,635,665,587,588,667,826,4571,475,5147,1307,872,4074,488,811,1051,633,780,572,568,1017,860,6296,904,539,5674,570,472,572,715,664,536,666,570,3176,569,4616,1020,1113,667,712,490,666,1450,1307,1052,668,19145,5292,664,539,714,1098,811,2009,6856,473,777,874,1016,1308,632,6635,538,858,7288,1052,572,3180,1435,472,1387,777,473,6585,665,3371,778,572,905,876,776,1209,2457,584,632,571,857,472,13593,1580,473,6297,1020,713,2795,489,19290,856,2827,907,1596,824,1210,472,778,1208,1308,572,568,475,4025,1020,2459,6090,586,856,476,1580,828,2059,540,636,1433,665,1436,1114,1305,50746,1337,475,1913,472,1099,633,1196,1384,2105,571,1113,908,2794,0,825,490,1385,1017,0,536,540,716,1692,3836,570,1051,572,492,779,3115,537,3547,1208,857,1788,11996,828,572,1530,1098,904,536,668,488,538,1576,664,808,490,1112,569,586,875,536,857,488,632,634,824,3211,12859,1048,906,664,569,472,3657,538,632,490,825,668,812,1018,874,1385,2220,632,633,635,827,475,1452,664,490,812,538,1689,3208,632,2696,571,476,1196,536,716,537,667,1048,585,491,1820,2108,2780,636,1116,3273,778,2249,1576,3272,46809,26057,491,488,16651,1020,5915,492,713,634,828,473,2488,667,1211,1928,584,5529,1692,0,827,826,571,665,2936,812,490,538,2153,3931,859,1436,1016,872,587,633,1096,1532,569,537,568,1211,667,664,586,906,3899,2874,492,473,489,856,1305,572,665,811,714,664,1048,3832,1545,1578,536,489,31114,634,635,824,568,586,492,473,1580,0,1337,1020,537,572,2012,490,15980,665,61356,905,5048,2010,3067,475,586,1436,472,667,569,874,714,712,635,8154,808,586,1788,4698,715,668,538,588,1434,667,0,780,2651,633,1388,476,5532,1049,585,1433,17052,572,472,1307,474,473,537,780,5675,5051,1112,712,540,776,0,1544,1115,7353,632,828,475,2648,1113,4332,668,872,568,0,664,538,2154,12908,2058,874,13545,1099,668,824,585,2348,634,570,1308,586,1930,810,5466,587,777,664,714,908,713,570,632,538,1833,2056,2537,1195,492,585,490,474,2156,489,13673,810,1260,636,713,1114,1337,2154,16235,811,474,587,491,665,812,9228,490,860,476,3035,473,2012,828,491,18490,5226,1113,571,1017,537,572,3690,10456,666,4937,1211,809,539,1020,489,8700,876,634,488,4186,536,12424,873,1052,1050,1548,1336,875,3596,636,476,860,2168,636,2348,824,873,489,714,588,1820,777,5817,667,2828,492,475,4378,3210,1049,1195,536,824,2937,490,1386,664,633,812,904,474,587,473,1260,2491,1915,1097,876,712,472,1019,4697,1432,492,490,538,539,3209,809,1834,488,1050,665,3993,635,1436,5611,4024,491,872,476,7353,586,1867,632,1308,635,825,3928,18248,1913,1432,716,4620,2793,489,570,569,714,476,2697,776,2539,490,2266,571,538,587,585,572,635,1785,667,490,489,776,536,1114,1096,584,476,569,1209,587,2537,3208,664,491,1385,712,539,572,488,1448,0,714,1865,874,2873,490,0,587,812,3594,668,12090,1451,537,538,586,1098,1194,587,8780,7740,473,1256,1532,571,1051,3707,572,473,1208,810,1544,6057,1113,666,488,1018,908,907,876,1593,584,475,489,588,16425,1785,777,875,538,539,778,473,584,2491,472,587,585,536,667,1099,492,1546,1098,584,1337,0,472,540,473,1913,492,2876,1339,584,474,3370,1020,585,632,1114,570,1448,1017,568,21416,780,537,588,539,1929,491,667,473,24332,568,490,875,3034,904,585,1210,825,491,474,1307,0,1436,1052,536,1932,474,716,475,2169,2875,18780,584,777,712,632,633,5755,489,779,570,488,2984,3208,810,859,811,857,9610,472,1548,474,1784,476,4808,16504,538,1195,810,588,714,540,808,2650,475,586,1817,588,872,635,490,1435,780,537,14024,488,472,4617,1192,1256,15033,571,635,665,828,568,6008,474,476,473,33929,858,45931,3835,1594,778,1018,539,15306,5291,476,586,492,1016,1691,666,780,587,30824,873,540,537,5914,1532,18856,475,12346,664,2248,825,1531,3736,4569,812,539,5530,1832,872,8507,777,2985,11049,4506,664,778,571]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel31_0_ok : checkWheel excList31 700 wheel31_0 wits31_0 = true := rfl

def wheel31_1 : List ℕ := [7171,7591,7801,8011,9901,10111,10321,10531]
set_option maxRecDepth 8000 in
def wits31_1 : List ℕ := [2988,584,491,1098,2011,0,539,873,571,570,569,1196,3513,11274,776,2506,584,4746,874,664,490,475,572,2940,825,668,4700,809,490,475,588,4376,4794,572,874,1112,636,633,858,539,587,569,1099,1209,4859,6187,473,635,489,491,587,540,664,537,873,809,1435,588,473,1835,907,1194,4697,712,2795,538,11674,634,3180,492,1193,857,537,539,811,9212,4955,473,5274,632,1338,490,472,474,488,1433,828,872,6153,17948,636,634,540,1915,3594,474,5289,488,31052,858,490,825,586,3995,1018,632,906,476,475,1210,1688,2490,904,712,1528,1832,2793,665,572,5048,538,0,1929,633,474,714,540,8984,585,472,1576,827,1097,633,2104,907,539,587,585,474,0,492,1193,473,2874,1816,859,571,4076,1596,1052,1020,825,492,8152,1097,2938,1211,1305,571,537,4908,568,492,859,777,489,668,778,810,28090,712,809,667,476,716,1546,2011,540,1530,812,586,569,489,632,634,587,872,4811,0,538,11675,569,584,572,2345,636,810,904,475,1579,716,569,586,474,3452,1116,632,536,2873,490,489,778,1388,571,779,825,809,668,1210,473,540,2170,537,1433,1114,1388,1339,666,492,474,3994,715,5755,1019,539,1450,490,5945,777,907,2780,1386,876,540,779,826,490,906,5147,10313,1435,1098,0,586,636,633,10986,874,4556,810,667,472,584,492,858,473,824,1865,7433,0,1451,21593,1579,1545,5291,536,540,716,1307,809,568,488,3369,536,476,584,538,5129,1116,472,1049,1208,860,7864,473,7818,40620,825,665,11608,474,778,568,476,14984,492,2251,4937,1113,857,491,776,586,15114,1528,17626,1209,15595,905,539,1112,5947,1914,476,713,569,476,587,588,475,488,5674,808,492,857,1385,572,489,586,491,3736,1530,1580,858,572,4553,808,2345,472,1051,1016,1434,860,570,475,827,6568,12810,1212,584,907,1096,1338,474,588,473,811,1866,569,5464,713,472,0,667,584,1016,489,44027,1388,2266,472,15306,2827,2875,3210,475,588,906,1450,780,0,492,5272,586,475,873,3832,538,588,666,489,568,540,1387,905,906,1210,1836,1052,4378,476,778,2506,11674,59340,572,474,1308,13353,1259,11417,5948,810,491,568,2505,538,474,584,1208,475,907,4568,587,859,571,2778,636,488,476,2826,668,587,632,780,635,537,539,811,492,1576,1210,713,2156,636,539,776,1114,1929,1098,584,2491,3448,570,492,1305,490,665,1195,1193,1211,19529,0,2249,1784,713,712,489,568,634,826,472,1433,474,492,571,1018,2697,2266,634,635,2057,68795,586,860,473,3368,1017,1208,1116,1930,572,568,2106,3704,713,712,538,489,2153,1194,664,811,1258,572,476,7739,4954,636,905,539,3032,1577,474,570,2824,856,490,540,537,860,2508,635,474,7260,18491,875,3068,492,3116,472,1339,539,1113,475,1545,570,536,635,1930,667,19115,538,539,1019,569,1256,1448,2268,716,488,1307,474,1209,1100,712,856,7932,6568,808,4808,7978,713,1259,472,2536,7354,1578,824,809,1193,668,572,584,1452,587,588,475,3736,491,4074,812,488,571,1339,828,634,777,490,16648,4506,15612,1099,873,1592,632,473,875,812,540,3738,491,587,664,3370,1051,857,476,570,811,540,491,538,780,777,7578,571,489,0,859,586,474,635,2538,4856,860,3930,473,475,780,6824,472,635,874,585,0,2056,488,569,474,716,1866,474,476,0,2824,488,568,4936,2779,476,1305,2344,488,826,472,1210,825,587,572,490,712,636,1097,475,667,571,569,2796,587,1114,538,633,634,874,490,664,569,473,1928,488,780,0,12474,1532,0,570,489,825,569,3516,1114,1930,908,16904,1384,22378,1258,1386,2105,2058,1691,475,536,491,540,713,858,572,472,585,539,1018,715,666,1337,824,0,8556,907,537,714,476,1098,777,1531,4074,472,1052,634,828,1211,1212,908,808,1113,1691,492,572,634,491,859,2536,2347,536,1448,808,666,1544,4332,632,827,4696,1820,826,874,0,632,776,475,539,1432,492,588,474,1115,1532,536,3115,635,538,584,492,4076,713,1196,587,585,2219,572,7353,2538,634,489,2155,587,588,874,1432,1384,538,474,3276,1211,715,668,716,1020,585,1817,1339,1049,473,4188,904,491,2940,22744,1836,777,539,664,1868,908,2171,2060,18856,633,776,1931,0,492,664,777,876,1339,14968,490,537,571,1019,812,569,1580,1834,1051,476,536,666,1434,587,1385,572,1258,2012,4616,6376,473,780,1544,570,632]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel31_1_ok : checkWheel excList31 700 wheel31_1 wits31_1 = true := rfl

def wheel31_2 : List ℕ := [12421,12631,12841,14731,15151,15991,17041,17461]
set_option maxRecDepth 8000 in
def wits31_2 : List ℕ := [473,632,1449,488,1050,6088,3210,668,7498,827,586,1019,825,474,1020,536,1578,3929,491,812,569,1112,536,540,1580,568,715,825,668,474,872,665,1339,1018,1452,488,2459,490,4616,475,1050,1194,571,714,472,2649,4187,5674,584,571,539,2155,712,778,812,2219,1336,1209,587,4747,568,1692,1432,1115,636,29866,634,1388,1785,584,540,8827,537,4459,1100,715,1098,1052,1531,810,1915,827,584,5672,475,539,856,1452,1115,491,2344,474,665,3272,492,490,56218,569,1100,1050,6856,1256,3707,811,3068,1209,2105,908,539,812,1051,2876,1113,2170,476,712,857,6009,491,488,668,828,1914,667,489,633,1050,1435,491,569,4953,827,3705,588,716,540,569,3658,476,7738,9306,584,475,1112,4808,664,571,474,1580,539,1211,489,16136,714,872,472,570,490,572,568,2108,1096,1547,1594,35529,3066,860,588,473,572,1832,3546,908,588,11610,857,2536,569,472,572,488,667,872,715,810,539,1451,777,488,474,3467,11051,475,536,584,2060,780,2108,569,5466,476,572,473,777,2219,491,779,714,569,632,1579,812,11432,1817,491,716,1596,571,569,778,3273,665,713,489,475,633,1017,24876,828,540,472,537,538,474,12809,875,489,633,536,860,908,474,492,571,1192,2264,2940,3065,665,905,777,810,6618,1113,11864,569,491,488,472,1208,540,476,2489,667,635,0,472,666,1195,4954,3993,857,716,2651,472,6156,873,473,1211,538,875,17096,570,634,1050,0,2152,536,1256,858,1576,476,473,475,572,1592,24395,5612,1016,808,488,587,714,1692,1194,490,475,24329,908,488,873,490,2216,5178,1193,587,588,1865,812,1308,489,2154,3928,491,1306,488,713,568,3034,473,585,874,0,4698,1048,536,540,8777,474,812,476,713,587,777,664,1051,1115,572,492,568,584,475,632,2938,856,491,472,857,488,11384,904,539,473,0,5912,1096,3177,779,3833,665,664,876,2057,2153,1049,488,1578,633,585,1016,1100,537,2107,586,1051,475,9228,492,3900,572,476,586,666,780,585,1448,472,8104,1912,1864,16091,860,2057,474,31016,1020,3896,473,10937,1451,4619,3067,472,584,665,873,476,810,2012,569,2011,859,824,472,1788,586,668,665,585,14074,2504,812,715,1098,1048,490,1912,780,1306,16907,491,1097,777,1384,476,876,666,489,475,1932,2825,634,9851,474,2154,712,540,811,1112,3691,472,2011,633,536,4025,537,1113,8554,664,3275,1434,777,572,2777,0,1866,1209,539,713,5820,491,6088,9452,538,14586,2108,6472,1690,779,667,2697,472,488,666,568,632,634,635,715,824,1017,1196,1304,491,859,857,476,6618,538,7050,3467,8252,1020,1114,906,474,1544,473,537,490,539,1928,2984,632,636,666,472,712,828,1915,473,856,907,536,540,873,8104,1018,1592,1020,568,0,811,18665,778,474,1194,476,876,473,570,1930,860,826,667,1304,1593,811,666,1196,905,1916,716,3067,4458,474,713,632,636,571,490,778,489,2153,540,906,8252,492,474,489,572,1112,492,2491,1530,1531,3896,4747,634,859,1916,472,857,1212,715,907,2507,712,1099,904,1100,491,488,472,6379,1595,633,635,489,1912,713,1210,776,569,1385,1545,1196,665,537,1099,827,26634,571,587,475,1817,4186,491,11384,2698,476,571,2008,632,8312,472,634,635,488,540,474,856,571,0,776,2490,572,875,1449,825,474,715,5673,1338,1788,2459,1051,5866,2059,776,908,490,811,1912,825,571,1436,2875,588,1691,2011,714,810,490,8155,2699,876,1916,715,827,569,716,475,9848,1434,1256,489,1194,491,824,474,476,3547,9608,1020,585,472,2490,539,1096,2827,1451,1196,633,492,489,536,472,905,473,1115,15115,1595,808,1020,584,873,536,908,1388,779,492,2156,1836,472,489,1436,714,2348,2874,32747,1385,1386,2248,778,1817,492,3115,1052,1864,585,876,2488,1339,634,474,492,476,586,473,826,2536,12876,825,1116,2106,2506,571,540,584,3352,1448,1816,1836,1051,490,712,904,905,632,536,586,6472,538,11848,490,475,1304,536,665,10314,666,859,716,874,1835,2265,1195,540,476,9498,3273,6059,474,716,537,856,490,19112,1194,635,9226,472,587,1115,474,2936,2697,1192,13096,569,780,9897,568,1449,586,0,635,810,476,2348,473,490,876,808,491,1051,2220,1786,11672,78332,7576,859,824,778,474,16028,475,860,636,2268]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel31_2_ok : checkWheel excList31 700 wheel31_2 wits31_2 = true := rfl

def wheel31_3 : List ℕ := [18301,18721,19771,20611,21031,21451,21661,22921]
set_option maxRecDepth 8000 in
def wits31_3 : List ℕ := [1195,666,2348,585,0,1450,873,1051,536,776,488,665,812,1211,1864,5912,636,1578,1195,536,488,1915,1193,716,1785,908,3468,4172,476,714,857,667,905,1018,1306,1384,475,5228,540,43051,908,587,1112,713,492,539,664,876,776,488,5417,1113,2538,585,538,473,1688,475,2169,1785,492,474,572,476,539,1098,50746,872,491,906,492,858,666,1259,1867,636,633,634,665,492,571,473,586,569,827,488,4572,23768,3179,492,571,2344,908,1097,569,1929,4908,1866,476,1211,473,632,633,540,1692,825,538,636,665,491,588,473,475,12187,540,2152,0,2779,539,812,634,712,6585,585,1018,1211,1209,2060,490,539,1096,778,1336,2794,585,2156,875,1192,539,473,1578,475,1305,492,536,1115,872,491,1820,475,1308,1017,1592,828,570,664,0,906,586,4072,473,827,475,1098,538,570,857,572,568,22810,586,714,476,779,2156,585,538,905,571,635,489,667,809,2216,26393,1337,860,1096,570,634,1212,572,668,537,14587,808,4184,472,1579,665,489,2936,1116,586,666,488,635,1592,568,827,668,1528,12393,1820,34795,19114,904,571,7818,474,712,1448,858,810,472,664,1387,476,876,568,635,824,872,2648,474,5384,536,1451,858,537,570,1548,809,859,780,808,1818,824,571,539,1388,1210,858,1340,1452,636,537,1099,3368,11416,713,668,491,712,5529,11912,0,475,715,779,827,12248,587,588,713,859,808,490,1832,907,1436,9738,715,586,1818,779,872,585,490,536,827,712,39274,488,666,2458,492,490,2344,2169,536,1912,491,1209,1208,4073,3112,809,492,1786,568,1114,0,780,1099,716,491,475,488,570,825,472,2168,2875,584,489,7864,2699,587,571,8409,536,1258,537,0,4027,1868,491,713,5416,4024,13592,587,585,3704,570,474,715,3516,1096,810,780,2508,2012,5225,827,588,536,2011,3274,664,1051,632,490,585,809,5274,2248,1817,4908,10266,586,633,1052,473,539,1116,860,2649,1308,1912,4075,1016,473,536,811,1049,1098,537,488,905,568,856,776,668,1546,1530,1256,488,5818,1450,908,808,572,475,1211,536,665,904,714,664,1787,4459,3066,1449,1052,1019,715,1050,38969,472,537,2106,825,2876,872,873,490,1209,1384,2827,714,713,538,712,472,811,780,826,14587,536,634,476,872,2488,1434,569,1337,492,472,712,1018,474,667,1930,488,2649,1195,539,1577,569,489,3370,1196,6570,536,12344,1340,586,715,1051,1544,476,1020,1388,536,1528,876,472,2505,1210,5531,4458,666,716,3113,2699,780,539,856,668,1579,1577,713,475,0,5224,1259,587,568,0,779,537,3369,473,10329,1257,875,2507,1547,633,492,860,3930,716,824,5530,810,2009,584,588,664,538,73020,491,777,4744,825,492,572,489,828,473,475,634,488,0,5820,2937,473,1304,1384,827,907,539,0,2220,1194,571,634,536,777,2824,472,1115,1098,473,826,907,586,572,568,1097,588,11868,4857,809,1017,492,1578,472,491,826,588,3932,12088,26587,570,489,777,585,1259,874,1256,3708,1929,570,1545,6616,488,539,1864,1308,1019,713,3704,1436,2508,15898,808,860,1336,1196,776,1690,1048,587,713,5292,491,537,856,568,779,472,875,50875,2058,1020,473,9611,1692,7739,490,1097,715,15996,475,585,1596,21515,1194,713,568,874,9450,586,584,491,1690,475,1211,876,824,474,537,568,538,491,1577,3592,776,667,1433,489,777,472,572,2105,3032,810,824,473,665,475,3467,874,636,537,474,906,1578,19673,1049,492,9704,3178,489,536,824,1339,539,2156,808,713,492,4553,2457,777,0,584,473,633,8074,3369,2777,5384,1112,5610,4504,5226,2249,827,572,636,587,825,1307,3834,20026,873,1208,3513,5864,1689,811,588,636,57418,667,1788,777,5530,490,539,2107,569,714,6475,572,491,473,1096,634,536,472,569,7819,858,713,5464,3355,1115,1257,570,584,811,23417,12777,587,632,1930,586,1097,1432,780,907,876,3689,571,872,857,1100,1339,1691,472,31260,1448,2218,473,539,491,569,585,472,668,634,635,665,715,3370,489,12251,491,488,1210,776,1208,8411,568,1259,1048,1820,907,827,856,570,873,1050,492,473,714,2697,1116,858,1099,586,492,715,536,1385,1048,1112,1096,636,539,584,11993,715,488,716,1196,21273,3834,1449,1548,475,1688,584,2268,1867,7818,587,51115,777,2056,571,570,24488,668,826,0,1193,587,473,539,780,811,1436,824,1049,633,584,1866,568,906,1260,490,713,667,826,472,488]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel31_3_ok : checkWheel excList31 700 wheel31_3 wits31_3 = true := rfl

def wheel31_4 : List ℕ := [23341,23761,23971,24181,24391,25231,25651,26071]
set_option maxRecDepth 8000 in
def wits31_4 : List ℕ := [3737,777,1099,1432,633,3738,715,489,716,536,540,3545,826,712,1545,635,824,586,3691,876,1340,587,476,1018,1690,904,6299,492,490,538,1592,476,587,1208,6010,571,4810,1691,572,860,584,539,476,1112,2220,875,472,1340,569,492,43498,572,537,2489,1260,1451,810,588,1210,492,474,872,489,778,7928,1435,779,586,2652,665,492,1931,4698,489,569,537,538,1196,1692,1050,808,474,490,1595,1114,489,4808,571,1208,812,52507,472,3688,1338,2156,3354,1016,9497,569,779,664,8108,0,492,666,780,633,12952,536,539,1212,827,873,665,488,825,3708,571,2937,568,1258,1592,490,664,472,1017,1912,491,539,636,907,1532,474,1049,537,572,1868,1308,7019,2828,537,1788,570,568,4171,3066,538,1386,712,492,489,476,2698,13544,1593,779,1432,490,569,489,1818,776,3737,1209,872,1049,536,10314,489,2458,476,3209,585,473,572,810,2489,667,776,1784,2171,491,488,587,859,1020,8264,1049,824,538,4956,2249,3369,7098,666,572,568,826,808,476,24713,538,778,584,812,2492,7817,572,1257,3467,776,780,585,6297,476,571,636,569,668,5416,1435,667,1688,3592,6618,536,712,1544,876,1579,490,636,809,489,472,1114,1817,473,664,714,1308,666,472,474,476,2508,716,22427,1307,665,585,664,1914,491,712,476,492,17433,538,489,2264,6616,488,827,856,713,586,492,9548,2874,828,474,475,780,66331,666,28220,538,1209,826,491,1304,825,1690,668,569,1017,715,860,4572,716,3932,29098,905,1340,488,809,588,2347,572,1788,1097,776,860,636,7353,666,585,571,1834,490,570,1050,1433,858,668,537,488,34793,586,30827,2537,666,488,473,537,1048,586,7019,3273,488,1016,716,2460,490,1433,538,12972,6472,489,472,488,777,572,43100,473,1196,13592,825,2345,632,474,1594,1578,586,12426,475,4186,492,587,1689,715,1114,1192,636,14216,1020,538,491,11385,667,1211,1212,7577,2171,572,633,856,2507,587,588,1434,1116,667,537,3897,585,588,475,1435,8168,1579,571,872,1817,2218,476,537,1051,3929,587,588,777,716,668,0,473,906,776,1193,633,472,666,825,2875,473,570,1210,1339,714,1096,588,476,491,1547,536,12348,1256,1019,633,716,1336,859,586,9451,667,476,2536,1052,540,808,1866,858,1097,490,859,856,1195,488,42668,476,2009,780,1211,570,668,1450,488,5387,11436,778,859,489,1596,1818,472,569,587,491,572,715,539,1595,667,490,14588,1788,1016,713,491,1100,2155,588,476,876,3065,1257,1340,1019,1531,1306,572,1867,472,4794,5868,1547,12396,6059,476,1449,860,873,1051,4936,1448,825,1019,2651,828,473,586,8825,472,10556,1195,473,713,4505,540,4553,571,538,2537,476,4555,6570,29580,1112,908,665,473,6617,1786,585,488,571,1051,779,812,7531,632,636,634,587,780,18250,570,0,474,5144,473,475,491,586,488,778,2700,587,2793,17032,473,1818,540,586,1595,539,856,1049,492,476,587,489,1193,1212,472,5049,476,587,1308,777,906,5754,8825,3449,826,490,668,584,587,571,1340,569,540,1052,568,15016,1787,3660,0,4184,2505,571,1435,2698,473,3448,3177,13546,7432,491,2169,1100,1544,3371,714,492,490,475,16025,779,636,538,3178,1097,1532,828,571,570,588,668,472,2491,1098,1016,1384,537,2058,667,779,6632,3512,633,634,4554,489,780,2652,827,7816,9833,488,1115,5147,584,1865,1307,570,474,587,539,714,1016,872,811,1193,780,0,15946,540,568,491,488,5291,1019,1579,859,714,906,492,474,476,570,665,2506,635,492,1209,473,1436,586,570,538,539,588,15114,1258,476,489,24008,50219,1787,5128,1594,1114,636,0,1209,904,0,1196,490,1018,668,491,636,809,538,570,859,1017,2104,572,1116,777,873,1819,665,492,667,570,715,1020,716,585,1546,856,1864,668,1017,635,904,569,1450,2505,2058,714,476,825,569,1836,2939,664,536,634,540,779,2828,3660,571,1260,905,1337,667,5276,1929,8747,490,778,858,569,476,1388,488,859,536,1532,635,3690,570,2875,491,2008,488,2936,1432,586,10075,713,474,776,11416,826,1113,475,12569,666,3064,4616,6296,1304,475,570,4953,873,538,1434,491,588,714,2248,2459,668,492,634,572,1192,1052,475,666,1836,492,490,810,5817,778,584,0,905,492,3372,1048,1020,780,473,488,538,539,584,472,10460,809,1259,715,811,4795,572,537,5820,776]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel31_4_ok : checkWheel excList31 700 wheel31_4 wits31_4 = true := rfl

def wheel31_5 : List ℕ := [26281,26491,26701,27961,28381,28801,29011,29851]
set_option maxRecDepth 8000 in
def wits31_5 : List ℕ := [0,2248,537,2987,827,570,0,474,0,536,1836,666,490,1336,472,873,1594,569,6376,1545,8505,907,1433,489,0,809,22377,0,716,569,21547,1211,472,4858,635,1052,1835,5386,666,810,778,540,587,828,538,539,476,584,2265,6091,5145,1210,1452,1016,828,2792,2268,474,713,540,473,1451,7865,1819,2345,11864,668,809,23627,35370,475,568,539,490,18811,489,1017,873,779,55772,46330,587,490,1544,776,24872,907,2504,715,5051,1531,827,491,475,57756,490,811,2459,5177,3657,4936,665,570,634,475,2696,4857,568,10985,2105,474,584,1452,1020,15465,715,632,536,568,491,474,0,11995,827,4188,475,1544,1306,825,2169,636,635,859,873,1817,1099,584,490,2250,472,779,15208,826,476,632,633,635,667,1690,492,808,1932,474,2219,2459,0,568,539,1929,492,1691,489,904,1208,2104,808,539,6636,1193,1532,1434,3899,475,569,490,1052,1260,0,9305,1194,2216,4747,665,540,778,571,664,0,1193,1019,826,1449,475,809,540,1916,537,538,713,1258,1865,8412,11579,1260,24154,1306,827,1435,473,587,585,572,488,664,475,634,635,1049,571,2104,540,9705,666,907,1304,539,1868,473,1052,588,1113,1308,632,634,667,1116,537,538,568,8730,490,0,3449,488,9307,476,475,859,828,5384,472,1113,537,632,664,472,826,51931,809,474,588,1448,0,2540,490,2940,906,636,9704,3274,474,2108,24187,780,3835,714,8265,1257,5052,489,568,668,1532,1260,667,536,905,490,585,6152,1432,11515,3995,6060,1115,488,826,633,489,585,476,570,30904,473,475,1192,472,668,489,826,1388,908,1596,1532,29577,474,2107,2491,2795,664,1435,472,809,3115,5228,1212,585,4025,779,1018,539,1304,634,809,492,3708,0,2828,473,857,569,1452,472,632,812,1867,473,1818,472,7768,1114,4809,1785,2697,6380,586,636,668,665,1449,538,667,810,1339,1019,540,634,1113,0,538,587,490,1579,776,491,7432,488,474,539,490,476,473,2009,2776,716,488,828,584,0,632,636,585,3833,569,5420,2104,777,858,904,1049,664,1098,812,1018,536,476,1016,2216,0,18140,1784,585,570,874,1196,1448,476,19049,1307,1593,489,812,1019,1595,586,664,5913,570,1194,716,569,1115,540,2649,3114,1051,1307,825,476,491,475,777,568,1096,875,2457,1819,586,1593,715,776,908,2793,492,6492,1018,714,491,1388,569,585,490,665,2252,6473,8171,11196,6380,1305,1210,536,587,572,489,779,665,1099,2268,1450,2537,2456,536,860,633,587,908,825,1578,538,1387,14219,4376,872,715,490,474,2154,540,475,568,488,808,713,472,876,571,475,39739,539,633,634,474,5868,1688,1052,475,1451,826,488,860,876,1208,636,666,634,1194,475,873,491,1112,714,584,472,569,585,476,664,473,5818,636,634,812,876,584,492,490,572,667,2460,540,713,476,538,585,490,1192,489,665,810,571,570,539,475,666,2155,2459,587,472,1208,7050,2506,715,488,12475,571,6588,667,780,905,3514,1306,3544,2651,6491,667,1688,1100,633,635,475,540,5129,5674,1388,1868,474,779,664,908,1019,1595,539,474,712,569,491,1196,6586,585,472,2060,1787,21370,811,1305,827,1116,714,876,712,1019,668,28092,474,632,475,860,811,584,490,1593,827,536,5387,1386,1212,571,570,472,490,1258,488,1528,712,8491,667,664,569,632,2985,540,475,539,588,1388,1017,668,714,2459,476,473,475,1019,0,1448,568,809,6012,1384,7580,2536,5227,1867,539,472,1596,491,635,2011,475,536,492,668,1099,3928,489,571,906,585,666,634,635,1193,876,4938,491,584,1212,488,570,568,632,633,634,808,811,476,716,826,475,810,540,474,2105,476,1196,475,1338,2794,584,73100,472,668,827,474,826,491,1259,779,666,1868,1100,776,489,19192,780,473,811,537,475,777,1048,713,778,8154,2154,538,1099,11193,492,8170,9834,5419,667,3115,858,540,712,568,1434,585,588,474,571,715,812,716,475,3354,586,875,1193,828,490,473,537,539,3370,2345,716,827,1531,1450,1116,476,490,714,1580,0,572,472,1019,0,908,540,489,778,537,472,714,873,8872,492,856,3178,491,538,1338,1912,1593,1691,665,568,714,1387,586,2507,1579,2059,538,539,668,1865,1931,777,3514,1435,10459,632,11852,537,713,1259,5755,907,809,668,716,8075,540,474,1016,906,1530,2011,476,0,537,584,58266,664,585,491,7931,1017,1258,825,666,6634,872,492,1098]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel31_5_ok : checkWheel excList31 700 wheel31_5 wits31_5 = true := rfl

def wheel31 : List ℕ := wheel31_0 ++ wheel31_1 ++ wheel31_2 ++ wheel31_3 ++ wheel31_4 ++ wheel31_5
set_option maxRecDepth 8000 in
theorem wheel31_complete : (List.range 143).all (fun k => let r := 31 + 210 * k; wheel31.any (fun x => x == r) || mod11or13Kill r) = true := rfl

def excList61 : List ℕ := [115981,209431,292801,319681,344671,370081,462481,527161,588061,608011,771181,1210921,1267411,1543981,1563511,1696021,1696861,1878931,2117701,2131141,2297671,2644171,3923281,3937981,4007071,4143571,4325641,4481881,4645891,5194411,5209951,5649481,5725081,6261841,6372511,6501241,6640891,6829681,7275721,7400461,7448971,7577701,8458651,8527741,8594731,8892721,9298651,9444601,9476101,10557181,10807501,10965211,12073801,12154231,12300181,12332731,12814051,12950341,13695631]
set_option maxRecDepth 8000 in
theorem excList61_in_specs : excList61.all (fun z => allExcSpecs.any (fun e => e.z == z)) = true := rfl

def wheel61_0 : List ℕ := [1321,1531,1741,1951,3841,4051,4261,6151]
set_option maxRecDepth 8000 in
def wits61_0 : List ℕ := [4556,875,538,539,8172,1546,5051,776,2456,1112,809,571,636,633,1834,473,1307,536,1833,492,538,588,472,0,18490,1208,1914,476,1305,3452,585,779,2460,667,1257,475,1932,1336,904,536,490,4856,713,1450,712,668,1210,1212,1930,569,715,6154,1834,588,906,571,3212,492,6059,715,473,491,779,824,5916,1210,1208,537,665,635,1211,474,1048,1099,488,475,8779,1865,3112,3593,633,634,0,570,1448,490,2827,5276,5947,665,538,1049,491,1384,2826,475,1099,636,586,490,472,1820,858,489,4460,1258,873,856,1816,492,540,0,538,473,777,1532,1114,11513,713,571,712,540,476,7100,20937,1545,472,5176,1115,668,665,1193,488,780,811,571,5864,824,584,1048,1544,2266,667,1096,491,539,1386,713,634,1097,492,812,489,588,10316,491,1530,476,1340,632,492,490,584,811,8730,3180,1579,2008,476,538,539,1208,715,716,2776,632,584,1819,1913,473,3372,712,7529,568,492,1020,584,1451,634,587,490,907,665,2540,570,1192,904,858,6012,474,0,488,4028,5179,538,474,1051,1913,1337,712,1817,1435,474,1259,715,490,7578,0,489,858,5273,665,473,664,490,634,1100,3465,2697,536,1820,811,779,1337,1259,568,472,7579,1836,780,810,857,1257,571,569,1019,1258,568,713,473,538,715,569,1929,3371,473,586,1116,490,714,666,571,491,776,3832,3547,1020,874,810,540,7288,667,1196,570,905,808,475,0,873,568,490,633,536,776,2155,876,473,2060,475,584,8508,872,907,571,540,1260,488,539,475,1115,1097,586,3372,1049,876,536,539,778,908,1195,1434,0,476,716,473,8987,1016,1817,809,905,1436,474,584,1384,15836,537,0,716,490,1690,632,5610,1100,473,828,5290,713,1785,876,808,538,12395,779,491,668,1307,714,474,585,476,1052,1339,491,808,1305,1833,777,472,587,715,474,1816,636,634,873,667,539,4907,1016,568,666,2266,1017,587,476,0,539,4172,811,473,1018,1195,539,632,633,825,1688,4073,2058,907,488,1929,1436,666,472,2169,2873,475,586,715,1112,2220,2250,474,828,1448,473,475,568,633,1211,668,472,1196,16508,826,1835,1433,2458,1050,1098,474,1048,571,474,476,714,632,536,809,908,568,1258,635,1099,3210,1100,4187,828,585,3212,2008,1259,1304,635,2490,0,667,3114,3353,2252,1915,473,780,1260,1052,1307,15259,1450,7736,537,539,1097,636,1017,633,0,18249,585,2507,714,1193,2696,777,872,1865,492,6153,810,716,491,825,1544,537,4504,1451,1338,1195,1592,0,9209,475,1594,1099,3356,584,1336,474,636,1340,2172,5049,537,472,667,2252,568,1786,488,1052,1099,492,539,2346,571,570,0,1866,491,664,1548,1386,536,490,538,18972,0,826,1452,780,825,2220,588,6872,1019,2698,1304,475,1787,9372,472,1308,492,474,2460,635,1915,5276,876,1212,1052,9227,15898]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel61_0_ok : checkWheel excList61 470 wheel61_0 wits61_0 = true := rfl

def wheel61_1 : List ℕ := [6571,7411,8461,8881,9721,10141,11191,12031]
set_option maxRecDepth 8000 in
def wits61_1 : List ℕ := [492,572,568,665,876,489,3740,636,585,25739,570,1689,1018,538,664,7579,1594,490,2457,569,776,488,3275,1050,2780,2824,1531,1339,570,1867,2460,5180,1864,824,587,536,1835,9034,538,1100,1577,716,3659,1194,2649,826,2491,1928,491,488,665,569,636,489,474,2492,1257,488,585,540,2249,492,12249,876,476,666,3691,714,1337,0,1257,540,2826,779,476,571,569,20458,475,540,472,1208,588,668,4745,25626,28235,634,8392,489,1305,572,0,3356,472,2778,538,4378,776,2458,2873,569,1049,3835,810,6873,540,1017,1210,1097,874,636,536,572,2939,585,8264,873,2793,488,3369,1337,476,537,2938,780,874,2984,587,12905,826,1116,1531,715,1388,475,7816,0,636,584,5050,907,1259,536,633,634,635,537,1529,1211,539,1212,491,1818,1913,1308,826,810,492,1098,476,875,4905,491,588,1548,874,712,904,632,635,858,1209,872,1594,492,907,1531,714,0,636,585,810,572,780,568,1818,539,5528,1784,1336,824,636,571,857,1099,3272,572,860,538,488,1592,809,490,1532,1020,4809,570,538,2219,3066,857,715,489,1116,2107,1449,875,14780,808,634,475,538,664,777,490,11435,2168,1308,537,875,811,585,3704,489,474,667,4506,1545,491,488,537,538,492,633,3208,473,1115,475,1388,571,666,1548,777,2779,1048,858,473,2172,2251,1816,809,492,3276,825,539,584,860,568,1019,475,68107,1433,1196,777,714,2250,491,1833,488,1338,632,490,635,828,21260,1548,1208,476,0,716,824,778,0,1532,876,4072,3690,668,1099,2872,475,808,1690,489,664,3993,2650,474,10428,570,1384,540,634,539,810,1788,1432,907,1580,586,490,568,906,2264,824,1452,1194,1306,473,1450,1530,1096,3452,3465,585,633,1097,488,1209,476,1916,856,492,571,860,585,1112,473,635,1048,492,2539,1387,4554,569,1835,476,875,2171,492,1212,472,40412,809,904,587,2344,492,1209,780,1208,1336,1528,664,1546,476,587,473,2008,632,475,489,1451,2873,1548,571,569,584,2106,824,810,907,2876,8410,1820,1259,570,475,872,808,811,15832,491,540,1577,0,1594,475,858,1930,586,1817,1194,474,3835,667,2105,1434,1211,904,1208,472,488,5051,474,15016,475,2698,779,1433,907,635,808,572,1864,1019,489,1113,3593,492,6300,569,572,3449,1259,473,777,714,1098,778,904,490,4748,538,539,668,37531,7770,476,2490,634,824,540,492,1195,537,2874,587,13356,1116,668,475,1016,5227,716,634,776,1387,586,537,489,824,570,6297,907,808,2795,536,856,779,539,826,472,3704,489,473,2155,6187,586,811,1256,5049,2264,19052,572,476,1932,714,537,1916,5148,809,777,635,492,0,1050,536,14410,490,2875,780,1017,908,1577,2059,810,713,2490,537,1530,808,488,568,634,5466,490,1113,538,860,7977,475,1593,492,6091,540,7576,2104,906,539,473,475,492,826,2268,489,585,474,1833,824,5048,2778,4328,666,873,1209,1194,538,6825,2168,715,1546,472,568,666,491,536,488,587,490,571,906]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel61_1_ok : checkWheel excList61 470 wheel61_1 wits61_1 = true := rfl

def wheel61_2 : List ℕ := [12451,12871,13081,14341,14761,15181,15391,15601]
set_option maxRecDepth 8000 in
def wits61_2 : List ℕ := [904,876,1112,588,2347,0,540,12905,636,490,1209,3112,715,491,1194,858,2649,1340,27690,570,812,474,6011,776,537,492,475,874,1113,472,808,488,571,906,572,490,1436,812,1017,28905,827,5609,2059,540,568,1577,1836,1018,584,1820,812,571,570,1050,490,21177,1864,1304,665,5944,3593,25449,1192,490,45355,536,489,4569,666,8732,4074,7769,476,586,540,826,904,906,491,5224,828,14649,474,492,873,713,1818,4508,633,665,490,905,10891,539,1114,568,873,490,1097,0,858,1018,1545,664,488,472,1592,586,3832,859,808,811,585,634,668,537,1258,538,1096,779,475,588,1595,4856,35948,540,668,473,2457,1577,488,24329,17947,70699,569,825,1212,489,584,537,570,1816,568,474,857,825,1257,488,2780,1258,539,588,568,1016,0,667,475,31354,540,4905,4380,908,474,825,811,1097,1337,824,873,812,1018,1432,2508,0,776,489,1304,827,857,1100,715,540,1386,476,1306,7531,779,585,905,633,4185,3596,4460,826,538,908,8875,860,778,632,3176,1865,2825,668,584,716,827,1100,668,0,539,665,474,859,476,8075,588,492,712,0,636,472,876,2060,474,538,5529,812,492,13099,664,568,9545,2456,1387,538,6012,857,586,827,571,472,587,572,5531,536,2874,828,1836,537,633,571,489,808,474,874,488,905,860,667,636,634,584,824,1528,476,668,859,808,716,633,635,1452,540,585,537,4793,1212,908,1096,15944,488,1432,586,475,632,3036,540,907,472,2153,714,859,536,538,585,472,808,667,2266,2251,1017,570,3659,713,1388,572,539,1304,873,474,824,476,778,473,492,536,0,1833,472,585,0,473,2345,2169,5611,1593,570,537,569,809,857,586,568,634,1434,1052,1547,3465,1018,4380,4556,1819,668,8826,568,4744,636,634,2348,588,1531,2251,713,875,1340,1096,1915,490,812,777,1114,666,473,873,1832,3035,712,491,571,570,1099,0,584,1049,536,809,9211,4330,539,571,476,490,1256,715,13019,859,667,827,633,9547,537,810,473,569,668,491,1260,2504,632,476,634,492,876,826,776,572,1578,810,780,1256,633,489,635,0,488,7497,4027,536,712,538,5385,632,1052,11051,716,1306,473,16425,538,586,584,1594,665,473,538,492,539,490,2648,636,568,860,472,1594,0,777,489,828,1692,713,664,1019,633,2540,3067,492,489,780,475,716,812,1787,571,777,2060,636,858,537,475,2108,2826,4457,13018,569,6012,536,665,1305,1594,5131,778,1113,908,1451,475,716,586,584,3114,2218,666,1787,475,26968,586,3832,587,3369,571,570,536,1434,491,537,1116,824,584,635,569,15452,540,4955,537,3658,1048,2936,0,826,1209,472,570,633,492,476,1113,538,857,4460,1691,474,571,12187,2168,4570,905,1112,10264,15112,0,3993,776,665,491,633,488,538,1449,3931,474,826,858,713,584,540,3179,13577,2104,587,476,490,857,1433,1691,489,536,1018,537,1051,1451,825,40618,7065,666,10312]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel61_2_ok : checkWheel excList61 470 wheel61_2 wits61_2 = true := rfl

def wheel61_3 : List ℕ := [15811,16651,17071,17491,17701,17911,18121,19381]
set_option maxRecDepth 8000 in
def wits61_3 : List ℕ := [1096,2108,1932,540,13354,3116,538,2345,492,584,712,489,476,3688,491,488,2652,2825,2011,1193,476,489,8171,779,1017,666,812,2219,492,776,475,491,9897,859,536,1113,1386,571,472,568,1307,9209,1692,1576,827,780,3657,538,539,12971,714,712,12250,779,4168,2154,490,668,1209,1385,664,1452,1340,2010,714,1834,824,1112,572,6873,472,0,1100,473,4168,539,8392,1115,665,633,811,491,476,1340,537,2252,588,491,1210,572,713,906,779,1530,1115,476,588,1018,571,907,860,4169,666,712,1099,475,588,1788,472,859,0,489,3996,1209,1212,2508,4378,0,2266,1192,3660,492,571,568,491,1114,1017,1689,20169,664,38348,780,3176,812,587,536,540,857,1050,569,5274,572,633,2876,808,489,570,636,824,8155,1209,0,489,905,539,668,635,4187,3034,860,2347,472,571,539,1544,7977,1386,1912,7531,491,17770,538,475,569,712,568,1100,1192,16139,474,1257,488,1052,4332,809,716,2539,6489,1818,587,1051,472,1932,568,875,860,1691,1016,586,1532,474,1098,473,2456,537,825,492,2106,472,489,2170,491,812,715,2874,664,571,779,0,1530,2940,488,536,588,632,824,1049,571,859,667,904,1691,713,1547,860,825,4793,22555,1257,586,4939,489,539,666,713,2250,1016,636,586,540,7353,10457,23100,587,1834,777,666,874,1864,571,49595,586,1020,568,472,827,587,1115,1098,473,2010,1096,2537,489,536,569,540,809,7576,588,473,475,1306,39497,472,873,569,1786,2058,1016,472,2264,570,1529,572,489,904,668,858,472,3547,1339,1016,570,490,572,907,1052,1210,488,780,476,490,1434,2873,825,537,488,828,859,474,476,857,475,1594,472,568,1050,2780,1546,492,1212,475,905,635,584,3513,4376,491,540,856,539,714,1786,1308,8250,666,872,1193,7930,1579,905,667,1339,713,776,1209,31289,474,2984,635,569,872,873,15788,906,1100,539,568,2108,5224,872,716,584,1576,5756,2780,1691,714,570,488,1448,2009,568,810,490,2456,1308,1209,872,472,827,6714,5051,1867,634,3546,668,491,2651,588,1195,1546,490,568,808,1115,1448,537,1212,571,1913,572,491,1016,472,3736,876,6568,2874,473,538,1388,489,572,3657,828,0,540,636,473,635,2057,4025,1016,572,808,11612,634,635,3688,5864,2872,4456,1433,779,1112,904,540,633,474,875,586,475,665,712,488,588,824,536,540,3176,636,716,634,808,586,32154,1049,488,827,712,476,7100,2507,1308,908,632,568,1548,4186,490,7625,538,475,714,904,1834,21708,875,2058,1048,537,1593,1194,1386,713,1691,2264,572,476,491,6824,472,716,8264,474,570,664,1211,536,3707,0,712,2504,586,1052,1432,808,779,811,5387,585,1194,473,475,1579,1433,2250,714,825,13098,0,1196,490,3468,811,1016,571,3691,2936,1836,1545,667,5147,827,0,490,9370,569,779,492,2217,1547,474,826,1339,1115,825,0,715,1305,474,667,1194,571,714,713,872,536,1388,856,1195,38650,1112,473,665,4376,13979,634,569,1530,568,776,476]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel61_3_ok : checkWheel excList61 470 wheel61_3 wits61_3 = true := rfl

def wheel61_4 : List ℕ := [19801,20221,20431,21271,22111,22531,23581,24001]
set_option maxRecDepth 8000 in
def wits61_4 : List ℕ := [812,1052,6634,537,2010,2347,824,473,632,475,536,1115,472,779,488,4940,5818,2155,1788,475,825,1192,536,472,572,5144,5386,40027,5946,4938,584,1019,1593,1099,1547,588,776,488,1048,713,3592,1113,584,1436,715,537,476,1193,2250,9705,17048,489,714,809,536,570,475,1304,489,634,664,5610,873,4379,570,569,1529,9898,1017,3356,665,489,588,491,666,826,537,779,1930,538,476,571,1114,491,8265,8872,472,632,633,7433,571,586,569,859,809,474,2796,1210,908,1208,24091,1340,2456,1384,492,490,1050,2536,539,4857,664,2216,0,570,811,5418,908,473,777,3993,812,635,571,3210,809,584,492,536,587,17224,1434,1258,35947,8409,668,1449,812,492,475,873,664,585,539,3035,569,9548,716,2984,0,778,6616,2651,2490,5148,475,491,488,2060,570,585,5756,476,1016,2488,716,538,571,5275,569,474,712,476,636,539,860,586,904,1592,1784,473,3547,489,475,540,1308,1115,474,584,476,1593,777,5672,876,1020,2155,1787,569,572,472,8938,476,668,665,0,713,824,43148,585,1594,6474,1049,6568,1530,716,2490,568,1195,1048,716,588,778,2347,488,571,907,3033,632,572,568,540,2011,2940,4744,473,905,488,1433,571,0,636,779,1192,540,860,1114,588,3896,4026,1306,2492,569,809,632,473,811,2250,713,3448,776,666,824,1260,810,2060,636,474,808,2700,488,584,492,2010,908,587,475,0,492,476,713,3689,1097,904,1116,8731,1577,569,1260,635,475,779,874,908,588,472,540,488,1915,1435,492,586,633,1196,3897,587,12876,1691,808,571,1338,827,489,2168,1049,1577,810,668,2540,537,778,6634,1096,1052,489,569,712,666,476,633,472,859,13930,667,857,1099,568,714,906,632,3692,472,0,1052,6474,5387,668,1449,3594,568,1051,664,536,490,537,568,0,1192,715,1051,635,4552,826,1836,570,667,473,1434,632,636,1018,716,585,1194,2937,779,827,5864,489,9992,906,472,872,474,828,1306,2506,489,811,568,7820,491,779,584,714,476,1208,1928,16555,585,1432,1785,488,1017,2492,1195,1115,714,874,585,588,537,776,1819,538,1915,810,716,1097,1596,1258,2652,9450,10619,568,1112,475,1835,908,907,1548,1578,827,812,3273,475,778,472,825,14219,1833,1256,1785,5146,11992,472,490,16699,1532,9611,1017,860,540,489,5048,476,858,21689,859,1786,492,2538,633,634,491,19148,666,904,1834,1546,492,1592,474,714,25531,14264,10426,667,856,7978,571,537,15609,489,1098,475,780,808,1256,811,4619,22696,712,634,569,874,1257,4905,587,3354,2058,1193,473,1099,1546,585,492,472,1050,3898,539,2504,777,473,586,668,23275,1339,4506,6825,586,584,3065,2938,777,714,712,1018,828,10570,490,716,860,3464,1113,1259,712,873,584,1194,475,13258,5419,908,780,5227,810,1193,777,3064,2697,1211,4748,539,492,489,6056,3994,491,2459,1866,1050,1194,1548,810,538,777]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel61_4_ok : checkWheel excList61 470 wheel61_4 wits61_4 = true := rfl

def wheel61_5 : List ℕ := [24841,25891,26311,26731,28621,29041,29251,29461]
set_option maxRecDepth 8000 in
def wits61_5 : List ℕ := [587,1690,665,1580,635,489,811,570,3036,824,1115,859,777,668,632,1867,1692,568,2057,1018,1209,489,21689,536,812,570,473,1436,1100,588,860,3116,472,873,25499,586,492,568,1338,30827,778,474,1434,537,715,780,1578,1336,476,540,812,2937,34713,537,492,586,25496,491,2009,668,1545,587,2264,492,825,0,2008,4024,473,475,715,5752,540,812,2170,1433,538,810,7432,1099,634,10331,808,585,11416,540,908,568,4745,488,472,712,492,2506,856,476,489,538,2060,716,1194,1256,1308,4811,1100,587,588,570,539,828,5384,472,906,1817,474,2828,489,473,872,491,713,14888,712,474,4808,810,1020,491,537,538,587,570,2649,1832,1257,8828,665,536,1578,664,825,537,489,1338,3928,908,1307,1192,475,1867,490,472,668,777,476,537,26170,584,3065,472,1308,872,491,665,13786,5864,1785,538,539,1116,12344,810,572,587,636,824,10985,713,492,2156,872,586,1787,1387,826,585,3832,1017,540,1211,472,6090,668,1099,10427,1384,1338,568,540,873,1096,539,1529,2795,1530,475,1049,472,536,540,1052,1114,4698,1545,588,635,2267,476,1432,473,824,3066,7048,537,1435,14489,1113,776,588,904,712,8152,492,1196,3834,4697,585,475,1259,1932,1209,540,1545,1578,491,905,1339,667,825,777,587,5864,2248,9836,1546,474,811,3513,1017,568,6874,1100,490,664,472,2012,536,666,571,1209,475,828,2008,0,489,1818,1016,667,664,476,540,538,569,777,716,2777,584,778,2795,1340,588,1096,811,812,2056,1020,3832,1544,569,856,536,664,857,633,1017,860,6857,491,473,904,570,536,5913,7528,538,2268,489,1018,2216,1192,3692,3928,570,1816,1788,2826,538,476,780,715,810,716,16664,1548,1833,474,714,1932,475,488,667,664,588,716,490,474,1193,537,568,5817,713,712,811,876,4456,572,488,2875,1788,1097,1338,586,1048,714,634,1052,779,488,906,1194,873,635,3996,812,491,570,856,712,1434,1868,0,874,489,1115,474,491,488,777,1339,6872,2780,4185,635,664,587,2538,2651,473,25356,828,2169,584,538,634,568,7979,491,860,4329,1836,570,713,1832,474,1112,587,667,664,536,540,38890,2108,780,490,1547,2267,476,3513,5672,826,585,12348,490,14024,715,571,473,856,488,3353,1048,0,8313,2347,5274,1340,492,873,568,13866,1545,488,10460,1193,666,858,3995,1208,1580,1020,908,540,636,665,2152,538,490,585,0,491,666,473,1307,4936,635,488,1545,712,809,586,0,3512,539,905,588,8076,2779,568,1912,907,666,1116,571,875,1864,1193,568,536,489,29580,537,1530,812,10408,2489,569,636,1115,489,2248,1336,472,571,491,1528,586,584,572,3178,587,875,1308,714,586,572,536,1547,0,491,488,18666,2153,777,8266,5416,1113,572,8984,489,472,537,634,4027,826,475,825,6572,872,50219,538,3992,476,636,634,475,2057,571,858,1051,826,666,1832,3272,8155,20313,636,1020,635,1576,571,664,473,3449,475,585,472,1579,632,636,474,4072,571,476,536,473,1339]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel61_5_ok : checkWheel excList61 470 wheel61_5 wits61_5 = true := rfl

def wheel61 : List ℕ := wheel61_0 ++ wheel61_1 ++ wheel61_2 ++ wheel61_3 ++ wheel61_4 ++ wheel61_5
set_option maxRecDepth 8000 in
theorem wheel61_complete : (List.range 143).all (fun k => let r := 61 + 210 * k; wheel61.any (fun x => x == r) || mod11or13Kill r) = true := rfl

def excList121 : List ℕ := [30781,85381,88741,145021,185131,212851,451411,481021,481231,727561,852301,991531,1021561,1078681,1153021,1378561,1499521,1505611,1772101,2012971,2054131,2384461,2482741,2504791,2529361,2814541,3355081,3717751,3730561,4466191,4757041,4786861,4812481,5465791,5647861,6213391,6345481,6443551,6921511,7145161,7205851,7286701,7302241,7836271,7836481,8247241,8445271,8615791,8760061,9938581,10125061,10161601,10295161,10489201,11409841,11531011,11811361,11869531,11977891,12491971,12747121,12913231,14018881]
set_option maxRecDepth 8000 in
theorem excList121_in_specs : excList121.all (fun z => allExcSpecs.any (fun e => e.z == z)) = true := rfl

def wheel121_0 : List ℕ := [331,541,751,961,2221,2641,3061,3271]
set_option maxRecDepth 8000 in
def wits121_0 : List ℕ := [1048,4810,780,2984,4696,536,584,636,570,538,587,588,0,5290,1194,7626,812,571,1020,1788,585,667,664,1193,712,8108,4329,1050,584,0,473,539,570,1386,1098,6876,4953,37435,476,666,827,905,18138,489,634,3178,1017,536,828,473,492,666,1116,3658,572,778,715,633,716,904,490,1097,15611,15212,473,2988,0,540,2488,634,1193,1387,474,1098,586,571,488,0,0,0,667,2056,488,7768,536,540,538,664,4187,716,666,536,808,1100,1388,585,633,1820,474,2648,828,540,20937,538,858,1211,472,1209,491,712,907,473,1308,1114,4617,876,1785,777,4747,1338,1532,714,490,540,3994,2168,808,1531,3515,57707,3353,473,587,4569,632,1050,52796,537,809,538,872,476,475,68652,811,571,0,635,1435,0,475,2171,779,2540,472,586,572,5146,1820,540,490,29867,2696,491,777,714,488,666,586,779,824,1052,1864,1432,491,488,1530,1449,6618,571,8506,712,876,1018,632,1819,1258,1450,1114,572,568,472,1194,1865,474,1051,1786,571,810,667,11995,1531,588,2778,904,905,857,1099,860,1050,568,1194,585,588,3689,2697,536,778,1050,2492,3352,0,1451,1688,2458,4859,1097,22139,475,572,633,635,0,1307,716,476,827,540,491,1259,572,1210,2106,1388,3692,473,489,715,2873,536,569,666,537,585,492,473,906,876,858,3689,872,6010,538,33420,633,860,4505,779,491,714,1594,488,474,569,538,1113,780,1049,587,1258,15211,2219,1116,20411,856,1595,571,492,538,3115,587,488,666,715,474,3690,2875,810,635,1114,492,586,713,585,1112,1050,475,1818,636,634,489,907,491,5754,473,3033,664,1596,828,906,489,636,716,0,1192,588,6058,810,712,18249,1307,1433,4812,1196,537,473,584,569,777,1019,3514,1336,16216,2266,476,491,539,570,715,588,476,5418,536,824,1530,492,569,1435,2251,827,5128,475,1052,3896,6616,7931,0,537,1530,475,474,906,536,8504,811,585,490,780,571,6491,572,568,636,634,1112,587,2107,489,9499,668,571,491,1304,9451,568,1257,540,492,537,1308,666,491,856,488,1595,568,586,472,1212,16699,1336,2154,12347,476,875,1016,1384,812,5531,540,1304,472,908,586,809,474,588,2826,873,1548,1018,1339,8747,474,476,586,473,2217,633,587,1115,4568,492,859,7016,2776,636,1099,2792,634,1434,584,473,1820,570,540,1305,4027,827,7771,858,808,8778,8488,539,11916,10619,780,489,632,1449,536,472,570,474,1259,808,473,811,490,1112,3036,668,2507,1545,714,1820,572,491,778,811,476,571,824,489,1449,17896,5228,857,476,3208,1305,1115,537,5912,5417,539,587,568,858,872,2171,1308,476,6857,475,859,2154,1833,1451,472,875,780,568,664,2506,491,876,472,536,1436,1049,4906,779,16234,1019,1099,489,715,586,8731,667,2265,1595,1336,1929,8395,492,475,584,665,664,536,3368,489,7978,569,810,586,9900,492,2219,537,571,716,570,825,873,488,1690,1193,712,636,472,667,570,1116,1052,666,776,780,489,1051,1692,633,2827,473]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel121_0_ok : checkWheel excList121 470 wheel121_0 wits121_0 = true := rfl

def wheel121_1 : List ℕ := [4111,4951,5371,6421,6841,7681,8731,9151]
set_option maxRecDepth 8000 in
def wits121_1 : List ℕ := [666,1260,2796,475,569,1531,490,0,1865,632,585,2172,475,1836,7867,666,5179,570,569,490,857,473,634,664,1386,490,666,1049,584,572,1547,22747,3116,475,635,1448,908,536,571,537,1114,3176,2346,585,588,1865,632,476,489,571,475,1688,1019,2792,472,1115,7627,5865,8248,472,812,474,4169,859,1099,780,633,1098,474,572,0,1048,570,12394,475,536,632,489,635,1531,1450,1099,1258,2107,7289,570,666,492,2345,1385,1196,635,827,3593,473,1914,15832,1048,586,490,1019,2267,537,666,474,906,1336,777,811,668,492,490,712,4505,540,0,572,3832,1578,14892,2825,636,1592,811,712,473,585,1194,7628,0,1211,7529,39947,1788,2504,632,810,633,571,539,492,2249,1434,4697,10316,1052,537,1578,490,809,779,570,476,2008,776,11770,492,475,664,2010,2826,3514,1595,488,5180,6092,905,1097,857,489,2251,488,12968,716,11193,490,635,568,778,474,3116,475,857,776,571,472,1434,1531,473,490,537,489,875,1433,1338,476,632,584,475,536,538,539,777,2170,473,826,1594,5128,492,586,633,6296,828,4940,587,811,904,777,1114,3737,570,539,1016,15308,2987,858,3896,666,490,634,539,2345,1386,1817,776,812,1018,584,475,9608,570,585,588,1016,777,668,874,664,540,1048,1868,636,7050,568,1532,473,1531,472,859,1196,473,489,568,2779,1788,537,3209,664,473,489,568,3835,488,828,537,538,712,492,876,584,665,489,570,4812,667,2459,1544,572,1530,540,1192,474,1820,476,569,0,572,712,587,1017,1096,7528,490,2492,474,716,491,0,475,904,536,780,2873,539,0,1868,474,489,828,4170,2347,858,2344,569,584,1098,3900,1257,1304,492,588,1196,906,488,12904,19146,584,667,778,4508,3352,476,3929,6616,1434,0,15899,809,59339,540,5611,12810,475,21273,1019,2536,476,6092,538,1785,488,66332,1016,2010,472,634,825,11276,1688,571,779,538,28905,1820,489,1816,810,1545,17051,2154,4793,713,6088,777,1019,3066,472,2824,588,476,636,633,1257,492,1531,537,5532,4457,858,1340,1308,570,25674,0,490,634,2012,1436,2344,812,810,872,1096,2010,472,875,2780,1193,586,825,492,1914,6297,714,810,632,636,664,777,2267,875,1016,9448,1452,779,3177,568,0,714,636,1257,571,1451,1019,536,540,537,588,1816,664,3212,474,476,6059,475,491,585,827,2057,635,778,5386,584,491,3449,488,587,1529,539,474,1578,489,665,826,586,568,536,857,537,860,713,475,38012,491,9227,5128,1836,22137,1450,587,475,714,491,828,873,537,587,588,1432,777,0,2012,586,538,2252,587,585,472,474,476,492,12668,3593,1116,636,712,778,536,492,1784,778,1836,808,3545,587,492,569,537,780,1194,858,1211,472,664,824,585,856,714,6300,11464,1049,472,3180,826,2457,0,809,475,3928,474,875,636,634,536,4184,12777,667,664,472,1049,473,491,2986,634,539,856,26587,490,13868,473,860,1386,810,537,636,635,20876,712,828,1016,572,568,489,665,9708,776]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel121_1_ok : checkWheel excList121 470 wheel121_1 wits121_1 = true := rfl

def wheel121_2 : List ℕ := [9571,11461,11881,12091,12301,14191,14401,14611]
set_option maxRecDepth 8000 in
def wits121_2 : List ℕ := [2170,492,664,826,2779,476,536,1114,539,636,492,1596,715,23708,778,4553,4955,4952,826,472,1100,489,474,1306,491,572,585,1689,1114,3545,13338,570,572,1594,536,665,856,905,1547,539,5274,1930,42378,779,712,585,668,1449,489,1052,1530,715,1336,472,2696,476,0,14312,475,490,1097,572,856,667,588,0,476,1019,5224,3548,570,586,2250,492,490,1260,7097,633,634,9306,571,5179,1051,3065,2058,538,713,490,4380,491,810,488,9370,1260,1435,476,570,827,2251,2875,472,587,1307,474,779,476,0,489,1528,636,633,860,808,1593,1544,537,5529,715,812,472,810,540,3512,473,587,588,489,713,873,1195,827,474,0,476,828,2697,568,876,5468,1050,538,539,811,1304,488,7097,1112,571,665,569,476,584,2699,1594,588,570,490,536,540,572,873,2876,2218,584,777,1194,571,489,7864,4810,488,876,632,776,908,1692,666,476,571,2348,1339,874,492,1450,667,536,475,588,570,2794,1305,859,826,568,11898,1579,1195,476,1817,665,489,538,712,11466,860,664,1097,1385,0,584,0,4856,1546,12427,714,2153,872,474,584,1096,0,1832,2490,6011,492,1020,540,491,1193,1338,859,6636,572,586,568,8154,2698,585,1099,3707,476,2011,4744,540,636,1097,475,537,571,538,539,472,812,490,667,1339,587,536,571,492,569,1020,473,633,778,2348,588,40697,540,876,3929,492,472,489,474,6489,584,570,585,0,1017,489,3032,665,1210,474,667,634,808,584,475,571,778,0,474,825,473,475,633,492,539,1195,568,474,808,1099,811,1115,10235,826,490,570,568,473,666,2792,1448,874,1579,1050,876,539,489,778,2252,491,16428,2872,1338,17947,4572,2490,713,1208,570,475,569,2828,572,2220,778,812,1017,908,1112,907,1340,712,490,876,1096,812,859,632,1020,1576,489,1384,540,1211,4569,1260,588,1545,1579,873,540,1388,714,10938,472,2252,2794,634,635,1689,1914,584,1209,572,3448,1195,859,714,473,632,536,634,635,31451,539,570,474,858,588,1816,2105,3068,634,856,1337,715,488,3658,587,1100,1434,490,538,874,1193,473,666,1529,811,585,4859,1097,856,8936,1304,5528,4696,857,540,1388,666,585,490,906,714,3034,473,1098,1195,540,2873,824,715,490,571,857,1196,666,476,2008,475,1530,668,808,3176,825,3836,585,2105,1048,489,713,3369,473,570,2776,488,1097,779,1692,18968,7068,828,537,5676,488,1868,1547,857,1834,713,472,0,489,632,538,1096,475,874,712,4552,540,1049,3356,1336,908,874,474,572,665,13306,1337,1787,777,1338,8697,875,5419,1786,1096,1211,537,664,1208,488,475,569,2536,1052,777,572,540,0,1016,779,1306,488,13595,632,572,568,1049,2011,5276,857,491,473,5227,475,492,3548,5818,2346,907,1017,585,1100,860,872,632,634,1384,6570,472,1434]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel121_2_ok : checkWheel excList121 470 wheel121_2 wits121_2 = true := rfl

def wheel121_3 : List ℕ := [14821,16711,16921,17131,19021,19441,20281,21331]
set_option maxRecDepth 8000 in
def wits121_3 : List ℕ := [810,1048,712,2488,2154,24955,905,1256,475,667,811,3448,585,1388,857,666,636,778,873,570,3833,6091,474,587,715,633,1210,14314,17224,1448,1834,4744,4379,1532,588,2009,1017,716,633,635,1596,538,1260,1593,585,8156,3464,490,1052,11193,1546,1020,632,476,2777,1208,488,585,1580,7016,476,571,634,876,539,472,716,3834,908,1097,474,2539,1018,1052,665,536,2540,713,812,1256,1016,1835,476,1211,1210,904,632,664,536,875,776,3737,1544,713,491,569,1451,568,636,633,537,4697,491,780,570,714,712,572,1211,536,490,1339,538,664,2508,716,1116,1114,472,474,857,537,712,491,1099,24395,472,2940,715,2697,1196,569,476,3832,572,584,4332,665,664,536,715,1016,568,4072,810,2216,632,3546,1529,570,859,905,2537,4905,1258,475,3034,571,570,632,492,585,1528,1210,491,3355,1531,492,1018,489,476,1691,1452,1016,809,857,1434,873,2459,489,2168,1097,1339,712,4904,904,584,473,539,2792,824,907,1017,474,2796,712,475,2218,14025,2249,634,2347,1211,857,1912,828,2152,569,1099,539,490,585,858,1048,5467,540,3274,905,570,19737,3272,3707,1691,874,3737,537,572,826,539,7627,1436,3656,1868,8696,1019,1529,636,665,633,1836,572,907,492,859,37435,2347,1114,2219,667,34715,779,716,0,2155,1596,488,536,714,571,587,538,1016,568,10458,474,1049,1531,1384,3450,11868,475,7579,1913,584,2216,492,537,4794,587,473,4188,713,712,667,586,584,2537,571,569,587,488,668,825,490,1864,572,489,2266,636,809,904,1017,492,716,476,585,1339,475,1529,1834,15208,666,472,8248,490,474,584,668,2060,777,15466,808,490,632,633,828,539,668,30778,6635,2220,4380,0,1788,489,2348,636,584,811,778,569,6472,585,1835,716,2828,1833,1097,858,778,489,1816,827,872,10265,715,492,536,9900,2106,1113,1434,4810,15835,1050,472,8876,876,491,473,1339,11849,872,1098,14219,491,1689,635,2507,714,809,14984,3995,1832,780,1256,476,14987,0,827,1019,572,632,633,635,1784,810,858,473,475,874,1048,16217,4697,905,906,572,584,857,585,538,475,15451,29914,714,3065,1577,490,3449,2267,1692,780,7096,1385,1545,586,875,492,5418,538,539,2105,472,488,7292,858,536,492,0,1930,859,635,1689,8108,3450,875,860,475,540,586,1339,472,2060,7528,5224,488,2216,859,1051,1307,1336,3688,539,488,569,2828,492,3209,3592,537,1929,569,475,857,1545,633,635,3544,809,1531,828,1016,587,476,473,2460,475,860,490,1113,472,572,568,777,1019,1113,860,779,586,474,6010,489,1099,1546,633,488,810,6012,712,572,473,28331,3659,2488,776,828,2936,714,6379,778,587,2251,474,1580,476,572,664,1017,1864,3180,1340,1097,872,2250,0,778,489,475,809,488,474,780,828,777,491,12184,472,636,810,20411,665,492,473,1113,1385,489,539,588,491,904,3179,572,1928,1211,632]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel121_3_ok : checkWheel excList121 470 wheel121_3 wits121_3 = true := rfl

def wheel121_4 : List ℕ := [21751,22591,23011,24061,24901,25321,25741,25951]
set_option maxRecDepth 8000 in
def wits121_4 : List ℕ := [571,3995,3066,858,537,474,714,2152,15612,3465,587,10424,0,1434,472,668,0,1432,17707,539,488,713,0,858,492,2104,632,633,1212,13592,3929,490,2250,585,588,50172,778,539,634,635,828,812,857,587,8744,9785,1545,17915,827,635,778,1050,489,779,715,1452,587,488,1531,1051,537,1450,476,14584,475,809,668,827,2011,474,492,2491,570,473,568,635,715,2988,859,588,1113,1307,1098,8729,1595,636,635,2345,1112,1916,1578,536,491,474,584,635,476,1867,5276,776,3274,472,489,3932,1691,633,539,1211,1018,490,6379,664,476,1115,907,475,537,825,586,538,1929,633,714,712,587,1528,491,1116,1258,5756,50171,586,827,489,10984,588,571,1580,1305,21596,1052,1114,537,539,1816,904,488,474,571,2650,667,2156,5866,1864,1195,633,536,572,538,13353,664,1096,860,3275,1259,1531,13336,858,668,474,1578,876,536,780,540,489,8076,634,474,714,777,476,1384,3176,808,1196,665,1304,826,3179,7067,488,776,10552,492,2460,809,860,872,1339,4170,875,1116,587,666,633,2153,474,2154,539,826,666,633,634,4169,1451,8556,489,571,2874,1913,572,488,538,780,1308,874,588,0,476,2696,473,4792,1576,572,472,3596,2697,1112,636,633,491,907,1435,488,540,1819,1113,476,810,5147,904,491,873,537,811,569,2780,27690,3180,474,572,1099,7432,777,2056,588,779,571,490,476,473,906,1450,2011,2108,5467,875,1192,474,1592,632,569,1819,809,28089,47628,489,0,4858,872,2010,540,488,1212,2268,492,2056,1052,2344,860,1192,4331,1449,572,540,537,665,5676,633,714,1545,808,859,9849,2459,1304,1434,779,1112,2217,827,476,10408,714,473,2266,1548,492,539,824,15016,2218,1114,5944,812,6298,713,488,27689,475,1209,1208,0,665,632,536,476,585,473,488,712,1387,492,571,570,633,474,828,475,587,1112,0,0,1115,777,4568,1432,856,473,492,490,1020,536,540,1098,2538,1340,570,1308,1593,492,30155,1257,1688,472,6187,571,665,9848,572,5914,1020,489,4076,585,538,1592,492,489,907,587,713,712,570,1452,1593,634,584,1260,5176,473,585,666,570,873,476,584,536,11913,1528,569,16714,809,491,714,712,536,475,636,715,824,3739,1195,1817,632,633,876,1931,571,587,5178,2008,858,905,1304,2267,473,490,15898,1691,489,2649,472,1052,569,588,713,9224,14648,1339,1051,489,811,473,536,712,857,632,586,474,492,811,489,43146,714,1691,4748,2540,7772,42428,572,1866,491,538,907,488,15948,872,3465,489,905,587,538,1308,1194,1339,664,473,584,1692,5049,1256,6907,476,540,872,808,586,491,472,6906,587,1209,1208,490,473,904,491,633,472,1016,2344,2938,476,872,6635,2457,2795,568,1336,668,634,1340,489,571,1209,491,5466,2152,476,872,586,3992,1115,475,1338,587,540,488,537,538,1048,666,584,1100,0,585,571,873,667,712,489,3464,1692,810,584,779]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel121_4_ok : checkWheel excList121 470 wheel121_4 wits121_4 = true := rfl

def wheel121_5 : List ℕ := [27211,27631,28051,28261,28471,28681,29521,29941]
set_option maxRecDepth 8000 in
def wits121_5 : List ℕ := [1576,1337,2492,586,860,4555,632,634,0,3596,811,572,489,873,4377,1448,827,1384,3064,2828,632,636,7980,810,1819,472,1016,1912,6856,664,713,11912,1930,0,491,473,5915,1816,2059,1020,824,492,536,540,712,474,587,588,0,572,3738,1436,474,667,476,571,666,636,572,2219,1193,490,3448,776,780,537,2012,777,1114,1385,668,1690,2172,10553,0,1115,571,475,6620,572,568,715,488,1819,665,857,714,712,1017,568,780,8826,715,538,2057,3832,569,664,491,4697,4458,488,1338,4618,1386,57948,2792,491,540,1306,1258,778,859,634,2153,2508,857,1099,776,475,780,3466,536,1785,492,3547,1192,476,635,1594,570,1112,1448,827,489,3176,1787,1336,1099,475,537,905,713,1193,1306,488,636,635,1784,1448,0,2648,569,491,472,1532,776,571,489,1433,572,827,12570,2986,667,492,2460,2940,570,874,13577,2153,4459,904,716,0,1913,536,1833,826,779,875,476,2504,1116,1531,585,472,1340,1212,1018,536,664,2988,476,538,473,475,872,6300,1048,2156,1385,828,2650,716,633,634,1788,491,6634,712,1528,588,4937,666,3452,1912,1112,1051,2345,1020,664,1690,1532,2155,2011,1308,874,491,1052,2252,667,7354,632,1930,1210,875,473,492,1305,587,489,2056,1835,488,23339,1116,473,2988,1050,1576,1098,587,4859,474,540,476,1020,808,538,571,1209,716,11868,1547,585,588,474,1450,25099,665,538,1052,904,569,1308,8412,778,475,490,1195,825,7097,905,8312,876,5388,1819,587,492,714,473,907,3356,856,4332,1592,537,716,476,570,667,906,491,632,636,1548,666,5755,1097,5132,668,10328,569,667,8075,10220,1784,828,537,2489,2825,876,1434,0,1339,570,588,1931,1387,667,664,908,2779,635,586,539,1436,7050,572,492,490,475,489,780,0,8508,873,1306,666,570,476,2796,809,569,1576,536,472,491,874,539,2059,474,0,1306,537,8872,828,4696,780,812,857,810,1196,571,632,16892,568,584,4700,537,876,4072,488,5288,5528,3176,476,7291,1593,475,825,2699,0,2012,12540,0,2011,1928,475,633,11272,856,490,0,491,2986,632,586,538,634,588,4747,716,1196,1580,568,474,4168,476,2697,14939,876,3931,1018,1192,858,16508,476,475,908,2537,588,490,7019,811,636,584,2008,1916,1339,585,2265,536,716,856,2540,1114,569,3658,712,19580,540,3706,1385,2105,538,46955,1931,2539,1308,14936,2505,1115,1049,1452,1096,1212,539,472,4076,876,1435,6587,1580,539,11419,0,490,474,2218,475,11912,0,568,536,716,11196,490,1210,905,1208,1434,1784,714,636,475,538,1593,827,904,472,825,1211,776,491,1577,476,1052,569,1545,2458,634,635,712,860,9209,779,473,715,1020,2460,780,1913,491,27115,1112,810,1576,1210,1050,537,489,538,1449,54635,584,632,475,713,712,824,810,586,7977,5418,490,55692,667,664,825,714,1051,20395,584,1098,1384,6713,3032,1020,2458,489,632,569,568,776,666,1257,52426,1689,571]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checkWheel121_5_ok : checkWheel excList121 470 wheel121_5 wits121_5 = true := rfl

def wheel121 : List ℕ := wheel121_0 ++ wheel121_1 ++ wheel121_2 ++ wheel121_3 ++ wheel121_4 ++ wheel121_5
set_option maxRecDepth 8000 in
theorem wheel121_complete : (List.range 143).all (fun k => let r := 121 + 210 * k; wheel121.any (fun x => x == r) || mod11or13Kill r) = true := rfl

lemma exc_mem_specs {excs : List ℕ}
    (hok : excs.all (fun z => allExcSpecs.any (fun e => e.z == z)) = true)
    {z : ℕ} (hz : z ∈ excs) : ∃ e ∈ allExcSpecs, e.z = z := by
  have h := List.all_eq_true.mp hok z hz
  obtain ⟨e, he, hez⟩ := List.any_eq_true.mp h
  exact ⟨e, he, beq_iff_eq.mp hez⟩

lemma wheel_class_sound {base Q : ℕ} {excs w0 w1 w2 w3 w4 w5 : List ℕ}
    (hbase : 1 ≤ base ∧ base < 210)
    (hexc : excs.all (fun z => allExcSpecs.any (fun e => e.z == z)) = true)
    (hcomp : (List.range 143).all (fun k => let r := base + 210 * k; (w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5).any (fun x => x == r) || mod11or13Kill r) = true)
    (h0 : ∀ r ∈ w0, ∀ i < Q, (r + 30030 * i).Prime → 25000 ≤ r + 30030 * i → isKilled4 (r + 30030 * i) ∨ (r + 30030 * i) ∈ excs)
    (h1 : ∀ r ∈ w1, ∀ i < Q, (r + 30030 * i).Prime → 25000 ≤ r + 30030 * i → isKilled4 (r + 30030 * i) ∨ (r + 30030 * i) ∈ excs)
    (h2 : ∀ r ∈ w2, ∀ i < Q, (r + 30030 * i).Prime → 25000 ≤ r + 30030 * i → isKilled4 (r + 30030 * i) ∨ (r + 30030 * i) ∈ excs)
    (h3 : ∀ r ∈ w3, ∀ i < Q, (r + 30030 * i).Prime → 25000 ≤ r + 30030 * i → isKilled4 (r + 30030 * i) ∨ (r + 30030 * i) ∈ excs)
    (h4 : ∀ r ∈ w4, ∀ i < Q, (r + 30030 * i).Prime → 25000 ≤ r + 30030 * i → isKilled4 (r + 30030 * i) ∨ (r + 30030 * i) ∈ excs)
    (h5 : ∀ r ∈ w5, ∀ i < Q, (r + 30030 * i).Prime → 25000 ≤ r + 30030 * i → isKilled4 (r + 30030 * i) ∨ (r + 30030 * i) ∈ excs)
    {z : ℕ} (hz : z.Prime) (hz25 : 25000 ≤ z) (h210 : z % 210 = base) (hlt : z < 30030 * Q) :
    isKilled4 z ∨ ∃ e ∈ allExcSpecs, e.z = z := by
  set r := z % 30030
  set i := z / 30030
  have hzi : r + 30030 * i = z := by
    have := Nat.div_add_mod z 30030; omega
  have hiQ : i < Q := by omega
  have hrlt : r < 30030 := Nat.mod_lt z (by decide)
  have hr210 : r % 210 = base := by omega
  set k := r / 210
  have hk143 : k < 143 := by omega
  have hr_eq : base + 210 * k = r := by
    have := Nat.div_add_mod r 210; omega
  have hchk := List.all_eq_true.mp hcomp k (List.mem_range.mpr hk143)
  dsimp only at hchk
  rw [hr_eq] at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with hmem | hkill
  · obtain ⟨x, hx, hxr⟩ := List.any_eq_true.mp hmem
    have hrm : r ∈ w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 := (beq_iff_eq.mp hxr) ▸ hx
    have hres : isKilled4 z ∨ z ∈ excs := by
      simp only [List.mem_append] at hrm
      rcases hrm with (((((hm | hm) | hm) | hm) | hm) | hm)
      · have h := h0 r hm i hiQ; rw [hzi] at h; exact h hz hz25
      · have h := h1 r hm i hiQ; rw [hzi] at h; exact h hz hz25
      · have h := h2 r hm i hiQ; rw [hzi] at h; exact h hz hz25
      · have h := h3 r hm i hiQ; rw [hzi] at h; exact h hz hz25
      · have h := h4 r hm i hiQ; rw [hzi] at h; exact h hz hz25
      · have h := h5 r hm i hiQ; rw [hzi] at h; exact h hz hz25
    rcases hres with hk | he
    · exact Or.inl hk
    · exact Or.inr (exc_mem_specs hexc he)
  · exact Or.inl (mod11or13Kill_sound hz hz25 (by omega) hkill)

theorem sieve_class_31_61_16 {z : ℕ} (hz : z.Prime) (hz25 : 25000 ≤ z)
    (hcls : (z % 105 = 31 ∧ z < 21021000) ∨ ((z % 105 = 61 ∨ z % 105 = 16) ∧ z < 14114100)) :
    (¬ (2 * z - 1).Prime ∨ ¬ (8 * z - 1).Prime ∨ ¬ (4 * z - 3).Prime ∨ ¬ (8 * z - 7).Prime) ∨
      ∃ e ∈ allExcSpecs, e.z = z := by
  have hzodd : z % 2 = 1 := by
    rcases hz.eq_two_or_odd with rfl | h
    · omega
    · exact h
  rcases hcls with ⟨h31, hlt⟩ | ⟨h61 | h16, hlt⟩
  · exact wheel_class_sound (base := 31) (Q := 700) (by decide) excList31_in_specs wheel31_complete
      (checkWheel_sound _ _ _ _ checkWheel31_0_ok)
      (checkWheel_sound _ _ _ _ checkWheel31_1_ok)
      (checkWheel_sound _ _ _ _ checkWheel31_2_ok)
      (checkWheel_sound _ _ _ _ checkWheel31_3_ok)
      (checkWheel_sound _ _ _ _ checkWheel31_4_ok)
      (checkWheel_sound _ _ _ _ checkWheel31_5_ok)
      hz hz25 (by omega) (by omega)
  · exact wheel_class_sound (base := 61) (Q := 470) (by decide) excList61_in_specs wheel61_complete
      (checkWheel_sound _ _ _ _ checkWheel61_0_ok)
      (checkWheel_sound _ _ _ _ checkWheel61_1_ok)
      (checkWheel_sound _ _ _ _ checkWheel61_2_ok)
      (checkWheel_sound _ _ _ _ checkWheel61_3_ok)
      (checkWheel_sound _ _ _ _ checkWheel61_4_ok)
      (checkWheel_sound _ _ _ _ checkWheel61_5_ok)
      hz hz25 (by omega) (by omega)
  · exact wheel_class_sound (base := 121) (Q := 470) (by decide) excList121_in_specs wheel121_complete
      (checkWheel_sound _ _ _ _ checkWheel121_0_ok)
      (checkWheel_sound _ _ _ _ checkWheel121_1_ok)
      (checkWheel_sound _ _ _ _ checkWheel121_2_ok)
      (checkWheel_sound _ _ _ _ checkWheel121_3_ok)
      (checkWheel_sound _ _ _ _ checkWheel121_4_ok)
      (checkWheel_sound _ _ _ _ checkWheel121_5_ok)
      hz hz25 (by omega) (by omega)


-- Exception excess tables (scaled by 10^12) for Case A and Case B
def excANat (z : ℕ) : ℕ :=
  match z with
  | 212851 => 195939
  | 451411 => 130617
  | 588871 => 77351
  | 891481 => 52768
  | 1287541 => 59001
  | 2131141 => 15959
  | 2240941 => 10250
  | 2680261 => 8998
  | 4481881 => 4990
  | _ => 0

def excBNat (z : ℕ) : ℕ :=
  match z with
  | 212851 => 10707
  | 451411 => 44699
  | 588871 => 12117
  | 891481 => 10592
  | 1287541 => 30627
  | _ => 0

def excASet : Finset ℕ :=
  {212851, 451411, 588871, 891481, 1287541, 2131141, 2240941, 2680261, 4481881}

def excBSet : Finset ℕ :=
  {212851, 451411, 588871, 891481, 1287541}

def checkExcCap (e : ExcSpec) : Bool :=
  if e.z == 35311 then
    e.cap <= 1115218
  else
    e.cap * 3055000000 <= 3311620000000000 + 26700000 * e.z + excANat e.z * 3055 * e.z &&
    e.cap * 8085000000 <= 9087540000000000 + 48890000 * e.z + excBNat e.z * 8085 * e.z

theorem allExcSpecs_caps_ok : allExcSpecs.all checkExcCap = true := by
  simp only [allExcSpecs, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rfl

lemma excSpec_bound_A {e : ExcSpec} (he : e ∈ allExcSpecs) (hpos : 0 < e.z) (hn35 : e.z ≠ 35311) :
    (e.cap : ℚ) / (1000000 * (e.z : ℚ)) ≤
      (1084 : ℚ) / (1000 * (e.z : ℚ)) + 267 / 30550000000 + (excANat e.z : ℚ) / 1000000000000 := by
  have h := List.all_eq_true.mp allExcSpecs_caps_ok e he
  unfold checkExcCap at h
  have hne : (e.z == 35311) = false := beq_false_of_ne hn35
  rw [hne] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq : (e.cap : ℚ) * 3055000000 ≤
      3311620000000000 + 26700000 * (e.z : ℚ) + (excANat e.z : ℚ) * 3055 * (e.z : ℚ) := by
    exact_mod_cast h.1
  have hzp : (0 : ℚ) < e.z := by exact_mod_cast hpos
  rw [div_le_iff₀ (by positivity)]
  have heq : ((1084 : ℚ) / (1000 * (e.z : ℚ)) + 267 / 30550000000 +
      (excANat e.z : ℚ) / 1000000000000) * (1000000 * (e.z : ℚ)) =
      (3311620000000000 + 26700000 * (e.z : ℚ) + (excANat e.z : ℚ) * 3055 * (e.z : ℚ)) / 3055000000 := by
    field_simp; ring
  rw [heq, le_div_iff₀ (by norm_num)]
  exact hq

lemma excSpec_bound_B {e : ExcSpec} (he : e ∈ allExcSpecs) (hpos : 0 < e.z) (hn35 : e.z ≠ 35311) :
    (e.cap : ℚ) / (1000000 * (e.z : ℚ)) ≤
      (1124 : ℚ) / (1000 * (e.z : ℚ)) + 4889 / 808500000000 + (excBNat e.z : ℚ) / 1000000000000 := by
  have h := List.all_eq_true.mp allExcSpecs_caps_ok e he
  unfold checkExcCap at h
  have hne : (e.z == 35311) = false := beq_false_of_ne hn35
  rw [hne] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq : (e.cap : ℚ) * 8085000000 ≤
      9087540000000000 + 48890000 * (e.z : ℚ) + (excBNat e.z : ℚ) * 8085 * (e.z : ℚ) := by
    exact_mod_cast h.2
  have hzp : (0 : ℚ) < e.z := by exact_mod_cast hpos
  rw [div_le_iff₀ (by positivity)]
  have heq : ((1124 : ℚ) / (1000 * (e.z : ℚ)) + 4889 / 808500000000 +
      (excBNat e.z : ℚ) / 1000000000000) * (1000000 * (e.z : ℚ)) =
      (9087540000000000 + 48890000 * (e.z : ℚ) + (excBNat e.z : ℚ) * 8085 * (e.z : ℚ)) / 8085000000 := by
    field_simp; ring
  rw [heq, le_div_iff₀ (by norm_num)]
  exact hq

lemma excSpec_bound_35311 {e : ExcSpec} (he : e ∈ allExcSpecs) (h35 : e.z = 35311) :
    e.cap ≤ 1115218 := by
  have h := List.all_eq_true.mp allExcSpecs_caps_ok e he
  unfold checkExcCap at h
  rw [h35] at h
  simpa using h

-- Composite S-smooth reciprocal sum bound: ∑_{u ∈ Uout} 1/u ≤ 1 / 300000000
lemma sum_U_out_le {S Uout : Finset ℕ} (hS : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hdisj : Disjoint S Uout)
    (hU : ∀ u ∈ Uout, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ 1 / 300000000 := by
  have hprod : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + 1 / 24999 :=
    prod_recip_25000 (fun z hz => (hS z hz).2) hthin
  have h1SU : 1 ∉ S ∪ Uout := by
    intro h1
    rcases Finset.mem_union.mp h1 with h1S | h1U
    · have := (hS 1 h1S).2; omega
    · exact (hU 1 h1U).2.1 rfl
  have hsmooth : 1 + ∑ z ∈ S, (1 / (z : ℚ)) + ∑ u ∈ Uout, (1 / (u : ℚ)) ≤
      ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) := by
    have hs := smooth_recip S (fun z hz => (hS z hz).1) (insert 1 (S ∪ Uout)) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hr.two_le; omega)⟩
      · rcases Finset.mem_union.mp hu' with huS | huU
        · exact ⟨(hS u huS).1.ne_zero, fun r hr hd => by
            rwa [(Nat.prime_dvd_prime_iff_eq hr (hS u huS).1).mp hd]⟩
        · exact ⟨(hU u huU).1, (hU u huU).2.2⟩)
    rw [Finset.sum_insert h1SU, Finset.sum_union hdisj] at hs
    simp only [Nat.cast_one, div_one] at hs
    linarith
  have hprod_eq : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) = ∏ z ∈ S, (1 + 1 / ((z : ℚ) - 1)) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hS z hz).2
    have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
    field_simp; ring
  set s : ℚ := ∑ z ∈ S, (1 / ((z : ℚ) - 1))
  have ha_nn : ∀ z ∈ S, (0 : ℚ) ≤ 1 / ((z : ℚ) - 1) := fun z hz => by
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hS z hz).2
    exact div_nonneg zero_le_one (by linarith)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg ha_nn
  have hs_le : s ≤ 1 / 24999 := by
    have hlow := one_add_sum_le_prod S (fun z => 1 / ((z : ℚ) - 1)) ha_nn
    rw [← hprod_eq] at hlow; linarith
  have hprod_up : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 / (1 - s) := by
    rw [hprod_eq]
    exact prod_one_add_le_inv_one_sub S (fun z => 1 / ((z : ℚ) - 1)) ha_nn (by linarith)
  have hdiff : s - ∑ z ∈ S, (1 / (z : ℚ)) ≤ s / 25000 := by
    have hsub : s - ∑ z ∈ S, (1 / (z : ℚ)) = ∑ z ∈ S, (1 / ((z : ℚ) - 1) - 1 / (z : ℚ)) := by
      rw [Finset.sum_sub_distrib]
    rw [hsub, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hS z hz).2
    have e : 1 / ((z : ℚ) - 1) - 1 / (z : ℚ) = 1 / ((z : ℚ) - 1) * (1 / (z : ℚ)) := by
      have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
      have hz0 : (z : ℚ) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    have h1 : 1 / (z : ℚ) ≤ (25000 : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hz'
    exact mul_le_mul_of_nonneg_left h1 (ha_nn z hz)
  have hinv : 1 / (1 - s) - 1 - s = s * s / (1 - s) := by
    have hs1 : (1 : ℚ) - s ≠ 0 := by linarith
    field_simp; ring
  have hss : s * s / (1 - s) ≤ (1 / 24999) * (1 / 24999) / (1 - 1 / 24999) := by
    have hnum : s * s ≤ (1 / 24999) * (1 / 24999) :=
      mul_le_mul hs_le hs_le hs_nn (by norm_num)
    exact div_le_div₀ (by positivity) hnum (by norm_num) (by linarith)
  linarith

-- Reciprocal sum bounds on S from hthin and hadm2
lemma S_recip_bounds {S : Finset ℕ} (hS25 : ∀ z ∈ S, 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) :
    ∑ z ∈ S, (1 / (z : ℚ)) ≤ 1 / 25000 ∧
      ((S.card : ℚ) + 3) * ∑ z ∈ S, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  constructor
  · have h1 := one_add_sum_le_prod S (fun z => 5 / (z : ℚ)) (fun z _ => by positivity)
    have h2 : ∑ z ∈ S, 5 / (z : ℚ) = 5 * ∑ z ∈ S, (1 / (z : ℚ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    linarith
  · have hterm : ∀ z ∈ S, 1 + ((S.card : ℚ) + 3) / (z : ℚ) ≤
        ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := fun z hz => by
      have hz25 : (25000 : ℚ) ≤ z := by exact_mod_cast hS25 z hz
      have hzk : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
      have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
      rw [one_add_div (by linarith), div_le_div_iff₀ (by linarith) hden]
      nlinarith
    have hprod := (one_add_sum_le_prod S (fun z => ((S.card : ℚ) + 3) / (z : ℚ))
      (fun z _ => by positivity)).trans
      ((Finset.prod_le_prod (fun z _ => by positivity) hterm).trans hadm2)
    have hsum : ∑ z ∈ S, ((S.card : ℚ) + 3) / (z : ℚ) =
        ((S.card : ℚ) + 3) * ∑ z ∈ S, (1 / (z : ℚ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    linarith

lemma S_erase35311_bounds {S : Finset ℕ} (h35 : 35311 ∈ S)
    (hS25 : ∀ z ∈ S, 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) :
    S.card ≤ 64 ∧
      ∑ z ∈ S.erase 35311, (1 / (z : ℚ)) ≤ (5001 / 5000 * (35311 / 35316) - 1) / 5 ∧
      (∀ z ∈ S.erase 35311, 85616 ≤ z) ∧
      ((S.card : ℚ) + 3) * ∑ z ∈ S.erase 35311, (1 / (z : ℚ)) ≤
        2101 / 2097 * ((35309 - (S.card : ℚ)) / 35312) - 1 := by
  set S' := S.erase 35311
  have hge1_adm : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := fun z hz => by
    have hzk : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    rw [le_div_iff₀ (by linarith)]; linarith
  have hsplit_adm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) =
      (35312 / (35309 - (S.card : ℚ))) *
        ∏ z ∈ S', (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    rw [← Finset.mul_prod_erase S _ h35]; congr 1; norm_num
  have hprodS'_ge1 : 1 ≤ ∏ z ∈ S', (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.one_le_prod fun z hz => hge1_adm z (Finset.mem_of_mem_erase hz)
  have hk_lt : (S.card : ℚ) + 3 ≤ 35311 := by exact_mod_cast (hadm1 35311 h35).2
  have hk64 : S.card ≤ 64 := by
    have h35_le : (35312 : ℚ) / (35309 - (S.card : ℚ)) ≤ 2101 / 2097 := by
      have h1 : (35312 : ℚ) / (35309 - (S.card : ℚ)) ≤
          (35312 / (35309 - (S.card : ℚ))) *
            ∏ z ∈ S', (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
        le_mul_of_one_le_right (div_nonneg (by norm_num) (by linarith)) hprodS'_ge1
      linarith
    rw [div_le_div_iff₀ (by linarith) (by norm_num)] at h35_le
    have hlt65 : (S.card : ℚ) < 65 := by linarith
    have hlt65' : S.card < 65 := by exact_mod_cast hlt65
    omega
  have hsplit_thin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) =
      (35316 / 35311) * ∏ z ∈ S', (1 + 5 / (z : ℚ)) := by
    rw [← Finset.mul_prod_erase S _ h35]; congr 1; norm_num
  have hsum_R35 : ∑ z ∈ S', (1 / (z : ℚ)) ≤ (5001 / 5000 * (35311 / 35316) - 1) / 5 := by
    have h1 := one_add_sum_le_prod S' (fun z => 5 / (z : ℚ)) (fun z _ => by positivity)
    have h2 : ∑ z ∈ S', 5 / (z : ℚ) = 5 * ∑ z ∈ S', (1 / (z : ℚ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    linarith
  have hge85616 : ∀ z ∈ S', 85616 ≤ z := fun z hz => by
    have h1 : 1 / (z : ℚ) ≤ ∑ w ∈ S', (1 / (w : ℚ)) := by
      simpa using Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : ℕ => (1 : ℚ) / (w : ℚ))
        (Finset.singleton_subset_iff.mpr hz) (fun w _ _ => by positivity)
    have hzp : (0 : ℚ) < z := by exact_mod_cast (by have := hS25 z (Finset.mem_of_mem_erase hz); omega : 0 < z)
    have h2 : 1 / (z : ℚ) ≤ (5001 / 5000 * (35311 / 35316) - 1) / 5 := h1.trans hsum_R35
    rw [div_le_iff₀ hzp] at h2
    have : (85616 : ℚ) ≤ z := by linarith
    exact_mod_cast this
  have hadm_S' : ((S.card : ℚ) + 3) * ∑ z ∈ S', (1 / (z : ℚ)) ≤
      2101 / 2097 * ((35309 - (S.card : ℚ)) / 35312) - 1 := by
    have hterm : ∀ z ∈ S', 1 + ((S.card : ℚ) + 3) / (z : ℚ) ≤
        ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := fun z hz => by
      have hz25 : (25000 : ℚ) ≤ z := by exact_mod_cast hS25 z (Finset.mem_of_mem_erase hz)
      have hzk : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z (Finset.mem_of_mem_erase hz)).2
      rw [one_add_div (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h1 := (one_add_sum_le_prod S' (fun z => ((S.card : ℚ) + 3) / (z : ℚ))
      (fun z _ => by positivity)).trans
      (Finset.prod_le_prod (fun z _ => by positivity) hterm)
    have hprod_le : ∏ z ∈ S', (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
        2101 / 2097 * ((35309 - (S.card : ℚ)) / 35312) := by
      have hden : (0 : ℚ) < 35312 / (35309 - (S.card : ℚ)) := div_pos (by norm_num) (by linarith)
      have hmul : (35312 / (35309 - (S.card : ℚ))) *
          ∏ z ∈ S', (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by linarith
      have hinv : ∏ z ∈ S', (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
          (2101 / 2097) / (35312 / (35309 - (S.card : ℚ))) := (le_div_iff₀' hden).mpr hmul
      have hne0 : (35309 : ℚ) - (S.card : ℚ) ≠ 0 := by linarith
      have heq : (2101 / 2097 : ℚ) / (35312 / (35309 - (S.card : ℚ))) =
          2101 / 2097 * ((35309 - (S.card : ℚ)) / 35312) := by field_simp
      linarith
    have hsum : ∑ z ∈ S', ((S.card : ℚ) + 3) / (z : ℚ) =
        ((S.card : ℚ) + 3) * ∑ z ∈ S', (1 / (z : ℚ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    linarith
  exact ⟨hk64, hsum_R35, hge85616, hadm_S'⟩

-- Pointwise fiber bounds for any prime z ∈ S \ {35311}
lemma fiber_prime_bound_A {z : ℕ} (hzp : z.Prime) (hz25 : 25000 ≤ z) (hn35 : z ≠ 35311)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * z)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (if z % 3 = 1 then
      (1084 : ℚ) / (1000 * (z : ℚ)) + 267 / 30550000000 + (excANat z : ℚ) / 1000000000000
    else (1084 : ℚ) / (1000 * (z : ℚ))) := by
  have hn3 : z % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hzp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hn5 : z % 5 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hzp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hn7 : z % 7 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hzp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hzp_q : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  by_cases hz3 : z % 3 = 1
  · rw [if_pos hz3]
    by_cases hbad : z % 105 = 31 ∨ z % 105 = 61 ∨ z % 105 = 16
    · rcases hbad with h31 | h61 | h16
      · by_cases hbig : 21021000 ≤ z
        · have h1 := fiber_mod105_31_10M (by omega) h31 Q hQ β hβ
          have hzq : (21021000 : ℚ) ≤ z := by exact_mod_cast hbig
          have h2 : (1251114 : ℚ) / (1000000 * (z : ℚ)) ≤
              (1084 : ℚ) / (1000 * (z : ℚ)) + 267 / 30550000000 := by
            rw [div_le_iff₀ (by positivity)]
            have : (167114 : ℚ) ≤ (267 / 30550000000) * 1000000 * (z : ℚ) := by nlinarith
            have e : ((1084 : ℚ) / (1000 * (z : ℚ)) + 267 / 30550000000) * (1000000 * (z : ℚ)) =
                1084000 + (267 / 30550000000) * 1000000 * (z : ℚ) := by field_simp; ring
            linarith
          have h3 : (0 : ℚ) ≤ (excANat z : ℚ) / 1000000000000 := by positivity
          linarith
        · rcases sieve_class_31_61_16 hzp hz25 (Or.inl ⟨h31, by omega⟩) with hkill | ⟨e, he, hez⟩
          · have h1 := fiber_killed hz25 (Or.inl h31) hkill Q hQ β hβ
            have h2 : (1084000 : ℚ) / (1000000 * (z : ℚ)) = 1084 / (1000 * (z : ℚ)) := by ring
            have h3 : (0 : ℚ) ≤ 267 / 30550000000 + (excANat z : ℚ) / 1000000000000 := by positivity
            linarith
          · subst hez
            have h1 := fiber_of_excSpec he hz25 hz3 Q hQ β hβ
            have h2 := excSpec_bound_A he (by omega) hn35
            linarith
      · by_cases hbig : 14114100 ≤ z
        · have h1 := fiber_mod105_61_16_10M (by omega) (Or.inl h61) Q hQ β hβ
          have hzq : (14114100 : ℚ) ≤ z := by exact_mod_cast hbig
          have h2 : (1207354 : ℚ) / (1000000 * (z : ℚ)) ≤
              (1084 : ℚ) / (1000 * (z : ℚ)) + 267 / 30550000000 := by
            rw [div_le_iff₀ (by positivity)]
            have : (123354 : ℚ) ≤ (267 / 30550000000) * 1000000 * (z : ℚ) := by nlinarith
            have e : ((1084 : ℚ) / (1000 * (z : ℚ)) + 267 / 30550000000) * (1000000 * (z : ℚ)) =
                1084000 + (267 / 30550000000) * 1000000 * (z : ℚ) := by field_simp; ring
            linarith
          have h3 : (0 : ℚ) ≤ (excANat z : ℚ) / 1000000000000 := by positivity
          linarith
        · rcases sieve_class_31_61_16 hzp hz25 (Or.inr ⟨Or.inl h61, by omega⟩) with hkill | ⟨e, he, hez⟩
          · have h1 := fiber_killed hz25 (Or.inr (Or.inl h61)) hkill Q hQ β hβ
            have h2 : (1084000 : ℚ) / (1000000 * (z : ℚ)) = 1084 / (1000 * (z : ℚ)) := by ring
            have h3 : (0 : ℚ) ≤ 267 / 30550000000 + (excANat z : ℚ) / 1000000000000 := by positivity
            linarith
          · subst hez
            have h1 := fiber_of_excSpec he hz25 hz3 Q hQ β hβ
            have h2 := excSpec_bound_A he (by omega) hn35
            linarith
      · by_cases hbig : 14114100 ≤ z
        · have h1 := fiber_mod105_61_16_10M (by omega) (Or.inr h16) Q hQ β hβ
          have hzq : (14114100 : ℚ) ≤ z := by exact_mod_cast hbig
          have h2 : (1207354 : ℚ) / (1000000 * (z : ℚ)) ≤
              (1084 : ℚ) / (1000 * (z : ℚ)) + 267 / 30550000000 := by
            rw [div_le_iff₀ (by positivity)]
            have : (123354 : ℚ) ≤ (267 / 30550000000) * 1000000 * (z : ℚ) := by nlinarith
            have e : ((1084 : ℚ) / (1000 * (z : ℚ)) + 267 / 30550000000) * (1000000 * (z : ℚ)) =
                1084000 + (267 / 30550000000) * 1000000 * (z : ℚ) := by field_simp; ring
            linarith
          have h3 : (0 : ℚ) ≤ (excANat z : ℚ) / 1000000000000 := by positivity
          linarith
        · rcases sieve_class_31_61_16 hzp hz25 (Or.inr ⟨Or.inr h16, by omega⟩) with hkill | ⟨e, he, hez⟩
          · have h1 := fiber_killed hz25 (Or.inr (Or.inr h16)) hkill Q hQ β hβ
            have h2 : (1084000 : ℚ) / (1000000 * (z : ℚ)) = 1084 / (1000 * (z : ℚ)) := by ring
            have h3 : (0 : ℚ) ≤ 267 / 30550000000 + (excANat z : ℚ) / 1000000000000 := by positivity
            linarith
          · subst hez
            have h1 := fiber_of_excSpec he hz25 hz3 Q hQ β hβ
            have h2 := excSpec_bound_A he (by omega) hn35
            linarith
    · push Not at hbad
      have h1 := fiber_mod105_other hz25 hz3 hn5 hn7 hbad.1 hbad.2.1 hbad.2.2 Q hQ β hβ
      have h2 : (1084000 : ℚ) / (1000000 * (z : ℚ)) = 1084 / (1000 * (z : ℚ)) := by ring
      have h3 : (0 : ℚ) ≤ 267 / 30550000000 + (excANat z : ℚ) / 1000000000000 := by positivity
      linarith
  · rw [if_neg hz3]
    have h1 := fiber_mod3_eq2 hz25 (by omega) Q
      (fun q hq => ⟨by have := mod3_of_isV105 (hQ q hq).2.1; omega, (hQ q hq).2.2⟩)
      β (fun q hq => ⟨(hβ q hq).1, (hβ q hq).2.trans (β_gen_bounds (hQ q hq).1.two_le).2⟩)
    have h2 : (670000 : ℚ) / (1000000 * (z : ℚ)) ≤ 1084 / (1000 * (z : ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith

lemma fiber_prime_bound_B {z : ℕ} (hzp : z.Prime) (hz25 : 25000 ≤ z) (hn35 : z ≠ 35311)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * z)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (if z % 3 = 1 then
      (1124 : ℚ) / (1000 * (z : ℚ)) + 4889 / 808500000000 + (excBNat z : ℚ) / 1000000000000
    else (1124 : ℚ) / (1000 * (z : ℚ))) := by
  have hn3 : z % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hzp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hn5 : z % 5 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hzp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hn7 : z % 7 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hzp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hzp_q : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  by_cases hz3 : z % 3 = 1
  · rw [if_pos hz3]
    by_cases hbad : z % 105 = 31 ∨ z % 105 = 61 ∨ z % 105 = 16
    · rcases hbad with h31 | h61 | h16
      · by_cases hbig : 21021000 ≤ z
        · have h1 := fiber_mod105_31_10M (by omega) h31 Q hQ β hβ
          have hzq : (21021000 : ℚ) ≤ z := by exact_mod_cast hbig
          have h2 : (1251114 : ℚ) / (1000000 * (z : ℚ)) ≤
              (1124 : ℚ) / (1000 * (z : ℚ)) + 4889 / 808500000000 := by
            rw [div_le_iff₀ (by positivity)]
            have : (127114 : ℚ) ≤ (4889 / 808500000000) * 1000000 * (z : ℚ) := by nlinarith
            have e : ((1124 : ℚ) / (1000 * (z : ℚ)) + 4889 / 808500000000) * (1000000 * (z : ℚ)) =
                1124000 + (4889 / 808500000000) * 1000000 * (z : ℚ) := by field_simp; ring
            linarith
          have h3 : (0 : ℚ) ≤ (excBNat z : ℚ) / 1000000000000 := by positivity
          linarith
        · rcases sieve_class_31_61_16 hzp hz25 (Or.inl ⟨h31, by omega⟩) with hkill | ⟨e, he, hez⟩
          · have h1 := fiber_killed hz25 (Or.inl h31) hkill Q hQ β hβ
            have h2 : (1084000 : ℚ) / (1000000 * (z : ℚ)) ≤ 1124 / (1000 * (z : ℚ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            have h3 : (0 : ℚ) ≤ 4889 / 808500000000 + (excBNat z : ℚ) / 1000000000000 := by positivity
            linarith
          · subst hez
            have h1 := fiber_of_excSpec he hz25 hz3 Q hQ β hβ
            have h2 := excSpec_bound_B he (by omega) hn35
            linarith
      · by_cases hbig : 14114100 ≤ z
        · have h1 := fiber_mod105_61_16_10M (by omega) (Or.inl h61) Q hQ β hβ
          have hzq : (14114100 : ℚ) ≤ z := by exact_mod_cast hbig
          have h2 : (1207354 : ℚ) / (1000000 * (z : ℚ)) ≤
              (1124 : ℚ) / (1000 * (z : ℚ)) + 4889 / 808500000000 := by
            rw [div_le_iff₀ (by positivity)]
            have : (83354 : ℚ) ≤ (4889 / 808500000000) * 1000000 * (z : ℚ) := by nlinarith
            have e : ((1124 : ℚ) / (1000 * (z : ℚ)) + 4889 / 808500000000) * (1000000 * (z : ℚ)) =
                1124000 + (4889 / 808500000000) * 1000000 * (z : ℚ) := by field_simp; ring
            linarith
          have h3 : (0 : ℚ) ≤ (excBNat z : ℚ) / 1000000000000 := by positivity
          linarith
        · rcases sieve_class_31_61_16 hzp hz25 (Or.inr ⟨Or.inl h61, by omega⟩) with hkill | ⟨e, he, hez⟩
          · have h1 := fiber_killed hz25 (Or.inr (Or.inl h61)) hkill Q hQ β hβ
            have h2 : (1084000 : ℚ) / (1000000 * (z : ℚ)) ≤ 1124 / (1000 * (z : ℚ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            have h3 : (0 : ℚ) ≤ 4889 / 808500000000 + (excBNat z : ℚ) / 1000000000000 := by positivity
            linarith
          · subst hez
            have h1 := fiber_of_excSpec he hz25 hz3 Q hQ β hβ
            have h2 := excSpec_bound_B he (by omega) hn35
            linarith
      · by_cases hbig : 14114100 ≤ z
        · have h1 := fiber_mod105_61_16_10M (by omega) (Or.inr h16) Q hQ β hβ
          have hzq : (14114100 : ℚ) ≤ z := by exact_mod_cast hbig
          have h2 : (1207354 : ℚ) / (1000000 * (z : ℚ)) ≤
              (1124 : ℚ) / (1000 * (z : ℚ)) + 4889 / 808500000000 := by
            rw [div_le_iff₀ (by positivity)]
            have : (83354 : ℚ) ≤ (4889 / 808500000000) * 1000000 * (z : ℚ) := by nlinarith
            have e : ((1124 : ℚ) / (1000 * (z : ℚ)) + 4889 / 808500000000) * (1000000 * (z : ℚ)) =
                1124000 + (4889 / 808500000000) * 1000000 * (z : ℚ) := by field_simp; ring
            linarith
          have h3 : (0 : ℚ) ≤ (excBNat z : ℚ) / 1000000000000 := by positivity
          linarith
        · rcases sieve_class_31_61_16 hzp hz25 (Or.inr ⟨Or.inr h16, by omega⟩) with hkill | ⟨e, he, hez⟩
          · have h1 := fiber_killed hz25 (Or.inr (Or.inr h16)) hkill Q hQ β hβ
            have h2 : (1084000 : ℚ) / (1000000 * (z : ℚ)) ≤ 1124 / (1000 * (z : ℚ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            have h3 : (0 : ℚ) ≤ 4889 / 808500000000 + (excBNat z : ℚ) / 1000000000000 := by positivity
            linarith
          · subst hez
            have h1 := fiber_of_excSpec he hz25 hz3 Q hQ β hβ
            have h2 := excSpec_bound_B he (by omega) hn35
            linarith
    · push Not at hbad
      have h1 := fiber_mod105_other hz25 hz3 hn5 hn7 hbad.1 hbad.2.1 hbad.2.2 Q hQ β hβ
      have h2 : (1084000 : ℚ) / (1000000 * (z : ℚ)) ≤ 1124 / (1000 * (z : ℚ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h3 : (0 : ℚ) ≤ 4889 / 808500000000 + (excBNat z : ℚ) / 1000000000000 := by positivity
      linarith
  · rw [if_neg hz3]
    have h1 := fiber_mod3_eq2 hz25 (by omega) Q
      (fun q hq => ⟨by have := mod3_of_isV105 (hQ q hq).2.1; omega, (hQ q hq).2.2⟩)
      β (fun q hq => ⟨(hβ q hq).1, (hβ q hq).2.trans (β_gen_bounds (hQ q hq).1.two_le).2⟩)
    have h2 : (670000 : ℚ) / (1000000 * (z : ℚ)) ≤ 1124 / (1000 * (z : ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith

lemma fiber_any_smooth {S : Finset ℕ} (hS : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    {u : ℕ} (hu : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ Q, β q ≤ 1 + (1251170 : ℚ) / (1000000 * (u : ℚ)) := by
  have hu25 : 25000 ≤ u := by
    have hm := hu.2.2 _ (Nat.minFac_prime hu.2.1) (Nat.minFac_dvd u)
    have := (hS _ hm).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero hu.1)
    omega
  have hn3 : u % 3 ≠ 0 := fun h => by
    have := (hS 3 (hu.2.2 3 (by decide) (Nat.dvd_of_mod_eq_zero h))).2; omega
  have hn5 : u % 5 ≠ 0 := fun h => by
    have := (hS 5 (hu.2.2 5 (by decide) (Nat.dvd_of_mod_eq_zero h))).2; omega
  have hn7 : u % 7 ≠ 0 := fun h => by
    have := (hS 7 (hu.2.2 7 (by decide) (Nat.dvd_of_mod_eq_zero h))).2; omega
  by_cases hu3 : u % 3 = 1
  · exact fiber_mod105_all hu25 hu3 hn5 hn7 Q hQ β hβ
  · have h1 := fiber_mod3_eq2 hu25 (by omega) Q
      (fun q hq => ⟨by have := mod3_of_isV105 (hQ q hq).2.1; omega, (hQ q hq).2.2⟩)
      β (fun q hq => ⟨(hβ q hq).1, (hβ q hq).2.trans (β_gen_bounds (hQ q hq).1.two_le).2⟩)
    have hup : (0 : ℚ) < u := by exact_mod_cast (by omega : 0 < u)
    have h2 : (670000 : ℚ) / (1000000 * (u : ℚ)) ≤ 1251170 / (1000000 * (u : ℚ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

lemma sum_excA_le (T : Finset ℕ) :
    ∑ z ∈ T, (excANat z : ℚ) / 1000000000000 ≤ 555873 / 1000000000000 := by
  have h1 : ∑ z ∈ T, (excANat z : ℚ) / 1000000000000 =
      ∑ z ∈ T ∩ excASet, (excANat z : ℚ) / 1000000000000 := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun z hzT hzn => ?_
    have hn : z ∉ excASet := fun h => hzn (Finset.mem_inter.mpr ⟨hzT, h⟩)
    have h0 : excANat z = 0 := by
      unfold excASet at hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      unfold excANat
      split <;> simp_all
    simp [h0]
  rw [h1]
  have h2 : ∑ z ∈ T ∩ excASet, (excANat z : ℚ) / 1000000000000 ≤
      ∑ z ∈ excASet, (excANat z : ℚ) / 1000000000000 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by positivity)
  have h3 : ∑ z ∈ excASet, (excANat z : ℚ) / 1000000000000 = 555873 / 1000000000000 := by
    unfold excASet
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [excANat]
  linarith

lemma sum_excB_le (T : Finset ℕ) :
    ∑ z ∈ T, (excBNat z : ℚ) / 1000000000000 ≤ 108742 / 1000000000000 := by
  have h1 : ∑ z ∈ T, (excBNat z : ℚ) / 1000000000000 =
      ∑ z ∈ T ∩ excBSet, (excBNat z : ℚ) / 1000000000000 := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun z hzT hzn => ?_
    have hn : z ∉ excBSet := fun h => hzn (Finset.mem_inter.mpr ⟨hzT, h⟩)
    have h0 : excBNat z = 0 := by
      unfold excBSet at hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      unfold excBNat
      split <;> simp_all
    simp [h0]
  rw [h1]
  have h2 : ∑ z ∈ T ∩ excBSet, (excBNat z : ℚ) / 1000000000000 ≤
      ∑ z ∈ excBSet, (excBNat z : ℚ) / 1000000000000 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by positivity)
  have h3 : ∑ z ∈ excBSet, (excBNat z : ℚ) / 1000000000000 = 108742 / 1000000000000 := by
    unfold excBSet
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [excBNat]
  linarith

-- Helper: extract fiber properties of u ∈ L.image φ
lemma leaf_fiber_props {P S L : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hS : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (hL : ∀ q ∈ L, q ∈ P ∧ 2 ∣ q + 1 ∧ q % 3 = 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S)
    {u : ℕ} (hu : u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2)) :
    (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) ∧
      ∀ q ∈ L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = u),
        q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u := by
  obtain ⟨q0, hq0L, rfl⟩ := Finset.mem_image.mp hu
  set u0 := (q0 + 1) / 2 ^ (q0 + 1).factorization 2
  have hu0_ne0 : u0 ≠ 0 := Nat.ordCompl_pos 2 (Nat.succ_ne_zero q0) |>.ne'
  have hu0_ne1 : u0 ≠ 1 := (hL q0 hq0L).2.2.2.1
  have hu0_dvd : ∀ r : ℕ, r.Prime → r ∣ u0 → r ∈ S := fun r hr hrd => by
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q0) hrd
    exact (hL q0 hq0L).2.2.2.2 r hr hr2 (hrd.trans (Nat.ordCompl_dvd (q0 + 1) 2))
  have hu0_ge : 25000 ≤ u0 := by
    have hm := hu0_dvd _ (Nat.minFac_prime hu0_ne1) (Nat.minFac_dvd u0)
    have := (hS _ hm).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero hu0_ne0)
    omega
  refine ⟨⟨hu0_ne0, hu0_ne1, hu0_dvd⟩, fun q hq => ?_⟩
  obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
  have hmul : 2 ^ (q + 1).factorization 2 * u0 = q + 1 := by
    rw [← hqu]; exact Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have hk1 : 1 ≤ (q + 1).factorization 2 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (Nat.succ_ne_zero q)).mp (hL q hqL).2.1
    exact this
  have hqge : 224 ≤ q := by
    have h2 : 2 ≤ 2 ^ (q + 1).factorization 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (q + 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) hk1
    have := Nat.mul_le_mul h2 hu0_ge
    omega
  exact ⟨(hP q (hL q hqL).1).1, isV105_of_mem_P hP T3 T5 T7 (hL q hqL).1 hqge,
    ⟨(q + 1).factorization 2, hk1, hmul.symm⟩⟩

-- Leaf product theorem for Case A (35311 ∉ S)
theorem leaf_prod_caseA {P S L : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hS : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (hn35 : 35311 ∉ S)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (hL : ∀ q ∈ L, q ∈ P ∧ 2 ∣ q + 1 ∧ q % 3 = 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ L, β q ≤ 1 / (1 - 443 / 10000000) := by
  set φ : ℕ → ℕ := fun q => (q + 1) / 2 ^ (q + 1).factorization 2
  set U := L.image φ
  obtain ⟨hS_25, hS_adm⟩ := S_recip_bounds (fun z hz => (hS z hz).2) hadm1 hadm2 hthin
  have hUout := sum_U_out_le hS hthin (Uout := U \ S) Finset.disjoint_sdiff
    (fun u hu => (leaf_fiber_props hP hS T3 T5 T7 hL (Finset.mem_sdiff.mp hu).1).1)
  have hUsplit : U = (U ∩ S) ∪ (U \ S) := by ext x; simp; tauto
  have hUdisj : Disjoint (U ∩ S) (U \ S) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  by_cases hk51 : 51 ≤ S.card
  · -- Large k >= 51: pure 1/u bound
    let f : ℕ → ℚ := fun u => (1251170 : ℚ) / (1000000 * (u : ℚ))
    refine nleaf_gen β f (443 / 10000000) (by norm_num) L (fun q hq => (hβ q hq).1) (fun u hu => ?_) ?_
    · have hp := leaf_fiber_props hP hS T3 T5 T7 hL hu
      exact ⟨by positivity, fiber_any_smooth hS hp.1 _ hp.2 β
        (fun q hq => hβ q (Finset.mem_filter.mp hq).1)⟩
    · change ∑ u ∈ U, f u ≤ 443 / 10000000
      rw [hUsplit, Finset.sum_union hUdisj]
      have h1 : ∑ u ∈ U ∩ S, f u ≤ (1251170 / 1000000 : ℚ) * ∑ z ∈ S, (1 / (z : ℚ)) := by
        have heq : ∑ u ∈ U ∩ S, f u = (1251170 / 1000000 : ℚ) * ∑ u ∈ U ∩ S, (1 / (u : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by dsimp only [f]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by positivity))
          (by norm_num)
      have h2 : ∑ u ∈ U \ S, f u ≤ (1251170 / 1000000 : ℚ) * (1 / 300000000) := by
        have heq : ∑ u ∈ U \ S, f u = (1251170 / 1000000 : ℚ) * ∑ u ∈ U \ S, (1 / (u : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by dsimp only [f]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hUout (by norm_num)
      have hk54 : (54 : ℚ) ≤ (S.card : ℚ) + 3 := by
        have : (51 : ℚ) ≤ S.card := by exact_mod_cast hk51
        linarith
      have hS_le : ∑ z ∈ S, (1 / (z : ℚ)) ≤ 4 / (2097 * 54) := by
        have hnn : 0 ≤ ∑ z ∈ S, (1 / (z : ℚ)) := Finset.sum_nonneg fun _ _ => by positivity
        have : 54 * ∑ z ∈ S, (1 / (z : ℚ)) ≤ ((S.card : ℚ) + 3) * ∑ z ∈ S, (1 / (z : ℚ)) :=
          mul_le_mul_of_nonneg_right hk54 hnn
        linarith
      linarith
  · -- k <= 50: linear bound lamA / u + muA + excA
    let f : ℕ → ℚ := fun u =>
      if u ∈ S then
        if u % 3 = 1 then
          (1084 : ℚ) / (1000 * (u : ℚ)) + 267 / 30550000000 + (excANat u : ℚ) / 1000000000000
        else (1084 : ℚ) / (1000 * (u : ℚ))
      else (1251170 : ℚ) / (1000000 * (u : ℚ))
    refine nleaf_gen β f (443 / 10000000) (by norm_num) L (fun q hq => (hβ q hq).1) (fun u hu => ?_) ?_
    · have hp := leaf_fiber_props hP hS T3 T5 T7 hL hu
      by_cases huS : u ∈ S
      · dsimp only [f]; rw [if_pos huS]
        refine ⟨by split_ifs <;> positivity, ?_⟩
        exact fiber_prime_bound_A (hS u huS).1 (hS u huS).2 (fun h => hn35 (h ▸ huS))
          _ hp.2 β (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      · dsimp only [f]; rw [if_neg huS]
        exact ⟨by positivity, fiber_any_smooth hS hp.1 _ hp.2 β
          (fun q hq => hβ q (Finset.mem_filter.mp hq).1)⟩
    · change ∑ u ∈ U, f u ≤ 443 / 10000000
      rw [hUsplit, Finset.sum_union hUdisj]
      have hOut : ∑ u ∈ U \ S, f u ≤ (1251170 / 1000000 : ℚ) * (1 / 300000000) := by
        have heq : ∑ u ∈ U \ S, f u = (1251170 / 1000000 : ℚ) * ∑ u ∈ U \ S, (1 / (u : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => by
            dsimp only [f]; rw [if_neg (Finset.mem_sdiff.mp hu).2]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hUout (by norm_num)
      have hIn_sub : ∑ u ∈ U ∩ S, f u ≤ ∑ z ∈ S, f z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun z _ _ => by dsimp only [f]; split_ifs <;> positivity)
      set S1 := S.filter (fun z => z % 3 = 1)
      have hS1_card : S1.card + 1 ≤ S.card := by
        obtain ⟨z2, hz2S, hz2m⟩ := hz2
        have hz2n : z2 ∉ S1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hsub : insert z2 S1 ⊆ S := Finset.insert_subset hz2S (Finset.filter_subset _ _)
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hz2n] at this
        exact this
      have hSumS : ∑ z ∈ S, f z ≤
          (1084 / 1000 : ℚ) * ∑ z ∈ S, (1 / (z : ℚ)) +
            (S1.card : ℚ) * (267 / 30550000000) + 555873 / 1000000000000 := by
        have hsp := (Finset.sum_filter_add_sum_filter_not S (fun z => z % 3 = 1) f).symm
        rw [hsp]
        have h1 : ∑ z ∈ S1, f z =
            (1084 / 1000 : ℚ) * ∑ z ∈ S1, (1 / (z : ℚ)) +
              (S1.card : ℚ) * (267 / 30550000000) +
              ∑ z ∈ S1, (excANat z : ℚ) / 1000000000000 := by
          have heq : ∑ z ∈ S1, f z = ∑ z ∈ S1,
              (((1084 / 1000 : ℚ) * (1 / (z : ℚ)) + 267 / 30550000000) +
                (excANat z : ℚ) / 1000000000000) := by
            refine Finset.sum_congr rfl fun z hz => ?_
            obtain ⟨hzS, hz1⟩ := Finset.mem_filter.mp hz
            dsimp only [f]; rw [if_pos hzS, if_pos hz1]; ring
          rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ z ∈ S.filter (fun z => ¬ z % 3 = 1), f z =
            (1084 / 1000 : ℚ) * ∑ z ∈ S.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
          obtain ⟨hzS, hz1⟩ := Finset.mem_filter.mp hz
          dsimp only [f]; rw [if_pos hzS, if_neg hz1]; ring
        have hrec := Finset.sum_filter_add_sum_filter_not S (fun z => z % 3 = 1) (fun z => 1 / (z : ℚ))
        have hexc := sum_excA_le S1
        linarith
      by_cases hk44 : S.card ≤ 44
      · have hS1_q : (S1.card : ℚ) ≤ 43 := by exact_mod_cast (by omega : S1.card ≤ 43)
        linarith
      · have hk48 : (48 : ℚ) ≤ (S.card : ℚ) + 3 := by
          have : (45 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 45 ≤ S.card)
          linarith
        have hS_le : ∑ z ∈ S, (1 / (z : ℚ)) ≤ 4 / (2097 * 48) := by
          have hnn : 0 ≤ ∑ z ∈ S, (1 / (z : ℚ)) := Finset.sum_nonneg fun _ _ => by positivity
          have : 48 * ∑ z ∈ S, (1 / (z : ℚ)) ≤ ((S.card : ℚ) + 3) * ∑ z ∈ S, (1 / (z : ℚ)) :=
            mul_le_mul_of_nonneg_right hk48 hnn
          linarith
        have hS1_q : (S1.card : ℚ) ≤ 49 := by exact_mod_cast (by omega : S1.card ≤ 49)
        linarith

-- Leaf product theorem for Case B (35311 ∈ S), parameterized by c35_cap
theorem leaf_prod_caseB {P S L : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hS : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (h35 : 35311 ∈ S)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (hL : ∀ q ∈ L, q ∈ P ∧ 2 ∣ q + 1 ∧ q % 3 = 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S)
    (β : ℕ → ℚ) (hβ0 : ∀ q ∈ L, 0 ≤ β q)
    (hβ_other : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 35311 → β q ≤ β_gen q)
    (c35_cap : ℚ) (hc35_0 : 0 ≤ c35_cap) (hc35_lt : c35_cap < 1 / 2)
    (hfib35 : ∏ q ∈ L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = 35311), β q ≤
      1 + c35_cap) :
    ∏ q ∈ L, β q ≤ 1 / (1 - (c35_cap + 134937 / 10000000000)) := by
  set φ : ℕ → ℕ := fun q => (q + 1) / 2 ^ (q + 1).factorization 2
  set U := L.image φ
  set S' := S.erase 35311
  obtain ⟨hk64, hS'_R35, _, hS'_adm⟩ := S_erase35311_bounds h35 (fun z hz => (hS z hz).2) hadm1 hadm2 hthin
  have hUout := sum_U_out_le hS hthin (Uout := U \ S) Finset.disjoint_sdiff
    (fun u hu => (leaf_fiber_props hP hS T3 T5 T7 hL (Finset.mem_sdiff.mp hu).1).1)
  have hUsplit : U = (U ∩ S) ∪ (U \ S) := by ext x; simp; tauto
  have hUdisj : Disjoint (U ∩ S) (U \ S) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hβ_ne35 : ∀ u, u ≠ 35311 → ∀ q ∈ L.filter (fun q => φ q = u), 0 ≤ β q ∧ β q ≤ β_gen q :=
    fun u hu q hq => ⟨hβ0 q (Finset.mem_filter.mp hq).1,
      hβ_other q (Finset.mem_filter.mp hq).1 (by
        have hqu : φ q = u := (Finset.mem_filter.mp hq).2
        dsimp only [φ] at hqu; rw [hqu]; exact hu)⟩
  by_cases hk46 : 46 ≤ S.card
  · -- k >= 46: pure 1/u bound on S'
    let f : ℕ → ℚ := fun u => if u = 35311 then c35_cap else (1251170 : ℚ) / (1000000 * (u : ℚ))
    refine nleaf_gen β f (c35_cap + 134937 / 10000000000) (by linarith) L hβ0 (fun u hu => ?_) ?_
    · by_cases hu35 : u = 35311
      · subst hu35; dsimp only [f]; rw [if_pos rfl]; exact ⟨hc35_0, hfib35⟩
      · dsimp only [f]; rw [if_neg hu35]
        have hp := leaf_fiber_props hP hS T3 T5 T7 hL hu
        exact ⟨by positivity, fiber_any_smooth hS hp.1 _ hp.2 β (hβ_ne35 u hu35)⟩
    · change ∑ u ∈ U, f u ≤ c35_cap + 134937 / 10000000000
      rw [hUsplit, Finset.sum_union hUdisj]
      have hOut : ∑ u ∈ U \ S, f u ≤ (1251170 / 1000000 : ℚ) * (1 / 300000000) := by
        have heq : ∑ u ∈ U \ S, f u = (1251170 / 1000000 : ℚ) * ∑ u ∈ U \ S, (1 / (u : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => by
            have hu35 : u ≠ 35311 := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ h35)
            dsimp only [f]; rw [if_neg hu35]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hUout (by norm_num)
      have hIn_sub : ∑ u ∈ U ∩ S, f u ≤ ∑ z ∈ S, f z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun z _ _ => by dsimp only [f]; split_ifs <;> positivity)
      have hSplitS : ∑ z ∈ S, f z = c35_cap + (1251170 / 1000000 : ℚ) * ∑ z ∈ S', (1 / (z : ℚ)) := by
        rw [← Finset.add_sum_erase S f h35]
        have h1 : f 35311 = c35_cap := by dsimp only [f]; rw [if_pos rfl]
        have h2 : ∑ z ∈ S', f z = (1251170 / 1000000 : ℚ) * ∑ z ∈ S', (1 / (z : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => by
            dsimp only [f]; rw [if_neg (Finset.ne_of_mem_erase hz)]; ring
        rw [h1, h2]
      have hk46q : (46 : ℚ) ≤ S.card := by exact_mod_cast hk46
      have hS'_le : ∑ z ∈ S', (1 / (z : ℚ)) ≤ (2101 / 2097 * ((35309 - 46) / 35312) - 1) / 49 := by
        have hnn : 0 ≤ ∑ z ∈ S', (1 / (z : ℚ)) := Finset.sum_nonneg fun _ _ => by positivity
        have h1 : 49 * ∑ z ∈ S', (1 / (z : ℚ)) ≤ ((S.card : ℚ) + 3) * ∑ z ∈ S', (1 / (z : ℚ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
        have h2 : 2101 / 2097 * ((35309 - (S.card : ℚ)) / 35312) - 1 ≤
            2101 / 2097 * ((35309 - 46) / 35312) - 1 := by linarith
        linarith
      linarith
  · -- k <= 45: linear bound lamB / u + muB + excB on S'
    let f : ℕ → ℚ := fun u =>
      if u = 35311 then c35_cap
      else if u ∈ S then
        if u % 3 = 1 then
          (1124 : ℚ) / (1000 * (u : ℚ)) + 4889 / 808500000000 + (excBNat u : ℚ) / 1000000000000
        else (1124 : ℚ) / (1000 * (u : ℚ))
      else (1251170 : ℚ) / (1000000 * (u : ℚ))
    refine nleaf_gen β f (c35_cap + 134937 / 10000000000) (by linarith) L hβ0 (fun u hu => ?_) ?_
    · by_cases hu35 : u = 35311
      · subst hu35; dsimp only [f]; rw [if_pos rfl]; exact ⟨hc35_0, hfib35⟩
      · have hp := leaf_fiber_props hP hS T3 T5 T7 hL hu
        dsimp only [f]; rw [if_neg hu35]
        by_cases huS : u ∈ S
        · rw [if_pos huS]
          refine ⟨by split_ifs <;> positivity, ?_⟩
          exact fiber_prime_bound_B (hS u huS).1 (hS u huS).2 hu35 _ hp.2 β (hβ_ne35 u hu35)
        · rw [if_neg huS]
          exact ⟨by positivity, fiber_any_smooth hS hp.1 _ hp.2 β (hβ_ne35 u hu35)⟩
    · change ∑ u ∈ U, f u ≤ c35_cap + 134937 / 10000000000
      rw [hUsplit, Finset.sum_union hUdisj]
      have hOut : ∑ u ∈ U \ S, f u ≤ (1251170 / 1000000 : ℚ) * (1 / 300000000) := by
        have heq : ∑ u ∈ U \ S, f u = (1251170 / 1000000 : ℚ) * ∑ u ∈ U \ S, (1 / (u : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => by
            have hu35 : u ≠ 35311 := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ h35)
            dsimp only [f]; rw [if_neg hu35, if_neg (Finset.mem_sdiff.mp hu).2]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hUout (by norm_num)
      have hIn_sub : ∑ u ∈ U ∩ S, f u ≤ ∑ z ∈ S, f z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun z _ _ => by dsimp only [f]; split_ifs <;> positivity)
      have hSplitS : ∑ z ∈ S, f z = c35_cap + ∑ z ∈ S', f z := by
        rw [← Finset.add_sum_erase S f h35]
        have h1 : f 35311 = c35_cap := by dsimp only [f]; rw [if_pos rfl]
        rw [h1]
      set S'1 := S'.filter (fun z => z % 3 = 1)
      have hS'1_card : S'1.card + 2 ≤ S.card := by
        obtain ⟨z2, hz2S, hz2m⟩ := hz2
        have hz2ne : z2 ≠ 35311 := by omega
        have hz2S' : z2 ∈ S' := Finset.mem_erase.mpr ⟨hz2ne, hz2S⟩
        have hz2n : z2 ∉ S'1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hsub : insert z2 S'1 ⊆ S' := Finset.insert_subset hz2S' (Finset.filter_subset _ _)
        have hc1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hz2n] at hc1
        have hc2 : S'.card = S.card - 1 := Finset.card_erase_of_mem h35
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨35311, h35⟩
        omega
      have hSumS' : ∑ z ∈ S', f z ≤
          (1124 / 1000 : ℚ) * ∑ z ∈ S', (1 / (z : ℚ)) +
            (S'1.card : ℚ) * (4889 / 808500000000) + 108742 / 1000000000000 := by
        have hsp := (Finset.sum_filter_add_sum_filter_not S' (fun z => z % 3 = 1) f).symm
        rw [hsp]
        have h1 : ∑ z ∈ S'1, f z =
            (1124 / 1000 : ℚ) * ∑ z ∈ S'1, (1 / (z : ℚ)) +
              (S'1.card : ℚ) * (4889 / 808500000000) +
              ∑ z ∈ S'1, (excBNat z : ℚ) / 1000000000000 := by
          have heq : ∑ z ∈ S'1, f z = ∑ z ∈ S'1,
              (((1124 / 1000 : ℚ) * (1 / (z : ℚ)) + 4889 / 808500000000) +
                (excBNat z : ℚ) / 1000000000000) := by
            refine Finset.sum_congr rfl fun z hz => ?_
            obtain ⟨hzS', hz1⟩ := Finset.mem_filter.mp hz
            dsimp only [f]
            rw [if_neg (Finset.ne_of_mem_erase hzS'), if_pos (Finset.mem_of_mem_erase hzS'), if_pos hz1]
            ring
          rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ z ∈ S'.filter (fun z => ¬ z % 3 = 1), f z =
            (1124 / 1000 : ℚ) * ∑ z ∈ S'.filter (fun z => ¬ z % 3 = 1), (1 / (z : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
          obtain ⟨hzS', hz1⟩ := Finset.mem_filter.mp hz
          dsimp only [f]
          rw [if_neg (Finset.ne_of_mem_erase hzS'), if_pos (Finset.mem_of_mem_erase hzS'), if_neg hz1]
          ring
        have hrec := Finset.sum_filter_add_sum_filter_not S' (fun z => z % 3 = 1) (fun z => 1 / (z : ℚ))
        have hexc := sum_excB_le S'1
        linarith
      by_cases hk44 : S.card ≤ 44
      · have hS'1_q : (S'1.card : ℚ) ≤ 42 := by exact_mod_cast (by omega : S'1.card ≤ 42)
        linarith
      · have hk45 : S.card = 45 := by omega
        have hk45q : (S.card : ℚ) = 45 := by exact_mod_cast hk45
        rw [hk45q] at hS'_adm
        have hS'1_q : (S'1.card : ℚ) ≤ 43 := by exact_mod_cast (by omega : S'1.card ≤ 43)
        linarith

-- Explicit AlphaCerts for the three 35311 leaves: 70621, 282487, 1129951
def cert70621 : AlphaCert :=
  N 0 13 0 (N 0 29 0 (N 17 0 23 L (N 839 0 0 L L L) L) L L) L (N 787 3823 37 L L L)
def cert282487 : AlphaCert := N 0 0 0 (N 0 383 0 L L L) L L
def cert1129951 : AlphaCert := N 0 0 31 L (N 67 0 41 L L L) L

theorem cert70621_ok : evalAlphaNat cert70621 5 70621 = some 781312 := rfl
theorem cert282487_ok : evalAlphaNat cert282487 5 282487 = some 504465 := rfl
theorem cert1129951_ok : evalAlphaNat cert1129951 5 1129951 = some 125275 := rfl

lemma β_gen_70621 : β_gen 70621 ≤ 1 + 1781312 / (1000000 * 70620) := by
  unfold β_gen; rw [if_pos (by decide : isV105 70621 = true)]
  have h := evalAlphaNat_sound cert70621 5 70621 781312 (by decide) cert70621_ok
  norm_num at h ⊢; linarith

lemma β_gen_282487 : β_gen 282487 ≤ 1 + 1504465 / (1000000 * 282486) := by
  unfold β_gen; rw [if_pos (by decide : isV105 282487 = true)]
  have h := evalAlphaNat_sound cert282487 5 282487 504465 (by decide) cert282487_ok
  norm_num at h ⊢; linarith

lemma β_gen_1129951 : β_gen 1129951 ≤ 1 + 1125275 / (1000000 * 1129950) := by
  unfold β_gen; rw [if_pos (by decide : isV105 1129951 = true)]
  have h := evalAlphaNat_sound cert1129951 5 1129951 125275 (by decide) cert1129951_ok
  norm_num at h ⊢; linarith

lemma β_gen_4194271 : β_gen 4194271 ≤ 1 + 1128909 / (1000000 * 4194270) := by
  unfold β_gen; rw [if_pos (by decide : isV105 4194271 = true)]
  have h1 := αN_mono_steps 4194271 (by decide : 3 ≤ 5) (by decide)
  have h2 := evalAlphaNat_sound cert4194271 3 4194271 128909 (by decide) cert4194271_ok
  norm_num at h1 h2 ⊢; linarith

lemma β_gen_17326207 : β_gen 17326207 ≤ 30808788 / 30808786 := by
  unfold β_gen; rw [if_pos (by decide : isV105 17326207 = true)]
  have h1 := αN_mono_steps 17326207 (by decide : 2 ≤ 5) (by decide)
  have h2 := evalAlphaNat_sound cert17326207 2 17326207 2200 (by decide) cert17326207_ok
  norm_num at h1 h2 ⊢; linarith

-- Helper for the 35311 fiber when one of its 6 tree primes is missing
lemma fiber_35311_of_bounds {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ isV105 q = true ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 35311)
    (β : ℕ → ℚ) (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    {b70 b282 b1129 : ℚ} (hb1 : 1 ≤ b70 ∧ 1 ≤ b282 ∧ 1 ≤ b1129)
    (h70 : 70621 ∈ Q → β 70621 ≤ b70)
    (h282 : 282487 ∈ Q → β 282487 ≤ b282)
    (h1129 : 1129951 ∈ Q → β 1129951 ≤ b1129)
    (hprod : b70 * b282 * b1129 * (1 + 8 / (6144 * 35311 - 8)) ≤ 1 + 1085000 / (1000000 * 35311)) :
    ∏ q ∈ Q, β q ≤ 1 + 1085000 / (1000000 * 35311) := by
  have h128 : 128 * 35311 - 1 ∉ Q := fun h =>
    not_prime_of_mul (a := 17) (b := 265871) (by decide) (by decide) (by decide) (hQ _ h).1
  have h512 : 512 * 35311 - 1 ∉ Q := fun h =>
    not_prime_of_mul (a := 31) (b := 583201) (by decide) (by decide) (by decide) (hQ _ h).1
  have hpeel := fiber_peel5 (u := 35311) (by decide) (by decide) Q
    (fun q hq => ⟨by have := mod3_of_isV105 (hQ q hq).2.1; omega, (hQ q hq).2.2⟩)
    β hβ ⟨hb1.1, hb1.2.1, hb1.2.2, le_rfl, le_rfl⟩ h70 h282 h1129
    (fun h => absurd h h128) (fun h => absurd h h512)
  norm_num at hpeel hprod ⊢
  linarith

-- Unified fixed-15-prime β builder
noncomputable def fixedBeta (b607_p b223_p b524_val b104_val : ℚ) (β_ov : ℕ → ℚ) (p : ℕ) : ℚ :=
  if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * b607_p))) else
  if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * b607_p)) else
  if p = 19 then 20 / 19 * (608 / 607 * b607_p) else
  if p = 607 then 608 / 607 * b607_p else
  if p = 7 then 8 / 7 * (224 / 223 * b223_p) else
  if p = 223 then 224 / 223 * b223_p else
  if p = 31 then 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998)))) else
  if p = 3967 then 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))) else
  if p = 7933 then 7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998)) else
  if p = 63463 then 63464 / 63463 * (3173150000 / 3173149998) else
  if p = 127 then 1 else
  if p = 8191 then 1 else
  if p = 131071 then 131072 / 131071 * (1 + 1128909 / (1000000 * 4194270)) else
  if p = 524287 then b524_val else
  if p = 1048573 then b104_val else
  β_ov p

def isFixed15 (p : ℕ) : Prop :=
  p = 3 ∨ p = 5 ∨ p = 19 ∨ p = 607 ∨ p = 7 ∨ p = 223 ∨ p = 31 ∨ p = 3967 ∨ p = 7933 ∨
    p = 63463 ∨ p = 127 ∨ p = 8191 ∨ p = 131071 ∨ p = 524287 ∨ p = 1048573

lemma fixedBeta_of_not_fixed {b607_p b223_p b524_val b104_val : ℚ} {β_ov : ℕ → ℚ} {p : ℕ}
    (hn : ¬ isFixed15 p) : fixedBeta b607_p b223_p b524_val b104_val β_ov p = β_ov p := by
  unfold isFixed15 at hn
  push Not at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hn
  unfold fixedBeta
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

-- Fixed primes have no odd prime factor of p+1 outside Fixed15!
lemma not_fixed_parent_of_not_fixed {c p : ℕ} (hc : ¬ isFixed15 c) (hc_pr : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) : ¬ isFixed15 p := by
  intro hp
  unfold isFixed15 at hc hp
  push Not at hc
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow (show c ∣ 2 ^ 2 from hd)))
  · have h6 : c ∣ 2 * 3 := hd
    rcases hc_pr.dvd_mul.mp h6 with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
    · exact hc.1 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
  · have h20 : c ∣ 4 * 5 := hd
    rcases hc_pr.dvd_mul.mp h20 with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow (show c ∣ 2 ^ 2 from h)))
    · exact hc.2.1 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
  · have h608 : c ∣ 2 ^ 5 * 19 := hd
    rcases hc_pr.dvd_mul.mp h608 with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow h))
    · exact hc.2.2.1 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow (show c ∣ 2 ^ 3 from hd)))
  · have h224 : c ∣ 2 ^ 5 * 7 := hd
    rcases hc_pr.dvd_mul.mp h224 with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow h))
    · exact hc.2.2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow (show c ∣ 2 ^ 5 from hd)))
  · have h3968 : c ∣ 2 ^ 7 * 31 := hd
    rcases hc_pr.dvd_mul.mp h3968 with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow h))
    · exact hc.2.2.2.2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
  · have h7934 : c ∣ 2 * 3967 := hd
    rcases hc_pr.dvd_mul.mp h7934 with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
    · exact hc.2.2.2.2.2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
  · have h63464 : c ∣ 2 ^ 3 * 7933 := hd
    rcases hc_pr.dvd_mul.mp h63464 with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow h))
    · exact hc.2.2.2.2.2.2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow (show c ∣ 2 ^ 7 from hd)))
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow (show c ∣ 2 ^ 13 from hd)))
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow (show c ∣ 2 ^ 17 from hd)))
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp (hc_pr.dvd_of_dvd_pow (show c ∣ 2 ^ 19 from hd)))
  · have h1048574 : c ∣ 2 * 524287 := hd
    rcases hc_pr.dvd_mul.mp h1048574 with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)
    · exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hc_pr (by norm_num)).mp h)

-- Unified branch closer using fixedBeta + masterU_64
theorem close_H2_branch {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (hS25 : ∀ z ∈ S, 25000 ≤ z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 64 ≤ m)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P)
    (n8191 : 8191 ∉ P)
    (b607_p b223_p b524_val b104_val D : ℚ) (hD1 : D < 1) (β_ov : ℕ → ℚ)
    (hb607_rng : 1 ≤ b607_p ∧ b607_p ≤ 607 / 606)
    (hb223_rng : 1 ≤ b223_p ∧ b223_p ≤ 223 / 222)
    (hb524_rng : 1 ≤ b524_val ∧ (524287 ∈ P → 1 + 1 / 524287 ≤ b524_val ∧ b524_val ≤ 524288 / 524286))
    (hb104_rng : 1048573 ∈ P → 1 + 1 / 1048573 ≤ b104_val ∧ b104_val ≤ 1048574 / 1048572)
    (hβov_B : ∀ p ∈ P, ¬ isFixed15 p → 1 + 1 / (p : ℚ) ≤ β_ov p ∧ β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hβov_419 : β_ov 4194271 = β_gen 4194271)
    (hβov_step : ∀ p ∈ P, ∀ c ∈ P, ¬ isFixed15 c → ¬ isFixed15 p → c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
        (1 + 1 / (c : ℚ)) * β_ov p ≤ β_ov c)
    (hp607 : ∀ p ∈ P, 607 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → 607 ≤ c') →
        fixedBeta b607_p b223_p b524_val b104_val β_ov p ≤ b607_p)
    (hp223 : ∀ p ∈ P, 223 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → 223 ≤ c') →
        fixedBeta b607_p b223_p b524_val b104_val β_ov p ≤ b223_p)
    (hp524 : ∀ p ∈ P, 524287 ∈ P → 524287 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → 524287 ≤ c') →
        (1 + 1 / 524287) * fixedBeta b607_p b223_p b524_val b104_val β_ov p ≤ b524_val)
    (hp104 : ∀ p ∈ P, 1048573 ∈ P → 1048573 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → 1048573 ≤ c') →
        (1 + 1 / 1048573) * fixedBeta b607_p b223_p b524_val b104_val β_ov p ≤ b104_val)
    (hSL : ∀ L : Finset ℕ,
        (∀ q ∈ L, q ∈ P ∧ 2 ∣ q + 1 ∧ q % 3 = 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
          ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) →
        ∏ q ∈ L, fixedBeta b607_p b223_p b524_val b104_val β_ov q ≤ 1 / (1 - D))
    (hfin : 18446744073709551617 / 18446744073709551616 *
      ((4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * b607_p)))) *
        (8 / 7 * (224 / 223 * b223_p)) *
        (32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))))) * 1) *
      (1 * (131072 / 131071 * (1 + 1128909 / (1000000 * 4194270))) * b524_val * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have hNb : ∀ z ∈ S, 2100 ≤ z := fun z hz => by have := hS25 z hz; omega
  have n127 : 127 ∉ P := fun h => by have := hgap 127 h (by decide); omega
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (hPN 3 m3) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (hPN 5 m5) p hp 19 m19 hd (by norm_num)
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (hPN 7 m7) p hp 223 m223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (hPN 19 m19) p hp 607 m607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (hPN 31 m31) p hp 3967 m3967 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) (hPN 3967 m3967) p hp 7933 m7933 hd (by norm_num)
  have T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463 := fun p hp hd =>
    S2 7933 (by norm_num) (by norm_num) (hPN 7933 m7933) p hp 63463 m63463 hd (by norm_num)
  set β := fixedBeta b607_p b223_p b524_val b104_val β_ov
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * b607_p))) := by dsimp only [β, fixedBeta]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * b607_p)) := by dsimp only [β, fixedBeta]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * b607_p) := by dsimp only [β, fixedBeta]; norm_num
  have b607 : β 607 = 608 / 607 * b607_p := by dsimp only [β, fixedBeta]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * b223_p) := by dsimp only [β, fixedBeta]; norm_num
  have b223 : β 223 = 224 / 223 * b223_p := by dsimp only [β, fixedBeta]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998)))) := by dsimp only [β, fixedBeta]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))) := by dsimp only [β, fixedBeta]; norm_num
  have b7933 : β 7933 = 7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998)) := by dsimp only [β, fixedBeta]; norm_num
  have b63463 : β 63463 = 63464 / 63463 * (3173150000 / 3173149998) := by dsimp only [β, fixedBeta]; norm_num
  have b127 : β 127 = 1 := by dsimp only [β, fixedBeta]; norm_num
  have b8191 : β 8191 = 1 := by dsimp only [β, fixedBeta]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (1 + 1128909 / (1000000 * 4194270)) := by dsimp only [β, fixedBeta]; norm_num
  have b524 : β 524287 = b524_val := by dsimp only [β, fixedBeta]; norm_num
  have b104 : β 1048573 = b104_val := by dsimp only [β, fixedBeta]; norm_num
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hfx : isFixed15 p
    · rcases hfx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [b3]; constructor <;> linarith
      · rw [b5]; constructor <;> linarith
      · rw [b19]; constructor <;> linarith
      · rw [b607]; constructor <;> linarith
      · rw [b7]; constructor <;> linarith
      · rw [b223]; constructor <;> linarith
      · rw [b31]; norm_num
      · rw [b3967]; norm_num
      · rw [b7933]; norm_num
      · rw [b63463]; norm_num
      · exact absurd hp n127
      · exact absurd hp n8191
      · rw [b131071]; norm_num
      · rw [b524]; exact ⟨by linarith [(hb524_rng.2 hp).1], by linarith [(hb524_rng.2 hp).2]⟩
      · rw [b104]; exact ⟨by linarith [(hb104_rng hp).1], by linarith [(hb104_rng hp).2]⟩
    · rw [show β p = β_ov p from fixedBeta_of_not_fixed hfx]
      exact hβov_B p hp hfx
  refine masterU_64 hP hS hK hKr hNb D hD1 E hm T3 β hB ?_ hSL ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin _
    by_cases hfx : isFixed15 c
    · rcases hfx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain rfl := T3 p hp hd; rw [b3, b5]; linarith
      · obtain rfl := T5 p hp hd; rw [b5, b19]; linarith
      · obtain rfl := T19 p hp hd; rw [b19, b607]; linarith
      · have hle := hp607 p hp hd hmin; rw [b607]; linarith
      · obtain rfl := T7 p hp hd; rw [b7, b223]; linarith
      · have hle := hp223 p hp hd hmin; rw [b223]; linarith
      · obtain rfl := T31 p hp hd; rw [b31, b3967]; norm_num
      · obtain rfl := T3967 p hp hd; rw [b3967, b7933]; norm_num
      · obtain rfl := T7933 p hp hd; rw [b7933, b63463]; norm_num
      · have hge := T63463_25000 (hP p hp).1 hd (S4b 63463 (by norm_num) (by norm_num) (hPN 63463 m63463) p hp)
          (fun r hr hr2 hrd => by
            by_cases hrS : r ∈ S
            · exact Or.inr (hS25 r hrS)
            · have := hmin r hr hr2 hrS hrd; exact Or.inr (by omega))
        rw [b63463]
        exact step_ge (t := 3173149999) (by norm_num) hge (hB p hp).2 (by norm_num)
      · exact absurd hc n127
      · exact absurd hc n8191
      · have h131 := T131071_sharp (hP p hp).1 hd (S4b 131071 prime_131071 (by norm_num) (hPN 131071 m131071) p hp)
          (fun r hr hr2 hrd => by
            by_cases hrS : r ∈ S
            · exact Or.inr (hS25 r hrS)
            · have := hmin r hr hr2 hrS hrd; exact Or.inr (by omega))
        rw [b131071]
        rcases h131 with rfl | hge
        · have hnf : ¬ isFixed15 4194271 := by unfold isFixed15; omega
          have hbv : β 4194271 = β_gen 4194271 := by
            dsimp only [β]; rw [fixedBeta_of_not_fixed hnf, hβov_419]
          rw [hbv]
          have h419 := β_gen_4194271
          linarith
        · exact step_ge (t := 67108351) (by norm_num) hge (hB p hp).2 (by norm_num)
      · rw [b524]; exact hp524 p hp hc hd hmin
      · rw [b104]; exact hp104 p hp hc hd hmin
    · have hp_nf : ¬ isFixed15 p := not_fixed_parent_of_not_fixed hfx (hP c hc).1 (hP c hc).2 hd
      rw [show β p = β_ov p from fixedBeta_of_not_fixed hp_nf,
        show β c = β_ov c from fixedBeta_of_not_fixed hfx]
      exact hβov_step p hp c hc hfx hp_nf hd hmin
  · rw [b3, b7, b31, b127]; refine ⟨by linarith, by linarith, by norm_num, le_rfl⟩
  · rw [b8191]
  · rw [b131071]; norm_num
  · rw [b524]; exact hb524_rng.1
  · rw [b3, b7, b31, b127, b8191, b131071, b524]; exact hfin

-- Helper: b104_on <= β_gen 1048573 (using αge128(1048573) = 7875/10^6 <= αN 5 1048573)
lemma b104_le_β_gen : 1048574 / 1048573 * (2147477504 / 2147477502) ≤ β_gen 1048573 := by
  unfold β_gen
  rw [if_pos (by decide : isV105 1048573 = true)]
  have h1 := αge128_le_αN_succ 4 1048573
  have h2 : αge128 1048573 = 7875 / 1000000 := by unfold αge128 αge128Nat; norm_num
  rw [h2] at h1
  norm_num at h1 ⊢
  linarith

-- Helper: any S-leaf q ∈ L satisfies fixedBeta q ≤ β_ov q
lemma fixedBeta_le_ov_on_Sleaf {S : Finset ℕ} (hS25 : ∀ z ∈ S, 25000 ≤ z)
    {b607_p b223_p b524_val b104_val : ℚ} {β_ov : ℕ → ℚ}
    (hb104 : b104_val ≤ 1048574 / 1048573 * (2147477504 / 2147477502)) (h104ov : β_ov 1048573 = β_gen 1048573)
    {q : ℕ} (hq_ne1 : (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
    (hq_fac : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) :
    fixedBeta b607_p b223_p b524_val b104_val β_ov q ≤ β_ov q := by
  by_cases hfx : isFixed15 q
  · have hpow2 : ∀ k, (2 ^ k - 1 + 1) / 2 ^ (2 ^ k - 1 + 1).factorization 2 = 1 := fun k => by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.sub_add_cancel hpos, Nat.Prime.factorization_pow Nat.prime_two]
      simp [Nat.div_self (Nat.pos_of_ne_zero (pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)))]
    rcases hfx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hpow2 2) hq_ne1
    · have := hS25 3 (hq_fac 3 (by norm_num) (by norm_num) (by norm_num)); omega
    · have := hS25 5 (hq_fac 5 (by norm_num) (by norm_num) (by norm_num)); omega
    · have := hS25 19 (hq_fac 19 (by norm_num) (by norm_num) (by norm_num)); omega
    · exact absurd (hpow2 3) hq_ne1
    · have := hS25 7 (hq_fac 7 (by norm_num) (by norm_num) (by norm_num)); omega
    · exact absurd (hpow2 5) hq_ne1
    · have := hS25 31 (hq_fac 31 (by norm_num) (by norm_num) (by norm_num)); omega
    · have := hS25 3967 (hq_fac 3967 (by norm_num) (by norm_num) (by norm_num)); omega
    · have := hS25 7933 (hq_fac 7933 (by norm_num) (by norm_num) (by norm_num)); omega
    · exact absurd (hpow2 7) hq_ne1
    · exact absurd (hpow2 13) hq_ne1
    · exact absurd (hpow2 17) hq_ne1
    · exact absurd (hpow2 19) hq_ne1
    · dsimp only [fixedBeta]; norm_num
      rw [h104ov]
      exact (by linarith [hb104] : b104_val ≤ 1048574 / 1048573 * (2147477504 / 2147477502)).trans b104_le_β_gen
  · rw [fixedBeta_of_not_fixed hfx]

-- Helper: standard β_gen step for non-fixed c >= 20699
lemma β_gen_step_of_H2 {S P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hS25 : ∀ z ∈ S, 25000 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hc_nf : ¬ isFixed15 c) (hp_nf : ¬ isFixed15 p)
    (hd : c ∣ p + 1) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') :
    (1 + 1 / (c : ℚ)) * β_gen p ≤ β_gen c := by
  have hc20699 : 20699 ≤ c := by
    by_contra hlt
    have := hgap c hc (by omega)
    unfold isFixed15 at hc_nf; tauto
  have hp20699 : 20699 ≤ p := by
    by_contra hlt
    have := hgap p hp (by omega)
    unfold isFixed15 at hp_nf; tauto
  exact β_gen_step (hP c hc).1 (hP p hp).1 (hP p hp).2
    (isV105_of_mem_P hP T3 T5 T7 hc (by omega))
    (isV105_of_mem_P hP T3 T5 T7 hp (by omega)) hc20699 hd
    (fun r hr hr2 hrd => by
      by_cases hrS : r ∈ S
      · have := hS25 r hrS; omega
      · have := hmin r hr hr2 hrS hrd; omega)

-- Helper: standard fixed-parent bounds for 607, 223, 524287, 1048573 under gap 20699
lemma hp607_20699 {S P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hS25 : ∀ z ∈ S, 25000 ≤ z) (S4b : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933) (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (S1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (m607 : 607 ∈ P) (n19423 : 19423 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hd : 607 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → 607 ≤ c') :
    25128585 ≤ p := by
  have h1213 : p ≠ 1213 := fun h => by subst h; have := hgap 1213 hp (by decide); omega
  have h19423 : p ≠ 19423 := fun h => n19423 (h ▸ hp)
  refine T607_20699 (hP p hp).1 hd (S4b 607 (by norm_num) (by norm_num) (hPN 607 m607) p hp)
    (fun r hr hr2 hrd => ?_) h1213 h19423
  by_cases hrS : r ∈ S
  · exact Or.inr (by have := hS25 r hrS; omega)
  · have hge := hmin r hr hr2 hrS hrd
    by_cases hlt : r < 20699
    · rcases hgap r (S1 r hr hr2 hrS p hp hrd) hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl rfl
      · have := T3967 p hp hrd; subst this; omega
      · have := T7933 p hp hrd; subst this; omega
    · exact Or.inr (by omega)

lemma hp223_20699 {S P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hS25 : ∀ z ∈ S, 25000 ≤ z) (S4b : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933) (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (S1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (m223 : 223 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hd : 223 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → 223 ≤ c') :
    9231753 ≤ p := by
  have h1783 : p ≠ 1783 := fun h => by subst h; have := hgap 1783 hp (by decide); omega
  refine T223_20699 (hP p hp).1 hd (S4b 223 (by norm_num) (by norm_num) (hPN 223 m223) p hp)
    (fun r hr hr2 hrd => ?_) h1783
  by_cases hrS : r ∈ S
  · exact Or.inr (Or.inr (by have := hS25 r hrS; omega))
  · have hge := hmin r hr hr2 hrS hrd
    by_cases hlt : r < 20699
    · rcases hgap r (S1 r hr hr2 hrS p hp hrd) hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have := T3967 p hp hrd; subst this; omega
      · have := T7933 p hp hrd; subst this; omega
    · exact Or.inr (Or.inr (by omega))

lemma hp524_on {S P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hS25 : ∀ z ∈ S, 25000 ≤ z) (S4b : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    {b607_p b223_p : ℚ} {β_ov : ℕ → ℚ}
    (hB : ∀ p ∈ P, fixedBeta b607_p b223_p
      (524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)))
      (1048574 / 1048573 * (2147477504 / 2147477502)) β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    {p : ℕ} (hp : p ∈ P) (h524 : 524287 ∈ P) (hd : 524287 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → 524287 ≤ c') :
    (1 + 1 / 524287) * fixedBeta b607_p b223_p
      (524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)))
      (1048574 / 1048573 * (2147477504 / 2147477502)) β_ov p ≤
      524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) := by
  by_cases h104 : p = 1048573
  · subst h104; dsimp only [fixedBeta]; norm_num
  · have hge := T524287_no104 (hP p hp).1 hd (S4b 524287 (by norm_num) (by norm_num) (hPN 524287 h524) p hp)
      (fun r hr hr2 hrd => by
        by_cases hrS : r ∈ S
        · exact Or.inr (by have := hS25 r hrS; omega)
        · have := hmin r hr hr2 hrS hrd; exact Or.inr (by omega)) h104
    exact step_ge (t := 16777183) (by norm_num) hge (hB p hp) (by norm_num)

lemma hp104_on {S P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hS25 : ∀ z ∈ S, 25000 ≤ z) (S4b : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    {b607_p b223_p b524_val : ℚ} {β_ov : ℕ → ℚ}
    (hB : ∀ p ∈ P, fixedBeta b607_p b223_p b524_val
      (1048574 / 1048573 * (2147477504 / 2147477502)) β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    {p : ℕ} (hp : p ∈ P) (h104 : 1048573 ∈ P) (hd : 1048573 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → 1048573 ≤ c') :
    (1 + 1 / 1048573) * fixedBeta b607_p b223_p b524_val
      (1048574 / 1048573 * (2147477504 / 2147477502)) β_ov p ≤
      1048574 / 1048573 * (2147477504 / 2147477502) := by
  have hge := T1048573_25000 (hP p hp).1 hd (S4b 1048573 (by norm_num) (by norm_num) (hPN 1048573 h104) p hp)
    (fun r hr hr2 hrd => by
      by_cases hrS : r ∈ S
      · exact Or.inr (hS25 r hrS)
      · have := hmin r hr hr2 hrS hrd; exact Or.inr (by omega))
  exact step_ge (t := 2147477503) (by norm_num) hge (hB p hp) (by norm_num)

lemma fixedBeta_B_helper {P : Finset ℕ}
    {b607_p b223_p b524_val b104_val : ℚ} {β_ov : ℕ → ℚ}
    (hb607 : b607_p ≤ 607 / 606) (hb223 : b223_p ≤ 223 / 222)
    (hb524 : 524287 ∈ P → b524_val ≤ 524288 / 524286)
    (hb104 : 1048573 ∈ P → b104_val ≤ 1048574 / 1048572)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P)
    (hov : ∀ p ∈ P, ¬ isFixed15 p → β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    ∀ p ∈ P, fixedBeta b607_p b223_p b524_val b104_val β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  intro p hp
  by_cases hfx : isFixed15 p
  · rcases hfx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [fixedBeta]; norm_num; linarith
    · dsimp only [fixedBeta]; norm_num; linarith
    · dsimp only [fixedBeta]; norm_num; linarith
    · dsimp only [fixedBeta]; norm_num; linarith
    · dsimp only [fixedBeta]; norm_num; linarith
    · dsimp only [fixedBeta]; norm_num; linarith
    · dsimp only [fixedBeta]; norm_num
    · dsimp only [fixedBeta]; norm_num
    · dsimp only [fixedBeta]; norm_num
    · dsimp only [fixedBeta]; norm_num
    · exact absurd hp n127
    · exact absurd hp n8191
    · dsimp only [fixedBeta]; norm_num
    · dsimp only [fixedBeta]; norm_num; linarith [hb524 hp]
    · dsimp only [fixedBeta]; norm_num; linarith [hb104 hp]
  · rw [fixedBeta_of_not_fixed hfx]; exact hov p hp hfx

-- Override transition helpers for no141241, no282481, no564973
lemma step_override_direct {c p : ℕ} {ac βp : ℚ} (hcP : c.Prime) (hc20699 : 20699 ≤ c) (hc3 : c % 3 = 1)
    (hpP : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1) (hd : c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 20699 ≤ r)
    (hac0 : 0 ≤ ac) (hac1 : ac ≤ 1)
    (hβp : βp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (he0 : p = 2 * c - 1 → (1 + 1 / (c : ℚ)) * βp ≤ 1 + (1 + ac) / ((c : ℚ) - 1))
    (he2 : p ≠ 8 * c - 1)
    (he4 : p = 32 * c - 1 → 2 ≤ 32 * ac)
    (hbig : 2 ≤ 128 * ac) :
    (1 + 1 / (c : ℚ)) * βp ≤ 1 + (1 + ac) / ((c : ℚ) - 1) := by
  have hcop : Nat.Coprime 2 c := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hcP).mp h; omega
  obtain ⟨e, m, hmo, hj⟩ := split_odd hpP hp2 hcop hd
  have he_nn : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hβp1 : βp ≤ 1 + (1 + 1 : ℚ) / ((p : ℚ) - 1) := by
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hpP.two_le
    have hden : (p : ℚ) - 1 ≠ 0 := by linarith
    have heq : 1 + (1 + 1 : ℚ) / ((p : ℚ) - 1) = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by field_simp; ring
    linarith
  have hge_finish : ∀ M : ℕ, 2 ≤ M → M * c - 1 ≤ p → 2 ≤ (M : ℚ) * ac →
      (1 + 1 / (c : ℚ)) * βp ≤ 1 + (1 + ac) / ((c : ℚ) - 1) := fun M hM hge hMac => by
    have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
    refine (mul_le_mul_of_nonneg_left hβp1 h0).trans ?_
    have hge_q : (M : ℚ) * (c : ℚ) - 1 ≤ (p : ℚ) := by
      have h1 : 1 ≤ M * c := Nat.mul_le_mul (by omega : 1 ≤ M) (by omega : 1 ≤ c)
      have hcast : ((M * c - 1 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge
      rw [Nat.cast_sub h1] at hcast; push_cast at hcast; exact hcast
    exact step_pow2_aux (by omega) (M := (M : ℚ)) (ap := 1) (ac := ac)
      (by exact_mod_cast hM) (by norm_num) (by norm_num) hac0 hac1 hge_q (by linarith)
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    by_cases he6 : 6 ≤ e
    · have hpow : 2 ^ 6 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he6
      have hge : 128 * c - 1 ≤ p := by
        have : 2 * c * 64 ≤ 2 * c * 2 ^ e := Nat.mul_le_mul_left _ (by omega)
        omega
      exact hge_finish 128 (by decide) hge hbig
    · have helt : e < 6 := by omega
      interval_cases e
      · exact he0 (by omega)
      · omega
      · exact absurd (by omega : p = 8 * c - 1) he2
      · omega
      · exact hge_finish 32 (by decide) (by omega) (he4 (by omega))
      · omega
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * c * 2 ^ e * k, by rw [hj]; ring⟩
    have hrge : 20699 ≤ r := hmin r hr hr2 hrp
    have hmul : 64 ≤ 2 ^ e * (r * k) :=
      le_trans (by omega : 64 ≤ r) (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he_nn))
    have hge : 128 * c - 1 ≤ p := by
      have : 2 * c * 64 ≤ 2 * c * (2 ^ e * (r * k)) := Nat.mul_le_mul_left _ hmul
      omega
    exact hge_finish 128 (by decide) hge hbig

lemma no_child_of_70621 {S P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (h35 : 35311 ∈ S) {c : ℕ} (hc : c ∈ P) (hd : c ∣ 70621 + 1) : False := by
  have hcP := (hP c hc).1
  have h2 : c ∣ 2 * 35311 := hd
  rcases hcP.dvd_mul.mp h2 with h | h
  · exact (hP c hc).2 ((Nat.prime_dvd_prime_iff_eq hcP (by norm_num)).mp h)
  · have : c = 35311 := (Nat.prime_dvd_prime_iff_eq hcP (by norm_num)).mp h
    exact hPN c hc (this ▸ h35)

lemma no_child_of_282487 {S P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (h35 : 35311 ∈ S) {c : ℕ} (hc : c ∈ P) (hd : c ∣ 282487 + 1) : False := by
  have hcP := (hP c hc).1
  have h8 : c ∣ 2 ^ 3 * 35311 := hd
  rcases hcP.dvd_mul.mp h8 with h | h
  · exact (hP c hc).2 ((Nat.prime_dvd_prime_iff_eq hcP (by norm_num)).mp (hcP.dvd_of_dvd_pow h))
  · have : c = 35311 := (Nat.prime_dvd_prime_iff_eq hcP (by norm_num)).mp h
    exact hPN c hc (this ▸ h35)

lemma child_of_141241 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {c : ℕ} (hc : c ∈ P) (hd : c ∣ 141241 + 1) : c = 70621 := by
  have hcP := (hP c hc).1
  have h2 : c ∣ 2 * 70621 := hd
  rcases hcP.dvd_mul.mp h2 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hcP (by norm_num)).mp h) (hP c hc).2
  · exact (Nat.prime_dvd_prime_iff_eq hcP (by norm_num)).mp h

lemma ordOdd_70621 : (70621 + 1) / 2 ^ (70621 + 1).factorization 2 = 35311 := by
  have heq : 70621 + 1 = 2 ^ 1 * 35311 := by norm_num
  have hcop : ¬ 2 ∣ 35311 := by omega
  have hfac : (70621 + 1).factorization 2 = 1 := by
    rw [heq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hcop]
  rw [hfac]; norm_num

lemma ordOdd_282487 : (282487 + 1) / 2 ^ (282487 + 1).factorization 2 = 35311 := by
  have heq : 282487 + 1 = 2 ^ 3 * 35311 := by norm_num
  have hcop : ¬ 2 ∣ 35311 := by omega
  have hfac : (282487 + 1).factorization 2 = 3 := by
    rw [heq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hcop]
  rw [hfac]; norm_num

lemma has_exc_35311 : ∃ e ∈ allExcSpecs, e.z = 35311 := by
  have h : allExcSpecs0.any (fun e => e.z == 35311) = true := rfl
  obtain ⟨e, he, hez⟩ := List.any_eq_true.mp h
  exact ⟨e, by simp [allExcSpecs, he], beq_iff_eq.mp hez⟩

abbrev b524_on : ℚ := 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502))
abbrev b104_on : ℚ := 1048574 / 1048573 * (2147477504 / 2147477502)
abbrev b524_no104 : ℚ := 524288 / 524287 * (16777184 / 16777182)

lemma hfin_caseA :
    18446744073709551617 / 18446744073709551616 *
      ((4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (25128586 / 25128584))))) *
        (8 / 7 * (224 / 223 * (9231754 / 9231752))) *
        (32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))))) * 1) *
      (1 * (131072 / 131071 * (1 + 1128909 / (1000000 * 4194270))) * b524_on * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - 443 / 10000000))) < (2 : ℚ) := by
  norm_num [b524_on]

lemma hfin_no524 :
    18446744073709551617 / 18446744073709551616 *
      ((4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (25128586 / 25128584))))) *
        (8 / 7 * (224 / 223 * (9231754 / 9231752))) *
        (32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))))) * 1) *
      (1 * (131072 / 131071 * (1 + 1128909 / (1000000 * 4194270))) * 1 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - (1115218 / (1000000 * 35311) + 134937 / 10000000000)))) < (2 : ℚ) := by
  norm_num

lemma hfin_no104 :
    18446744073709551617 / 18446744073709551616 *
      ((4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (25128586 / 25128584))))) *
        (8 / 7 * (224 / 223 * (9231754 / 9231752))) *
        (32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))))) * 1) *
      (1 * (131072 / 131071 * (1 + 1128909 / (1000000 * 4194270))) * b524_no104 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - (1115218 / (1000000 * 35311) + 134937 / 10000000000)))) < (2 : ℚ) := by
  norm_num [b524_no104]

lemma hfin_miss :
    18446744073709551617 / 18446744073709551616 *
      ((4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (25128586 / 25128584))))) *
        (8 / 7 * (224 / 223 * (9231754 / 9231752))) *
        (32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))))) * 1) *
      (1 * (131072 / 131071 * (1 + 1128909 / (1000000 * 4194270))) * b524_on * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - (1085000 / (1000000 * 35311) + 134937 / 10000000000)))) < (2 : ℚ) := by
  norm_num [b524_on]

lemma hfin_P19 :
    18446744073709551617 / 18446744073709551616 *
      ((4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (77044082 / 77044080))))) *
        (8 / 7 * (224 / 223 * (30808788 / 30808786))) *
        (32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))))) * 1) *
      (1 * (131072 / 131071 * (1 + 1128909 / (1000000 * 4194270))) * b524_on * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - (1115218 / (1000000 * 35311) + 134937 / 10000000000)))) < (2 : ℚ) := by
  norm_num [b524_on]

-- =========================================================================
-- MAIN CONTRADICTION FOR H2 (MODULAR HELPER LEMMAS)
-- =========================================================================

lemma fixedBeta_nonneg {b607_p b223_p b524_val b104_val : ℚ} {β_ov : ℕ → ℚ}
    (hb607 : 0 ≤ b607_p) (hb223 : 0 ≤ b223_p) (hb524 : 0 ≤ b524_val) (hb104 : 0 ≤ b104_val)
    {q : ℕ} (hov : ¬ isFixed15 q → 0 ≤ β_ov q) :
    0 ≤ fixedBeta b607_p b223_p b524_val b104_val β_ov q := by
  by_cases hfx : isFixed15 q
  · rcases hfx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * b607_p))) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 5 = 6 / 5 * (20 / 19 * (608 / 607 * b607_p)) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 19 = 20 / 19 * (608 / 607 * b607_p) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 607 = 608 / 607 * b607_p by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 7 = 8 / 7 * (224 / 223 * b223_p) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 223 = 224 / 223 * b223_p by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 31 = 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998)))) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 3967 = 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998))) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 7933 = 7934 / 7933 * (63464 / 63463 * (3173150000 / 3173149998)) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 63463 = 63464 / 63463 * (3173150000 / 3173149998) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 127 = 1 by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 8191 = 1 by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 131071 = 131072 / 131071 * (1 + 1128909 / (1000000 * 4194270)) by dsimp only [fixedBeta]; norm_num]; positivity
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 524287 = b524_val by dsimp only [fixedBeta]; norm_num]; exact hb524
    · rw [show fixedBeta b607_p b223_p b524_val b104_val β_ov 1048573 = b104_val by dsimp only [fixedBeta]; norm_num]; exact hb104
  · rw [fixedBeta_of_not_fixed hfx]; exact hov hfx

lemma ge_20699_of_not_fixed {P : Finset ℕ}
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    {p : ℕ} (hp : p ∈ P) (hpn : ¬ isFixed15 p) : 20699 ≤ p := by
  by_contra hlt
  have := hgap p hp (by omega)
  unfold isFixed15 at hpn; tauto

lemma β_gen_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ β_gen p := by
  have h1 := (β_gen_bounds hp).1
  have h2 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  linarith

lemma P19_split {r : ℕ} (hr : r ∈ P19) :
    r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨ r = 7933 ∨
      r = 63463 ∨ 69078 ≤ r := by
  unfold P19 at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma fiber_35311_std {S P L : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (hL : ∀ q ∈ L, q ∈ P ∧ 2 ∣ q + 1 ∧ q % 3 = 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S)
    (β : ℕ → ℚ) (hβL : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ β_gen q) :
    ∏ q ∈ L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = 35311), β q ≤
      1 + 1115218 / (1000000 * 35311) := by
  by_cases hne : 35311 ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
  · obtain ⟨e, he, hez'⟩ := has_exc_35311
    have hcap := excSpec_bound_35311 he hez'
    have hp := (leaf_fiber_props hP hS25p T3 T5 T7 hL hne).2
    rw [← hez'] at hp
    have h1 := fiber_of_excSpec he (by omega) (by omega) _ hp β
      (fun q hq => hβL q (Finset.mem_filter.mp hq).1)
    rw [hez'] at h1
    have h2 : (e.cap : ℚ) / (1000000 * 35311) ≤ 1115218 / (1000000 * 35311) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcap) (by norm_num)
    linarith
  · have hemp : L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = 35311) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq heq; exact hne (Finset.mem_image.mpr ⟨q, hq, heq⟩)
    rw [hemp, Finset.prod_empty]; norm_num

lemma fiber_35311_miss {S P L : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P)
    (hL : ∀ q ∈ L, q ∈ P ∧ 2 ∣ q + 1 ∧ q % 3 = 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S)
    (β_ov : ℕ → ℚ) (b70 b282 b1129 : ℚ)
    (hovB : ∀ p ∈ P, ¬ isFixed15 p → 1 + 1 / (p : ℚ) ≤ β_ov p ∧ β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hb1 : 1 ≤ b70 ∧ 1 ≤ b282 ∧ 1 ≤ b1129)
    (h70 : 70621 ∈ P → β_ov 70621 ≤ b70)
    (h282 : 282487 ∈ P → β_ov 282487 ≤ b282)
    (h1129 : 1129951 ∈ P → β_ov 1129951 ≤ b1129)
    (hpr : b70 * b282 * b1129 * (1 + 8 / (6144 * 35311 - 8)) ≤ 1 + 1085000 / (1000000 * 35311)) :
    ∏ q ∈ L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = 35311),
      fixedBeta (25128586 / 25128584) (9231754 / 9231752) b524_on b104_on β_ov q ≤
      1 + 1085000 / (1000000 * 35311) := by
  by_cases hne : 35311 ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
  · have hp := (leaf_fiber_props hP hS25p T3 T5 T7 hL hne).2
    have hB_m := fixedBeta_B_helper (b607_p := 25128586 / 25128584)
      (b223_p := 9231754 / 9231752) (b524_val := b524_on) (b104_val := b104_on)
      (by norm_num) (by norm_num)
      (fun _ => by norm_num [b524_on]) (fun _ => by norm_num [b104_on]) n127 n8191
      (fun p hp hnf => (hovB p hp hnf).2)
    refine fiber_35311_of_bounds hp _ (fun q hq => ?_) hb1
      (fun hm => by
        rw [fixedBeta_of_not_fixed (by unfold isFixed15; omega)]
        exact h70 (hL 70621 (Finset.mem_filter.mp hm).1).1)
      (fun hm => by
        rw [fixedBeta_of_not_fixed (by unfold isFixed15; omega)]
        exact h282 (hL 282487 (Finset.mem_filter.mp hm).1).1)
      (fun hm => by
        rw [fixedBeta_of_not_fixed (by unfold isFixed15; omega)]
        exact h1129 (hL 1129951 (Finset.mem_filter.mp hm).1).1)
      hpr
    have hqP := (hL q (Finset.mem_filter.mp hq).1).1
    refine ⟨fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num [b524_on]) (by norm_num [b104_on])
      (fun hnf => by
        have h1 := (hovB q hqP hnf).1
        have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith),
      hB_m q hqP⟩
  · have hemp : L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = 35311) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq heq; exact hne (Finset.mem_image.mpr ⟨q, hq, heq⟩)
    rw [hemp, Finset.prod_empty]; norm_num

lemma close_caseB_miss {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (h35 : 35311 ∈ S)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm64 : 64 ≤ m)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P) (n19423 : 19423 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933)
    (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (β_ov : ℕ → ℚ)
    (hovB : ∀ p ∈ P, ¬ isFixed15 p → 1 + 1 / (p : ℚ) ≤ β_ov p ∧ β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hov419 : β_ov 4194271 = β_gen 4194271)
    (hov104 : β_ov 1048573 = β_gen 1048573)
    (hovStep : ∀ p ∈ P, ∀ c ∈ P, ¬ isFixed15 c → ¬ isFixed15 p → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * β_ov p ≤ β_ov c)
    (hovOther : ∀ q ∈ P, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 35311 →
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) → β_ov q ≤ β_gen q)
    (hfib35_m : ∀ L : Finset ℕ,
      (∀ q ∈ L, q ∈ P ∧ 2 ∣ q + 1 ∧ q % 3 = 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) →
      ∏ q ∈ L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = 35311),
        fixedBeta (25128586 / 25128584) (9231754 / 9231752) b524_on b104_on β_ov q ≤
        1 + 1085000 / (1000000 * 35311)) :
    False := by
  obtain ⟨S1, -, -, -, -, S4b, -, -⟩ := facts hP hK E
  have hge : ∀ z ∈ S, 25000 ≤ z := fun z hz => (hS25p z hz).2
  have hB_m := fixedBeta_B_helper (b607_p := 25128586 / 25128584)
    (b223_p := 9231754 / 9231752) (b524_val := b524_on) (b104_val := b104_on)
    (by norm_num) (by norm_num)
    (fun _ => by norm_num [b524_on]) (fun _ => by norm_num [b104_on]) n127 n8191
    (fun p hp hnf => (hovB p hp hnf).2)
  refine close_H2_branch hP hPN hNS hK hKr hge E hm64 hgap m3 m5 m7 m19 m31 m223 m607
    m3967 m7933 m63463 m131071 n8191 (25128586 / 25128584) (9231754 / 9231752) b524_on b104_on
    (1085000 / (1000000 * 35311) + 134937 / 10000000000) (by norm_num) β_ov
    (by norm_num) (by norm_num) ⟨by norm_num [b524_on], fun _ => by norm_num [b524_on]⟩ (fun _ => by norm_num [b104_on])
    hovB hov419 hovStep
    (fun p hp hd hmin => by
      have hgep := hp607_20699 hP hPN hge S4b T3967 T7933 hgap S1 m607 n19423 hp hd hmin
      have hq : (25128585 : ℚ) ≤ p := by exact_mod_cast hgep
      refine (hB_m p hp).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    (fun p hp hd hmin => by
      have hgep := hp223_20699 hP hPN hge S4b T3967 T7933 hgap S1 m223 hp hd hmin
      have hq : (9231753 : ℚ) ≤ p := by exact_mod_cast hgep
      refine (hB_m p hp).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    (fun p hp hc hd hmin => hp524_on hP hPN hge S4b hB_m hp hc hd hmin)
    (fun p hp hc hd hmin => hp104_on hP hPN hge S4b hB_m hp hc hd hmin)
    (fun L hL => leaf_prod_caseB hP hS25p hadm1 hadm2 hthin hz2 h35 T3 T5 T7 hL _
      (fun q hq => fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num [b524_on]) (by norm_num [b104_on])
        (fun hnf => by
          have h1 := (hovB q (hL q hq).1 hnf).1
          have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
          linarith))
      (fun q hq hne35 =>
        (fixedBeta_le_ov_on_Sleaf hge le_rfl hov104 (hL q hq).2.2.2.1 (hL q hq).2.2.2.2).trans
          (hovOther q (hL q hq).1 hne35 (hL q hq).2.2.2.1 (hL q hq).2.2.2.2))
      (1085000 / (1000000 * 35311)) (by norm_num) (by norm_num) (hfib35_m L hL))
    hfin_miss

lemma H2_caseB_P19 {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (h35 : 35311 ∈ S)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) (hKK1 : K ≤ K')
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm64 : 64 ≤ m)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P) (n19423 : 19423 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933)
    (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (hP19 : P19 ⊆ P) : False := by
  obtain ⟨S1, -, -, -, -, S4b, -, -⟩ := facts hP hK E
  have hge : ∀ z ∈ S, 25000 ≤ z := fun z hz => (hS25p z hz).2
  have hgap19 := gap19 hP hNS hK hKK1 E hP19
  have hS'_85616 := (S_erase35311_bounds h35 hge hadm1 hadm2 hthin).2.2.1
  have hB_B := fixedBeta_B_helper (b607_p := 77044082 / 77044080)
    (b223_p := 30808788 / 30808786) (b524_val := b524_on) (b104_val := b104_on)
    (by norm_num) (by norm_num) (fun _ => by norm_num [b524_on]) (fun _ => by norm_num [b104_on])
    n127 n8191 (fun p hp _ => (β_gen_bounds (hP p hp).1.two_le).2)
  refine close_H2_branch hP hPN hNS hK hKr hge E hm64 hgap m3 m5 m7 m19 m31
    m223 m607 m3967 m7933 m63463 m131071 n8191
    (77044082 / 77044080) (30808788 / 30808786) b524_on b104_on
    (1115218 / (1000000 * 35311) + 134937 / 10000000000) (by norm_num) β_gen
    (by norm_num) (by norm_num) ⟨by norm_num [b524_on], fun _ => by norm_num [b524_on]⟩
    (fun _ => by norm_num [b104_on])
    (fun p hp _ => β_gen_bounds (hP p hp).1.two_le) rfl
    (fun p hp c hc hcn hpn hd hmin => β_gen_step_of_H2 hP hge T3 T5 T7 hgap hp hc hcn hpn hd hmin)
    ?_ ?_
    (fun p hp hc hd hmin => hp524_on hP hPN hge S4b hB_B hp hc hd hmin)
    (fun p hp hc hd hmin => hp104_on hP hPN hge S4b hB_B hp hc hd hmin)
    (fun L hL => leaf_prod_caseB hP hS25p hadm1 hadm2 hthin hz2 h35 T3 T5 T7 hL _
      (fun q hq => fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num [b524_on]) (by norm_num [b104_on])
        (fun _ => β_gen_nonneg (hP q (hL q hq).1).1.two_le))
      (fun q hq _ => fixedBeta_le_ov_on_Sleaf hge le_rfl rfl (hL q hq).2.2.2.1 (hL q hq).2.2.2.2)
      (1115218 / (1000000 * 35311)) (by norm_num) (by norm_num)
      (fiber_35311_std hP hS25p T3 T5 T7 hL _ (fun q hq =>
        ⟨fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num [b524_on]) (by norm_num [b104_on])
          (fun _ => β_gen_nonneg (hP q (hL q hq).1).1.two_le),
         fixedBeta_le_ov_on_Sleaf hge le_rfl rfl (hL q hq).2.2.2.1 (hL q hq).2.2.2.2⟩)))
    hfin_P19
  · intro p hp hd hmin
    have h1213 : p ≠ 1213 := fun h => by subst h; have := hgap 1213 hp (by norm_num); omega
    have h19423 : p ≠ 19423 := fun h => n19423 (h ▸ hp)
    have hgep : 77044081 ≤ p :=
      T607_69078 (hP p hp).1 hd (S4b 607 (by norm_num) (by norm_num) (hPN 607 m607) p hp)
        (fun r hr hr2 hrd => by
          by_cases hrS : r ∈ S
          · by_cases hr35 : r = 35311
            · exact Or.inr (Or.inl hr35)
            · have := hS'_85616 r (Finset.mem_erase.mpr ⟨hr35, hrS⟩)
              exact Or.inr (Or.inr (by omega))
          · have hge607 := hmin r hr hr2 hrS hrd
            have hrP := S1 r hr hr2 hrS p hp hrd
            by_cases hr19 : r ∈ P19
            · rcases P19_split hr19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
              · omega
              · omega
              · omega
              · omega
              · omega
              · omega
              · exact Or.inl rfl
              · have := T3967 p hp hrd; subst this; omega
              · have := T7933 p hp hrd; subst this; omega
              · exact Or.inr (Or.inr (by omega))
              · exact Or.inr (Or.inr (by omega))
            · have := hgap19 r hrP hr19
              exact Or.inr (Or.inr (by omega)))
        h1213 h19423
    have hq : (77044081 : ℚ) ≤ p := by exact_mod_cast hgep
    refine (hB_B p hp).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · intro p hp hd hmin
    have h1783 : p ≠ 1783 := fun h => by subst h; have := hgap 1783 hp (by norm_num); omega
    have h223p := T223_69078 (hP p hp).1 hd (S4b 223 (by norm_num) (by norm_num) (hPN 223 m223) p hp)
      (fun r hr hr2 hrd => by
        by_cases hrS : r ∈ S
        · by_cases hr35 : r = 35311
          · exact Or.inr (Or.inr (Or.inl hr35))
          · have := hS'_85616 r (Finset.mem_erase.mpr ⟨hr35, hrS⟩)
            exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · have hge223 := hmin r hr hr2 hrS hrd
          have hrP := S1 r hr hr2 hrS p hp hrd
          by_cases hr19 : r ∈ P19
          · rcases P19_split hr19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
            · omega
            · omega
            · omega
            · omega
            · omega
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · have := T3967 p hp hrd; subst this; omega
            · have := T7933 p hp hrd; subst this; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
          · have := hgap19 r hrP hr19
            exact Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
      h1783
    rcases h223p with rfl | hgep
    · rw [fixedBeta_of_not_fixed (by unfold isFixed15; omega)]
      exact β_gen_17326207
    · have hq : (30808787 : ℚ) ≤ p := by exact_mod_cast hgep
      refine (hB_B p hp).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma H2_caseB_no141241 {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (h35 : 35311 ∈ S)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm64 : 64 ≤ m)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P) (n19423 : 19423 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933)
    (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (m141241 : 141241 ∉ P) : False := by
  have hge : ∀ z ∈ S, 25000 ≤ z := fun z hz => (hS25p z hz).2
  let β_ov : ℕ → ℚ := fun p => if p = 70621 then 1 + 17 / (16 * 70620) else β_gen p
  have hovB : ∀ p ∈ P, ¬ isFixed15 p → 1 + 1 / (p : ℚ) ≤ β_ov p ∧ β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp _ => by
      dsimp only [β_ov]; split_ifs with h70
      · subst h70; norm_num
      · exact β_gen_bounds (hP p hp).1.two_le
  refine close_caseB_miss hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
    m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423 T3 T5 T7 T3967 T7933
    β_ov hovB (by dsimp only [β_ov]; rw [if_neg (by decide)]) (by dsimp only [β_ov]; rw [if_neg (by decide)]) ?_ ?_ (fun L hL =>
      fiber_35311_miss hP hS25p T3 T5 T7 n127 n8191 hL β_ov (1 + 17 / (16 * 70620))
        (1 + 1504465 / (1000000 * 282486)) (1 + 1125275 / (1000000 * 1129950)) hovB (by norm_num)
        (fun _ => by dsimp only [β_ov]; rw [if_pos rfl])
        (fun _ => by dsimp only [β_ov]; rw [if_neg (by decide)]; exact β_gen_282487)
        (fun _ => by dsimp only [β_ov]; rw [if_neg (by decide)]; exact β_gen_1129951) (by norm_num))
  · intro p hp c hc hcn hpn hd hmin
    by_cases hp70 : p = 70621
    · subst hp70; exact absurd (no_child_of_70621 hP hPN h35 hc hd) id
    · by_cases hc70 : c = 70621
      · subst hc70
        have hp20699 : 20699 ≤ p := ge_20699_of_not_fixed hgap hp hpn
        have hst := step_override_direct (c := 70621) (p := p) (ac := 1 / 16) (βp := β_ov p)
          (by norm_num) (by norm_num) (by norm_num) (hP p hp).1 (hP p hp).2
          (mod3_of_isV105 (isV105_of_mem_P hP T3 T5 T7 hp (le_trans (by decide) hp20699)))
          hd (fun r hr hr2 hrd => by
            by_cases hrS : r ∈ S
            · exact le_trans (by decide) (hge r hrS)
            · exact le_trans (by decide) (hmin r hr hr2 hrS hrd))
          (by norm_num) (by norm_num) (hovB p hp hpn).2
          (fun h => False.elim (m141241 (by rw [show (141241 : ℕ) = 2 * 70621 - 1 by decide, ← h]; exact hp)))
          (fun h => not_prime_of_mul (a := 13) (b := 43459) (by decide) (by decide) (by decide) (h ▸ (hP p hp).1))
          (fun _ => by norm_num) (by norm_num)
        have hval : β_ov 70621 = 1 + 17 / (16 * 70620) := by dsimp only [β_ov]; rw [if_pos rfl]
        have hnum : (1 : ℚ) + (1 + 1 / 16) / ((70621 : ℚ) - 1) = 1 + 17 / (16 * 70620) := by norm_num
        rw [hval, ← hnum]; exact hst
      · dsimp only [β_ov]; rw [if_neg hp70, if_neg hc70]
        exact β_gen_step_of_H2 hP hge T3 T5 T7 hgap hp hc hcn hpn hd hmin
  · intro q _ hne35 _ _
    dsimp only [β_ov]; split_ifs with h70
    · subst h70; exact absurd ordOdd_70621 hne35
    · exact le_rfl

lemma H2_caseB_no282481 {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (h35 : 35311 ∈ S)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm64 : 64 ≤ m)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P) (n19423 : 19423 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933)
    (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (m70 : 70621 ∈ P) (m282481 : 282481 ∉ P) : False := by
  have hge : ∀ z ∈ S, 25000 ≤ z := fun z hz => (hS25p z hz).2
  let β_ov : ℕ → ℚ := fun p =>
    if p = 141241 then 1 + 65 / (64 * 141240)
    else if p = 70621 then 1 + 193 / (128 * 70620)
    else β_gen p
  have hovB : ∀ p ∈ P, ¬ isFixed15 p → 1 + 1 / (p : ℚ) ≤ β_ov p ∧ β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp _ => by
      dsimp only [β_ov]; split_ifs with h141 h70
      · subst h141; norm_num
      · subst h70; norm_num
      · exact β_gen_bounds (hP p hp).1.two_le
  refine close_caseB_miss hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
    m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423 T3 T5 T7 T3967 T7933
    β_ov hovB (by dsimp only [β_ov]; rw [if_neg (by decide), if_neg (by decide)])
    (by dsimp only [β_ov]; rw [if_neg (by decide), if_neg (by decide)]) ?_ ?_ (fun L hL =>
      fiber_35311_miss hP hS25p T3 T5 T7 n127 n8191 hL β_ov (1 + 193 / (128 * 70620))
        (1 + 1504465 / (1000000 * 282486)) (1 + 1125275 / (1000000 * 1129950)) hovB (by norm_num)
        (fun _ => by dsimp only [β_ov]; rw [if_neg (by decide), if_pos rfl])
        (fun _ => by dsimp only [β_ov]; rw [if_neg (by decide), if_neg (by decide)]; exact β_gen_282487)
        (fun _ => by dsimp only [β_ov]; rw [if_neg (by decide), if_neg (by decide)]; exact β_gen_1129951) (by norm_num))
  · intro p hp c hc hcn hpn hd hmin
    by_cases hp70 : p = 70621
    · subst hp70; exact absurd (no_child_of_70621 hP hPN h35 hc hd) id
    · by_cases hp141 : p = 141241
      · subst hp141
        have hc70 : c = 70621 := child_of_141241 hP hc hd
        subst hc70
        have h1 : β_ov 141241 = 1 + 65 / (64 * 141240) := by dsimp only [β_ov]; rw [if_pos rfl]
        have h2 : β_ov 70621 = 1 + 193 / (128 * 70620) := by dsimp only [β_ov]; rw [if_neg (by decide), if_pos rfl]
        rw [h1, h2]; norm_num
      · by_cases hc141 : c = 141241
        · subst hc141
          have hp20699 : 20699 ≤ p := ge_20699_of_not_fixed hgap hp hpn
          have hst := step_override_direct (c := 141241) (p := p) (ac := 1 / 64) (βp := β_ov p)
            (by norm_num) (by norm_num) (by norm_num) (hP p hp).1 (hP p hp).2
            (mod3_of_isV105 (isV105_of_mem_P hP T3 T5 T7 hp (le_trans (by decide) hp20699)))
            hd (fun r hr hr2 hrd => by
              by_cases hrS : r ∈ S
              · exact le_trans (by decide) (hge r hrS)
              · exact le_trans (by decide) (hmin r hr hr2 hrS hrd))
            (by norm_num) (by norm_num) (hovB p hp hpn).2
            (fun h => False.elim (m282481 (by rw [show (282481 : ℕ) = 2 * 141241 - 1 by decide, ← h]; exact hp)))
            (fun h => not_prime_of_mul (a := 29) (b := 38963) (by decide) (by decide) (by decide) (h ▸ (hP p hp).1))
            (fun h => absurd (h ▸ (hP p hp).1) (not_prime_of_mul (a := 7) (b := 645673) (by decide) (by decide) (by decide)))
            (by norm_num)
          have hval : β_ov 141241 = 1 + 65 / (64 * 141240) := by dsimp only [β_ov]; rw [if_pos rfl]
          have hnum : (1 : ℚ) + (1 + 1 / 64) / ((141241 : ℚ) - 1) = 1 + 65 / (64 * 141240) := by norm_num
          rw [hval, ← hnum]; exact hst
        · by_cases hc70 : c = 70621
          · subst hc70
            have hp20699 : 20699 ≤ p := ge_20699_of_not_fixed hgap hp hpn
            have hst := step_override_direct (c := 70621) (p := p) (ac := 65 / 128) (βp := β_ov p)
              (by norm_num) (by norm_num) (by norm_num) (hP p hp).1 (hP p hp).2
              (mod3_of_isV105 (isV105_of_mem_P hP T3 T5 T7 hp (le_trans (by decide) hp20699)))
              hd (fun r hr hr2 hrd => by
                by_cases hrS : r ∈ S
                · exact le_trans (by decide) (hge r hrS)
                · exact le_trans (by decide) (hmin r hr hr2 hrS hrd))
              (by norm_num) (by norm_num) (hovB p hp hpn).2
              (fun h => False.elim (hp141 h))
              (fun h => not_prime_of_mul (a := 13) (b := 43459) (by decide) (by decide) (by decide) (h ▸ (hP p hp).1))
              (fun _ => by norm_num) (by norm_num)
            have hval : β_ov 70621 = 1 + 193 / (128 * 70620) := by dsimp only [β_ov]; rw [if_neg (by decide), if_pos rfl]
            have hnum : (1 : ℚ) + (1 + 65 / 128) / ((70621 : ℚ) - 1) = 1 + 193 / (128 * 70620) := by norm_num
            rw [hval, ← hnum]; exact hst
          · dsimp only [β_ov]; rw [if_neg hp141, if_neg hp70, if_neg hc141, if_neg hc70]
            exact β_gen_step_of_H2 hP hge T3 T5 T7 hgap hp hc hcn hpn hd hmin
  · intro q _ hne35 _ hfac
    dsimp only [β_ov]; split_ifs with h141 h70
    · subst h141; exact absurd (hfac 70621 (by norm_num) (by norm_num) (by norm_num)) (hPN 70621 m70)
    · subst h70; exact absurd ordOdd_70621 hne35
    · exact le_rfl

lemma H2_caseB_no564973 {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (h35 : 35311 ∈ S)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm64 : 64 ≤ m)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P) (n19423 : 19423 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933)
    (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (m564973 : 564973 ∉ P) : False := by
  have hge : ∀ z ∈ S, 25000 ≤ z := fun z hz => (hS25p z hz).2
  let β_ov : ℕ → ℚ := fun p => if p = 282487 then 1 + 65 / (64 * 282486) else β_gen p
  have hovB : ∀ p ∈ P, ¬ isFixed15 p → 1 + 1 / (p : ℚ) ≤ β_ov p ∧ β_ov p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp _ => by
      dsimp only [β_ov]; split_ifs with h282
      · subst h282; norm_num
      · exact β_gen_bounds (hP p hp).1.two_le
  refine close_caseB_miss hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
    m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423 T3 T5 T7 T3967 T7933
    β_ov hovB (by dsimp only [β_ov]; rw [if_neg (by decide)]) (by dsimp only [β_ov]; rw [if_neg (by decide)]) ?_ ?_ (fun L hL =>
      fiber_35311_miss hP hS25p T3 T5 T7 n127 n8191 hL β_ov (1 + 1781312 / (1000000 * 70620))
        (1 + 65 / (64 * 282486)) (1 + 1125275 / (1000000 * 1129950)) hovB (by norm_num)
        (fun _ => by dsimp only [β_ov]; rw [if_neg (by decide)]; exact β_gen_70621)
        (fun _ => by dsimp only [β_ov]; rw [if_pos rfl])
        (fun _ => by dsimp only [β_ov]; rw [if_neg (by decide)]; exact β_gen_1129951) (by norm_num))
  · intro p hp c hc hcn hpn hd hmin
    by_cases hp282 : p = 282487
    · subst hp282; exact absurd (no_child_of_282487 hP hPN h35 hc hd) id
    · by_cases hc282 : c = 282487
      · subst hc282
        have hp20699 : 20699 ≤ p := ge_20699_of_not_fixed hgap hp hpn
        have hst := step_override_direct (c := 282487) (p := p) (ac := 1 / 64) (βp := β_ov p)
          (by norm_num) (by norm_num) (by norm_num) (hP p hp).1 (hP p hp).2
          (mod3_of_isV105 (isV105_of_mem_P hP T3 T5 T7 hp (le_trans (by decide) hp20699)))
          hd (fun r hr hr2 hrd => by
            by_cases hrS : r ∈ S
            · exact le_trans (by decide) (hge r hrS)
            · exact le_trans (by decide) (hmin r hr hr2 hrS hrd))
          (by norm_num) (by norm_num) (hovB p hp hpn).2
          (fun h => False.elim (m564973 (by rw [show (564973 : ℕ) = 2 * 282487 - 1 by decide, ← h]; exact hp)))
          (fun h => not_prime_of_mul (a := 5) (b := 451979) (by decide) (by decide) (by decide) (h ▸ (hP p hp).1))
          (fun h => absurd (h ▸ (hP p hp).1) (not_prime_of_mul (a := 7) (b := 1291369) (by decide) (by decide) (by decide)))
          (by norm_num)
        have hval : β_ov 282487 = 1 + 65 / (64 * 282486) := by dsimp only [β_ov]; rw [if_pos rfl]
        have hnum : (1 : ℚ) + (1 + 1 / 64) / ((282487 : ℚ) - 1) = 1 + 65 / (64 * 282486) := by norm_num
        rw [hval, ← hnum]; exact hst
      · dsimp only [β_ov]; rw [if_neg hp282, if_neg hc282]
        exact β_gen_step_of_H2 hP hge T3 T5 T7 hgap hp hc hcn hpn hd hmin
  · intro q _ hne35 _ _
    dsimp only [β_ov]; split_ifs with h282
    · subst h282; exact absurd ordOdd_282487 hne35
    · exact le_rfl

lemma H2_caseB_overrides {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (h35 : 35311 ∈ S)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm64 : 64 ≤ m)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P) (n19423 : 19423 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933)
    (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (hmiss : 70621 ∉ P ∨ 282487 ∉ P ∨ 1129951 ∉ P ∨ 141241 ∉ P ∨ 282481 ∉ P ∨ 564973 ∉ P) :
    False := by
  have hge : ∀ z ∈ S, 25000 ≤ z := fun z hz => (hS25p z hz).2
  have hgenB : ∀ p ∈ P, ¬ isFixed15 p → 1 + 1 / (p : ℚ) ≤ β_gen p ∧ β_gen p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp _ => β_gen_bounds (hP p hp).1.two_le
  have hgenStep : ∀ p ∈ P, ∀ c ∈ P, ¬ isFixed15 c → ¬ isFixed15 p → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * β_gen p ≤ β_gen c :=
    fun p hp c hc hcn hpn hd hmin => β_gen_step_of_H2 hP hge T3 T5 T7 hgap hp hc hcn hpn hd hmin
  have hclose := close_caseB_miss hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
    m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423 T3 T5 T7 T3967 T7933
  rcases hmiss with m70621 | m282487 | m1129951 | m141241 | m282481 | m564973
  · exact hclose β_gen hgenB rfl rfl hgenStep (fun _ _ _ _ _ => le_rfl) (fun L hL =>
      fiber_35311_miss hP hS25p T3 T5 T7 n127 n8191 hL β_gen 1 (1 + 1504465 / (1000000 * 282486))
        (1 + 1125275 / (1000000 * 1129950)) hgenB (by norm_num)
        (fun h => absurd h m70621) (fun _ => β_gen_282487) (fun _ => β_gen_1129951) (by norm_num))
  · exact hclose β_gen hgenB rfl rfl hgenStep (fun _ _ _ _ _ => le_rfl) (fun L hL =>
      fiber_35311_miss hP hS25p T3 T5 T7 n127 n8191 hL β_gen (1 + 1781312 / (1000000 * 70620)) 1
        (1 + 1125275 / (1000000 * 1129950)) hgenB (by norm_num)
        (fun _ => β_gen_70621) (fun h => absurd h m282487) (fun _ => β_gen_1129951) (by norm_num))
  · exact hclose β_gen hgenB rfl rfl hgenStep (fun _ _ _ _ _ => le_rfl) (fun L hL =>
      fiber_35311_miss hP hS25p T3 T5 T7 n127 n8191 hL β_gen (1 + 1781312 / (1000000 * 70620))
        (1 + 1504465 / (1000000 * 282486)) 1 hgenB (by norm_num)
        (fun _ => β_gen_70621) (fun _ => β_gen_282487) (fun h => absurd h m1129951) (by norm_num))
  · exact H2_caseB_no141241 hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
      m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423 T3 T5 T7 T3967 T7933 m141241
  · by_cases m70 : 70621 ∈ P
    · exact H2_caseB_no282481 hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
        m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423 T3 T5 T7 T3967 T7933 m70 m282481
    · exact hclose β_gen hgenB rfl rfl hgenStep (fun _ _ _ _ _ => le_rfl) (fun L hL =>
        fiber_35311_miss hP hS25p T3 T5 T7 n127 n8191 hL β_gen 1 (1 + 1504465 / (1000000 * 282486))
          (1 + 1125275 / (1000000 * 1129950)) hgenB (by norm_num)
          (fun h => absurd h m70) (fun _ => β_gen_282487) (fun _ => β_gen_1129951) (by norm_num))
  · exact H2_caseB_no564973 hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
      m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423 T3 T5 T7 T3967 T7933 m564973

lemma H2_caseB_no524_or_no104 {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hPN : ∀ p ∈ P, p ∉ S)
    (hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hz2 : ∃ z ∈ S, z % 3 = 2) (h35 : 35311 ∈ S)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm64 : 64 ≤ m)
    (hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (m223 : 223 ∈ P) (m607 : 607 ∈ P) (m3967 : 3967 ∈ P) (m7933 : 7933 ∈ P)
    (m63463 : 63463 ∈ P) (m131071 : 131071 ∈ P)
    (n127 : 127 ∉ P) (n8191 : 8191 ∉ P) (n19423 : 19423 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933)
    (T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463)
    (hmiss : 524287 ∉ P ∨ 1048573 ∉ P) : False := by
  obtain ⟨S1, -, -, -, -, S4b, -, -⟩ := facts hP hK E
  have hge : ∀ z ∈ S, 25000 ≤ z := fun z hz => (hS25p z hz).2
  have hgenB : ∀ p ∈ P, ¬ isFixed15 p → 1 + 1 / (p : ℚ) ≤ β_gen p ∧ β_gen p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp _ => β_gen_bounds (hP p hp).1.two_le
  have hgenStep : ∀ p ∈ P, ∀ c ∈ P, ¬ isFixed15 c → ¬ isFixed15 p → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * β_gen p ≤ β_gen c :=
    fun p hp c hc hcn hpn hd hmin => β_gen_step_of_H2 hP hge T3 T5 T7 hgap hp hc hcn hpn hd hmin
  rcases hmiss with h524 | h104
  · have hB_no524 := fixedBeta_B_helper (b607_p := 25128586 / 25128584)
      (b223_p := 9231754 / 9231752) (b524_val := 1) (b104_val := b104_on)
      (by norm_num) (by norm_num) (fun h => absurd h h524) (fun _ => by norm_num [b104_on])
      n127 n8191 (fun p hp _ => (β_gen_bounds (hP p hp).1.two_le).2)
    refine close_H2_branch hP hPN hNS hK hKr hge E hm64 hgap m3 m5 m7 m19 m31 m223 m607
      m3967 m7933 m63463 m131071 n8191 (25128586 / 25128584) (9231754 / 9231752) 1 b104_on
      (1115218 / (1000000 * 35311) + 134937 / 10000000000) (by norm_num) β_gen
      (by norm_num) (by norm_num) ⟨le_rfl, fun h => absurd h h524⟩ (fun _ => by norm_num [b104_on])
      hgenB rfl hgenStep
      (fun p hp hd hmin => by
        have hgep := hp607_20699 hP hPN hge S4b T3967 T7933 hgap S1 m607 n19423 hp hd hmin
        have hq : (25128585 : ℚ) ≤ p := by exact_mod_cast hgep
        refine (hB_no524 p hp).trans ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      (fun p hp hd hmin => by
        have hgep := hp223_20699 hP hPN hge S4b T3967 T7933 hgap S1 m223 hp hd hmin
        have hq : (9231753 : ℚ) ≤ p := by exact_mod_cast hgep
        refine (hB_no524 p hp).trans ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      (fun _ _ hc _ _ => absurd hc h524)
      (fun p hp hc hd hmin => hp104_on hP hPN hge S4b hB_no524 hp hc hd hmin)
      (fun L hL => leaf_prod_caseB hP hS25p hadm1 hadm2 hthin hz2 h35 T3 T5 T7 hL _
        (fun q hq => fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num [b104_on])
          (fun _ => β_gen_nonneg (hP q (hL q hq).1).1.two_le))
        (fun q hq _ => fixedBeta_le_ov_on_Sleaf hge le_rfl rfl (hL q hq).2.2.2.1 (hL q hq).2.2.2.2)
        (1115218 / (1000000 * 35311)) (by norm_num) (by norm_num)
        (fiber_35311_std hP hS25p T3 T5 T7 hL _ (fun q hq =>
          ⟨fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num [b104_on])
            (fun _ => β_gen_nonneg (hP q (hL q hq).1).1.two_le),
           fixedBeta_le_ov_on_Sleaf hge le_rfl rfl (hL q hq).2.2.2.1 (hL q hq).2.2.2.2⟩)))
      hfin_no524
  · have hB_no104 := fixedBeta_B_helper (b607_p := 25128586 / 25128584)
      (b223_p := 9231754 / 9231752) (b524_val := b524_no104) (b104_val := b104_on)
      (by norm_num) (by norm_num) (fun _ => by norm_num [b524_no104]) (fun _ => by norm_num [b104_on])
      n127 n8191 (fun p hp _ => (β_gen_bounds (hP p hp).1.two_le).2)
    refine close_H2_branch hP hPN hNS hK hKr hge E hm64 hgap m3 m5 m7 m19 m31 m223 m607
      m3967 m7933 m63463 m131071 n8191 (25128586 / 25128584) (9231754 / 9231752) b524_no104 b104_on
      (1115218 / (1000000 * 35311) + 134937 / 10000000000) (by norm_num) β_gen
      (by norm_num) (by norm_num) ⟨by norm_num [b524_no104], fun _ => by norm_num [b524_no104]⟩ (fun _ => by norm_num [b104_on])
      hgenB rfl hgenStep
      (fun p hp hd hmin => by
        have hgep := hp607_20699 hP hPN hge S4b T3967 T7933 hgap S1 m607 n19423 hp hd hmin
        have hq : (25128585 : ℚ) ≤ p := by exact_mod_cast hgep
        refine (hB_no104 p hp).trans ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      (fun p hp hd hmin => by
        have hgep := hp223_20699 hP hPN hge S4b T3967 T7933 hgap S1 m223 hp hd hmin
        have hq : (9231753 : ℚ) ≤ p := by exact_mod_cast hgep
        refine (hB_no104 p hp).trans ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      (fun p hp hc hd hmin => by
        have hgep := T524287_no104 (hP p hp).1 hd (S4b 524287 (by norm_num) (by norm_num) (hPN 524287 hc) p hp)
          (fun r hr hr2 hrd => by
            by_cases hrS : r ∈ S
            · exact Or.inr (by have := hge r hrS; omega)
            · have := hmin r hr hr2 hrS hrd; exact Or.inr (by omega))
          (fun h => h104 (h ▸ hp))
        exact step_ge (t := 16777183) (by norm_num) hgep (hB_no104 p hp) (by norm_num))
      (fun _ _ hc _ _ => absurd hc h104)
      (fun L hL => leaf_prod_caseB hP hS25p hadm1 hadm2 hthin hz2 h35 T3 T5 T7 hL _
        (fun q hq => fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num [b524_no104]) (by norm_num [b104_on])
          (fun _ => β_gen_nonneg (hP q (hL q hq).1).1.two_le))
        (fun q hq _ => fixedBeta_le_ov_on_Sleaf hge le_rfl rfl (hL q hq).2.2.2.1 (hL q hq).2.2.2.2)
        (1115218 / (1000000 * 35311)) (by norm_num) (by norm_num)
        (fiber_35311_std hP hS25p T3 T5 T7 hL _ (fun q hq =>
          ⟨fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num [b524_no104]) (by norm_num [b104_on])
            (fun _ => β_gen_nonneg (hP q (hL q hq).1).1.two_le),
           fixedBeta_le_ov_on_Sleaf hge le_rfl rfl (hL q hq).2.2.2.1 (hL q hq).2.2.2.2⟩)))
      hfin_no104

theorem H2_contradiction :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, fun n h _ S hS hadm1 hadm2 _ h3 h5 h7 h19 hres h16 _ h31 h223 h607 h3967 h48
    hthin hge hn8191 h7933 hn19423 h63463 h63463nsq h131071 h131071nsq _ hgap_n => ?_⟩
  exfalso
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hS25p : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z := fun z hz => ⟨((hS z).mp hz).1, hge z hz⟩
  have hz2 : ∃ z ∈ S, z % 3 = 2 := by
    obtain ⟨⟨z, hzS, _, hz2m⟩, _⟩ := hres S (Finset.Subset.refl S) hNS hadm2
    exact ⟨z, hzS, hz2m⟩
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m7933 := mem 7933 (by norm_num) h7933 (by norm_num) (by norm_num)
  have m63463 : 63463 ∈ P :=
    (hmem 63463).mpr ⟨by norm_num, by norm_num, h63463, fun hx => h63463nsq ((hS 63463).mp hx).2.2⟩
  have m131071 : 131071 ∈ P :=
    (hmem 131071).mpr ⟨prime_131071, by norm_num, h131071, fun hx => h131071nsq ((hS 131071).mp hx).2.2⟩
  have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
  have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1
  have hgap : ∀ q ∈ P, q < 20699 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933 :=
    fun q hq hlt => by
      obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
      rcases hgap_n q hqp hqn hlt with h | h
      · exact absurd h hq2
      · exact h
  have n127 : 127 ∉ P := fun h => by
    rcases hgap 127 h (by decide) with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> norm_num at h1
  have hN2 : 2 ∉ S := fun h => absurd (hge 2 h) (by decide)
  have hm64 : 64 ≤ padicValNat 2 n :=
    m_ge_64 hP hK hN2 E h16 m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (hPN 3 m3) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (hPN 5 m5) p hp 19 m19 hd (by norm_num)
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (hPN 7 m7) p hp 223 m223 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) (hPN 3967 m3967) p hp 7933 m7933 hd (by norm_num)
  have T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463 := fun p hp hd =>
    S2 7933 (by norm_num) (by norm_num) (hPN 7933 m7933) p hp 63463 m63463 hd (by norm_num)
  by_cases h35 : 35311 ∈ S
  · -- CASE B: 35311 ∈ S
    by_cases h524 : 524287 ∈ P
    · by_cases h104 : 1048573 ∈ P
      · by_cases hall : 70621 ∈ P ∧ 282487 ∈ P ∧ 1129951 ∈ P ∧ 141241 ∈ P ∧ 282481 ∈ P ∧ 564973 ∈ P
        · obtain ⟨m70621, m282487, m1129951, m141241, m282481, m564973⟩ := hall
          have hP19 : P19 ⊆ P := by
            intro x hx
            unfold P19 at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          exact H2_caseB_P19 hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKK1 hKr E hm64 hgap
            m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423
            T3 T5 T7 T3967 T7933 hP19
        · have hmiss : 70621 ∉ P ∨ 282487 ∉ P ∨ 1129951 ∉ P ∨ 141241 ∉ P ∨ 282481 ∉ P ∨ 564973 ∉ P := by
            tauto
          exact H2_caseB_overrides hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
            m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423
            T3 T5 T7 T3967 T7933 hmiss
      · exact H2_caseB_no524_or_no104 hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
          m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423
          T3 T5 T7 T3967 T7933 (Or.inr h104)
    · exact H2_caseB_no524_or_no104 hP hPN hNS hS25p hadm1 hadm2 hthin hz2 h35 hK hKr E hm64 hgap
        m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 m131071 n127 n8191 n19423
        T3 T5 T7 T3967 T7933 (Or.inl h524)
  · -- CASE A: 35311 ∉ S
    have hB_A := fixedBeta_B_helper (b607_p := 25128586 / 25128584)
      (b223_p := 9231754 / 9231752) (b524_val := b524_on) (b104_val := b104_on)
      (by norm_num) (by norm_num) (fun _ => by norm_num [b524_on]) (fun _ => by norm_num [b104_on])
      n127 n8191 (fun p hp _ => (β_gen_bounds (hP p hp).1.two_le).2)
    exact close_H2_branch hP hPN hNS hK hKr hge E hm64 hgap m3 m5 m7 m19 m31 m223 m607
      m3967 m7933 m63463 m131071 n8191 (25128586 / 25128584) (9231754 / 9231752) b524_on b104_on
      (443 / 10000000) (by norm_num) β_gen
      (by norm_num) (by norm_num) ⟨by norm_num [b524_on], fun _ => by norm_num [b524_on]⟩ (fun _ => by norm_num [b104_on])
      (fun p hp _ => β_gen_bounds (hP p hp).1.two_le) rfl
      (fun p hp c hc hcn hpn hd hmin => β_gen_step_of_H2 hP hge T3 T5 T7 hgap hp hc hcn hpn hd hmin)
      (fun p hp hd hmin => by
        have hgep := hp607_20699 hP hPN hge S4b T3967 T7933 hgap S1 m607 n19423 hp hd hmin
        have hq : (25128585 : ℚ) ≤ p := by exact_mod_cast hgep
        refine (hB_A p hp).trans ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      (fun p hp hd hmin => by
        have hgep := hp223_20699 hP hPN hge S4b T3967 T7933 hgap S1 m223 hp hd hmin
        have hq : (9231753 : ℚ) ≤ p := by exact_mod_cast hgep
        refine (hB_A p hp).trans ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      (fun p hp hc hd hmin => hp524_on hP hPN hge S4b hB_A hp hc hd hmin)
      (fun p hp hc hd hmin => hp104_on hP hPN hge S4b hB_A hp hc hd hmin)
      (fun L hL => leaf_prod_caseA hP hS25p hadm1 hadm2 hthin hz2 h35 T3 T5 T7 hL _
        (fun q hq =>
          ⟨fixedBeta_nonneg (by norm_num) (by norm_num) (by norm_num [b524_on]) (by norm_num [b104_on])
            (fun _ => β_gen_nonneg (hP q (hL q hq).1).1.two_le),
           fixedBeta_le_ov_on_Sleaf hge le_rfl rfl (hL q hq).2.2.2.1 (hL q hq).2.2.2.2⟩))
      hfin_caseA

end OMA.P_Erdos1052_H2R1H2

theorem oma_aux_4c284ca92a :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_H2R1H2.H2_contradiction

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2]
  have aux2 := oma_aux_4c284ca92a
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2] at aux2
  obtain ⟨oma_w0, aux2⟩ := aux2
  refine ⟨oma_w0, ?_⟩
  intros
  apply aux2
  all_goals assumption
