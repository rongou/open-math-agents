import OMAStatements.S_mo_433548
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_433548

section general
variable {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]

theorem pos_sqrt (hE : IsEuclideanField F) (x : F) (hx : 0 < x) :
    ∃ y : F, 0 < y ∧ y * y = x := by
  obtain ⟨y, hy⟩ := hE x hx
  refine ⟨|y|, ?_, by rw [← abs_mul, hy, abs_of_pos hx]⟩
  rcases eq_or_ne y 0 with h | h
  · rw [h, mul_zero] at hy; exact absurd hy (ne_of_lt hx)
  · exact abs_pos.mpr h

noncomputable def psq (hE : IsEuclideanField F) (x : F) : F :=
  if h : 0 < x then Classical.choose (pos_sqrt hE x h) else 0

theorem psq_spec (hE : IsEuclideanField F) (x : F) (hx : 0 < x) :
    0 < psq hE x ∧ psq hE x * psq hE x = x := by
  unfold psq; rw [dif_pos hx]; exact Classical.choose_spec (pos_sqrt hE x hx)

noncomputable def cs (hE : IsEuclideanField F) : ℕ → F × F
  | 0 => (0, 1)
  | n + 1 => (psq hE ((1 + (cs hE n).1) / 2), psq hE ((1 - (cs hE n).1) / 2))

theorem cs_inv (hE : IsEuclideanField F) : ∀ n : ℕ,
    0 ≤ (cs hE n).1 ∧ (cs hE n).1 < 1 ∧ 0 < (cs hE n).2 ∧
      (cs hE n).1 * (cs hE n).1 + (cs hE n).2 * (cs hE n).2 = 1
  | 0 => by simp [cs]
  | n + 1 => by
    obtain ⟨h0, h1, _, _⟩ := cs_inv hE n
    have p1 : (0 : F) < (1 + (cs hE n).1) / 2 := by linarith
    have p2 : (0 : F) < (1 - (cs hE n).1) / 2 := by linarith
    obtain ⟨a1, a2⟩ := psq_spec hE _ p1
    obtain ⟨b1, b2⟩ := psq_spec hE _ p2
    have e1 : (cs hE (n + 1)).1 = psq hE ((1 + (cs hE n).1) / 2) := rfl
    have e2 : (cs hE (n + 1)).2 = psq hE ((1 - (cs hE n).1) / 2) := rfl
    rw [e1, e2]
    refine ⟨a1.le, ?_, b1, ?_⟩
    · nlinarith
    · rw [a2, b2]; ring

theorem cs_succ (hE : IsEuclideanField F) (n : ℕ) :
    0 < (cs hE (n + 1)).1 ∧ 0 < (cs hE (n + 1)).2 ∧
      (cs hE (n + 1)).1 * (cs hE (n + 1)).1 = (1 + (cs hE n).1) / 2 ∧
      (cs hE (n + 1)).2 * (cs hE (n + 1)).2 = (1 - (cs hE n).1) / 2 := by
  obtain ⟨h0, h1, _, _⟩ := cs_inv hE n
  have p1 : (0 : F) < (1 + (cs hE n).1) / 2 := by linarith
  have p2 : (0 : F) < (1 - (cs hE n).1) / 2 := by linarith
  obtain ⟨a1, a2⟩ := psq_spec hE _ p1
  obtain ⟨b1, b2⟩ := psq_spec hE _ p2
  exact ⟨a1, b1, a2, b2⟩

theorem cs_pair (hE : IsEuclideanField F) : ∀ n : ℕ, ArchimedesPair n (cs hE n).1 (cs hE n).2
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨a, b, c, d⟩ := cs_succ hE n
    exact ⟨_, _, cs_pair hE n, a, b, c, d⟩

theorem pos_sq_inj {x y : F} (hx : 0 < x) (hy : 0 < y) (h : x * x = y * y) : x = y := by
  nlinarith [mul_pos hx hy]

theorem cs_uniq (hE : IsEuclideanField F) : ∀ (n : ℕ) (c s : F), ArchimedesPair n c s →
    c = (cs hE n).1 ∧ s = (cs hE n).2
  | 0, c, s, h => by
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, h2⟩
  | n + 1, c, s, h => by
    obtain ⟨c', s', hp, hc, hs, hcc, hss⟩ := h
    obtain ⟨rfl, rfl⟩ := cs_uniq hE n c' s' hp
    obtain ⟨a1, b1, a2, b2⟩ := cs_succ hE n
    exact ⟨pos_sq_inj hc a1 (hcc.trans a2.symm), pos_sq_inj hs b1 (hss.trans b2.symm)⟩

/-- shorthand -/
noncomputable def cc (hE : IsEuclideanField F) (n : ℕ) : F := (cs hE n).1
noncomputable def ss (hE : IsEuclideanField F) (n : ℕ) : F := (cs hE n).2

theorem ss_double (hE : IsEuclideanField F) (n : ℕ) :
    ss hE n = 2 * ss hE (n + 1) * cc hE (n + 1) := by
  obtain ⟨_, _, h2, h3⟩ := cs_inv hE n
  obtain ⟨a1, b1, a2, b2⟩ := cs_succ hE n
  unfold ss cc
  apply pos_sq_inj h2 (by positivity)
  have : (2 * (cs hE (n + 1)).2 * (cs hE (n + 1)).1) * (2 * (cs hE (n + 1)).2 * (cs hE (n + 1)).1)
      = 4 * ((cs hE (n + 1)).2 * (cs hE (n + 1)).2) * ((cs hE (n + 1)).1 * (cs hE (n + 1)).1) := by
    ring
  rw [this, a2, b2]
  linear_combination h3

theorem cc_sq_ge (hE : IsEuclideanField F) (n : ℕ) (hn : 1 ≤ n) :
    1 / 2 ≤ cc hE n * cc hE n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, _, a2, _⟩ := cs_succ hE m
  obtain ⟨h0, _, _, _⟩ := cs_inv hE m
  unfold cc; rw [a2]; linarith

theorem cc_pos (hE : IsEuclideanField F) (n : ℕ) (hn : 1 ≤ n) : 0 < cc hE n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (cs_succ hE m).1

theorem cc_lt_one (hE : IsEuclideanField F) (n : ℕ) : cc hE n < 1 := (cs_inv hE n).2.1
theorem cc_nonneg (hE : IsEuclideanField F) (n : ℕ) : 0 ≤ cc hE n := (cs_inv hE n).1
theorem ss_pos (hE : IsEuclideanField F) (n : ℕ) : 0 < ss hE n := (cs_inv hE n).2.2.1
theorem circ (hE : IsEuclideanField F) (n : ℕ) : cc hE n * cc hE n + ss hE n * ss hE n = 1 :=
  (cs_inv hE n).2.2.2

theorem cc_succ_sq (hE : IsEuclideanField F) (n : ℕ) :
    cc hE (n + 1) * cc hE (n + 1) = (1 + cc hE n) / 2 := (cs_succ hE n).2.2.1

theorem ss_lower (hE : IsEuclideanField F) : ∀ n : ℕ, 1 ≤ ss hE n * 2 ^ n
  | 0 => by simp [ss, cs]
  | n + 1 => by
    have ih := ss_lower hE n
    have hd := ss_double hE n
    have hc := cc_lt_one hE (n + 1)
    have hcp := cc_pos hE (n + 1) (by omega)
    have hs := ss_pos hE (n + 1)
    have hp : (0 : F) < 2 ^ n := by positivity
    rw [hd] at ih
    rw [pow_succ]
    nlinarith [mul_pos hs hp]

noncomputable def AA (hE : IsEuclideanField F) (n : ℕ) : F := 2 ^ (n + 2) * ss hE n
noncomputable def BB (hE : IsEuclideanField F) (n : ℕ) : F := 2 ^ (n + 2) * (ss hE n / cc hE n)

theorem insc_iff (hE : IsEuclideanField F) (n : ℕ) (a : F) :
    IsInscribedPerimeter n a ↔ 1 ≤ n ∧ a = AA hE n := by
  constructor
  · rintro ⟨hn, c, s, hp, rfl⟩
    obtain ⟨rfl, rfl⟩ := cs_uniq hE n c s hp
    exact ⟨hn, rfl⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨hn, _, _, cs_pair hE n, rfl⟩

theorem circ_iff (hE : IsEuclideanField F) (n : ℕ) (b : F) :
    IsCircumscribedPerimeter n b ↔ 1 ≤ n ∧ b = BB hE n := by
  constructor
  · rintro ⟨hn, c, s, hp, rfl⟩
    obtain ⟨rfl, rfl⟩ := cs_uniq hE n c s hp
    exact ⟨hn, rfl⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨hn, _, _, cs_pair hE n, rfl⟩

/-- step of the inscribed perimeters, multiplied out -/
theorem AA_step (hE : IsEuclideanField F) (n : ℕ) :
    1 / (4 : F) ^ (n + 1) < AA hE (n + 1) - AA hE n := by
  set p : F := 2 ^ n with hp
  have hp0 : 0 < p := by positivity
  set s' := ss hE (n + 1)
  set c' := cc hE (n + 1)
  have hd : ss hE n = 2 * s' * c' := ss_double hE n
  have hcirc : c' * c' + s' * s' = 1 := circ hE (n + 1)
  have hc1 : c' < 1 := cc_lt_one hE (n + 1)
  have hc0 : 0 < c' := cc_pos hE (n + 1) (by omega)
  have hs0 : 0 < s' := ss_pos hE (n + 1)
  have hl : 1 ≤ s' * (2 * p) := by
    have := ss_lower hE (n + 1); rw [pow_succ] at this; linarith
  have e4 : (4 : F) ^ (n + 1) = 4 * (p * p) := by
    rw [hp, pow_succ, ← mul_pow]; norm_num; ring
  have eA : AA hE (n + 1) - AA hE n = 8 * p * s' * (1 - c') := by
    unfold AA; rw [hd, hp]; ring
  rw [e4, eA, div_lt_iff₀ (by positivity)]
  have h1 : s' * s' < 2 * (1 - c') := by nlinarith
  have u3 : 1 ≤ (s' * (2 * p)) * (s' * (2 * p)) * (s' * (2 * p)) := by
    have h0 : 1 ≤ (s' * (2 * p)) * (s' * (2 * p)) := by nlinarith
    nlinarith
  have key : 8 * p * s' * (1 - c') * (4 * (p * p)) > 2 * ((s' * (2 * p)) * (s' * (2 * p)) * (s' * (2 * p))) := by
    have : 8 * p * s' * (1 - c') * (4 * (p * p)) - 2 * ((s' * (2 * p)) * (s' * (2 * p)) * (s' * (2 * p)))
        = 16 * p * p * p * s' * (2 * (1 - c') - s' * s') := by ring
    have : 0 < 16 * p * p * p * s' * (2 * (1 - c') - s' * s') := by
      have : 0 < 2 * (1 - c') - s' * s' := by linarith
      positivity
    linarith
  linarith

theorem BB_step (hE : IsEuclideanField F) (n : ℕ) (hn : 1 ≤ n) :
    1 / (4 : F) ^ n < BB hE n - BB hE (n + 1) := by
  set p : F := 2 ^ n with hp
  have hp0 : 0 < p := by positivity
  set s' := ss hE (n + 1)
  set c' := cc hE (n + 1)
  set c := cc hE n
  have hd : ss hE n = 2 * s' * c' := ss_double hE n
  have hcirc : c' * c' + s' * s' = 1 := circ hE (n + 1)
  have hcs : c' * c' = (1 + c) / 2 := cc_succ_sq hE n
  have hc1 : c' < 1 := cc_lt_one hE (n + 1)
  have hc0 : 0 < c' := cc_pos hE (n + 1) (by omega)
  have hcc0 : 0 < c := cc_pos hE n hn
  have hcc1 : c < 1 := cc_lt_one hE n
  have hs0 : 0 < s' := ss_pos hE (n + 1)
  have hl : 1 ≤ s' * (2 * p) := by
    have := ss_lower hE (n + 1); rw [pow_succ] at this; linarith
  have e4 : (4 : F) ^ n = p * p := by
    rw [hp, ← mul_pow]; norm_num
  have eB : BB hE n - BB hE (n + 1) = 8 * p * s' * s' * s' / (c * c') := by
    have q1 : (2 : F) ^ (n + 2) = 4 * p := by rw [hp, pow_add]; norm_num; ring
    have q2 : (2 : F) ^ (n + 1 + 2) = 8 * p := by rw [hp, pow_add, pow_add]; norm_num; ring
    unfold BB; rw [hd, q1, q2]
    rw [eq_div_iff (by positivity)]
    have l : (4 * p * (2 * s' * c' / c) - 8 * p * (s' / c')) * (c * c') =
        8 * p * s' * (c' * c' - c) := by field_simp; ring
    rw [l]
    linear_combination (-8 * p * s') * hcirc + (16 * p * s') * hcs
  rw [e4, eB, div_lt_div_iff₀ (by positivity) (by positivity)]
  have u3 : 1 ≤ (s' * (2 * p)) * (s' * (2 * p)) * (s' * (2 * p)) := by
    have h0 : 1 ≤ (s' * (2 * p)) * (s' * (2 * p)) := by nlinarith
    nlinarith
  have hcc' : c * c' < 1 := by nlinarith
  have : 1 * (c * c') < 8 * p * s' * s' * s' * (p * p) := by
    have e : 8 * p * s' * s' * s' * (p * p) = (s' * (2 * p)) * (s' * (2 * p)) * (s' * (2 * p)) := by
      ring
    rw [e]; linarith
  linarith

theorem AA_lt_BB (hE : IsEuclideanField F) (n : ℕ) (hn : 1 ≤ n) : 0 < BB hE n - AA hE n := by
  have hc0 := cc_pos hE n hn
  have hc1 := cc_lt_one hE n
  have hs := ss_pos hE n
  have : BB hE n - AA hE n = 2 ^ (n + 2) * ss hE n * (1 - cc hE n) / cc hE n := by
    unfold BB AA; field_simp
  rw [this]
  have : 0 < 1 - cc hE n := by linarith
  positivity

theorem AA_mono (hE : IsEuclideanField F) (n : ℕ) : ∀ k, AA hE n ≤ AA hE (n + k)
  | 0 => le_rfl
  | k + 1 => by
    have := AA_step hE (n + k)
    have : (0 : F) < 1 / 4 ^ (n + k + 1) := by positivity
    have := AA_mono hE n k
    rw [← add_assoc]; linarith

theorem BB_anti (hE : IsEuclideanField F) (n : ℕ) (hn : 1 ≤ n) : ∀ k, BB hE (n + k) ≤ BB hE n
  | 0 => le_rfl
  | k + 1 => by
    have := BB_step hE (n + k) (by omega)
    have : (0 : F) < 1 / 4 ^ (n + k) := by positivity
    have := BB_anti hE n hn k
    rw [← add_assoc]; linarith

theorem AA_le (hE : IsEuclideanField F) {n m : ℕ} (h : n ≤ m) : AA hE n ≤ AA hE m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; exact AA_mono hE n k

theorem BB_le (hE : IsEuclideanField F) {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) :
    BB hE m ≤ BB hE n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; exact BB_anti hE n hn k

theorem AA_lt_BB' (hE : IsEuclideanField F) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    AA hE n < BB hE m := by
  have h1 := AA_le hE (le_max_left n m)
  have h2 := BB_le hE hm (le_max_right n m)
  have h3 := AA_lt_BB hE (max n m) (le_trans hn (le_max_left n m))
  linarith

theorem BB_one (hE : IsEuclideanField F) : BB hE 1 = 8 := by
  obtain ⟨a1, b1, a2, b2⟩ := cs_succ hE 0
  have z : (cs hE 0).1 = 0 := rfl
  rw [z] at a2 b2
  unfold BB ss cc
  have : (cs hE (0 + 1)).2 = (cs hE (0 + 1)).1 := pos_sq_inj b1 a1 (by rw [a2, b2]; norm_num)
  rw [show (1 : ℕ) = 0 + 1 from rfl, this, div_self (ne_of_gt a1)]; norm_num

theorem gap_bound (hE : IsEuclideanField F) (n : ℕ) (hn : 1 ≤ n) :
    BB hE n - AA hE n < 8 / 2 ^ n := by
  have eG : BB hE n - AA hE n = 4 * 2 ^ n * ss hE n * (1 - cc hE n) / cc hE n := by
    have := cc_pos hE n hn
    unfold BB AA; rw [pow_add]; field_simp; ring
  set p : F := 2 ^ n with hp
  have hp0 : 0 < p := by positivity
  set s := ss hE n
  set c := cc hE n
  have hc0 : 0 < c := cc_pos hE n hn
  have hc1 : c < 1 := cc_lt_one hE n
  have hs0 : 0 < s := ss_pos hE n
  have hcirc : c * c + s * s = 1 := circ hE n
  have hcsq : 1 / 2 ≤ c * c := cc_sq_ge hE n hn
  rw [eG, div_lt_div_iff₀ hc0 hp0]
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · -- n = 1: c = s, c * c = 1/2
    have hcs : c * c = 1 / 2 := by
      have := cc_succ_sq hE 0
      have z : cc hE 0 = 0 := rfl
      rw [z] at this
      show cc hE (0 + 1) * cc hE (0 + 1) = 1 / 2
      rw [this]; norm_num
    have hsc : s = c := by
      apply pos_sq_inj hs0 hc0; linarith
    rw [hsc, hp]; norm_num
    nlinarith
  · -- n ≥ 2: use A n < B n ≤ B 1 = 8, so s * p < 2
    have hB := BB_le hE (le_refl 1) hn
    rw [BB_one] at hB
    have hAB := AA_lt_BB hE n hn
    have hsp : s * p < 2 := by
      have : AA hE n = 4 * p * s := by unfold AA; rw [hp, pow_add]; ring
      linarith
    have hp4 : 4 ≤ p := by
      rw [hp]
      calc (4 : F) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h2
    -- 4 p s (1-c) * p < 8 c ; (1 - c)(1 + c) = s^2, c(1+c) ≥ 1
    have h1c : (1 - c) * (1 + c) = s * s := by linarith
    have hcc : 1 ≤ c * (1 + c) := by nlinarith
    -- 4 p s (1 - c) p (1 + c) = 4 p^2 s^3 < 4 * 8 / p ... work multiplicatively
    have key : 4 * p * s * (1 - c) * p * (1 + c) < 8 * c * (1 + c) := by
      have e : 4 * p * s * (1 - c) * p * (1 + c) = 4 * (s * p) * (s * p) * s := by
        rw [show 4 * p * s * (1 - c) * p * (1 + c) = 4 * p * s * p * ((1 - c) * (1 + c)) by ring,
          h1c]; ring
      rw [e]
      have hsp' : 0 < s * p := by positivity
      have : s * 4 ≤ s * p := by nlinarith
      have hs2 : s < 1 / 2 := by linarith
      have hsp2 : (s * p) * (s * p) < 4 := by nlinarith
      have h3 : (s * p) * (s * p) * s < 4 * (1 / 2) :=
        mul_lt_mul'' hsp2 hs2 (by positivity) hs0.le
      nlinarith
    have : 0 < 1 + c := by linarith
    nlinarith


theorem pi_iff (hE : IsEuclideanField F) (x : F) :
    PiGap x ↔ ∀ n : ℕ, 1 ≤ n → AA hE n < x ∧ x < BB hE n := by
  constructor
  · rintro ⟨hd, hu⟩ n hn
    constructor
    · by_contra h
      push Not at h
      exact hd ⟨AA hE n, ⟨n, (insc_iff hE n _).2 ⟨hn, rfl⟩⟩, h⟩
    · by_contra h
      push Not at h
      exact hu ⟨BB hE n, ⟨n, (circ_iff hE n _).2 ⟨hn, rfl⟩⟩, h⟩
  · intro h
    constructor
    · rintro ⟨a, ⟨n, ha⟩, hxa⟩
      obtain ⟨hn, rfl⟩ := (insc_iff hE n a).1 ha
      linarith [(h n hn).1]
    · rintro ⟨b, ⟨n, hb⟩, hbx⟩
      obtain ⟨hn, rfl⟩ := (circ_iff hE n b).1 hb
      linarith [(h n hn).2]

theorem insc_lt_circ (hE : IsEuclideanField F) (a b : F) (ha : InInscribedSet a)
    (hb : InCircumscribedSet b) : a < b := by
  obtain ⟨n, ha⟩ := ha
  obtain ⟨m, hb⟩ := hb
  obtain ⟨hn, rfl⟩ := (insc_iff hE n a).1 ha
  obtain ⟨hm, rfl⟩ := (circ_iff hE m b).1 hb
  exact AA_lt_BB' hE hn hm

theorem part1_impl (hE : IsEuclideanField F) :
      (∀ n : ℕ, 1 ≤ n →
        ∃ c s : F,
          ArchimedesPair n c s ∧
          (∀ c' s', ArchimedesPair n c' s' → c' = c ∧ s' = s) ∧
          OnUnitCircle (c, s) ∧
          0 < c ∧ 0 < s ∧
          EuclidDist (c, s) (c, -s) (2 * s) ∧
          EuclidDist (1, s / c) (1, -(s / c)) (2 * (s / c))) ∧
      (∀ a b : F, InInscribedSet a → InCircumscribedSet b → a < b) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ a1 a2 b1 b2 : F,
        IsInscribedPerimeter n a1 → IsInscribedPerimeter (n + 1) a2 →
        IsCircumscribedPerimeter n b1 → IsCircumscribedPerimeter (n + 1) b2 →
        (1 : F) / (4 : F) ^ (n + 1) < a2 - a1 ∧
        (1 : F) / (4 : F) ^ n < b1 - b2 ∧
        0 < b1 - a1 ∧ b1 - a1 < (8 : F) / (2 : F) ^ n) := by
  refine ⟨?_, insc_lt_circ hE, ?_⟩
  · intro n hn
    have hc := cc_pos hE n hn
    have hs := ss_pos hE n
    refine ⟨cc hE n, ss hE n, cs_pair hE n, cs_uniq hE n, circ hE n, hc, hs,
      ⟨by linarith, by dsimp only; ring⟩, ⟨by positivity, by dsimp only; ring⟩⟩
  · intro n hn a1 a2 b1 b2 h1 h2 h3 h4
    obtain ⟨_, rfl⟩ := (insc_iff hE _ _).1 h1
    obtain ⟨_, rfl⟩ := (insc_iff hE _ _).1 h2
    obtain ⟨_, rfl⟩ := (circ_iff hE _ _).1 h3
    obtain ⟨_, rfl⟩ := (circ_iff hE _ _).1 h4
    exact ⟨AA_step hE n, BB_step hE n hn, AA_lt_BB hE n hn, gap_bound hE n hn⟩

theorem nat_lt_two_pow_F (N : ℕ) : (N : F) < (2 : F) ^ N := by
  have : N < 2 ^ N := Nat.lt_two_pow_self
  exact_mod_cast this

theorem pi_close (hE : IsEuclideanField F) {x y : F} (hx : PiGap x) (hy : PiGap y) (n : ℕ)
    (hn : 1 ≤ n) : |y - x| < 8 / 2 ^ n := by
  have h1 := (pi_iff hE x).1 hx n hn
  have h2 := (pi_iff hE y).1 hy n hn
  have := gap_bound hE n hn
  rw [abs_lt]; constructor <;> linarith

theorem part2a_impl (hE : IsEuclideanField F) (hA : IsArchimedean F) :
    ∀ x y : F, PiGap x → PiGap y → x = y := by
  intro x y hx hy
  by_contra hne
  have hd : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨N, hN⟩ := hA (8 / |y - x|)
  have hc := pi_close hE hx hy (N + 1) (by omega)
  have h2 : (N : F) < 2 ^ (N + 1) := by
    have := nat_lt_two_pow_F (F := F) N
    have : (2 : F) ^ N ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h3 : 8 / |y - x| < 2 ^ (N + 1) := lt_trans hN h2
  rw [div_lt_iff₀ hd] at h3
  rw [lt_div_iff₀ (by positivity)] at hc
  linarith

theorem dedekind_arch (hD : IsDedekindComplete F) : IsArchimedean F := by
  intro x
  by_contra h
  push Not at h
  obtain ⟨s, hs1, hs2⟩ := hD (fun y => ∃ N : ℕ, y = N) ⟨0, 0, by simp⟩
    ⟨x, by rintro y ⟨N, rfl⟩; exact h N⟩
  have : s ≤ s - 1 := hs2 (s - 1) (by
    rintro y ⟨N, rfl⟩
    have := hs1 _ ⟨N + 1, rfl⟩
    push_cast at this; linarith)
  linarith

theorem dedekind_euclid (hD : IsDedekindComplete F) : IsEuclideanField F := by
  intro x hx
  obtain ⟨s, hs1, hs2⟩ := hD (fun y => 0 ≤ y ∧ y * y ≤ x) ⟨0, le_rfl, by simp; exact hx.le⟩
    ⟨max 1 x, by
      rintro y ⟨hy0, hy⟩
      by_contra h
      push Not at h
      have h1 : 1 < y := lt_of_le_of_lt (le_max_left _ _) h
      have h2 : x < y := lt_of_le_of_lt (le_max_right _ _) h
      nlinarith⟩
  have hm : 0 < min 1 x := lt_min one_pos hx
  have hspos : 0 < s := by
    have : min 1 x ≤ s := hs1 _ ⟨hm.le, by
      have h1 : min 1 x ≤ 1 := min_le_left _ _
      have h2 : min 1 x ≤ x := min_le_right _ _
      nlinarith⟩
    linarith
  refine ⟨s, ?_⟩
  rcases lt_trichotomy (s * s) x with h | h | h
  · exfalso
    set e := min 1 ((x - s * s) / (2 * s + 1)) with he
    have he0 : 0 < e := lt_min one_pos (div_pos (by linarith) (by linarith))
    have he1 : e ≤ 1 := min_le_left _ _
    have he2 : e ≤ (x - s * s) / (2 * s + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at he2
    have : s + e ≤ s := hs1 _ ⟨by linarith, by nlinarith⟩
    linarith
  · exact h
  · exfalso
    set e := (s * s - x) / (2 * s) with he
    have he0 : 0 < e := div_pos (by linarith) (by linarith)
    have hee : e * (2 * s) = s * s - x := by rw [he]; field_simp
    have hse : 0 < s - e := by nlinarith
    have : s ≤ s - e := hs2 _ (by
      rintro y ⟨hy0, hy⟩
      by_contra hc
      push Not at hc
      nlinarith)
    linarith

theorem part2b_impl (hD : IsDedekindComplete F) :
    IsArchimedean F ∧ IsEuclideanField F ∧ ∃ x : F, PiGap x ∧ ∀ y : F, PiGap y → y = x := by
  have hA := dedekind_arch hD
  have hE := dedekind_euclid hD
  refine ⟨hA, hE, ?_⟩
  obtain ⟨s, hs1, hs2⟩ := hD InInscribedSet ⟨AA hE 1, 1, (insc_iff hE 1 _).2 ⟨le_rfl, rfl⟩⟩
    ⟨BB hE 1, fun a ha => (insc_lt_circ hE a _ ha ⟨1, (circ_iff hE 1 _).2 ⟨le_rfl, rfl⟩⟩).le⟩
  have hs : PiGap s := by
    rw [pi_iff hE]
    intro n hn
    constructor
    · have := hs1 _ ⟨n + 1, (insc_iff hE (n + 1) _).2 ⟨by omega, rfl⟩⟩
      have := AA_step hE n
      have : (0 : F) < 1 / 4 ^ (n + 1) := by positivity
      linarith
    · have := hs2 (BB hE (n + 1)) (fun a ha =>
        (insc_lt_circ hE a _ ha ⟨n + 1, (circ_iff hE (n + 1) _).2 ⟨by omega, rfl⟩⟩).le)
      have := BB_step hE n hn
      have : (0 : F) < 1 / 4 ^ n := by positivity
      linarith
  exact ⟨s, hs, fun y hy => part2a_impl hE hA y s hy hs⟩

theorem part3a_impl (hE : IsEuclideanField F) :
    ∀ x : F, PiGap x → ∀ y : F, PiGap y ↔ IsInfinitesimal (y - x) := by
  intro x hx y
  constructor
  · intro hy N
    have hc := pi_close hE hx hy (N + 3) (by omega)
    have e : (8 : F) / 2 ^ (N + 3) = 1 / 2 ^ N := by
      rw [pow_add]; field_simp; norm_num
    rw [e] at hc
    have hN := nat_lt_two_pow_F (F := F) N
    have hN0 : (0 : F) ≤ N := Nat.cast_nonneg N
    have h2 : (0 : F) < 2 ^ N := by positivity
    have hab : (N : F) * |y - x| < 1 := by
      have : (N : F) * |y - x| ≤ N * (1 / 2 ^ N) := mul_le_mul_of_nonneg_left hc.le hN0
      have : (N : F) * (1 / 2 ^ N) < 1 := by rw [mul_one_div, div_lt_one h2]; exact hN
      linarith
    rw [← abs_of_nonneg hN0, ← abs_mul] at hab
    exact abs_lt.mp hab
  · intro hinf
    rw [pi_iff hE] at hx ⊢
    intro n hn
    constructor
    · have h1 := (hx (n + 1) (by omega)).1
      have h2 := AA_step hE n
      have h3 := (hinf (4 ^ (n + 1))).1
      push_cast at h3
      have h4 : (0 : F) < 4 ^ (n + 1) := by positivity
      have : -(1 / (4 : F) ^ (n + 1)) < y - x := by
        rw [neg_lt, neg_sub, ← sub_neg]
        have : (x - y) - 1 / (4 : F) ^ (n + 1) = -(((4 : F) ^ (n + 1) * (y - x) + 1) / 4 ^ (n + 1)) := by
          field_simp; ring
        rw [this, neg_lt_zero]
        exact div_pos (by linarith) h4
      linarith
    · have h1 := (hx (n + 1) (by omega)).2
      have h2 := BB_step hE n hn
      have h3 := (hinf (4 ^ n)).2
      push_cast at h3
      have h4 : (0 : F) < 4 ^ n := by positivity
      have : y - x < 1 / (4 : F) ^ n := by
        rw [lt_div_iff₀ h4]; linarith
      linarith

theorem exists_infinitesimal (hA : ¬ IsArchimedean F) :
    ∃ e : F, 0 < e ∧ ∀ k : ℤ, IsInfinitesimal ((k : F) * e) := by
  unfold IsArchimedean at hA
  push Not at hA
  obtain ⟨x, hx⟩ := hA
  have hx1 : (1 : F) ≤ x := by simpa using hx 1
  have hx0 : 0 < x := by linarith
  refine ⟨1 / x, by positivity, ?_⟩
  intro k N
  have key : |(N : F) * ((k : F) * (1 / x))| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : F) < 1 / x),
      abs_of_nonneg (Nat.cast_nonneg N)]
    have hk : |(k : F)| = ((k.natAbs : ℕ) : F) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hk, ← mul_assoc, mul_one_div, div_lt_one hx0]
    have := hx (N * k.natAbs + 1)
    push_cast at this ⊢
    linarith
  exact abs_lt.mp key

theorem part3b_impl (hE : IsEuclideanField F) (hA : ¬ IsArchimedean F) (hx : ∃ x : F, PiGap x) :
    ∃ f : ℤ → F, (∀ k : ℤ, PiGap (f k)) ∧ (∀ j k : ℤ, f j = f k → j = k) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨e, he, hinf⟩ := exists_infinitesimal hA
  refine ⟨fun k => x + k * e, fun k => ?_, fun j k h => ?_⟩
  · rw [part3a_impl hE x hx]
    simpa using hinf k
  · have : (j : F) * e = k * e := by simpa using h
    have := mul_right_cancel₀ (ne_of_gt he) this
    exact_mod_cast this

theorem shift_pi (hE : IsEuclideanField F) (hA : ¬ IsArchimedean F) {x : F} (hx : PiGap x) :
    ∃ e : F, 0 < e ∧ PiGap (x - e) ∧ PiGap (x + e) := by
  obtain ⟨e, he, hinf⟩ := exists_infinitesimal hA
  refine ⟨e, he, ?_, ?_⟩
  · rw [part3a_impl hE x hx]
    have := hinf (-1)
    have e1 : x - e - x = ((-1 : ℤ) : F) * e := by push_cast; ring
    rw [e1]; exact this
  · rw [part3a_impl hE x hx]
    have := hinf 1
    have e1 : x + e - x = ((1 : ℤ) : F) * e := by push_cast; ring
    rw [e1]; exact this

theorem part4_impl (hE : IsEuclideanField F) (hA : ¬ IsArchimedean F) :
      (¬ ∃ s : F, (∀ a, InInscribedSet a → a ≤ s) ∧
                  (∀ u, (∀ a, InInscribedSet a → a ≤ u) → s ≤ u)) ∧
      (¬ ∃ i : F, (∀ b, InCircumscribedSet b → i ≤ b) ∧
                  (∀ l, (∀ b, InCircumscribedSet b → l ≤ b) → l ≤ i)) ∧
      (∀ L : F, ∃ ε : F, 0 < ε ∧
        (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ a : F,
          IsInscribedPerimeter n a ∧ (a ≤ L - ε ∨ L + ε ≤ a)) ∧
        (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ b : F,
          IsCircumscribedPerimeter n b ∧ (b ≤ L - ε ∨ L + ε ≤ b))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs1, hs2⟩
    have hs : PiGap s := by
      rw [pi_iff hE]
      intro n hn
      constructor
      · have := hs1 _ ⟨n + 1, (insc_iff hE (n + 1) _).2 ⟨by omega, rfl⟩⟩
        have := AA_step hE n
        have : (0 : F) < 1 / 4 ^ (n + 1) := by positivity
        linarith
      · have := hs2 (BB hE (n + 1)) (fun a ha =>
          (insc_lt_circ hE a _ ha ⟨n + 1, (circ_iff hE (n + 1) _).2 ⟨by omega, rfl⟩⟩).le)
        have := BB_step hE n hn
        have : (0 : F) < 1 / 4 ^ n := by positivity
        linarith
    obtain ⟨e, he, hm, _⟩ := shift_pi hE hA hs
    have := hs2 (s - e) (by
      rintro a ⟨n, ha⟩
      obtain ⟨hn, rfl⟩ := (insc_iff hE n a).1 ha
      exact ((pi_iff hE _).1 hm n hn).1.le)
    linarith
  · rintro ⟨s, hs1, hs2⟩
    have hs : PiGap s := by
      rw [pi_iff hE]
      intro n hn
      constructor
      · have := hs2 (AA hE (n + 1)) (fun b hb =>
          (insc_lt_circ hE _ b ⟨n + 1, (insc_iff hE (n + 1) _).2 ⟨by omega, rfl⟩⟩ hb).le)
        have := AA_step hE n
        have : (0 : F) < 1 / 4 ^ (n + 1) := by positivity
        linarith
      · have := hs1 _ ⟨n + 1, (circ_iff hE (n + 1) _).2 ⟨by omega, rfl⟩⟩
        have := BB_step hE n hn
        have : (0 : F) < 1 / 4 ^ n := by positivity
        linarith
    obtain ⟨e, he, _, hp⟩ := shift_pi hE hA hs
    have := hs2 (s + e) (by
      rintro b ⟨n, hb⟩
      obtain ⟨hn, rfl⟩ := (circ_iff hE n b).1 hb
      exact ((pi_iff hE _).1 hp n hn).2.le)
    linarith
  · intro L
    by_cases hL : PiGap L
    · obtain ⟨e, he, hm, hp⟩ := shift_pi hE hA hL
      refine ⟨e, he, fun N => ⟨N + 1, by omega, AA hE (N + 1),
        (insc_iff hE _ _).2 ⟨by omega, rfl⟩, Or.inl ((pi_iff hE _).1 hm (N + 1) (by omega)).1.le⟩,
        fun N => ⟨N + 1, by omega, BB hE (N + 1),
        (circ_iff hE _ _).2 ⟨by omega, rfl⟩, Or.inr ((pi_iff hE _).1 hp (N + 1) (by omega)).2.le⟩⟩
    · rw [pi_iff hE] at hL
      push Not at hL
      obtain ⟨m, hm, hL⟩ := hL
      by_cases h1 : AA hE m < L
      · have h2 := hL h1
        refine ⟨BB hE m - BB hE (m + 1), ?_, ?_, ?_⟩
        · have := BB_step hE m hm
          have : (0 : F) < 1 / 4 ^ m := by positivity
          linarith
        · intro N
          refine ⟨max N (m + 1), le_max_left _ _, AA hE (max N (m + 1)),
            (insc_iff hE _ _).2 ⟨by omega, rfl⟩, Or.inl ?_⟩
          have := AA_lt_BB hE (max N (m + 1)) (by omega)
          have := BB_le hE (show 1 ≤ m + 1 by omega) (le_max_right N (m + 1))
          linarith
        · intro N
          refine ⟨max N (m + 1), le_max_left _ _, BB hE (max N (m + 1)),
            (circ_iff hE _ _).2 ⟨by omega, rfl⟩, Or.inl ?_⟩
          have := BB_le hE (show 1 ≤ m + 1 by omega) (le_max_right N (m + 1))
          linarith
      · push Not at h1
        refine ⟨AA hE (m + 1) - AA hE m, ?_, ?_, ?_⟩
        · have := AA_step hE m
          have : (0 : F) < 1 / 4 ^ (m + 1) := by positivity
          linarith
        · intro N
          refine ⟨max N (m + 1), le_max_left _ _, AA hE (max N (m + 1)),
            (insc_iff hE _ _).2 ⟨by omega, rfl⟩, Or.inr ?_⟩
          have := AA_le hE (le_max_right N (m + 1))
          linarith
        · intro N
          refine ⟨max N (m + 1), le_max_left _ _, BB hE (max N (m + 1)),
            (circ_iff hE _ _).2 ⟨by omega, rfl⟩, Or.inr ?_⟩
          have := AA_le hE (le_max_right N (m + 1))
          have := AA_lt_BB hE (max N (m + 1)) (by omega)
          linarith

def autHom (σ : OrderFieldAut F) : F →+* F where
  toFun := σ.toFun
  map_one' := σ.map_one
  map_mul' := σ.map_mul
  map_zero' := by
    have h := σ.map_add 0 0
    rw [add_zero] at h
    linarith
  map_add' := σ.map_add

theorem aut_pair (σ : OrderFieldAut F) : ∀ (n : ℕ) (c s : F), ArchimedesPair n c s →
    ArchimedesPair n (σ.toFun c) (σ.toFun s)
  | 0, c, s, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨map_zero (autHom σ), σ.map_one⟩
  | n + 1, c, s, h => by
    obtain ⟨c', s', hp, hc, hs, hcc, hss⟩ := h
    have h0 : σ.toFun 0 = 0 := map_zero (autHom σ)
    refine ⟨σ.toFun c', σ.toFun s', aut_pair σ n c' s' hp, ?_, ?_, ?_, ?_⟩
    · have := σ.map_lt 0 c hc; rwa [h0] at this
    · have := σ.map_lt 0 s hs; rwa [h0] at this
    · have := congrArg (autHom σ) hcc
      simp only [map_mul, map_div₀, map_add, map_one, map_ofNat] at this
      exact this
    · have := congrArg (autHom σ) hss
      simp only [map_mul, map_div₀, map_sub, map_one, map_ofNat] at this
      exact this

theorem part5_impl (hE : IsEuclideanField F) (σ : OrderFieldAut F) :
        (∀ a : F, InInscribedSet a → σ.toFun a = a) ∧
        (∀ b : F, InCircumscribedSet b → σ.toFun b = b) ∧
        (∀ x : F, PiGap x ↔ PiGap (σ.toFun x)) := by
  have hfix : ∀ n, σ.toFun (cc hE n) = cc hE n ∧ σ.toFun (ss hE n) = ss hE n := fun n =>
    cs_uniq hE n _ _ (aut_pair σ n _ _ (cs_pair hE n))
  have hA : ∀ n, σ.toFun (AA hE n) = AA hE n := by
    intro n
    have := map_mul (autHom σ) (2 ^ (n + 2)) (ss hE n)
    simp only [map_pow, map_ofNat] at this
    show (autHom σ) (AA hE n) = _
    unfold AA; rw [this]; exact congrArg _ (hfix n).2
  have hB : ∀ n, σ.toFun (BB hE n) = BB hE n := by
    intro n
    show (autHom σ) (BB hE n) = _
    unfold BB
    rw [map_mul, map_div₀, map_pow, map_ofNat]
    exact congrArg₂ _ rfl (congrArg₂ _ (hfix n).2 (hfix n).1)
  have hmono : StrictMono σ.toFun := fun a b h => σ.map_lt a b h
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨n, ha⟩
    obtain ⟨_, rfl⟩ := (insc_iff hE n a).1 ha
    exact hA n
  · rintro b ⟨n, hb⟩
    obtain ⟨_, rfl⟩ := (circ_iff hE n b).1 hb
    exact hB n
  · intro x
    rw [pi_iff hE, pi_iff hE]
    apply forall_congr'; intro n; apply forall_congr'; intro _
    rw [← hmono.lt_iff_lt, ← hmono.lt_iff_lt (a := x), hA n, hB n]

end general

/-! Part 6: dyadic Hahn series -/

def dy : AddSubgroup ℚ where
  carrier := {q | ∃ k : ℕ, ∃ m : ℤ, q * 2 ^ k = m}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨k, m, hm⟩ ⟨l, n, hn⟩
    refine ⟨k + l, m * 2 ^ l + n * 2 ^ k, ?_⟩
    push_cast; rw [_root_.pow_add]; linear_combination (2:ℚ) ^ l * hm + (2:ℚ) ^ k * hn
  neg_mem' := by
    rintro a ⟨k, m, hm⟩; exact ⟨k, -m, by push_cast; linear_combination -hm⟩

abbrev DG := ↥dy

theorem dy_half (g : DG) : ∃ h : DG, h + h = g := by
  obtain ⟨q, k, m, hq⟩ := g
  refine ⟨⟨q / 2, k + 1, m, by rw [_root_.pow_succ]; linear_combination hq⟩, ?_⟩
  apply Subtype.ext
  show q / 2 + q / 2 = q
  ring

def dOne : DG := ⟨1, 0, 1, by simp⟩

theorem dOne_pos : (0 : DG) < dOne := by
  show (0 : ℚ) < 1
  norm_num

section six
variable {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]

abbrev FF (R : Type*) [Field R] := Lex (HahnSeries DG R)

theorem FF_lt_iff (a b : FF R) :
    a < b ↔ ∃ (i : DG), (∀ (j : DG), j < i → (ofLex a).coeff j = (ofLex b).coeff j)
    ∧ (ofLex a).coeff i < (ofLex b).coeff i := HahnSeries.lt_iff a b

noncomputable def iotaHom : R →+* FF R where
  toFun r := toLex (HahnSeries.C r)
  map_one' := congrArg toLex (map_one HahnSeries.C)
  map_mul' a b := congrArg toLex (map_mul HahnSeries.C a b)
  map_zero' := congrArg toLex (map_zero HahnSeries.C)
  map_add' a b := congrArg toLex (map_add HahnSeries.C a b)

theorem iota_coeff0 (r : R) : (ofLex (iotaHom r : FF R)).coeff 0 = r := by
  show (HahnSeries.C r).coeff 0 = _
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]

theorem iota_coeffne (r : R) (g : DG) (hg : g ≠ 0) : (ofLex (iotaHom r : FF R)).coeff g = 0 := by
  show (HahnSeries.C r).coeff g = _
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hg]

theorem iota_lt {a b : R} (h : a < b) : (iotaHom a : FF R) < iotaHom b := by
  rw [FF_lt_iff]
  refine ⟨0, fun j hj => ?_, ?_⟩
  · rw [iota_coeffne _ _ (ne_of_lt hj), iota_coeffne _ _ (ne_of_lt hj)]
  · rw [iota_coeff0, iota_coeff0]; exact h

noncomputable def tt : FF R := toLex (HahnSeries.single dOne (1 : R))

theorem iota_mul_tt (c : R) :
    (iotaHom c : FF R) * tt = toLex (HahnSeries.single dOne c) := by
  show toLex (HahnSeries.C c * HahnSeries.single dOne (1 : R)) = _
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

theorem single_coeff_neg (c : R) (j : DG) (hj : j ≤ 0) :
    (HahnSeries.single dOne c).coeff j = 0 :=
  HahnSeries.coeff_single_of_ne (ne_of_lt (lt_of_le_of_lt hj dOne_pos))

theorem pos_of_coeffs (y : FF R) (i : DG) (h1 : ∀ j < i, (ofLex y).coeff j = 0)
    (h2 : 0 < (ofLex y).coeff i) : 0 < y := by
  rw [FF_lt_iff]
  exact ⟨i, fun j hj => (h1 j hj).symm, h2⟩

theorem pos_lift (d c : R) (hd : 0 < d) : 0 < (iotaHom d : FF R) + iotaHom c * tt := by
  rw [iota_mul_tt]
  apply pos_of_coeffs _ 0
  · intro j hj
    show (HahnSeries.C d + HahnSeries.single dOne c).coeff j = 0
    rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt hj),
      single_coeff_neg c j hj.le, add_zero]
  · show 0 < (HahnSeries.C d + HahnSeries.single dOne c).coeff 0
    rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      single_coeff_neg c 0 le_rfl, add_zero]
    exact hd

theorem tt_pos : (0 : FF R) < tt := by
  apply pos_of_coeffs _ dOne
  · intro j hj; exact HahnSeries.coeff_single_of_ne (ne_of_lt hj)
  · show 0 < (HahnSeries.single dOne (1 : R)).coeff dOne
    rw [HahnSeries.coeff_single_same]; exact one_pos

theorem tt_infinitesimal : IsInfinitesimal (tt : FF R) := by
  intro N
  have hN : ((N : ℕ) : FF R) = iotaHom (N : R) := (map_natCast iotaHom N).symm
  rw [hN]
  have h1 : (-1 : FF R) = iotaHom (-1) + iotaHom 0 * tt := by simp
  have h2 : (1 : FF R) = iotaHom 1 + iotaHom 0 * tt := by simp
  constructor
  · rw [← sub_pos, h1]
    have : iotaHom (N : R) * tt - (iotaHom (-1) + iotaHom 0 * tt) =
        iotaHom 1 + iotaHom (N : R) * (tt : FF R) := by simp; ring
    rw [this]; exact pos_lift 1 _ one_pos
  · rw [← sub_pos, h2]
    have : iotaHom 1 + iotaHom 0 * tt - iotaHom (N : R) * tt =
        iotaHom 1 + iotaHom (-(N : R)) * (tt : FF R) := by simp; ring
    rw [this]; exact pos_lift 1 _ one_pos

theorem FF_not_arch : ¬ IsArchimedean (FF R) := by
  intro h
  obtain ⟨N, hN⟩ := h (toLex (HahnSeries.single (-dOne) (1 : R)))
  have hN' : ((N : ℕ) : FF R) = iotaHom (N : R) := (map_natCast iotaHom N).symm
  rw [hN'] at hN
  apply lt_asymm hN
  rw [FF_lt_iff]
  have hne : -dOne ≠ 0 := by
    intro h0; have := congrArg Subtype.val h0; simp [dOne] at this
  refine ⟨-dOne, fun j hj => ?_, ?_⟩
  · rw [iota_coeffne _ _ (ne_of_lt (lt_trans hj (neg_neg_iff_pos.mpr dOne_pos)))]
    exact (HahnSeries.coeff_single_of_ne (ne_of_lt hj)).symm
  · rw [iota_coeffne _ _ hne]
    show (0 : R) < (HahnSeries.single (-dOne) (1 : R)).coeff (-dOne)
    rw [HahnSeries.coeff_single_same]; exact one_pos


theorem pow_one_tsop (x : HahnSeries.orderTopSubOnePos DG R) : x ^ (1 : R) = x := by
  apply Subtype.ext; apply Units.ext
  rw [HahnSeries.binomial_power]
  simp only [HahnSeries.val_toOrderTopSubOnePos_coe]
  have h := x.2
  rw [HahnSeries.mem_orderTopSubOnePos_iff] at h
  rw [HahnSeries.SummableFamily.binomialFamily, show (1 : R) = ((1 : ℕ) : R) from Nat.cast_one.symm,
    PowerSeries.binomialSeries_nat]
  show PowerSeries.heval _ _ = _
  rw [pow_one, map_add, map_one, PowerSeries.heval_X _ h]
  ring

theorem FF_euclid (hE : IsEuclideanField R) : IsEuclideanField (FF R) := by
  intro x hx
  have hx0 : ofLex x ≠ 0 := by
    have : x ≠ 0 := ne_of_gt hx
    exact this
  have ha : 0 < (ofLex x).leadingCoeff := HahnSeries.leadingCoeff_pos_iff.mpr hx
  set x' := ofLex x with hx'
  set g := x'.order with hg
  set a := x'.leadingCoeff with ha'
  set u := HahnSeries.single (-g) a⁻¹ * x' with hu'
  have hcoef : ∀ h : DG, u.coeff h = a⁻¹ * x'.coeff (h + g) := by
    intro h
    have := HahnSeries.coeff_single_mul_add (r := a⁻¹) (x := x') (a := h + g) (b := -g)
    rwa [add_neg_cancel_right] at this
  have hu : 0 < (u - 1).orderTop := by
    by_cases h0 : u - 1 = 0
    · rw [h0, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top 0
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, WithTop.coe_pos]
      by_contra hle
      push Not at hle
      apply h0
      rw [← HahnSeries.coeff_order_eq_zero]
      rw [HahnSeries.coeff_sub, hcoef, HahnSeries.coeff_one]
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [← hg]; exact add_lt_of_neg_left g hlt),
          mul_zero, if_neg (ne_of_lt hlt), sub_zero]
      · rw [heq, zero_add, if_pos rfl, hg, ← HahnSeries.leadingCoeff_eq, ← ha',
          inv_mul_cancel₀ (ne_of_gt ha), sub_self]
  set w := HahnSeries.toOrderTopSubOnePos hu ^ (1 / 2 : R) with hw
  have hww : (w.val.val : HahnSeries DG R) * w.val.val = u := by
    have : w * w = HahnSeries.toOrderTopSubOnePos hu := by
      rw [hw, ← HahnSeries.pow_add, show (1 / 2 : R) + 1 / 2 = 1 by ring, pow_one_tsop]
    have h2 := congrArg (fun z : HahnSeries.orderTopSubOnePos DG R => z.val.val) this
    simpa using h2
  obtain ⟨h, hh⟩ := dy_half g
  obtain ⟨b1, b2⟩ := psq_spec hE a ha
  refine ⟨toLex (HahnSeries.single h (psq hE a) * w.val.val), ?_⟩
  show (HahnSeries.single h (psq hE a) * w.val.val) * (HahnSeries.single h (psq hE a) * w.val.val)
    = x'
  calc (HahnSeries.single h (psq hE a) * w.val.val) * (HahnSeries.single h (psq hE a) * w.val.val)
      = (HahnSeries.single h (psq hE a) * HahnSeries.single h (psq hE a)) *
          ((w.val.val : HahnSeries DG R) * w.val.val) := by ring
    _ = HahnSeries.single g a * u := by rw [HahnSeries.single_mul_single, hh, b2, hww]
    _ = (HahnSeries.single g a * HahnSeries.single (-g) a⁻¹) * x' := by rw [hu']; ring
    _ = x' := by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ (ne_of_gt ha),
        HahnSeries.single_zero_one, one_mul]

/-! the scaling automorphism -/

noncomputable def r2 (hE : IsEuclideanField R) : ℕ → R
  | 0 => 2
  | k + 1 => psq hE (r2 hE k)

theorem r2_pos (hE : IsEuclideanField R) : ∀ k, 0 < r2 hE k
  | 0 => by show (0 : R) < 2; norm_num
  | k + 1 => (psq_spec hE _ (r2_pos hE k)).1

theorem r2_sq (hE : IsEuclideanField R) (k : ℕ) : r2 hE (k + 1) * r2 hE (k + 1) = r2 hE k :=
  (psq_spec hE _ (r2_pos hE k)).2

theorem r2_pow (hE : IsEuclideanField R) (k : ℕ) : ∀ j : ℕ, r2 hE k = r2 hE (k + j) ^ (2 ^ j)
  | 0 => by simp
  | j + 1 => by
    rw [r2_pow hE k j, ← r2_sq hE (k + j), ← sq, ← pow_mul, ← _root_.pow_succ']
    rfl

theorem r2_zpow (hE : IsEuclideanField R) (k j : ℕ) (m : ℤ) :
    r2 hE k ^ m = r2 hE (k + j) ^ ((2 : ℤ) ^ j * m) := by
  rw [r2_pow hE k j, ← zpow_natCast, ← zpow_mul]
  push_cast; rfl

theorem chi_well (hE : IsEuclideanField R) (q : ℚ) (k k' : ℕ) (m m' : ℤ) (h1 : q * 2 ^ k = m)
    (h2 : q * 2 ^ k' = m') : r2 hE k ^ m = r2 hE k' ^ m' := by
  rw [r2_zpow hE k k' m, r2_zpow hE k' k m', add_comm k' k]
  congr 1
  have : ((2 : ℚ) ^ k' * m) = 2 ^ k * m' := by rw [← h1, ← h2]; ring
  exact_mod_cast this

noncomputable def chi (hE : IsEuclideanField R) (g : DG) : R :=
  r2 hE (Classical.choose (g.2 : ∃ k : ℕ, ∃ m : ℤ, g.val * 2 ^ k = m)) ^
    (Classical.choose (Classical.choose_spec (g.2 : ∃ k : ℕ, ∃ m : ℤ, g.val * 2 ^ k = m)))

theorem chi_eq (hE : IsEuclideanField R) (g : DG) (k : ℕ) (m : ℤ) (h : g.val * 2 ^ k = m) :
    chi hE g = r2 hE k ^ m :=
  chi_well hE g.val _ _ _ _
    (Classical.choose_spec (Classical.choose_spec (g.2 : ∃ k : ℕ, ∃ m : ℤ, g.val * 2 ^ k = m))) h

theorem chi_pos (hE : IsEuclideanField R) (g : DG) : 0 < chi hE g := by
  unfold chi; exact zpow_pos (r2_pos hE _) _

theorem chi_add (hE : IsEuclideanField R) (a b : DG) : chi hE (a + b) = chi hE a * chi hE b := by
  obtain ⟨k, m, hm⟩ := (a.2 : ∃ k : ℕ, ∃ m : ℤ, a.val * 2 ^ k = m)
  obtain ⟨l, n, hn⟩ := (b.2 : ∃ k : ℕ, ∃ m : ℤ, b.val * 2 ^ k = m)
  have e1 : a.val * 2 ^ (k + l) = ((m * 2 ^ l : ℤ) : ℚ) := by
    push_cast; rw [_root_.pow_add, ← hm]; ring
  have e2 : b.val * 2 ^ (k + l) = ((n * 2 ^ k : ℤ) : ℚ) := by
    push_cast; rw [_root_.pow_add, ← hn]; ring
  have e3 : (a + b).val * 2 ^ (k + l) = ((m * 2 ^ l + n * 2 ^ k : ℤ) : ℚ) := by
    push_cast; rw [add_mul]; push_cast at e1 e2; rw [e1, e2]
  rw [chi_eq hE _ _ _ e1, chi_eq hE _ _ _ e2, chi_eq hE _ _ _ e3,
    zpow_add₀ (ne_of_gt (r2_pos hE _))]

theorem chi_zero (hE : IsEuclideanField R) : chi hE 0 = 1 := by
  rw [chi_eq hE 0 0 0 (by simp)]; simp

theorem chi_one (hE : IsEuclideanField R) : chi hE dOne = 2 := by
  rw [chi_eq hE dOne 0 1 (by simp [dOne])]; simp [r2]

noncomputable def scl (f : DG → R) (hf : ∀ g, f g ≠ 0) (x : HahnSeries DG R) :
    HahnSeries DG R where
  coeff g := f g * x.coeff g
  isPWO_support' := by
    have : Function.support (fun g => f g * x.coeff g) = x.support := by
      ext g; simp [hf g, HahnSeries.mem_support]
    rw [this]; exact x.isPWO_support

theorem scl_coeff (f : DG → R) (hf : ∀ g, f g ≠ 0) (x : HahnSeries DG R) (g : DG) :
    (scl f hf x).coeff g = f g * x.coeff g := rfl

theorem scl_support (f : DG → R) (hf : ∀ g, f g ≠ 0) (x : HahnSeries DG R) :
    (scl f hf x).support = x.support := by
  ext g; simp [HahnSeries.mem_support, scl_coeff, hf g]

theorem scl_add (f : DG → R) (hf : ∀ g, f g ≠ 0) (x y : HahnSeries DG R) :
    scl f hf (x + y) = scl f hf x + scl f hf y := by
  ext g; simp [scl_coeff, HahnSeries.coeff_add, mul_add]

theorem scl_one (f : DG → R) (hf : ∀ g, f g ≠ 0) (h0 : f 0 = 1) :
    scl f hf 1 = 1 := by
  ext g
  rw [scl_coeff, HahnSeries.coeff_one]
  by_cases hg : g = 0
  · rw [if_pos hg, hg, h0, one_mul]
  · rw [if_neg hg, mul_zero]

theorem scl_mul (f : DG → R) (hf : ∀ g, f g ≠ 0) (hadd : ∀ a b, f (a + b) = f a * f b)
    (x y : HahnSeries DG R) : scl f hf (x * y) = scl f hf x * scl f hf y := by
  ext g
  rw [scl_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  have hfs : Finset.antidiagonal (scl f hf x).isPWO_support (scl f hf y).isPWO_support g =
      Finset.antidiagonal x.isPWO_support y.isPWO_support g := by
    ext ⟨i, j⟩
    simp only [Finset.mem_antidiagonal, scl_support]
  rw [hfs]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  rw [scl_coeff, scl_coeff, ← hij.2.2, hadd]
  ring

theorem scl_scl (f f' : DG → R) (hf : ∀ g, f g ≠ 0) (hf' : ∀ g, f' g ≠ 0)
    (hinv : ∀ g, f' g * f g = 1) (x : HahnSeries DG R) : scl f' hf' (scl f hf x) = x := by
  ext g; rw [scl_coeff, scl_coeff, ← mul_assoc, hinv, one_mul]

theorem scl_lt (f : DG → R) (hf : ∀ g, f g ≠ 0) (hpos : ∀ g, 0 < f g) (a b : FF R) (h : a < b) :
    (toLex (scl f hf (ofLex a)) : FF R) < toLex (scl f hf (ofLex b)) := by
  rw [FF_lt_iff] at h ⊢
  obtain ⟨i, h1, h2⟩ := h
  refine ⟨i, fun j hj => ?_, ?_⟩
  · show f j * (ofLex a).coeff j = f j * (ofLex b).coeff j
    rw [h1 j hj]
  · show f i * (ofLex a).coeff i < f i * (ofLex b).coeff i
    exact mul_lt_mul_of_pos_left h2 (hpos i)

noncomputable def sigmaAut (hE : IsEuclideanField R) : OrderFieldAut (FF R) where
  toFun x := toLex (scl (chi hE) (fun g => ne_of_gt (chi_pos hE g)) (ofLex x))
  invFun x := toLex (scl (fun g => (chi hE g)⁻¹)
    (fun g => inv_ne_zero (ne_of_gt (chi_pos hE g))) (ofLex x))
  left_inv x := congrArg toLex (scl_scl (chi hE) (fun g => (chi hE g)⁻¹)
    (fun g => ne_of_gt (chi_pos hE g)) (fun g => inv_ne_zero (ne_of_gt (chi_pos hE g)))
    (fun g => inv_mul_cancel₀ (ne_of_gt (chi_pos hE g))) _)
  right_inv x := congrArg toLex (scl_scl (fun g => (chi hE g)⁻¹) (chi hE)
    (fun g => inv_ne_zero (ne_of_gt (chi_pos hE g))) (fun g => ne_of_gt (chi_pos hE g))
    (fun g => mul_inv_cancel₀ (ne_of_gt (chi_pos hE g))) _)
  map_one := congrArg toLex (scl_one _ _ (chi_zero hE))
  map_add x y := congrArg toLex (scl_add _ _ (ofLex x) (ofLex y))
  map_mul x y := congrArg toLex (scl_mul _ _ (chi_add hE) (ofLex x) (ofLex y))
  map_lt a b h := scl_lt _ _ (chi_pos hE) a b h

theorem FF_ext {a b : FF R} (h : ∀ g, (ofLex a).coeff g = (ofLex b).coeff g) : a = b := by
  have : ofLex a = ofLex b := HahnSeries.ext (funext h)
  exact this

theorem sigma_coeff (hE : IsEuclideanField R) (x : FF R) (g : DG) :
    (ofLex ((sigmaAut hE).toFun x)).coeff g = chi hE g * (ofLex x).coeff g := rfl

theorem sigma_iota (hE : IsEuclideanField R) (r : R) :
    (sigmaAut hE).toFun (iotaHom r) = iotaHom r := by
  apply FF_ext
  intro g
  rw [sigma_coeff]
  by_cases hg : g = 0
  · rw [hg, iota_coeff0, chi_zero, one_mul]
  · rw [iota_coeffne _ _ hg, mul_zero]

theorem tt_coeff (g : DG) : (ofLex (tt : FF R)).coeff g = (HahnSeries.single dOne (1 : R)).coeff g :=
  rfl

theorem sigma_tt (hE : IsEuclideanField R) : (sigmaAut hE).toFun tt = (2 : FF R) * tt := by
  rw [two_mul]
  apply FF_ext
  intro g
  rw [sigma_coeff]
  show _ = (ofLex (tt : FF R) + ofLex (tt : FF R)).coeff g
  rw [HahnSeries.coeff_add, tt_coeff, HahnSeries.coeff_single]
  by_cases hg : g = dOne
  · rw [if_pos hg, hg, chi_one]; ring
  · rw [if_neg hg, mul_zero, add_zero]


theorem iota_strict : StrictMono (iotaHom : R →+* FF R) := fun _ _ h => iota_lt h

theorem neg_coeffs_zero {a b : R} {x : FF R} (hlo : iotaHom a < x) (hhi : x < iotaHom b) :
    ∀ γ : DG, γ < 0 → (ofLex x).coeff γ = 0 := by
  intro γ hγ
  by_contra hne
  obtain ⟨i1, h1a, h1b⟩ := (FF_lt_iff _ _).1 hlo
  obtain ⟨i2, h2a, h2b⟩ := (FF_lt_iff _ _).1 hhi
  have c1 : i1 ≤ γ := by
    by_contra h
    push Not at h
    exact hne ((h1a γ h).symm.trans (iota_coeffne a γ (ne_of_lt hγ)))
  have c2 : i2 ≤ γ := by
    by_contra h
    push Not at h
    exact hne ((h2a γ h).trans (iota_coeffne b γ (ne_of_lt hγ)))
  have n1 : i1 ≠ 0 := ne_of_lt (lt_of_le_of_lt c1 hγ)
  have n2 : i2 ≠ 0 := ne_of_lt (lt_of_le_of_lt c2 hγ)
  rw [iota_coeffne a i1 n1] at h1b
  rw [iota_coeffne b i2 n2] at h2b
  rcases lt_trichotomy i1 i2 with h | h | h
  · have := h2a i1 h
    rw [iota_coeffne b i1 n1] at this
    linarith
  · subst h; linarith
  · have := h1a i2 h
    rw [iota_coeffne a i2 n2] at this
    linarith

theorem le_std {a : R} {x : FF R} (h : iotaHom a < x)
    (hz : ∀ γ : DG, γ < 0 → (ofLex x).coeff γ = 0) : a ≤ (ofLex x).coeff 0 := by
  obtain ⟨i, ha, hb⟩ := (FF_lt_iff _ _).1 h
  rcases lt_trichotomy i 0 with hi | hi | hi
  · rw [iota_coeffne a i (ne_of_lt hi), hz i hi] at hb
    exact absurd hb (lt_irrefl 0)
  · subst hi; rw [iota_coeff0] at hb; exact hb.le
  · have := ha 0 hi
    rw [iota_coeff0] at this
    exact this.le

theorem std_le {b : R} {x : FF R} (h : x < iotaHom b)
    (hz : ∀ γ : DG, γ < 0 → (ofLex x).coeff γ = 0) : (ofLex x).coeff 0 ≤ b := by
  obtain ⟨i, ha, hb⟩ := (FF_lt_iff _ _).1 h
  rcases lt_trichotomy i 0 with hi | hi | hi
  · rw [iota_coeffne b i (ne_of_lt hi), hz i hi] at hb
    exact absurd hb (lt_irrefl 0)
  · subst hi; rw [iota_coeff0] at hb; exact hb.le
  · have := ha 0 hi
    rw [iota_coeff0] at this
    exact this.le

end six

section transfer
variable {R K : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
  [Field K] [LinearOrder K] [IsOrderedRing K]

theorem hom_pair (φ : R →+* K) (hφ : StrictMono φ) : ∀ (n : ℕ) (c s : R),
    ArchimedesPair n c s → ArchimedesPair n (φ c) (φ s)
  | 0, c, s, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨map_zero φ, map_one φ⟩
  | n + 1, c, s, h => by
    obtain ⟨c', s', hp, hc, hs, hcc, hss⟩ := h
    refine ⟨φ c', φ s', hom_pair φ hφ n c' s' hp, ?_, ?_, ?_, ?_⟩
    · have := hφ hc; rwa [map_zero] at this
    · have := hφ hs; rwa [map_zero] at this
    · have := congrArg φ hcc
      simp only [map_mul, map_div₀, map_add, map_one, map_ofNat] at this
      exact this
    · have := congrArg φ hss
      simp only [map_mul, map_div₀, map_sub, map_one, map_ofNat] at this
      exact this

theorem hom_AA (hER : IsEuclideanField R) (hEK : IsEuclideanField K) (φ : R →+* K)
    (hφ : StrictMono φ) (n : ℕ) : AA hEK n = φ (AA hER n) ∧ BB hEK n = φ (BB hER n) := by
  obtain ⟨h1, h2⟩ := cs_uniq hEK n _ _ (hom_pair φ hφ n _ _ (cs_pair hER n))
  unfold AA BB
  rw [map_mul, map_mul, map_div₀, map_pow, map_ofNat]
  change _ = _ * φ (ss hER n) ∧ _ = _ * (φ (ss hER n) / φ (cc hER n))
  unfold ss cc
  rw [← h1, ← h2]
  exact ⟨rfl, rfl⟩

end transfer

section six'
variable {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]

theorem lift_pi (hER : IsEuclideanField R) (hEF : IsEuclideanField (FF R)) (r0 : R)
    (hr : PiGap r0) (c : R) : PiGap ((iotaHom r0 : FF R) + iotaHom c * tt) := by
  rw [pi_iff hEF]
  rw [pi_iff hER] at hr
  intro n hn
  obtain ⟨hA, hB⟩ := hom_AA hER hEF iotaHom iota_strict n
  rw [hA, hB]
  obtain ⟨h1, h2⟩ := hr n hn
  constructor
  · rw [← sub_pos]
    have : (iotaHom r0 : FF R) + iotaHom c * tt - iotaHom (AA hER n) =
        iotaHom (r0 - AA hER n) + iotaHom c * tt := by rw [map_sub]; ring
    rw [this]; exact pos_lift _ _ (by linarith)
  · rw [← sub_pos]
    have : (iotaHom (BB hER n) : FF R) - (iotaHom r0 + iotaHom c * tt) =
        iotaHom (BB hER n - r0) + iotaHom (-c) * tt := by rw [map_sub, map_neg]; ring
    rw [this]; exact pos_lift _ _ (by linarith)

theorem std_pi (hER : IsEuclideanField R) (hEF : IsEuclideanField (FF R)) (x : FF R)
    (hx : PiGap x) : PiGap ((ofLex x).coeff 0) := by
  rw [pi_iff hEF] at hx
  have hAB : ∀ n, 1 ≤ n → iotaHom (AA hER n) < x ∧ x < iotaHom (BB hER n) := by
    intro n hn
    obtain ⟨hA, hB⟩ := hom_AA hER hEF iotaHom iota_strict n
    rw [← hA, ← hB]; exact hx n hn
  have hz := neg_coeffs_zero (hAB 1 le_rfl).1 (hAB 1 le_rfl).2
  rw [pi_iff hER]
  intro n hn
  constructor
  · have := le_std (hAB (n + 1) (by omega)).1 hz
    have := AA_step hER n
    have : (0 : R) < 1 / 4 ^ (n + 1) := by positivity
    linarith
  · have := std_le (hAB (n + 1) (by omega)).2 hz
    have := BB_step hER n hn
    have : (0 : R) < 1 / 4 ^ n := by positivity
    linarith

noncomputable def iotaEmb : OrderFieldEmb R (FF R) where
  toFun := iotaHom
  map_one := map_one _
  map_add := map_add _
  map_mul := map_mul _
  map_lt _ _ h := iota_lt h

end six'

universe v

theorem part6_impl {R : Type v} [Field R] [LinearOrder R] [IsOrderedRing R]
    (hE : IsEuclideanField R) :
      ∃ (F : Type v) (_ : Field F) (_ : LinearOrder F) (_ : IsOrderedRing F)
        (ι : OrderFieldEmb R F) (t : F) (σ : OrderFieldAut F),
        IsEuclideanField F ∧
        ¬ IsArchimedean F ∧
        0 < t ∧ IsInfinitesimal t ∧
        ((∃ x : F, PiGap x) ↔ (∃ r : R, PiGap r)) ∧
        (∀ r0 : R, PiGap r0 →
          ∀ c : R, PiGap (ι.toFun r0 + ι.toFun c * t)) ∧
        (∀ r : R, σ.toFun (ι.toFun r) = ι.toFun r) ∧
        σ.toFun t = (2 : F) * t := by
  have hEF : IsEuclideanField (FF R) := FF_euclid hE
  refine ⟨FF R, inferInstance, inferInstance, inferInstance, iotaEmb, tt, sigmaAut hE, hEF,
    FF_not_arch, tt_pos, tt_infinitesimal, ?_, lift_pi hE hEF, sigma_iota hE, sigma_tt hE⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, std_pi hE hEF x hx⟩
  · rintro ⟨r, hr⟩
    refine ⟨iotaHom r + iotaHom 0 * tt, lift_pi hE hEF r hr 0⟩

end OMA.S_mo_433548

theorem OMA.solution : type_of% @OMA.S_mo_433548.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ hE
    exact OMA.S_mo_433548.part1_impl hE
  · intro F _ _ _
    exact ⟨fun hE hA => OMA.S_mo_433548.part2a_impl hE hA, OMA.S_mo_433548.part2b_impl⟩
  · intro F _ _ _ hE
    exact ⟨OMA.S_mo_433548.part3a_impl hE, fun hA hx => OMA.S_mo_433548.part3b_impl hE hA hx⟩
  · intro F _ _ _ hE hA
    exact OMA.S_mo_433548.part4_impl hE hA
  · intro F _ _ _ hE σ
    exact OMA.S_mo_433548.part5_impl hE σ
  · intro R _ _ _ hE
    exact OMA.S_mo_433548.part6_impl hE
