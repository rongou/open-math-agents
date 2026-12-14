import OMAStatements.S_oeis_a165543

namespace OMA_A165543

open Finset BigOperators

/-! ### Section 1: Combinatorial recurrences and algebraic bridge -/

/-- Catalan numbers `C n`. -/
def cat : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), cat k.1 * cat (n - k.1)

lemma cat_zero : cat 0 = 1 := by rw [cat]

lemma cat_succ (n : ℕ) : cat (n + 1) = ∑ k ∈ range (n + 1), cat k * cat (n - k) := by
  rw [cat, ← Fin.sum_univ_eq_sum_range]

/-- Ballot generating-tree counts `balT k c`: descendants `k` steps below label `c`
under the rule `c ↦ 2, 3, ..., c + 1`. -/
def balT : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, c => ∑ j ∈ range c, balT k (j + 2)

lemma balT_zero (c : ℕ) : balT 0 c = 1 := rfl

lemma balT_succ_zero (k : ℕ) : balT (k + 1) 0 = 0 := by
  simp [balT]

lemma balT_succ_succ (k c : ℕ) : balT (k + 1) (c + 1) = balT (k + 1) c + balT k (c + 2) := by
  simp [balT, Finset.sum_range_succ]

/-- Sum-indecomposable A165543 counts `gSeq n` via Callan's expansion. -/
def gSeq : ℕ → ℕ
  | 0 => 0
  | n + 1 => ∑ j ∈ range (n + 1), cat j * balT (n - j) j

/-- Total A165543 counts `fSeq n` via the Invert transform of `gSeq`. -/
def fSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), gSeq (k.1 + 1) * fSeq (n - k.1)

lemma fSeq_zero : fSeq 0 = 1 := by rw [fSeq]

lemma fSeq_succ (n : ℕ) : fSeq (n + 1) = ∑ k ∈ range (n + 1), gSeq (k + 1) * fSeq (n - k) := by
  rw [fSeq, ← Fin.sum_univ_eq_sum_range]

/-- Algebraic 2-variable table `hAlg p q` satisfying `H(x,y) = C(x) + C(x) G(y) H(x,y)`. -/
def hAlg : ℕ → ℕ → ℕ
  | p, 0 => cat p
  | p, q + 1 =>
    ∑ k ∈ range (p + 1), cat k * ∑ j : Fin (q + 1), gSeq (j.1 + 1) * hAlg (p - k) (q - j.1)
termination_by _ q => q

lemma hAlg_zero (p : ℕ) : hAlg p 0 = cat p := by rw [hAlg]

lemma hAlg_succ (p q : ℕ) :
    hAlg p (q + 1) =
      ∑ k ∈ range (p + 1), cat k * ∑ j ∈ range (q + 1), gSeq (j + 1) * hAlg (p - k) (q - j) := by
  rw [hAlg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]

/-- Stack-sorting 2-variable recurrence `hRec p q`. -/
def hRec : ℕ → ℕ → ℕ
  | p, 0 => cat p
  | p, q + 1 =>
    (∑ k ∈ range (p + 1), cat k * hRec (p - k) q) +
    (∑ j : Fin q, hRec p (j.1 + 1) * ∑ r : Fin (q - j.1), hRec r.1 (q - 1 - j.1 - r.1))
termination_by _ q => q

lemma hRec_zero (p : ℕ) : hRec p 0 = cat p := by rw [hRec]

lemma hRec_succ (p q : ℕ) :
    hRec p (q + 1) =
      (∑ k ∈ range (p + 1), cat k * hRec (p - k) q) +
      (∑ j ∈ range q, hRec p (j + 1) * ∑ r ∈ range (q - j), hRec r (q - 1 - j - r)) := by
  rw [hRec]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]

lemma hAlg_zero_left (n : ℕ) : hAlg 0 n = fSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [hAlg_zero, fSeq_zero, cat_zero]
    | succ m =>
      rw [hAlg_succ, fSeq_succ]
      simp only [Nat.zero_add, range_one, sum_singleton, cat_zero, one_mul, Nat.zero_sub]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [ih (m - j) (by omega)]

lemma zz0f (n : ℕ) (f g : PowerSeries ℤ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

noncomputable def Cps : PowerSeries ℤ := PowerSeries.mk fun n => (cat n : ℤ)
noncomputable def Gps : PowerSeries ℤ := PowerSeries.mk fun n => (gSeq n : ℤ)

lemma coeff_Cps (n : ℕ) : PowerSeries.coeff n Cps = (cat n : ℤ) := by
  simp [Cps]

lemma coeff_Gps (n : ℕ) : PowerSeries.coeff n Gps = (gSeq n : ℤ) := by
  simp [Gps]

lemma Cps_eq : Cps = 1 + PowerSeries.X * Cps * Cps := by
  ext n
  cases n with
  | zero =>
    simp [coeff_Cps, cat_zero]
  | succ m =>
    rw [coeff_Cps, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), zero_add]
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, zz0f, cat_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [coeff_Cps]

lemma balT_eq_coeff_Cps_pow (k c : ℕ) : (balT k c : ℤ) = PowerSeries.coeff k (Cps ^ c) := by
  induction k generalizing c with
  | zero =>
    rw [balT_zero, Nat.cast_one, PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    have h0 : PowerSeries.constantCoeff Cps = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_Cps, cat_zero, Nat.cast_one]
    rw [h0, one_pow]
  | succ k ih =>
    induction c with
    | zero =>
      rw [balT_succ_zero, Nat.cast_zero, pow_zero, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero k)]
    | succ c ihc =>
      rw [balT_succ_succ, Nat.cast_add, ihc, ih (c + 2)]
      have hpow : Cps ^ (c + 1) = Cps ^ c + PowerSeries.X * Cps ^ (c + 2) := by
        calc Cps ^ (c + 1) = Cps ^ c * Cps := by ring
        _ = Cps ^ c * (1 + PowerSeries.X * Cps * Cps) := by rw [← Cps_eq]
        _ = Cps ^ c + PowerSeries.X * Cps ^ (c + 2) := by ring
      rw [hpow, map_add, PowerSeries.coeff_succ_X_mul]

lemma coeff_X_pow_mul_ps (j n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (PowerSeries.X ^ j * f) =
      if j ≤ n then PowerSeries.coeff (n - j) f else 0 := by
  rw [zz0f]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp [PowerSeries.coeff_X_pow]
    · intro k _ hkj
      simp [PowerSeries.coeff_X_pow, hkj]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hne : k ≠ j := by omega
    simp [PowerSeries.coeff_X_pow, hne]

lemma coeff_Ups_pow (j n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X * Cps) ^ j) =
      if j ≤ n then (balT (n - j) j : ℤ) else 0 := by
  rw [mul_pow, coeff_X_pow_mul_ps, balT_eq_coeff_Cps_pow]

/-- Truncated Catalan-composition series `P N = ∑ j ≤ N, C_j (X C)^j`. -/
noncomputable def Ptrunc (N : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ range (N + 1), PowerSeries.C (cat j : ℤ) * (PowerSeries.X * Cps) ^ j

lemma coeff_X_mul_Ptrunc (N n : ℕ) (hn : n ≤ N + 1) :
    PowerSeries.coeff n (PowerSeries.X * Ptrunc N) = PowerSeries.coeff n Gps := by
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul, coeff_Gps, gSeq]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_Gps, gSeq, Ptrunc, map_sum, Nat.cast_sum]
    have hmN : m ≤ N := by omega
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmN))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [PowerSeries.coeff_C_mul, coeff_Ups_pow, if_pos (by omega), Nat.cast_mul]
    · intro j _ hj
      rw [Finset.mem_range] at hj
      rw [PowerSeries.coeff_C_mul, coeff_Ups_pow, if_neg (by omega), mul_zero]

lemma coeff_Gps_eq_step (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X + Cps * Gps * Gps) =
      PowerSeries.coeff (m + 1) Gps := by
  let U : PowerSeries ℤ := PowerSeries.X * Cps
  let P : PowerSeries ℤ := Ptrunc m
  have hGX : ∀ k ≤ m + 1, PowerSeries.coeff k Gps = PowerSeries.coeff k (PowerSeries.X * P) :=
    fun k hk => (coeff_X_mul_Ptrunc m k hk).symm
  have hmul : PowerSeries.coeff (m + 1) (Cps * Gps * Gps) =
      PowerSeries.coeff (m + 1) (Cps * (PowerSeries.X * P) * (PowerSeries.X * P)) := by
    have h1 : ∀ k ≤ m + 1, PowerSeries.coeff k (Gps * Gps) =
        PowerSeries.coeff k ((PowerSeries.X * P) * (PowerSeries.X * P)) := by
      intro k hk
      rw [zz0f, zz0f]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [hGX i (by omega), hGX (k - i) (by omega)]
    rw [mul_assoc, mul_assoc, zz0f, zz0f]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [h1 (m + 1 - i) (by omega)]
  rw [map_add, hmul, ← map_add]
  have hring : PowerSeries.X + Cps * (PowerSeries.X * P) * (PowerSeries.X * P) =
      PowerSeries.X * (1 + U * (P * P)) := by
    simp only [U]; ring
  rw [hring, PowerSeries.coeff_succ_X_mul, ← coeff_X_mul_Ptrunc m (m + 1) (le_refl _),
    PowerSeries.coeff_succ_X_mul]
  have hPP : U * (P * P) =
      ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
        PowerSeries.C ((cat a : ℤ) * (cat b : ℤ)) * U ^ (a + b + 1) := by
    simp only [P, Ptrunc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, pow_add, pow_succ]
    ring
  rw [map_add, hPP, map_sum]
  simp_rw [map_sum, PowerSeries.coeff_C_mul]
  have hUzero : ∀ k, m < k → PowerSeries.coeff m (U ^ k) = 0 := by
    intro k hk
    rw [coeff_Ups_pow, if_neg (by omega)]
  have hPsplit : Ptrunc m = 1 + ∑ s ∈ range m, PowerSeries.C (cat (s + 1) : ℤ) * U ^ (s + 1) := by
    simp only [Ptrunc, U]
    rw [Finset.sum_range_succ']
    simp [cat_zero, add_comm]
  rw [hPsplit, map_add, map_sum]
  simp_rw [PowerSeries.coeff_C_mul]
  congr 1
  calc
    ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
        ((cat a : ℤ) * (cat b : ℤ)) * PowerSeries.coeff m (U ^ (a + b + 1))
      = ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
          if a + b < m then ((cat a : ℤ) * (cat b : ℤ)) * PowerSeries.coeff m (U ^ (a + b + 1)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h
        · rfl
        · rw [hUzero (a + b + 1) (by omega), mul_zero]
    _ = ∑ s ∈ range m, ∑ a ∈ range (s + 1),
          ((cat a : ℤ) * (cat (s - a) : ℤ)) * PowerSeries.coeff m (U ^ (s + 1)) := by
        rw [← Finset.sum_product']
        have hsub : ((range (m + 1) ×ˢ range (m + 1)).filter (fun p => p.1 + p.2 < m)) =
            (range m).biUnion (fun s => (range (s + 1)).image (fun a => (a, s - a))) := by
          ext ⟨a, b⟩
          simp only [mem_filter, mem_product, mem_range, mem_biUnion, mem_image]
          constructor
          · rintro ⟨⟨_, _⟩, hab⟩
            exact ⟨a + b, hab, a, by omega, Prod.ext rfl (by omega)⟩
          · rintro ⟨s, hs, a', ha', hpair⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [← Finset.sum_filter, hsub, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a ha => ?_
            rw [mem_range] at ha
            have : a + (s - a) = s := by omega
            rw [this]
          · intro x _ y _ hxy
            exact (Prod.mk.inj hxy).1
        · intro s1 _ s2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_image, mem_range] at hp1 hp2
          obtain ⟨a1, ha1, rfl⟩ := hp1
          obtain ⟨a2, ha2, hpair⟩ := hp2
          obtain ⟨rfl, hb⟩ := Prod.mk.inj hpair
          omega
    _ = ∑ s ∈ range m, (cat (s + 1) : ℤ) * PowerSeries.coeff m (U ^ (s + 1)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_mul, cat_succ, Nat.cast_sum]
        simp_rw [Nat.cast_mul]

lemma Gps_eq : Gps = PowerSeries.X + Cps * Gps * Gps := by
  ext n
  cases n with
  | zero =>
    rw [coeff_Gps, gSeq, Nat.cast_zero, map_add, PowerSeries.coeff_zero_X, zero_add]
    rw [zz0f, range_one, sum_singleton, Nat.sub_zero, coeff_Gps, gSeq, Nat.cast_zero, mul_zero]
  | succ m =>
    exact (coeff_Gps_eq_step m).symm

/-- Diagonal sums `dAlg m = ∑ r ≤ m, hAlg r (m - r)`. -/
def dAlg (m : ℕ) : ℕ := ∑ r ∈ range (m + 1), hAlg r (m - r)

noncomputable def Dps : PowerSeries ℤ := PowerSeries.mk fun m => (dAlg m : ℤ)

lemma coeff_Dps (m : ℕ) : PowerSeries.coeff m Dps = (dAlg m : ℤ) := by
  simp [Dps]

lemma coeff_Cps_mul_Gps (m : ℕ) :
    PowerSeries.coeff (m + 1) (Cps * Gps) =
      ∑ k ∈ range (m + 1), (cat k : ℤ) * (gSeq (m + 1 - k) : ℤ) := by
  rw [zz0f, Finset.sum_range_succ]
  simp [coeff_Cps, coeff_Gps, gSeq]

/-- Key diagonal identity `Dps * (1 - Cps * Gps) = Cps`, proved coefficient-by-coefficient. -/
lemma Dps_mul_eq_Cps : Dps = Cps + Dps * (Cps * Gps) := by
  ext m
  rw [coeff_Dps, map_add, coeff_Cps, zz0f]
  have hd : (dAlg m : ℤ) = (cat m : ℤ) + ∑ r ∈ range m, (hAlg r (m - r) : ℤ) := by
    rw [dAlg, Finset.sum_range_succ, Nat.sub_self, hAlg_zero, Nat.cast_add, Nat.cast_sum, add_comm]
  rw [hd]
  congr 1
  have h1 : ∀ r ∈ range m, (hAlg r (m - r) : ℤ) =
      ∑ k ∈ range (r + 1), (cat k : ℤ) *
        ∑ j ∈ range (m - r), (gSeq (j + 1) : ℤ) * (hAlg (r - k) (m - r - 1 - j) : ℤ) := by
    intro r hr
    rw [mem_range] at hr
    have hmr : m - r = (m - r - 1) + 1 := by omega
    conv_lhs => rw [hmr, hAlg_succ]
    rw [← hmr]
    push_cast
    rfl
  rw [Finset.sum_congr rfl h1]
  have hcg0 : PowerSeries.coeff 0 (Cps * Gps) = 0 := by
    rw [zz0f, range_one, sum_singleton, Nat.sub_zero, coeff_Gps, gSeq, Nat.cast_zero, mul_zero]
  rw [Finset.sum_range_succ, Nat.sub_self, hcg0, mul_zero, add_zero]
  have hrhs : ∑ t ∈ range m, PowerSeries.coeff t Dps * PowerSeries.coeff (m - t) (Cps * Gps) =
      ∑ t ∈ range m, ∑ p' ∈ range (t + 1), ∑ k ∈ range (m - t),
        (hAlg p' (t - p') : ℤ) * ((cat k : ℤ) * (gSeq (m - t - k) : ℤ)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    rw [coeff_Dps, dAlg, Nat.cast_sum]
    have hmt : m - t = (m - t - 1) + 1 := by omega
    rw [hmt, coeff_Cps_mul_Gps, ← hmt]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hrhs]
  have hL : ∑ r ∈ range m, ∑ k ∈ range (r + 1), (cat k : ℤ) *
        ∑ j ∈ range (m - r), (gSeq (j + 1) : ℤ) * (hAlg (r - k) (m - r - 1 - j) : ℤ) =
      ∑ r ∈ range m, ∑ k ∈ range (r + 1), ∑ j ∈ range (m - r),
        (cat k : ℤ) * (gSeq (j + 1) : ℤ) * (hAlg (r - k) (m - r - 1 - j) : ℤ) := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  let S1 := (range m).sigma fun r => (range (r + 1)).sigma fun _ => range (m - r)
  let S2 := (range m).sigma fun t => (range (t + 1)).sigma fun _ => range (m - t)
  have hS1 : ∑ r ∈ range m, ∑ k ∈ range (r + 1), ∑ j ∈ range (m - r),
        (cat k : ℤ) * (gSeq (j + 1) : ℤ) * (hAlg (r - k) (m - r - 1 - j) : ℤ) =
      ∑ x ∈ S1, (cat x.2.1 : ℤ) * (gSeq (x.2.2 + 1) : ℤ) * (hAlg (x.1 - x.2.1) (m - x.1 - 1 - x.2.2) : ℤ) := by
    simp only [S1, Finset.sum_sigma]
  have hS2 : ∑ t ∈ range m, ∑ p' ∈ range (t + 1), ∑ k ∈ range (m - t),
        (hAlg p' (t - p') : ℤ) * ((cat k : ℤ) * (gSeq (m - t - k) : ℤ)) =
      ∑ y ∈ S2, (hAlg y.2.1 (y.1 - y.2.1) : ℤ) * ((cat y.2.2 : ℤ) * (gSeq (m - y.1 - y.2.2) : ℤ)) := by
    simp only [S2, Finset.sum_sigma]
  rw [hS1, hS2]
  refine Finset.sum_bij (fun x _ => ⟨m - 1 - x.2.1 - x.2.2, ⟨x.1 - x.2.1, x.2.1⟩⟩) ?_ ?_ ?_ ?_
  · intro ⟨r, ⟨k, j⟩⟩ hx
    simp only [S1, S2, mem_sigma, mem_range] at hx ⊢
    omega
  · intro ⟨r1, ⟨k1, j1⟩⟩ hx1 ⟨r2, ⟨k2, j2⟩⟩ hx2 heq
    simp only [S1, mem_sigma, mem_range] at hx1 hx2
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    have hr : r1 = r2 := by omega
    have hk : k1 = k2 := h3
    have hj : j1 = j2 := by omega
    subst hr; subst hk; subst hj; rfl
  · intro ⟨t, ⟨p', k⟩⟩ hy
    simp only [S1, S2, mem_sigma, mem_range] at hy ⊢
    refine ⟨⟨p' + k, ⟨k, m - 1 - t - k⟩⟩, ?_, ?_⟩
    · dsimp only; omega
    · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      exact ⟨by omega, by omega⟩
  · intro ⟨r, ⟨k, j⟩⟩ hx
    simp only [S1, mem_sigma, mem_range] at hx
    have e1 : m - 1 - k - j - (r - k) = m - r - 1 - j := by omega
    have e2 : m - (m - 1 - k - j) - k = j + 1 := by omega
    rw [e1, e2]; ring

lemma X_mul_Dps_eq_Cps_mul_Gps : PowerSeries.X * Dps = Cps * Gps := by
  have h1 : Dps * (1 - Cps * Gps) = Cps := by
    have := Dps_mul_eq_Cps
    linear_combination this
  have h2 : Gps * (1 - Cps * Gps) = PowerSeries.X := by
    have := Gps_eq
    linear_combination this
  calc PowerSeries.X * Dps
      = Gps * (1 - Cps * Gps) * Dps := by rw [h2]
    _ = Gps * (Dps * (1 - Cps * Gps)) := by ring
    _ = Gps * Cps := by rw [h1]
    _ = Cps * Gps := by ring

lemma Gps_mul_one_sub_XD : Gps = PowerSeries.X + PowerSeries.X * Dps * Gps := by
  calc Gps = PowerSeries.X + Cps * Gps * Gps := Gps_eq
    _ = PowerSeries.X + (PowerSeries.X * Dps) * Gps := by rw [X_mul_Dps_eq_Cps_mul_Gps]

/-- Power series in `y` for fixed `p`: `H_p(y) = ∑_q hAlg p q y^q`. -/
noncomputable def HpsY (p : ℕ) : PowerSeries ℤ := PowerSeries.mk fun q => (hAlg p q : ℤ)

lemma coeff_HpsY (p q : ℕ) : PowerSeries.coeff q (HpsY p) = (hAlg p q : ℤ) := by
  simp [HpsY]

lemma HpsY_eq (p : ℕ) :
    HpsY p = PowerSeries.C (cat p : ℤ) +
      Gps * ∑ k ∈ range (p + 1), PowerSeries.C (cat k : ℤ) * HpsY (p - k) := by
  ext q
  cases q with
  | zero =>
    rw [coeff_HpsY, hAlg_zero, map_add, PowerSeries.coeff_zero_C]
    have h0 : PowerSeries.coeff 0
        (Gps * ∑ k ∈ range (p + 1), PowerSeries.C (cat k : ℤ) * HpsY (p - k)) = 0 := by
      rw [zz0f, range_one, sum_singleton, Nat.sub_zero, coeff_Gps, gSeq,
        Nat.cast_zero, zero_mul]
    rw [h0, add_zero]
  | succ m =>
    rw [coeff_HpsY, hAlg_succ, map_add, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m), zero_add]
    rw [Finset.mul_sum, map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hassoc : Gps * (PowerSeries.C (cat k : ℤ) * HpsY (p - k)) =
        PowerSeries.C (cat k : ℤ) * (Gps * HpsY (p - k)) := by ring
    rw [hassoc, PowerSeries.coeff_C_mul, Nat.cast_mul, Nat.cast_sum]
    congr 1
    symm
    rw [zz0f, Finset.sum_range_succ']
    have hz : PowerSeries.coeff 0 Gps * PowerSeries.coeff (m + 1 - 0) (HpsY (p - k)) = 0 := by
      rw [coeff_Gps, gSeq, Nat.cast_zero, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_Gps, coeff_HpsY, Nat.succ_sub_succ_eq_sub, Nat.cast_mul]

lemma hAlg_satisfies_hRec (p q : ℕ) :
    hAlg p (q + 1) =
      (∑ k ∈ range (p + 1), cat k * hAlg (p - k) q) +
      (∑ j ∈ range q, hAlg p (j + 1) * dAlg (q - 1 - j)) := by
  let S : PowerSeries ℤ := ∑ k ∈ range (p + 1), PowerSeries.C (cat k : ℤ) * HpsY (p - k)
  have hH : HpsY p = PowerSeries.C (cat p : ℤ) + Gps * S := HpsY_eq p
  have hGD : Gps * (1 - PowerSeries.X * Dps) = PowerSeries.X := by
    have := Gps_mul_one_sub_XD
    linear_combination this
  have hid : HpsY p - PowerSeries.C (cat p : ℤ) =
      PowerSeries.X * S + PowerSeries.X * Dps * (HpsY p - PowerSeries.C (cat p : ℤ)) := by
    have hmul : (HpsY p - PowerSeries.C (cat p : ℤ)) * (1 - PowerSeries.X * Dps) =
        PowerSeries.X * S := by
      calc (HpsY p - PowerSeries.C (cat p : ℤ)) * (1 - PowerSeries.X * Dps)
          = (Gps * S) * (1 - PowerSeries.X * Dps) := by rw [hH]; ring
        _ = (Gps * (1 - PowerSeries.X * Dps)) * S := by ring
        _ = PowerSeries.X * S := by rw [hGD]
    linear_combination hmul
  have hcoeff := congrArg (PowerSeries.coeff (q + 1)) hid
  rw [map_sub, coeff_HpsY, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero q), sub_zero] at hcoeff
  rw [map_add, PowerSeries.coeff_succ_X_mul, mul_assoc, PowerSeries.coeff_succ_X_mul] at hcoeff
  have hS : PowerSeries.coeff q S = ∑ k ∈ range (p + 1), (cat k : ℤ) * (hAlg (p - k) q : ℤ) := by
    simp only [S, map_sum, PowerSeries.coeff_C_mul, coeff_HpsY]
  have hDH : PowerSeries.coeff q (Dps * (HpsY p - PowerSeries.C (cat p : ℤ))) =
      ∑ j ∈ range q, (hAlg p (j + 1) : ℤ) * (dAlg (q - 1 - j) : ℤ) := by
    rw [zz0f, Finset.sum_range_succ]
    have h0 : PowerSeries.coeff 0 (HpsY p - PowerSeries.C (cat p : ℤ)) = 0 := by
      rw [map_sub, coeff_HpsY, hAlg_zero, PowerSeries.coeff_zero_C, sub_self]
    rw [Nat.sub_self, h0, mul_zero, add_zero]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hsub1 : q - (q - 1 - j) = j + 1 := by omega
    rw [hsub1, map_sub, coeff_HpsY, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero j), sub_zero,
      coeff_Dps, mul_comm]
  rw [hS, hDH] at hcoeff
  exact Nat.cast_injective (R := ℤ) (by push_cast; exact hcoeff)

lemma hRec_eq_hAlg (p q : ℕ) : hRec p q = hAlg p q := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    cases q with
    | zero => rw [hRec_zero, hAlg_zero]
    | succ m =>
      rw [hRec_succ, hAlg_satisfies_hRec]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [ih m (by omega)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [ih (j + 1) (by omega), dAlg]
        congr 1
        have hlen : m - j = (m - 1 - j) + 1 := by omega
        rw [hlen]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        rw [ih (m - 1 - j - r) (by omega)]

theorem hRec_zero_left_eq_fSeq (n : ℕ) : hRec 0 n = fSeq n := by
  rw [hRec_eq_hAlg, hAlg_zero_left]

/-! ### Section 2: Permutations as lists, pattern avoidance, and Side B (`b n = hRec 0 n`) -/

open OMA.S_oeis_a165543

lemma oneLine_injective {n : ℕ} : Function.Injective (@oneLine n) := by
  intro σ τ h
  ext i
  have hget := congrArg (fun l => l.getD i.1 0) h
  simpa [oneLine, List.getD_eq_getElem?_getD] using hget

/-- The finset of one-line lists of permutations of `Fin n`. -/
def PermL (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image oneLine

lemma mem_PermL_iff_perm {n : ℕ} {w : List ℕ} :
    w ∈ PermL n ↔ w.Perm (List.range n) := by
  simp only [PermL, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    have hlen : (oneLine σ).length = (List.range n).length := by
      simp [oneLine]
    have hnodup : (oneLine σ).Nodup := by
      rw [oneLine, List.nodup_ofFn]
      intro i j hij
      exact σ.injective (Fin.ext hij)
    refine (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr fun x => ?_
    simp only [oneLine, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact (σ i).2
    · intro hx; exact ⟨σ.symm ⟨x, hx⟩, by simp⟩
  · intro hp
    have hlen : w.length = n := by simpa using hp.length_eq
    have hnodup : w.Nodup := hp.nodup_iff.mpr List.nodup_range
    have hlt : ∀ i : Fin n, w[i.1]'(by omega) < n := by
      intro i
      have hmem : w[i.1]'(by omega) ∈ List.range n := hp.subset (List.getElem_mem _)
      exact List.mem_range.mp hmem
    let f : Fin n → Fin n := fun i => ⟨w[i.1]'(by omega), hlt i⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hval : w[i.1]'(by omega) = w[j.1]'(by omega) := congrArg Fin.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, ?_⟩
    apply List.ext_getElem
    · simp [oneLine, hlen]
    · intro i hi1 hi2
      simp [oneLine, σ, f]

lemma zz04 {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) : w.length = n := by
  simpa using (mem_PermL_iff_perm.mp hw).length_eq

lemma PermL_nodup {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) : w.Nodup :=
  (mem_PermL_iff_perm.mp hw).nodup_iff.mpr List.nodup_range

lemma zz02 {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) {x : ℕ} : x ∈ w ↔ x < n := by
  rw [(mem_PermL_iff_perm.mp hw).mem_iff, List.mem_range]

lemma card_filter_Perm_eq_PermL (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => P (oneLine σ))).card =
      ((PermL n).filter P).card := by
  classical
  have h : (PermL n).filter P =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => P (oneLine σ))).image oneLine := by
    ext w
    simp only [PermL, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨σ, rfl⟩, hP⟩; exact ⟨σ, hP, rfl⟩
    · rintro ⟨σ, hP, rfl⟩; exact ⟨⟨σ, rfl⟩, hP⟩
  rw [h, Finset.card_image_of_injective _ oneLine_injective]

/-! #### Sublist / index helpers for pattern avoidance -/

lemma zz0c {u w : List ℕ} :
    u.Sublist w ↔
      ∃ f : Fin u.length → Fin w.length, StrictMono f ∧ ∀ i : Fin u.length, w[(f i).1] = u[i.1] := by
  constructor
  · intro h
    induction h with
    | slnil =>
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | @cons l1 l2 a _ ih =>
      obtain ⟨f, hf, hval⟩ := ih
      refine ⟨fun i => (f i).succ, fun i j hij => Fin.succ_lt_succ_iff.mpr (hf hij), fun i => ?_⟩
      simpa using hval i
    | @cons_cons l1 l2 a _ ih =>
      obtain ⟨f, hf, hval⟩ := ih
      refine ⟨Fin.cons 0 (fun i => (f i).succ), ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro _; exact Fin.succ_pos _
        · intro hij; exact absurd hij (not_lt_of_ge (Fin.zero_le _))
        · intro hij; exact Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp hij))
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp
        · simpa using hval i'
  · rintro ⟨f, hf, hval⟩
    induction w generalizing u with
    | nil =>
      cases u with
      | nil => exact List.Sublist.slnil
      | cons x xs => exact Fin.elim0 (f ⟨0, by simp⟩)
    | cons a ws ih =>
      cases u with
      | nil => exact List.nil_sublist _
      | cons x xs =>
        have hpos0 : (0 : ℕ) < (x :: xs).length := by simp
        let z0 : Fin (x :: xs).length := ⟨0, hpos0⟩
        by_cases h0 : (f z0).1 = 0
        · have hxa : x = a := by
            have hv := hval z0
            have h1 : (a :: ws)[(f z0).1]'(f z0).2 = a :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem, h0]; rfl)
            have h2 : (x :: xs)[z0.1]'z0.2 = x := rfl
            exact (h2 ▸ hv.symm).trans h1
          subst x
          let g : Fin xs.length → Fin ws.length := fun i =>
            ⟨(f i.succ).1 - 1, by
              have hlt : 0 < (f i.succ).1 := by
                have := hf (show z0 < i.succ from Fin.succ_pos i)
                omega
              have hle := (f i.succ).2
              simp only [List.length_cons] at hle
              omega⟩
          have hsub : xs.Sublist ws := ih g (by
            intro i j hij
            have hlt1 : 0 < (f i.succ).1 := by
              have := hf (show z0 < i.succ from Fin.succ_pos i)
              omega
            have hlt2 := hf (Fin.succ_lt_succ_iff.mpr hij)
            simp only [Fin.lt_def, g]
            omega) (by
            intro i
            have hlt1 : 0 < (f i.succ).1 := by
              have := hf (show z0 < i.succ from Fin.succ_pos i)
              omega
            have hv := hval i.succ
            have hidx : ((f i.succ).1 - 1) + 1 = (f i.succ).1 := by omega
            refine Option.some.inj ?_
            rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
            change (a :: ws)[((f i.succ).1 - 1) + 1]? = (a :: xs)[i.1 + 1]?
            rw [hidx, List.getElem?_eq_getElem (f i.succ).2, hv, List.getElem?_eq_getElem i.succ.2]
            rfl)
          exact List.Sublist.cons_cons a hsub
        · let g : Fin (x :: xs).length → Fin ws.length := fun i =>
            ⟨(f i).1 - 1, by
              have hpos : 0 < (f i).1 := by
                by_cases hi : i.1 = 0
                · have : i = z0 := Fin.ext hi
                  subst this; omega
                · have := hf (show z0 < i from by simp only [Fin.lt_def, z0]; omega)
                  omega
              have hle := (f i).2
              simp only [List.length_cons] at hle
              omega⟩
          refine List.Sublist.cons a (ih g ?_ ?_)
          · intro i j hij
            have hpos : 0 < (f i).1 := by
              by_cases hi : i.1 = 0
              · have : i = z0 := Fin.ext hi
                subst this; omega
              · have := hf (show z0 < i from by simp only [Fin.lt_def, z0]; omega)
                omega
            have hlt := hf hij
            simp only [Fin.lt_def, g]
            omega
          · intro i
            have hpos : 0 < (f i).1 := by
              by_cases hi : i.1 = 0
              · have : i = z0 := Fin.ext hi
                subst this; omega
              · have := hf (show z0 < i from by simp only [Fin.lt_def, z0]; omega)
                omega
            have hv := hval i
            have hidx : ((f i).1 - 1) + 1 = (f i).1 := by omega
            refine Option.some.inj ?_
            rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
            change (a :: ws)[((f i).1 - 1) + 1]? = (x :: xs)[i.1]?
            rw [hidx, List.getElem?_eq_getElem (f i).2, hv, List.getElem?_eq_getElem i.2]

lemma sublist_triple {w : List ℕ} {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < w.length) :
    [w[i]'(by omega), w[j]'(by omega), w[k]].Sublist w := by
  rw [zz0c]
  simp only [List.length_cons, List.length_nil]
  let f : Fin 3 → Fin w.length := fun t =>
    match t with
    | ⟨0, _⟩ => ⟨i, by omega⟩
    | ⟨1, _⟩ => ⟨j, by omega⟩
    | ⟨_ + 2, _⟩ => ⟨k, hk⟩
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [f, Fin.lt_def] at hab ⊢ <;> omega
  · intro a
    fin_cases a <;> rfl

lemma sublist_quad {w : List ℕ} {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < w.length) :
    [w[i]'(by omega), w[j]'(by omega), w[k]'(by omega), w[l]].Sublist w := by
  rw [zz0c]
  simp only [List.length_cons, List.length_nil]
  let f : Fin 4 → Fin w.length := fun t =>
    match t with
    | ⟨0, _⟩ => ⟨i, by omega⟩
    | ⟨1, _⟩ => ⟨j, by omega⟩
    | ⟨2, _⟩ => ⟨k, by omega⟩
    | ⟨_ + 3, _⟩ => ⟨l, hl⟩
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [f, Fin.lt_def] at hab ⊢ <;> omega
  · intro a
    fin_cases a <;> rfl

/-- `Good231_321 w` means no entry has two larger entries to its left. -/
def Good231_321 (w : List ℕ) : Prop :=
  ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < w.length),
    ¬(w[k] < w[i]'(by omega) ∧ w[k] < w[j]'(by omega))

lemma good231_321_iff_avoids {w : List ℕ} (hnd : w.Nodup) :
    Good231_321 w ↔ Avoids w [1, 2, 0] ∧ Avoids w [2, 1, 0] := by
  constructor
  · intro hgood
    constructor
    · intro u hsub hlen hiso
      have hlen3 : u.length = 3 := by simpa using hlen
      rw [zz0c] at hsub
      obtain ⟨f, hf, hval⟩ := hsub
      have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (by simp [Fin.lt_def])
      have h12 : f ⟨1, by omega⟩ < f ⟨2, by omega⟩ := hf (by simp [Fin.lt_def])
      have hlt0 : u.getD 2 0 < u.getD 0 0 := (hiso 2 0 (by simp) (by simp)).mpr (by decide)
      have hlt1 : u.getD 2 0 < u.getD 1 0 := (hiso 2 1 (by simp) (by simp)).mpr (by decide)
      have hu0 : u.getD 0 0 = w[(f ⟨0, by omega⟩).1] := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨0, by omega⟩]
      have hu1 : u.getD 1 0 = w[(f ⟨1, by omega⟩).1] := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨1, by omega⟩]
      have hu2 : u.getD 2 0 = w[(f ⟨2, by omega⟩).1] := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨2, by omega⟩]
      rw [hu0, hu2] at hlt0
      rw [hu1, hu2] at hlt1
      exact hgood _ _ _ h01 h12 (f ⟨2, by omega⟩).2 ⟨hlt0, hlt1⟩
    · intro u hsub hlen hiso
      have hlen3 : u.length = 3 := by simpa using hlen
      rw [zz0c] at hsub
      obtain ⟨f, hf, hval⟩ := hsub
      have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (by simp [Fin.lt_def])
      have h12 : f ⟨1, by omega⟩ < f ⟨2, by omega⟩ := hf (by simp [Fin.lt_def])
      have hlt0 : u.getD 2 0 < u.getD 0 0 := (hiso 2 0 (by simp) (by simp)).mpr (by decide)
      have hlt1 : u.getD 2 0 < u.getD 1 0 := (hiso 2 1 (by simp) (by simp)).mpr (by decide)
      have hu0 : u.getD 0 0 = w[(f ⟨0, by omega⟩).1] := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨0, by omega⟩]
      have hu1 : u.getD 1 0 = w[(f ⟨1, by omega⟩).1] := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨1, by omega⟩]
      have hu2 : u.getD 2 0 = w[(f ⟨2, by omega⟩).1] := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨2, by omega⟩]
      rw [hu0, hu2] at hlt0
      rw [hu1, hu2] at hlt1
      exact hgood _ _ _ h01 h12 (f ⟨2, by omega⟩).2 ⟨hlt0, hlt1⟩
  · rintro ⟨h231, h321⟩ i j k hij hjk hk ⟨hki, hkj⟩
    have hne : w[i]'(by omega) ≠ w[j]'(by omega) := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    have hsub := sublist_triple hij hjk hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine h231 _ hsub rfl fun a b ha hb => ?_
      simp only [List.length_cons, List.length_nil] at ha hb
      interval_cases a <;> interval_cases b <;> simp_all <;> omega
    · refine h321 _ hsub rfl fun a b ha hb => ?_
      simp only [List.length_cons, List.length_nil] at ha hb
      interval_cases a <;> interval_cases b <;> simp_all <;> omega

lemma good231_321_map {w : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, x < y → f x < f y) :
    Good231_321 (w.map f) ↔ Good231_321 w := by
  have hiff : ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y := by
    intro x hx y hy
    constructor
    · intro h
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
      · exact lt_irrefl _ h
      · exact lt_asymm h (hf y hy x hx hgt)
    · exact hf x hx y hy
  constructor
  · intro h i j k hij hjk hk ⟨h1, h2⟩
    have h1' := (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h1
    have h2' := (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h2
    exact h i j k hij hjk (by simpa using hk) (by simpa using And.intro h1' h2')
  · intro h i j k hij hjk hk ⟨h1, h2⟩
    have hk' : k < w.length := by simpa using hk
    simp only [List.getElem_map] at h1 h2
    have h1' := (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h1
    have h2' := (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h2
    exact h i j k hij hjk hk' ⟨h1', h2'⟩

/-! #### West's stack-sorting map properties -/

lemma popLess_perm (x : ℕ) (st : List ℕ) :
    ((popLess x st).1 ++ (popLess x st).2).Perm st := by
  induction st with
  | nil => simp [popLess]
  | cons t st ih =>
    simp only [popLess]
    split_ifs with h
    · simpa using ih.cons t
    · exact List.Perm.refl _

lemma sortAux_perm (w st : List ℕ) : (sortAux w st).Perm (w ++ st) := by
  induction w generalizing st with
  | nil => simp [sortAux]
  | cons x xs ih =>
    simp only [sortAux]
    have h1 := ih (x :: (popLess x st).2)
    have h2 : ((popLess x st).1 ++ sortAux xs (x :: (popLess x st).2)).Perm
        ((popLess x st).1 ++ (xs ++ x :: (popLess x st).2)) :=
      List.Perm.append_left _ h1
    refine h2.trans ?_
    have h3 : ((popLess x st).1 ++ (xs ++ x :: (popLess x st).2)).Perm
        (x :: xs ++ ((popLess x st).1 ++ (popLess x st).2)) := by
      have ha : ((popLess x st).1 ++ (xs ++ x :: (popLess x st).2)).Perm
          (xs ++ ((popLess x st).1 ++ x :: (popLess x st).2)) :=
        List.perm_append_comm_assoc _ _ _
      have hb : ((popLess x st).1 ++ x :: (popLess x st).2).Perm
          (x :: ((popLess x st).1 ++ (popLess x st).2)) := List.perm_middle
      exact (ha.trans (List.Perm.append_left xs hb)).trans List.perm_middle
    exact h3.trans (List.Perm.append_left (x :: xs) (popLess_perm x st))

lemma zz03 (w : List ℕ) : (stackSort w).Perm w := by
  simpa [stackSort] using sortAux_perm w []

lemma popLess_mem_snd {x t : ℕ} {st : List ℕ} (ht : t ∈ (popLess x st).2) : t ∈ st := by
  have hp := popLess_perm x st
  exact hp.subset (List.mem_append_right _ ht)

lemma popLess_all_lt {x : ℕ} {st : List ℕ} (h : ∀ t ∈ st, t < x) :
    popLess x st = (st, []) := by
  induction st with
  | nil => simp [popLess]
  | cons t ts ih =>
    have ht : t < x := h t (by simp)
    have hts : ∀ y ∈ ts, y < x := fun y hy => h y (by simp [hy])
    simp [popLess, ht, ih hts]

lemma popLess_append_gt {x m : ℕ} {st : List ℕ} (hxm : x < m) :
    popLess x (st ++ [m]) = ((popLess x st).1, (popLess x st).2 ++ [m]) := by
  induction st with
  | nil =>
    have hnm : ¬(m < x) := not_lt_of_gt hxm
    simp [popLess, hnm]
  | cons t ts ih =>
    simp only [List.cons_append, popLess]
    split_ifs with ht
    · simp [ih]
    · simp

lemma sortAux_append_gt {R st : List ℕ} {m : ℕ} (hR : ∀ x ∈ R, x < m) :
    sortAux R (st ++ [m]) = sortAux R st ++ [m] := by
  induction R generalizing st with
  | nil => simp [sortAux]
  | cons x xs ih =>
    have hxm : x < m := hR x (by simp)
    have hxs : ∀ y ∈ xs, y < m := fun y hy => hR y (by simp [hy])
    simp only [sortAux, popLess_append_gt hxm]
    rw [← List.cons_append, ih hxs, List.append_assoc]

lemma sortAux_split {L R st : List ℕ} {m : ℕ}
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) (hst : ∀ t ∈ st, t < m) :
    sortAux (L ++ m :: R) st = sortAux L st ++ sortAux R [] ++ [m] := by
  induction L generalizing st with
  | nil =>
    simp only [List.nil_append, sortAux, popLess_all_lt hst]
    have h1 := sortAux_append_gt (st := []) hR
    simpa using h1
  | cons x xs ih =>
    have hxm : x < m := hL x (by simp)
    have hxs : ∀ y ∈ xs, y < m := fun y hy => hL y (by simp [hy])
    have hst' : ∀ t ∈ x :: (popLess x st).2, t < m := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hxm
      · exact hst t (popLess_mem_snd ht')
    simp only [List.cons_append, sortAux]
    rw [ih hxs hst']
    simp only [List.append_assoc]

lemma stackSort_split {L R : List ℕ} {m : ℕ}
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    stackSort (L ++ m :: R) = stackSort L ++ stackSort R ++ [m] :=
  sortAux_split hL hR (fun _ h => absurd h (List.not_mem_nil))

lemma popLess_map {f : ℕ → ℕ} {x : ℕ} {st : List ℕ}
    (hf : ∀ t ∈ st, t < x ↔ f t < f x) :
    popLess (f x) (st.map f) = ((popLess x st).1.map f, (popLess x st).2.map f) := by
  induction st with
  | nil => simp [popLess]
  | cons t ts ih =>
    have htx := hf t (by simp)
    have hts : ∀ y ∈ ts, y < x ↔ f y < f x := fun y hy => hf y (by simp [hy])
    simp only [List.map_cons, popLess]
    by_cases h : t < x
    · have hf' : f t < f x := htx.mp h
      simp [h, hf', ih hts]
    · have hf' : ¬(f t < f x) := fun h1 => h (htx.mpr h1)
      simp [h, hf']

lemma sortAux_map {f : ℕ → ℕ} {w st : List ℕ}
    (hf : ∀ a ∈ w ++ st, ∀ b ∈ w ++ st, a < b → f a < f b) :
    sortAux (w.map f) (st.map f) = (sortAux w st).map f := by
  induction w generalizing st with
  | nil => simp [sortAux]
  | cons x xs ih =>
    have hiff : ∀ a ∈ (x :: xs) ++ st, ∀ b ∈ (x :: xs) ++ st, a < b ↔ f a < f b := by
      intro a ha b hb
      constructor
      · exact hf a ha b hb
      · intro h
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
        · exact lt_irrefl _ h
        · exact lt_asymm h (hf b hb a ha hgt)
    have hpop : popLess (f x) (st.map f) = ((popLess x st).1.map f, (popLess x st).2.map f) :=
      popLess_map fun t ht => hiff t (by simp [ht]) x (by simp)
    simp only [List.map_cons, sortAux, hpop, List.map_append]
    congr 1
    rw [← List.map_cons]
    refine ih fun a ha b hb => hf a ?_ b ?_
    · simp only [List.mem_append, List.mem_cons] at ha ⊢
      rcases ha with ha | rfl | ha
      · exact Or.inl (Or.inr ha)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (popLess_mem_snd ha)
    · simp only [List.mem_append, List.mem_cons] at hb ⊢
      rcases hb with hb | rfl | hb
      · exact Or.inl (Or.inr hb)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (popLess_mem_snd hb)

lemma stackSort_map {f : ℕ → ℕ} {w : List ℕ}
    (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f a < f b) :
    stackSort (w.map f) = (stackSort w).map f := by
  simpa [stackSort] using sortAux_map (st := []) (by simpa using hf)

/-! #### Exact counting of `setB p q` via `hRec p q` -/

/-- `setB p q`: permutations `w ∈ PermL (p + q)` such that `stackSort w` starts with
`0, 1, ..., p - 1` and avoids `231` and `321`. -/
noncomputable def setB (p q : ℕ) : Finset (List ℕ) :=
  letI := Classical.decPred (fun w : List ℕ => (stackSort w).take p = List.range p ∧ Good231_321 (stackSort w))
  (PermL (p + q)).filter fun w => (stackSort w).take p = List.range p ∧ Good231_321 (stackSort w)

lemma mem_setB {p q : ℕ} {w : List ℕ} :
    w ∈ setB p q ↔ w ∈ PermL (p + q) ∧ (stackSort w).take p = List.range p ∧ Good231_321 (stackSort w) := by
  simp [setB]

lemma b_eq_card_setB (n : ℕ) : OMA.S_oeis_a165543.b n = (setB 0 n).card := by
  classical
  rw [OMA.S_oeis_a165543.b]
  have h1 := card_filter_Perm_eq_PermL n
    (fun w => Avoids (stackSort w) [1, 2, 0] ∧ Avoids (stackSort w) [2, 1, 0])
  rw [h1]
  congr 1
  ext w
  simp only [mem_filter, mem_setB, Nat.zero_add, List.take_zero, List.range_zero, true_and]
  constructor
  · rintro ⟨hw, h⟩
    have hnd : (stackSort w).Nodup := (zz03 w).nodup_iff.mpr (PermL_nodup hw)
    exact ⟨hw, (good231_321_iff_avoids hnd).mpr h⟩
  · rintro ⟨hw, h⟩
    have hnd : (stackSort w).Nodup := (zz03 w).nodup_iff.mpr (PermL_nodup hw)
    exact ⟨hw, (good231_321_iff_avoids hnd).mp h⟩

lemma good231_321_range (n : ℕ) : Good231_321 (List.range n) := by
  intro i j k hij hjk hk ⟨h1, _⟩
  simp only [List.getElem_range] at h1
  omega

/-- Every `w ∈ PermL (n + 1)` splits uniquely as `L ++ n :: R` where `L` and `R` have elements `< n`. -/
lemma split_at_max {n : ℕ} {w : List ℕ} (hw : w ∈ PermL (n + 1)) :
    ∃ L R : List ℕ, w = L ++ n :: R ∧ (∀ x ∈ L, x < n) ∧ (∀ x ∈ R, x < n) ∧
      (L ++ R).Perm (List.range n) := by
  have hmem : n ∈ w := (zz02 hw).mpr (Nat.lt_succ_self n)
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hmem
  have hnd : (L ++ n :: R).Nodup := PermL_nodup hw
  have hnL : n ∉ L := by
    intro h
    have h1 := List.nodup_append.mp hnd
    exact h1.2.2 n h n (by simp) rfl
  have hnR : n ∉ R := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hL : ∀ x ∈ L, x < n := by
    intro x hx
    have hlt : x < n + 1 := (zz02 hw).mp (List.mem_append_left _ hx)
    have hne : x ≠ n := fun heq => hnL (heq ▸ hx)
    omega
  have hR : ∀ x ∈ R, x < n := by
    intro x hx
    have hlt : x < n + 1 := (zz02 hw).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hne : x ≠ n := fun heq => hnR (heq ▸ hx)
    omega
  have hp : (L ++ R).Perm (List.range n) := by
    have h1 : (L ++ n :: R).Perm (n :: (L ++ R)) := List.perm_middle
    have h2 : (List.range (n + 1)).Perm (n :: List.range n) := by
      rw [List.range_succ]
      exact List.perm_append_singleton n (List.range n)
    have h3 : (n :: (L ++ R)).Perm (n :: List.range n) :=
      h1.symm.trans ((mem_PermL_iff_perm.mp hw).trans h2)
    exact (List.perm_cons n).mp h3
  exact ⟨L, R, rfl, hL, hR, hp⟩

/-- Uniqueness of splitting at `n` when all elements of `L, L'` are `< n`. -/
lemma split_at_max_inj {n : ℕ} {L1 R1 L2 R2 : List ℕ}
    (hL1 : ∀ x ∈ L1, x < n) (hL2 : ∀ x ∈ L2, x < n)
    (heq : L1 ++ n :: R1 = L2 ++ n :: R2) : L1 = L2 ∧ R1 = R2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => simpa using heq
    | cons y ys =>
      have : n = y := by simpa using congrArg List.head? heq
      exact absurd (this ▸ hL2 y (by simp)) (lt_irrefl n)
  | cons x xs ih =>
    cases L2 with
    | nil =>
      have : x = n := by simpa using congrArg List.head? heq
      exact absurd (this ▸ hL1 x (by simp)) (lt_irrefl n)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨rfl, rfl⟩ := ih (fun z hz => hL1 z (by simp [hz])) (fun z hz => hL2 z (by simp [hz])) htail
      exact ⟨rfl, rfl⟩

/-- Order-isomorphic embedding of `0..k-1` into `{0..k-2} ∪ {k-1+r}` (for `k ≥ 1`). -/
def embL (k r x : ℕ) : ℕ := if x + 1 = k then k - 1 + r else x

/-- Order-isomorphic embedding of `0..m-1` into `{k-1..k+r-2} ∪ {k+r..}` (for `k ≥ 1`). -/
def embR (k r x : ℕ) : ℕ := if x < r then k - 1 + x else k + x

lemma embL_strictMono {k r : ℕ} (hk : 1 ≤ k) :
    ∀ a < k, ∀ b < k, a < b → embL k r a < embL k r b := by
  intro a ha b hb hab
  simp only [embL]
  split_ifs <;> omega

lemma embR_strictMono (k r : ℕ) :
    ∀ a b, a < b → embR k r a < embR k r b := by
  intro a b hab
  simp only [embR]
  split_ifs <;> omega

lemma embL_embR_perm {k r s : ℕ} (hk : 1 ≤ k) :
    ((List.range k).map (embL k r) ++ (List.range (r + s)).map (embR k r)).Perm
      (List.range (k + r + s)) := by
  have hndL : ((List.range k).map (embL k r)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (embL_strictMono hk a ha b hb hlt) hab
    · exact ne_of_gt (embL_strictMono hk b hb a ha hgt) hab
  have hndR : ((List.range (r + s)).map (embR k r)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (embR_strictMono k r a b hlt) hab
    · exact ne_of_gt (embR_strictMono k r b a hgt) hab
  have hdisj : List.Disjoint ((List.range k).map (embL k r)) ((List.range (r + s)).map (embR k r)) := by
    intro y hyL hyR
    simp only [List.mem_map, List.mem_range] at hyL hyR
    obtain ⟨a, ha, rfl⟩ := hyL
    obtain ⟨b, hb, hba⟩ := hyR
    simp only [embL, embR] at hba
    split_ifs at hba <;> omega
  have hnd : (((List.range k).map (embL k r)) ++ ((List.range (r + s)).map (embR k r))).Nodup :=
    List.nodup_append.mpr ⟨hndL, hndR, fun a ha b hb hab => hdisj (hab ▸ ha) hb⟩
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun y => ?_
  simp only [List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · simp only [embL]; split_ifs <;> omega
    · simp only [embR]; split_ifs <;> omega
  · intro hy
    by_cases h1 : y < k - 1
    · exact Or.inl ⟨y, by omega, by simp [embL, show y + 1 ≠ k by omega]⟩
    · by_cases h2 : y < k - 1 + r
      · exact Or.inr ⟨y - (k - 1), by omega, by simp [embR, show y - (k - 1) < r by omega]; omega⟩
      · by_cases h3 : y = k - 1 + r
        · exact Or.inl ⟨k - 1, by omega, by simp [embL, show k - 1 + 1 = k by omega, h3]⟩
        · exact Or.inr ⟨y - k, by omega, by simp [embR, show ¬(y - k < r) by omega]; omega⟩

/-- Un-embedding for `embL`: maps `0..k-2` to themselves and `k-1+r` to `k-1`. -/
def unembL (k r y : ℕ) : ℕ := if y = k - 1 + r then k - 1 else y

/-- Un-embedding for `embR`: maps `k-1..k+r-2` to `0..r-1` and `≥ k+r` to `y - k`. -/
def unembR (k r y : ℕ) : ℕ := if y < k - 1 + r then y - (k - 1) else y - k

lemma unembL_embL {k r x : ℕ} (hk : 1 ≤ k) (hx : x < k) : unembL k r (embL k r x) = x := by
  simp only [embL, unembL]; split_ifs <;> omega

lemma unembR_embR {k r x : ℕ} (hk : 1 ≤ k) : unembR k r (embR k r x) = x := by
  simp only [embR, unembR]; split_ifs <;> omega

lemma embL_unembL {k r y : ℕ} (hk : 1 ≤ k) (hy : y < k - 1 ∨ y = k - 1 + r) :
    embL k r (unembL k r y) = y := by
  simp only [embL, unembL]; split_ifs <;> omega

lemma embR_unembR {k r y : ℕ} (hk : 1 ≤ k) (hy : (k - 1 ≤ y ∧ y < k - 1 + r) ∨ k + r ≤ y) :
    embR k r (unembR k r y) = y := by
  simp only [embR, unembR]; split_ifs <;> omega

lemma zz0o {α : Type*} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [h a (by simp), ih fun x hx => h x (by simp [hx])]

lemma card_setB_zero (p : ℕ) : (setB p 0).card = cat p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    cases p with
    | zero =>
      rw [cat_zero]
      have hset : setB 0 0 = {[]} := by
        ext w
        simp only [mem_setB, Nat.add_zero, mem_PermL_iff_perm, List.range_zero, List.perm_nil,
          mem_singleton]
        constructor
        · rintro ⟨rfl, _, _⟩; rfl
        · rintro rfl
          refine ⟨rfl, by simp [stackSort, sortAux], ?_⟩
          intro i j k _ _ hk; simp [stackSort, sortAux] at hk
      rw [hset, card_singleton]
    | succ m =>
      rw [cat_succ]
      let S := (range (m + 1)).sigma fun k => setB k 0 ×ˢ setB (m - k) 0
      have hcardS : S.card = ∑ k ∈ range (m + 1), cat k * cat (m - k) := by
        simp only [S, Finset.card_sigma, Finset.card_product]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [ih k (by omega), ih (m - k) (by omega)]
      rw [← hcardS]
      symm
      refine Finset.card_bij (fun x _ => x.2.1 ++ m :: x.2.2.map (· + x.1)) ?_ ?_ ?_
      · rintro ⟨k, ⟨L, R⟩⟩ hx
        simp only [S, mem_sigma, mem_range, mem_product, mem_setB, Nat.add_zero] at hx
        obtain ⟨hk, ⟨hLP, hLs, _⟩, ⟨hRP, hRs, _⟩⟩ := hx
        have hLlen : L.length = k := zz04 hLP
        have hRlen : R.length = m - k := zz04 hRP
        have hLlt : ∀ x ∈ L, x < m := fun x hx => by
          have := (zz02 hLP).mp hx; omega
        have hRlt : ∀ x ∈ R.map (· + k), x < m := by
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          have := (zz02 hRP).mp hz; omega
        have hLs' : stackSort L = List.range k := by
          have hlen : (stackSort L).length = k := by rw [(zz03 L).length_eq, hLlen]
          rwa [List.take_of_length_le (le_of_eq hlen)] at hLs
        have hRs' : stackSort R = List.range (m - k) := by
          have hlen : (stackSort R).length = m - k := by rw [(zz03 R).length_eq, hRlen]
          rwa [List.take_of_length_le (le_of_eq hlen)] at hRs
        have hsR : stackSort (R.map (· + k)) = (List.range (m - k)).map (· + k) := by
          rw [stackSort_map (fun a _ b _ hab => by omega), hRs']
        have hss : stackSort (L ++ m :: R.map (· + k)) = List.range (m + 1) := by
          rw [stackSort_split hLlt hRlt, hLs', hsR]
          have hcat : List.range k ++ (List.range (m - k)).map (· + k) = List.range m := by
            have h1 : m = k + (m - k) := by omega
            conv_rhs => rw [h1, List.range_add]
            congr 1
            refine List.map_congr_left fun x _ => by omega
          rw [hcat, List.range_succ]
        rw [mem_setB, Nat.add_zero]
        refine ⟨?_, ?_, ?_⟩
        · rw [mem_PermL_iff_perm]
          exact (zz03 _).symm.trans (hss ▸ List.Perm.refl _)
        · simp [hss]
        · rw [hss]; exact good231_321_range (m + 1)
      · rintro ⟨k1, ⟨L1, R1⟩⟩ hx1 ⟨k2, ⟨L2, R2⟩⟩ hx2 heq
        simp only [S, mem_sigma, mem_range, mem_product, mem_setB, Nat.add_zero] at hx1 hx2
        obtain ⟨hk1, ⟨hL1P, _, _⟩, _⟩ := hx1
        obtain ⟨hk2, ⟨hL2P, _, _⟩, _⟩ := hx2
        have hL1lt : ∀ x ∈ L1, x < m := fun x hx => by have := (zz02 hL1P).mp hx; omega
        have hL2lt : ∀ x ∈ L2, x < m := fun x hx => by have := (zz02 hL2P).mp hx; omega
        obtain ⟨hLeq, hReq⟩ := split_at_max_inj hL1lt hL2lt heq
        have hkeq : k1 = k2 := by
          have := congrArg List.length hLeq
          rw [zz04 hL1P, zz04 hL2P] at this
          exact this
        subst hkeq; subst hLeq
        have hReq' : R1 = R2 := List.map_injective_iff.mpr (fun a b hab => by omega) hReq
        subst hReq'; rfl
      · intro w hw
        rw [mem_setB, Nat.add_zero] at hw
        obtain ⟨hwP, hws, _⟩ := hw
        have hwlen : (stackSort w).length = m + 1 := by
          rw [(zz03 w).length_eq, zz04 hwP]
        have hss : stackSort w = List.range (m + 1) := by
          rwa [List.take_of_length_le (le_of_eq hwlen)] at hws
        obtain ⟨L, R, rfl, hLlt, hRlt, _⟩ := split_at_max hwP
        rw [stackSort_split hLlt hRlt, List.range_succ] at hss
        have hLR : stackSort L ++ stackSort R = List.range m := List.append_inj_left' hss rfl
        let k := L.length
        have hLsLen : (stackSort L).length = k := (zz03 L).length_eq
        have hRsLen : (stackSort R).length = R.length := (zz03 R).length_eq
        have hkm : k + R.length = m := by
          have := congrArg List.length hLR
          simpa [hLsLen, hRsLen] using this
        have hLs : stackSort L = List.range k := by
          have htake := congrArg (List.take k) hLR
          rw [List.take_left' hLsLen, List.take_range] at htake
          simpa [Nat.min_eq_left (by omega : k ≤ m)] using htake
        have hRs : stackSort R = (List.range (m - k)).map (· + k) := by
          have hdrop := congrArg (List.drop k) hLR
          rw [List.drop_left' hLsLen] at hdrop
          rw [hdrop]
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp [Nat.add_comm]
        have hLP : L ∈ PermL k := by
          rw [mem_PermL_iff_perm]
          exact (zz03 L).symm.trans (hLs ▸ List.Perm.refl _)
        have hRge : ∀ y ∈ R, k ≤ y := by
          intro y hy
          have hy' : y ∈ stackSort R := (zz03 R).mem_iff.mpr hy
          rw [hRs, List.mem_map] at hy'
          obtain ⟨z, _, rfl⟩ := hy'; omega
        let R' := R.map (· - k)
        have hRmap : R'.map (· + k) = R := by
          simp only [R', List.map_map]
          exact zz0o fun y hy => Nat.sub_add_cancel (hRge y hy)
        have hR's : stackSort R' = List.range (m - k) := by
          have h1 : stackSort R' = (stackSort R).map (· - k) :=
            stackSort_map fun a ha b hb hab => by
              have := hRge a ha; have := hRge b hb; omega
          rw [h1, hRs, List.map_map]
          have : ((· - k) ∘ (· + k)) = id := by ext x; simp
          simp [this]
        have hR'P : R' ∈ PermL (m - k) := by
          rw [mem_PermL_iff_perm]
          exact (zz03 R').symm.trans (hR's ▸ List.Perm.refl _)
        refine ⟨⟨k, (L, R')⟩, ?_, ?_⟩
        · simp only [S, mem_sigma, mem_range, mem_product, mem_setB, Nat.add_zero]
          refine ⟨by omega, ⟨hLP, by simp [hLs], hLs ▸ good231_321_range k⟩,
            ⟨hR'P, by simp [hR's], hR's ▸ good231_321_range (m - k)⟩⟩
        · simp [hRmap]

lemma zz0r {u : List ℕ} {m : ℕ} (hu : ∀ x ∈ u, x < m) :
    Good231_321 (u ++ [m]) ↔ Good231_321 u := by
  constructor
  · intro h i j k hij hjk hk ⟨h1, h2⟩
    have hlt1 : i < u.length := by omega
    have hlt2 : j < u.length := by omega
    refine h i j k hij hjk (by simp; omega) ?_
    simpa [List.getElem_append_left hlt1, List.getElem_append_left hlt2,
      List.getElem_append_left hk] using And.intro h1 h2
  · intro h i j k hij hjk hk ⟨h1, h2⟩
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hku : k < u.length
    · have hlt1 : i < u.length := by omega
      have hlt2 : j < u.length := by omega
      simp only [List.getElem_append_left hlt1, List.getElem_append_left hlt2,
        List.getElem_append_left hku] at h1 h2
      exact h i j k hij hjk hku ⟨h1, h2⟩
    · have hkeq : k = u.length := by omega
      subst hkeq
      have hlt1 : i < u.length := by omega
      simp only [List.getElem_append_left hlt1, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_singleton] at h1
      exact absurd h1 (not_lt_of_gt (hu _ (List.getElem_mem hlt1)))

lemma good231_321_append_left {u v : List ℕ} (h : Good231_321 (u ++ v)) : Good231_321 u := by
  intro i j k hij hjk hk ⟨h1, h2⟩
  refine h i j k hij hjk (by simp; omega) ?_
  simpa [List.getElem_append_left (by omega : i < u.length),
    List.getElem_append_left (by omega : j < u.length),
    List.getElem_append_left hk] using And.intro h1 h2

lemma good231_321_append_right {u v : List ℕ} (h : Good231_321 (u ++ v)) : Good231_321 v := by
  intro i j k hij hjk hk ⟨h1, h2⟩
  refine h (u.length + i) (u.length + j) (u.length + k) (by omega) (by omega) (by simp; omega) ?_
  simpa [List.getElem_append_right (Nat.le_add_right u.length _)] using And.intro h1 h2

lemma card_setB_eq_hRec (p q : ℕ) : (setB p q).card = hRec p q := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    cases q with
    | zero =>
      rw [hRec_zero, card_setB_zero]
    | succ q' =>
      rw [hRec_succ]
      let n := p + q'
      -- Partition setB p (q' + 1) by L.length ≤ p (part 1) vs L.length > p (part 2)
      let S1 := (range (p + 1)).sigma fun k => setB k 0 ×ˢ setB (p - k) q'
      let S2 := (range q').sigma fun j =>
        (setB p (j + 1)).sigma fun _ =>
          (range (q' - j)).sigma fun r => setB r (q' - 1 - j - r)
      have hcardS1 : S1.card = ∑ k ∈ range (p + 1), cat k * hRec (p - k) q' := by
        simp only [S1, Finset.card_sigma, Finset.card_product]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [card_setB_zero, ih q' (by omega)]
      have hcardS2 : S2.card =
          ∑ j ∈ range q', hRec p (j + 1) * ∑ r ∈ range (q' - j), hRec r (q' - 1 - j - r) := by
        simp only [S2, Finset.card_sigma]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [Finset.sum_const, smul_eq_mul, ih (j + 1) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        exact ih (q' - 1 - j - r) (by omega) r
      rw [← hcardS1, ← hcardS2]
      let f1 : (Σ k : ℕ, List ℕ × List ℕ) → List ℕ :=
        fun x => x.2.1 ++ n :: x.2.2.map (· + x.1)
      let f2 : (Σ j : ℕ, Σ _ : List ℕ, Σ r : ℕ, List ℕ) → List ℕ :=
        fun x => x.2.1.map (embL (p + x.1 + 1) x.2.2.1) ++ n :: x.2.2.2.map (embR (p + x.1 + 1) x.2.2.1)
      have hf1_mem : ∀ x ∈ S1, f1 x ∈ setB p (q' + 1) := by
        rintro ⟨k, ⟨L, R⟩⟩ hx
        simp only [S1, mem_sigma, mem_range, mem_product, mem_setB, Nat.add_zero] at hx
        obtain ⟨hk, ⟨hLP, hLs, _⟩, ⟨hRP, hRtake, hRgood⟩⟩ := hx
        have hLlen : L.length = k := zz04 hLP
        have hRlen : R.length = p - k + q' := zz04 hRP
        have hLlt : ∀ a ∈ L, a < n := fun a ha => by have := (zz02 hLP).mp ha; omega
        have hRlt : ∀ a ∈ R.map (· + k), a < n := by
          intro a ha; rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
          have := (zz02 hRP).mp hb; omega
        have hLs' : stackSort L = List.range k := by
          have hlen : (stackSort L).length = k := by rw [(zz03 L).length_eq, hLlen]
          rwa [List.take_of_length_le (le_of_eq hlen)] at hLs
        have hsR : stackSort (R.map (· + k)) = (stackSort R).map (· + k) :=
          stackSort_map fun a _ b _ hab => by omega
        have hpermLR : (L ++ R.map (· + k)).Perm (List.range n) := by
          have h1 : (L ++ R.map (· + k)).Perm (List.range k ++ (List.range (p - k + q')).map (· + k)) :=
            (mem_PermL_iff_perm.mp hLP).append ((mem_PermL_iff_perm.mp hRP).map (· + k))
          refine h1.trans ?_
          have hn : n = k + (p - k + q') := by omega
          conv_rhs => rw [hn, List.range_add]
          have hmap : (List.range (p - k + q')).map (· + k) = (List.range (p - k + q')).map (k + ·) :=
            List.map_congr_left fun a _ => by omega
          rw [hmap]
        have hwP : f1 ⟨k, (L, R)⟩ ∈ PermL (p + (q' + 1)) := by
          rw [mem_PermL_iff_perm]
          have hn1 : p + (q' + 1) = n + 1 := by omega
          rw [hn1, List.range_succ]
          refine (List.perm_middle.trans (List.Perm.cons n hpermLR)).trans ?_
          exact (List.perm_append_singleton n (List.range n)).symm
        rw [mem_setB]
        refine ⟨hwP, ?_, ?_⟩
        · -- take p of stackSort (f1 x) = range p
          simp only [f1, stackSort_split hLlt hRlt, hLs', hsR]
          have hlen1 : (List.range k ++ (stackSort R).map (· + k)).length = n := by
            simp [(zz03 R).length_eq, hRlen]; omega
          rw [List.take_append_of_le_length (by omega : p ≤ (List.range k ++ (stackSort R).map (· + k)).length)]
          rw [List.take_append, List.length_range, List.take_of_length_le (by simp; omega)]
          rw [← List.map_take, hRtake]
          have hp : p = k + (p - k) := by omega
          conv_rhs => rw [hp, List.range_add]
          congr 1
          refine List.map_congr_left fun a _ => by omega
        · -- Good231_321 of stackSort (f1 x)
          simp only [f1, stackSort_split hLlt hRlt, hLs', hsR]
          rw [zz0r]
          · intro i j l hij hjl hl ⟨h1, h2⟩
            have hRgood' : Good231_321 ((stackSort R).map (· + k)) :=
              (good231_321_map fun a _ b _ hab => by omega).mpr hRgood
            by_cases hlk : l < k
            · have hi : i < (List.range k).length := by simp; omega
              have hl' : l < (List.range k).length := by simp; omega
              simp only [List.getElem_append_left hi, List.getElem_append_left hl', List.getElem_range] at h1
              omega
            · have hge : k ≤ l := by omega
              have hval_l : k ≤ (List.range k ++ (stackSort R).map (· + k))[l] := by
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_range, List.getElem_map]
                omega
              have hij_ge : k ≤ i := by
                by_contra hlt
                have hi : i < (List.range k).length := by simp; omega
                simp only [List.getElem_append_left hi, List.getElem_range] at h1
                omega
              have hj_ge : k ≤ j := by omega
              simp only [List.getElem_append_right (by simp; omega : (List.range k).length ≤ i),
                List.getElem_append_right (by simp; omega : (List.range k).length ≤ j),
                List.getElem_append_right (by simp; omega : (List.range k).length ≤ l),
                List.length_range] at h1 h2
              exact hRgood' (i - k) (j - k) (l - k) (by omega) (by omega)
                (by simp only [List.length_append, List.length_range] at hl; omega) ⟨h1, h2⟩
          · intro a ha
            rw [List.mem_append] at ha
            rcases ha with ha | ha
            · rw [List.mem_range] at ha; omega
            · rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
              have hb' : b ∈ R := (zz03 R).mem_iff.mp hb
              have := (zz02 hRP).mp hb'; omega
      have hf2_mem : ∀ x ∈ S2, f2 x ∈ setB p (q' + 1) := by
        rintro ⟨j, ⟨L', ⟨r, R'⟩⟩⟩ hx
        simp only [S2, mem_sigma, mem_range, mem_setB] at hx
        obtain ⟨hj, ⟨hL'P, hL'take, hL'good⟩, hr, ⟨hR'P, hR'take, hR'good⟩⟩ := hx
        let k := p + j + 1
        have hk1 : 1 ≤ k := by omega
        have hL'len : L'.length = k := by rw [zz04 hL'P]; omega
        have hR'len : R'.length = q' - 1 - j := by rw [zz04 hR'P]; omega
        have hLlt : ∀ a ∈ L'.map (embL k r), a < n := by
          intro a ha; rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
          have := (zz02 hL'P).mp hb
          simp only [embL]; split_ifs <;> omega
        have hRlt : ∀ a ∈ R'.map (embR k r), a < n := by
          intro a ha; rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
          have := (zz02 hR'P).mp hb
          simp only [embR]; split_ifs <;> omega
        have hpermLR : (L'.map (embL k r) ++ R'.map (embR k r)).Perm (List.range n) := by
          have h1 : (L'.map (embL k r)).Perm ((List.range k).map (embL k r)) := by
            have := mem_PermL_iff_perm.mp hL'P
            have heq : p + (j + 1) = k := by omega
            rw [heq] at this
            exact this.map _
          have h2 : (R'.map (embR k r)).Perm ((List.range (r + (q' - 1 - j - r))).map (embR k r)) :=
            (mem_PermL_iff_perm.mp hR'P).map _
          have hn : k + r + (q' - 1 - j - r) = n := by omega
          exact (h1.append h2).trans (hn ▸ embL_embR_perm (s := q' - 1 - j - r) hk1)
        have hwP : f2 ⟨j, ⟨L', ⟨r, R'⟩⟩⟩ ∈ PermL (p + (q' + 1)) := by
          rw [mem_PermL_iff_perm]
          have hn1 : p + (q' + 1) = n + 1 := by omega
          rw [hn1, List.range_succ]
          refine (List.perm_middle.trans (List.Perm.cons n hpermLR)).trans ?_
          exact (List.perm_append_singleton n (List.range n)).symm
        have hsL : stackSort (L'.map (embL k r)) = (stackSort L').map (embL k r) :=
          stackSort_map fun a ha b hb hab =>
            embL_strictMono hk1 a (by have := (zz02 hL'P).mp ha; omega)
              b (by have := (zz02 hL'P).mp hb; omega) hab
        have hsR : stackSort (R'.map (embR k r)) = (stackSort R').map (embR k r) :=
          stackSort_map fun a _ b _ hab => embR_strictMono k r a b hab
        rw [mem_setB]
        refine ⟨hwP, ?_, ?_⟩
        · dsimp only [f2]
          rw [show p + j + 1 = k from rfl, stackSort_split hLlt hRlt, hsL, hsR]
          have hlenL : ((stackSort L').map (embL k r)).length = k := by
            simp [(zz03 L').length_eq, hL'len]
          rw [List.append_assoc, List.take_append_of_le_length (by omega : p ≤ ((stackSort L').map (embL k r)).length)]
          rw [← List.map_take, hL'take]
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_range] at hi2
            simp only [List.getElem_map, List.getElem_range, embL]
            rw [if_neg (by omega)]
        · dsimp only [f2]
          rw [show p + j + 1 = k from rfl, stackSort_split hLlt hRlt, hsL, hsR]
          rw [zz0r]
          · let u := (stackSort L').map (embL k r)
            let v := (stackSort R').map (embR k r)
            have huLen : u.length = k := by simp [u, (zz03 L').length_eq, hL'len]
            have huGood : Good231_321 u :=
              (good231_321_map fun a ha b hb hab =>
                embL_strictMono hk1 a (by have := (zz02 hL'P).mp ((zz03 L').mem_iff.mp ha); omega)
                  b (by have := (zz02 hL'P).mp ((zz03 L').mem_iff.mp hb); omega) hab).mpr hL'good
            have hvGood : Good231_321 v :=
              (good231_321_map fun a _ b _ hab => embR_strictMono k r a b hab).mpr hR'good
            have huMem : ∀ t (ht : t < u.length), u[t] < k - 1 ∨ u[t] = k - 1 + r := by
              intro t ht
              have ht' : t < (stackSort L').length := by simpa [u] using ht
              have hmem : (stackSort L')[t] ∈ L' := (zz03 L').mem_iff.mp (List.getElem_mem ht')
              have hlt := (zz02 hL'P).mp hmem
              simp only [u, List.getElem_map, embL]
              split_ifs <;> omega
            have huNodup : u.Nodup := by
              have h1 := (zz03 L').nodup_iff.mpr (PermL_nodup hL'P)
              rw [List.nodup_map_iff_inj_on h1]
              intro a ha b hb hab
              have ha' : a < k := by have := (zz02 hL'P).mp ((zz03 L').mem_iff.mp ha); omega
              have hb' : b < k := by have := (zz02 hL'P).mp ((zz03 L').mem_iff.mp hb); omega
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact ne_of_lt (embL_strictMono hk1 a ha' b hb' hlt) hab
              · exact ne_of_gt (embL_strictMono hk1 b hb' a ha' hgt) hab
            have hvMin : ∀ t (ht : t < v.length), k - 1 ≤ v[t] := by
              intro t ht
              simp only [v, List.getElem_map, embR]
              split_ifs <;> omega
            change Good231_321 (u ++ v)
            intro i1 i2 i3 h12 h23 h3 ⟨h31, h32⟩
            by_cases h3u : i3 < u.length
            · simp only [List.getElem_append_left (by omega : i1 < u.length),
                List.getElem_append_left (by omega : i2 < u.length),
                List.getElem_append_left h3u] at h31 h32
              exact huGood i1 i2 i3 h12 h23 h3u ⟨h31, h32⟩
            · by_cases h1u : i1 < u.length
              · by_cases h2u : i2 < u.length
                · simp only [List.getElem_append_left h1u, List.getElem_append_left h2u,
                    List.getElem_append_right (by omega : u.length ≤ i3)] at h31 h32
                  have hmin3 := hvMin (i3 - u.length) (by simp only [List.length_append] at h3; omega)
                  have hm1 := huMem i1 h1u
                  have hm2 := huMem i2 h2u
                  have he1 : u[i1] = k - 1 + r := by omega
                  have he2 : u[i2] = k - 1 + r := by omega
                  have := (List.Nodup.getElem_inj_iff huNodup).mp (he1.trans he2.symm)
                  omega
                · simp only [List.getElem_append_left h1u,
                    List.getElem_append_right (by omega : u.length ≤ i2),
                    List.getElem_append_right (by omega : u.length ≤ i3)] at h31 h32
                  have hlt3 : i3 - u.length < v.length := by simp only [List.length_append] at h3; omega
                  have hlt2 : i2 - u.length < v.length := by omega
                  have hmin3 := hvMin (i3 - u.length) hlt3
                  have hm1 := huMem i1 h1u
                  have he1 : u[i1] = k - 1 + r := by omega
                  have hv3_lt : v[i3 - u.length] < k - 1 + r := by omega
                  have hlen_sR : (stackSort R').length = q' - 1 - j := by
                    rw [(zz03 R').length_eq, hR'len]
                  have hget_r : ∀ t (ht : t < r), (stackSort R')[t]'(by omega) = t := by
                    intro t ht
                    have hcongr := congrArg (fun l => l.getD t 0) hR'take
                    rw [List.getD_eq_getElem _ _ (by simp [List.length_take]; omega),
                      List.getD_eq_getElem _ _ (by simp; omega),
                      List.getElem_take, List.getElem_range] at hcongr
                    exact hcongr
                  have hr_lt : i3 - u.length < r := by
                    by_contra hge
                    have hr_le : r ≤ i3 - u.length := by omega
                    have hlt3' : i3 - u.length < (stackSort R').length := by simpa [v] using hlt3
                    let x := (stackSort R')[i3 - u.length]'hlt3'
                    have hval_ge : r ≤ x := by
                      by_contra hlt_r
                      have hlt_r' : x < r := by omega
                      have htake_get : (stackSort R')[x]'(by omega) = x := hget_r x hlt_r'
                      have hndR' : (stackSort R').Nodup := (zz03 R').nodup_iff.mpr (PermL_nodup hR'P)
                      have heq_idx := (List.Nodup.getElem_inj_iff hndR').mp htake_get
                      omega
                    have hv3_eq : v[i3 - u.length]'hlt3 = embR k r x := by
                      simp only [v, List.getElem_map, x]
                    rw [hv3_eq] at hv3_lt
                    simp only [embR] at hv3_lt
                    split_ifs at hv3_lt <;> omega
                  have hlt2' : i2 - u.length < (stackSort R').length := by simpa [v] using hlt2
                  have hlt3' : i3 - u.length < (stackSort R').length := by simpa [v] using hlt3
                  have hv2 : (stackSort R')[i2 - u.length]'hlt2' = i2 - u.length := hget_r (i2 - u.length) (by omega)
                  have hv3 : (stackSort R')[i3 - u.length]'hlt3' = i3 - u.length := hget_r (i3 - u.length) hr_lt
                  have hm2 : v[i2 - u.length]'hlt2 = embR k r (i2 - u.length) := by
                    simp only [v, List.getElem_map, hv2]
                  have hm3 : v[i3 - u.length]'hlt3 = embR k r (i3 - u.length) := by
                    simp only [v, List.getElem_map, hv3]
                  rw [hm2, hm3] at h32
                  simp only [embR] at h32
                  split_ifs at h32 <;> omega
              · simp only [List.getElem_append_right (by omega : u.length ≤ i1),
                  List.getElem_append_right (by omega : u.length ≤ i2),
                  List.getElem_append_right (by omega : u.length ≤ i3)] at h31 h32
                exact hvGood (i1 - u.length) (i2 - u.length) (i3 - u.length) (by omega) (by omega)
                  (by simp only [List.length_append] at h3; omega) ⟨h31, h32⟩
          · intro a ha
            rw [List.mem_append] at ha
            rcases ha with ha | ha
            · exact hLlt a ((zz03 _).mem_iff.mp (hsL.symm ▸ ha))
            · exact hRlt a ((zz03 _).mem_iff.mp (hsR.symm ▸ ha))
      -- Injectivity of f1 on S1, f2 on S2, and disjointness of images!
      have hf1_inj : Set.InjOn f1 S1 := by
        rintro ⟨k1, ⟨L1, R1⟩⟩ hx1 ⟨k2, ⟨L2, R2⟩⟩ hx2 heq
        simp only [S1, mem_coe, mem_sigma, mem_range, mem_product, mem_setB, Nat.add_zero] at hx1 hx2
        obtain ⟨_, ⟨hL1P, _, _⟩, _⟩ := hx1
        obtain ⟨_, ⟨hL2P, _, _⟩, _⟩ := hx2
        have hL1lt : ∀ a ∈ L1, a < n := fun a ha => by have := (zz02 hL1P).mp ha; omega
        have hL2lt : ∀ a ∈ L2, a < n := fun a ha => by have := (zz02 hL2P).mp ha; omega
        obtain ⟨hLeq, hReq⟩ := split_at_max_inj hL1lt hL2lt heq
        have hkeq : k1 = k2 := by
          have := congrArg List.length hLeq
          rw [zz04 hL1P, zz04 hL2P] at this; exact this
        subst hkeq; subst hLeq
        have hReq' : R1 = R2 := List.map_injective_iff.mpr (fun a b hab => by omega) hReq
        subst hReq'; rfl
      have hf2_inj : Set.InjOn f2 S2 := by
        rintro ⟨j1, ⟨L1, ⟨r1, R1⟩⟩⟩ hx1 ⟨j2, ⟨L2, ⟨r2, R2⟩⟩⟩ hx2 heq
        simp only [S2, mem_coe, mem_sigma, mem_range, mem_setB] at hx1 hx2
        obtain ⟨hj1, ⟨hL1P, _, _⟩, hr1, ⟨hR1P, _, _⟩⟩ := hx1
        obtain ⟨hj2, ⟨hL2P, _, _⟩, hr2, ⟨hR2P, _, _⟩⟩ := hx2
        have hL1lt : ∀ a ∈ L1.map (embL (p + j1 + 1) r1), a < n := by
          intro a ha; rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
          have := (zz02 hL1P).mp hb; simp only [embL]; split_ifs <;> omega
        have hL2lt : ∀ a ∈ L2.map (embL (p + j2 + 1) r2), a < n := by
          intro a ha; rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
          have := (zz02 hL2P).mp hb; simp only [embL]; split_ifs <;> omega
        obtain ⟨hLeq, hReq⟩ := split_at_max_inj hL1lt hL2lt heq
        have hjeq : j1 = j2 := by
          have := congrArg List.length hLeq
          simp only [List.length_map, zz04 hL1P, zz04 hL2P] at this; omega
        subst hjeq
        let k := p + j1 + 1
        have hk1 : 1 ≤ k := by omega
        -- Recover r1 = r2 as the unique element ≥ k - 1 in L1.map (embL k r1)!
        have hmem_m1 : k - 1 + r1 ∈ L1.map (embL k r1) := by
          rw [List.mem_map]
          refine ⟨k - 1, (zz02 hL1P).mpr (by omega), ?_⟩
          simp [embL, show k - 1 + 1 = k by omega]
        rw [hLeq, List.mem_map] at hmem_m1
        obtain ⟨b2, hb2, hbe2⟩ := hmem_m1
        have hb2_lt : b2 < k := by have := (zz02 hL2P).mp hb2; omega
        simp only [embL] at hbe2
        have hreq : r1 = r2 := by split_ifs at hbe2 <;> omega
        subst hreq
        have hL1eq : L1 = L2 := by
          have h1 := congrArg (List.map (unembL k r1)) hLeq
          rw [show p + j1 + 1 = k from rfl] at h1
          simp only [List.map_map] at h1
          have hid1 : List.map (unembL k r1 ∘ embL k r1) L1 = L1 :=
            zz0o fun a ha => unembL_embL hk1 (by have := (zz02 hL1P).mp ha; omega)
          have hid2 : List.map (unembL k r1 ∘ embL k r1) L2 = L2 :=
            zz0o fun a ha => unembL_embL hk1 (by have := (zz02 hL2P).mp ha; omega)
          rwa [hid1, hid2] at h1
        have hR1eq : R1 = R2 := by
          have h1 := congrArg (List.map (unembR k r1)) hReq
          rw [show p + j1 + 1 = k from rfl] at h1
          simp only [List.map_map] at h1
          have hid1 : List.map (unembR k r1 ∘ embR k r1) R1 = R1 :=
            zz0o fun a _ => unembR_embR hk1
          have hid2 : List.map (unembR k r1 ∘ embR k r1) R2 = R2 :=
            zz0o fun a _ => unembR_embR hk1
          rwa [hid1, hid2] at h1
        subst hL1eq; subst hR1eq; rfl
      have hdisj : Disjoint (S1.image f1) (S2.image f2) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [mem_image] at hw1 hw2
        obtain ⟨⟨k, ⟨L1, R1⟩⟩, hx1, rfl⟩ := hw1
        obtain ⟨⟨j, ⟨L2, ⟨r, R2⟩⟩⟩, hx2, heq⟩ := hw2
        simp only [S1, mem_sigma, mem_range, mem_product, mem_setB, Nat.add_zero] at hx1
        simp only [S2, mem_sigma, mem_range, mem_setB] at hx2
        obtain ⟨hk, ⟨hL1P, _, _⟩, _⟩ := hx1
        obtain ⟨hj, ⟨hL2P, _, _⟩, hr, _⟩ := hx2
        have hL1lt : ∀ a ∈ L1, a < n := fun a ha => by have := (zz02 hL1P).mp ha; omega
        have hL2lt : ∀ a ∈ L2.map (embL (p + j + 1) r), a < n := by
          intro a ha; rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
          have := (zz02 hL2P).mp hb; simp only [embL]; split_ifs <;> omega
        obtain ⟨hLeq, _⟩ := split_at_max_inj hL2lt hL1lt heq
        have hlen := congrArg List.length hLeq
        simp only [List.length_map, zz04 hL1P, zz04 hL2P] at hlen
        omega
      -- Surjectivity: every w ∈ setB p (q' + 1) lies in S1.image f1 ∪ S2.image f2!
      have hunion : setB p (q' + 1) = S1.image f1 ∪ S2.image f2 := by
        ext w
        rw [mem_union]
        constructor
        · intro hw
          rw [mem_setB] at hw
          obtain ⟨hwP, hwtake, hwgood⟩ := hw
          have hwP' : w ∈ PermL (n + 1) := by rwa [show n + 1 = p + (q' + 1) by omega]
          obtain ⟨L, R, rfl, hLlt, hRlt, hLRperm⟩ := split_at_max hwP'
          rw [stackSort_split hLlt hRlt] at hwtake hwgood
          have hLRgood : Good231_321 (stackSort L ++ stackSort R) :=
            (zz0r fun a ha => by
              rw [List.mem_append] at ha
              rcases ha with ha | ha
              · exact hLlt a ((zz03 L).mem_iff.mp ha)
              · exact hRlt a ((zz03 R).mem_iff.mp ha)).mp hwgood
          have hLgood : Good231_321 (stackSort L) := good231_321_append_left hLRgood
          have hRgood : Good231_321 (stackSort R) := good231_321_append_right hLRgood
          have hLRlen : (stackSort L ++ stackSort R).length = n := by
            rw [List.length_append, (zz03 L).length_eq, (zz03 R).length_eq,
              ← List.length_append, hLRperm.length_eq, List.length_range]
          have hLRtake : (stackSort L ++ stackSort R).take p = List.range p := by
            rwa [List.take_append_of_le_length (by omega : p ≤ (stackSort L ++ stackSort R).length)] at hwtake
          let k := L.length
          have hLsLen : (stackSort L).length = k := (zz03 L).length_eq
          have hkle : k ≤ n := by
            have := hLRperm.length_eq; simp only [List.length_append, List.length_range] at this; omega
          have hRlen : R.length = n - k := by
            have := hLRperm.length_eq; simp only [List.length_append, List.length_range] at this; omega
          by_cases hkp : k ≤ p
          · -- Part 1: k ≤ p
            left
            have hLs : stackSort L = List.range k := by
              have h1 := congrArg (List.take k) hLRtake
              rw [List.take_take, Nat.min_eq_left hkp, List.take_left' hLsLen,
                List.take_range, Nat.min_eq_left hkp] at h1
              exact h1
            have hLP : L ∈ PermL k := by
              rw [mem_PermL_iff_perm]
              exact (zz03 L).symm.trans (hLs ▸ List.Perm.refl _)
            have hRge : ∀ y ∈ R, k ≤ y := by
              intro y hy
              by_contra hlt
              have hlt' : y < k := by omega
              have hmemL : y ∈ L := (zz02 hLP).mpr hlt'
              have hnd : (L ++ R).Nodup := hLRperm.nodup_iff.mpr List.nodup_range
              exact (List.nodup_append.mp hnd).2.2 y hmemL y hy rfl
            let R' := R.map (· - k)
            have hRmap : R'.map (· + k) = R := by
              simp only [R', List.map_map]
              exact zz0o fun y hy => Nat.sub_add_cancel (hRge y hy)
            have hR'perm : R'.Perm (List.range (p - k + q')) := by
              have hndR : R.Nodup := (List.nodup_append.mp (hLRperm.nodup_iff.mpr List.nodup_range)).2.1
              have hndR' : R'.Nodup := by
                rw [List.nodup_map_iff_inj_on hndR]
                intro a ha b hb hab; have := hRge a ha; have := hRge b hb; omega
              refine (List.perm_ext_iff_of_nodup hndR' List.nodup_range).mpr fun x => ?_
              simp only [R', List.mem_map, List.mem_range]
              constructor
              · rintro ⟨y, hy, rfl⟩
                have hylt := hRlt y hy
                have hyge := hRge y hy
                omega
              · intro hx
                have hy_mem : x + k ∈ L ++ R := hLRperm.mem_iff.mpr (List.mem_range.mpr (by omega))
                rw [List.mem_append] at hy_mem
                rcases hy_mem with hLmem | hRmem
                · have := (zz02 hLP).mp hLmem; omega
                · exact ⟨x + k, hRmem, by omega⟩
            have hR's : stackSort R' = (stackSort R).map (· - k) :=
              stackSort_map fun a ha b hb hab => by
                have := hRge a ha; have := hRge b hb; omega
            have hR'take : (stackSort R').take (p - k) = List.range (p - k) := by
              have hsub : (stackSort R).take (p - k) = (List.range p).drop k := by
                have h1 := congrArg (List.drop k) hLRtake
                rw [List.drop_take, List.drop_left' hLsLen] at h1
                exact h1
              rw [hR's, ← List.map_take, hsub]
              apply List.ext_getElem
              · simp
              · intro i hi1 hi2
                simp only [List.length_range] at hi2
                simp
            have hR'good : Good231_321 (stackSort R') := by
              rw [hR's]
              exact (good231_321_map fun a ha b hb hab => by
                have := hRge a ((zz03 R).mem_iff.mp ha)
                have := hRge b ((zz03 R).mem_iff.mp hb); omega).mpr hRgood
            rw [mem_image]
            refine ⟨⟨k, (L, R')⟩, ?_, by simp [f1, hRmap]⟩
            simp only [S1, mem_sigma, mem_range, mem_product, mem_setB, Nat.add_zero]
            exact ⟨by omega, ⟨hLP, by simp [hLs], hLs ▸ good231_321_range k⟩,
              ⟨mem_PermL_iff_perm.mpr hR'perm, hR'take, hR'good⟩⟩
          · -- Part 2: k > p
            right
            let j := k - p - 1
            have hk_eq : k = p + j + 1 := by omega
            have hj_lt : j < q' := by omega
            have hk1 : 1 ≤ k := by omega
            have hLne : L ≠ [] := fun h => by simp [k, h] at hk1
            have hLtake : (stackSort L).take p = List.range p := by
              rwa [List.take_append_of_le_length (by omega : p ≤ (stackSort L).length)] at hLRtake
            -- Key lemma: at most ONE element of L can be ≥ k - 1!
            -- Wait: let m be the maximum element of L (exists since L ≠ []).
            -- Show ∀ x ∈ L, x ≠ m → x < k - 1!
            have hndLR : (L ++ R).Nodup := hLRperm.nodup_iff.mpr List.nodup_range
            have hndL : L.Nodup := (List.nodup_append.mp hndLR).1
            have hndR : R.Nodup := (List.nodup_append.mp hndLR).2.1
            have hdisjLR : ∀ x ∈ L, x ∉ R := fun x hx hR => (List.nodup_append.mp hndLR).2.2 x hx x hR rfl
            -- For any y ∈ R, at most one element of L is > y!
            have hatmost1 : ∀ y ∈ R, ∀ a ∈ L, ∀ b ∈ L, y < a → y < b → a = b := by
              intro y hy a ha b hb hya hyb
              by_contra hne
              have ha' : a ∈ stackSort L := (zz03 L).mem_iff.mpr ha
              have hb' : b ∈ stackSort L := (zz03 L).mem_iff.mpr hb
              have hy' : y ∈ stackSort R := (zz03 R).mem_iff.mpr hy
              obtain ⟨ia, hia, haeq⟩ := List.getElem_of_mem ha'
              obtain ⟨ib, hib, hbeq⟩ := List.getElem_of_mem hb'
              obtain ⟨iy, hiy, hyeq⟩ := List.getElem_of_mem hy'
              have hiab : ia ≠ ib := fun h => by subst h; exact hne (haeq.symm.trans hbeq)
              rcases lt_or_gt_of_ne hiab with hlt | hgt
              · refine hLRgood ia ib ((stackSort L).length + iy) hlt (by omega) (by simp; omega) ?_
                simp only [List.getElem_append_left hia, List.getElem_append_left hib,
                  List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                  haeq, hbeq, hyeq]
                exact ⟨hya, hyb⟩
              · refine hLRgood ib ia ((stackSort L).length + iy) hgt (by omega) (by simp; omega) ?_
                simp only [List.getElem_append_left hib, List.getElem_append_left hia,
                  List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                  haeq, hbeq, hyeq]
                exact ⟨hyb, hya⟩
            -- Therefore EVERY x < k - 1 belongs to L!
            have hsmallL : ∀ x < k - 1, x ∈ L := by
              intro x hx
              by_contra hxL
              have hxLR : x ∈ L ++ R := hLRperm.mem_iff.mpr (List.mem_range.mpr (by omega))
              have hxR : x ∈ R := (List.mem_append.mp hxLR).resolve_left hxL
              -- Since |L| = k and at most k - 1 elements of {0..x-1} exist (actually x ≤ k - 2 elements are < x!),
              -- L has at least 2 elements > x!
              have hsub : (L.toFinset.filter (· > x)).card ≥ 2 := by
                have hcardL : L.toFinset.card = k := by rw [List.toFinset_card_of_nodup hndL]
                have hle : (L.toFinset.filter (fun z => ¬(z > x))).card ≤ x := by
                  have hsub2 : L.toFinset.filter (fun z => ¬(z > x)) ⊆ range x := by
                    intro z hz
                    simp only [mem_filter, List.mem_toFinset, mem_range] at hz ⊢
                    have hne : z ≠ x := fun h => hxL (h ▸ hz.1)
                    omega
                  calc (L.toFinset.filter (fun z => ¬(z > x))).card
                      ≤ (range x).card := Finset.card_le_card hsub2
                    _ = x := Finset.card_range x
                have hadd := Finset.card_filter_add_card_filter_not (s := L.toFinset) (p := fun z => z > x)
                omega
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.toFinset.filter (· > x)).card)
              simp only [mem_filter, List.mem_toFinset] at ha hb
              exact hab (hatmost1 x hxR a ha.1 b hb.1 ha.2 hb.2)
            -- Now L has length k and contains all of 0..k-2, so L has a UNIQUE element m ≥ k - 1!
            have hex_m : ∃ m ∈ L, k - 1 ≤ m := by
              by_contra hall
              push Not at hall
              have hsub : L.toFinset ⊆ range (k - 1) := by
                intro z hz; rw [List.mem_toFinset] at hz; rw [mem_range]; exact hall z hz
              have hle := Finset.card_le_card hsub
              rw [List.toFinset_card_of_nodup hndL, Finset.card_range] at hle
              omega
            obtain ⟨m, hmL, hmge⟩ := hex_m
            have hm_lt : m < n := hLlt m hmL
            have hm_uniq : ∀ x ∈ L, x < k - 1 ∨ x = m := by
              intro x hx
              by_cases hlt : x < k - 1
              · exact Or.inl hlt
              · right
                by_contra hne
                -- Then L contains {0..k-2} ∪ {x, m}, which has size k + 1 > k!
                have hsub : insert x (insert m (range (k - 1))) ⊆ L.toFinset := by
                  intro z hz
                  simp only [mem_insert, mem_range, List.mem_toFinset] at hz ⊢
                  rcases hz with rfl | rfl | hz
                  · exact hx
                  · exact hmL
                  · exact hsmallL z hz
                have hle := Finset.card_le_card hsub
                rw [List.toFinset_card_of_nodup hndL] at hle
                have hcard1 : (insert m (range (k - 1))).card = k := by
                  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range]; omega
                have hcard2 : (insert x (insert m (range (k - 1)))).card = k + 1 := by
                  rw [Finset.card_insert_of_notMem (by simp [hne]; omega), hcard1]
                omega
            let r := m - (k - 1)
            have hr_lt : r < q' - j := by omega
            have hm_eq : m = k - 1 + r := by omega
            -- Check elements of R: every y ∈ R satisfies (k - 1 ≤ y ∧ y < k - 1 + r) ∨ k + r ≤ y!
            have hRvals : ∀ y ∈ R, (k - 1 ≤ y ∧ y < k - 1 + r) ∨ k + r ≤ y := by
              intro y hy
              have hne1 : ¬(y < k - 1) := fun hlt => hdisjLR y (hsmallL y hlt) hy
              have hne2 : y ≠ m := fun heq => hdisjLR m hmL (heq ▸ hy)
              omega
            -- Check stackSort R starts with k - 1, k, ..., k - 1 + r - 1!
            have hRtake_raw : ∀ t (ht : t < r),
                (stackSort R)[t]'(by rw [(zz03 R).length_eq, hRlen]; omega) = k - 1 + t := by
              -- First show every y ∈ stackSort R with y < m appears strictly BEFORE every z ∈ stackSort R with z > y!
              have hno_inv : ∀ i1 i2 (h12 : i1 < i2) (h2 : i2 < (stackSort R).length),
                  (stackSort R)[i2] < m → (stackSort R)[i1] < (stackSort R)[i2] := by
                intro i1 i2 h12 h2 hltm
                by_contra hge
                have hne : (stackSort R)[i1]'(by omega) ≠ (stackSort R)[i2] := by
                  intro heq
                  have hndRs : (stackSort R).Nodup := (zz03 R).nodup_iff.mpr hndR
                  have := (List.Nodup.getElem_inj_iff hndRs).mp heq
                  omega
                have hgt : (stackSort R)[i2] < (stackSort R)[i1]'(by omega) := by omega
                have hm_sL : m ∈ stackSort L := (zz03 L).mem_iff.mpr hmL
                obtain ⟨im, him, hmeq⟩ := List.getElem_of_mem hm_sL
                refine hLRgood im ((stackSort L).length + i1) ((stackSort L).length + i2)
                  (by omega) (by omega) (by simp; omega) ?_
                simp only [List.getElem_append_left him,
                  List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hmeq]
                exact ⟨hltm, hgt⟩
              -- Now by induction on t < r, show (stackSort R)[t] = k - 1 + t!
              have hmem_sR : ∀ s < r, k - 1 + s ∈ stackSort R := by
                intro s hs
                rw [(zz03 R).mem_iff]
                have hmemLR : k - 1 + s ∈ L ++ R := hLRperm.mem_iff.mpr (List.mem_range.mpr (by omega))
                refine (List.mem_append.mp hmemLR).resolve_left fun hL => ?_
                rcases hm_uniq _ hL with h1 | h2 <;> omega
              intro t ht
              induction t using Nat.strong_induction_on with
              | h t iht =>
                have hlenR : (stackSort R).length = n - k := by
                  rw [(zz03 R).length_eq, hRlen]
                have hlt_len : t < (stackSort R).length := by omega
                -- Show (stackSort R)[t] ≥ k - 1 + t
                have hge_t : k - 1 + t ≤ (stackSort R)[t] := by
                  have hval := hRvals _ ((zz03 R).mem_iff.mp (List.getElem_mem hlt_len))
                  by_contra hlt_val
                  have hs_lt : (stackSort R)[t] - (k - 1) < t := by omega
                  have heq_prev := iht ((stackSort R)[t] - (k - 1)) hs_lt (by omega)
                  have hndRs : (stackSort R).Nodup := (zz03 R).nodup_iff.mpr hndR
                  have heq_val : (stackSort R)[(stackSort R)[t] - (k - 1)]'(by omega) = (stackSort R)[t] := by
                    rw [heq_prev]; omega
                  have := (List.Nodup.getElem_inj_iff hndRs).mp heq_val
                  omega
                -- Show (stackSort R)[t] ≤ k - 1 + t
                have hle_t : (stackSort R)[t] ≤ k - 1 + t := by
                  obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem (hmem_sR t ht)
                  by_cases h1 : idx < t
                  · have := iht idx h1 (by omega); omega
                  · by_cases h2 : idx = t
                    · subst h2; exact le_of_eq hidx_eq
                    · have hlt_i : t < idx := by omega
                      have := hno_inv t idx hlt_i hidx (by omega)
                      omega
                omega
            -- Now unembed L and R!
            let L' := L.map (unembL k r)
            let R' := R.map (unembR k r)
            have hLmap : L'.map (embL k r) = L := by
              simp only [L', List.map_map]
              exact zz0o fun y hy => embL_unembL hk1 (by simpa [hm_eq] using hm_uniq y hy)
            have hRmap : R'.map (embR k r) = R := by
              simp only [R', List.map_map]
              exact zz0o fun y hy => embR_unembR hk1 (hRvals y hy)
            have hunL_mono : ∀ a ∈ L, ∀ b ∈ L, a < b → unembL k r a < unembL k r b := by
              intro a ha b hb hab
              have ha' := hm_uniq a ha; have hb' := hm_uniq b hb
              simp only [unembL]; split_ifs <;> omega
            have hunR_mono : ∀ a ∈ R, ∀ b ∈ R, a < b → unembR k r a < unembR k r b := by
              intro a ha b hb hab
              have ha' := hRvals a ha; have hb' := hRvals b hb
              simp only [unembR]; split_ifs <;> omega
            have hL'P : L' ∈ PermL (p + (j + 1)) := by
              rw [mem_PermL_iff_perm]
              have hndL' : L'.Nodup := by
                rw [List.nodup_map_iff_inj_on hndL]
                intro a ha b hb hab
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact ne_of_lt (hunL_mono a ha b hb hlt) hab
                · exact ne_of_gt (hunL_mono b hb a ha hgt) hab
              refine (List.perm_ext_iff_of_nodup hndL' List.nodup_range).mpr fun x => ?_
              simp only [L', List.mem_map, List.mem_range]
              constructor
              · rintro ⟨y, hy, rfl⟩
                have := hm_uniq y hy; simp only [unembL]; split_ifs <;> omega
              · intro hx
                by_cases hx1 : x < k - 1
                · exact ⟨x, hsmallL x hx1, by simp [unembL, show x ≠ k - 1 + r by omega]⟩
                · exact ⟨m, hmL, by simp [unembL, hm_eq]; omega⟩
            have hR'P : R' ∈ PermL (r + (q' - 1 - j - r)) := by
              rw [mem_PermL_iff_perm]
              have hndR' : R'.Nodup := by
                rw [List.nodup_map_iff_inj_on hndR]
                intro a ha b hb hab
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact ne_of_lt (hunR_mono a ha b hb hlt) hab
                · exact ne_of_gt (hunR_mono b hb a ha hgt) hab
              refine (List.perm_ext_iff_of_nodup hndR' List.nodup_range).mpr fun x => ?_
              simp only [R', List.mem_map, List.mem_range]
              constructor
              · rintro ⟨y, hy, rfl⟩
                have hylt := hRlt y hy; have hyv := hRvals y hy
                simp only [unembR]; split_ifs <;> omega
              · intro hx
                have hy_mem : embR k r x ∈ L ++ R := hLRperm.mem_iff.mpr (List.mem_range.mpr (by
                  simp only [embR]; split_ifs <;> omega))
                have hyR : embR k r x ∈ R := (List.mem_append.mp hy_mem).resolve_left fun hL => by
                  rcases hm_uniq _ hL with h1 | h2
                  · simp only [embR] at h1; split_ifs at h1 <;> omega
                  · simp only [embR] at h2; split_ifs at h2 <;> omega
                exact ⟨embR k r x, hyR, unembR_embR hk1⟩
            have hL's : stackSort L' = (stackSort L).map (unembL k r) := stackSort_map hunL_mono
            have hR's : stackSort R' = (stackSort R).map (unembR k r) := stackSort_map hunR_mono
            have hL'take : (stackSort L').take p = List.range p := by
              rw [hL's, ← List.map_take, hLtake]
              apply List.ext_getElem
              · simp
              · intro i hi1 hi2
                simp only [List.length_range] at hi2
                simp only [List.getElem_map, List.getElem_range, unembL]
                rw [if_neg (by omega)]
            have hR'take : (stackSort R').take r = List.range r := by
              rw [hR's, ← List.map_take]
              apply List.ext_getElem
              · simp [(zz03 R).length_eq, hRlen]; omega
              · intro t ht1 ht2
                simp only [List.length_range] at ht2
                simp only [List.getElem_map, List.getElem_take, List.getElem_range,
                  hRtake_raw t ht2, unembR]
                rw [if_pos (by omega)]; omega
            have hL'good : Good231_321 (stackSort L') := by
              rw [hL's]
              exact (good231_321_map fun a ha b hb hab =>
                hunL_mono a ((zz03 L).mem_iff.mp ha)
                  b ((zz03 L).mem_iff.mp hb) hab).mpr hLgood
            have hR'good : Good231_321 (stackSort R') := by
              rw [hR's]
              exact (good231_321_map fun a ha b hb hab =>
                hunR_mono a ((zz03 R).mem_iff.mp ha)
                  b ((zz03 R).mem_iff.mp hb) hab).mpr hRgood
            rw [mem_image]
            refine ⟨⟨j, ⟨L', ⟨r, R'⟩⟩⟩, ?_, by simp only [f2, ← hk_eq, hLmap, hRmap]⟩
            simp only [S2, mem_sigma, mem_range, mem_setB]
            exact ⟨hj_lt, ⟨hL'P, hL'take, hL'good⟩, hr_lt, ⟨hR'P, hR'take, hR'good⟩⟩
        · rintro (hw1 | hw2)
          · rw [mem_image] at hw1; obtain ⟨x, hx, rfl⟩ := hw1; exact hf1_mem x hx
          · rw [mem_image] at hw2; obtain ⟨x, hx, rfl⟩ := hw2; exact hf2_mem x hx
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hf1_inj, Finset.card_image_of_injOn hf2_inj]

theorem b_eq_fSeq (n : ℕ) : OMA.S_oeis_a165543.b n = fSeq n := by
  rw [b_eq_card_setB, card_setB_eq_hRec, hRec_zero_left_eq_fSeq]

/-! ### Section 3A: Pattern avoidance (`321`, `3241`, `4321`), abstract ballot tree, `⊕`-decomposition, and `|I_m(321)| = cat (m - 1)` -/

/-- `w` avoids `321` (`[2, 1, 0]`). -/
def Avoids321 (w : List ℕ) : Prop :=
  ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < w.length),
    ¬(w[k] < w[j]'(by omega) ∧ w[j]'(by omega) < w[i]'(by omega))

/-- `w` avoids `3241` (`[2, 1, 3, 0]`). -/
def Avoids3241 (w : List ℕ) : Prop :=
  ∀ i j k l (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < w.length),
    ¬(w[l] < w[j]'(by omega) ∧ w[j]'(by omega) < w[i]'(by omega) ∧ w[i]'(by omega) < w[k]'(by omega))

/-- `w` avoids `4321` (`[3, 2, 1, 0]`). -/
def Avoids4321 (w : List ℕ) : Prop :=
  ∀ i j k l (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < w.length),
    ¬(w[l] < w[k]'(by omega) ∧ w[k]'(by omega) < w[j]'(by omega) ∧ w[j]'(by omega) < w[i]'(by omega))

lemma avoids3241_iff {w : List ℕ} : Avoids3241 w ↔ Avoids w [2, 1, 3, 0] := by
  constructor
  · intro h u hsub hlen hiso
    have hlen4 : u.length = 4 := by simpa using hlen
    rw [zz0c] at hsub
    obtain ⟨f, hf, hval⟩ := hsub
    have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (by simp [Fin.lt_def])
    have h12 : f ⟨1, by omega⟩ < f ⟨2, by omega⟩ := hf (by simp [Fin.lt_def])
    have h23 : f ⟨2, by omega⟩ < f ⟨3, by omega⟩ := hf (by simp [Fin.lt_def])
    have hlt31 : u.getD 3 0 < u.getD 1 0 := (hiso 3 1 (by simp) (by simp)).mpr (by decide)
    have hlt10 : u.getD 1 0 < u.getD 0 0 := (hiso 1 0 (by simp) (by simp)).mpr (by decide)
    have hlt02 : u.getD 0 0 < u.getD 2 0 := (hiso 0 2 (by simp) (by simp)).mpr (by decide)
    have hu0 : u.getD 0 0 = w[(f ⟨0, by omega⟩).1] := by
      rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨0, by omega⟩]
    have hu1 : u.getD 1 0 = w[(f ⟨1, by omega⟩).1] := by
      rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨1, by omega⟩]
    have hu2 : u.getD 2 0 = w[(f ⟨2, by omega⟩).1] := by
      rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨2, by omega⟩]
    have hu3 : u.getD 3 0 = w[(f ⟨3, by omega⟩).1] := by
      rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨3, by omega⟩]
    rw [hu1, hu3] at hlt31; rw [hu0, hu1] at hlt10; rw [hu0, hu2] at hlt02
    exact h _ _ _ _ h01 h12 h23 (f ⟨3, by omega⟩).2 ⟨hlt31, hlt10, hlt02⟩
  · intro h i j k l hij hjk hkl hl ⟨hlj, hji, hik⟩
    refine h _ (sublist_quad hij hjk hkl hl) rfl fun a b ha hb => ?_
    simp only [List.length_cons, List.length_nil] at ha hb
    interval_cases a <;> interval_cases b <;> simp_all <;> omega

lemma avoids4321_iff {w : List ℕ} : Avoids4321 w ↔ Avoids w [3, 2, 1, 0] := by
  constructor
  · intro h u hsub hlen hiso
    have hlen4 : u.length = 4 := by simpa using hlen
    rw [zz0c] at hsub
    obtain ⟨f, hf, hval⟩ := hsub
    have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (by simp [Fin.lt_def])
    have h12 : f ⟨1, by omega⟩ < f ⟨2, by omega⟩ := hf (by simp [Fin.lt_def])
    have h23 : f ⟨2, by omega⟩ < f ⟨3, by omega⟩ := hf (by simp [Fin.lt_def])
    have hlt32 : u.getD 3 0 < u.getD 2 0 := (hiso 3 2 (by simp) (by simp)).mpr (by decide)
    have hlt21 : u.getD 2 0 < u.getD 1 0 := (hiso 2 1 (by simp) (by simp)).mpr (by decide)
    have hlt10 : u.getD 1 0 < u.getD 0 0 := (hiso 1 0 (by simp) (by simp)).mpr (by decide)
    have hu0 : u.getD 0 0 = w[(f ⟨0, by omega⟩).1] := by
      rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨0, by omega⟩]
    have hu1 : u.getD 1 0 = w[(f ⟨1, by omega⟩).1] := by
      rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨1, by omega⟩]
    have hu2 : u.getD 2 0 = w[(f ⟨2, by omega⟩).1] := by
      rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨2, by omega⟩]
    have hu3 : u.getD 3 0 = w[(f ⟨3, by omega⟩).1] := by
      rw [List.getD_eq_getElem _ _ (by omega), ← hval ⟨3, by omega⟩]
    rw [hu2, hu3] at hlt32; rw [hu1, hu2] at hlt21; rw [hu0, hu1] at hlt10
    exact h _ _ _ _ h01 h12 h23 (f ⟨3, by omega⟩).2 ⟨hlt32, hlt21, hlt10⟩
  · intro h i j k l hij hjk hkl hl ⟨hlk, hkj, hji⟩
    refine h _ (sublist_quad hij hjk hkl hl) rfl fun a b ha hb => ?_
    simp only [List.length_cons, List.length_nil] at ha hb
    interval_cases a <;> interval_cases b <;> simp_all <;> omega

lemma strictMono_iff_on {w : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, x < y → f x < f y) :
    ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y := by
  intro x hx y hy
  constructor
  · intro h
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
    · exact lt_irrefl _ h
    · exact lt_asymm h (hf y hy x hx hgt)
  · exact hf x hx y hy

lemma avoids321_map {w : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, x < y → f x < f y) :
    Avoids321 (w.map f) ↔ Avoids321 w := by
  have hiff := strictMono_iff_on hf
  constructor
  · intro h i j k hij hjk hk ⟨h1, h2⟩
    refine h i j k hij hjk (by simpa using hk) ?_
    simp only [List.getElem_map]
    exact ⟨(hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h1,
      (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h2⟩
  · intro h i j k hij hjk hk ⟨h1, h2⟩
    have hk' : k < w.length := by simpa using hk
    simp only [List.getElem_map] at h1 h2
    exact h i j k hij hjk hk'
      ⟨(hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h1,
       (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h2⟩

lemma avoids3241_map {w : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, x < y → f x < f y) :
    Avoids3241 (w.map f) ↔ Avoids3241 w := by
  have hiff := strictMono_iff_on hf
  constructor
  · intro h i j k l hij hjk hkl hl ⟨h1, h2, h3⟩
    refine h i j k l hij hjk hkl (by simpa using hl) ?_
    simp only [List.getElem_map]
    exact ⟨(hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h1,
      (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h2,
      (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h3⟩
  · intro h i j k l hij hjk hkl hl ⟨h1, h2, h3⟩
    have hl' : l < w.length := by simpa using hl
    simp only [List.getElem_map] at h1 h2 h3
    exact h i j k l hij hjk hkl hl'
      ⟨(hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h1,
       (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h2,
       (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h3⟩

lemma avoids4321_map {w : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, x < y → f x < f y) :
    Avoids4321 (w.map f) ↔ Avoids4321 w := by
  have hiff := strictMono_iff_on hf
  constructor
  · intro h i j k l hij hjk hkl hl ⟨h1, h2, h3⟩
    refine h i j k l hij hjk hkl (by simpa using hl) ?_
    simp only [List.getElem_map]
    exact ⟨(hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h1,
      (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h2,
      (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h3⟩
  · intro h i j k l hij hjk hkl hl ⟨h1, h2, h3⟩
    have hl' : l < w.length := by simpa using hl
    simp only [List.getElem_map] at h1 h2 h3
    exact h i j k l hij hjk hkl hl'
      ⟨(hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h1,
       (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h2,
       (hiff _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h3⟩

lemma avoids321_dsum {u v : List ℕ} (huv : ∀ x ∈ u, ∀ y ∈ v, x < y) :
    Avoids321 (u ++ v) ↔ Avoids321 u ∧ Avoids321 v := by
  constructor
  · intro h
    refine ⟨fun i j k hij hjk hk ⟨h1, h2⟩ => ?_, fun i j k hij hjk hk ⟨h1, h2⟩ => ?_⟩
    · refine h i j k hij hjk (by simp; omega) ?_
      simpa [List.getElem_append_left (by omega : i < u.length),
        List.getElem_append_left (by omega : j < u.length),
        List.getElem_append_left hk] using And.intro h1 h2
    · refine h (u.length + i) (u.length + j) (u.length + k) (by omega) (by omega) (by simp; omega) ?_
      simpa [List.getElem_append_right (Nat.le_add_right u.length _)] using And.intro h1 h2
  · rintro ⟨hu, hv⟩ i j k hij hjk hk ⟨h1, h2⟩
    by_cases hku : k < u.length
    · simp only [List.getElem_append_left (by omega : i < u.length),
        List.getElem_append_left (by omega : j < u.length),
        List.getElem_append_left hku] at h1 h2
      exact hu i j k hij hjk hku ⟨h1, h2⟩
    · by_cases hiu : i < u.length
      · have hlt_ik : (u ++ v)[i]'(by omega) < (u ++ v)[k] := by
          rw [List.getElem_append_left hiu, List.getElem_append_right (by omega)]
          exact huv _ (List.getElem_mem _) _ (List.getElem_mem _)
        omega
      · simp only [List.getElem_append_right (by omega : u.length ≤ i),
          List.getElem_append_right (by omega : u.length ≤ j),
          List.getElem_append_right (by omega : u.length ≤ k)] at h1 h2
        exact hv (i - u.length) (j - u.length) (k - u.length) (by omega) (by omega)
          (by simp only [List.length_append] at hk; omega) ⟨h1, h2⟩

lemma avoids3241_dsum {u v : List ℕ} (huv : ∀ x ∈ u, ∀ y ∈ v, x < y) :
    Avoids3241 (u ++ v) ↔ Avoids3241 u ∧ Avoids3241 v := by
  constructor
  · intro h
    refine ⟨fun i j k l hij hjk hkl hl ⟨h1, h2, h3⟩ => ?_,
      fun i j k l hij hjk hkl hl ⟨h1, h2, h3⟩ => ?_⟩
    · refine h i j k l hij hjk hkl (by simp; omega) ?_
      simpa [List.getElem_append_left (by omega : i < u.length),
        List.getElem_append_left (by omega : j < u.length),
        List.getElem_append_left (by omega : k < u.length),
        List.getElem_append_left hl] using And.intro h1 (And.intro h2 h3)
    · refine h (u.length + i) (u.length + j) (u.length + k) (u.length + l)
        (by omega) (by omega) (by omega) (by simp; omega) ?_
      simpa [List.getElem_append_right (Nat.le_add_right u.length _)] using And.intro h1 (And.intro h2 h3)
  · rintro ⟨hu, hv⟩ i j k l hij hjk hkl hl ⟨h1, h2, h3⟩
    by_cases hlu : l < u.length
    · simp only [List.getElem_append_left (by omega : i < u.length),
        List.getElem_append_left (by omega : j < u.length),
        List.getElem_append_left (by omega : k < u.length),
        List.getElem_append_left hlu] at h1 h2 h3
      exact hu i j k l hij hjk hkl hlu ⟨h1, h2, h3⟩
    · by_cases hiu : i < u.length
      · have hlt_il : (u ++ v)[i]'(by omega) < (u ++ v)[l] := by
          rw [List.getElem_append_left hiu, List.getElem_append_right (by omega)]
          exact huv _ (List.getElem_mem _) _ (List.getElem_mem _)
        omega
      · simp only [List.getElem_append_right (by omega : u.length ≤ i),
          List.getElem_append_right (by omega : u.length ≤ j),
          List.getElem_append_right (by omega : u.length ≤ k),
          List.getElem_append_right (by omega : u.length ≤ l)] at h1 h2 h3
        exact hv (i - u.length) (j - u.length) (k - u.length) (l - u.length)
          (by omega) (by omega) (by omega) (by simp only [List.length_append] at hl; omega) ⟨h1, h2, h3⟩

lemma avoids4321_dsum {u v : List ℕ} (huv : ∀ x ∈ u, ∀ y ∈ v, x < y) :
    Avoids4321 (u ++ v) ↔ Avoids4321 u ∧ Avoids4321 v := by
  constructor
  · intro h
    refine ⟨fun i j k l hij hjk hkl hl ⟨h1, h2, h3⟩ => ?_,
      fun i j k l hij hjk hkl hl ⟨h1, h2, h3⟩ => ?_⟩
    · refine h i j k l hij hjk hkl (by simp; omega) ?_
      simpa [List.getElem_append_left (by omega : i < u.length),
        List.getElem_append_left (by omega : j < u.length),
        List.getElem_append_left (by omega : k < u.length),
        List.getElem_append_left hl] using And.intro h1 (And.intro h2 h3)
    · refine h (u.length + i) (u.length + j) (u.length + k) (u.length + l)
        (by omega) (by omega) (by omega) (by simp; omega) ?_
      simpa [List.getElem_append_right (Nat.le_add_right u.length _)] using And.intro h1 (And.intro h2 h3)
  · rintro ⟨hu, hv⟩ i j k l hij hjk hkl hl ⟨h1, h2, h3⟩
    by_cases hlu : l < u.length
    · simp only [List.getElem_append_left (by omega : i < u.length),
        List.getElem_append_left (by omega : j < u.length),
        List.getElem_append_left (by omega : k < u.length),
        List.getElem_append_left hlu] at h1 h2 h3
      exact hu i j k l hij hjk hkl hlu ⟨h1, h2, h3⟩
    · by_cases hiu : i < u.length
      · have hlt_il : (u ++ v)[i]'(by omega) < (u ++ v)[l] := by
          rw [List.getElem_append_left hiu, List.getElem_append_right (by omega)]
          exact huv _ (List.getElem_mem _) _ (List.getElem_mem _)
        omega
      · simp only [List.getElem_append_right (by omega : u.length ≤ i),
          List.getElem_append_right (by omega : u.length ≤ j),
          List.getElem_append_right (by omega : u.length ≤ k),
          List.getElem_append_right (by omega : u.length ≤ l)] at h1 h2 h3
        exact hv (i - u.length) (j - u.length) (k - u.length) (l - u.length)
          (by omega) (by omega) (by omega) (by simp only [List.length_append] at hl; omega) ⟨h1, h2, h3⟩

/-! #### Abstract Ballot Generating-Tree Counting Lemma -/

lemma card_ballot_tree {α : Type*} [DecidableEq α]
    (Level : ℕ → Finset α) (par : α → α) (lbl : α → ℕ)
    (hpar_mem : ∀ k, ∀ u ∈ Level (k + 1), par u ∈ Level k)
    (hfib : ∀ k, ∀ w ∈ Level k,
      (∀ u ∈ Level (k + 1), par u = w → 2 ≤ lbl u ∧ lbl u < lbl w + 2) ∧
      (∀ j < lbl w, ∃! u, u ∈ Level (k + 1) ∧ par u = w ∧ lbl u = j + 2)) :
    ∀ d k, ∀ w ∈ Level k,
      ((Level (k + d)).filter (fun u => par^[d] u = w)).card = balT d (lbl w) := by
  intro d
  induction d with
  | zero =>
    intro k w hw
    rw [Nat.add_zero, balT_zero]
    have hset : (Level k).filter (fun u => par^[0] u = w) = {w} := by
      ext u
      rw [Finset.mem_filter, Finset.mem_singleton, Function.iterate_zero, id_eq]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
    rw [hset, card_singleton]
  | succ d ih =>
    intro k w hw
    rw [balT]
    -- Partition {u ∈ Level (k + d + 1) | par^[d+1] u = w} by v = par^[d] u ∈ Level (k + 1) with par v = w!
    have hkids_card : ∀ v ∈ (Level (k + 1)).filter (fun v => par v = w),
        ((Level (k + 1 + d)).filter (fun u => par^[d] u = v)).card = balT d (lbl v) := by
      intro v hv
      rw [mem_filter] at hv
      exact ih (k + 1) v hv.1
    have hpar_iter_mem : ∀ m, ∀ u ∈ Level (k + 1 + m), par^[m] u ∈ Level (k + 1) := by
      intro m
      induction m with
      | zero => intro u hu; simpa using hu
      | succ m ihm =>
        intro u hu
        rw [Function.iterate_succ_apply]
        have hu' : u ∈ Level (k + 1 + m + 1) := by simpa [Nat.add_assoc] using hu
        exact ihm (par u) (hpar_mem _ u hu')
    have heq_set : (Level (k + (d + 1))).filter (fun u => par^[d + 1] u = w) =
        ((Level (k + 1)).filter (fun v => par v = w)).biUnion
          (fun v => (Level (k + 1 + d)).filter (fun u => par^[d] u = v)) := by
      have hk_eq : k + (d + 1) = k + 1 + d := by omega
      rw [hk_eq]
      ext u
      simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨hu, hp⟩
        refine ⟨par^[d] u, ⟨hpar_iter_mem d u hu, ?_⟩, hu, rfl⟩
        simpa [Function.iterate_succ_apply'] using hp
      · rintro ⟨v, ⟨_, hpv⟩, hu, rfl⟩
        exact ⟨hu, by simpa [Function.iterate_succ_apply'] using hpv⟩
    rw [heq_set, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hkids_card]
      -- Now match ∑ v ∈ kids(w), balT d (lbl v) = ∑ j ∈ range (lbl w), balT d (j + 2)!
      obtain ⟨hbound, hex⟩ := hfib k w hw
      symm
      refine Finset.sum_bij (fun j hj => (hex j (mem_range.mp hj)).choose) ?_ ?_ ?_ ?_
      · intro j hj
        have hc := (hex j (mem_range.mp hj)).choose_spec.1
        exact mem_filter.mpr ⟨hc.1, hc.2.1⟩
      · intro j1 hj1 j2 hj2 heq
        have hc1 := (hex j1 (mem_range.mp hj1)).choose_spec.1.2.2
        have hc2 := (hex j2 (mem_range.mp hj2)).choose_spec.1.2.2
        rw [heq] at hc1
        omega
      · intro v hv
        rw [mem_filter] at hv
        obtain ⟨hlo, hhi⟩ := hbound v hv.1 hv.2
        refine ⟨lbl v - 2, mem_range.mpr (by omega), ?_⟩
        exact ((hex (lbl v - 2) (by omega)).choose_spec.2 v ⟨hv.1, hv.2, by omega⟩).symm
      · intro j hj
        have hc := (hex j (mem_range.mp hj)).choose_spec.1.2.2
        rw [hc]
    · intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [mem_filter] at hu1 hu2
      exact hne (hu1.2.symm.trans hu2.2)

lemma card_ballot_tree_total {α : Type*} [DecidableEq α]
    (Level : ℕ → Finset α) (par : α → α) (lbl : α → ℕ)
    (hpar_mem : ∀ k, ∀ u ∈ Level (k + 1), par u ∈ Level k)
    (hfib : ∀ k, ∀ w ∈ Level k,
      (∀ u ∈ Level (k + 1), par u = w → 2 ≤ lbl u ∧ lbl u < lbl w + 2) ∧
      (∀ j < lbl w, ∃! u, u ∈ Level (k + 1) ∧ par u = w ∧ lbl u = j + 2))
    (d : ℕ) :
    (Level d).card = ∑ w ∈ Level 0, balT d (lbl w) := by
  have hpar_iter_mem : ∀ m, ∀ u ∈ Level m, par^[m] u ∈ Level 0 := by
    intro m
    induction m with
    | zero => intro u hu; simpa using hu
    | succ m ihm =>
      intro u hu
      rw [Function.iterate_succ_apply]
      exact ihm (par u) (hpar_mem m u hu)
  have hpart : Level d = (Level 0).biUnion (fun w => (Level d).filter (fun u => par^[d] u = w)) := by
    ext u
    simp only [mem_biUnion, mem_filter]
    constructor
    · intro hu; exact ⟨par^[d] u, hpar_iter_mem d u hu, hu, rfl⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simpa using card_ballot_tree Level par lbl hpar_mem hfib d 0 w hw
  · intro w1 _ w2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [mem_filter] at hu1 hu2
    exact hne (hu1.2.symm.trans hu2.2)

lemma balT_two_eq_cat_succ (k : ℕ) : balT k 2 = cat (k + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [balT_eq_coeff_Cps_pow]
  conv_rhs => rw [← coeff_Cps, Cps_eq]
  rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
    mul_assoc, PowerSeries.coeff_succ_X_mul, sq]

/-! #### General `⊕`-decomposition lemma -/

/-- `w` is `⊕`-indecomposable: nonempty and no proper nonempty prefix maps into `0..k-1`. -/
def IsSumIndec (w : List ℕ) : Prop :=
  0 < w.length ∧ ∀ k, 0 < k → ∀ hk : k < w.length, ∃ i, ∃ hi : i < k, k ≤ w[i]'(by omega)

open Classical in
lemma card_dsum_decomp (P : List ℕ → Prop)
    (hmap : ∀ w (f : ℕ → ℕ), (∀ x ∈ w, ∀ y ∈ w, x < y → f x < f y) → (P (w.map f) ↔ P w))
    (hdsum : ∀ u v, (∀ x ∈ u, ∀ y ∈ v, x < y) → (P (u ++ v) ↔ P u ∧ P v))
    (n : ℕ) :
    ((PermL (n + 1)).filter P).card =
      ∑ k ∈ range (n + 1),
        (((PermL (k + 1)).filter P).filter IsSumIndec).card * ((PermL (n - k)).filter P).card := by
  classical
  let S (m : ℕ) := (PermL m).filter P
  let Si (m : ℕ) := (S m).filter IsSumIndec
  let Dom := (range (n + 1)).sigma fun k => Si (k + 1) ×ˢ S (n - k)
  have hcardDom : Dom.card = ∑ k ∈ range (n + 1), (Si (k + 1)).card * (S (n - k)).card := by
    simp only [Dom, Finset.card_sigma, Finset.card_product]
  rw [← hcardDom]
  symm
  refine Finset.card_bij (fun x _ => x.2.1 ++ x.2.2.map (· + (x.1 + 1))) ?_ ?_ ?_
  · rintro ⟨k, ⟨u, v⟩⟩ hx
    simp only [Dom, mem_sigma, mem_range, mem_product, Si, S, mem_filter] at hx
    obtain ⟨hk, ⟨⟨huP, huP_prop⟩, _⟩, ⟨hvP, hvP_prop⟩⟩ := hx
    have huv : ∀ a ∈ u, ∀ b ∈ v.map (· + (k + 1)), a < b := by
      intro a ha b hb
      rw [List.mem_map] at hb; obtain ⟨c, _, rfl⟩ := hb
      have := (zz02 huP).mp ha; omega
    have hperm : (u ++ v.map (· + (k + 1))).Perm (List.range (n + 1)) := by
      have h1 : (u ++ v.map (· + (k + 1))).Perm
          (List.range (k + 1) ++ (List.range (n - k)).map (· + (k + 1))) :=
        (mem_PermL_iff_perm.mp huP).append ((mem_PermL_iff_perm.mp hvP).map _)
      refine h1.trans ?_
      have hn : n + 1 = (k + 1) + (n - k) := by omega
      conv_rhs => rw [hn, List.range_add]
      have hmc : (List.range (n - k)).map (· + (k + 1)) = (List.range (n - k)).map ((k + 1) + ·) :=
        List.map_congr_left fun a _ => by omega
      rw [hmc]
    have hvP' : P (v.map (· + (k + 1))) :=
      (hmap v (· + (k + 1)) fun a _ b _ hab => by omega).mpr hvP_prop
    exact mem_filter.mpr ⟨mem_PermL_iff_perm.mpr hperm, (hdsum u _ huv).mpr ⟨huP_prop, hvP'⟩⟩
  · rintro ⟨k1, ⟨u1, v1⟩⟩ hx1 ⟨k2, ⟨u2, v2⟩⟩ hx2 heq
    simp only [Dom, mem_sigma, mem_range, mem_product, Si, S, mem_filter] at hx1 hx2
    obtain ⟨hk1, ⟨⟨hu1P, _⟩, hu1I⟩, _⟩ := hx1
    obtain ⟨hk2, ⟨⟨hu2P, _⟩, hu2I⟩, _⟩ := hx2
    have hlen1 : u1.length = k1 + 1 := zz04 hu1P
    have hlen2 : u2.length = k2 + 1 := zz04 hu2P
    have hkeq : k1 = k2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨i, hi, hge⟩ := hu2I.2 (k1 + 1) (by omega) (by omega)
        have hget : (u1 ++ v1.map (· + (k1 + 1)))[i]'(by simp [hlen1]; omega) =
            (u2 ++ v2.map (· + (k2 + 1)))[i]'(by simp [hlen2]; omega) := by
          refine Option.some.inj ?_
          rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, heq]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hget
        have hlt1 : u1[i]'(by omega) < k1 + 1 := (zz02 hu1P).mp (List.getElem_mem _)
        omega
      · obtain ⟨i, hi, hge⟩ := hu1I.2 (k2 + 1) (by omega) (by omega)
        have hget : (u1 ++ v1.map (· + (k1 + 1)))[i]'(by simp [hlen1]; omega) =
            (u2 ++ v2.map (· + (k2 + 1)))[i]'(by simp [hlen2]; omega) := by
          refine Option.some.inj ?_
          rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, heq]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hget
        have hlt2 : u2[i]'(by omega) < k2 + 1 := (zz02 hu2P).mp (List.getElem_mem _)
        omega
    subst hkeq
    have hu_eq : u1 = u2 := List.append_inj_left heq (by rw [hlen1, hlen2])
    subst hu_eq
    have hv_eq : v1.map (· + (k1 + 1)) = v2.map (· + (k1 + 1)) := List.append_inj_right heq rfl
    have hv_eq' : v1 = v2 := List.map_injective_iff.mpr (fun a b hab => by omega) hv_eq
    subst hv_eq'; rfl
  · intro w hw
    rw [mem_filter] at hw
    obtain ⟨hwP, hwP_prop⟩ := hw
    have hwlen : w.length = n + 1 := zz04 hwP
    -- Pick the smallest m ∈ {1, ..., n + 1} such that ∀ i < m, w[i] < m!
    have hex : ∃ m, 0 < m ∧ m ≤ n + 1 ∧ ∀ i (hi : i < w.length), i < m → w[i] < m :=
      ⟨n + 1, by omega, le_refl _, fun i hi _ => (zz02 hwP).mp (List.getElem_mem hi)⟩
    let m := Nat.find hex
    have hm_spec : 0 < m ∧ m ≤ n + 1 ∧ ∀ i (hi : i < w.length), i < m → w[i] < m := Nat.find_spec hex
    have hm_min : ∀ t, 0 < t → ∀ ht2 : t < m, ∃ i, ∃ hi : i < t, t ≤ w[i]'(by omega) := by
      intro t ht1 ht2
      by_contra hall
      push Not at hall
      refine Nat.find_min hex ht2 ⟨ht1, by omega, fun i hi hit => ?_⟩
      exact hall i hit
    let k := m - 1
    have hm_eq : m = k + 1 := by omega
    let u := w.take m
    let v_raw := w.drop m
    have huv_eq : u ++ v_raw = w := List.take_append_drop m w
    have hulen : u.length = m := by simp [u, hwlen]; exact hm_spec.2.1
    have hvlen : v_raw.length = n + 1 - m := by simp [v_raw, hwlen]
    have hnd : w.Nodup := PermL_nodup hwP
    have hu_nd : u.Nodup := (List.nodup_append.mp (huv_eq ▸ hnd)).1
    have hv_nd : v_raw.Nodup := (List.nodup_append.mp (huv_eq ▸ hnd)).2.1
    have hu_lt : ∀ x ∈ u, x < m := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      exact hm_spec.2.2 i (by omega) (by omega)
    have huP : u ∈ PermL (k + 1) := by
      rw [mem_PermL_iff_perm, ← hm_eq]
      have hsub : u.toFinset ⊆ range m := by
        intro x hx; rw [List.mem_toFinset] at hx; rw [mem_range]; exact hu_lt x hx
      have hcard : u.toFinset.card = (range m).card := by
        rw [List.toFinset_card_of_nodup hu_nd, Finset.card_range, hulen]
      have heq_fs := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      refine (List.perm_ext_iff_of_nodup hu_nd List.nodup_range).mpr fun x => ?_
      rw [← List.mem_toFinset, heq_fs, mem_range, List.mem_range]
    have hv_ge : ∀ y ∈ v_raw, m ≤ y := by
      intro y hy
      by_contra hlt
      have hyu : y ∈ u := (zz02 huP).mpr (by omega)
      exact (List.nodup_append.mp (huv_eq ▸ hnd)).2.2 y hyu y hy rfl
    have huv : ∀ x ∈ u, ∀ y ∈ v_raw, x < y := fun x hx y hy =>
      lt_of_lt_of_le (hu_lt x hx) (hv_ge y hy)
    have hPuv : P u ∧ P v_raw := (hdsum u v_raw huv).mp (huv_eq.symm ▸ hwP_prop)
    let v := v_raw.map (· - m)
    have hv_map : v.map (· + m) = v_raw := by
      simp only [v, List.map_map]
      exact zz0o fun y hy => Nat.sub_add_cancel (hv_ge y hy)
    have hvP : v ∈ PermL (n - k) := by
      rw [mem_PermL_iff_perm]
      have hv'_nd : v.Nodup := by
        rw [List.nodup_map_iff_inj_on hv_nd]
        intro a ha b hb hab; have := hv_ge a ha; have := hv_ge b hb; omega
      refine (List.perm_ext_iff_of_nodup hv'_nd List.nodup_range).mpr fun x => ?_
      simp only [v, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hylt : y < n + 1 := (zz02 hwP).mp (huv_eq ▸ List.mem_append_right u hy)
        have hyge : m ≤ y := hv_ge y hy
        omega
      · intro hx
        have hmemw : x + m ∈ w := (zz02 hwP).mpr (by omega)
        rw [← huv_eq, List.mem_append] at hmemw
        rcases hmemw with hmu | hmv
        · have := hu_lt (x + m) hmu; omega
        · exact ⟨x + m, hmv, by omega⟩
    have hvP_prop : P v := by
      have h1 : P (v_raw.map (· - m)) ↔ P v_raw :=
        hmap v_raw (· - m) fun a ha b hb hab => by have := hv_ge a ha; have := hv_ge b hb; omega
      exact h1.mpr hPuv.2
    have huI : IsSumIndec u := by
      refine ⟨by omega, fun t ht1 ht2 => ?_⟩
      obtain ⟨i, hi, hge⟩ := hm_min t ht1 (by omega)
      exact ⟨i, hi, by simpa [u, List.getElem_take] using hge⟩
    refine ⟨⟨k, (u, v)⟩, ?_, ?_⟩
    · simp only [Dom, mem_sigma, mem_range, mem_product, Si, S, mem_filter]
      exact ⟨by omega, ⟨⟨huP, hPuv.1⟩, huI⟩, ⟨hvP, hvP_prop⟩⟩
    · dsimp only
      rw [← hm_eq, hv_map, huv_eq]

/-! #### Exact enumeration of `Av_n(321)` and `I_m(321)` via the ballot tree -/

/-- `set321 n`: permutations of length `n` avoiding `321`. -/
noncomputable def set321 (n : ℕ) : Finset (List ℕ) :=
  letI := Classical.decPred Avoids321
  (PermL n).filter Avoids321

/-- `setI321 n`: `⊕`-indecomposable permutations of length `n` avoiding `321`. -/
noncomputable def setI321 (n : ℕ) : Finset (List ℕ) :=
  letI := Classical.decPred IsSumIndec
  (set321 n).filter IsSumIndec

/-- Delete the last element of a permutation list and standardize. -/
def delLast (w : List ℕ) : List ℕ :=
  match w.getLast? with
  | none => []
  | some v => w.dropLast.map fun x => if v < x then x - 1 else x

/-- Append value `v` at the right end of `w`, shifting entries `≥ v` up by `1`. -/
def appendVal (w : List ℕ) (v : ℕ) : List ℕ :=
  w.map (fun x => if v ≤ x then x + 1 else x) ++ [v]

lemma zz05 (w : List ℕ) (v i : ℕ) (hi : i < w.length) :
    (appendVal w v)[i]'(by simp [appendVal]; omega) = if v ≤ w[i] then w[i] + 1 else w[i] := by
  simp only [appendVal]
  rw [List.getElem_append_left (by simp [hi]), List.getElem_map]

lemma zz0q (w : List ℕ) (v : ℕ) {k : ℕ} (hk : k = w.length) :
    (appendVal w v)[k]'(by simp [appendVal, hk]) = v := by
  subst hk
  simp only [appendVal]
  rw [List.getElem_append_right (by simp : (w.map _).length ≤ w.length)]
  simp

/-- `maxNonLRMax w`: `0` if `w` has no descent/non-LR-max, else `1 + max {w[j] | ∃ i < j, w[i] > w[j]}`. -/
def maxNonLRMaxAux : List ℕ → ℕ → ℕ → ℕ
  | [], _, cur => cur
  | x :: xs, mx, cur =>
    maxNonLRMaxAux xs (max mx (x + 1)) (if x + 1 < mx then max cur (x + 1) else cur)

def maxNonLRMax (w : List ℕ) : ℕ := maxNonLRMaxAux w 0 0

lemma maxNonLRMaxAux_spec (w : List ℕ) (mx cur : ℕ) :
    ∀ v, maxNonLRMaxAux w mx cur ≤ v ↔
      cur ≤ v ∧
      (∀ j (hj : j < w.length), (w[j] + 1 < mx ∨ ∃ i, ∃ hi : i < j, w[j] < w[i]'(by omega)) → w[j] + 1 ≤ v) := by
  induction w generalizing mx cur with
  | nil =>
    intro v; simp [maxNonLRMaxAux]
  | cons x xs ih =>
    intro v
    simp only [maxNonLRMaxAux]
    rw [ih (max mx (x + 1)) (if x + 1 < mx then max cur (x + 1) else cur) v]
    constructor
    · rintro ⟨hcur', hxs⟩
      have hcur : cur ≤ v := by
        split_ifs at hcur' with hlt
        · exact le_trans (le_max_left _ _) hcur'
        · exact hcur'
      refine ⟨hcur, fun j hj hcond => ?_⟩
      cases j with
      | zero =>
        rcases hcond with h1 | ⟨i, hi, _⟩
        · simp only [List.getElem_cons_zero] at h1 ⊢
          rw [if_pos h1] at hcur'
          exact le_trans (le_max_right _ _) hcur'
        · omega
      | succ j' =>
        have hj' : j' < xs.length := by simpa using hj
        refine hxs j' hj' ?_
        rcases hcond with h1 | ⟨i, hi, hlt⟩
        · simp only [List.getElem_cons_succ] at h1; left; omega
        · cases i with
          | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt; left; omega
          | succ i' =>
            simp only [List.getElem_cons_succ] at hlt
            right; exact ⟨i', by omega, hlt⟩
    · rintro ⟨hcur, hall⟩
      have hcur' : (if x + 1 < mx then max cur (x + 1) else cur) ≤ v := by
        split_ifs with hlt
        · exact max_le hcur (hall 0 (by simp) (Or.inl (by simpa using hlt)))
        · exact hcur
      refine ⟨hcur', fun j' hj' hcond => ?_⟩
      have h1 := hall (j' + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h1
      refine h1 ?_
      rcases hcond with hlt | ⟨i', hi', hlt⟩
      · rcases lt_max_iff.mp hlt with h1 | h2
        · exact Or.inl h1
        · right; exact ⟨0, by omega, by simp; omega⟩
      · right; exact ⟨i' + 1, by omega, by simpa using hlt⟩

lemma zz0g (w : List ℕ) (v : ℕ) :
    maxNonLRMax w ≤ v ↔
      ∀ j (hj : j < w.length), (∃ i, ∃ hi : i < j, w[j] < w[i]'(by omega)) → w[j] + 1 ≤ v := by
  have h := maxNonLRMaxAux_spec w 0 0 v
  simp only [Nat.zero_le, true_and, Nat.not_lt_zero, false_or] at h
  exact h

lemma maxNonLRMax_lt_len {n : ℕ} {w : List ℕ} (hw : w ∈ PermL (n + 1)) :
    maxNonLRMax w ≤ n := by
  rw [zz0g]
  intro j hj ⟨i, hi, hlt⟩
  have hlti : w[i]'(by omega) < n + 1 := (zz02 hw).mp (List.getElem_mem _)
  omega

lemma maxNonLRMax_appendVal {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) {v : ℕ}
    (hv_ge : maxNonLRMax w ≤ v) (hv_le : v ≤ n) :
    maxNonLRMax (appendVal w v) = if v = n then maxNonLRMax w else v + 1 := by
  have hwlen : w.length = n := zz04 hw
  have hlen : (appendVal w v).length = n + 1 := by simp [appendVal, hwlen]
  have hge_prev : ∀ j (hj : j < w.length), (∃ i, ∃ hi : i < j, w[j] < w[i]'(by omega)) → w[j] < v := by
    intro j hj h
    have := (zz0g w v).mp hv_ge j hj h
    omega
  split_ifs with hvn
  · apply le_antisymm
    · rw [zz0g]
      intro j hj ⟨i, hi, hlt⟩
      rw [hlen] at hj
      by_cases hjn : j < n
      · have hwi_lt : w[i]'(by omega) < n := (zz02 hw).mp (List.getElem_mem _)
        have hwj_lt : w[j]'(by omega) < n := (zz02 hw).mp (List.getElem_mem _)
        rw [zz05 w v i (by omega), zz05 w v j (by omega),
          if_neg (by omega), if_neg (by omega)] at hlt
        rw [zz05 w v j (by omega), if_neg (by omega)]
        exact (zz0g w (maxNonLRMax w)).mp (le_refl _) j (by omega) ⟨i, hi, hlt⟩
      · have hjeq : j = w.length := by omega
        have hwi_lt : w[i]'(by omega) < n := (zz02 hw).mp (List.getElem_mem _)
        rw [zz0q w v hjeq, zz05 w v i (by omega), if_neg (by omega)] at hlt
        omega
    · rw [zz0g]
      intro j hj ⟨i, hi, hlt⟩
      have hwi_lt : w[i]'(by omega) < n := (zz02 hw).mp (List.getElem_mem _)
      have hwj_lt : w[j]'(by omega) < n := (zz02 hw).mp (List.getElem_mem _)
      have h1 := (zz0g (appendVal w v) (maxNonLRMax (appendVal w v))).mp (le_refl _) j (by omega)
      have hcond : ∃ i', ∃ hi' : i' < j, (appendVal w v)[j]'(by omega) < (appendVal w v)[i']'(by omega) := by
        refine ⟨i, hi, ?_⟩
        rw [zz05 w v j hj, zz05 w v i (by omega),
          if_neg (by omega), if_neg (by omega)]
        exact hlt
      have hres := h1 hcond
      rw [zz05 w v j hj, if_neg (by omega)] at hres
      exact hres
  · apply le_antisymm
    · rw [zz0g]
      intro j hj ⟨i, hi, hlt⟩
      rw [hlen] at hj
      by_cases hjn : j < n
      · rw [zz05 w v j (by omega), zz05 w v i (by omega)] at hlt
        have hlt' : w[j]'(by omega) < w[i]'(by omega) := by split_ifs at hlt <;> omega
        have hltv := hge_prev j (by omega) ⟨i, hi, hlt'⟩
        rw [zz05 w v j (by omega), if_neg (by omega)]
        omega
      · have hjeq : j = w.length := by omega
        rw [zz0q w v hjeq]
    · have hv_mem : v ∈ w := (zz02 hw).mpr (by omega)
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hv_mem
      have h1 := (zz0g (appendVal w v) (maxNonLRMax (appendVal w v))).mp (le_refl _) n (by omega)
      have hlast := zz0q w v hwlen.symm
      have hcond : ∃ i', ∃ hi' : i' < n, (appendVal w v)[n]'(by omega) < (appendVal w v)[i']'(by omega) := by
        refine ⟨i, by omega, ?_⟩
        rw [hlast, zz05 w v i hi, hieq, if_pos (le_refl v)]
        omega
      have hres := h1 hcond
      rwa [hlast] at hres

lemma appendVal_perm {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) {v : ℕ} (hv : v ≤ n) :
    appendVal w v ∈ PermL (n + 1) := by
  rw [mem_PermL_iff_perm]
  let sh : ℕ → ℕ := fun x => if v ≤ x then x + 1 else x
  have hsh_inj : Function.Injective sh := by
    intro a b hab; simp only [sh] at hab; split_ifs at hab <;> omega
  have hnd1 : (w.map sh).Nodup := (PermL_nodup hw).map hsh_inj
  have hv_not : v ∉ w.map sh := by
    rw [List.mem_map]; rintro ⟨x, _, hx⟩; simp only [sh] at hx; split_ifs at hx <;> omega
  have hnd : (appendVal w v).Nodup := by
    rw [appendVal, List.nodup_append]
    exact ⟨hnd1, List.nodup_singleton v, fun a ha b hb hab => by
      rw [List.mem_singleton] at hb; subst hb; exact hv_not (hab ▸ ha)⟩
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun y => ?_
  simp only [appendVal, List.mem_append, List.mem_map, List.mem_singleton, List.mem_range]
  constructor
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · have := (zz02 hw).mp hx; split_ifs <;> omega
    · omega
  · intro hy
    by_cases h1 : y < v
    · exact Or.inl ⟨y, (zz02 hw).mpr (by omega), by simp [show ¬(v ≤ y) by omega]⟩
    · by_cases h2 : y = v
      · exact Or.inr h2
      · exact Or.inl ⟨y - 1, (zz02 hw).mpr (by omega), by simp [show v ≤ y - 1 by omega]; omega⟩

lemma delLast_appendVal (w : List ℕ) (v : ℕ) : delLast (appendVal w v) = w := by
  have hlast : (appendVal w v).getLast? = some v := by simp [appendVal]
  have hdrop : (appendVal w v).dropLast = w.map (fun x => if v ≤ x then x + 1 else x) := by
    simp [appendVal]
  simp only [delLast, hlast, hdrop, List.map_map]
  exact zz0o fun x _ => by simp only [Function.comp_apply]; split_ifs <;> omega

lemma appendVal_delLast {n : ℕ} {w : List ℕ} (hw : w ∈ PermL (n + 1)) :
    appendVal (delLast w) (w[n]'(by rw [zz04 hw]; omega)) = w := by
  have hwlen : w.length = n + 1 := zz04 hw
  have hne : w ≠ [] := fun h => by simp [h] at hwlen
  have hlast_eq : w.getLast? = some (w[n]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1; simp [hwlen]
  have hdrop_eq : w.dropLast ++ [w[n]'(by omega)] = w := by
    have h1 := List.dropLast_append_getLast hne
    have h2 : w.getLast hne = w[n]'(by omega) := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast_eq] at this; exact (Option.some.inj this).symm
    rwa [h2] at h1
  have hnd : w.Nodup := PermL_nodup hw
  have hnot_mem : w[n]'(by omega) ∉ w.dropLast := by
    have := List.nodup_append.mp (hdrop_eq ▸ hnd)
    intro hmem
    exact this.2.2 _ hmem _ (by simp) rfl
  rw [delLast, hlast_eq, appendVal, List.map_map]
  have hid : (w.dropLast.map ((fun x => if w[n]'(by omega) ≤ x then x + 1 else x) ∘
      (fun x => if w[n]'(by omega) < x then x - 1 else x))) = w.dropLast :=
    zz0o fun x hx => by
      have hne' : x ≠ w[n]'(by omega) := fun h => hnot_mem (h ▸ hx)
      simp only [Function.comp_apply]
      split_ifs <;> omega
  rw [hid, hdrop_eq]

lemma delLast_mem_PermL {n : ℕ} {w : List ℕ} (hw : w ∈ PermL (n + 1)) : delLast w ∈ PermL n := by
  have hwlen : w.length = n + 1 := zz04 hw
  have hne : w ≠ [] := fun h => by simp [h] at hwlen
  let v := w[n]'(by omega)
  have hlast_eq : w.getLast? = some v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1; simp [hwlen, v]
  have hdrop_eq : w.dropLast ++ [v] = w := by
    have h1 := List.dropLast_append_getLast hne
    have h2 : w.getLast hne = v := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast_eq] at this; exact (Option.some.inj this).symm
    rwa [h2] at h1
  have hnd : w.Nodup := PermL_nodup hw
  have hnd_drop : w.dropLast.Nodup := (List.nodup_append.mp (hdrop_eq ▸ hnd)).1
  have hnot_mem : v ∉ w.dropLast := fun h => (List.nodup_append.mp (hdrop_eq ▸ hnd)).2.2 v h v (by simp) rfl
  rw [mem_PermL_iff_perm, delLast, hlast_eq]
  have hnd' : (w.dropLast.map fun x => if v < x then x - 1 else x).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd_drop]
    intro a ha b hb hab
    have hna : a ≠ v := fun h => hnot_mem (h ▸ ha)
    have hnb : b ≠ v := fun h => hnot_mem (h ▸ hb)
    split_ifs at hab <;> omega
  refine (List.perm_ext_iff_of_nodup hnd' List.nodup_range).mpr fun y => ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxlt : x < n + 1 := (zz02 hw).mp (hdrop_eq ▸ List.mem_append_left _ hx)
    have hne' : x ≠ v := fun h => hnot_mem (h ▸ hx)
    have hvlt : v < n + 1 := (zz02 hw).mp (List.getElem_mem _)
    split_ifs <;> omega
  · intro hy
    by_cases hyv : y < v
    · have hmem : y ∈ w := (zz02 hw).mpr (by omega)
      rw [← hdrop_eq, List.mem_append, List.mem_singleton] at hmem
      exact ⟨y, hmem.resolve_right (by omega), by simp [show ¬(v < y) by omega]⟩
    · have hmem : y + 1 ∈ w := (zz02 hw).mpr (by omega)
      rw [← hdrop_eq, List.mem_append, List.mem_singleton] at hmem
      exact ⟨y + 1, hmem.resolve_right (by omega), by simp [show v < y + 1 by omega]⟩

lemma avoids321_appendVal_iff {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) {v : ℕ} :
    Avoids321 (appendVal w v) ↔ Avoids321 w ∧ maxNonLRMax w ≤ v := by
  have hwlen : w.length = n := zz04 hw
  constructor
  · intro h
    constructor
    · intro i j k hij hjk hk ⟨h1, h2⟩
      refine h i j k hij hjk (by simp [appendVal]; omega) ?_
      rw [zz05 w v k hk, zz05 w v j (by omega),
        zz05 w v i (by omega)]
      split_ifs <;> omega
    · rw [zz0g]
      intro j hj ⟨i, hi, hlt⟩
      by_contra hge
      have hlast := zz0q w v rfl
      refine h i j w.length hi hj (by simp [appendVal]) ?_
      rw [hlast, zz05 w v j hj, zz05 w v i (by omega)]
      split_ifs <;> omega
  · rintro ⟨hw321, hvge⟩ i j k hij hjk hk ⟨h1, h2⟩
    have hlen : (appendVal w v).length = w.length + 1 := by simp [appendVal]
    by_cases hkw : k < w.length
    · rw [zz05 w v k hkw, zz05 w v j (by omega)] at h1
      rw [zz05 w v j (by omega), zz05 w v i (by omega)] at h2
      refine hw321 i j k hij hjk hkw ?_
      split_ifs at h1 h2 <;> omega
    · have hkeq : k = w.length := by omega
      have hlast := zz0q w v hkeq
      rw [hlast, zz05 w v j (by omega)] at h1
      rw [zz05 w v j (by omega), zz05 w v i (by omega)] at h2
      have hlt_ji : w[j]'(by omega) < w[i]'(by omega) := by split_ifs at h2 <;> omega
      have hle_v := (zz0g w v).mp hvge j (by omega) ⟨i, hij, hlt_ji⟩
      split_ifs at h1 <;> omega

lemma card_set321 (n : ℕ) : (set321 n).card = cat n := by
  cases n with
  | zero =>
    rw [cat_zero]
    have hset : set321 0 = {[]} := by
      ext w
      simp only [set321, mem_filter, mem_PermL_iff_perm, List.range_zero, List.perm_nil, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ k _ _ hk => by simp [h] at hk⟩⟩
    rw [hset, card_singleton]
  | succ k =>
    let Level : ℕ → Finset (List ℕ) := fun m => set321 (m + 1)
    let lbl : List ℕ → ℕ := fun w => w.length + 1 - maxNonLRMax w
    have hpar_mem : ∀ m, ∀ u ∈ Level (m + 1), delLast u ∈ Level m := by
      intro m u hu
      simp only [Level, set321, mem_filter] at hu ⊢
      obtain ⟨huP, hu321⟩ := hu
      have hdP := delLast_mem_PermL huP
      have hback := appendVal_delLast huP
      rw [← hback] at hu321
      exact ⟨hdP, ((avoids321_appendVal_iff hdP).mp hu321).1⟩
    have hfib : ∀ m, ∀ w ∈ Level m,
        (∀ u ∈ Level (m + 1), delLast u = w → 2 ≤ lbl u ∧ lbl u < lbl w + 2) ∧
        (∀ j < lbl w, ∃! u, u ∈ Level (m + 1) ∧ delLast u = w ∧ lbl u = j + 2) := by
      intro m w hw
      simp only [Level, set321, mem_filter] at hw
      obtain ⟨hwP, hw321⟩ := hw
      have hwlen : w.length = m + 1 := zz04 hwP
      have hmle : maxNonLRMax w ≤ m := maxNonLRMax_lt_len hwP
      have hlbl_w : lbl w = m + 2 - maxNonLRMax w := by simp [lbl, hwlen]
      constructor
      · intro u hu hpar
        simp only [Level, set321, mem_filter] at hu
        obtain ⟨huP, hu321⟩ := hu
        have hulen : u.length = m + 2 := zz04 huP
        let v := u[m + 1]'(by omega)
        have hvle : v ≤ m + 1 := by
          have := (zz02 huP).mp (List.getElem_mem (show m + 1 < u.length by omega)); omega
        have huback : appendVal w v = u := by
          have := appendVal_delLast huP; rwa [hpar] at this
        have hvge : maxNonLRMax w ≤ v := ((avoids321_appendVal_iff hwP).mp (huback ▸ hu321)).2
        have hm_u := maxNonLRMax_appendVal hwP hvge hvle
        rw [huback] at hm_u
        simp only [lbl, hulen, hm_u]
        split_ifs <;> omega
      · intro j hj
        let v := if j + 1 = lbl w then m + 1 else m + 1 - (j + 1)
        have hvge : maxNonLRMax w ≤ v := by simp only [v]; split_ifs <;> omega
        have hvle : v ≤ m + 1 := by simp only [v]; split_ifs <;> omega
        refine ⟨appendVal w v, ⟨?_, delLast_appendVal w v, ?_⟩, ?_⟩
        · simp only [Level, set321, mem_filter]
          exact ⟨appendVal_perm hwP hvle, (avoids321_appendVal_iff hwP).mpr ⟨hw321, hvge⟩⟩
        · have hm_u := maxNonLRMax_appendVal hwP hvge hvle
          have hulen : (appendVal w v).length = m + 2 := by simp [appendVal, hwlen]
          simp only [lbl, hulen, hm_u, v]
          split_ifs <;> omega
        · rintro u ⟨hu, hpar, hlbl_u⟩
          simp only [Level, set321, mem_filter] at hu
          obtain ⟨huP, hu321⟩ := hu
          have hulen : u.length = m + 2 := zz04 huP
          let v' := u[m + 1]'(by omega)
          have hv'le : v' ≤ m + 1 := by
            have := (zz02 huP).mp (List.getElem_mem (show m + 1 < u.length by omega)); omega
          have huback : appendVal w v' = u := by
            have := appendVal_delLast huP; rwa [hpar] at this
          have hv'ge : maxNonLRMax w ≤ v' := ((avoids321_appendVal_iff hwP).mp (huback ▸ hu321)).2
          have hm_u := maxNonLRMax_appendVal hwP hv'ge hv'le
          rw [huback] at hm_u
          simp only [lbl, hulen, hm_u] at hlbl_u
          have hveq : v' = v := by
            simp only [v]
            split_ifs at hlbl_u ⊢ <;> omega
          rw [← huback, hveq]
    have htot := card_ballot_tree_total Level delLast lbl hpar_mem hfib k
    have hL0 : Level 0 = {[0]} := by
      ext w
      have hr1 : List.range (0 + 1) = [0] := rfl
      simp only [Level, set321, mem_filter, mem_PermL_iff_perm, hr1, List.perm_singleton, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, fun i j l hij hjl hl => by simp [h] at hl; omega⟩⟩
    have hlbl0 : lbl [0] = 2 := by decide
    change (Level k).card = cat (k + 1)
    rw [htot, hL0, sum_singleton, hlbl0, balT_two_eq_cat_succ]

open Classical in
lemma card_setI321 (n : ℕ) : (setI321 (n + 1)).card = cat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hdec := card_dsum_decomp Avoids321
      (fun _ _ hf => avoids321_map hf) (fun _ _ huv => avoids321_dsum huv) n
    have hS : ∀ m, ((PermL m).filter Avoids321).card = cat m := fun m => by
      have heq : (PermL m).filter Avoids321 = set321 m := by
        ext w; simp [set321]
      rw [heq, card_set321]
    have hSi : ∀ m, (((PermL m).filter Avoids321).filter IsSumIndec).card = (setI321 m).card := fun m => by
      have heq : ((PermL m).filter Avoids321).filter IsSumIndec = setI321 m := by
        ext w; simp [setI321, set321]
      rw [heq]
    simp_rw [hS, hSi] at hdec
    rw [cat_succ] at hdec
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, cat_zero, mul_one, mul_one] at hdec
    have hprev : ∑ k ∈ range n, cat k * cat (n - k) = ∑ k ∈ range n, (setI321 (k + 1)).card * cat (n - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ih k hk]
    omega

/-! ### Section 3B-I: Insertion/deletion, blue entries, structural lemmas, and `parA` -/

/-- `setA n`: permutations of length `n` avoiding `3241` and `4321`. -/
noncomputable def setA (n : ℕ) : Finset (List ℕ) :=
  letI := Classical.decPred (fun w => Avoids3241 w ∧ Avoids4321 w)
  (PermL n).filter fun w => Avoids3241 w ∧ Avoids4321 w

/-- `setAi n`: `⊕`-indecomposable permutations of length `n` avoiding `3241` and `4321`. -/
noncomputable def setAi (n : ℕ) : Finset (List ℕ) :=
  letI := Classical.decPred IsSumIndec
  (setA n).filter IsSumIndec

lemma mem_setA {n : ℕ} {w : List ℕ} :
    w ∈ setA n ↔ w ∈ PermL n ∧ Avoids3241 w ∧ Avoids4321 w := by
  simp [setA]

lemma mem_setAi {n : ℕ} {w : List ℕ} :
    w ∈ setAi n ↔ w ∈ PermL n ∧ Avoids3241 w ∧ Avoids4321 w ∧ IsSumIndec w := by
  simp [setAi, setA, and_assoc]

/-- Insert value `v` at index `pos`, shifting existing values `≥ v` up by `1`. -/
def insAt (w : List ℕ) (v pos : ℕ) : List ℕ :=
  (w.take pos).map (fun x => if v ≤ x then x + 1 else x) ++
    v :: (w.drop pos).map (fun x => if v ≤ x then x + 1 else x)

/-- Delete index `pos` and shift values `> w[pos]` down by `1`. -/
def delAt (w : List ℕ) (pos : ℕ) : List ℕ :=
  match w[pos]? with
  | none => w
  | some v => (w.take pos ++ w.drop (pos + 1)).map fun x => if v < x then x - 1 else x

lemma zz0s {w : List ℕ} {v pos : ℕ} (hpos : pos ≤ w.length) :
    (insAt w v pos).length = w.length + 1 := by
  simp only [insAt, List.length_append, List.length_cons, List.length_map, List.length_take,
    List.length_drop]
  omega

lemma zz09 {w : List ℕ} {v pos i : ℕ} (hi : i < pos) (hpos : pos ≤ w.length) :
    (insAt w v pos)[i]'(by rw [zz0s hpos]; omega) =
      if v ≤ w[i]'(by omega) then w[i]'(by omega) + 1 else w[i]'(by omega) := by
  have h1 : i < ((w.take pos).map (fun x => if v ≤ x then x + 1 else x)).length := by
    simp only [List.length_map, List.length_take]; omega
  simp only [insAt]
  rw [List.getElem_append_left h1, List.getElem_map, List.getElem_take]

lemma getElem_insAt_eq {w : List ℕ} {v pos i : ℕ} (hi : i = pos) (hpos : pos ≤ w.length) :
    (insAt w v pos)[i]'(by rw [zz0s hpos]; omega) = v := by
  subst hi
  have hlen : ((w.take i).map (fun x => if v ≤ x then x + 1 else x)).length = i := by
    simp only [List.length_map, List.length_take]; omega
  simp only [insAt]
  rw [List.getElem_append_right (by omega : ((w.take i).map _).length ≤ i)]
  have hsub : i - ((w.take i).map (fun x => if v ≤ x then x + 1 else x)).length = 0 := by omega
  exact Option.some.inj (by rw [← List.getElem?_eq_getElem, hsub]; rfl)

lemma zz0i {w : List ℕ} {v pos i : ℕ}
    (hi : pos < i) (hi' : i < w.length + 1) (hpos : pos ≤ w.length) :
    (insAt w v pos)[i]'(by rw [zz0s hpos]; omega) =
      if v ≤ w[i - 1]'(by omega) then w[i - 1]'(by omega) + 1 else w[i - 1]'(by omega) := by
  have hlen : ((w.take pos).map (fun x => if v ≤ x then x + 1 else x)).length = pos := by
    simp only [List.length_map, List.length_take]; omega
  simp only [insAt]
  rw [List.getElem_append_right (by omega : ((w.take pos).map _).length ≤ i)]
  have hsub : i - ((w.take pos).map (fun x => if v ≤ x then x + 1 else x)).length = (i - 1 - pos) + 1 := by
    omega
  refine Option.some.inj ?_
  rw [← List.getElem?_eq_getElem, hsub]
  change ((w.drop pos).map (fun x => if v ≤ x then x + 1 else x))[i - 1 - pos]? = _
  rw [List.getElem?_eq_getElem (by simp only [List.length_map, List.length_drop]; omega),
    List.getElem_map, List.getElem_drop]
  congr 1
  have hidx : pos + (i - 1 - pos) = i - 1 := by omega
  simp only [hidx]

lemma insAt_mem_PermL {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) {v pos : ℕ}
    (hv : v ≤ n) (_hpos : pos ≤ n) : insAt w v pos ∈ PermL (n + 1) := by
  have hwlen : w.length = n := zz04 hw
  let sh : ℕ → ℕ := fun x => if v ≤ x then x + 1 else x
  have hsh_inj : Function.Injective sh := by
    intro a b hab; simp only [sh] at hab; split_ifs at hab <;> omega
  have hperm1 : (insAt w v pos).Perm (v :: w.map sh) := by
    simp only [insAt]
    have h1 : ((w.take pos).map sh ++ v :: (w.drop pos).map sh).Perm
        (v :: ((w.take pos).map sh ++ (w.drop pos).map sh)) := List.perm_middle
    rw [← List.map_append, List.take_append_drop] at h1
    exact h1
  have hperm2 : (v :: w.map sh).Perm (appendVal w v) := by
    simp only [appendVal]
    exact (List.perm_append_singleton v (w.map sh)).symm
  rw [mem_PermL_iff_perm]
  exact (hperm1.trans hperm2).trans (mem_PermL_iff_perm.mp (appendVal_perm hw hv))

lemma zz08 {w : List ℕ} {pos : ℕ} (hpos : pos < w.length) :
    (delAt w pos).length = w.length - 1 := by
  simp only [delAt, List.getElem?_eq_getElem hpos, List.length_map, List.length_append,
    List.length_take, List.length_drop]
  omega

lemma zz0e {w : List ℕ} {pos i : ℕ} (hi : i < pos) (hpos : pos < w.length) :
    (delAt w pos)[i]'(by rw [zz08 hpos]; omega) =
      if w[pos] < w[i]'(by omega) then w[i]'(by omega) - 1 else w[i]'(by omega) := by
  simp only [delAt, List.getElem?_eq_getElem hpos, List.getElem_map]
  rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]

lemma zz0n {w : List ℕ} {pos i : ℕ}
    (hpos : pos < w.length) (hi : pos ≤ i) (hi' : i < w.length - 1) :
    (delAt w pos)[i]'(by rw [zz08 hpos]; omega) =
      if w[pos] < w[i + 1]'(by omega) then w[i + 1]'(by omega) - 1 else w[i + 1]'(by omega) := by
  have htlen : (w.take pos).length = pos := by simp only [List.length_take]; omega
  simp only [delAt, List.getElem?_eq_getElem hpos, List.getElem_map]
  rw [List.getElem_append_right (by omega : (w.take pos).length ≤ i), List.getElem_drop]
  have hidx : pos + 1 + (i - (w.take pos).length) = i + 1 := by omega
  simp only [hidx]

lemma delAt_insAt {w : List ℕ} {v pos : ℕ} (hpos : pos ≤ w.length) :
    delAt (insAt w v pos) pos = w := by
  apply List.ext_getElem
  · rw [zz08 (by rw [zz0s hpos]; omega), zz0s hpos]; omega
  · intro i hi1 hi2
    have hpos' : pos < (insAt w v pos).length := by rw [zz0s hpos]; omega
    have hveq : (insAt w v pos)[pos]'hpos' = v := getElem_insAt_eq rfl hpos
    by_cases hip : i < pos
    · rw [zz0e hip hpos', hveq, zz09 hip hpos]
      split_ifs <;> omega
    · rw [zz0n hpos' (by omega) (by rw [zz0s hpos]; omega), hveq,
        zz0i (by omega) (by omega) hpos]
      simp only [Nat.add_sub_cancel]
      split_ifs <;> omega

lemma insAt_delAt {n : ℕ} {w : List ℕ} (hw : w ∈ PermL (n + 1)) {pos : ℕ} (hpos : pos < n + 1) :
    insAt (delAt w pos) (w[pos]'(by rw [zz04 hw]; omega)) pos = w := by
  have hwlen : w.length = n + 1 := zz04 hw
  have hposw : pos < w.length := by omega
  have hnd : w.Nodup := PermL_nodup hw
  have hpos_le : pos ≤ (delAt w pos).length := by rw [zz08 hposw]; omega
  apply List.ext_getElem
  · rw [zz0s hpos_le, zz08 hposw]; omega
  · intro i hi1 hi2
    by_cases h1 : i < pos
    · rw [zz09 h1 hpos_le, zz0e h1 hposw]
      have hne : w[i]'(by omega) ≠ w[pos]'hposw := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      split_ifs <;> omega
    · by_cases h2 : i = pos
      · rw [getElem_insAt_eq h2 hpos_le]
        subst h2; rfl
      · rw [zz0i (by omega) (by rw [zz08 hposw]; omega) hpos_le,
          zz0n hposw (by omega) (by omega)]
        have hsub : i - 1 + 1 = i := by omega
        have hne : w[i - 1 + 1]'(by omega) ≠ w[pos]'hposw := fun h => by
          have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
        simp only [hsub] at hne ⊢
        split_ifs <;> omega

lemma delAt_mem_PermL {n : ℕ} {w : List ℕ} (hw : w ∈ PermL (n + 1)) {pos : ℕ} (hpos : pos < n + 1) :
    delAt w pos ∈ PermL n := by
  have hwlen : w.length = n + 1 := zz04 hw
  have hposw : pos < w.length := by omega
  have hnd : w.Nodup := PermL_nodup hw
  let v := w[pos]'hposw
  have hsplit : w = w.take pos ++ v :: w.drop (pos + 1) := by
    have h1 := List.take_append_drop pos w
    have h2 : w.drop pos = v :: w.drop (pos + 1) := List.drop_eq_getElem_cons hposw
    rw [h2] at h1; exact h1.symm
  have hrest_nd : (w.take pos ++ w.drop (pos + 1)).Nodup := by
    have hperm : w.Perm (v :: (w.take pos ++ w.drop (pos + 1))) := by
      conv_lhs => rw [hsplit]
      exact List.perm_middle
    exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).2
  have hv_not : v ∉ w.take pos ++ w.drop (pos + 1) := by
    have hperm : w.Perm (v :: (w.take pos ++ w.drop (pos + 1))) := by
      conv_lhs => rw [hsplit]
      exact List.perm_middle
    exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1
  rw [mem_PermL_iff_perm]
  simp only [delAt, List.getElem?_eq_getElem hposw]
  have hnd' : ((w.take pos ++ w.drop (pos + 1)).map fun x => if v < x then x - 1 else x).Nodup := by
    rw [List.nodup_map_iff_inj_on hrest_nd]
    intro a ha b hb hab
    have hna : a ≠ v := fun h => hv_not (h ▸ ha)
    have hnb : b ≠ v := fun h => hv_not (h ▸ hb)
    split_ifs at hab <;> omega
  refine (List.perm_ext_iff_of_nodup hnd' List.nodup_range).mpr fun y => ?_
  simp only [List.mem_map, List.mem_range]
  have hperm_mem : ∀ z, z ∈ w ↔ z = v ∨ z ∈ w.take pos ++ w.drop (pos + 1) := by
    intro z
    have hperm : w.Perm (v :: (w.take pos ++ w.drop (pos + 1))) := by
      conv_lhs => rw [hsplit]
      exact List.perm_middle
    rw [hperm.mem_iff, List.mem_cons]
  have hvlt : v < n + 1 := (zz02 hw).mp (List.getElem_mem hposw)
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxlt : x < n + 1 := (zz02 hw).mp ((hperm_mem x).mpr (Or.inr hx))
    have hne : x ≠ v := fun h => hv_not (h ▸ hx)
    split_ifs <;> omega
  · intro hy
    by_cases hyv : y < v
    · have hm := ((hperm_mem y).mp ((zz02 hw).mpr (by omega))).resolve_left (by omega)
      exact ⟨y, hm, by simp [show ¬(v < y) by omega]⟩
    · have hm := ((hperm_mem (y + 1)).mp ((zz02 hw).mpr (by omega))).resolve_left (by omega)
      exact ⟨y + 1, hm, by simp [show v < y + 1 by omega]⟩

/-- Helper: map index `i` of `delAt w pos` back to index `liftIdx pos i` of `w`. -/
def liftIdx (pos i : ℕ) : ℕ := if i < pos then i else i + 1

lemma zz0a (pos : ℕ) {i j : ℕ} (hij : i < j) : liftIdx pos i < liftIdx pos j := by
  simp only [liftIdx]; split_ifs <;> omega

lemma liftIdx_ne (pos i : ℕ) : liftIdx pos i ≠ pos := by
  simp only [liftIdx]; split_ifs <;> omega

lemma getElem_delAt_lift {w : List ℕ} {pos i : ℕ}
    (hpos : pos < w.length) (hi : i < w.length - 1) :
    (delAt w pos)[i]'(by rw [zz08 hpos]; omega) =
      if w[pos] < w[liftIdx pos i]'(by simp only [liftIdx]; split_ifs <;> omega)
      then w[liftIdx pos i]'(by simp only [liftIdx]; split_ifs <;> omega) - 1
      else w[liftIdx pos i]'(by simp only [liftIdx]; split_ifs <;> omega) := by
  by_cases h : i < pos
  · rw [zz0e h hpos]
    simp only [liftIdx, if_pos h]
  · rw [zz0n hpos (by omega) hi]
    simp only [liftIdx, if_neg h]

lemma zz0b {w : List ℕ} (hnd : w.Nodup) {pos i j : ℕ}
    (hpos : pos < w.length) (hi : i < w.length - 1) (hj : j < w.length - 1) :
    (delAt w pos)[i]'(by rw [zz08 hpos]; omega) <
        (delAt w pos)[j]'(by rw [zz08 hpos]; omega) ↔
      w[liftIdx pos i]'(by simp only [liftIdx]; split_ifs <;> omega) <
        w[liftIdx pos j]'(by simp only [liftIdx]; split_ifs <;> omega) := by
  rw [getElem_delAt_lift hpos hi, getElem_delAt_lift hpos hj]
  have hnei : w[liftIdx pos i]'(by simp only [liftIdx]; split_ifs <;> omega) ≠ w[pos] := fun h =>
    liftIdx_ne pos i ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hnej : w[liftIdx pos j]'(by simp only [liftIdx]; split_ifs <;> omega) ≠ w[pos] := fun h =>
    liftIdx_ne pos j ((List.Nodup.getElem_inj_iff hnd).mp h)
  set a := w[liftIdx pos i]'(by simp only [liftIdx]; split_ifs <;> omega)
  set b := w[liftIdx pos j]'(by simp only [liftIdx]; split_ifs <;> omega)
  set c := w[pos]'hpos
  by_cases h1 : c < a <;> by_cases h2 : c < b <;> simp only [h1, h2, ite_true, ite_false] <;> omega

lemma delAt_avoids3241 {w : List ℕ} (hnd : w.Nodup) (h : Avoids3241 w) {pos : ℕ} (hpos : pos < w.length) :
    Avoids3241 (delAt w pos) := by
  intro i j k l hij hjk hkl hl ⟨h1, h2, h3⟩
  have hl' : l < w.length - 1 := by rw [zz08 hpos] at hl; omega
  rw [zz0b hnd hpos hl' (by omega)] at h1
  rw [zz0b hnd hpos (by omega) (by omega)] at h2
  rw [zz0b hnd hpos (by omega) (by omega)] at h3
  exact h _ _ _ _ (zz0a pos hij) (zz0a pos hjk)
    (zz0a pos hkl) (by simp only [liftIdx]; split_ifs <;> omega) ⟨h1, h2, h3⟩

lemma delAt_avoids4321 {w : List ℕ} (hnd : w.Nodup) (h : Avoids4321 w) {pos : ℕ} (hpos : pos < w.length) :
    Avoids4321 (delAt w pos) := by
  intro i j k l hij hjk hkl hl ⟨h1, h2, h3⟩
  have hl' : l < w.length - 1 := by rw [zz08 hpos] at hl; omega
  rw [zz0b hnd hpos hl' (by omega)] at h1
  rw [zz0b hnd hpos (by omega) (by omega)] at h2
  rw [zz0b hnd hpos (by omega) (by omega)] at h3
  exact h _ _ _ _ (zz0a pos hij) (zz0a pos hjk)
    (zz0a pos hkl) (by simp only [liftIdx]; split_ifs <;> omega) ⟨h1, h2, h3⟩

/-! #### LR-maxima, RL-minima, Mid (`2` of `321`), and Blue4312 (`2` of `4312`) -/

def IsLRMax (w : List ℕ) (i : ℕ) : Prop :=
  ∃ hi : i < w.length, ∀ a, ∀ ha : a < i, w[a]'(by omega) < w[i]'hi

def IsRLMin (w : List ℕ) (i : ℕ) : Prop :=
  ∃ hi : i < w.length, ∀ c, i < c → ∀ hc : c < w.length, w[i]'hi < w[c]'hc

def IsMid (w : List ℕ) (i : ℕ) : Prop :=
  ∃ hi : i < w.length,
    (∃ a, ∃ ha : a < i, w[i]'hi < w[a]'(by omega)) ∧
    (∃ c, ∃ hc : c < w.length, i < c ∧ w[c]'hc < w[i]'hi)

def Is4312 (w : List ℕ) (i : ℕ) : Prop :=
  ∃ hi : i < w.length,
    ∃ a b c, ∃ ha : a < b, ∃ hb : b < c, ∃ hc : c < i,
      w[c]'(by omega) < w[i]'hi ∧ w[i]'hi < w[b]'(by omega) ∧ w[b]'(by omega) < w[a]'(by omega)

def IsBlue (w : List ℕ) (i : ℕ) : Prop := IsMid w i ∨ Is4312 w i

lemma isMid_not_is4312 {w : List ℕ} (h4321 : Avoids4321 w) {i : ℕ} (hm : IsMid w i) : ¬ Is4312 w i := by
  rintro ⟨hi, a, b, c, hab, hbc, hci, hci_v, hib_v, hba_v⟩
  obtain ⟨_, _, d, hd, hid, hdi_v⟩ := hm
  exact h4321 a b i d hab (by omega) hid hd ⟨hdi_v, hib_v, hba_v⟩

lemma is4312_isRLMin {w : List ℕ} (hnd : w.Nodup) (h4321 : Avoids4321 w) {i : ℕ}
    (h : Is4312 w i) : IsRLMin w i := by
  obtain ⟨hi, a, b, c, hab, hbc, hci, _, hib_v, hba_v⟩ := h
  refine ⟨hi, fun d hid hd => ?_⟩
  by_contra hle
  have hne : w[d]'hd ≠ w[i]'hi := fun heq => by
    have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  exact h4321 a b i d hab (by omega) hid hd ⟨by omega, hib_v, hba_v⟩

lemma isMid_strictMono {w : List ℕ} (hnd : w.Nodup) (h4321 : Avoids4321 w) {i j : ℕ}
    (hij : i < j) (hmi : IsMid w i) (hmj : IsMid w j) :
    w[i]'hmi.1 < w[j]'hmj.1 := by
  obtain ⟨hi, ⟨a, hai, hia⟩, _⟩ := hmi
  obtain ⟨hj, _, ⟨d, hd, hjd, hdj⟩⟩ := hmj
  by_contra hle
  have hne : w[i]'hi ≠ w[j]'hj := fun heq => by
    have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  exact h4321 a i j d hai hij hjd hd ⟨hdj, by omega, hia⟩

lemma isLRMax_not_isBlue {w : List ℕ} {i : ℕ} (hlr : IsLRMax w i) : ¬ IsBlue w i := by
  rintro (⟨hi, ⟨a, hai, hia⟩, _⟩ | ⟨hi, a, b, c, hab, hbc, hci, _, hib, hba⟩)
  · have := hlr.2 a hai; omega
  · have := hlr.2 a (by omega); omega

open Classical in
noncomputable def blueSet (w : List ℕ) : Finset ℕ := (range w.length).filter (IsBlue w)

open Classical in
noncomputable def midSet (w : List ℕ) : Finset ℕ := (range w.length).filter (IsMid w)

lemma mem_blueSet {w : List ℕ} {i : ℕ} : i ∈ blueSet w ↔ i < w.length ∧ IsBlue w i := by
  simp [blueSet]

lemma mem_midSet {w : List ℕ} {i : ℕ} : i ∈ midSet w ↔ i < w.length ∧ IsMid w i := by
  simp [midSet]

lemma blueSet_empty_iff_avoids321 {w : List ℕ} : blueSet w = ∅ ↔ Avoids321 w := by
  constructor
  · intro hempty i j k hij hjk hk ⟨hkj, hji⟩
    have hj : j ∈ blueSet w := mem_blueSet.mpr ⟨by omega, Or.inl ⟨by omega, ⟨i, hij, hji⟩, ⟨k, hk, hjk, hkj⟩⟩⟩
    rw [hempty] at hj
    exact Finset.notMem_empty _ hj
  · intro h321
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_blueSet] at hi
    rcases hi.2 with ⟨hi', ⟨a, ha, hia⟩, ⟨c, hc, hic, hci⟩⟩ | ⟨hi', a, b, c, hab, hbc, hci, hci_v, hib_v, hba_v⟩
    · exact h321 a i c ha hic hc ⟨hci, hia⟩
    · exact h321 a b c hab hbc (by omega) ⟨by omega, hba_v⟩

lemma zz06 {w : List ℕ} (h : (blueSet w).Nonempty) :
    (midSet w).Nonempty := by
  obtain ⟨i, hi⟩ := h
  rw [mem_blueSet] at hi
  rcases hi.2 with hm | ⟨hi', a, b, c, hab, hbc, hci, hci_v, hib_v, hba_v⟩
  · exact ⟨i, mem_midSet.mpr ⟨hi.1, hm⟩⟩
  · exact ⟨b, mem_midSet.mpr ⟨by omega, ⟨by omega, ⟨a, hab, hba_v⟩, ⟨c, by omega, hbc, by omega⟩⟩⟩⟩

open Classical in
noncomputable def maxBlue (w : List ℕ) : ℕ :=
  if h : (blueSet w).Nonempty then (blueSet w).max' h else 0

open Classical in
noncomputable def maxMidIdx (w : List ℕ) : ℕ :=
  if h : (midSet w).Nonempty then (midSet w).max' h else 0

open Classical in
noncomputable def peakIdx (w : List ℕ) : ℕ :=
  let r := maxBlue w
  if 0 < r ∧ IsBlue w (r - 1) ∧ ∃ hr : r < w.length, w[r]'hr < w[r - 1]'(by omega)
  then r - 1 else r

open Classical in
noncomputable def lowPos (w : List ℕ) : ℕ :=
  let r := maxBlue w
  if IsMid w r then r + 1 else r

open Classical in
noncomputable def parA (w : List ℕ) : List ℕ := delAt w (peakIdx w)

lemma maxBlue_mem {w : List ℕ} (h : (blueSet w).Nonempty) :
    maxBlue w ∈ blueSet w := by
  simp only [maxBlue, dif_pos h]
  exact Finset.max'_mem _ h

lemma le_maxBlue {w : List ℕ} {i : ℕ} (hi : i ∈ blueSet w) : i ≤ maxBlue w := by
  have hne : (blueSet w).Nonempty := ⟨i, hi⟩
  simp only [maxBlue, dif_pos hne]
  exact Finset.le_max' _ i hi

lemma maxMidIdx_mem {w : List ℕ} (h : (midSet w).Nonempty) :
    maxMidIdx w ∈ midSet w := by
  simp only [maxMidIdx, dif_pos h]
  exact Finset.max'_mem _ h

lemma zz0t {w : List ℕ} {i : ℕ} (hi : i ∈ midSet w) : i ≤ maxMidIdx w := by
  have hne : (midSet w).Nonempty := ⟨i, hi⟩
  simp only [maxMidIdx, dif_pos hne]
  exact Finset.le_max' _ i hi

lemma zz0k {w : List ℕ} (h : (blueSet w).Nonempty) :
    peakIdx w ∈ blueSet w := by
  simp only [peakIdx]
  split_ifs with hc
  · obtain ⟨hrpos, hb, hr, _⟩ := hc
    exact mem_blueSet.mpr ⟨by omega, hb⟩
  · exact maxBlue_mem h

lemma peakIdx_le_maxBlue {w : List ℕ} : peakIdx w ≤ maxBlue w := by
  simp only [peakIdx]; split_ifs <;> omega

lemma zz0h {w : List ℕ} : maxBlue w ≤ peakIdx w + 1 := by
  simp only [peakIdx]; split_ifs <;> omega

lemma peakIdx_lt_length {w : List ℕ} (h : (blueSet w).Nonempty) : peakIdx w < w.length :=
  (mem_blueSet.mp (zz0k h)).1

open Classical in
lemma zz0d {w : List ℕ} (hlt : peakIdx w < maxBlue w) :
    maxBlue w = peakIdx w + 1 ∧
    IsBlue w (peakIdx w) ∧
    ∃ hr : peakIdx w + 1 < w.length, w[peakIdx w + 1]'hr < w[peakIdx w]'(by omega) := by
  have hdef : peakIdx w =
      if 0 < maxBlue w ∧ IsBlue w (maxBlue w - 1) ∧
          ∃ hr : maxBlue w < w.length, w[maxBlue w]'hr < w[maxBlue w - 1]'(by omega)
      then maxBlue w - 1 else maxBlue w := rfl
  split_ifs at hdef with hc
  · obtain ⟨hrpos, hb, hr, hltv⟩ := hc
    have hmeq : maxBlue w = peakIdx w + 1 := by omega
    have hpred : maxBlue w - 1 = peakIdx w := by omega
    refine ⟨hmeq, hpred ▸ hb, hmeq ▸ hr, ?_⟩
    have h1 : w[peakIdx w + 1]'(hmeq ▸ hr) = w[maxBlue w]'hr := by congr 1; omega
    have h2 : w[peakIdx w]'(by omega) = w[maxBlue w - 1]'(by omega) := by congr 1
    omega
  · omega

open Classical in
lemma zz0m {w : List ℕ} (heq : peakIdx w = maxBlue w)
    (hpos : 0 < maxBlue w) (hb : IsBlue w (maxBlue w - 1)) (hr : maxBlue w < w.length) :
    w[maxBlue w - 1]'(by omega) ≤ w[maxBlue w]'hr := by
  by_contra hlt
  have hdef : peakIdx w =
      if 0 < maxBlue w ∧ IsBlue w (maxBlue w - 1) ∧
          ∃ hr : maxBlue w < w.length, w[maxBlue w]'hr < w[maxBlue w - 1]'(by omega)
      then maxBlue w - 1 else maxBlue w := rfl
  rw [if_pos ⟨hpos, hb, hr, by omega⟩] at hdef
  omega

/-- Fundamental 4-line lemma: if `p = peakIdx w` is `Mid`, then `p + 1` is the UNIQUE index
to the right of `p` with value `< w[p]`! -/
lemma zz0l {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n)
    (_hne : (blueSet w).Nonempty) (hpm : IsMid w (peakIdx w)) :
    ∃ hp1 : peakIdx w + 1 < w.length,
      w[peakIdx w + 1]'hp1 < w[peakIdx w]'hpm.1 ∧
      IsRLMin w (peakIdx w + 1) ∧
      ∀ j, peakIdx w + 1 < j → ∀ hj : j < w.length, w[peakIdx w]'hpm.1 < w[j]'hj := by
  rw [mem_setAi] at hw
  obtain ⟨hwP, h3241, h4321, _⟩ := hw
  have hnd : w.Nodup := PermL_nodup hwP
  set p := peakIdx w with hp_def
  have hp : p < w.length := hpm.1
  obtain ⟨_, ⟨a, hap, hpa⟩, ⟨c0, hc0, hpc0, hc0p⟩⟩ := hpm
  -- First show NO j > p + 1 can have w[j] < w[p]!
  have hgt_after : ∀ j, p + 1 < j → ∀ hj : j < w.length, w[p]'hp < w[j]'hj := by
    intro j hp1j hj
    by_contra hle
    have hnej : w[j]'hj ≠ w[p]'hp := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    have hjp : w[j]'hj < w[p]'hp := by omega
    -- Inspect index k = p + 1 (which satisfies p < k < j)!
    set k := p + 1
    have hk : k < w.length := by omega
    have hnekp : w[k]'hk ≠ w[p]'hp := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    rcases lt_or_gt_of_ne hnekp with hkp | hpk
    · -- w[k] < w[p]: compare w[k] and w[j]!
      have hnekj : w[k]'hk ≠ w[j]'hj := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      rcases lt_or_gt_of_ne hnekj with hkj | hjk
      · -- w[k] < w[j] < w[p] < w[a] => j is Blue4312!
        have hjb : j ∈ blueSet w := mem_blueSet.mpr ⟨hj, Or.inr ⟨hj, a, p, k, hap, by omega, by omega, hkj, hjp, hpa⟩⟩
        have hle_max := le_maxBlue hjb
        have := zz0h (w := w)
        omega
      · -- w[j] < w[k] < w[p] < w[a] => 4321!
        exact h4321 a p k j hap (by omega) (by omega) hj ⟨hjk, hkp, hpa⟩
    · -- w[p] < w[k]: compare w[k] and w[a]!
      have hneka : w[k]'hk ≠ w[a]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      rcases lt_or_gt_of_ne hneka with hka | hak
      · -- w[j] < w[p] < w[k] < w[a] => k = p + 1 is Mid (hence Blue) with w[k] > w[p]!
        have hkb : k ∈ blueSet w := mem_blueSet.mpr ⟨hk, Or.inl ⟨hk, ⟨a, by omega, hka⟩, ⟨j, hj, by omega, by omega⟩⟩⟩
        have hle_max := le_maxBlue hkb
        have hmax_le := zz0h (w := w)
        obtain ⟨_, _, hr, hlt⟩ := zz0d (w := w) (by omega)
        simp only [← hp_def] at hr hlt
        have hkeq : w[k]'hk = w[p + 1]'hr := rfl
        omega
      · -- w[a] < w[k] and w[j] < w[p] < w[a] < w[k] => 3241!
        exact h3241 a p k j hap (by omega) (by omega) hj ⟨hjp, hpa, hak⟩
  -- Therefore c0 MUST equal p + 1!
  have hc0_eq : c0 = p + 1 := by
    by_contra hne'
    have hgt := hgt_after c0 (by omega) hc0
    omega
  subst hc0_eq
  refine ⟨hc0, hc0p, ?_, hgt_after⟩
  refine ⟨hc0, fun j hj1 hj => ?_⟩
  have hgt := hgt_after j hj1 hj
  have hlt1 : w[p + 1]'hc0 < w[p]'hp := hc0p
  exact lt_trans hlt1 hgt

open Classical in
lemma lowPos_eq_of_peak {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (_hne : (blueSet w).Nonempty) :
    lowPos w = if IsMid w (peakIdx w) then peakIdx w + 1 else peakIdx w := by
  rw [mem_setAi] at hw
  obtain ⟨hwP, _, h4321, _⟩ := hw
  have hnd : w.Nodup := PermL_nodup hwP
  by_cases hlt : peakIdx w < maxBlue w
  · obtain ⟨hmeq, hbp, hr, hltv⟩ := zz0d hlt
    have hpm : IsMid w (peakIdx w) := by
      rcases hbp with hm | h4
      · exact hm
      · have hrl := is4312_isRLMin hnd h4321 h4
        have := hrl.2 (peakIdx w + 1) (by omega) hr
        omega
    have hnm_max : ¬ IsMid w (maxBlue w) := by
      intro hm_max
      have hmono := isMid_strictMono hnd h4321 hlt hpm hm_max
      have heqv : w[maxBlue w]'hm_max.1 = w[peakIdx w + 1]'hr := by congr 1
      omega
    rw [hmeq] at hnm_max
    simp only [lowPos, hmeq, if_neg hnm_max, if_pos hpm]
  · have hle := peakIdx_le_maxBlue (w := w)
    have heq : peakIdx w = maxBlue w := by omega
    simp only [lowPos, heq]

lemma maxMidIdx_eq_of_peak_mid {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n)
    (hne : (blueSet w).Nonempty) (hpm : IsMid w (peakIdx w)) :
    maxMidIdx w = peakIdx w := by
  have hm_mem : peakIdx w ∈ midSet w := mem_midSet.mpr ⟨hpm.1, hpm⟩
  have hle1 : peakIdx w ≤ maxMidIdx w := zz0t hm_mem
  have hmax_m := maxMidIdx_mem ⟨peakIdx w, hm_mem⟩
  rw [mem_midSet] at hmax_m
  have hmax_b : maxMidIdx w ∈ blueSet w := mem_blueSet.mpr ⟨hmax_m.1, Or.inl hmax_m.2⟩
  have hle2 : maxMidIdx w ≤ maxBlue w := le_maxBlue hmax_b
  have hle3 := zz0h (w := w)
  by_contra hne_eq
  have heq : maxMidIdx w = peakIdx w + 1 := by omega
  obtain ⟨hp1, hlt, hrl, _⟩ := zz0l hw hne hpm
  -- maxMidIdx w = peakIdx w + 1 is Mid, contradicting IsRLMin w (peakIdx w + 1)!
  obtain ⟨_, _, c, hc, hltc, hcv⟩ := heq ▸ hmax_m.2
  have := hrl.2 c hltc hc
  omega

/-- If `p = peakIdx w` is `Blue4312`, then `p = maxBlue w`, `maxMidIdx w < p`, and `maxMidIdx w`
is a `3`-witness in a `4312` ending at `p`! -/
lemma zz0j {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n)
    (hne : (blueSet w).Nonempty) (hp4 : Is4312 w (peakIdx w)) :
    peakIdx w = maxBlue w ∧
    maxMidIdx w < peakIdx w ∧
    ∃ hm : maxMidIdx w < w.length,
      w[peakIdx w]'hp4.1 < w[maxMidIdx w]'hm ∧
      ∃ a c, ∃ _ha : a < maxMidIdx w, ∃ _hc : maxMidIdx w < c, ∃ _hcp : c < peakIdx w,
        w[c]'(by have := hp4.1; omega) < w[peakIdx w]'hp4.1 ∧
        w[peakIdx w]'hp4.1 < w[maxMidIdx w]'hm ∧
        w[maxMidIdx w]'hm < w[a]'(by omega) := by
  have hw' := hw
  rw [mem_setAi] at hw
  obtain ⟨hwP, h3241, h4321, _⟩ := hw
  have hnd : w.Nodup := PermL_nodup hwP
  set p := peakIdx w with hp_def
  have hp : p < w.length := hp4.1
  have hp_eq : p = maxBlue w := by
    by_contra hne_eq
    have hle := peakIdx_le_maxBlue (w := w)
    obtain ⟨_, _, hr, hlt⟩ := zz0d (w := w) (by omega)
    simp only [← hp_def] at hr hlt
    have hrl := is4312_isRLMin hnd h4321 hp4
    have := hrl.2 (p + 1) (by omega) hr
    omega
  have hne_m : (midSet w).Nonempty := zz06 hne
  set b := maxMidIdx w with hb_def
  have hb_mem : b ∈ midSet w := maxMidIdx_mem hne_m
  rw [mem_midSet] at hb_mem
  have hb : b < w.length := hb_mem.1
  have hbm : IsMid w b := hb_mem.2
  have hb_le : b ≤ p := by
    rw [hp_eq]
    exact le_maxBlue (mem_blueSet.mpr ⟨hb, Or.inl hbm⟩)
  have hb_lt : b < p := by
    by_contra hge
    have heq : b = p := by omega
    exact isMid_not_is4312 h4321 (heq ▸ hbm) hp4
  obtain ⟨_, a0, b0, c0, hab0, hbc0, hcp0, hc0v, hpb0, hb0a0⟩ := hp4
  have hb0_mid : b0 ∈ midSet w :=
    mem_midSet.mpr ⟨by omega, ⟨by omega, ⟨a0, hab0, hb0a0⟩, ⟨c0, by omega, hbc0, by omega⟩⟩⟩
  have hb0_le_b : b0 ≤ b := zz0t hb0_mid
  have hwb_gt_wp : w[p]'hp < w[b]'hb := by
    by_cases heq : b0 = b
    · subst heq; exact hpb0
    · have hmono := isMid_strictMono hnd h4321 (by omega : b0 < b) (mem_midSet.mp hb0_mid).2 hbm
      omega
  -- Show b < p - 1 (otherwise p - 1 = b is blue with w[p-1] > w[p], contradicting p = peakIdx w = maxBlue w!)
  have hb_lt_pred : b + 1 < p := by
    by_contra hge
    have hbeq : b = p - 1 := by omega
    have hle := zz0m hp_eq (by omega)
      (Or.inl (show IsMid w (maxBlue w - 1) by rw [← hp_eq, ← hbeq]; exact hbm)) (by omega)
    have h1 : w[maxBlue w - 1]'(by omega) = w[b]'hb := by congr 1; omega
    have h2 : w[maxBlue w]'(by omega) = w[p]'hp := by congr 1; omega
    omega
  obtain ⟨_, ⟨a, hab, hba⟩, _⟩ := hbm
  -- Inspect index k = p - 1 (b < k < p)!
  set k := p - 1
  have hk : k < w.length := by omega
  have hnekp : w[k]'hk ≠ w[p]'hp := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  rcases lt_or_gt_of_ne hnekp with hkp | hpk
  · -- w[k] < w[p]: k is our witness c!
    exact ⟨hp_eq, hb_lt, hb, hwb_gt_wp, a, k, hab, by omega, by omega, hkp, hwb_gt_wp, hba⟩
  · -- w[p] < w[k]: compare w[k] and w[b]!
    have hnekb : w[k]'hk ≠ w[b]'hb := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    rcases lt_or_gt_of_ne hnekb with hkb | hbk
    · -- w[p] < w[k] < w[b] < w[a] => 4321!
      exact absurd ⟨hpk, hkb, hba⟩ (h4321 a b k p hab (by omega) (by omega) hp)
    · -- w[b] < w[k]: compare w[k] and w[a]!
      have hneka : w[k]'hk ≠ w[a]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      rcases lt_or_gt_of_ne hneka with hka | hak
      · -- w[p] < w[k] < w[a] => k is Mid, contradicting b = maxMidIdx w < k!
        have hkm : k ∈ midSet w := mem_midSet.mpr ⟨hk, ⟨hk, ⟨a, by omega, hka⟩, ⟨p, hp, by omega, hpk⟩⟩⟩
        have := zz0t hkm
        omega
      · -- w[a] < w[k] and w[p] < w[b] < w[a] < w[k] => 3241!
        exact absurd ⟨hwb_gt_wp, hba, hak⟩ (h3241 a b k p hab (by omega) (by omega) hp)

/-- Key ordering property after `lowPos w`:
`lowPos w` is an RL-minimum, and EVERY index `j > lowPos w` has `w[maxMidIdx w] < w[j]`. -/
lemma lowPos_spec {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (hne : (blueSet w).Nonempty) :
    ∃ hlp : lowPos w < w.length, ∃ hm : maxMidIdx w < w.length,
      IsRLMin w (lowPos w) ∧
      w[lowPos w]'hlp < w[maxMidIdx w]'hm ∧
      ∀ j, lowPos w < j → ∀ hj : j < w.length, w[maxMidIdx w]'hm < w[j]'hj := by
  have hw' := hw
  rw [mem_setAi] at hw
  obtain ⟨hwP, _, h4321, _⟩ := hw
  have hnd : w.Nodup := PermL_nodup hwP
  have hlp_eq := lowPos_eq_of_peak hw' hne
  have hpb := (mem_blueSet.mp (zz0k hne)).2
  rcases hpb with hpm | hp4
  · rw [if_pos hpm] at hlp_eq
    have hmm := maxMidIdx_eq_of_peak_mid hw' hne hpm
    obtain ⟨hp1, hlt, hrl, hgt⟩ := zz0l hw' hne hpm
    refine ⟨by omega, by omega, by simpa [hlp_eq] using hrl, ?_, ?_⟩
    · simp only [hlp_eq, hmm]; exact hlt
    · intro j hj1 hj
      simp only [hlp_eq, hmm] at hj1 ⊢
      exact hgt j hj1 hj
  · have hnpm : ¬ IsMid w (peakIdx w) := fun hm => isMid_not_is4312 h4321 hm hp4
    rw [if_neg hnpm] at hlp_eq
    obtain ⟨hp_eq, hb_lt, hb, hwb_gt_wp, a, c, hab, hbc, hcp, hcw, hwpb, hba⟩ :=
      zz0j hw' hne hp4
    have hrl := is4312_isRLMin hnd h4321 hp4
    have hp_lt : peakIdx w < w.length := hp4.1
    refine ⟨by omega, hb, by simpa [hlp_eq] using hrl, by simpa [hlp_eq] using hwb_gt_wp, ?_⟩
    intro j hj1 hj
    rw [hlp_eq] at hj1
    have hj_gt_p : w[peakIdx w]'hp4.1 < w[j]'hj := hrl.2 j hj1 hj
    by_contra hle
    have hne_jb : w[j]'hj ≠ w[maxMidIdx w]'hb := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    -- Then w[c] < w[p] < w[j] < w[maxMidIdx] < w[a], so j is Blue4312, contradicting j > p = maxBlue w!
    have hjb : j ∈ blueSet w := mem_blueSet.mpr
      ⟨hj, Or.inr ⟨hj, a, maxMidIdx w, c, hab, hbc, by omega, by omega, by omega, hba⟩⟩
    have := le_maxBlue hjb
    omega

/-- Deleting `peakIdx w` keeps `w` in `setAi`, preserves all other blue entries, and decreases `|blueSet|` by `1`. -/
lemma zz0p {n : ℕ} {w : List ℕ} (hw : w ∈ setAi (n + 1))
    (hne : (blueSet w).Nonempty) :
    parA w ∈ setAi n ∧
    (∀ i (_hi : i < n), IsBlue (parA w) i ↔ IsBlue w (liftIdx (peakIdx w) i)) ∧
    (blueSet (parA w)).card + 1 = (blueSet w).card := by
  dsimp only [parA]
  have hw' := hw
  rw [mem_setAi] at hw
  obtain ⟨hwP, h3241, h4321, hI⟩ := hw
  have hwlen : w.length = n + 1 := zz04 hwP
  have hnd : w.Nodup := PermL_nodup hwP
  set p := peakIdx w with hp_def
  have hp : p < w.length := peakIdx_lt_length hne
  have hpn : p < n + 1 := by omega
  have hdP : delAt w p ∈ PermL n := delAt_mem_PermL hwP hpn
  have hdlen : (delAt w p).length = n := zz04 hdP
  have hd3241 : Avoids3241 (delAt w p) := delAt_avoids3241 hnd h3241 hp
  have hd4321 : Avoids4321 (delAt w p) := delAt_avoids4321 hnd h4321 hp
  have hpb : IsBlue w p := (mem_blueSet.mp (zz0k hne)).2
  -- First prove n ≥ 2 (since w has a blue entry, hence a 321, so n + 1 ≥ 3)!
  have hn2 : 2 ≤ n := by
    obtain ⟨m, hm⟩ := zz06 hne
    rw [mem_midSet] at hm
    obtain ⟨hm', ⟨a, ha, _⟩, ⟨c, hc, hmc, _⟩⟩ := hm.2
    omega
  -- Prove IsSumIndec (delAt w p)!
  have hdI : IsSumIndec (delAt w p) := by
    refine ⟨by omega, fun k hk0 hkn => ?_⟩
    rw [hdlen] at hkn
    by_contra hall
    push Not at hall
    -- Every i < k has (delAt w p)[i] < k!
    have hlt_k : ∀ i (hi : i < k), (delAt w p)[i]'(by omega) < k := hall
    by_cases hkp : k ≤ p
    · -- All i < k have liftIdx p i = i < p!
      by_cases hwpk : k ≤ w[p]'hp
      · -- Then for all i < k, w[i] < k (since if w[i] > w[p] ≥ k then (delAt w p)[i] = w[i] - 1 ≥ k, contradiction!)
        obtain ⟨i, hi, hge⟩ := hI.2 k hk0 (by omega)
        have hlti := hlt_k i hi
        rw [zz0e (by omega) hp] at hlti
        split_ifs at hlti <;> omega
      · -- w[p] < k: split on whether p is Mid or Blue4312!
        rcases hpb with hpm | hp4
        · -- p is Mid: then w[p + 1] < w[p] < k, and p + 1 > p ≥ k, so at index p ≥ k in delAt w p, value is w[p+1] < k!
          obtain ⟨hp1, hp1_lt, _, _⟩ := zz0l hw' hne hpm
          simp only [← hp_def] at hp1 hp1_lt
          have hval_p : (delAt w p)[p]'(by omega) < k := by
            rw [zz0n hp (le_refl p) (by omega)]
            split_ifs <;> omega
          -- But (delAt w p)[0..k-1] has k distinct values in range k, so all of range k appears before k!
          have hsub : ((delAt w p).take k).toFinset ⊆ range k := by
            intro x hx
            rw [List.mem_toFinset] at hx
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            rw [List.getElem_take, mem_range]
            exact hlt_k i (by simp only [List.length_take, hdlen] at hi; omega)
          have hnd_take : ((delAt w p).take k).Nodup :=
            (List.nodup_append.mp ((List.take_append_drop k (delAt w p)).symm ▸ PermL_nodup hdP)).1
          have hcard : ((delAt w p).take k).toFinset.card = (range k).card := by
            rw [List.toFinset_card_of_nodup hnd_take, List.length_take, hdlen, Finset.card_range]; omega
          have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have hmem_take : (delAt w p)[p]'(by omega) ∈ (delAt w p).take k := by
            rw [← List.mem_toFinset, heq, mem_range]; exact hval_p
          obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hmem_take
          rw [List.getElem_take] at hieq
          have hi_lt : i < k := by simp only [List.length_take, hdlen] at hi; omega
          have := (List.Nodup.getElem_inj_iff (PermL_nodup hdP)).mp hieq
          omega
        · -- p is Blue4312: obtain a < b < c < p with w[c] < w[p] < w[b] < w[a]!
          -- First show every index i ≥ k in delAt w p has (delAt w p)[i] ≥ k!
          have hge_after : ∀ j (hj : j < n), k ≤ j → k ≤ (delAt w p)[j]'(by omega) := by
            intro j hj hkj
            by_contra hltj
            have hsub : ((delAt w p).take k).toFinset ⊆ range k := by
              intro x hx; rw [List.mem_toFinset] at hx
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
              rw [List.getElem_take, mem_range]
              exact hlt_k i (by simp only [List.length_take, hdlen] at hi; omega)
            have hnd_take : ((delAt w p).take k).Nodup :=
              (List.nodup_append.mp ((List.take_append_drop k (delAt w p)).symm ▸ PermL_nodup hdP)).1
            have hcard : ((delAt w p).take k).toFinset.card = (range k).card := by
              rw [List.toFinset_card_of_nodup hnd_take, List.length_take, hdlen, Finset.card_range]; omega
            have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
            have hmem_take : (delAt w p)[j]'(by omega) ∈ (delAt w p).take k := by
              rw [← List.mem_toFinset, heq, mem_range]; omega
            obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hmem_take
            rw [List.getElem_take] at hieq
            have hi_lt : i < k := by simp only [List.length_take, hdlen] at hi; omega
            have := (List.Nodup.getElem_inj_iff (PermL_nodup hdP)).mp hieq
            omega
          -- Every i < k has w[i] ≤ k (since if w[i] > k then (delAt w p)[i] = w[i] - 1 ≥ k!)
          have hwi_le_k : ∀ i (hi : i < k), w[i]'(by omega) ≤ k := by
            intro i hi
            have h1 := hlt_k i hi
            rw [zz0e (by omega) hp] at h1
            split_ifs at h1 <;> omega
          -- Every j with k ≤ j < p has w[j] ≥ k + 1 (since (delAt w p)[j] ≥ k and w[p] < k!)
          have hwj_gt_k : ∀ j (hj : j < p), k ≤ j → k < w[j]'(by omega) := by
            intro j hj hkj
            have h1 := hge_after j (by omega) hkj
            rw [zz0e hj hp] at h1
            split_ifs at h1 <;> omega
          -- Look at a < b < c < p from hp4!
          obtain ⟨_, a, b, c, hab, hbc, hcp, hcv, hpb_v, hba_v⟩ := hp4
          -- Must have c < k (else k ≤ c < p gives w[c] > k > w[p], contradicting hcv)!
          have hck : c < k := by
            by_contra hge
            have := hwj_gt_k c hcp (by omega)
            omega
          -- Now compare k and p!
          by_cases hkeqp : k = p
          · -- k = p: then w[0..p] are ALL ≤ p = k, so k + 1 = p + 1 < n + 1 is a ⊕-split of w!
            obtain ⟨i, hi, hge⟩ := hI.2 (k + 1) (by omega) (by omega)
            by_cases hip : i < p
            · have := hwi_le_k i (by omega); omega
            · have heqi : i = p := by omega
              subst heqi; omega
          · -- k < p: then w[k] > k ≥ w[a] > w[b] > w[p], so (a, b, k, p) is 3241!
            have hwk := hwj_gt_k k (by omega) (le_refl k)
            have hwa := hwi_le_k a (by omega)
            exact h3241 a b k p hab (by omega) (by omega) hp ⟨hpb_v, hba_v, by omega⟩
    · -- k > p:
      by_cases hwpk : w[p]'hp ≤ k
      · -- All i < k + 1 in w have w[i] < k + 1 (a ⊕-split of w at k + 1 < n + 1)!
        obtain ⟨i, hi, hge⟩ := hI.2 (k + 1) (by omega) (by omega)
        by_cases hip : i < p
        · have h1 := hlt_k i (by omega)
          rw [zz0e hip hp] at h1
          split_ifs at h1 <;> omega
        · by_cases hieq : i = p
          · subst hieq; omega
          · have h1 := hlt_k (i - 1) (by omega)
            rw [zz0n hp (by omega) (by omega)] at h1
            have hsub : i - 1 + 1 = i := by omega
            simp only [hsub] at h1
            split_ifs at h1 <;> omega
      · -- w[p] > k: since p is Blue, there is a < p < k with w[a] > w[p] > k, so (delAt w p)[a] = w[a] - 1 ≥ k!
        have hex_a : ∃ a, ∃ ha : a < p, w[p]'hp < w[a]'(by omega) := by
          rcases hpb with ⟨_, ⟨a, ha, hwa⟩, _⟩ | ⟨_, a, b, c, hab, hbc, hcp, _, hpb_v, hba_v⟩
          · exact ⟨a, ha, hwa⟩
          · exact ⟨a, by omega, by omega⟩
        obtain ⟨a, ha, hwa⟩ := hex_a
        have h1 := hlt_k a (by omega)
        rw [zz0e ha hp] at h1
        split_ifs at h1 <;> omega
  -- Now prove IsBlue (delAt w p) i ↔ IsBlue w (liftIdx p i) for all i < n!
  have hblue_iff : ∀ i (hi : i < n), IsBlue (delAt w p) i ↔ IsBlue w (liftIdx p i) := by
    intro i hi
    have hli : liftIdx p i < w.length := by simp only [liftIdx]; split_ifs <;> omega
    constructor
    · -- Forward: deleting cannot create a blue entry!
      rintro (⟨hi', ⟨a, ha, hia⟩, ⟨c, hc, hic, hci⟩⟩ | ⟨hi', a, b, c, hab, hbc, hci, hcv, hib, hba⟩)
      · rw [zz0b hnd hp (by omega) (by omega)] at hia
        rw [zz0b hnd hp (by omega) (by omega)] at hci
        exact Or.inl ⟨hli, ⟨liftIdx p a, zz0a p ha, hia⟩,
          ⟨liftIdx p c, by simp only [liftIdx]; split_ifs <;> omega, zz0a p hic, hci⟩⟩
      · rw [zz0b hnd hp (by omega) (by omega)] at hcv hib hba
        exact Or.inr ⟨hli, liftIdx p a, liftIdx p b, liftIdx p c,
          zz0a p hab, zz0a p hbc, zz0a p hci, hcv, hib, hba⟩
    · -- Backward: every blue entry q = liftIdx p i ≠ p stays blue in delAt w p!
      intro hbq
      set q := liftIdx p i with hq_def
      have hq_mem : q ∈ blueSet w := mem_blueSet.mpr ⟨hli, hbq⟩
      have hq_le : q ≤ maxBlue w := le_maxBlue hq_mem
      have hmax_le : maxBlue w ≤ p + 1 := zz0h
      have hq_ne : q ≠ p := liftIdx_ne p i
      -- Helper to unlift an index x ≠ p back to index in delAt w p!
      let unlift : ℕ → ℕ := fun x => if x < p then x else x - 1
      have hl_un : ∀ x, x ≠ p → x < w.length → liftIdx p (unlift x) = x := by
        intro x hx _; simp only [liftIdx, unlift]; split_ifs <;> omega
      have hun_lt : ∀ x y, x < y → x ≠ p → y ≠ p → unlift x < unlift y := by
        intro x y hxy hx hy; simp only [unlift]; split_ifs <;> omega
      have hun_bd : ∀ x, x ≠ p → x < w.length → unlift x < w.length - 1 := by
        intro x hx hxw; simp only [unlift]; split_ifs <;> omega
      have hun_q : unlift q = i := by simp only [hq_def, liftIdx, unlift]; split_ifs <;> omega
      rcases hbq with hmq | h4q
      · -- q is Mid: show q < p (if q = p + 1, then p is Mid so q is RLMin, impossible!)
        have hqp : q < p := by
          by_contra hge
          have hqeq : q = p + 1 := by omega
          obtain ⟨_, _, hr, hlt⟩ := zz0d (w := w) (by omega)
          simp only [← hp_def] at hr hlt
          have hpm : IsMid w p := by
            rcases hpb with hm | h4
            · exact hm
            · have hrl := is4312_isRLMin hnd h4321 h4
              have := hrl.2 (p + 1) (by omega) hr
              omega
          obtain ⟨_, _, hrl, _⟩ := zz0l hw' hne hpm
          simp only [← hp_def] at hrl
          obtain ⟨_, _, c, hc, hqc, hcq⟩ := hqeq ▸ hmq
          have := hrl.2 c hqc hc
          omega
        have hmq' := hmq
        obtain ⟨_, ⟨a, haq, hqa⟩, ⟨c, hc, hqc, hcq⟩⟩ := hmq
        have hap : a ≠ p := by omega
        -- Check whether c = p!
        by_cases hcp : c = p
        · -- c = p: so w[p] < w[q]! Since q is Mid and q < p, p CANNOT be Mid (by isMid_strictMono), so p is Blue4312!
          subst hcp
          have hp4 : Is4312 w p := by
            rcases hpb with hpm | hp4
            · have := isMid_strictMono hnd h4321 hqp hmq' hpm; omega
            · exact hp4
          -- Check if q = p - 1: impossible since q is blue and w[q] > w[p], contradicting p = peakIdx w = maxBlue w!
          have hq_lt_pred : q + 1 < p := by
            by_contra hge
            have hqeq : q = p - 1 := by omega
            have hp_eq := (zz0j hw' hne hp4).1
            have hle := zz0m hp_eq (by omega)
              (Or.inl (show IsMid w (maxBlue w - 1) by rw [← hp_eq, ← hp_def, ← hqeq]; exact hmq')) (by omega)
            have h1 : w[maxBlue w - 1]'(by omega) = w[q]'hli := by congr 1; omega
            have h2 : w[maxBlue w]'(by omega) = w[p]'hp := by congr 1; omega
            omega
          -- Inspect k = p - 1 (q < k < p)!
          set k := p - 1
          have hk : k < w.length := by omega
          have hnekq : w[k]'hk ≠ w[q]'hli := fun h => by
            have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
          rcases lt_or_gt_of_ne hnekq with hkq | hqk
          · -- w[k] < w[q]: k ≠ p is a right witness for q!
            refine Or.inl ⟨by omega, ⟨unlift a, by rw [← hun_q]; exact hun_lt a q haq hap hq_ne, ?_⟩,
              ⟨unlift k, by have := hun_bd k (by omega) hk; omega,
               by rw [← hun_q]; exact hun_lt q k (by omega) hq_ne (by omega), ?_⟩⟩
            · rw [zz0b hnd hp (by omega) (hun_bd a hap (by omega))]
              simpa [hl_un a hap (by omega), ← hq_def] using hqa
            · rw [zz0b hnd hp (hun_bd k (by omega) hk) (by omega)]
              simpa [hl_un k (by omega) hk, ← hq_def] using hkq
          · -- w[q] < w[k]: compare w[k] and w[a]!
            have hneka : w[k]'hk ≠ w[a]'(by omega) := fun h => by
              have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
            rcases lt_or_gt_of_ne hneka with hka | hak
            · -- w[p] < w[q] < w[k] < w[a]: k = p - 1 is Mid with w[k] > w[p], contradicting peakIdx = p = maxBlue!
              have hkm : IsMid w k := ⟨hk, ⟨a, by omega, hka⟩, ⟨p, hp, by omega, by omega⟩⟩
              have hp_eq := (zz0j hw' hne hp4).1
              have hle := zz0m hp_eq (by omega)
                (Or.inl (show IsMid w (maxBlue w - 1) by rw [← hp_eq, ← hp_def]; exact hkm)) (by omega)
              have h1 : w[maxBlue w - 1]'(by omega) = w[k]'hk := by congr 1; omega
              have h2 : w[maxBlue w]'(by omega) = w[p]'hp := by congr 1; omega
              omega
            · -- w[a] < w[k] and w[p] < w[q] < w[a] < w[k] => 3241!
              exact absurd ⟨hcq, hqa, hak⟩ (h3241 a q k p haq (by omega) (by omega) hp)
        · -- c ≠ p: lift a, c directly!
          refine Or.inl ⟨by omega, ⟨unlift a, by rw [← hun_q]; exact hun_lt a q haq hap hq_ne, ?_⟩,
            ⟨unlift c, by have := hun_bd c hcp hc; omega,
             by rw [← hun_q]; exact hun_lt q c hqc hq_ne hcp, ?_⟩⟩
          · rw [zz0b hnd hp (by omega) (hun_bd a hap (by omega))]
            simpa [hl_un a hap (by omega), ← hq_def] using hqa
          · rw [zz0b hnd hp (hun_bd c hcp hc) (by omega)]
            simpa [hl_un c hcp hc, ← hq_def] using hcq
      · -- q is Blue4312: obtain a < b < c < q with w[c] < w[q] < w[b] < w[a]!
        -- Show p ∉ {a, b, c}!
        obtain ⟨_, a, b, c, hab, hbc, hcq, hcv, hqb, hba⟩ := h4q
        have hap : a ≠ p := by omega
        have hbp : b ≠ p := by omega
        have hcp : c ≠ p := by
          intro heq
          subst heq
          -- If c = p, then p < q ≤ p + 1 => q = p + 1, so w[p+1] < w[p] (since peakIdx = p = maxBlue - 1!),
          -- contradicting hcv : w[p] < w[q]!
          have hqeq : q = p + 1 := by omega
          obtain ⟨_, _, hr, hlt⟩ := zz0d (w := w) (by omega)
          simp only [← hp_def] at hr hlt
          have h1 : w[p + 1]'hr = w[q]'hli := by congr 1; omega
          omega
        refine Or.inr ⟨by omega, unlift a, unlift b, unlift c,
          hun_lt a b hab hap hbp, hun_lt b c hbc hbp hcp,
          by rw [← hun_q]; exact hun_lt c q hcq hcp hq_ne, ?_, ?_, ?_⟩
        · rw [zz0b hnd hp (hun_bd c hcp (by omega)) (by omega)]
          simpa [hl_un c hcp (by omega), ← hq_def] using hcv
        · rw [zz0b hnd hp (by omega) (hun_bd b hbp (by omega))]
          simpa [hl_un b hbp (by omega), ← hq_def] using hqb
        · rw [zz0b hnd hp (hun_bd b hbp (by omega)) (hun_bd a hap (by omega))]
          simpa [hl_un b hbp (by omega), hl_un a hap (by omega)] using hba
  -- Deduce |blueSet (delAt w p)| + 1 = |blueSet w|!
  have hcard : (blueSet (delAt w p)).card + 1 = (blueSet w).card := by
    have hbi : (blueSet w).erase p = (blueSet (delAt w p)).image (liftIdx p) := by
      ext q
      simp only [mem_erase, mem_blueSet, mem_image]
      constructor
      · rintro ⟨hqne, hqw, hqb⟩
        let i := if q < p then q else q - 1
        have hi : i < n := by simp only [i]; split_ifs <;> omega
        have hli : liftIdx p i = q := by simp only [liftIdx, i]; split_ifs <;> omega
        exact ⟨i, ⟨by omega, (hblue_iff i hi).mpr (hli.symm ▸ hqb)⟩, hli⟩
      · rintro ⟨i, ⟨hi, hib⟩, rfl⟩
        rw [hdlen] at hi
        exact ⟨liftIdx_ne p i, by simp only [liftIdx]; split_ifs <;> omega, (hblue_iff i hi).mp hib⟩
    have hinj : Set.InjOn (liftIdx p) (blueSet (delAt w p)) := fun x _ y _ hxy => by
      simp only [liftIdx] at hxy; split_ifs at hxy <;> omega
    have h1 := Finset.card_erase_add_one (zz0k hne)
    rw [← hp_def, hbi, Finset.card_image_of_injOn hinj] at h1
    exact h1
  exact ⟨mem_setAi.mpr ⟨hdP, hd3241, hd4321, hdI⟩, hblue_iff, hcard⟩

/-! ### Section 3B-II: Child insertion, label bijection, surjectivity, and ballot tree on `setAi` -/

def unliftIdx (pos x : ℕ) : ℕ := if x < pos then x else x - 1

lemma zz00 {pos x y : ℕ} (hxy : x < y) (hx : x ≠ pos) (hy : y ≠ pos) :
    unliftIdx pos x < unliftIdx pos y := by
  simp only [unliftIdx]; split_ifs <;> omega

lemma zz07 {pos x n : ℕ} (hx : x ≠ pos) (hxn : x < n + 1) (hpos : pos ≤ n) :
    unliftIdx pos x < n := by
  simp only [unliftIdx]; split_ifs <;> omega

lemma getElem_insAt_ne {w : List ℕ} {v pos x : ℕ}
    (hpos : pos ≤ w.length) (hx : x ≠ pos) (hxl : x < w.length + 1) :
    (insAt w v pos)[x]'(by rw [zz0s hpos]; omega) =
      if v ≤ w[unliftIdx pos x]'(zz07 hx hxl hpos)
      then w[unliftIdx pos x]'(zz07 hx hxl hpos) + 1
      else w[unliftIdx pos x]'(zz07 hx hxl hpos) := by
  by_cases h : x < pos
  · rw [zz09 h hpos]
    simp only [unliftIdx, if_pos h]
  · rw [zz0i (by omega) hxl hpos]
    simp only [unliftIdx, if_neg h]

lemma zz01 {w : List ℕ} {v pos x y : ℕ}
    (hpos : pos ≤ w.length) (hx : x ≠ pos) (hy : y ≠ pos)
    (hxl : x < w.length + 1) (hyl : y < w.length + 1) :
    (insAt w v pos)[x]'(by rw [zz0s hpos]; omega) <
        (insAt w v pos)[y]'(by rw [zz0s hpos]; omega) ↔
      w[unliftIdx pos x]'(zz07 hx hxl hpos) <
        w[unliftIdx pos y]'(zz07 hy hyl hpos) := by
  rw [getElem_insAt_ne hpos hx hxl, getElem_insAt_ne hpos hy hyl]
  set a := w[unliftIdx pos x]'(zz07 hx hxl hpos)
  set b := w[unliftIdx pos y]'(zz07 hy hyl hpos)
  by_cases h1 : v ≤ a <;> by_cases h2 : v ≤ b <;> simp only [h1, h2, ite_true, ite_false] <;> omega

lemma permL_split_ge {m : ℕ} {u : List ℕ} (hu : u ∈ PermL m) {k : ℕ} (hk : k ≤ m)
    (hlt : ∀ i (hi : i < k), u[i]'(by rw [zz04 hu]; omega) < k)
    {j : ℕ} (hj1 : k ≤ j) (hj2 : j < m) :
    k ≤ u[j]'(by rw [zz04 hu]; omega) := by
  have hulen : u.length = m := zz04 hu
  by_contra hltj
  have hsub : (u.take k).toFinset ⊆ range k := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_take, mem_range]
    exact hlt i (by simp only [List.length_take, hulen] at hi; omega)
  have hnd_take : (u.take k).Nodup :=
    (List.nodup_append.mp ((List.take_append_drop k u).symm ▸ PermL_nodup hu)).1
  have hcard : (u.take k).toFinset.card = (range k).card := by
    rw [List.toFinset_card_of_nodup hnd_take, List.length_take, hulen, Finset.card_range]; omega
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hmem_take : u[j]'(by omega) ∈ u.take k := by
    rw [← List.mem_toFinset, heq, mem_range]; omega
  obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hmem_take
  rw [List.getElem_take] at hieq
  have hi_lt : i < k := by simp only [List.length_take, hulen] at hi; omega
  have := (List.Nodup.getElem_inj_iff (PermL_nodup hu)).mp hieq
  omega

/-- Inserting any interior value `0 < v < n` at any position `pos ≤ n` preserves `IsSumIndec`! -/
lemma insAt_isSumIndec {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) (hI : IsSumIndec w)
    {v pos : ℕ} (hv0 : 0 < v) (hvn : v < n) (hpos : pos ≤ n) :
    IsSumIndec (insAt w v pos) := by
  have hwlen : w.length = n := zz04 hw
  have hposw : pos ≤ w.length := by omega
  have huP : insAt w v pos ∈ PermL (n + 1) := insAt_mem_PermL hw (by omega) hpos
  have hulen : (insAt w v pos).length = n + 1 := zz04 huP
  refine ⟨by omega, fun k hk0 hkn => ?_⟩
  rw [hulen] at hkn
  by_contra hall
  push Not at hall
  have hlt_k : ∀ i (hi : i < k), (insAt w v pos)[i]'(by omega) < k := hall
  by_cases hkp : k ≤ pos
  · have hge_pos : k ≤ (insAt w v pos)[pos]'(by omega) :=
      permL_split_ge huP (by omega) hlt_k hkp (by omega)
    rw [getElem_insAt_eq rfl hposw] at hge_pos
    obtain ⟨i, hi, hge⟩ := hI.2 k hk0 (by omega)
    have hlti := hlt_k i hi
    rw [zz09 (by omega) hposw] at hlti
    split_ifs at hlti <;> omega
  · have hlt_pos : (insAt w v pos)[pos]'(by omega) < k := hlt_k pos (by omega)
    rw [getElem_insAt_eq rfl hposw] at hlt_pos
    obtain ⟨i, hi, hge⟩ := hI.2 (k - 1) (by omega) (by omega)
    by_cases hip : i < pos
    · have hlti := hlt_k i (by omega)
      rw [zz09 hip hposw] at hlti
      split_ifs at hlti <;> omega
    · have hlti := hlt_k (i + 1) (by omega)
      rw [zz0i (by omega) (by omega) hposw] at hlti
      simp only [Nat.add_sub_cancel] at hlti
      split_ifs at hlti <;> omega

/-- Universal left-witness lemma: if `w ∈ PermL n` is `⊕`-indecomposable, `0 < v < n`,
`w[pos] < v`, and every `j > pos` has `v ≤ w[j]`, then there is some `a < pos` with `v ≤ w[a]`. -/
lemma exists_left_ge_of_max_lt {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) (hI : IsSumIndec w)
    {v pos : ℕ} (hv0 : 0 < v) (hvn : v < n) (hpos : pos < w.length)
    (hwp : w[pos]'hpos < v)
    (hgt : ∀ j, pos < j → ∀ hj : j < w.length, v ≤ w[j]'hj) :
    ∃ a, ∃ ha : a < pos, v ≤ w[a]'(by omega) := by
  have hwlen : w.length = n := zz04 hw
  by_contra hall
  push Not at hall
  have hpref : ∀ i (hi : i < pos + 1), w[i]'(by omega) < v := by
    intro i hi
    by_cases h : i < pos
    · exact hall i h
    · have heq : i = pos := by omega
      subst heq; exact hwp
  have hsub1 : (w.take (pos + 1)).toFinset ⊆ range v := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_take, mem_range]
    exact hpref i (by simp only [List.length_take, hwlen] at hi; omega)
  have hsub2 : range v ⊆ (w.take (pos + 1)).toFinset := by
    intro x hx
    rw [mem_range] at hx
    have hmem : x ∈ w := (zz02 hw).mpr (by omega)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hip : i < pos + 1 := by
      by_contra hge
      have := hgt i (by omega) hi
      omega
    rw [List.mem_toFinset]
    have hlt : i < (w.take (pos + 1)).length := by simp only [List.length_take, hwlen]; omega
    rw [← List.getElem_take (h := hlt)]
    exact List.getElem_mem hlt
  have hnd_take : (w.take (pos + 1)).Nodup :=
    (List.nodup_append.mp ((List.take_append_drop (pos + 1) w).symm ▸ PermL_nodup hw)).1
  have hcard : pos + 1 = v := by
    have h1 := Finset.card_le_card hsub1
    have h2 := Finset.card_le_card hsub2
    rw [List.toFinset_card_of_nodup hnd_take, List.length_take, hwlen, Finset.card_range] at h1 h2
    omega
  obtain ⟨i, hi, hge⟩ := hI.2 v hv0 (by omega)
  have := hpref i (by omega)
  omega

lemma maxMidIdx_lt_lowPos {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (hne : (blueSet w).Nonempty) :
    maxMidIdx w < lowPos w := by
  have hw' := hw
  rw [mem_setAi] at hw
  obtain ⟨_, _, h4321, _⟩ := hw
  have hlp := lowPos_eq_of_peak hw' hne
  have hpb := (mem_blueSet.mp (zz0k hne)).2
  rcases hpb with hpm | hp4
  · rw [if_pos hpm] at hlp
    have hmm := maxMidIdx_eq_of_peak_mid hw' hne hpm
    omega
  · have hnpm : ¬ IsMid w (peakIdx w) := fun hm => isMid_not_is4312 h4321 hm hp4
    rw [if_neg hnpm] at hlp
    have hlt := (zz0j hw' hne hp4).2.1
    omega

lemma maxBlue_le_lowPos {w : List ℕ} : maxBlue w ≤ lowPos w := by
  simp only [lowPos]; split_ifs <;> omega

lemma maxMidVal_lt_pred_len {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (hne : (blueSet w).Nonempty) :
    ∃ hm : maxMidIdx w < w.length, w[maxMidIdx w]'hm < w.length - 1 := by
  rw [mem_setAi] at hw
  obtain ⟨hwP, _, _, _⟩ := hw
  have hwlen : w.length = n := zz04 hwP
  have hmm := maxMidIdx_mem (zz06 hne)
  rw [mem_midSet] at hmm
  obtain ⟨hm, ⟨a, ha, hlt⟩, _⟩ := hmm.2
  have ha_lt : w[a]'(by omega) < n := (zz02 hwP).mp (List.getElem_mem (by omega))
  exact ⟨hm, by omega⟩

open Classical in
noncomputable def minAfterIdx (w : List ℕ) (pos : ℕ) : ℕ :=
  let S := (range w.length).filter (fun i => pos < i)
  if h : S.Nonempty then (S.image (fun i => w.getD i 0)).min' (h.image _) else w.length - 1

open Classical in
noncomputable def minAfterVal (w : List ℕ) : ℕ := minAfterIdx w (lowPos w)

lemma minAfterIdx_le {w : List ℕ} {pos i : ℕ} (hpi : pos < i) (hi : i < w.length) :
    minAfterIdx w pos ≤ w[i]'hi := by
  have hiS : i ∈ (range w.length).filter (fun j => pos < j) :=
    mem_filter.mpr ⟨mem_range.mpr hi, hpi⟩
  have hne : ((range w.length).filter (fun j => pos < j)).Nonempty := ⟨i, hiS⟩
  unfold minAfterIdx
  rw [dif_pos hne]
  have hmem : w[i]'hi ∈ ((range w.length).filter (fun j => pos < j)).image (fun j => w.getD j 0) := by
    refine mem_image.mpr ⟨i, hiS, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact Finset.min'_le _ _ hmem

lemma le_minAfterIdx {w : List ℕ} {pos v : ℕ} (hv : v ≤ w.length - 1)
    (hall : ∀ i, pos < i → ∀ hi : i < w.length, v ≤ w[i]'hi) :
    v ≤ minAfterIdx w pos := by
  unfold minAfterIdx
  dsimp only
  split_ifs with hne
  · rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨i, hiS, rfl⟩ := mem_image.mp hy
    rw [mem_filter, mem_range] at hiS
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS.1, Option.getD_some]
    exact hall i hiS.2 hiS.1
  · exact hv

lemma minAfterIdx_lt_mem {w : List ℕ} {pos : ℕ} (hlt : minAfterIdx w pos < w.length - 1) :
    ∃ i, pos < i ∧ ∃ hi : i < w.length, w[i]'hi = minAfterIdx w pos := by
  have hne : ((range w.length).filter (fun j => pos < j)).Nonempty := by
    by_contra hempty
    unfold minAfterIdx at hlt
    rw [dif_neg hempty] at hlt
    omega
  have hmem : minAfterIdx w pos ∈
      ((range w.length).filter (fun j => pos < j)).image (fun j => w.getD j 0) := by
    unfold minAfterIdx
    rw [dif_pos hne]
    exact Finset.min'_mem _ _
  obtain ⟨i, hiS, hieq⟩ := mem_image.mp hmem
  rw [mem_filter, mem_range] at hiS
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS.1, Option.getD_some] at hieq
  exact ⟨i, hiS.2, hiS.1, hieq⟩

lemma minAfterIdx_le_pred_len {n : ℕ} {w : List ℕ} (hw : w ∈ PermL n) (pos : ℕ) :
    minAfterIdx w pos ≤ w.length - 1 := by
  have hwlen : w.length = n := zz04 hw
  unfold minAfterIdx
  dsimp only
  split_ifs with hne
  · obtain ⟨i, hiS⟩ := hne
    have hmem : w.getD i 0 ∈
        ((range w.length).filter (fun j => pos < j)).image (fun j => w.getD j 0) :=
      mem_image_of_mem _ hiS
    have hle := Finset.min'_le _ _ hmem
    rw [mem_filter, mem_range] at hiS
    have hval : w.getD i 0 = w[i]'hiS.1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS.1]
    have hlt := (zz02 hw).mp (List.getElem_mem hiS.1)
    exact le_trans hle (by rw [hval]; omega)
  · exact le_refl _

lemma maxMidVal_lt_minAfterVal {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (hne : (blueSet w).Nonempty) :
    ∃ hm : maxMidIdx w < w.length, w[maxMidIdx w]'hm < minAfterVal w := by
  obtain ⟨hlp, hm, _, _, hgt⟩ := lowPos_spec hw hne
  obtain ⟨hm', hlt_pred⟩ := maxMidVal_lt_pred_len hw hne
  refine ⟨hm, ?_⟩
  have hle := le_minAfterIdx (w := w) (pos := lowPos w) (v := w[maxMidIdx w]'hm + 1) (by omega)
    (fun i hi1 hi2 => hgt i hi1 hi2)
  exact hle

/-- Shifting lemma for `minAfterIdx`: inserting `v` at `ins_p ≤ q + 1` where every `i > q` has `v ≤ w[i]`
leaves `(length - 1) - minAfterIdx` unchanged at `q + 1`! -/
lemma minAfterIdx_insAt_shift {w : List ℕ} {v ins_p q : ℕ}
    (hins : ins_p ≤ q + 1) (hq : q < w.length)
    (hge : ∀ i, q < i → ∀ hi : i < w.length, v ≤ w[i]'hi) :
    w.length - minAfterIdx (insAt w v ins_p) (q + 1) = w.length - 1 - minAfterIdx w q := by
  have hinsw : ins_p ≤ w.length := by omega
  have hulen : (insAt w v ins_p).length = w.length + 1 := zz0s hinsw
  by_cases hne : ((range w.length).filter (fun i => q < i)).Nonempty
  · have hneu : ((range (insAt w v ins_p).length).filter (fun j => q + 1 < j)).Nonempty := by
      obtain ⟨i, hi⟩ := hne
      rw [mem_filter, mem_range] at hi
      exact ⟨i + 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩⟩
    have himg : ((range (insAt w v ins_p).length).filter (fun j => q + 1 < j)).image
          (fun j => (insAt w v ins_p).getD j 0) =
        (((range w.length).filter (fun i => q < i)).image (fun i => w.getD i 0)).image (· + 1) := by
      ext y
      simp only [mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        refine ⟨w.getD (j - 1) 0, ⟨j - 1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
        have hju : j < (insAt w v ins_p).length := hj1
        have hjw : j - 1 < w.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hju,
          List.getElem?_eq_getElem hjw, Option.getD_some]
        rw [zz0i (by omega) (by omega) hinsw, if_pos (hge (j - 1) (by omega) hjw)]
      · rintro ⟨x, ⟨i, ⟨hi1, hi2⟩, rfl⟩, rfl⟩
        refine ⟨i + 1, ⟨by omega, by omega⟩, ?_⟩
        have hju : i + 1 < (insAt w v ins_p).length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hju,
          List.getElem?_eq_getElem hi1, Option.getD_some]
        rw [zz0i (by omega) (by omega) hinsw]
        simp only [Nat.add_sub_cancel, if_pos (hge i hi2 hi1)]
    have hmin_u : minAfterIdx (insAt w v ins_p) (q + 1) = minAfterIdx w q + 1 := by
      unfold minAfterIdx
      rw [dif_pos hneu, dif_pos hne]
      have h1 : (((range (insAt w v ins_p).length).filter (fun j => q + 1 < j)).image
            (fun j => (insAt w v ins_p).getD j 0)).min' (hneu.image _) =
          ((((range w.length).filter (fun i => q < i)).image (fun i => w.getD i 0)).image (· + 1)).min'
            ((hne.image _).image _) := by
        congr 1
      rw [h1]
      apply le_antisymm
      · refine Finset.min'_le _ _ ?_
        exact mem_image_of_mem _ (Finset.min'_mem _ _)
      · rw [Finset.le_min'_iff]
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        have := Finset.min'_le _ _ hx
        omega
    rw [hmin_u]
    omega
  · have hneu : ¬ ((range (insAt w v ins_p).length).filter (fun j => q + 1 < j)).Nonempty := by
      rintro ⟨j, hj⟩
      rw [mem_filter, mem_range] at hj
      exact hne ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩⟩
    unfold minAfterIdx
    rw [dif_neg hneu, dif_neg hne, hulen]
    omega

open Classical in
noncomputable def lblA (w : List ℕ) : ℕ :=
  if (blueSet w).Nonempty then
    (w.getD (maxMidIdx w) 0 - w.getD (lowPos w) 0 + 1) + (w.length - 1 - minAfterVal w)
  else w.length - 1

open Classical in
/-- Active value set `Act w ⊆ range w.length` of size `lblA w`. -/
noncomputable def Act (w : List ℕ) : Finset ℕ :=
  if (blueSet w).Nonempty then
    let lv := w.getD (lowPos w) 0
    let mm := w.getD (maxMidIdx w) 0
    let ma := minAfterVal w
    (range w.length).filter (fun v => (lv < v ∧ v ≤ mm + 1) ∨ ma < v)
  else
    (range w.length).filter (fun v => 0 < v)

open Classical in
/-- Insertion position `insPos w v` for `v ∈ Act w`. -/
noncomputable def insPos (w : List ℕ) (v : ℕ) : ℕ :=
  if (blueSet w).Nonempty then
    let lp := lowPos w
    let mm := w.getD (maxMidIdx w) 0
    if v ≤ mm then lp + 1
    else if v = mm + 1 then lp
    else
      let S := (range w.length).filter (fun i => lp < i ∧ w.getD i 0 < v)
      if h : S.Nonempty then S.max' h else w.length
  else
    let S := (range w.length).filter (fun i => w.getD i 0 < v)
    if h : S.Nonempty then S.max' h else w.length

open Classical in
noncomputable def mkChild (w : List ℕ) (v : ℕ) : List ℕ := insAt w v (insPos w v)

lemma card_Act_eq_lblA {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (_hn2 : 2 ≤ n) :
    (Act w).card = lblA w := by
  have hwP : w ∈ PermL n := (mem_setAi.mp hw).1
  have hwlen : w.length = n := zz04 hwP
  by_cases hne : (blueSet w).Nonempty
  · obtain ⟨hlp, hm, _, hlv_mm, _⟩ := lowPos_spec hw hne
    obtain ⟨hm', hmm_ma⟩ := maxMidVal_lt_minAfterVal hw hne
    have hma_le : minAfterVal w ≤ n - 1 := by
      have := minAfterIdx_le_pred_len hwP (lowPos w)
      dsimp only [minAfterVal]
      omega
    have hglp : w.getD (lowPos w) 0 = w[lowPos w]'hlp := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlp]
    have hgmm : w.getD (maxMidIdx w) 0 = w[maxMidIdx w]'hm := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    simp only [Act, lblA, if_pos hne, hglp, hgmm, hwlen]
    set lv := w[lowPos w]'hlp
    set mm := w[maxMidIdx w]'hm
    set ma := minAfterVal w
    have hsplit : (range n).filter (fun v => (lv < v ∧ v ≤ mm + 1) ∨ ma < v) =
        Finset.Ioc lv (mm + 1) ∪ Finset.Ioo ma n := by
      ext v
      simp only [mem_filter, mem_range, Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioo]
      omega
    have hdisj : Disjoint (Finset.Ioc lv (mm + 1)) (Finset.Ioo ma n) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_Ioc] at hv1
      rw [Finset.mem_Ioo] at hv2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.card_Ioc, Nat.card_Ioo]
    omega
  · simp only [Act, lblA, if_neg hne, hwlen]
    have hset : (range n).filter (fun v => 0 < v) = Finset.Ico 1 n := by
      ext v; simp only [mem_filter, mem_range, Finset.mem_Ico]; omega
    rw [hset, Nat.card_Ico]

/-- Unified forward validity for Root and Part 1 (inserting `v` as a new `Mid` peak at `pos`). -/
lemma insAt_mid_valid {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n)
    {v pos : ℕ} (hv0 : 0 < v) (hvn : v < n) (hpos : pos < w.length)
    (hwp : w[pos]'hpos < v)
    (hgt : ∀ j, pos < j → ∀ hj : j < w.length, v ≤ w[j]'hj)
    (hmid_lt : ∀ j, j < pos → IsMid w j → ∀ hj : j < w.length, w[j]'hj < w[pos]'hpos)
    (hnb_ge : ∀ j, pos ≤ j → ¬ IsBlue w j) :
    insAt w v pos ∈ setAi (n + 1) ∧
    peakIdx (insAt w v pos) = pos ∧
    IsMid (insAt w v pos) pos ∧
    lowPos (insAt w v pos) = pos + 1 ∧
    maxMidIdx (insAt w v pos) = pos ∧
    parA (insAt w v pos) = w ∧
    (blueSet (insAt w v pos)).card = (blueSet w).card + 1 ∧
    lblA (insAt w v pos) = (v - w[pos]'hpos + 1) + (n - 1 - minAfterIdx w pos) := by
  have hw' := hw
  rw [mem_setAi] at hw
  obtain ⟨hwP, h3241, h4321, hI⟩ := hw
  have hwlen : w.length = n := zz04 hwP
  have hnd : w.Nodup := PermL_nodup hwP
  have hposw : pos ≤ w.length := by omega
  have huP : insAt w v pos ∈ PermL (n + 1) := insAt_mem_PermL hwP (by omega) (by omega)
  have hulen : (insAt w v pos).length = n + 1 := zz04 huP
  have hupos : (insAt w v pos)[pos]'(by omega) = v := getElem_insAt_eq rfl hposw
  have hupos1 : (insAt w v pos)[pos + 1]'(by omega) = w[pos]'hpos := by
    rw [zz0i (by omega) (by omega) hposw]
    simp only [Nat.add_sub_cancel, if_neg (show ¬(v ≤ w[pos]'hpos) by omega)]
  have hugt_after : ∀ j, pos + 1 < j → ∀ hj : j < n + 1, v < (insAt w v pos)[j]'(by omega) := by
    intro j hj1 hj2
    rw [zz0i (by omega) (by omega) hposw]
    have hge := hgt (j - 1) (by omega) (by omega)
    rw [if_pos hge]; omega
  -- Prove Avoids4321 (insAt w v pos)!
  have hu4321 : Avoids4321 (insAt w v pos) := by
    intro i j k l hij hjk hkl hl ⟨hlk, hkj, hji⟩
    have hln : l < n + 1 := by omega
    by_cases hi : i = pos
    · subst i; have := hugt_after l (by omega) hln; omega
    · by_cases hj : j = pos
      · subst j; have := hugt_after l (by omega) hln; omega
      · by_cases hk : k = pos
        · subst k
          have hl_eq : l = pos + 1 := by
            by_contra hne
            have := hugt_after l (by omega) hln; omega
          subst l
          have hwj_ge : v ≤ w[j]'(by omega) := by
            rw [hupos, zz09 (by omega) hposw] at hkj
            split_ifs at hkj <;> omega
          have hwji : w[j]'(by omega) < w[i]'(by omega) := by
            have h1 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            simpa [unliftIdx, show j < pos by omega, show i < pos by omega] using h1
          have hjm : IsMid w j :=
            ⟨by omega, ⟨i, hij, hwji⟩, ⟨pos, hpos, by omega, by omega⟩⟩
          have := hmid_lt j (by omega) hjm (by omega)
          omega
        · by_cases hl_p : l = pos
          · subst l
            have hlt1 : (insAt w v pos)[pos + 1]'(by omega) < (insAt w v pos)[k]'(by omega) := by omega
            have h1 := (zz01 hposw (by omega) hk (by omega) (by omega)).mp hlt1
            have h2 := (zz01 hposw hk hj (by omega) (by omega)).mp hkj
            have h3 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            exact h4321 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 (by omega : k < pos + 1) hk (by omega))
              (zz07 (by omega) (by omega) hposw) ⟨h1, h2, h3⟩
          · have h1 := (zz01 hposw hl_p hk (by omega) (by omega)).mp hlk
            have h2 := (zz01 hposw hk hj (by omega) (by omega)).mp hkj
            have h3 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            exact h4321 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 hkl hk hl_p)
              (zz07 hl_p (by omega) hposw) ⟨h1, h2, h3⟩
  -- Prove Avoids3241 (insAt w v pos)!
  have hu3241 : Avoids3241 (insAt w v pos) := by
    intro i j k l hij hjk hkl hl ⟨hlj, hji, hik⟩
    have hln : l < n + 1 := by omega
    by_cases hi : i = pos
    · subst i; have := hugt_after l (by omega) hln; omega
    · by_cases hj : j = pos
      · subst j; have := hugt_after l (by omega) hln; omega
      · by_cases hk : k = pos
        · subst k
          have hl_eq : l = pos + 1 := by
            by_contra hne
            have := hugt_after l (by omega) hln; omega
          subst l
          have hwj_gt : w[pos]'hpos < w[j]'(by omega) := by
            rw [hupos1, zz09 (by omega) hposw] at hlj
            split_ifs at hlj <;> omega
          have hwji : w[j]'(by omega) < w[i]'(by omega) := by
            have h1 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            simpa [unliftIdx, show j < pos by omega, show i < pos by omega] using h1
          have hjm : IsMid w j :=
            ⟨by omega, ⟨i, hij, hwji⟩, ⟨pos, hpos, by omega, hwj_gt⟩⟩
          have := hmid_lt j (by omega) hjm (by omega)
          omega
        · by_cases hl_p : l = pos
          · subst l
            have hlt1 : (insAt w v pos)[pos + 1]'(by omega) < (insAt w v pos)[j]'(by omega) := by omega
            have h1 := (zz01 hposw (by omega) hj (by omega) (by omega)).mp hlt1
            have h2 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            have h3 := (zz01 hposw hi hk (by omega) (by omega)).mp hik
            exact h3241 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 (by omega : k < pos + 1) hk (by omega))
              (zz07 (by omega) (by omega) hposw) ⟨h1, h2, h3⟩
          · have h1 := (zz01 hposw hl_p hj (by omega) (by omega)).mp hlj
            have h2 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            have h3 := (zz01 hposw hi hk (by omega) (by omega)).mp hik
            exact h3241 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 hkl hk hl_p)
              (zz07 hl_p (by omega) hposw) ⟨h1, h2, h3⟩
  have huI : IsSumIndec (insAt w v pos) := insAt_isSumIndec hwP hI hv0 hvn (by omega)
  have hu_mem : insAt w v pos ∈ setAi (n + 1) := mem_setAi.mpr ⟨huP, hu3241, hu4321, huI⟩
  -- Show IsMid (insAt w v pos) pos!
  have hmid_pos : IsMid (insAt w v pos) pos := by
    obtain ⟨a, ha, hwa⟩ := exists_left_ge_of_max_lt hwP hI hv0 hvn hpos hwp hgt
    refine ⟨by omega, ⟨a, ha, ?_⟩, ⟨pos + 1, by omega, by omega, by omega⟩⟩
    rw [zz09 ha hposw, if_pos hwa]
    omega
  have hpos_blue : pos ∈ blueSet (insAt w v pos) := mem_blueSet.mpr ⟨by omega, Or.inl hmid_pos⟩
  have hne_u : (blueSet (insAt w v pos)).Nonempty := ⟨pos, hpos_blue⟩
  -- Show NO j > pos is blue in insAt w v pos!
  have hno_blue_gt : ∀ j, pos < j → ¬ IsBlue (insAt w v pos) j := by
    intro j hj
    rintro (⟨hju, ⟨a, haj, hja⟩, ⟨c, hcu, hjc, hcj⟩⟩ | ⟨hju, a, b, c, hab, hbc, hcj, hcv, hjb, hba⟩)
    · by_cases hj1 : j = pos + 1
      · subst j
        have := hugt_after c hjc (by omega); omega
      · have hjv : v < (insAt w v pos)[j]'hju := hugt_after j (by omega) (by omega)
        have ha_ne : a ≠ pos := by intro heq; subst a; omega
        have hc_ne : c ≠ pos := by omega
        have hj_ne : j ≠ pos := by omega
        have h1 := (zz01 hposw hj_ne ha_ne (by omega) (by omega)).mp hja
        have h2 := (zz01 hposw hc_ne hj_ne (by omega) (by omega)).mp hcj
        have hwm : IsMid w (unliftIdx pos j) :=
          ⟨zz07 hj_ne (by omega) hposw,
           ⟨unliftIdx pos a, zz00 haj ha_ne hj_ne, h1⟩,
           ⟨unliftIdx pos c, zz07 hc_ne (by omega) hposw, zz00 hjc hj_ne hc_ne, h2⟩⟩
        exact hnb_ge (unliftIdx pos j) (by simp only [unliftIdx]; split_ifs <;> omega) (Or.inl hwm)
    · by_cases hj1 : j = pos + 1
      · subst j
        have hc_ne : c ≠ pos := by intro heq; subst c; omega
        have hb_ne : b ≠ pos := by omega
        have ha_ne : a ≠ pos := by omega
        have h1 := (zz01 hposw hc_ne (by omega) (by omega) (by omega)).mp hcv
        have h2 := (zz01 hposw (by omega) hb_ne (by omega) (by omega)).mp hjb
        have h3 := (zz01 hposw hb_ne ha_ne (by omega) (by omega)).mp hba
        have hw4 : Is4312 w pos := by
          refine ⟨hpos, unliftIdx pos a, unliftIdx pos b, unliftIdx pos c,
            zz00 hab ha_ne hb_ne, zz00 hbc hb_ne hc_ne,
            ?_, ?_, ?_, h3⟩
          · simp only [unliftIdx]; split_ifs <;> omega
          · simpa [unliftIdx, show ¬(pos + 1 < pos) by omega] using h1
          · simpa [unliftIdx, show ¬(pos + 1 < pos) by omega] using h2
        exact hnb_ge pos (le_refl pos) (Or.inr hw4)
      · have hjv : v < (insAt w v pos)[j]'hju := hugt_after j (by omega) (by omega)
        have ha_ne : a ≠ pos := by intro heq; subst a; omega
        have hb_ne : b ≠ pos := by intro heq; subst b; omega
        have hj_ne : j ≠ pos := by omega
        by_cases hc_p : c = pos
        · subst c
          have hpos1_lt : (insAt w v pos)[pos + 1]'(by omega) < (insAt w v pos)[j]'hju := by omega
          have h1 := (zz01 hposw (by omega) hj_ne (by omega) (by omega)).mp hpos1_lt
          have h2 := (zz01 hposw hj_ne hb_ne (by omega) (by omega)).mp hjb
          have h3 := (zz01 hposw hb_ne ha_ne (by omega) (by omega)).mp hba
          have hw4 : Is4312 w (unliftIdx pos j) :=
            ⟨zz07 hj_ne (by omega) hposw, unliftIdx pos a, unliftIdx pos b, unliftIdx pos (pos + 1),
             zz00 hab ha_ne hb_ne, zz00 (by omega : b < pos + 1) hb_ne (by omega),
             zz00 (by omega : pos + 1 < j) (by omega) hj_ne, h1, h2, h3⟩
          exact hnb_ge (unliftIdx pos j) (by simp only [unliftIdx]; split_ifs <;> omega) (Or.inr hw4)
        · have h1 := (zz01 hposw hc_p hj_ne (by omega) (by omega)).mp hcv
          have h2 := (zz01 hposw hj_ne hb_ne (by omega) (by omega)).mp hjb
          have h3 := (zz01 hposw hb_ne ha_ne (by omega) (by omega)).mp hba
          have hw4 : Is4312 w (unliftIdx pos j) :=
            ⟨zz07 hj_ne (by omega) hposw, unliftIdx pos a, unliftIdx pos b, unliftIdx pos c,
             zz00 hab ha_ne hb_ne, zz00 hbc hb_ne hc_p,
             zz00 hcj hc_p hj_ne, h1, h2, h3⟩
          exact hnb_ge (unliftIdx pos j) (by simp only [unliftIdx]; split_ifs <;> omega) (Or.inr hw4)
  have hmax_u : maxBlue (insAt w v pos) = pos := by
    apply le_antisymm
    · by_contra hgt_m
      have hm_mem := (mem_blueSet.mp (maxBlue_mem hne_u)).2
      exact hno_blue_gt (maxBlue (insAt w v pos)) (by omega) hm_mem
    · exact le_maxBlue hpos_blue
  -- Show peakIdx (insAt w v pos) = pos!
  have hpeak_u : peakIdx (insAt w v pos) = pos := by
    by_contra hne_p
    have hle_p := peakIdx_le_maxBlue (w := insAt w v pos)
    obtain ⟨hmeq, hb_p, hr, hltv⟩ := zz0d (w := insAt w v pos) (by omega)
    have hp_eq : peakIdx (insAt w v pos) = pos - 1 := by omega
    have hup_gt : v < (insAt w v pos)[pos - 1]'(by omega) := by
      have h1 : (insAt w v pos)[peakIdx (insAt w v pos) + 1]'hr = (insAt w v pos)[pos]'(by omega) := by
        congr 1; omega
      have h2 : (insAt w v pos)[peakIdx (insAt w v pos)]'(by omega) = (insAt w v pos)[pos - 1]'(by omega) := by
        congr 1
      omega
    have hwp1_ge : v ≤ w[pos - 1]'(by omega) := by
      rw [zz09 (by omega) hposw] at hup_gt
      split_ifs at hup_gt <;> omega
    rcases hp_eq ▸ hb_p with ⟨_, ⟨a, ha, hlt_a⟩, _⟩ | ⟨_, a, b, c, hab, hbc, hcp1, hcv, hpb, hba⟩
    · have hwa_gt : w[pos - 1]'(by omega) < w[a]'(by omega) := by
        have h1 := (zz01 hposw (by omega : pos - 1 ≠ pos) (by omega : a ≠ pos) (by omega) (by omega)).mp hlt_a
        simpa [unliftIdx, show pos - 1 < pos by omega, show a < pos by omega] using h1
      have hwm : IsMid w (pos - 1) :=
        ⟨by omega, ⟨a, ha, hwa_gt⟩, ⟨pos, hpos, by omega, by omega⟩⟩
      have := hmid_lt (pos - 1) (by omega) hwm (by omega)
      omega
    · have h1 := (zz01 hposw (by omega : c ≠ pos) (by omega : pos - 1 ≠ pos) (by omega) (by omega)).mp hcv
      have h2 := (zz01 hposw (by omega : pos - 1 ≠ pos) (by omega : b ≠ pos) (by omega) (by omega)).mp hpb
      have h3 := (zz01 hposw (by omega : b ≠ pos) (by omega : a ≠ pos) (by omega) (by omega)).mp hba
      have hw4 : Is4312 w (pos - 1) := by
        refine ⟨by omega, a, b, c, hab, hbc, hcp1, ?_, ?_, ?_⟩
        · simpa [unliftIdx, show c < pos by omega, show pos - 1 < pos by omega] using h1
        · simpa [unliftIdx, show pos - 1 < pos by omega, show b < pos by omega] using h2
        · simpa [unliftIdx, show b < pos by omega, show a < pos by omega] using h3
      have hrl := is4312_isRLMin hnd h4321 hw4
      have := hrl.2 pos (by omega) hpos
      omega
  have hlp_u : lowPos (insAt w v pos) = pos + 1 := by
    unfold lowPos
    rw [hmax_u, if_pos hmid_pos]
  have hmm_u : maxMidIdx (insAt w v pos) = pos := by
    have := maxMidIdx_eq_of_peak_mid hu_mem hne_u (hpeak_u.symm ▸ hmid_pos)
    omega
  have hpar_u : parA (insAt w v pos) = w := by
    unfold parA
    rw [hpeak_u, delAt_insAt hposw]
  have hcard_u : (blueSet (insAt w v pos)).card = (blueSet w).card + 1 := by
    have := (zz0p hu_mem hne_u).2.2
    rw [hpar_u] at this; omega
  have hlbl_u : lblA (insAt w v pos) = (v - w[pos]'hpos + 1) + (n - 1 - minAfterIdx w pos) := by
    have hshift := minAfterIdx_insAt_shift (w := w) (v := v) (ins_p := pos) (q := pos)
      (by omega) hpos hgt
    simp only [lblA, if_pos hne_u, hmm_u, hlp_u, minAfterVal, hulen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : pos < (insAt w v pos).length),
      Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : pos + 1 < (insAt w v pos).length),
      Option.getD_some, hupos, hupos1]
    simp only [Nat.add_sub_cancel, hwlen] at hshift ⊢
    omega
  exact ⟨hu_mem, hpeak_u, hmid_pos, hlp_u, hmm_u, hpar_u, hcard_u, hlbl_u⟩

/-- Forward validity for Part 2(i): inserting `v` with `w[lowPos w] < v ≤ w[maxMidIdx w]` at `lowPos w + 1`. -/
lemma insAt_4312_valid {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (hne : (blueSet w).Nonempty)
    {v : ℕ} (hlv : ∀ hlp : lowPos w < w.length, w[lowPos w]'hlp < v)
    (hmm : ∀ hm : maxMidIdx w < w.length, v ≤ w[maxMidIdx w]'hm) :
    let pos := lowPos w + 1
    insAt w v pos ∈ setAi (n + 1) ∧
    peakIdx (insAt w v pos) = pos ∧
    parA (insAt w v pos) = w ∧
    (blueSet (insAt w v pos)).card = (blueSet w).card + 1 ∧
    ∃ hm : maxMidIdx w < w.length,
      lblA (insAt w v pos) = (w[maxMidIdx w]'hm - v + 2) + (n - 1 - minAfterVal w) := by
  dsimp only
  have hw' := hw
  rw [mem_setAi] at hw
  obtain ⟨hwP, h3241, h4321, hI⟩ := hw
  have hwlen : w.length = n := zz04 hwP
  have hnd : w.Nodup := PermL_nodup hwP
  obtain ⟨hlp, hm, hrl_lp, hlv_mm, hgt_lp⟩ := lowPos_spec hw' hne
  obtain ⟨hm', hmm_pred⟩ := maxMidVal_lt_pred_len hw' hne
  have hmm_lt_lp : maxMidIdx w < lowPos w := maxMidIdx_lt_lowPos hw' hne
  have hmax_le_lp : maxBlue w ≤ lowPos w := maxBlue_le_lowPos
  have hlv_v : w[lowPos w]'hlp < v := hlv hlp
  have hv_mm : v ≤ w[maxMidIdx w]'hm := hmm hm
  have hv0 : 0 < v := by omega
  have hvn : v < n := by omega
  set lp := lowPos w with hlp_def
  set mmIdx := maxMidIdx w with hmm_def
  have hlp_val : w[lp]'hlp = w[lowPos w]'hlp := rfl
  have hmm_val : w[mmIdx]'hm = w[maxMidIdx w]'hm := rfl
  have hposw : lp + 1 ≤ w.length := by omega
  have huP : insAt w v (lp + 1) ∈ PermL (n + 1) := insAt_mem_PermL hwP (by omega) (by omega)
  have hulen : (insAt w v (lp + 1)).length = n + 1 := zz04 huP
  have hupos : (insAt w v (lp + 1))[lp + 1]'(by omega) = v := getElem_insAt_eq rfl hposw
  have hulp : (insAt w v (lp + 1))[lp]'(by omega) = w[lp]'hlp := by
    rw [zz09 (by omega) hposw, if_neg (by omega)]
  have humm : (insAt w v (lp + 1))[mmIdx]'(by omega) = w[mmIdx]'hm + 1 := by
    rw [zz09 (by omega) hposw, if_pos hv_mm]
  have hugt_after : ∀ j, lp + 1 < j → ∀ hj : j < n + 1, w[mmIdx]'hm + 1 < (insAt w v (lp + 1))[j]'(by omega) := by
    intro j hj1 hj2
    rw [zz0i hj1 (by omega) hposw]
    have hgt := hgt_lp (j - 1) (by omega) (by omega)
    rw [if_pos (by omega)]; omega
  -- Avoids4321
  have hu4321 : Avoids4321 (insAt w v (lp + 1)) := by
    intro i j k l hij hjk hkl hl ⟨hlk, hkj, hji⟩
    have hln : l < n + 1 := by omega
    by_cases hi : i = lp + 1
    · subst i; have := hugt_after l (by omega) hln; omega
    · by_cases hj : j = lp + 1
      · subst j; have := hugt_after l (by omega) hln; omega
      · by_cases hk : k = lp + 1
        · subst k; have := hugt_after l (by omega) hln; omega
        · by_cases hl_p : l = lp + 1
          · subst l
            have hk_lt_lp : k < lp := by
              by_contra hge
              have hkeq : k = lp := by omega
              subst k; omega
            have hlt1 : (insAt w v (lp + 1))[lp]'(by omega) < (insAt w v (lp + 1))[k]'(by omega) := by omega
            have h1 := (zz01 hposw (by omega : lp ≠ lp + 1) hk (by omega) (by omega)).mp hlt1
            have h2 := (zz01 hposw hk hj (by omega) (by omega)).mp hkj
            have h3 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            exact h4321 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 hk_lt_lp hk (by omega)) (zz07 (by omega) (by omega) hposw) ⟨h1, h2, h3⟩
          · have h1 := (zz01 hposw hl_p hk (by omega) (by omega)).mp hlk
            have h2 := (zz01 hposw hk hj (by omega) (by omega)).mp hkj
            have h3 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            exact h4321 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 hkl hk hl_p) (zz07 hl_p (by omega) hposw) ⟨h1, h2, h3⟩
  -- Avoids3241
  have hu3241 : Avoids3241 (insAt w v (lp + 1)) := by
    intro i j k l hij hjk hkl hl ⟨hlj, hji, hik⟩
    have hln : l < n + 1 := by omega
    by_cases hi : i = lp + 1
    · subst i; have := hugt_after l (by omega) hln; omega
    · by_cases hj : j = lp + 1
      · subst j; have := hugt_after l (by omega) hln; omega
      · by_cases hk : k = lp + 1
        · subst k; have := hugt_after l (by omega) hln; omega
        · by_cases hl_p : l = lp + 1
          · subst l
            have hk_lt_lp : k < lp := by
              by_contra hge
              have hkeq : k = lp := by omega
              subst k; omega
            have hlt1 : (insAt w v (lp + 1))[lp]'(by omega) < (insAt w v (lp + 1))[j]'(by omega) := by omega
            have h1 := (zz01 hposw (by omega : lp ≠ lp + 1) hj (by omega) (by omega)).mp hlt1
            have h2 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            have h3 := (zz01 hposw hi hk (by omega) (by omega)).mp hik
            exact h3241 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 hk_lt_lp hk (by omega)) (zz07 (by omega) (by omega) hposw) ⟨h1, h2, h3⟩
          · have h1 := (zz01 hposw hl_p hj (by omega) (by omega)).mp hlj
            have h2 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            have h3 := (zz01 hposw hi hk (by omega) (by omega)).mp hik
            exact h3241 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 hkl hk hl_p) (zz07 hl_p (by omega) hposw) ⟨h1, h2, h3⟩
  have huI : IsSumIndec (insAt w v (lp + 1)) := insAt_isSumIndec hwP hI hv0 hvn (by omega)
  have hu_mem : insAt w v (lp + 1) ∈ setAi (n + 1) := mem_setAi.mpr ⟨huP, hu3241, hu4321, huI⟩
  -- Witness Is4312 (insAt w v (lp + 1)) (lp + 1)!
  have hmm_mid : IsMid w mmIdx := (mem_midSet.mp (maxMidIdx_mem (zz06 hne))).2
  obtain ⟨_, ⟨a0, ha0_lt, ha0_gt⟩, _⟩ := hmm_mid
  have hua0 : (insAt w v (lp + 1))[a0]'(by omega) = w[a0]'(by omega) + 1 := by
    rw [zz09 (by omega) hposw, if_pos (by omega)]
  have h4_pos : Is4312 (insAt w v (lp + 1)) (lp + 1) :=
    ⟨by omega, a0, mmIdx, lp, ha0_lt, hmm_lt_lp, by omega, by omega, by omega, by omega⟩
  have hpos_blue : lp + 1 ∈ blueSet (insAt w v (lp + 1)) := mem_blueSet.mpr ⟨by omega, Or.inr h4_pos⟩
  have hne_u : (blueSet (insAt w v (lp + 1))).Nonempty := ⟨lp + 1, hpos_blue⟩
  -- No j > lp + 1 is blue!
  have hno_blue_gt : ∀ j, lp + 1 < j → ¬ IsBlue (insAt w v (lp + 1)) j := by
    intro j hj
    rintro (⟨hju, ⟨a, haj, hja⟩, ⟨c, hcu, hjc, hcj⟩⟩ | ⟨hju, a, b, c, hab, hbc, hcj, hcv, hjb, hba⟩)
    · have hjv : w[mmIdx]'hm + 1 < (insAt w v (lp + 1))[j]'hju := hugt_after j hj (by omega)
      have ha_ne : a ≠ lp + 1 := by intro heq; subst a; omega
      have hc_ne : c ≠ lp + 1 := by omega
      have hj_ne : j ≠ lp + 1 := by omega
      have h1 := (zz01 hposw hj_ne ha_ne (by omega) (by omega)).mp hja
      have h2 := (zz01 hposw hc_ne hj_ne (by omega) (by omega)).mp hcj
      have hwm : unliftIdx (lp + 1) j ∈ blueSet w := mem_blueSet.mpr
        ⟨zz07 hj_ne (by omega) hposw,
         Or.inl ⟨zz07 hj_ne (by omega) hposw,
          ⟨unliftIdx (lp + 1) a, zz00 haj ha_ne hj_ne, h1⟩,
          ⟨unliftIdx (lp + 1) c, zz07 hc_ne (by omega) hposw, zz00 hjc hj_ne hc_ne, h2⟩⟩⟩
      have := le_maxBlue hwm
      simp only [unliftIdx, if_neg (show ¬(j < lp + 1) by omega)] at this
      omega
    · have hjv : w[mmIdx]'hm + 1 < (insAt w v (lp + 1))[j]'hju := hugt_after j hj (by omega)
      have ha_ne : a ≠ lp + 1 := by intro heq; subst a; omega
      have hb_ne : b ≠ lp + 1 := by intro heq; subst b; omega
      have hj_ne : j ≠ lp + 1 := by omega
      by_cases hc_p : c = lp + 1
      · subst c
        have hb_lt_lp : b < lp := by
          by_contra hge
          have hbeq : b = lp := by omega
          subst b; omega
        have hlp_lt_j : (insAt w v (lp + 1))[lp]'(by omega) < (insAt w v (lp + 1))[j]'hju := by omega
        have h1 := (zz01 hposw (by omega : lp ≠ lp + 1) hj_ne (by omega) (by omega)).mp hlp_lt_j
        have h2 := (zz01 hposw hj_ne hb_ne (by omega) (by omega)).mp hjb
        have h3 := (zz01 hposw hb_ne ha_ne (by omega) (by omega)).mp hba
        have hw4 : unliftIdx (lp + 1) j ∈ blueSet w := mem_blueSet.mpr
          ⟨zz07 hj_ne (by omega) hposw,
           Or.inr ⟨zz07 hj_ne (by omega) hposw, unliftIdx (lp + 1) a, unliftIdx (lp + 1) b,
            unliftIdx (lp + 1) lp, zz00 hab ha_ne hb_ne,
            zz00 hb_lt_lp hb_ne (by omega),
            zz00 (by omega : lp < j) (by omega) hj_ne, h1, h2, h3⟩⟩
        have := le_maxBlue hw4
        simp only [unliftIdx, if_neg (show ¬(j < lp + 1) by omega)] at this
        omega
      · have h1 := (zz01 hposw hc_p hj_ne (by omega) (by omega)).mp hcv
        have h2 := (zz01 hposw hj_ne hb_ne (by omega) (by omega)).mp hjb
        have h3 := (zz01 hposw hb_ne ha_ne (by omega) (by omega)).mp hba
        have hw4 : unliftIdx (lp + 1) j ∈ blueSet w := mem_blueSet.mpr
          ⟨zz07 hj_ne (by omega) hposw,
           Or.inr ⟨zz07 hj_ne (by omega) hposw, unliftIdx (lp + 1) a, unliftIdx (lp + 1) b,
            unliftIdx (lp + 1) c, zz00 hab ha_ne hb_ne,
            zz00 hbc hb_ne hc_p, zz00 hcj hc_p hj_ne, h1, h2, h3⟩⟩
        have := le_maxBlue hw4
        simp only [unliftIdx, if_neg (show ¬(j < lp + 1) by omega)] at this
        omega
  have hmax_u : maxBlue (insAt w v (lp + 1)) = lp + 1 := by
    apply le_antisymm
    · by_contra hgt_m
      exact hno_blue_gt (maxBlue (insAt w v (lp + 1))) (by omega) (mem_blueSet.mp (maxBlue_mem hne_u)).2
    · exact le_maxBlue hpos_blue
  have hpeak_u : peakIdx (insAt w v (lp + 1)) = lp + 1 := by
    by_contra hne_p
    have hle_p := peakIdx_le_maxBlue (w := insAt w v (lp + 1))
    obtain ⟨hmeq, _, hr, hltv⟩ := zz0d (w := insAt w v (lp + 1)) (by omega)
    have h1 : (insAt w v (lp + 1))[peakIdx (insAt w v (lp + 1)) + 1]'hr =
        (insAt w v (lp + 1))[lp + 1]'(by omega) := by congr 1; omega
    have h2 : (insAt w v (lp + 1))[peakIdx (insAt w v (lp + 1))]'(by omega) =
        (insAt w v (lp + 1))[lp]'(by omega) := by congr 1; omega
    omega
  have hlp_u : lowPos (insAt w v (lp + 1)) = lp + 1 := by
    unfold lowPos
    rw [hmax_u, if_neg (fun hm' => isMid_not_is4312 hu4321 hm' h4_pos)]
  -- Show maxMidIdx (insAt w v (lp + 1)) = mmIdx!
  have hmm_u_mid : IsMid (insAt w v (lp + 1)) mmIdx :=
    ⟨by omega, ⟨a0, ha0_lt, by omega⟩, ⟨lp, by omega, hmm_lt_lp, by omega⟩⟩
  have hmm_u : maxMidIdx (insAt w v (lp + 1)) = mmIdx := by
    apply le_antisymm
    · have hm_mem := maxMidIdx_mem ⟨mmIdx, mem_midSet.mpr ⟨by omega, hmm_u_mid⟩⟩
      rw [mem_midSet] at hm_mem
      set q := maxMidIdx (insAt w v (lp + 1))
      have hq_le_max : q ≤ lp + 1 := by
        rw [← hmax_u]; exact le_maxBlue (mem_blueSet.mpr ⟨hm_mem.1, Or.inl hm_mem.2⟩)
      have hq_ne_pos : q ≠ lp + 1 := by
        intro heq
        have hm2 := hm_mem.2
        rw [heq] at hm2
        exact isMid_not_is4312 hu4321 hm2 h4_pos
      have hq_ne_lp : q ≠ lp := by
        intro heq
        have hm2 := hm_mem.2
        rw [heq] at hm2
        obtain ⟨_, _, c, hcu, hlpc, hcl⟩ := hm2
        by_cases hc1 : c = lp + 1
        · subst c; omega
        · have := hugt_after c (by omega) (by omega); omega
      have hq_lt_lp : q < lp := by omega
      obtain ⟨_, ⟨a, haq, hqa⟩, ⟨c, hcu, hqc, hcq⟩⟩ := hm_mem.2
      have ha_ne : a ≠ lp + 1 := by omega
      have hq_ne : q ≠ lp + 1 := by omega
      have h1 := (zz01 hposw hq_ne ha_ne (by omega) (by omega)).mp hqa
      have hwm_q : IsMid w q := by
        by_cases hc1 : c = lp + 1
        · subst c
          have hlp_lt_q : (insAt w v (lp + 1))[lp]'(by omega) < (insAt w v (lp + 1))[q]'hm_mem.1 := by omega
          have h2 := (zz01 hposw (by omega : lp ≠ lp + 1) hq_ne (by omega) (by omega)).mp hlp_lt_q
          refine ⟨by omega, ⟨a, haq, ?_⟩, ⟨lp, hlp, hq_lt_lp, ?_⟩⟩
          · simpa [unliftIdx, show q < lp + 1 by omega, show a < lp + 1 by omega] using h1
          · simpa [unliftIdx, show lp < lp + 1 by omega, show q < lp + 1 by omega] using h2
        · have h2 := (zz01 hposw hc1 hq_ne (by omega) (by omega)).mp hcq
          refine ⟨by omega, ⟨a, haq, ?_⟩, ⟨unliftIdx (lp + 1) c, zz07 hc1 (by omega) hposw,
            ?_, ?_⟩⟩
          · simpa [unliftIdx, show q < lp + 1 by omega, show a < lp + 1 by omega] using h1
          · have := zz00 hqc hq_ne hc1
            simpa [unliftIdx, show q < lp + 1 by omega] using this
          · simpa [unliftIdx, show q < lp + 1 by omega] using h2
      have := zz0t (mem_midSet.mpr ⟨by omega, hwm_q⟩)
      omega
    · exact zz0t (mem_midSet.mpr ⟨by omega, hmm_u_mid⟩)
  have hpar_u : parA (insAt w v (lp + 1)) = w := by
    unfold parA
    rw [hpeak_u, delAt_insAt hposw]
  have hcard_u : (blueSet (insAt w v (lp + 1))).card = (blueSet w).card + 1 := by
    have := (zz0p hu_mem hne_u).2.2
    rw [hpar_u] at this; omega
  have hlbl_u : lblA (insAt w v (lp + 1)) = (w[mmIdx]'hm - v + 2) + (n - 1 - minAfterVal w) := by
    have hshift := minAfterIdx_insAt_shift (w := w) (v := v) (ins_p := lp + 1) (q := lp)
      (le_refl _) hlp (fun i hi1 hi2 => by have := hgt_lp i hi1 hi2; omega)
    simp only [lblA, if_pos hne_u, hmm_u, hlp_u, minAfterVal, hulen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : mmIdx < (insAt w v (lp + 1)).length),
      Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : lp + 1 < (insAt w v (lp + 1)).length),
      Option.getD_some, humm, hupos]
    simp only [Nat.add_sub_cancel, hwlen, ← hlp_def] at hshift ⊢
    omega
  exact ⟨hu_mem, hpeak_u, hpar_u, hcard_u, hm, hlbl_u⟩

/-- Forward validity for Part 2(ii): inserting `v = w[maxMidIdx w] + 1` at `lowPos w`. -/
lemma insAt_mm1_valid {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (hne : (blueSet w).Nonempty)
    (hm : maxMidIdx w < w.length) :
    let v := w[maxMidIdx w]'hm + 1
    let pos := lowPos w
    insAt w v pos ∈ setAi (n + 1) ∧
    peakIdx (insAt w v pos) = pos ∧
    parA (insAt w v pos) = w ∧
    (blueSet (insAt w v pos)).card = (blueSet w).card + 1 ∧
    lblA (insAt w v pos) = lblA w + 1 := by
  dsimp only
  have hw' := hw
  rw [mem_setAi] at hw
  obtain ⟨hwP, h3241, h4321, hI⟩ := hw
  have hwlen : w.length = n := zz04 hwP
  have hnd : w.Nodup := PermL_nodup hwP
  obtain ⟨hlp, _, hrl_lp, hlv_mm, hgt_lp⟩ := lowPos_spec hw' hne
  obtain ⟨_, hmm_pred⟩ := maxMidVal_lt_pred_len hw' hne
  have hmm_lt_lp : maxMidIdx w < lowPos w := maxMidIdx_lt_lowPos hw' hne
  have hmax_le_lp : maxBlue w ≤ lowPos w := maxBlue_le_lowPos
  set lp := lowPos w with hlp_def
  set mmIdx := maxMidIdx w with hmm_def
  have hlp_val : w[lp]'hlp = w[lowPos w]'hlp := rfl
  have hmm_val : w[mmIdx]'hm = w[maxMidIdx w]'hm := rfl
  set v := w[mmIdx]'hm + 1 with hv_def
  have hv0 : 0 < v := by omega
  have hvn : v < n := by omega
  have hposw : lp ≤ w.length := by omega
  have huP : insAt w v lp ∈ PermL (n + 1) := insAt_mem_PermL hwP (by omega) (by omega)
  have hulen : (insAt w v lp).length = n + 1 := zz04 huP
  have hupos : (insAt w v lp)[lp]'(by omega) = v := getElem_insAt_eq rfl hposw
  have hupos1 : (insAt w v lp)[lp + 1]'(by omega) = w[lp]'hlp := by
    rw [zz0i (by omega) (by omega) hposw]
    simp only [Nat.add_sub_cancel, if_neg (show ¬(v ≤ w[lp]'hlp) by omega)]
  have hugt_after : ∀ j, lp + 1 < j → ∀ hj : j < n + 1, v < (insAt w v lp)[j]'(by omega) := by
    intro j hj1 hj2
    rw [zz0i (by omega) (by omega) hposw]
    have hgt := hgt_lp (j - 1) (by omega) (by omega)
    rw [if_pos (by omega)]; omega
  have hmm_mid : IsMid w mmIdx := (mem_midSet.mp (maxMidIdx_mem (zz06 hne))).2
  -- Helper: any Mid j of w satisfies w[j] ≤ w[mmIdx]
  have hmid_le_mm : ∀ j, IsMid w j → ∀ hj : j < w.length, w[j]'hj ≤ w[mmIdx]'hm := by
    intro j hjm hj
    have hle := zz0t (mem_midSet.mpr ⟨hj, hjm⟩)
    rw [← hmm_def] at hle
    by_cases heq : j = mmIdx
    · subst j; exact le_refl _
    · exact le_of_lt (isMid_strictMono hnd h4321 (by omega) hjm hmm_mid)
  -- Avoids4321
  have hu4321 : Avoids4321 (insAt w v lp) := by
    intro i j k l hij hjk hkl hl ⟨hlk, hkj, hji⟩
    have hln : l < n + 1 := by omega
    by_cases hi : i = lp
    · subst i; have := hugt_after l (by omega) hln; omega
    · by_cases hj : j = lp
      · subst j; have := hugt_after l (by omega) hln; omega
      · by_cases hk : k = lp
        · subst k
          have hl_eq : l = lp + 1 := by
            by_contra hne'; have := hugt_after l (by omega) hln; omega
          subst l
          have hwj_ge : v ≤ w[j]'(by omega) := by
            rw [hupos, zz09 (by omega) hposw] at hkj
            split_ifs at hkj <;> omega
          have hwji : w[j]'(by omega) < w[i]'(by omega) := by
            have h1 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            simpa [unliftIdx, show j < lp by omega, show i < lp by omega] using h1
          have hjm : IsMid w j :=
            ⟨by omega, ⟨i, hij, hwji⟩, ⟨lp, hlp, by omega, by omega⟩⟩
          have := hmid_le_mm j hjm (by omega)
          omega
        · by_cases hl_p : l = lp
          · subst l
            have hlt1 : (insAt w v lp)[lp + 1]'(by omega) < (insAt w v lp)[k]'(by omega) := by omega
            have h1 := (zz01 hposw (by omega) hk (by omega) (by omega)).mp hlt1
            have h2 := (zz01 hposw hk hj (by omega) (by omega)).mp hkj
            have h3 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            exact h4321 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 (by omega : k < lp + 1) hk (by omega))
              (zz07 (by omega) (by omega) hposw) ⟨h1, h2, h3⟩
          · have h1 := (zz01 hposw hl_p hk (by omega) (by omega)).mp hlk
            have h2 := (zz01 hposw hk hj (by omega) (by omega)).mp hkj
            have h3 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            exact h4321 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 hkl hk hl_p)
              (zz07 hl_p (by omega) hposw) ⟨h1, h2, h3⟩
  -- Avoids3241
  have hu3241 : Avoids3241 (insAt w v lp) := by
    intro i j k l hij hjk hkl hl ⟨hlj, hji, hik⟩
    have hln : l < n + 1 := by omega
    by_cases hi : i = lp
    · subst i; have := hugt_after l (by omega) hln; omega
    · by_cases hj : j = lp
      · subst j; have := hugt_after l (by omega) hln; omega
      · by_cases hk : k = lp
        · subst k
          have hl_eq : l = lp + 1 := by
            by_contra hne'; have := hugt_after l (by omega) hln; omega
          subst l
          have hwi_lt : w[i]'(by omega) < v := by
            rw [hupos, zz09 (by omega) hposw] at hik
            split_ifs at hik <;> omega
          have hwj_gt : w[lp]'hlp < w[j]'(by omega) := by
            rw [hupos1, zz09 (by omega) hposw] at hlj
            split_ifs at hlj <;> omega
          have hwji : w[j]'(by omega) < w[i]'(by omega) := by
            have h1 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            simpa [unliftIdx, show j < lp by omega, show i < lp by omega] using h1
          have hjm : IsMid w j :=
            ⟨by omega, ⟨i, hij, hwji⟩, ⟨lp, hlp, by omega, hwj_gt⟩⟩
          have hj_le_mm : j ≤ mmIdx := by
            have := zz0t (mem_midSet.mpr ⟨by omega, hjm⟩); omega
          have hj_lt_mm : j < mmIdx := by
            by_contra hge
            have hjeq : j = mmIdx := by omega
            subst j; omega
          have hne_i_mm : w[i]'(by omega) ≠ w[mmIdx]'hm := fun h => by
            have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
          exact h3241 i j mmIdx lp hij hj_lt_mm hmm_lt_lp hlp ⟨hwj_gt, hwji, by omega⟩
        · by_cases hl_p : l = lp
          · subst l
            have hlt1 : (insAt w v lp)[lp + 1]'(by omega) < (insAt w v lp)[j]'(by omega) := by omega
            have h1 := (zz01 hposw (by omega) hj (by omega) (by omega)).mp hlt1
            have h2 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            have h3 := (zz01 hposw hi hk (by omega) (by omega)).mp hik
            exact h3241 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 (by omega : k < lp + 1) hk (by omega))
              (zz07 (by omega) (by omega) hposw) ⟨h1, h2, h3⟩
          · have h1 := (zz01 hposw hl_p hj (by omega) (by omega)).mp hlj
            have h2 := (zz01 hposw hj hi (by omega) (by omega)).mp hji
            have h3 := (zz01 hposw hi hk (by omega) (by omega)).mp hik
            exact h3241 _ _ _ _ (zz00 hij hi hj) (zz00 hjk hj hk)
              (zz00 hkl hk hl_p)
              (zz07 hl_p (by omega) hposw) ⟨h1, h2, h3⟩
  have huI : IsSumIndec (insAt w v lp) := insAt_isSumIndec hwP hI hv0 hvn (by omega)
  have hu_mem : insAt w v lp ∈ setAi (n + 1) := mem_setAi.mpr ⟨huP, hu3241, hu4321, huI⟩
  -- Witness IsMid (insAt w v lp) lp!
  obtain ⟨_, ⟨a0, ha0_lt, ha0_gt⟩, _⟩ := hmm_mid
  have hua0 : (insAt w v lp)[a0]'(by omega) = w[a0]'(by omega) + 1 := by
    rw [zz09 (by omega) hposw, if_pos (by omega)]
  have hmid_lp : IsMid (insAt w v lp) lp :=
    ⟨by omega, ⟨a0, by omega, by omega⟩, ⟨lp + 1, by omega, by omega, by omega⟩⟩
  have hlp_blue : lp ∈ blueSet (insAt w v lp) := mem_blueSet.mpr ⟨by omega, Or.inl hmid_lp⟩
  have hne_u : (blueSet (insAt w v lp)).Nonempty := ⟨lp, hlp_blue⟩
  -- No j > lp + 1 is blue in insAt w v lp!
  have hno_blue_gt : ∀ j, lp + 1 < j → ¬ IsBlue (insAt w v lp) j := by
    intro j hj
    rintro (⟨hju, ⟨a, haj, hja⟩, ⟨c, hcu, hjc, hcj⟩⟩ | ⟨hju, a, b, c, hab, hbc, hcj, hcv, hjb, hba⟩)
    · have hjv : v < (insAt w v lp)[j]'hju := hugt_after j hj (by omega)
      have ha_ne : a ≠ lp := by intro heq; subst a; omega
      have hc_ne : c ≠ lp := by omega
      have hj_ne : j ≠ lp := by omega
      have h1 := (zz01 hposw hj_ne ha_ne (by omega) (by omega)).mp hja
      have h2 := (zz01 hposw hc_ne hj_ne (by omega) (by omega)).mp hcj
      have hwm : unliftIdx lp j ∈ blueSet w := mem_blueSet.mpr
        ⟨zz07 hj_ne (by omega) hposw,
         Or.inl ⟨zz07 hj_ne (by omega) hposw,
          ⟨unliftIdx lp a, zz00 haj ha_ne hj_ne, h1⟩,
          ⟨unliftIdx lp c, zz07 hc_ne (by omega) hposw, zz00 hjc hj_ne hc_ne, h2⟩⟩⟩
      have := le_maxBlue hwm
      simp only [unliftIdx, if_neg (show ¬(j < lp) by omega)] at this
      omega
    · have hjv : v < (insAt w v lp)[j]'hju := hugt_after j hj (by omega)
      have ha_ne : a ≠ lp := by intro heq; subst a; omega
      have hb_ne : b ≠ lp := by intro heq; subst b; omega
      have hj_ne : j ≠ lp := by omega
      by_cases hc_p : c = lp
      · subst c
        have hlp1_lt_j : (insAt w v lp)[lp + 1]'(by omega) < (insAt w v lp)[j]'hju := by omega
        have h1 := (zz01 hposw (by omega : lp + 1 ≠ lp) hj_ne (by omega) (by omega)).mp hlp1_lt_j
        have h2 := (zz01 hposw hj_ne hb_ne (by omega) (by omega)).mp hjb
        have h3 := (zz01 hposw hb_ne ha_ne (by omega) (by omega)).mp hba
        have hw4 : unliftIdx lp j ∈ blueSet w := mem_blueSet.mpr
          ⟨zz07 hj_ne (by omega) hposw,
           Or.inr ⟨zz07 hj_ne (by omega) hposw, unliftIdx lp a, unliftIdx lp b,
            unliftIdx lp (lp + 1), zz00 hab ha_ne hb_ne,
            zz00 (by omega : b < lp + 1) hb_ne (by omega),
            zz00 (by omega : lp + 1 < j) (by omega) hj_ne, h1, h2, h3⟩⟩
        have := le_maxBlue hw4
        simp only [unliftIdx, if_neg (show ¬(j < lp) by omega)] at this
        omega
      · have h1 := (zz01 hposw hc_p hj_ne (by omega) (by omega)).mp hcv
        have h2 := (zz01 hposw hj_ne hb_ne (by omega) (by omega)).mp hjb
        have h3 := (zz01 hposw hb_ne ha_ne (by omega) (by omega)).mp hba
        have hw4 : unliftIdx lp j ∈ blueSet w := mem_blueSet.mpr
          ⟨zz07 hj_ne (by omega) hposw,
           Or.inr ⟨zz07 hj_ne (by omega) hposw, unliftIdx lp a, unliftIdx lp b,
            unliftIdx lp c, zz00 hab ha_ne hb_ne,
            zz00 hbc hb_ne hc_p, zz00 hcj hc_p hj_ne, h1, h2, h3⟩⟩
        have := le_maxBlue hw4
        simp only [unliftIdx, if_neg (show ¬(j < lp) by omega)] at this
        omega
  have hmax_le : maxBlue (insAt w v lp) ≤ lp + 1 := by
    by_contra hgt_m
    exact hno_blue_gt (maxBlue (insAt w v lp)) (by omega) (mem_blueSet.mp (maxBlue_mem hne_u)).2
  have hmax_ge : lp ≤ maxBlue (insAt w v lp) := le_maxBlue hlp_blue
  -- Show peakIdx (insAt w v lp) = lp!
  have hpeak_u : peakIdx (insAt w v lp) = lp := by
    by_cases hmax_eq : maxBlue (insAt w v lp) = lp + 1
    · have hle_p := peakIdx_le_maxBlue (w := insAt w v lp)
      have hge_p := zz0h (w := insAt w v lp)
      by_contra hne_p
      have hpeq : peakIdx (insAt w v lp) = maxBlue (insAt w v lp) := by omega
      have hle := zz0m hpeq (by omega)
        (show IsBlue (insAt w v lp) (maxBlue (insAt w v lp) - 1) by
          rw [hmax_eq]; exact Or.inl hmid_lp) (by omega)
      have h1 : (insAt w v lp)[maxBlue (insAt w v lp) - 1]'(by omega) = (insAt w v lp)[lp]'(by omega) := by
        congr 1; omega
      have h2 : (insAt w v lp)[maxBlue (insAt w v lp)]'(by omega) = (insAt w v lp)[lp + 1]'(by omega) := by
        congr 1
      omega
    · have hmax_lp : maxBlue (insAt w v lp) = lp := by omega
      by_contra hne_p
      have hle_p := peakIdx_le_maxBlue (w := insAt w v lp)
      obtain ⟨hmeq, hb_p, hr, hltv⟩ := zz0d (w := insAt w v lp) (by omega)
      have hp_eq : peakIdx (insAt w v lp) = lp - 1 := by omega
      have hup_gt : v < (insAt w v lp)[lp - 1]'(by omega) := by
        have h1 : (insAt w v lp)[peakIdx (insAt w v lp) + 1]'hr = (insAt w v lp)[lp]'(by omega) := by
          congr 1; omega
        have h2 : (insAt w v lp)[peakIdx (insAt w v lp)]'(by omega) = (insAt w v lp)[lp - 1]'(by omega) := by
          congr 1
        omega
      have hwp1_ge : v ≤ w[lp - 1]'(by omega) := by
        rw [zz09 (by omega) hposw] at hup_gt
        split_ifs at hup_gt <;> omega
      rcases hp_eq ▸ hb_p with ⟨_, ⟨a, ha, hlt_a⟩, _⟩ | ⟨_, a, b, c, hab, hbc, hcp1, hcv, hpb, hba⟩
      · have hwa_gt : w[lp - 1]'(by omega) < w[a]'(by omega) := by
          have h1 := (zz01 hposw (by omega : lp - 1 ≠ lp) (by omega : a ≠ lp) (by omega) (by omega)).mp hlt_a
          simpa [unliftIdx, show lp - 1 < lp by omega, show a < lp by omega] using h1
        have hwm : IsMid w (lp - 1) :=
          ⟨by omega, ⟨a, ha, hwa_gt⟩, ⟨lp, hlp, by omega, by omega⟩⟩
        have := hmid_le_mm (lp - 1) hwm (by omega)
        omega
      · have h1 := (zz01 hposw (by omega : c ≠ lp) (by omega : lp - 1 ≠ lp) (by omega) (by omega)).mp hcv
        have h2 := (zz01 hposw (by omega : lp - 1 ≠ lp) (by omega : b ≠ lp) (by omega) (by omega)).mp hpb
        have h3 := (zz01 hposw (by omega : b ≠ lp) (by omega : a ≠ lp) (by omega) (by omega)).mp hba
        have hw4 : Is4312 w (lp - 1) := by
          refine ⟨by omega, a, b, c, hab, hbc, hcp1, ?_, ?_, ?_⟩
          · simpa [unliftIdx, show c < lp by omega, show lp - 1 < lp by omega] using h1
          · simpa [unliftIdx, show lp - 1 < lp by omega, show b < lp by omega] using h2
          · simpa [unliftIdx, show b < lp by omega, show a < lp by omega] using h3
        have hrl := is4312_isRLMin hnd h4321 hw4
        have := hrl.2 lp (by omega) hlp
        omega
  have hlp_u : lowPos (insAt w v lp) = lp + 1 := by
    rw [lowPos_eq_of_peak hu_mem hne_u, hpeak_u, if_pos hmid_lp]
  have hmm_u : maxMidIdx (insAt w v lp) = lp := by
    have := maxMidIdx_eq_of_peak_mid hu_mem hne_u (hpeak_u.symm ▸ hmid_lp)
    omega
  have hpar_u : parA (insAt w v lp) = w := by
    unfold parA
    rw [hpeak_u, delAt_insAt hposw]
  have hcard_u : (blueSet (insAt w v lp)).card = (blueSet w).card + 1 := by
    have := (zz0p hu_mem hne_u).2.2
    rw [hpar_u] at this; omega
  have hlbl_u : lblA (insAt w v lp) = lblA w + 1 := by
    have hshift := minAfterIdx_insAt_shift (w := w) (v := v) (ins_p := lp) (q := lp)
      (by omega) hlp (fun i hi1 hi2 => by have := hgt_lp i hi1 hi2; omega)
    simp only [lblA, if_pos hne_u, if_pos hne, hmm_u, hlp_u, minAfterVal, hulen, hwlen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : lp < (insAt w v lp).length),
      Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : lp + 1 < (insAt w v lp).length),
      Option.getD_some, hupos, hupos1,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show maxMidIdx w < w.length from hm),
      Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show lowPos w < w.length from hlp),
      Option.getD_some]
    simp only [Nat.add_sub_cancel, hwlen, ← hlp_def] at hshift ⊢
    omega
  exact ⟨hu_mem, hpeak_u, hpar_u, hcard_u, hlbl_u⟩

/-- Combined specification of `mkChild w v` for `v ∈ Act w`, plus injectivity of `v ↦ lblA (mkChild w v)`. -/
lemma mkChild_spec_and_inj {n : ℕ} {w : List ℕ} (hw : w ∈ setAi n) (hn2 : 2 ≤ n) :
    (∀ v ∈ Act w,
      mkChild w v ∈ setAi (n + 1) ∧
      parA (mkChild w v) = w ∧
      (blueSet (mkChild w v)).card = (blueSet w).card + 1 ∧
      2 ≤ lblA (mkChild w v) ∧ lblA (mkChild w v) < lblA w + 2) ∧
    Set.InjOn (fun v => lblA (mkChild w v)) (Act w) := by
  have hwP : w ∈ PermL n := (mem_setAi.mp hw).1
  have hwlen : w.length = n := zz04 hwP
  have hnd : w.Nodup := PermL_nodup hwP
  have h4321 : Avoids4321 w := (mem_setAi.mp hw).2.2.1
  by_cases hne : (blueSet w).Nonempty
  · -- Non-root case: split Act w into Part 2(i), Part 2(ii), and Part 1!
    obtain ⟨hlp, hm, _, hlv_mm, hgt_lp⟩ := lowPos_spec hw hne
    obtain ⟨_, hmm_ma⟩ := maxMidVal_lt_minAfterVal hw hne
    have hma_le : minAfterVal w ≤ n - 1 := by
      have := minAfterIdx_le_pred_len hwP (lowPos w); dsimp only [minAfterVal]; omega
    have hglp : w.getD (lowPos w) 0 = w[lowPos w]'hlp := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlp]
    have hgmm : w.getD (maxMidIdx w) 0 = w[maxMidIdx w]'hm := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    have hlbl_w : lblA w = (w[maxMidIdx w]'hm - w[lowPos w]'hlp + 1) + (n - 1 - minAfterVal w) := by
      simp only [lblA, if_pos hne, hglp, hgmm, hwlen]
    -- Helper for Part 1 (ma < v < n):
    have hpart1 : ∀ v, minAfterVal w < v → v < n →
        ∃ hpos : insPos w v < w.length,
          lowPos w < insPos w v ∧
          w[insPos w v]'hpos < v ∧
          (∀ j, insPos w v < j → ∀ hj : j < w.length, v ≤ w[j]'hj) ∧
          mkChild w v ∈ setAi (n + 1) ∧
          parA (mkChild w v) = w ∧
          (blueSet (mkChild w v)).card = (blueSet w).card + 1 ∧
          lblA (mkChild w v) = (v - w[insPos w v]'hpos + 1) + (n - 1 - minAfterIdx w (insPos w v)) ∧
          2 ≤ lblA (mkChild w v) ∧ lblA (mkChild w v) ≤ n - minAfterVal w := by
      intro v hma_v hvn
      let S := (range w.length).filter (fun i => lowPos w < i ∧ w.getD i 0 < v)
      have hS_ne : S.Nonempty := by
        obtain ⟨j0, hj0_lp, hj0_len, hj0_eq⟩ := minAfterIdx_lt_mem (w := w) (pos := lowPos w) (by
          dsimp only [minAfterVal] at hma_v; omega)
        refine ⟨j0, mem_filter.mpr ⟨mem_range.mpr hj0_len, hj0_lp, ?_⟩⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0_len, Option.getD_some]
        dsimp only [minAfterVal] at hma_v; omega
      have hins_eq : insPos w v = S.max' hS_ne := by
        unfold insPos
        rw [if_pos hne, hgmm, if_neg (by omega), if_neg (by omega)]
        dsimp only
        rw [dif_pos hS_ne]
      have hmem_max : insPos w v ∈ S := hins_eq ▸ Finset.max'_mem S hS_ne
      rw [mem_filter, mem_range] at hmem_max
      have hpos : insPos w v < w.length := hmem_max.1
      have hlp_pos : lowPos w < insPos w v := hmem_max.2.1
      have hwp_lt : w[insPos w v]'hpos < v := by
        have := hmem_max.2.2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some] at this
        exact this
      have hgt_pos : ∀ j, insPos w v < j → ∀ hj : j < w.length, v ≤ w[j]'hj := by
        intro j hj1 hj2
        by_contra hltj
        have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hj2, by omega, by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]; omega⟩
        have := Finset.le_max' S j hjS
        omega
      have hmid_lt : ∀ j, j < insPos w v → IsMid w j → ∀ hj : j < w.length, w[j]'hj < w[insPos w v]'hpos := by
        intro j _ hjm hj
        have hle := zz0t (mem_midSet.mpr ⟨hj, hjm⟩)
        have hmm_mid := (mem_midSet.mp (maxMidIdx_mem (zz06 hne))).2
        have hwj_le : w[j]'hj ≤ w[maxMidIdx w]'hm := by
          by_cases heq : j = maxMidIdx w
          · subst j; exact le_refl _
          · exact le_of_lt (isMid_strictMono hnd h4321 (by omega) hjm hmm_mid)
        have := hgt_lp (insPos w v) hlp_pos hpos
        omega
      have hnb_ge : ∀ j, insPos w v ≤ j → ¬ IsBlue w j := by
        intro j hj hjb
        have hj_len : j < w.length := by rcases hjb with h | h <;> exact h.1
        have hle := le_maxBlue (mem_blueSet.mpr ⟨hj_len, hjb⟩)
        have := maxBlue_le_lowPos (w := w)
        omega
      obtain ⟨hu_m, _, _, _, _, hpar, hcard, hlbl⟩ :=
        insAt_mid_valid hw (by omega) hvn hpos hwp_lt hgt_pos hmid_lt hnb_ge
      have hv_le_min : v ≤ minAfterIdx w (insPos w v) :=
        le_minAfterIdx (by omega) hgt_pos
      have hma_le_wp : minAfterVal w ≤ w[insPos w v]'hpos :=
        minAfterIdx_le hlp_pos hpos
      dsimp only [mkChild]
      refine ⟨hpos, hlp_pos, hwp_lt, hgt_pos, hu_m, hpar, hcard, hlbl, by omega, by omega⟩
    -- Helper for Part 2(i) (lv < v ≤ mm):
    have hpart2i : ∀ v, w[lowPos w]'hlp < v → v ≤ w[maxMidIdx w]'hm →
        mkChild w v ∈ setAi (n + 1) ∧
        parA (mkChild w v) = w ∧
        (blueSet (mkChild w v)).card = (blueSet w).card + 1 ∧
        lblA (mkChild w v) = (w[maxMidIdx w]'hm - v + 2) + (n - 1 - minAfterVal w) := by
      intro v hlv_v hv_mm
      have hins_eq : insPos w v = lowPos w + 1 := by
        unfold insPos; rw [if_pos hne, hgmm, if_pos hv_mm]
      obtain ⟨hu_m, _, hpar, hcard, _, hlbl⟩ :=
        insAt_4312_valid hw hne (fun _ => hlv_v) (fun _ => hv_mm)
      exact ⟨by simpa [mkChild, hins_eq] using hu_m, by simpa [mkChild, hins_eq] using hpar,
        by simpa [mkChild, hins_eq] using hcard, by simpa [mkChild, hins_eq] using hlbl⟩
    -- Helper for Part 2(ii) (v = mm + 1):
    have hpart2ii : mkChild w (w[maxMidIdx w]'hm + 1) ∈ setAi (n + 1) ∧
        parA (mkChild w (w[maxMidIdx w]'hm + 1)) = w ∧
        (blueSet (mkChild w (w[maxMidIdx w]'hm + 1))).card = (blueSet w).card + 1 ∧
        lblA (mkChild w (w[maxMidIdx w]'hm + 1)) = lblA w + 1 := by
      have hins_eq : insPos w (w[maxMidIdx w]'hm + 1) = lowPos w := by
        unfold insPos; rw [if_pos hne, hgmm, if_neg (by omega), if_pos rfl]
      obtain ⟨hu_m, _, hpar, hcard, hlbl⟩ := insAt_mm1_valid hw hne hm
      exact ⟨by simpa [mkChild, hins_eq] using hu_m, by simpa [mkChild, hins_eq] using hpar,
        by simpa [mkChild, hins_eq] using hcard, by simpa [mkChild, hins_eq] using hlbl⟩
    constructor
    · intro v hv
      simp only [Act, if_pos hne, mem_filter, mem_range, hglp, hgmm, hwlen] at hv
      rcases hv.2 with ⟨hlv_v, hv_mm1⟩ | hma_v
      · by_cases hv_mm : v ≤ w[maxMidIdx w]'hm
        · obtain ⟨hu_m, hpar, hcard, hlbl⟩ := hpart2i v hlv_v hv_mm
          exact ⟨hu_m, hpar, hcard, by omega, by omega⟩
        · have hveq : v = w[maxMidIdx w]'hm + 1 := by omega
          subst v
          obtain ⟨hu_m, hpar, hcard, hlbl⟩ := hpart2ii
          exact ⟨hu_m, hpar, hcard, by omega, by omega⟩
      · obtain ⟨_, _, _, _, hu_m, hpar, hcard, _, hlo, hhi⟩ := hpart1 v hma_v hv.1
        exact ⟨hu_m, hpar, hcard, hlo, by omega⟩
    · intro v1 hv1 v2 hv2 heq
      dsimp only at heq
      simp only [Act, if_pos hne, mem_coe, mem_filter, mem_range, hglp, hgmm, hwlen] at hv1 hv2
      -- Compare which of the 3 parts v1 and v2 belong to!
      have hpart_val : ∀ v, v < n → ((w[lowPos w]'hlp < v ∧ v ≤ w[maxMidIdx w]'hm + 1) ∨ minAfterVal w < v) →
          (minAfterVal w < v ∧ lblA (mkChild w v) ≤ n - minAfterVal w) ∨
          (w[lowPos w]'hlp < v ∧ v ≤ w[maxMidIdx w]'hm ∧
            n - minAfterVal w < lblA (mkChild w v) ∧ lblA (mkChild w v) ≤ lblA w ∧
            lblA (mkChild w v) = (w[maxMidIdx w]'hm - v + 2) + (n - 1 - minAfterVal w)) ∨
          (v = w[maxMidIdx w]'hm + 1 ∧ lblA (mkChild w v) = lblA w + 1) := by
        intro v hvn hcond
        rcases hcond with ⟨hlv_v, hv_mm1⟩ | hma_v
        · by_cases hv_mm : v ≤ w[maxMidIdx w]'hm
          · obtain ⟨_, _, _, hlbl⟩ := hpart2i v hlv_v hv_mm
            exact Or.inr (Or.inl ⟨hlv_v, hv_mm, by omega, by omega, hlbl⟩)
          · have hveq : v = w[maxMidIdx w]'hm + 1 := by omega
            subst v; exact Or.inr (Or.inr ⟨rfl, hpart2ii.2.2.2⟩)
        · obtain ⟨_, _, _, _, _, _, _, _, _, hhi⟩ := hpart1 v hma_v hvn
          exact Or.inl ⟨hma_v, hhi⟩
      rcases hpart_val v1 hv1.1 hv1.2 with ⟨hma1, hle1⟩ | ⟨_, hle_m1, hgt1, hle_l1, hform1⟩ | ⟨heq1, hlbl1⟩ <;>
        rcases hpart_val v2 hv2.1 hv2.2 with ⟨hma2, hle2⟩ | ⟨_, hle_m2, hgt2, hle_l2, hform2⟩ | ⟨heq2, hlbl2⟩
      · -- Both in Part 1:
        by_contra hne_v
        have hlt_sym : ∀ a b, minAfterVal w < a → a < b → b < n →
            lblA (mkChild w a) ≠ lblA (mkChild w b) := by
          intro a b hma_a hab hbn
          obtain ⟨hpos1, hlp1, hwp1, hgt1', _, _, _, hlbl1', _, _⟩ := hpart1 a hma_a (by omega)
          obtain ⟨hpos2, hlp2, hwp2, hgt2', _, _, _, hlbl2', _, _⟩ := hpart1 b (by omega) hbn
          have hpos_le : insPos w a ≤ insPos w b := by
            by_contra hgt_p
            have := hgt2' (insPos w a) (by omega) hpos1
            omega
          by_cases hpeq : insPos w a = insPos w b
          · have hweq : w[insPos w a]'hpos1 = w[insPos w b]'hpos2 := by congr 1
            have hmeq : minAfterIdx w (insPos w a) = minAfterIdx w (insPos w b) := by congr 1
            omega
          · have hmin1 : minAfterIdx w (insPos w a) ≤ w[insPos w b]'hpos2 :=
              minAfterIdx_le (by omega) hpos2
            have hb_le_min2 : b ≤ minAfterIdx w (insPos w b) :=
              le_minAfterIdx (by omega) hgt2'
            omega
        rcases lt_or_gt_of_ne hne_v with hlt | hgt
        · exact hlt_sym v1 v2 hma1 hlt hv2.1 heq
        · exact hlt_sym v2 v1 hma2 hgt hv1.1 heq.symm
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · -- Root case: blueSet w = ∅!
    have hempty : blueSet w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hlbl_w : lblA w = n - 1 := by simp only [lblA, if_neg hne, hwlen]
    have hroot : ∀ v, 0 < v → v < n →
        ∃ hpos : insPos w v < w.length,
          w[insPos w v]'hpos < v ∧
          (∀ j, insPos w v < j → ∀ hj : j < w.length, v ≤ w[j]'hj) ∧
          mkChild w v ∈ setAi (n + 1) ∧
          parA (mkChild w v) = w ∧
          (blueSet (mkChild w v)).card = (blueSet w).card + 1 ∧
          lblA (mkChild w v) = (v - w[insPos w v]'hpos + 1) + (n - 1 - minAfterIdx w (insPos w v)) ∧
          2 ≤ lblA (mkChild w v) ∧ lblA (mkChild w v) < lblA w + 2 := by
      intro v hv0 hvn
      let S := (range w.length).filter (fun i => w.getD i 0 < v)
      have hS_ne : S.Nonempty := by
        have hmem0 : 0 ∈ w := (zz02 hwP).mpr (by omega)
        obtain ⟨i0, hi0, h0eq⟩ := List.getElem_of_mem hmem0
        refine ⟨i0, mem_filter.mpr ⟨mem_range.mpr hi0, ?_⟩⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, Option.getD_some, h0eq]
        exact hv0
      have hins_eq : insPos w v = S.max' hS_ne := by
        unfold insPos; rw [if_neg hne]; dsimp only; rw [dif_pos hS_ne]
      have hmem_max : insPos w v ∈ S := hins_eq ▸ Finset.max'_mem S hS_ne
      rw [mem_filter, mem_range] at hmem_max
      have hpos : insPos w v < w.length := hmem_max.1
      have hwp_lt : w[insPos w v]'hpos < v := by
        have := hmem_max.2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some] at this
        exact this
      have hgt_pos : ∀ j, insPos w v < j → ∀ hj : j < w.length, v ≤ w[j]'hj := by
        intro j hj1 hj2
        by_contra hltj
        have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hj2, by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]; omega⟩
        have := Finset.le_max' S j hjS
        omega
      have hno_blue : ∀ j, ¬ IsBlue w j := fun j hj => by
        have hjl : j < w.length := by rcases hj with h | h <;> exact h.1
        have hm := mem_blueSet.mpr ⟨hjl, hj⟩
        rw [hempty] at hm; exact Finset.notMem_empty _ hm
      obtain ⟨hu_m, _, _, _, _, hpar, hcard, hlbl⟩ :=
        insAt_mid_valid hw hv0 hvn hpos hwp_lt hgt_pos
          (fun j _ hjm _ => absurd (Or.inl hjm) (hno_blue j))
          (fun j _ => hno_blue j)
      have hv_le_min : v ≤ minAfterIdx w (insPos w v) := le_minAfterIdx (by omega) hgt_pos
      dsimp only [mkChild]
      refine ⟨hpos, hwp_lt, hgt_pos, hu_m, hpar, hcard, hlbl, by omega, by omega⟩
    constructor
    · intro v hv
      simp only [Act, if_neg hne, mem_filter, mem_range, hwlen] at hv
      obtain ⟨_, _, _, hu_m, hpar, hcard, _, hlo, hhi⟩ := hroot v hv.2 hv.1
      exact ⟨hu_m, hpar, hcard, hlo, hhi⟩
    · intro v1 hv1 v2 hv2 heq
      dsimp only at heq
      simp only [Act, if_neg hne, mem_coe, mem_filter, mem_range, hwlen] at hv1 hv2
      by_contra hne_v
      have hlt_sym : ∀ a b, 0 < a → a < b → b < n →
          lblA (mkChild w a) ≠ lblA (mkChild w b) := by
        intro a b ha0 hab hbn
        obtain ⟨hpos1, hwp1, hgt1', _, _, _, hlbl1', _, _⟩ := hroot a ha0 (by omega)
        obtain ⟨hpos2, hwp2, hgt2', _, _, _, hlbl2', _, _⟩ := hroot b (by omega) hbn
        have hpos_le : insPos w a ≤ insPos w b := by
          by_contra hgt_p
          have := hgt2' (insPos w a) (by omega) hpos1
          omega
        by_cases hpeq : insPos w a = insPos w b
        · have hweq : w[insPos w a]'hpos1 = w[insPos w b]'hpos2 := by congr 1
          have hmeq : minAfterIdx w (insPos w a) = minAfterIdx w (insPos w b) := by congr 1
          omega
        · have hmin1 : minAfterIdx w (insPos w a) ≤ w[insPos w b]'hpos2 :=
            minAfterIdx_le (by omega) hpos2
          have hb_le_min2 : b ≤ minAfterIdx w (insPos w b) :=
            le_minAfterIdx (by omega) hgt2'
          omega
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · exact hlt_sym v1 v2 hv1.2 hlt hv2.1 heq
      · exact hlt_sym v2 v1 hv2.2 hgt hv1.1 heq.symm

/-- Surjectivity: every `u ∈ setAi (n + 1)` with a blue entry is `mkChild (parA u) (u[peakIdx u])`
with `u[peakIdx u] ∈ Act (parA u)`. -/
lemma eq_mkChild_of_parA {n : ℕ} {u : List ℕ} (hu : u ∈ setAi (n + 1))
    (hne : (blueSet u).Nonempty) :
    ∃ hp : peakIdx u < u.length,
      u[peakIdx u]'hp ∈ Act (parA u) ∧ u = mkChild (parA u) (u[peakIdx u]'hp) := by
  have hu' := hu
  rw [mem_setAi] at hu
  obtain ⟨huP, hu3241, hu4321, _⟩ := hu
  have hulen : u.length = n + 1 := zz04 huP
  have hund : u.Nodup := PermL_nodup huP
  obtain ⟨hw_mem, hblue_iff, hcard_blue⟩ := zz0p hu' hne
  have hwP : parA u ∈ PermL n := (mem_setAi.mp hw_mem).1
  have hwlen : (parA u).length = n := zz04 hwP
  have hwnd : (parA u).Nodup := PermL_nodup hwP
  set p := peakIdx u with hp_def
  have hp : p < u.length := peakIdx_lt_length hne
  set y := u[p]'hp with hy_def
  have hpb : IsBlue u p := (mem_blueSet.mp (zz0k hne)).2
  have hu_back : insAt (parA u) y p = u := by
    unfold parA
    simpa [← hp_def, hy_def] using insAt_delAt huP (by omega : p < n + 1)
  -- Helper: any Mid of w = parA u lifts to a Mid of u!
  have hmid_lift : ∀ q (hq : q < n), IsMid (parA u) q → IsMid u (liftIdx p q) := by
    intro q hq ⟨hq', ⟨a, haq, hqa⟩, ⟨c, hcw, hqc, hcq⟩⟩
    have hpar_eq : parA u = delAt u p := rfl
    have hqa' : (delAt u p)[q]'(by rw [zz08 hp]; omega) <
        (delAt u p)[a]'(by rw [zz08 hp]; omega) := hqa
    have hcq' : (delAt u p)[c]'(by rw [zz08 hp]; omega) <
        (delAt u p)[q]'(by rw [zz08 hp]; omega) := hcq
    rw [zz0b hund hp (by omega) (by omega)] at hqa' hcq'
    exact ⟨by simp only [liftIdx]; split_ifs <;> omega,
      ⟨liftIdx p a, zz0a p haq, hqa'⟩,
      ⟨liftIdx p c, by simp only [liftIdx]; split_ifs <;> omega, zz0a p hqc, hcq'⟩⟩
  refine ⟨hp, ?_⟩
  -- Prove y ∈ Act (parA u) ∧ insPos (parA u) y = p!
  suffices hmain : y ∈ Act (parA u) ∧ insPos (parA u) y = p by
    refine ⟨hmain.1, ?_⟩
    unfold mkChild
    rw [hmain.2, hu_back]
  by_cases hnew : (blueSet (parA u)).Nonempty
  · -- Non-root parent: w = parA u has blue entries!
    obtain ⟨hlp_w, hm_w, hrl_w, hlv_mm_w, hgt_lp_w⟩ := lowPos_spec hw_mem hnew
    have hglp_w : (parA u).getD (lowPos (parA u)) 0 = (parA u)[lowPos (parA u)]'hlp_w := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlp_w]
    have hgmm_w : (parA u).getD (maxMidIdx (parA u)) 0 = (parA u)[maxMidIdx (parA u)]'hm_w := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_w]
    rcases hpb with hpm | hp4
    · -- Case 3: p is Mid in u!
      obtain ⟨hp1, hp1_lt, hrl_p1, hgt_p1⟩ := zz0l hu' hne hpm
      simp only [← hp_def] at hp1 hp1_lt hrl_p1 hgt_p1
      -- Translate u[p + 1] < y and ∀ j > p + 1, y < u[j] to w = parA u!
      have hwp_lt_y : (parA u)[p]'(by omega) < y := by
        have h1 : (parA u)[p]'(by omega) = (delAt u p)[p]'(by rw [zz08 hp]; omega) := rfl
        rw [h1, zz0n hp (le_refl p) (by omega), if_neg (by omega)]
        exact hp1_lt
      have hw_ge_y : ∀ j, p < j → ∀ hj : j < n, y ≤ (parA u)[j]'(by omega) := by
        intro j hjp hj
        have h1 : (parA u)[j]'(by omega) = (delAt u p)[j]'(by rw [zz08 hp]; omega) := rfl
        rw [h1, zz0n hp (by omega) (by omega)]
        have hgtj := hgt_p1 (j + 1) (by omega) (by omega)
        rw [if_pos (by omega)]; omega
      have hy_lt_n : y < n := by
        obtain ⟨_, ⟨a, ha, hlt_a⟩, _⟩ := hpm
        have ha_lt : u[a]'(by omega) < n + 1 := (zz02 huP).mp (List.getElem_mem (by omega))
        omega
      -- Show maxBlue (parA u) ≤ p and lowPos (parA u) ≤ p!
      have hmax_w_le : maxBlue (parA u) ≤ p := by
        have hm_b := maxBlue_mem hnew
        rw [mem_blueSet] at hm_b
        have hlift_b : liftIdx p (maxBlue (parA u)) ∈ blueSet u := mem_blueSet.mpr
          ⟨by simp only [liftIdx]; split_ifs <;> omega, (hblue_iff _ (by omega)).mp hm_b.2⟩
        have hle1 := le_maxBlue hlift_b
        have hle2 := zz0h (w := u)
        simp only [liftIdx, ← hp_def] at hle1 hle2
        split_ifs at hle1 <;> omega
      have hlp_w_le : lowPos (parA u) ≤ p := by
        by_cases heq : maxBlue (parA u) = p
        · have hnm_p : ¬ IsMid (parA u) p := by
            intro hmp
            have hmu := hmid_lift p (by omega) hmp
            simp only [liftIdx, show ¬(p < p) by omega, ite_false] at hmu
            obtain ⟨_, _, c, hcu, hp1c, hcp1⟩ := hmu
            have := hrl_p1.2 c hp1c hcu
            omega
          unfold lowPos
          rw [heq, if_neg hnm_p]
        · unfold lowPos; dsimp only; split_ifs <;> omega
      -- Split on lowPos (parA u) < p vs lowPos (parA u) = p!
      by_cases hlp_lt : lowPos (parA u) < p
      · -- Subcase 3a: lowPos (parA u) < p (Part 1)!
        have hma_le_wp : minAfterVal (parA u) ≤ (parA u)[p]'(by omega) :=
          minAfterIdx_le hlp_lt (by omega)
        have hma_lt_y : minAfterVal (parA u) < y := by omega
        obtain ⟨_, hmm_ma⟩ := maxMidVal_lt_minAfterVal hw_mem hnew
        have hy_act : y ∈ Act (parA u) := by
          simp only [Act, if_pos hnew, mem_filter, mem_range, hwlen]
          exact ⟨hy_lt_n, Or.inr hma_lt_y⟩
        let S := (range (parA u).length).filter (fun i => lowPos (parA u) < i ∧ (parA u).getD i 0 < y)
        have hpS : p ∈ S := by
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), hlp_lt, ?_⟩
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p < (parA u).length),
            Option.getD_some]
          exact hwp_lt_y
        have hS_ne : S.Nonempty := ⟨p, hpS⟩
        have hmaxS : S.max' hS_ne = p := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro j hj
            rw [mem_filter, mem_range] at hj
            by_contra hgt_j
            have h1 := hw_ge_y j (by omega) (by omega)
            have h2 := hj.2.2
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1, Option.getD_some] at h2
            omega
          · exact Finset.le_max' S p hpS
        have hins_eq : insPos (parA u) y = p := by
          unfold insPos
          rw [if_pos hnew, hgmm_w, if_neg (by omega), if_neg (by omega)]
          dsimp only
          rw [dif_pos hS_ne, hmaxS]
        exact ⟨hy_act, hins_eq⟩
      · -- Subcase 3b: lowPos (parA u) = p (Part 2(ii): prove y = w[maxMidIdx w] + 1)!
        have hlp_eq_p : lowPos (parA u) = p := by omega
        set b := maxMidIdx (parA u) with hb_def
        have hb_val : (parA u)[b]'hm_w = (parA u)[maxMidIdx (parA u)]'hm_w := rfl
        have hb_lt_p : b < p := by
          have := maxMidIdx_lt_lowPos hw_mem hnew; omega
        have hbm_w : IsMid (parA u) b :=
          (mem_midSet.mp (maxMidIdx_mem (zz06 hnew))).2
        have hbm_u : IsMid u b := by
          have := hmid_lift b (by omega) hbm_w
          simpa [liftIdx, hb_lt_p] using this
        have hub_lt_y : u[b]'(by omega) < y := by
          have := isMid_strictMono hund hu4321 hb_lt_p hbm_u (by simpa [hp_def] using hpm)
          simpa [hy_def] using this
        have hwb_eq : (parA u)[b]'hm_w = u[b]'(by omega) := by
          have h1 : (parA u)[b]'hm_w = (delAt u p)[b]'(by rw [zz08 hp]; omega) := rfl
          rw [h1, zz0e hb_lt_p hp, if_neg (by omega)]
        have hy_eq : y = (parA u)[b]'hm_w + 1 := by
          by_contra hne_y
          have hgt_mm1 : (parA u)[b]'hm_w + 1 < y := by omega
          have hmem_q : (parA u)[b]'hm_w + 1 ∈ parA u := (zz02 hwP).mpr (by omega)
          obtain ⟨q, hq_len, hq_val⟩ := List.getElem_of_mem hmem_q
          have hq_ne_p : q ≠ p := by
            intro heq; subst q
            have hlp_val : (parA u)[p]'hq_len = (parA u)[lowPos (parA u)]'hlp_w := by congr 1; omega
            omega
          have hq_lt_p : q < p := by
            by_contra hge
            have := hw_ge_y q (by omega) (by omega)
            omega
          have hq_ne_b : q ≠ b := by
            intro heq; subst q; omega
          rcases lt_or_gt_of_ne hq_ne_b with hqb | hbq
          · -- q < b < p: (q, b, p, p + 1) is 3241 in u!
            have huq_eq : u[q]'(by omega) = (parA u)[b]'hm_w + 1 := by
              have h1 : (parA u)[q]'hq_len = (delAt u p)[q]'(by rw [zz08 hp]; omega) := rfl
              rw [h1, zz0e hq_lt_p hp] at hq_val
              split_ifs at hq_val <;> omega
            have hup1_lt_ub : u[p + 1]'hp1 < u[b]'(by omega) := by
              have h1 : (parA u)[p]'(by omega) = u[p + 1]'hp1 := by
                have h2 : (parA u)[p]'(by omega) = (delAt u p)[p]'(by rw [zz08 hp]; omega) := rfl
                rw [h2, zz0n hp (le_refl p) (by omega), if_neg (by omega)]
              have h3 : (parA u)[p]'(by omega) = (parA u)[lowPos (parA u)]'hlp_w := by congr 1; omega
              omega
            exact hu3241 q b p (p + 1) hqb hb_lt_p (by omega) hp1 ⟨by omega, by omega, by omega⟩
          · -- b < q < p: q is Mid in parA u, contradicting b = maxMidIdx (parA u) < q!
            obtain ⟨_, ⟨a, hab, hba⟩, _⟩ := hbm_w
            have hne_aq : (parA u)[a]'(by omega) ≠ (parA u)[q]'hq_len := fun h => by
              have := (List.Nodup.getElem_inj_iff hwnd).mp h; omega
            have hlp_val : (parA u)[p]'(by omega) = (parA u)[lowPos (parA u)]'hlp_w := by congr 1; omega
            have hqm : q ∈ midSet (parA u) := mem_midSet.mpr
              ⟨hq_len, ⟨hq_len, ⟨a, by omega, by omega⟩, ⟨p, by omega, hq_lt_p, by omega⟩⟩⟩
            have := zz0t hqm
            omega
        have hy_act : y ∈ Act (parA u) := by
          simp only [Act, if_pos hnew, mem_filter, mem_range, hglp_w, hgmm_w, hwlen]
          exact ⟨hy_lt_n, Or.inl ⟨by omega, by omega⟩⟩
        have hins_eq : insPos (parA u) y = p := by
          unfold insPos
          rw [if_pos hnew, hgmm_w, if_neg (by omega), if_pos hy_eq, hlp_eq_p]
        exact ⟨hy_act, hins_eq⟩
    · -- Case 2: p is Blue4312 in u!
      obtain ⟨hp_eq_max, hmm_lt_p, hm_u, hy_lt_mmu, a, c, ha_mm, hmm_c, hc_p, hcu_y, hy_mmu, hmm_a⟩ :=
        zz0j hu' hne hp4
      simp only [← hp_def] at hp_eq_max hmm_lt_p hc_p hcu_y hy_mmu hy_lt_mmu
      -- Show maxMidIdx (parA u) = maxMidIdx u!
      have hmm_u_mid_w : IsMid (parA u) (maxMidIdx u) := by
        have h1 : (delAt u p)[c]'(by rw [zz08 hp]; omega) <
            (delAt u p)[maxMidIdx u]'(by rw [zz08 hp]; omega) := by
          rw [zz0b hund hp (by omega) (by omega)]
          simp only [liftIdx, show c < p by omega, show maxMidIdx u < p by omega, ite_true]
          omega
        have h2 : (delAt u p)[maxMidIdx u]'(by rw [zz08 hp]; omega) <
            (delAt u p)[a]'(by rw [zz08 hp]; omega) := by
          rw [zz0b hund hp (by omega) (by omega)]
          simp only [liftIdx, show maxMidIdx u < p by omega, show a < p by omega, ite_true]
          exact hmm_a
        exact ⟨by omega, ⟨a, ha_mm, h2⟩, ⟨c, by omega, hmm_c, h1⟩⟩
      have hmax_w_lt : maxBlue (parA u) < p := by
        have hm_b := maxBlue_mem hnew
        rw [mem_blueSet] at hm_b
        have hlift_b : liftIdx p (maxBlue (parA u)) ∈ blueSet u := mem_blueSet.mpr
          ⟨by simp only [liftIdx]; split_ifs <;> omega, (hblue_iff _ (by omega)).mp hm_b.2⟩
        have hle := le_maxBlue hlift_b
        have hne_p := liftIdx_ne p (maxBlue (parA u))
        simp only [liftIdx] at hle hne_p
        split_ifs at hle hne_p <;> omega
      have hmm_w_eq : maxMidIdx (parA u) = maxMidIdx u := by
        apply le_antisymm
        · have hm_mem := maxMidIdx_mem (zz06 hnew)
          rw [mem_midSet] at hm_mem
          have hlt_p : maxMidIdx (parA u) < p := by
            have := le_maxBlue (mem_blueSet.mpr ⟨hm_mem.1, Or.inl hm_mem.2⟩); omega
          have hmu := hmid_lift (maxMidIdx (parA u)) (by omega) hm_mem.2
          simp only [liftIdx, if_pos hlt_p] at hmu
          exact zz0t (mem_midSet.mpr ⟨by omega, hmu⟩)
        · exact zz0t (mem_midSet.mpr ⟨by omega, hmm_u_mid_w⟩)
      -- Show maxMidIdx u + 1 < p!
      have hmm_lt_pred : maxMidIdx u + 1 < p := by
        by_contra hge
        have heq : maxMidIdx u = p - 1 := by omega
        have hmb_mid := (mem_midSet.mp (maxMidIdx_mem (zz06 hne))).2
        have hle := zz0m (hp_def.symm.trans hp_eq_max) (by omega)
          (show IsBlue u (maxBlue u - 1) by rw [← hp_eq_max, ← heq]; exact Or.inl hmb_mid) (by omega)
        have h1 : u[maxBlue u - 1]'(by omega) = u[maxMidIdx u]'hm_u := by congr 1; omega
        have h2 : u[maxBlue u]'(by omega) = u[p]'hp := by congr 1; omega
        omega
      -- Show lowPos (parA u) ≤ p - 1!
      have hlp_le_pred : lowPos (parA u) ≤ p - 1 := by
        by_cases hmeq : maxBlue (parA u) = p - 1
        · have hnm : ¬ IsMid (parA u) (p - 1) := by
            intro hm1
            have := zz0t (mem_midSet.mpr ⟨by omega, hm1⟩)
            omega
          unfold lowPos
          rw [hmeq, if_neg hnm]
        · unfold lowPos; dsimp only; split_ifs <;> omega
      -- Show lowPos (parA u) = p - 1!
      have hlp_eq_pred : lowPos (parA u) = p - 1 := by
        by_contra hne_lp
        have hgt_w := hgt_lp_w (p - 1) (by omega) (by omega)
        have hgt_u : u[maxMidIdx u]'hm_u < u[p - 1]'(by omega) := by
          have h1 : (delAt u p)[maxMidIdx u]'(by rw [zz08 hp]; omega) <
              (delAt u p)[p - 1]'(by rw [zz08 hp]; omega) := by
            change (parA u)[maxMidIdx u]'(by omega) < (parA u)[p - 1]'(by omega)
            have h2 : (parA u)[maxMidIdx (parA u)]'hm_w = (parA u)[maxMidIdx u]'(by omega) := by congr 1
            simpa [h2] using hgt_w
          rw [zz0b hund hp (by omega) (by omega)] at h1
          simpa [liftIdx, show maxMidIdx u < p by omega, show p - 1 < p by omega] using h1
        have hne_a : u[p - 1]'(by omega) ≠ u[a]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hund).mp h; omega
        rcases lt_or_gt_of_ne hne_a with hlt_a | hgt_a
        · have hmid_p1 : IsMid u (p - 1) :=
            ⟨by omega, ⟨a, by omega, hlt_a⟩, ⟨p, hp, by omega, by omega⟩⟩
          have hle := zz0m (hp_def.symm.trans hp_eq_max) (by omega)
            (show IsBlue u (maxBlue u - 1) by rw [← hp_eq_max]; exact Or.inl hmid_p1) (by omega)
          have h1 : u[maxBlue u - 1]'(by omega) = u[p - 1]'(by omega) := by congr 1; omega
          have h2 : u[maxBlue u]'(by omega) = u[p]'hp := by congr 1; omega
          omega
        · exact hu3241 a (maxMidIdx u) (p - 1) p ha_mm (by omega) (by omega) hp
            ⟨hy_mmu, hmm_a, hgt_a⟩
      -- Show w[lowPos w] < y ≤ w[maxMidIdx w]!
      have hup1_lt_mm : u[p - 1]'(by omega) < u[maxMidIdx u]'hm_u := by
        have h1 : (delAt u p)[p - 1]'(by rw [zz08 hp]; omega) <
            (delAt u p)[maxMidIdx u]'(by rw [zz08 hp]; omega) := by
          change (parA u)[p - 1]'(by omega) < (parA u)[maxMidIdx u]'(by omega)
          have h2 : (parA u)[lowPos (parA u)]'hlp_w = (parA u)[p - 1]'(by omega) := by congr 1
          have h3 : (parA u)[maxMidIdx (parA u)]'hm_w = (parA u)[maxMidIdx u]'(by omega) := by congr 1
          simpa [h2, h3] using hlv_mm_w
        rw [zz0b hund hp (by omega) (by omega)] at h1
        simpa [liftIdx, show p - 1 < p by omega, show maxMidIdx u < p by omega] using h1
      have hup1_lt_y : u[p - 1]'(by omega) < y := by
        by_contra hge
        have hne_p1 : u[p - 1]'(by omega) ≠ y := fun h => by
          have := (List.Nodup.getElem_inj_iff hund).mp h; omega
        exact hu4321 a (maxMidIdx u) (p - 1) p ha_mm (by omega) (by omega) hp
          ⟨by omega, hup1_lt_mm, hmm_a⟩
      have hlv_lt_y : (parA u)[lowPos (parA u)]'hlp_w < y := by
        have h1 : (parA u)[lowPos (parA u)]'hlp_w = (delAt u p)[p - 1]'(by rw [zz08 hp]; omega) := by
          change (delAt u p)[lowPos (parA u)]'_ = _; congr 1
        rw [h1, zz0e (by omega) hp, if_neg (by omega)]
        exact hup1_lt_y
      have hy_le_mm : y ≤ (parA u)[maxMidIdx (parA u)]'hm_w := by
        have h1 : (parA u)[maxMidIdx (parA u)]'hm_w = (delAt u p)[maxMidIdx u]'(by rw [zz08 hp]; omega) := by
          change (delAt u p)[maxMidIdx (parA u)]'_ = _; congr 1
        rw [h1, zz0e hmm_lt_p hp, if_pos (by omega)]
        omega
      have hy_lt_n : y < n := by
        have hm_lt : (parA u)[maxMidIdx (parA u)]'hm_w < n :=
          (zz02 hwP).mp (List.getElem_mem hm_w)
        omega
      have hy_act : y ∈ Act (parA u) := by
        simp only [Act, if_pos hnew, mem_filter, mem_range, hglp_w, hgmm_w, hwlen]
        exact ⟨hy_lt_n, Or.inl ⟨hlv_lt_y, by omega⟩⟩
      have hins_eq : insPos (parA u) y = p := by
        unfold insPos
        rw [if_pos hnew, hgmm_w, if_pos hy_le_mm, hlp_eq_pred]
        omega
      exact ⟨hy_act, hins_eq⟩
  · -- Case 1: Root parent (blueSet (parA u) = ∅)!
    have hempty : blueSet (parA u) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnew
    have hcard_u : (blueSet u).card = 1 := by rw [← hcard_blue, hempty, Finset.card_empty]
    have hpm : IsMid u p := by
      obtain ⟨m, hm⟩ := zz06 hne
      rw [mem_midSet] at hm
      have hm_b : m ∈ blueSet u := mem_blueSet.mpr ⟨hm.1, Or.inl hm.2⟩
      have hsing : blueSet u = {p} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨zz0k hne, fun x hx => ?_⟩
        by_contra hne_x
        have hcard2 : 2 ≤ (blueSet u).card := by
          have hsub : ({p, x} : Finset ℕ) ⊆ blueSet u := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact zz0k hne
            · exact hx
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hne_x)] at hle
          exact hle
        omega
      rw [hsing, Finset.mem_singleton] at hm_b
      exact hm_b ▸ hm.2
    obtain ⟨hp1, hp1_lt, _, hgt_p1⟩ := zz0l hu' hne hpm
    simp only [← hp_def] at hp1 hp1_lt hgt_p1
    have hwp_lt_y : (parA u)[p]'(by omega) < y := by
      have h1 : (parA u)[p]'(by omega) = (delAt u p)[p]'(by rw [zz08 hp]; omega) := rfl
      rw [h1, zz0n hp (le_refl p) (by omega), if_neg (by omega)]
      exact hp1_lt
    have hw_ge_y : ∀ j, p < j → ∀ hj : j < n, y ≤ (parA u)[j]'(by omega) := by
      intro j hjp hj
      have h1 : (parA u)[j]'(by omega) = (delAt u p)[j]'(by rw [zz08 hp]; omega) := rfl
      rw [h1, zz0n hp (by omega) (by omega)]
      have hgtj := hgt_p1 (j + 1) (by omega) (by omega)
      rw [if_pos (by omega)]; omega
    have hy0 : 0 < y := by omega
    have hy_lt_n : y < n := by
      obtain ⟨_, ⟨a, ha, hlt_a⟩, _⟩ := hpm
      have ha_lt : u[a]'(by omega) < n + 1 := (zz02 huP).mp (List.getElem_mem (by omega))
      omega
    have hy_act : y ∈ Act (parA u) := by
      simp only [Act, if_neg hnew, mem_filter, mem_range, hwlen]
      exact ⟨hy_lt_n, hy0⟩
    let S := (range (parA u).length).filter (fun i => (parA u).getD i 0 < y)
    have hpS : p ∈ S := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p < (parA u).length),
        Option.getD_some]
      exact hwp_lt_y
    have hS_ne : S.Nonempty := ⟨p, hpS⟩
    have hmaxS : S.max' hS_ne = p := by
      apply le_antisymm
      · rw [Finset.max'_le_iff]
        intro j hj
        rw [mem_filter, mem_range] at hj
        by_contra hgt_j
        have h1 := hw_ge_y j (by omega) (by omega)
        have h2 := hj.2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1, Option.getD_some] at h2
        omega
      · exact Finset.le_max' S p hpS
    have hins_eq : insPos (parA u) y = p := by
      unfold insPos
      rw [if_neg hnew]
      dsimp only
      rw [dif_pos hS_ne, hmaxS]
    exact ⟨hy_act, hins_eq⟩

/-! ### Section 3C: Ballot tree counting on `setAi`, `⊕`-decomposition, and final theorem -/

lemma avoids3241_of_avoids321 {w : List ℕ} (h : Avoids321 w) : Avoids3241 w :=
  fun i j _ l hij hjk hkl hl ⟨hlj, hji, _⟩ => h i j l hij (by omega) hl ⟨hlj, hji⟩

lemma avoids4321_of_avoids321 {w : List ℕ} (h : Avoids321 w) : Avoids4321 w :=
  fun i j k _ hij hjk hkl hl ⟨_, hkj, hji⟩ => h i j k hij hjk (by omega) ⟨hkj, hji⟩

open Classical in
/-- Ballot tree count: for every `m ≥ 2` and `k : ℕ`,
the number of `w ∈ setAi (m + k)` with `k` blue entries is `cat (m - 1) * balT k (m - 1)`. -/
lemma card_setAi_blue_eq (m : ℕ) (hm2 : 2 ≤ m) (k : ℕ) :
    ((setAi (m + k)).filter (fun w => (blueSet w).card = k)).card = cat (m - 1) * balT k (m - 1) := by
  let Level : ℕ → Finset (List ℕ) := fun d => (setAi (m + d)).filter (fun w => (blueSet w).card = d)
  have hpar_mem : ∀ d, ∀ u ∈ Level (d + 1), parA u ∈ Level d := by
    intro d u hu
    simp only [Level, mem_filter] at hu ⊢
    have hne : (blueSet u).Nonempty := Finset.card_pos.mp (by omega)
    have hu' : u ∈ setAi ((m + d) + 1) := by simpa [Nat.add_assoc] using hu.1
    obtain ⟨hw_m, _, hcard⟩ := zz0p hu' hne
    exact ⟨hw_m, by omega⟩
  have hfib : ∀ d, ∀ w ∈ Level d,
      (∀ u ∈ Level (d + 1), parA u = w → 2 ≤ lblA u ∧ lblA u < lblA w + 2) ∧
      (∀ j < lblA w, ∃! u, u ∈ Level (d + 1) ∧ parA u = w ∧ lblA u = j + 2) := by
    intro d w hw
    simp only [Level, mem_filter] at hw
    obtain ⟨hw_m, hw_blue⟩ := hw
    obtain ⟨hspec, hinj⟩ := mkChild_spec_and_inj hw_m (by omega : 2 ≤ m + d)
    have hcard_act : (Act w).card = lblA w := card_Act_eq_lblA hw_m (by omega)
    constructor
    · intro u hu hpar_u
      simp only [Level, mem_filter] at hu
      have hne_u : (blueSet u).Nonempty := Finset.card_pos.mp (by omega)
      have hu' : u ∈ setAi ((m + d) + 1) := by simpa [Nat.add_assoc] using hu.1
      obtain ⟨hp, hv_act, hueq⟩ := eq_mkChild_of_parA hu' hne_u
      rw [hpar_u] at hv_act hueq
      have hsp := hspec (u[peakIdx u]'hp) hv_act
      rw [← hueq] at hsp
      exact ⟨hsp.2.2.2.1, hsp.2.2.2.2⟩
    · intro j hj
      have hmaps : Set.MapsTo (fun v => lblA (mkChild w v)) (Act w : Set ℕ)
          (Finset.Ico 2 (lblA w + 2) : Set ℕ) := by
        intro v hv
        rw [Finset.mem_coe] at hv ⊢
        rw [Finset.mem_Ico]
        exact ⟨(hspec v hv).2.2.2.1, (hspec v hv).2.2.2.2⟩
      have hcard_le : (Finset.Ico 2 (lblA w + 2)).card ≤ (Act w).card := by
        rw [Nat.card_Ico, hcard_act]; omega
      have hsurj := Finset.surjOn_of_injOn_of_card_le (fun v => lblA (mkChild w v)) hmaps hinj hcard_le
      have hj_mem : j + 2 ∈ (Finset.Ico 2 (lblA w + 2) : Set ℕ) := by
        rw [Finset.mem_coe, Finset.mem_Ico]; omega
      obtain ⟨v, hv_mem, hveq⟩ := hsurj hj_mem
      rw [Finset.mem_coe] at hv_mem
      have hsp := hspec v hv_mem
      refine ⟨mkChild w v, ⟨?_, hsp.2.1, hveq⟩, ?_⟩
      · simp only [Level, mem_filter]
        exact ⟨by simpa [Nat.add_assoc] using hsp.1, by omega⟩
      · rintro u ⟨huL, hpar_u, hlbl_u⟩
        simp only [Level, mem_filter] at huL
        have hne_u : (blueSet u).Nonempty := Finset.card_pos.mp (by omega)
        have hu' : u ∈ setAi ((m + d) + 1) := by simpa [Nat.add_assoc] using huL.1
        obtain ⟨hp, hv'_act, hueq⟩ := eq_mkChild_of_parA hu' hne_u
        rw [hpar_u] at hv'_act hueq
        have hv'_eq_v : u[peakIdx u]'hp = v := hinj hv'_act hv_mem (by dsimp only; rw [← hueq, hlbl_u, ← hveq])
        rw [hueq, hv'_eq_v]
  have htot := card_ballot_tree_total Level parA lblA hpar_mem hfib k
  have hL0 : Level 0 = setI321 m := by
    ext w
    simp only [Level, Nat.add_zero, mem_filter, mem_setAi, setI321, set321,
      Finset.card_eq_zero, blueSet_empty_iff_avoids321]
    constructor
    · rintro ⟨⟨hwP, _, _, hwI⟩, h321⟩
      exact ⟨⟨hwP, h321⟩, hwI⟩
    · rintro ⟨⟨hwP, h321⟩, hwI⟩
      exact ⟨⟨hwP, avoids3241_of_avoids321 h321, avoids4321_of_avoids321 h321, hwI⟩, h321⟩
  have hlbl0 : ∀ w ∈ Level 0, lblA w = m - 1 := by
    intro w hw
    simp only [Level, Nat.add_zero, mem_filter, Finset.card_eq_zero] at hw
    have hwlen : w.length = m := zz04 (mem_setAi.mp hw.1).1
    have hne : ¬ (blueSet w).Nonempty := by rw [hw.2]; simp
    simp only [lblA, if_neg hne, hwlen]
  change (Level k).card = cat (m - 1) * balT k (m - 1)
  rw [htot]
  have hsum : ∑ w ∈ Level 0, balT k (lblA w) = ∑ _w ∈ Level 0, balT k (m - 1) :=
    Finset.sum_congr rfl fun w hw => by rw [hlbl0 w hw]
  rw [hsum, Finset.sum_const, smul_eq_mul, hL0]
  have hcard_i : (setI321 m).card = cat (m - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    rw [hm_eq, card_setI321]
    simp
  rw [hcard_i]

lemma card_setAi_eq_gSeq (n : ℕ) : (setAi (n + 1)).card = gSeq (n + 1) := by
  cases n with
  | zero =>
    have h1 : setAi 1 = {[0]} := by
      ext w
      have hr1 : List.range 1 = [0] := rfl
      simp only [mem_setAi, mem_PermL_iff_perm, hr1, List.perm_singleton, mem_singleton]
      constructor
      · intro h; exact h.1
      · rintro rfl
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i j k l hij hjk hkl hl; simp at hl; omega
        · intro i j k l hij hjk hkl hl; simp at hl; omega
        · exact ⟨by simp, fun k hk1 hk2 => by simp at hk2; omega⟩
    rw [h1, card_singleton, gSeq]
    simp [cat_zero, balT_zero]
  | succ m =>
    -- Every w ∈ setAi (m + 2) has (blueSet w).card < m + 1 (both max = m + 1 and min = 0 are non-blue)!
    have hblue_lt : ∀ w ∈ setAi (m + 2), (blueSet w).card < m + 1 := by
      intro w hw
      have hwP : w ∈ PermL (m + 2) := (mem_setAi.mp hw).1
      have hwlen : w.length = m + 2 := zz04 hwP
      obtain ⟨i0, hi0, hval0⟩ := List.getElem_of_mem ((zz02 hwP).mpr (by omega : 0 < m + 2))
      obtain ⟨im, him, hvalm⟩ := List.getElem_of_mem ((zz02 hwP).mpr (by omega : m + 1 < m + 2))
      have hne_i : i0 ≠ im := by intro heq; subst heq; omega
      have hnb0 : i0 ∉ blueSet w := by
        rw [mem_blueSet]
        rintro ⟨_, ⟨_, _, ⟨c, _, _, hlt⟩⟩ | ⟨_, _, _, c, _, _, _, hlt, _, _⟩⟩ <;> omega
      have hnbm : im ∉ blueSet w := by
        rw [mem_blueSet]
        rintro ⟨_, hbm⟩
        refine isLRMax_not_isBlue (w := w) (i := im) ⟨him, fun a ha => ?_⟩ hbm
        have hlt := (zz02 hwP).mp (List.getElem_mem (by omega : a < w.length))
        have hne_a : w[a]'(by omega) ≠ w[im]'him := fun h => by
          have := (List.Nodup.getElem_inj_iff (PermL_nodup hwP)).mp h; omega
        omega
      have hsub : blueSet w ⊆ ((range (m + 2)).erase i0).erase im := by
        intro x hx
        rw [mem_erase, mem_erase, mem_range]
        refine ⟨fun h => hnbm (h ▸ hx), fun h => hnb0 (h ▸ hx), by have := (mem_blueSet.mp hx).1; omega⟩
      have hle := Finset.card_le_card hsub
      have hmem1 : i0 ∈ range (m + 2) := mem_range.mpr (by omega)
      have hmem2 : im ∈ (range (m + 2)).erase i0 := mem_erase.mpr ⟨Ne.symm hne_i, mem_range.mpr (by omega)⟩
      rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, Finset.card_range] at hle
      omega
    -- Partition setAi (m + 2) by k = (blueSet w).card ∈ range (m + 1)!
    have hpart : (setAi (m + 2)).card =
        ∑ k ∈ range (m + 1), ((setAi (m + 2)).filter (fun w => (blueSet w).card = k)).card := by
      have hunion : setAi (m + 2) =
          (range (m + 1)).biUnion (fun k => (setAi (m + 2)).filter (fun w => (blueSet w).card = k)) := by
        ext w
        simp only [mem_biUnion, mem_range, mem_filter]
        exact ⟨fun hw => ⟨(blueSet w).card, hblue_lt w hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
      conv_lhs => rw [hunion]
      rw [Finset.card_biUnion]
      intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [mem_filter] at hw1 hw2
      exact hne (hw1.2.symm.trans hw2.2)
    rw [hpart]
    have hterm : ∀ k ∈ range (m + 1),
        ((setAi (m + 2)).filter (fun w => (blueSet w).card = k)).card =
          cat (m + 1 - k) * balT k (m + 1 - k) := by
      intro k hk
      rw [mem_range] at hk
      have h1 := card_setAi_blue_eq (m + 2 - k) (by omega) k
      have hadd : m + 2 - k + k = m + 2 := by omega
      have hsub : m + 2 - k - 1 = m + 1 - k := by omega
      rw [hadd, hsub] at h1
      exact h1
    rw [Finset.sum_congr rfl hterm, gSeq]
    -- Reindex j = m + 1 - k (note the j = 0 term is cat 0 * balT (m + 1) 0 = 0)!
    conv_rhs => rw [Finset.sum_range_succ', Nat.sub_zero, balT_succ_zero, mul_zero, add_zero]
    symm
    refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; rw [mem_range] at hj1 hj2; omega
    · intro k hk; rw [mem_range] at hk; exact ⟨m - k, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [mem_range] at hj
      have h1 : m + 1 - (m - j) = j + 1 := by omega
      have h2 : m + 1 - (j + 1) = m - j := by omega
      rw [h1, h2]

open Classical in
lemma card_setA_eq_fSeq (n : ℕ) : (setA n).card = fSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h0 : setA 0 = {[]} := by
        ext w
        have hr0 : List.range 0 = [] := rfl
        simp only [mem_setA, mem_PermL_iff_perm, hr0, List.perm_nil, mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ l _ _ _ hl => by simp [h] at hl,
          fun _ _ _ l _ _ _ hl => by simp [h] at hl⟩⟩
      rw [h0, card_singleton, fSeq_zero]
    | succ m =>
      have hdec := card_dsum_decomp (fun w => Avoids3241 w ∧ Avoids4321 w)
        (fun _ _ hf => and_congr (avoids3241_map hf) (avoids4321_map hf))
        (fun _ _ huv => by rw [avoids3241_dsum huv, avoids4321_dsum huv]; tauto) m
      have hS : ∀ t (d : DecidablePred (fun w => Avoids3241 w ∧ Avoids4321 w)),
          (@Finset.filter _ _ d (PermL t)).card = (setA t).card :=
        fun t _ => by congr 1; ext w; simp [mem_setA]
      have hSi : ∀ t (d1 : DecidablePred (fun w => Avoids3241 w ∧ Avoids4321 w))
          (d2 : DecidablePred IsSumIndec),
          (@Finset.filter _ _ d2 (@Finset.filter _ _ d1 (PermL t))).card = (setAi t).card :=
        fun t _ _ => by congr 1; ext w; simp [mem_setAi, and_assoc]
      rw [hS, Finset.sum_congr rfl fun k _ => by rw [hSi, hS]] at hdec
      rw [hdec, fSeq_succ]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [card_setAi_eq_gSeq k, ih (m - k) (by omega)]

lemma a_eq_fSeq (n : ℕ) : OMA.S_oeis_a165543.a n = fSeq n := by
  rw [← card_setA_eq_fSeq n]
  unfold OMA.S_oeis_a165543.a
  refine Finset.card_bij (fun σ _ => oneLine σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact mem_setA.mpr ⟨Finset.mem_image.mpr ⟨σ, mem_univ σ, rfl⟩,
      avoids3241_iff.mpr hσ.1,
      avoids4321_iff.mpr hσ.2⟩
  · intro σ₁ _ σ₂ _ h
    exact oneLine_injective h
  · intro w hw
    rw [mem_setA] at hw
    obtain ⟨hwP, h3241, h4321⟩ := hw
    rw [PermL, mem_image] at hwP
    obtain ⟨σ, _, rfl⟩ := hwP
    refine ⟨σ, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨avoids3241_iff.mp h3241, avoids4321_iff.mp h4321⟩

end OMA_A165543

theorem OMA.solution : type_of% @OMA.S_oeis_a165543.main := fun n =>
  (OMA_A165543.a_eq_fSeq n).trans (OMA_A165543.b_eq_fSeq n).symm

