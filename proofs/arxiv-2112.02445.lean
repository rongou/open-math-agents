import OMAStatements.S_arxiv_2112_02445

-- Problem: Must the Spectrum of a Random Schrödinger Operator Contain an Interval?
-- Upstream: formal-conjectures statements/arxiv-2112.02445.lean:0 (declaration OMA.S_arxiv_2112_02445.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)

/-!
Disproof. The noise is Bernoulli, nu = (delta_0 + delta_1)/2, and the background is a binary
limit-periodic sequence bg n / h 0 with bg n = sum over k of tau k * d k n, where d k n is the
k-th binary digit of n. After scaling, the hopping is h 0 = 2^-192.

* va : decimation (Schur complement) of every second site; level k lives on a class mod 2^k.
* lip : the effective potential at level k minus the bare one is (1/16)-Lipschitz in sup norm.
* gap : if at some level no site of the class is resonant, the energy is not in the spectrum.
* choose_t : tau k can be chosen so that, at level k, for every energy and every noise, resonant
  sites lie in one class mod 2^(k+1). Pigeonhole over the finitely many noise patterns seen at
  level k/2.
* exists_NR : an interval of spectrum would be covered by P k sets of diameter below 16 g k.
-/

namespace Rsd

/-! ### scales -/

def gam : ℕ → ℕ
  | 0 => 64
  | k + 1 => gam k + 32 * 2 ^ (k / 2)

lemma gam_pair (i : ℕ) : gam (2 * i) = 64 * 2 ^ i ∧ gam (2 * i + 1) = 96 * 2 ^ i := by
  induction i with
  | zero => simp [gam]
  | succ i ih =>
    have h1 : gam (2 * (i + 1)) = 64 * 2 ^ (i + 1) := by
      have : 2 * (i + 1) = (2 * i + 1) + 1 := by ring
      rw [this, gam, ih.2]
      have : (2 * i + 1) / 2 = i := by omega
      rw [this]; ring
    refine ⟨h1, ?_⟩
    rw [gam, h1]
    have : (2 * (i + 1)) / 2 = i + 1 := by omega
    rw [this]; ring

lemma gam_lower (k : ℕ) : 64 * 2 ^ (k / 2) ≤ gam k := by
  rcases Nat.even_or_odd' k with ⟨i, h | h⟩
  · subst h; rw [(gam_pair i).1]; simp
  · subst h; rw [(gam_pair i).2]
    have : (2 * i + 1) / 2 = i := by omega
    rw [this]; omega

lemma gam_upper (k : ℕ) : gam k ≤ 96 * 2 ^ (k / 2) := by
  rcases Nat.even_or_odd' k with ⟨i, h | h⟩
  · subst h; rw [(gam_pair i).1]; simp
  · subst h; rw [(gam_pair i).2]
    have : (2 * i + 1) / 2 = i := by omega
    rw [this]

noncomputable def g (k : ℕ) : ℝ := (1 / 2) ^ gam k
noncomputable def h (k : ℕ) : ℝ := (1 / 2) ^ (64 * 2 ^ k + 2 * gam k)

lemma g_pos (k : ℕ) : 0 < g k := by unfold g; positivity
lemma h_pos (k : ℕ) : 0 < h k := by unfold h; positivity

lemma half_le {m n : ℕ} (hmn : m ≤ n) : ((1 / 2 : ℝ)) ^ n ≤ (1 / 2) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn

lemma h_sq (k : ℕ) : h k ^ 2 ≤ g k * h (k + 1) := by
  unfold h g
  rw [← pow_mul, ← pow_add]
  apply half_le
  have := gam_lower k
  rw [gam, pow_succ]; omega

lemma h_le_g (k : ℕ) : h k ≤ (1 / 2) ^ (k + 8) * g k := by
  unfold h g
  rw [← pow_add]
  apply half_le
  have : k < 2 ^ k := Nat.lt_two_pow_self
  omega

lemma h_le_g' (k : ℕ) : h k ≤ g k / 16 := by
  refine (h_le_g k).trans ?_
  have : ((1 / 2 : ℝ)) ^ (k + 8) ≤ 1 / 16 := by
    calc ((1 / 2 : ℝ)) ^ (k + 8) ≤ (1 / 2) ^ 4 := half_le (by omega)
      _ = 1 / 16 := by norm_num
  have := mul_le_mul_of_nonneg_right this (g_pos k).le
  linarith

lemma gam_mono {i j : ℕ} (hij : i ≤ j) : gam i ≤ gam j := by
  induction hij with
  | refl => rfl
  | step _ ih => exact ih.trans (by rw [gam]; omega)

lemma h_anti {i j : ℕ} (hij : i ≤ j) : h j ≤ h i := by
  unfold h
  apply half_le
  have := gam_mono hij
  have : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
  omega

lemma gam_gap (i : ℕ) (k : ℕ) : gam k + i ≤ gam (k + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : gam (k + (i + 1)) = gam (k + i) + 32 * 2 ^ ((k + i) / 2) := rfl
    have h2 : 0 < 2 ^ ((k + i) / 2) := by positivity
    omega

lemma g_geom (i k : ℕ) : g (k + i) ≤ g k * (1 / 2) ^ i := by
  unfold g
  rw [← pow_add]
  exact half_le (gam_gap i k)

lemma scale_lag (k : ℕ) : ((k - k / 2 : ℕ) : ℝ) * (2 * h (k / 2 + 1)) ≤ g k := by
  have h0 : (k - k / 2 : ℕ) ≤ 2 ^ (k / 2) := by
    have : k / 2 < 2 ^ (k / 2) := Nat.lt_two_pow_self
    omega
  have h1 : ((k - k / 2 : ℕ) : ℝ) ≤ 2 ^ (k / 2) := by exact_mod_cast h0
  have h2 : h (k / 2 + 1) ≤ (1 / 2) ^ (k / 2 + 1) * g k := by
    unfold h g
    rw [← pow_add]
    apply half_le
    have := gam_upper k
    have : k / 2 < 2 ^ (k / 2) := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  calc ((k - k / 2 : ℕ) : ℝ) * (2 * h (k / 2 + 1))
      ≤ 2 ^ (k / 2) * (2 * ((1 / 2) ^ (k / 2 + 1) * g k)) := by
        have := h_pos (k / 2 + 1)
        gcongr
    _ = g k := by
        rw [pow_succ]
        have : (2 : ℝ) ^ (k / 2) * (1 / 2) ^ (k / 2) = 1 := by
          rw [← mul_pow]; norm_num
        linear_combination g k * this

/-- number of patterns -/
def P (k : ℕ) : ℕ := 2 ^ (2 * k + 2 + 4 * 2 ^ (k / 2))

lemma scale_grid (k : ℕ) : 16 * g (k + 1) * (P (k + 1) + 1) ≤ g k / 64 := by
  have h1 : (P (k + 1) : ℝ) + 1 ≤ 2 ^ (2 * k + 5 + 4 * 2 ^ ((k + 1) / 2)) := by
    have : P (k + 1) + 1 ≤ 2 ^ (2 * k + 5 + 4 * 2 ^ ((k + 1) / 2)) := by
      have e : 2 ^ (2 * k + 5 + 4 * 2 ^ ((k + 1) / 2)) = 2 * P (k + 1) := by
        unfold P; rw [← pow_succ']; congr 1; ring
      have : 0 < P (k + 1) := by unfold P; positivity
      omega
    exact_mod_cast this
  have h2 : g (k + 1) ≤ (1 / 2) ^ (10 + (2 * k + 5 + 4 * 2 ^ ((k + 1) / 2))) * g k := by
    unfold g
    rw [← pow_add]
    apply half_le
    rw [gam]
    have a1 : 2 ^ ((k + 1) / 2) ≤ 2 * 2 ^ (k / 2) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : k / 2 < 2 ^ (k / 2) := Nat.lt_two_pow_self
    omega
  have g0 := g_pos k
  have g1 := g_pos (k + 1)
  set X : ℕ := 2 * k + 5 + 4 * 2 ^ ((k + 1) / 2) with hX
  have hone : (2 : ℝ) ^ X * (1 / 2) ^ X = 1 := by rw [← mul_pow]; norm_num
  calc 16 * g (k + 1) * (P (k + 1) + 1)
      ≤ 16 * ((1 / 2) ^ (10 + X) * g k) * 2 ^ X := by gcongr
    _ = g k / 64 := by
        rw [pow_add]
        linear_combination (g k / 64) * hone

/-! ### decimation -/

noncomputable def va (e : ℤ → ℝ) : ℕ → (ℤ → ℝ) × (ℤ → ℝ)
  | 0 => (e, fun _ => h 0)
  | k + 1 =>
    (fun n => (va e k).1 n - (va e k).2 (n - 2 ^ k) * (va e k).2 (n - 2 ^ k) / (va e k).1 (n - 2 ^ k)
        - (va e k).2 n * (va e k).2 n / (va e k).1 (n + 2 ^ k),
     fun n => (va e k).2 n * (va e k).2 (n + 2 ^ k) / (va e k).1 (n + 2 ^ k))

noncomputable def v (e : ℤ → ℝ) (k : ℕ) (n : ℤ) : ℝ := (va e k).1 n
noncomputable def a (e : ℤ → ℝ) (k : ℕ) (n : ℤ) : ℝ := (va e k).2 n

lemma v_zero (e : ℤ → ℝ) (n : ℤ) : v e 0 n = e n := rfl
lemma a_zero (e : ℤ → ℝ) (n : ℤ) : a e 0 n = h 0 := rfl
lemma v_succ (e : ℤ → ℝ) (k : ℕ) (n : ℤ) : v e (k + 1) n =
    v e k n - a e k (n - 2 ^ k) * a e k (n - 2 ^ k) / v e k (n - 2 ^ k)
      - a e k n * a e k n / v e k (n + 2 ^ k) := rfl
lemma a_succ (e : ℤ → ℝ) (k : ℕ) (n : ℤ) : a e (k + 1) n =
    a e k n * a e k (n + 2 ^ k) / v e k (n + 2 ^ k) := rfl

def Hyp (e : ℤ → ℝ) (c : ℤ) (k : ℕ) : Prop :=
  ∀ j < k, ∀ m : ℤ, (2 : ℤ) ^ (j + 1) ∣ m - c - 2 ^ j → g j ≤ |v e j m|

lemma Hyp.mono {e : ℤ → ℝ} {c : ℤ} {k l : ℕ} (H : Hyp e c l) (hkl : k ≤ l) : Hyp e c k :=
  fun j hj m hm => H j (hj.trans_le hkl) m hm

lemma dvd_low {k : ℕ} {x : ℤ} (hx : (2 : ℤ) ^ (k + 1) ∣ x) : (2 : ℤ) ^ k ∣ x :=
  (pow_dvd_pow 2 (Nat.le_succ k)).trans hx

lemma dvd_aux1 {k : ℕ} {n c : ℤ} (hn : (2 : ℤ) ^ (k + 1) ∣ n - c) :
    (2 : ℤ) ^ (k + 1) ∣ (n + 2 ^ k) - c - 2 ^ k := by
  have : (n + 2 ^ k) - c - 2 ^ k = n - c := by ring
  rwa [this]

lemma dvd_aux2 {k : ℕ} {n c : ℤ} (hn : (2 : ℤ) ^ (k + 1) ∣ n - c) :
    (2 : ℤ) ^ (k + 1) ∣ (n - 2 ^ k) - c - 2 ^ k := by
  have : (n - 2 ^ k) - c - 2 ^ k = n - c - 2 ^ (k + 1) := by ring
  rw [this]; exact dvd_sub hn (dvd_refl _)

lemma dvd_aux3 {k : ℕ} {n c : ℤ} (hn : (2 : ℤ) ^ (k + 1) ∣ n - c) :
    (2 : ℤ) ^ k ∣ (n + 2 ^ k) - c := by
  have : (n + 2 ^ k) - c = n - c + 2 ^ k := by ring
  rw [this]; exact dvd_add (dvd_low hn) (dvd_refl _)

lemma dvd_aux4 {k : ℕ} {n c : ℤ} (hn : (2 : ℤ) ^ (k + 1) ∣ n - c) :
    (2 : ℤ) ^ k ∣ (n - 2 ^ k) - c := by
  have : (n - 2 ^ k) - c = n - c - 2 ^ k := by ring
  rw [this]; exact dvd_sub (dvd_low hn) (dvd_refl _)

lemma quot_bound {k : ℕ} {X Y Z : ℝ} (hX : |X| ≤ h k) (hY : |Y| ≤ h k) (hZ : g k ≤ |Z|) :
    |X * Y / Z| ≤ h (k + 1) := by
  have g0 := g_pos k
  have h0 := h_pos k
  rw [abs_div, abs_mul, div_le_iff₀ (g0.trans_le hZ)]
  calc |X| * |Y| ≤ h k * h k := by gcongr
    _ = h k ^ 2 := by ring
    _ ≤ g k * h (k + 1) := h_sq k
    _ ≤ |Z| * h (k + 1) := by have := h_pos (k + 1); gcongr
    _ = h (k + 1) * |Z| := by ring

lemma a_bound {e : ℤ → ℝ} {c : ℤ} : ∀ {k : ℕ}, Hyp e c k → ∀ n : ℤ, (2 : ℤ) ^ k ∣ n - c →
    |a e k n| ≤ h k := by
  intro k
  induction k with
  | zero => intro _ n _; rw [a_zero, abs_of_pos (h_pos 0)]
  | succ k ih =>
    intro H n hn
    have H' := H.mono (Nat.le_succ k)
    rw [a_succ]
    exact quot_bound (ih H' n (dvd_low hn)) (ih H' _ (dvd_aux3 hn))
      (H k (Nat.lt_succ_self k) _ (dvd_aux1 hn))

lemma v_step {e : ℤ → ℝ} {c : ℤ} {k : ℕ} (H : Hyp e c (k + 1)) (n : ℤ)
    (hn : (2 : ℤ) ^ (k + 1) ∣ n - c) : |v e (k + 1) n - v e k n| ≤ 2 * h (k + 1) := by
  have H' := H.mono (Nat.le_succ k)
  have q1 := quot_bound (a_bound H' _ (dvd_aux4 hn)) (a_bound H' _ (dvd_aux4 hn))
    (H k (Nat.lt_succ_self k) _ (dvd_aux2 hn))
  have q2 := quot_bound (a_bound H' _ (dvd_low hn)) (a_bound H' _ (dvd_low hn))
    (H k (Nat.lt_succ_self k) _ (dvd_aux1 hn))
  rw [v_succ]
  rw [abs_le] at *
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]

lemma v_lag {e : ℤ → ℝ} {c : ℤ} (j : ℕ) : ∀ i : ℕ, Hyp e c (j + i) → ∀ n : ℤ,
    (2 : ℤ) ^ (j + i) ∣ n - c → |v e (j + i) n - v e j n| ≤ i * (2 * h (j + 1)) := by
  intro i
  induction i with
  | zero => intro _ n _; simp
  | succ i ih =>
    intro H n hn
    have e1 := ih (H.mono (by omega)) n (dvd_low hn)
    have e2 := v_step (k := j + i) H n hn
    have e3 : h (j + i + 1) ≤ h (j + 1) := h_anti (by omega)
    have : v e (j + (i + 1)) n - v e j n
        = (v e (j + i + 1) n - v e (j + i) n) + (v e (j + i) n - v e j n) := by
      rw [← add_assoc]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

lemma quot_lip {k : ℕ} {X Y Z X' Y' Z' ρ : ℝ} (hρ : 0 ≤ ρ) (hX' : |X'| ≤ h k)
    (hY : |Y| ≤ h k) (hY' : |Y'| ≤ h k) (hZ : g k ≤ |Z|) (hZ' : g k ≤ |Z'|)
    (dX : |X - X'| ≤ ρ) (dY : |Y - Y'| ≤ ρ) (dZ : |Z - Z'| ≤ 2 * ρ) :
    |X * Y / Z - X' * Y' / Z'| ≤ 4 * (h k / g k) * ρ := by
  have g0 := g_pos k
  have h0 := h_pos k
  have Z0 : Z ≠ 0 := by rw [← abs_pos]; exact g0.trans_le hZ
  have Z0' : Z' ≠ 0 := by rw [← abs_pos]; exact g0.trans_le hZ'
  set t := h k / g k with ht
  have t0 : 0 < t := div_pos h0 g0
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one g0]; have := h_le_g' k; linarith
  have q : ∀ {x z : ℝ}, |x| ≤ h k → g k ≤ |z| → |x / z| ≤ t := by
    intro x z hx hz
    rw [abs_div, ht]
    gcongr
  have id : X * Y / Z - X' * Y' / Z'
      = (X - X') * (Y / Z) + (X' / Z) * (Y - Y') + (X' / Z) * (Y' / Z') * (Z' - Z) := by
    field_simp; ring
  rw [id]
  have b1 : |(X - X') * (Y / Z)| ≤ ρ * t := by
    rw [abs_mul]; exact mul_le_mul dX (q hY hZ) (abs_nonneg _) hρ
  have b2 : |(X' / Z) * (Y - Y')| ≤ t * ρ := by
    rw [abs_mul]; exact mul_le_mul (q hX' hZ) dY (abs_nonneg _) t0.le
  have b3 : |(X' / Z) * (Y' / Z') * (Z' - Z)| ≤ t * 1 * (2 * ρ) := by
    rw [abs_mul, abs_mul]
    have dZ' : |Z' - Z| ≤ 2 * ρ := by rwa [abs_sub_comm]
    have := q hX' hZ
    have := (q hY' hZ').trans t1
    gcongr
  calc _ ≤ |(X - X') * (Y / Z)| + |(X' / Z) * (Y - Y')| + |(X' / Z) * (Y' / Z') * (Z' - Z)| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ ρ * t + t * ρ + t * 1 * (2 * ρ) := by gcongr
    _ = 4 * t * ρ := by ring

lemma t_small (k : ℕ) : h k / g k ≤ (1 / 2) ^ (k + 8) := by
  rw [div_le_iff₀ (g_pos k)]; exact h_le_g k

lemma lip {e f : ℤ → ℝ} {c d : ℤ} : ∀ {k : ℕ}, Hyp e c k → Hyp f d k → ∀ (n m : ℤ) (ρ : ℝ),
    (2 : ℤ) ^ k ∣ n - c → (2 : ℤ) ^ k ∣ m - d → 0 ≤ ρ →
    ((∀ i : ℤ, 0 < i → i < 2 ^ k → |e (n + i) - f (m + i)| ≤ ρ) → |a e k n - a f k m| ≤ ρ) ∧
    ((∀ i : ℤ, -2 ^ k < i → i < 2 ^ k → |e (n + i) - f (m + i)| ≤ ρ) →
      |(v e k n - v f k m) - (e n - f m)| ≤ 1 / 16 * (1 - (1 / 2) ^ k) * ρ) := by
  intro k
  induction k with
  | zero =>
    intro _ _ n m ρ _ _ hρ
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simp [a_zero, hρ]
    · simp [v_zero]
  | succ k ih =>
    intro He Hf n m ρ hn hm hρ
    have He' := He.mono (Nat.le_succ k)
    have Hf' := Hf.mono (Nat.le_succ k)
    have pp : (0 : ℤ) < 2 ^ k := by positivity
    have ps : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have tk := t_small k
    have t0 : 0 < h k / g k := div_pos (h_pos k) (g_pos k)
    have half0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    -- generic: from the local bound at the centre get the bound on v
    have vb : ∀ x y : ℝ, |x - y| ≤ 1 / 16 * (1 - (1 / 2) ^ k) * ρ → |y| ≤ ρ → |x| ≤ 2 * ρ := by
      intro x y h1 h2
      have : |x| ≤ |x - y| + |y| := by
        calc |x| = |(x - y) + y| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      nlinarith
    have small : 4 * (h k / g k) * ρ ≤ 1 / 16 * (1 / 2) ^ (k + 2) * ρ := by
      apply mul_le_mul_of_nonneg_right _ hρ
      have : ((1 / 2 : ℝ)) ^ (k + 8) = 1 / 4 * (1 / 16) * (1 / 2) ^ (k + 2) := by ring
      linarith
    constructor
    · intro hw
      rw [a_succ, a_succ]
      have A1 := (ih He' Hf' n m ρ (dvd_low hn) (dvd_low hm) hρ).1
        (fun i h1 h2 => hw i h1 (by omega))
      have A2 := (ih He' Hf' (n + 2 ^ k) (m + 2 ^ k) ρ (dvd_aux3 hn) (dvd_aux3 hm) hρ).1
        (fun i h1 h2 => by
          have := hw (2 ^ k + i) (by omega) (by omega)
          rwa [← add_assoc, ← add_assoc] at this)
      have V := (ih He' Hf' (n + 2 ^ k) (m + 2 ^ k) ρ (dvd_aux3 hn) (dvd_aux3 hm) hρ).2
        (fun i h1 h2 => by
          have := hw (2 ^ k + i) (by omega) (by omega)
          rwa [← add_assoc, ← add_assoc] at this)
      have V' := vb _ _ V (hw (2 ^ k) pp (by omega))
      have Q := quot_lip hρ (a_bound Hf' m (dvd_low hm)) (a_bound He' _ (dvd_aux3 hn))
        (a_bound Hf' _ (dvd_aux3 hm)) (He k (Nat.lt_succ_self k) _ (dvd_aux1 hn))
        (Hf k (Nat.lt_succ_self k) _ (dvd_aux1 hm)) A1 A2 V'
      refine Q.trans (small.trans ?_)
      have : ((1 / 2 : ℝ)) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    · intro hw
      have A1 := (ih He' Hf' n m ρ (dvd_low hn) (dvd_low hm) hρ).1
        (fun i h1 h2 => hw i (by omega) (by omega))
      have A2 := (ih He' Hf' (n - 2 ^ k) (m - 2 ^ k) ρ (dvd_aux4 hn) (dvd_aux4 hm) hρ).1
        (fun i h1 h2 => by
          have := hw (-2 ^ k + i) (by omega) (by omega)
          rwa [← add_assoc, ← add_assoc] at this)
      have V0 := (ih He' Hf' n m ρ (dvd_low hn) (dvd_low hm) hρ).2
        (fun i h1 h2 => hw i (by omega) (by omega))
      have V1 := vb _ _ ((ih He' Hf' (n + 2 ^ k) (m + 2 ^ k) ρ (dvd_aux3 hn) (dvd_aux3 hm) hρ).2
        (fun i h1 h2 => by
          have := hw (2 ^ k + i) (by omega) (by omega)
          rwa [← add_assoc, ← add_assoc] at this)) (hw (2 ^ k) (by omega) (by omega))
      have V2 := vb _ _ ((ih He' Hf' (n - 2 ^ k) (m - 2 ^ k) ρ (dvd_aux4 hn) (dvd_aux4 hm) hρ).2
        (fun i h1 h2 => by
          have := hw (-2 ^ k + i) (by omega) (by omega)
          rwa [← add_assoc, ← add_assoc] at this)) (hw (-2 ^ k) (by omega) (by omega))
      have Q1 := quot_lip hρ (a_bound Hf' m (dvd_low hm)) (a_bound He' n (dvd_low hn))
        (a_bound Hf' m (dvd_low hm)) (He k (Nat.lt_succ_self k) _ (dvd_aux1 hn))
        (Hf k (Nat.lt_succ_self k) _ (dvd_aux1 hm)) A1 A1 V1
      have Q2 := quot_lip hρ (a_bound Hf' _ (dvd_aux4 hm)) (a_bound He' _ (dvd_aux4 hn))
        (a_bound Hf' _ (dvd_aux4 hm)) (He k (Nat.lt_succ_self k) _ (dvd_aux2 hn))
        (Hf k (Nat.lt_succ_self k) _ (dvd_aux2 hm)) A2 A2 V2
      rw [v_succ, v_succ]
      have hh : ((1 / 2 : ℝ)) ^ (k + 2) = (1 / 2) ^ k / 4 := by ring
      have hh' : ((1 / 2 : ℝ)) ^ (k + 1) = (1 / 2) ^ k / 2 := by ring
      rw [hh] at small
      rw [hh']
      have Q1' := Q1.trans small
      have Q2' := Q2.trans small
      rw [abs_le] at *
      constructor <;> nlinarith [Q1'.1, Q1'.2, Q2'.1, Q2'.2, V0.1, V0.2]


/-! ### spectral gap when some level is entirely non-resonant -/

noncomputable def R (e : ℤ → ℝ) (k : ℕ) (u : ℤ →₀ ℝ) (n : ℤ) : ℝ :=
  v e k n * u n - a e k n * u (n + 2 ^ k) - a e k (n - 2 ^ k) * u (n - 2 ^ k)

noncomputable def chi (c : ℤ) (k : ℕ) (n : ℤ) : ℝ := by
  classical exact if (2 : ℤ) ^ k ∣ n - c then 1 else 0

lemma chi_nonneg (c : ℤ) (k : ℕ) (n : ℤ) : 0 ≤ chi c k n := by
  unfold chi; split_ifs <;> norm_num

lemma chi_of {c : ℤ} {k : ℕ} {n : ℤ} (hn : (2 : ℤ) ^ k ∣ n - c) : chi c k n = 1 := by
  unfold chi; rw [if_pos hn]

lemma chi_not {c : ℤ} {k : ℕ} {n : ℤ} (hn : ¬ (2 : ℤ) ^ k ∣ n - c) : chi c k n = 0 := by
  unfold chi; rw [if_neg hn]

lemma two_class {k : ℕ} {x : ℤ} (hx : (2 : ℤ) ^ k ∣ x) (hx' : ¬ (2 : ℤ) ^ (k + 1) ∣ x) :
    (2 : ℤ) ^ (k + 1) ∣ x - 2 ^ k := by
  obtain ⟨y, rfl⟩ := hx
  rcases Int.even_or_odd' y with ⟨z, hz | hz⟩
  · exact absurd ⟨z, by rw [hz]; ring⟩ hx'
  · exact ⟨z, by rw [hz]; ring⟩

lemma two_class' {k : ℕ} {x : ℤ} (hx : (2 : ℤ) ^ (k + 1) ∣ x - 2 ^ k) :
    ¬ (2 : ℤ) ^ (k + 1) ∣ x := by
  intro h1
  have h2 : (2 : ℤ) ^ (k + 1) ∣ 2 ^ k := by
    have := dvd_sub h1 hx
    simpa using this
  have h3 := Int.le_of_dvd (by positivity) h2
  have h4 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have h5 : (0 : ℤ) < 2 ^ k := by positivity
  omega

lemma chi_split (c : ℤ) (k : ℕ) (n : ℤ) :
    chi c k n = chi c (k + 1) n + chi (c + 2 ^ k) (k + 1) n := by
  have e1 : n - (c + 2 ^ k) = n - c - 2 ^ k := by ring
  by_cases h1 : (2 : ℤ) ^ k ∣ n - c
  · rw [chi_of h1]
    by_cases h2 : (2 : ℤ) ^ (k + 1) ∣ n - c
    · rw [chi_of h2, chi_not, add_zero]
      intro h3
      rw [e1] at h3
      exact two_class' h3 h2
    · rw [chi_not h2, chi_of, zero_add]
      rw [e1]; exact two_class h1 h2
  · rw [chi_not h1, chi_not (fun h2 => h1 (dvd_low h2)), chi_not, add_zero]
    intro h3
    rw [e1] at h3
    apply h1
    have := dvd_add (dvd_low h3) (dvd_refl ((2 : ℤ) ^ k))
    simpa using this

lemma chi_shift_sub (c : ℤ) (k : ℕ) (n : ℤ) :
    chi c (k + 1) (n - 2 ^ k) = chi (c + 2 ^ k) (k + 1) n := by
  unfold chi
  have : n - 2 ^ k - c = n - (c + 2 ^ k) := by ring
  rw [this]

lemma chi_shift_add (c : ℤ) (k : ℕ) (n : ℤ) :
    chi c (k + 1) (n + 2 ^ k) = chi (c + 2 ^ k) (k + 1) n := by
  unfold chi
  have : n + 2 ^ k - c = (n - (c + 2 ^ k)) + 2 ^ (k + 1) := by ring
  exact if_congr (by rw [this]; exact dvd_add_left (dvd_refl _)) rfl rfl

lemma chi_shift_add' (c : ℤ) (k : ℕ) (n : ℤ) : chi c k (n + 2 ^ k) = chi c k n := by
  unfold chi
  have : n + 2 ^ k - c = (n - c) + 2 ^ k := by ring
  exact if_congr (by rw [this]; exact dvd_add_left (dvd_refl _)) rfl rfl

lemma chi_shift_sub' (c : ℤ) (k : ℕ) (n : ℤ) : chi c k (n - 2 ^ k) = chi c k n := by
  unfold chi
  have : n - 2 ^ k - c = (n - c) - 2 ^ k := by ring
  exact if_congr (by rw [this]; exact dvd_sub_left (dvd_refl _)) rfl rfl

/-- finite support -/
def FS (f : ℤ → ℝ) : Prop := (Function.support f).Finite

lemma FS.summable {f : ℤ → ℝ} (hf : FS f) : Summable f := summable_of_hasFiniteSupport hf

lemma fs_u (u : ℤ →₀ ℝ) : FS u := by
  unfold FS; exact u.hasFiniteSupport

lemma FS.shift {f : ℤ → ℝ} (hf : FS f) (s : ℤ) : FS (fun n => f (n + s)) := by
  unfold FS at *
  have : Function.support (fun n => f (n + s)) = (fun n => n + s) ⁻¹' Function.support f := rfl
  rw [this]
  exact hf.preimage (add_left_injective s).injOn

lemma FS.mul_left {f : ℤ → ℝ} (hf : FS f) (b : ℤ → ℝ) : FS (fun n => b n * f n) := by
  unfold FS at *
  refine hf.subset ?_
  intro n hn
  rw [Function.mem_support] at *
  exact right_ne_zero_of_mul hn

lemma FS.sq {f : ℤ → ℝ} (hf : FS f) : FS (fun n => f n ^ 2) := by
  unfold FS at *
  refine hf.subset ?_
  intro n hn
  rw [Function.mem_support] at *
  intro h0; apply hn; rw [h0]; norm_num

lemma FS.sub {f f' : ℤ → ℝ} (hf : FS f) (hf' : FS f') : FS (fun n => f n - f' n) := by
  unfold FS at *
  refine (hf.union hf').subset ?_
  intro n hn
  rw [Function.mem_support] at hn
  by_contra hc
  rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not, not_not] at hc
  apply hn; rw [hc.1, hc.2]; norm_num

lemma fs_R (e : ℤ → ℝ) (k : ℕ) (u : ℤ →₀ ℝ) : FS (R e k u) := by
  have h1 := (fs_u u).mul_left (v e k)
  have h2 := ((fs_u u).shift (2 ^ k)).mul_left (a e k)
  have h3 := ((fs_u u).shift (-2 ^ k)).mul_left (fun n => a e k (n - 2 ^ k))
  exact (h1.sub h2).sub h3

lemma tsum_shift_add (f : ℤ → ℝ) (s : ℤ) : ∑' n : ℤ, f (n + s) = ∑' n : ℤ, f n :=
  (Equiv.addRight s).tsum_eq f

lemma R_succ {e : ℤ → ℝ} {k : ℕ} {n : ℤ} (u : ℤ →₀ ℝ) (h1 : v e k (n + 2 ^ k) ≠ 0)
    (h2 : v e k (n - 2 ^ k) ≠ 0) :
    R e (k + 1) u n = R e k u n + a e k n / v e k (n + 2 ^ k) * R e k u (n + 2 ^ k)
      + a e k (n - 2 ^ k) / v e k (n - 2 ^ k) * R e k u (n - 2 ^ k) := by
  unfold R
  have p1 : n + 2 ^ k + 2 ^ k = n + 2 ^ (k + 1) := by ring
  have p2 : n + 2 ^ k - 2 ^ k = n := by ring
  have p3 : n - 2 ^ k + 2 ^ k = n := by ring
  have p4 : n - 2 ^ k - 2 ^ k = n - 2 ^ (k + 1) := by ring
  have p5 : n - 2 ^ (k + 1) + 2 ^ k = n - 2 ^ k := by ring
  rw [v_succ, a_succ, a_succ, p1, p2, p3, p4, p5]
  field_simp
  ring

/-- sums over a class -/
noncomputable def S (c : ℤ) (k : ℕ) (f : ℤ → ℝ) : ℝ := ∑' n : ℤ, chi c k n * f n ^ 2

lemma S_split (c : ℤ) (k : ℕ) {f : ℤ → ℝ} (hf : FS f) :
    S c k f = S c (k + 1) f + S (c + 2 ^ k) (k + 1) f := by
  unfold S
  rw [← Summable.tsum_add (hf.sq.mul_left _).summable (hf.sq.mul_left _).summable]
  congr 1; ext n
  rw [chi_split]; ring

lemma S_nonneg (c : ℤ) (k : ℕ) (f : ℤ → ℝ) : 0 ≤ S c k f :=
  tsum_nonneg fun n => mul_nonneg (chi_nonneg _ _ _) (sq_nonneg _)

lemma S_shift_add (c : ℤ) (k : ℕ) (f : ℤ → ℝ) :
    ∑' n : ℤ, chi c (k + 1) n * f (n + 2 ^ k) ^ 2 = S (c + 2 ^ k) (k + 1) f := by
  unfold S
  rw [← tsum_shift_add (fun n => chi (c + 2 ^ k) (k + 1) n * f n ^ 2) (2 ^ k)]
  congr 1; ext n
  rw [← chi_shift_sub, add_sub_cancel_right]

lemma S_shift_sub (c : ℤ) (k : ℕ) (f : ℤ → ℝ) :
    ∑' n : ℤ, chi c (k + 1) n * f (n - 2 ^ k) ^ 2 = S (c + 2 ^ k) (k + 1) f := by
  unfold S
  rw [← tsum_shift_add (fun n => chi (c + 2 ^ k) (k + 1) n * f n ^ 2) (-2 ^ k)]
  congr 1; ext n
  rw [← chi_shift_add]
  have : n + -2 ^ k + 2 ^ k = n := by ring
  rw [this]; rfl

lemma S_shift_add2 (c : ℤ) (k : ℕ) (f : ℤ → ℝ) :
    ∑' n : ℤ, chi (c + 2 ^ k) (k + 1) n * f (n + 2 ^ k) ^ 2 = S c (k + 1) f := by
  unfold S
  rw [← tsum_shift_add (fun n => chi c (k + 1) n * f n ^ 2) (2 ^ k)]
  congr 1; ext n
  rw [← chi_shift_add]

lemma S_shift_sub2 (c : ℤ) (k : ℕ) (f : ℤ → ℝ) :
    ∑' n : ℤ, chi (c + 2 ^ k) (k + 1) n * f (n - 2 ^ k) ^ 2 = S c (k + 1) f := by
  unfold S
  rw [← tsum_shift_add (fun n => chi c (k + 1) n * f n ^ 2) (-2 ^ k)]
  congr 1; ext n
  rw [← chi_shift_sub]; rfl

lemma S_shift_add3 (c : ℤ) (k : ℕ) (f : ℤ → ℝ) :
    ∑' n : ℤ, chi c k n * f (n + 2 ^ k) ^ 2 = S c k f := by
  unfold S
  rw [← tsum_shift_add (fun n => chi c k n * f n ^ 2) (2 ^ k)]
  congr 1; ext n
  rw [chi_shift_add']

lemma S_shift_sub3 (c : ℤ) (k : ℕ) (f : ℤ → ℝ) :
    ∑' n : ℤ, chi c k n * f (n - 2 ^ k) ^ 2 = S c k f := by
  unfold S
  rw [← tsum_shift_add (fun n => chi c k n * f n ^ 2) (-2 ^ k)]
  congr 1; ext n
  have := chi_shift_sub' c k n
  rw [← this]; rfl

lemma three_sq (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

lemma sq_le_of_abs {x y : ℝ} (hxy : |x| ≤ |y|) : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr hxy

lemma abs_mul_sq {α x : ℝ} (hα : |α| ≤ 1) : (α * x) ^ 2 ≤ x ^ 2 := by
  apply sq_le_of_abs
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hα

/-- top level -/
lemma gap_top {e : ℤ → ℝ} {c : ℤ} {k : ℕ} (H : Hyp e c k)
    (N : ∀ n : ℤ, (2 : ℤ) ^ k ∣ n - c → g k ≤ |v e k n|) (u : ℤ →₀ ℝ) :
    S c k u ≤ 8 / g k ^ 2 * S c k (R e k u) := by
  have g0 := g_pos k
  have pt : ∀ n, chi c k n * (u n) ^ 2 ≤ 3 / g k ^ 2 * (chi c k n * R e k u n ^ 2)
      + 1 / 16 * (chi c k n * u (n + 2 ^ k) ^ 2) + 1 / 16 * (chi c k n * u (n - 2 ^ k) ^ 2) := by
    intro n
    by_cases hn : (2 : ℤ) ^ k ∣ n - c
    · rw [chi_of hn]
      have hv := N n hn
      have v0 : v e k n ≠ 0 := by rw [← abs_pos]; exact g0.trans_le hv
      have id : u n = R e k u n / v e k n + a e k n / v e k n * u (n + 2 ^ k)
          + a e k (n - 2 ^ k) / v e k n * u (n - 2 ^ k) := by
        unfold R; field_simp; ring
      have b1 : |a e k n / v e k n| ≤ 1 / 16 := by
        rw [abs_div, div_le_iff₀ (g0.trans_le hv)]
        have := a_bound H n hn; have := h_le_g' k; linarith
      have b2 : |a e k (n - 2 ^ k) / v e k n| ≤ 1 / 16 := by
        rw [abs_div, div_le_iff₀ (g0.trans_le hv)]
        have hn' : (2 : ℤ) ^ k ∣ n - 2 ^ k - c := by
          have : n - 2 ^ k - c = n - c - 2 ^ k := by ring
          rw [this]; exact dvd_sub hn (dvd_refl _)
        have := a_bound H _ hn'; have := h_le_g' k; linarith
      have c1 : (R e k u n / v e k n) ^ 2 ≤ 1 / g k ^ 2 * R e k u n ^ 2 := by
        rw [div_pow]
        rw [one_div_mul_eq_div]
        have : g k ^ 2 ≤ v e k n ^ 2 := by
          rw [← sq_abs (v e k n)]; gcongr
        gcongr
      have c2 : ∀ {α x : ℝ}, |α| ≤ 1 / 16 → (α * x) ^ 2 ≤ 1 / 48 * x ^ 2 := by
        intro α x hα
        have : α ^ 2 ≤ 1 / 48 := by
          rw [← sq_abs]
          have := abs_nonneg α
          nlinarith
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have c3 := c2 (x := u (n + 2 ^ k)) b1
      have c4 := c2 (x := u (n - 2 ^ k)) b2
      have c5 := three_sq (R e k u n / v e k n) (a e k n / v e k n * u (n + 2 ^ k))
        (a e k (n - 2 ^ k) / v e k n * u (n - 2 ^ k))
      rw [← id] at c5
      have e3 : 3 / g k ^ 2 * (1 * R e k u n ^ 2) = 3 * (1 / g k ^ 2 * R e k u n ^ 2) := by ring
      rw [e3]
      linarith
    · rw [chi_not hn]; simp
  have fu := fs_u u
  have fr := fs_R e k u
  have s1 := (fu.sq.mul_left (chi c k)).summable
  have s2 := (fr.sq.mul_left (chi c k)).summable
  have s3 := ((fu.shift (2 ^ k)).sq.mul_left (chi c k)).summable
  have s4 : Summable (fun n => chi c k n * u (n - 2 ^ k) ^ 2) :=
    ((fu.shift (-2 ^ k)).sq.mul_left (chi c k)).summable
  have key : S c k u ≤ 3 / g k ^ 2 * S c k (R e k u) + 1 / 16 * S c k u + 1 / 16 * S c k u := by
    calc S c k u ≤ ∑' n, (3 / g k ^ 2 * (chi c k n * R e k u n ^ 2)
          + 1 / 16 * (chi c k n * u (n + 2 ^ k) ^ 2) + 1 / 16 * (chi c k n * u (n - 2 ^ k) ^ 2)) :=
          Summable.tsum_le_tsum pt s1 (((s2.mul_left _).add (s3.mul_left _)).add (s4.mul_left _))
      _ = _ := by
          rw [Summable.tsum_add ((s2.mul_left _).add (s3.mul_left _)) (s4.mul_left _),
            Summable.tsum_add (s2.mul_left _) (s3.mul_left _), tsum_mul_left, tsum_mul_left,
            tsum_mul_left, S_shift_add3, S_shift_sub3]
          rfl
  have := S_nonneg c k (R e k u)
  have e8 : 8 / g k ^ 2 * S c k (R e k u) = 8 * (S c k (R e k u) / g k ^ 2) := by ring
  have e3 : 3 / g k ^ 2 * S c k (R e k u) = 3 * (S c k (R e k u) / g k ^ 2) := by ring
  have : 0 ≤ S c k (R e k u) / g k ^ 2 := by positivity
  rw [e8]; rw [e3] at key
  linarith

/-- one step down -/
lemma gap_down {e : ℤ → ℝ} {c : ℤ} {k : ℕ} (H : Hyp e c (k + 1)) {K : ℝ} (K0 : 0 ≤ K)
    (u : ℤ →₀ ℝ) (hK : S c (k + 1) u ≤ K * S c (k + 1) (R e (k + 1) u)) :
    S c k u ≤ (42 * K + 3 / g k ^ 2) * S c k (R e k u) := by
  have g0 := g_pos k
  have H' := H.mono (Nat.le_succ k)
  have fu := fs_u u
  have fr := fs_R e k u
  have ratio : ∀ {x z : ℝ}, |x| ≤ h k → g k ≤ |z| → |x / z| ≤ 1 := by
    intro x z hx hz
    rw [abs_div, div_le_one (g0.trans_le hz)]
    have := h_le_g' k; linarith
  -- residual one level up
  have up : S c (k + 1) (R e (k + 1) u) ≤ 6 * S c k (R e k u) := by
    have pt : ∀ n, chi c (k + 1) n * R e (k + 1) u n ^ 2 ≤ 3 * (chi c (k + 1) n * R e k u n ^ 2)
        + 3 * (chi c (k + 1) n * R e k u (n + 2 ^ k) ^ 2)
        + 3 * (chi c (k + 1) n * R e k u (n - 2 ^ k) ^ 2) := by
      intro n
      by_cases hn : (2 : ℤ) ^ (k + 1) ∣ n - c
      · rw [chi_of hn]
        have v1 := H k (Nat.lt_succ_self k) _ (dvd_aux1 hn)
        have v2 := H k (Nat.lt_succ_self k) _ (dvd_aux2 hn)
        have v1' : v e k (n + 2 ^ k) ≠ 0 := by rw [← abs_pos]; exact g0.trans_le v1
        have v2' : v e k (n - 2 ^ k) ≠ 0 := by rw [← abs_pos]; exact g0.trans_le v2
        rw [R_succ u v1' v2']
        have c5 := three_sq (R e k u n) (a e k n / v e k (n + 2 ^ k) * R e k u (n + 2 ^ k))
          (a e k (n - 2 ^ k) / v e k (n - 2 ^ k) * R e k u (n - 2 ^ k))
        have c3 := abs_mul_sq (x := R e k u (n + 2 ^ k)) (ratio (a_bound H' n (dvd_low hn)) v1)
        have c4 := abs_mul_sq (x := R e k u (n - 2 ^ k)) (ratio (a_bound H' _ (dvd_aux4 hn)) v2)
        linarith
      · rw [chi_not hn]; simp
    have s1 := ((fs_R e (k + 1) u).sq.mul_left (chi c (k + 1))).summable
    have s2 := (fr.sq.mul_left (chi c (k + 1))).summable
    have s3 := ((fr.shift (2 ^ k)).sq.mul_left (chi c (k + 1))).summable
    have s4 : Summable (fun n => chi c (k + 1) n * R e k u (n - 2 ^ k) ^ 2) :=
      ((fr.shift (-2 ^ k)).sq.mul_left (chi c (k + 1))).summable
    have key : S c (k + 1) (R e (k + 1) u) ≤ 3 * S c (k + 1) (R e k u)
        + 3 * S (c + 2 ^ k) (k + 1) (R e k u) + 3 * S (c + 2 ^ k) (k + 1) (R e k u) := by
      calc S c (k + 1) (R e (k + 1) u) ≤ ∑' n, (3 * (chi c (k + 1) n * R e k u n ^ 2)
            + 3 * (chi c (k + 1) n * R e k u (n + 2 ^ k) ^ 2)
            + 3 * (chi c (k + 1) n * R e k u (n - 2 ^ k) ^ 2)) :=
            Summable.tsum_le_tsum pt s1 (((s2.mul_left _).add (s3.mul_left _)).add (s4.mul_left _))
        _ = _ := by
            rw [Summable.tsum_add ((s2.mul_left _).add (s3.mul_left _)) (s4.mul_left _),
              Summable.tsum_add (s2.mul_left _) (s3.mul_left _), tsum_mul_left, tsum_mul_left,
              tsum_mul_left, S_shift_add, S_shift_sub]
            rfl
    have := S_split c k fr
    have := S_nonneg c (k + 1) (R e k u)
    linarith
  -- the eliminated sites
  have side : S (c + 2 ^ k) (k + 1) u ≤ 3 / g k ^ 2 * S (c + 2 ^ k) (k + 1) (R e k u)
      + 6 * S c (k + 1) u := by
    have pt : ∀ n, chi (c + 2 ^ k) (k + 1) n * u n ^ 2
        ≤ 3 / g k ^ 2 * (chi (c + 2 ^ k) (k + 1) n * R e k u n ^ 2)
        + 3 * (chi (c + 2 ^ k) (k + 1) n * u (n + 2 ^ k) ^ 2)
        + 3 * (chi (c + 2 ^ k) (k + 1) n * u (n - 2 ^ k) ^ 2) := by
      intro n
      by_cases hn : (2 : ℤ) ^ (k + 1) ∣ n - (c + 2 ^ k)
      · rw [chi_of hn]
        have e1 : n - (c + 2 ^ k) = n - c - 2 ^ k := by ring
        rw [e1] at hn
        have hv := H k (Nat.lt_succ_self k) n hn
        have v0 : v e k n ≠ 0 := by rw [← abs_pos]; exact g0.trans_le hv
        have hn1 : (2 : ℤ) ^ k ∣ n - c := by
          have := dvd_add (dvd_low hn) (dvd_refl ((2 : ℤ) ^ k))
          simpa using this
        have hn2 : (2 : ℤ) ^ k ∣ n - 2 ^ k - c := by
          have : n - 2 ^ k - c = n - c - 2 ^ k := by ring
          rw [this]; exact dvd_low hn
        have id : u n = R e k u n / v e k n + a e k n / v e k n * u (n + 2 ^ k)
            + a e k (n - 2 ^ k) / v e k n * u (n - 2 ^ k) := by
          unfold R; field_simp; ring
        have c1 : (R e k u n / v e k n) ^ 2 ≤ 1 / g k ^ 2 * R e k u n ^ 2 := by
          rw [div_pow]
          rw [one_div_mul_eq_div]
          have : g k ^ 2 ≤ v e k n ^ 2 := by
            rw [← sq_abs (v e k n)]; gcongr
          gcongr
        have c3 := abs_mul_sq (x := u (n + 2 ^ k)) (ratio (a_bound H' n hn1) hv)
        have c4 := abs_mul_sq (x := u (n - 2 ^ k)) (ratio (a_bound H' _ hn2) hv)
        have c5 := three_sq (R e k u n / v e k n) (a e k n / v e k n * u (n + 2 ^ k))
          (a e k (n - 2 ^ k) / v e k n * u (n - 2 ^ k))
        rw [← id] at c5
        have e3 : 3 / g k ^ 2 * (1 * R e k u n ^ 2) = 3 * (1 / g k ^ 2 * R e k u n ^ 2) := by ring
        rw [e3]
        linarith
      · rw [chi_not hn]; simp
    have s1 := (fu.sq.mul_left (chi (c + 2 ^ k) (k + 1))).summable
    have s2 := (fr.sq.mul_left (chi (c + 2 ^ k) (k + 1))).summable
    have s3 := ((fu.shift (2 ^ k)).sq.mul_left (chi (c + 2 ^ k) (k + 1))).summable
    have s4 : Summable (fun n => chi (c + 2 ^ k) (k + 1) n * u (n - 2 ^ k) ^ 2) :=
      ((fu.shift (-2 ^ k)).sq.mul_left (chi (c + 2 ^ k) (k + 1))).summable
    have key : S (c + 2 ^ k) (k + 1) u ≤ 3 / g k ^ 2 * S (c + 2 ^ k) (k + 1) (R e k u)
        + 3 * S c (k + 1) u + 3 * S c (k + 1) u := by
      calc S (c + 2 ^ k) (k + 1) u
          ≤ ∑' n, (3 / g k ^ 2 * (chi (c + 2 ^ k) (k + 1) n * R e k u n ^ 2)
            + 3 * (chi (c + 2 ^ k) (k + 1) n * u (n + 2 ^ k) ^ 2)
            + 3 * (chi (c + 2 ^ k) (k + 1) n * u (n - 2 ^ k) ^ 2)) :=
            Summable.tsum_le_tsum pt s1 (((s2.mul_left _).add (s3.mul_left _)).add (s4.mul_left _))
        _ = _ := by
            rw [Summable.tsum_add ((s2.mul_left _).add (s3.mul_left _)) (s4.mul_left _),
              Summable.tsum_add (s2.mul_left _) (s3.mul_left _), tsum_mul_left, tsum_mul_left,
              tsum_mul_left, S_shift_add2, S_shift_sub2]
            rfl
    linarith
  have q1 := S_split c k fu
  have q2 := S_split c k fr
  have n1 := S_nonneg c (k + 1) (R e k u)
  have n2 := S_nonneg c k (R e k u)
  have c0 : 0 ≤ 3 / g k ^ 2 := by positivity
  have m1 : S c (k + 1) u ≤ K * (6 * S c k (R e k u)) :=
    hK.trans (mul_le_mul_of_nonneg_left up K0)
  have m2 : 3 / g k ^ 2 * S (c + 2 ^ k) (k + 1) (R e k u) ≤ 3 / g k ^ 2 * S c k (R e k u) :=
    mul_le_mul_of_nonneg_left (by linarith) c0
  have e1 : (42 * K + 3 / g k ^ 2) * S c k (R e k u)
      = 7 * (K * (6 * S c k (R e k u))) + 3 / g k ^ 2 * S c k (R e k u) := by ring
  rw [e1]
  linarith

lemma gap_all {e : ℤ → ℝ} {c : ℤ} : ∀ {k : ℕ}, Hyp e c k →
    (∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℤ →₀ ℝ, S c k u ≤ K * S c k (R e k u)) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℤ →₀ ℝ, S c 0 u ≤ K * S c 0 (R e 0 u) := by
  intro k
  induction k with
  | zero => intro _ hK; exact hK
  | succ k ih =>
    intro H hK
    obtain ⟨K, K0, hK⟩ := hK
    apply ih (H.mono (Nat.le_succ k))
    have g0 := g_pos k
    exact ⟨42 * K + 3 / g k ^ 2, by positivity, fun u => gap_down H K0 u (hK u)⟩

lemma gap {e : ℤ → ℝ} {c : ℤ} {k : ℕ} (H : Hyp e c k)
    (N : ∀ n : ℤ, (2 : ℤ) ^ k ∣ n - c → g k ≤ |v e k n|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℤ →₀ ℝ, ∑' n : ℤ, u n ^ 2 ≤
      K * ∑' n : ℤ, (e n * u n - h 0 * (u (n + 1) + u (n - 1))) ^ 2 := by
  have g0 := g_pos k
  obtain ⟨K, K0, hK⟩ := gap_all H ⟨8 / g k ^ 2, by positivity, fun u => gap_top H N u⟩
  refine ⟨K, K0, fun u => ?_⟩
  have := hK u
  unfold S at this
  have e0 : ∀ n, chi c 0 n = 1 := fun _ => chi_of (by simp)
  simp only [e0, one_mul] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  congr 1; ext n
  unfold R
  rw [v_zero, a_zero, a_zero, pow_zero]
  ring

/-! ### choice of the background -/

noncomputable def d (k : ℕ) (n : ℤ) : ℝ := if n % 2 ^ (k + 1) < 2 ^ k then 0 else 1

lemma d_cases (k : ℕ) (n : ℤ) : d k n = 0 ∨ d k n = 1 := by
  unfold d; split_ifs <;> simp

lemma d_nonneg (k : ℕ) (n : ℤ) : 0 ≤ d k n := by
  rcases d_cases k n with h | h <;> rw [h]; norm_num

lemma d_le_one (k : ℕ) (n : ℤ) : d k n ≤ 1 := by
  rcases d_cases k n with h | h <;> rw [h]; norm_num

lemma d_per {k : ℕ} {n m : ℤ} (hnm : (2 : ℤ) ^ (k + 1) ∣ n - m) : d k n = d k m := by
  unfold d
  have : n % 2 ^ (k + 1) = m % 2 ^ (k + 1) := Int.emod_emod_of_dvd n (dvd_refl _) ▸ by
    have := (Int.modEq_iff_dvd.mpr hnm : m ≡ n [ZMOD 2 ^ (k + 1)])
    rw [Int.emod_emod_of_dvd n (dvd_refl _)]
    exact this.symm
  rw [this]

lemma d_ne {k : ℕ} {n m : ℤ} (hnm : (2 : ℤ) ^ k ∣ n - m) (hne : ¬ (2 : ℤ) ^ (k + 1) ∣ n - m) :
    d k n ≠ d k m := by
  have pp : (0 : ℤ) < 2 ^ k := by positivity
  have pq : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  have ps : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have r0 := Int.emod_nonneg n pq.ne'
  have r1 := Int.emod_lt_of_pos n pq
  have s0 := Int.emod_nonneg m pq.ne'
  have s1 := Int.emod_lt_of_pos m pq
  have dr := Int.emod_add_mul_ediv n (2 ^ (k + 1))
  have ds := Int.emod_add_mul_ediv m (2 ^ (k + 1))
  set r := n % 2 ^ (k + 1) with hr
  set s := m % 2 ^ (k + 1) with hs
  have id : n - m = (r - s) + 2 ^ (k + 1) * (n / 2 ^ (k + 1) - m / 2 ^ (k + 1)) := by
    rw [← dr, ← ds]
    have e1 : (r + 2 ^ (k + 1) * (n / 2 ^ (k + 1))) / 2 ^ (k + 1) = n / 2 ^ (k + 1) := by rw [dr]
    have e2 : (s + 2 ^ (k + 1) * (m / 2 ^ (k + 1))) / 2 ^ (k + 1) = m / 2 ^ (k + 1) := by rw [ds]
    rw [e1, e2]; ring
  have q1 : (2 : ℤ) ^ k ∣ r - s := by
    have h2 : (2 : ℤ) ^ k ∣ 2 ^ (k + 1) * (n / 2 ^ (k + 1) - m / 2 ^ (k + 1)) :=
      Dvd.dvd.mul_right (pow_dvd_pow 2 (Nat.le_succ k)) _
    rw [id] at hnm
    exact (dvd_add_left h2).mp hnm
  have q2 : r - s ≠ 0 := by
    intro h0
    apply hne
    rw [id, h0, zero_add]
    exact Dvd.intro _ rfl
  have q3 : ¬ |r - s| < 2 ^ k := fun hlt => q2 (Int.eq_zero_of_abs_lt_dvd q1 hlt)
  rw [abs_lt] at q3
  unfold d
  rw [← hr, ← hs]
  split_ifs with h1 h2 h2
  · exfalso; apply q3; constructor <;> omega
  · norm_num
  · norm_num
  · exfalso; apply q3; constructor <;> omega

def bit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def pot (k : ℕ) (B : ℤ → ℝ) (t : ℝ) (ρ : ℤ → ℝ) (E : ℝ) (β : ℤ → Bool) : ℤ → ℝ :=
  fun m => E - B m - t * d k m - ρ m - h 0 * bit (β m)

lemma cmp {e f : ℤ → ℝ} {c c' : ℤ} {k : ℕ} {n m : ℤ} {ρ : ℝ} (He : Hyp e c k) (Hf : Hyp f c' k)
    (hn : (2 : ℤ) ^ k ∣ n - c) (hm : (2 : ℤ) ^ k ∣ m - c') (hρ : 0 ≤ ρ)
    (en : |v e k n| < g k) (fm : |v f k m| < g k)
    (hw : ∀ i : ℤ, -2 ^ (k / 2) < i → i < 2 ^ (k / 2) → |e (n + i) - f (m + i)| ≤ ρ) :
    |e n - f m| ≤ 4 * g k + ρ / 16 := by
  have hk : k / 2 + (k - k / 2) = k := by omega
  have L1 := v_lag (e := e) (c := c) (k / 2) (k - k / 2) (by rw [hk]; exact He) n
    (by rw [hk]; exact hn)
  have L2 := v_lag (e := f) (c := c') (k / 2) (k - k / 2) (by rw [hk]; exact Hf) m
    (by rw [hk]; exact hm)
  rw [hk] at L1 L2
  have sl := scale_lag k
  have dl : (2 : ℤ) ^ (k / 2) ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
  have Li := (lip (He.mono (show k / 2 ≤ k by omega)) (Hf.mono (show k / 2 ≤ k by omega)) n m ρ
    (dl.trans hn) (dl.trans hm) hρ).2 hw
  have hh : (0 : ℝ) ≤ (1 / 2) ^ (k / 2) := by positivity
  have Li' : |(v e (k / 2) n - v f (k / 2) m) - (e n - f m)| ≤ ρ / 16 := by
    refine Li.trans ?_
    nlinarith
  have L1' := L1.trans sl
  have L2' := L2.trans sl
  rw [abs_le] at L1' L2' Li' ⊢
  rw [abs_lt] at en fm
  constructor <;> linarith [L1'.1, L1'.2, L2'.1, L2'.2, Li'.1, Li'.2, en.1, en.2, fm.1, fm.2]

lemma cmp_pot {k : ℕ} {B : ℤ → ℝ} (hB : ∀ n m : ℤ, (2 : ℤ) ^ k ∣ n - m → B n = B m)
    {t t' E E' : ℝ} {ρ ρ' : ℤ → ℝ} {β β' : ℤ → Bool} {c c' n m : ℤ}
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ g k / 16) (hρ' : ∀ i, 0 ≤ ρ' i ∧ ρ' i ≤ g k / 16)
    (He : Hyp (pot k B t ρ E β) c k) (Hf : Hyp (pot k B t' ρ' E' β') c' k)
    (hn : (2 : ℤ) ^ k ∣ n - c) (hm : (2 : ℤ) ^ k ∣ m - c')
    (en : |v (pot k B t ρ E β) k n| < g k) (fm : |v (pot k B t' ρ' E' β') k m| < g k)
    (hnm : (2 : ℤ) ^ (k + 1) ∣ n - m)
    (hβ : ∀ i : ℤ, -2 ^ (k / 2) < i → i < 2 ^ (k / 2) → β (n + i) = β' (m + i)) :
    |(E - E') - (t - t') * d k n| ≤
      4 * g k + (|E - E'| + |t - t'| + g k / 16) / 16 + g k / 16 := by
  have g0 := g_pos k
  have diff : ∀ i : ℤ, -2 ^ (k / 2) < i → i < 2 ^ (k / 2) →
      pot k B t ρ E β (n + i) - pot k B t' ρ' E' β' (m + i)
        = (E - E') - (t - t') * d k (n + i) - (ρ (n + i) - ρ' (m + i)) := by
    intro i h1 h2
    have e1 : (n + i) - (m + i) = n - m := by ring
    have e2 : B (n + i) = B (m + i) := hB _ _ (by rw [e1]; exact dvd_low hnm)
    have e3 : d k (n + i) = d k (m + i) := d_per (by rw [e1]; exact hnm)
    unfold pot
    rw [e2, ← e3, hβ i h1 h2]; ring
  have C := cmp (ρ := |E - E'| + |t - t'| + g k / 16) He Hf hn hm (by positivity) en fm (by
    intro i h1 h2
    rw [diff i h1 h2]
    have a1 := hρ (n + i)
    have a2 := hρ' (m + i)
    have a3 : |(t - t') * d k (n + i)| ≤ |t - t'| := by
      rw [abs_mul, abs_of_nonneg (d_nonneg _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (d_le_one _ _)
    have a4 : |ρ (n + i) - ρ' (m + i)| ≤ g k / 16 := by
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    calc _ ≤ |(E - E') - (t - t') * d k (n + i)| + |ρ (n + i) - ρ' (m + i)| := abs_sub _ _
      _ ≤ (|E - E'| + |(t - t') * d k (n + i)|) + |ρ (n + i) - ρ' (m + i)| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith)
  have p2 : (0 : ℤ) < 2 ^ (k / 2) := by positivity
  have D := diff 0 (by omega) p2
  rw [add_zero, add_zero] at D
  rw [D] at C
  have a1 := hρ n
  have a2 := hρ' m
  rw [abs_le] at C ⊢
  constructor <;> linarith [C.1, C.2, a1.1, a1.2, a2.1, a2.2]

abbrev Pat (k : ℕ) := ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1)) ×
  (Fin (2 ^ (k / 2 + 1)) → Bool) × (Fin (2 ^ (k / 2 + 1)) → Bool)

lemma card_pat (k : ℕ) : Fintype.card (Pat k) = P k := by
  unfold Pat P
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

def pat (β : ℤ → Bool) (k : ℕ) (n : ℤ) : Fin (2 ^ (k / 2 + 1)) → Bool :=
  fun i => β (n - 2 ^ (k / 2) + ((i : ℕ) : ℤ))

lemma pat_eq {β β' : ℤ → Bool} {k : ℕ} {n m : ℤ} (hp : pat β k n = pat β' k m) (i : ℤ)
    (h1 : -2 ^ (k / 2) < i) (h2 : i < 2 ^ (k / 2)) : β (n + i) = β' (m + i) := by
  have hs : (2 : ℤ) ^ (k / 2 + 1) = 2 * 2 ^ (k / 2) := by ring
  have hcast : ((2 ^ (k / 2 + 1) : ℕ) : ℤ) = 2 ^ (k / 2 + 1) := by push_cast; rfl
  have hi : (i + 2 ^ (k / 2)).toNat < 2 ^ (k / 2 + 1) := by omega
  have := congrFun hp ⟨(i + 2 ^ (k / 2)).toNat, hi⟩
  unfold pat at this
  simp only at this
  have e : (((i + 2 ^ (k / 2)).toNat : ℕ) : ℤ) = i + 2 ^ (k / 2) := Int.toNat_of_nonneg (by omega)
  rw [e] at this
  have e1 : n - 2 ^ (k / 2) + (i + 2 ^ (k / 2)) = n + i := by ring
  have e2 : m - 2 ^ (k / 2) + (i + 2 ^ (k / 2)) = m + i := by ring
  rwa [e1, e2] at this

lemma zmod_eq {k : ℕ} {n m : ℤ} (hnm : (n : ZMod (2 ^ (k + 1))) = m) :
    (2 : ℤ) ^ (k + 1) ∣ n - m := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub m n (2 ^ (k + 1))).mp hnm.symm
  push_cast at this
  exact this

def Bad (k : ℕ) (B : ℤ → ℝ) (t : ℝ) : Prop :=
  ∃ (ρ : ℤ → ℝ) (E : ℝ) (β : ℤ → Bool) (c n n' : ℤ), (∀ i, 0 ≤ ρ i ∧ ρ i ≤ g k / 16) ∧
    Hyp (pot k B t ρ E β) c k ∧ (2 : ℤ) ^ k ∣ n - c ∧ (2 : ℤ) ^ k ∣ n' - c ∧
    d k n = 0 ∧ d k n' = 1 ∧
    |v (pot k B t ρ E β) k n| < g k ∧ |v (pot k B t ρ E β) k n'| < g k

lemma choose_t (k : ℕ) {B : ℤ → ℝ} (hB : ∀ n m : ℤ, (2 : ℤ) ^ k ∣ n - m → B n = B m) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 16 * g k * (P k + 1) ∧ ¬ Bad k B t := by
  by_contra hcon
  push Not at hcon
  have g0 := g_pos k
  have hb : ∀ i : Fin (P k + 1), Bad k B (16 * g k * ((i : ℕ) : ℝ)) := by
    intro i
    apply hcon
    · positivity
    · have : ((i : ℕ) : ℝ) ≤ (P k : ℝ) + 1 := by
        have := i.2.le
        exact_mod_cast this
      gcongr
  choose ρ E β c n n' hρ H h1 h2 d0 d1 v1 v2 using hb
  let F : Fin (P k + 1) → Pat k := fun i =>
    ((n i : ZMod (2 ^ (k + 1))), (n' i : ZMod (2 ^ (k + 1))), pat (β i) k (n i), pat (β i) k (n' i))
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    rw [card_pat, Fintype.card_fin]; omega)
  have q1 : (n i : ZMod (2 ^ (k + 1))) = n j := congrArg Prod.fst heq
  have q2 : (n' i : ZMod (2 ^ (k + 1))) = n' j := congrArg (fun x => x.2.1) heq
  have q3 : pat (β i) k (n i) = pat (β j) k (n j) := congrArg (fun x => x.2.2.1) heq
  have q4 : pat (β i) k (n' i) = pat (β j) k (n' j) := congrArg (fun x => x.2.2.2) heq
  have C1 := cmp_pot hB (hρ i) (hρ j) (H i) (H j) (h1 i) (h1 j) (v1 i) (v1 j) (zmod_eq q1)
    (pat_eq q3)
  have C2 := cmp_pot hB (hρ i) (hρ j) (H i) (H j) (h2 i) (h2 j) (v2 i) (v2 j) (zmod_eq q2)
    (pat_eq q4)
  rw [d0 i, mul_zero, sub_zero] at C1
  rw [d1 i, mul_one] at C2
  set T := 16 * g k * ((i : ℕ) : ℝ) - 16 * g k * ((j : ℕ) : ℝ) with hT
  have T16 : 16 * g k ≤ |T| := by
    have e : T = 16 * g k * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by rw [hT]; ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have hij : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
      intro h0
      apply hne
      apply Fin.ext
      omega
    have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := Int.one_le_abs hij
    have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by exact_mod_cast this
    nlinarith
  have T2 : |T| ≤ |(E i - E j) - T| + |E i - E j| := by
    have : T = (E i - E j) - ((E i - E j) - T) := by ring
    calc |T| = |(E i - E j) - ((E i - E j) - T)| := by rw [← this]
      _ ≤ |E i - E j| + |(E i - E j) - T| := abs_sub _ _
      _ = _ := add_comm _ _
  linarith

/-- partial backgrounds -/
noncomputable def st : (k : ℕ) → {B : ℤ → ℝ // ∀ n m : ℤ, (2 : ℤ) ^ k ∣ n - m → B n = B m}
  | 0 => ⟨fun _ => 0, fun _ _ _ => rfl⟩
  | k + 1 => ⟨fun n => (st k).1 n + Classical.choose (choose_t k (st k).2) * d k n, by
      intro n m hnm
      show (st k).1 n + Classical.choose (choose_t k (st k).2) * d k n
        = (st k).1 m + Classical.choose (choose_t k (st k).2) * d k m
      rw [(st k).2 n m (dvd_low hnm), d_per hnm]⟩

noncomputable def tau (k : ℕ) : ℝ := Classical.choose (choose_t k (st k).2)

lemma tau_nonneg (k : ℕ) : 0 ≤ tau k := (Classical.choose_spec (choose_t k (st k).2)).1
lemma tau_le (k : ℕ) : tau k ≤ 16 * g k * (P k + 1) :=
  (Classical.choose_spec (choose_t k (st k).2)).2.1
lemma tau_good (k : ℕ) : ¬ Bad k (st k).1 (tau k) :=
  (Classical.choose_spec (choose_t k (st k).2)).2.2

lemma tau_succ_le (k : ℕ) : tau (k + 1) ≤ g k / 64 := (tau_le (k + 1)).trans (scale_grid k)

lemma st_eq (k : ℕ) (n : ℤ) : (st k).1 n = ∑ i ∈ Finset.range k, tau i * d i n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma term_le (k i : ℕ) (n : ℤ) : tau (i + (k + 1)) * d (i + (k + 1)) n ≤ g k / 64 * (1 / 2) ^ i := by
  have h1 : tau (i + (k + 1)) ≤ g (k + i) / 64 := by
    have e : i + (k + 1) = (k + i) + 1 := by omega
    rw [e]; exact tau_succ_le _
  have h2 := g_geom i k
  have h3 := mul_le_of_le_one_right (tau_nonneg (i + (k + 1))) (d_le_one (i + (k + 1)) n)
  linarith

lemma term_nonneg (i : ℕ) (n : ℤ) : 0 ≤ tau i * d i n := mul_nonneg (tau_nonneg _) (d_nonneg _ _)

lemma geo_sum (k : ℕ) : HasSum (fun i : ℕ => g k / 64 * (1 / 2 : ℝ) ^ i) (g k / 64 * 2) :=
  hasSum_geometric_two.mul_left _

lemma sum_tail (k : ℕ) (n : ℤ) : Summable (fun i : ℕ => tau (i + (k + 1)) * d (i + (k + 1)) n) :=
  Summable.of_nonneg_of_le (fun _ => term_nonneg _ _) (fun i => term_le k i n) (geo_sum k).summable

lemma sum_all (n : ℤ) : Summable (fun i : ℕ => tau i * d i n) :=
  (summable_nat_add_iff 1).mp (sum_tail 0 n)

noncomputable def bg (n : ℤ) : ℝ := ∑' i : ℕ, tau i * d i n
noncomputable def rest (k : ℕ) (n : ℤ) : ℝ := ∑' i : ℕ, tau (i + (k + 1)) * d (i + (k + 1)) n

lemma bg_eq (k : ℕ) (n : ℤ) : bg n = (st k).1 n + tau k * d k n + rest k n := by
  unfold bg rest
  rw [st_eq, ← Finset.sum_range_succ (fun i => tau i * d i n)]
  exact ((sum_all n).sum_add_tsum_nat_add (k + 1)).symm

lemma rest_bound (k : ℕ) (n : ℤ) : 0 ≤ rest k n ∧ rest k n ≤ g k / 16 := by
  refine ⟨tsum_nonneg fun _ => term_nonneg _ _, ?_⟩
  have h1 : rest k n ≤ g k / 64 * 2 := by
    rw [← (geo_sum k).tsum_eq]
    exact Summable.tsum_le_tsum (fun i => term_le k i n) (sum_tail k n) (geo_sum k).summable
  have := g_pos k
  linarith

lemma bg_bound (n : ℤ) : |bg n| ≤ tau 0 + g 0 / 16 := by
  have h0 : bg n = tau 0 * d 0 n + rest 0 n := by
    rw [bg_eq 0 n]
    have : (st 0).1 n = 0 := rfl
    rw [this, zero_add]
  have h1 := rest_bound 0 n
  have h2 := term_nonneg 0 n
  have h3 := mul_le_of_le_one_right (tau_nonneg 0) (d_le_one 0 n)
  rw [h0, abs_of_nonneg (by linarith)]
  linarith

noncomputable def en (E : ℝ) (β : ℤ → Bool) : ℤ → ℝ := fun m => E - bg m - h 0 * bit (β m)

lemma en_eq (E : ℝ) (β : ℤ → Bool) (k : ℕ) : en E β = pot k (st k).1 (tau k) (rest k) E β := by
  funext m
  unfold en pot
  rw [bg_eq k m]; ring

lemma sep {E : ℝ} {β : ℤ → Bool} {k : ℕ} {c n m : ℤ} (H : Hyp (en E β) c k)
    (hn : (2 : ℤ) ^ k ∣ n - c) (hm : (2 : ℤ) ^ k ∣ m - c) (hne : ¬ (2 : ℤ) ^ (k + 1) ∣ n - m)
    (vn : |v (en E β) k n| < g k) : g k ≤ |v (en E β) k m| := by
  by_contra hlt
  rw [not_le] at hlt
  have hnm : (2 : ℤ) ^ k ∣ n - m := by
    have : n - m = (n - c) - (m - c) := by ring
    rw [this]; exact dvd_sub hn hm
  have dd := d_ne hnm hne
  rw [en_eq E β k] at H vn hlt
  rcases d_cases k n with h1 | h1 <;> rcases d_cases k m with h2 | h2
  · exact dd (h1.trans h2.symm)
  · exact tau_good k ⟨rest k, E, β, c, n, m, rest_bound k, H, hn, hm, h1, h2, vn, hlt⟩
  · exact tau_good k ⟨rest k, E, β, c, m, n, rest_bound k, H, hm, hn, h2, h1, hlt, vn⟩
  · exact dd (h1.trans h2.symm)

/-- some level is entirely non-resonant -/
def NR (e : ℤ → ℝ) : Prop :=
  ∃ (k : ℕ) (c : ℤ), Hyp e c k ∧ ∀ n : ℤ, (2 : ℤ) ^ k ∣ n - c → g k ≤ |v e k n|

lemma resonant (E : ℝ) (β : ℤ → Bool) :
    ∀ k : ℕ, ∃ c : ℤ, Hyp (en E β) c k := by
  intro k
  induction k with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    obtain ⟨c, H⟩ := ih
    by_cases hR : ∃ n : ℤ, (2 : ℤ) ^ (k + 1) ∣ n - c ∧ |v (en E β) k n| < g k
    · obtain ⟨n, hn, vn⟩ := hR
      refine ⟨c, fun j hj m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1
      · exact H j h1 m hm
      · subst h1
        have hmc : (2 : ℤ) ^ j ∣ m - c := by
          have := dvd_add (dvd_low hm) (dvd_refl ((2 : ℤ) ^ j))
          simpa using this
        refine sep H (dvd_low hn) hmc ?_ vn
        intro hd
        have h3 : (2 : ℤ) ^ (j + 1) ∣ m - c := by
          have : m - c = (n - c) - (n - m) := by ring
          rw [this]; exact dvd_sub hn hd
        exact two_class' hm h3
    · push Not at hR
      refine ⟨c + 2 ^ k, fun j hj m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1
      · apply H j h1 m
        have e1 : m - c - 2 ^ j = (m - (c + 2 ^ k) - 2 ^ j) + 2 ^ k := by ring
        rw [e1]
        exact dvd_add hm (pow_dvd_pow 2 h1)
      · subst h1
        apply hR
        have e1 : m - c = (m - (c + 2 ^ j) - 2 ^ j) + 2 ^ (j + 1) := by ring
        rw [e1]
        exact dvd_add hm (dvd_refl _)

lemma exists_NR (β : ℤ → Bool) {x y : ℝ} (hxy : x < y) :
    ∃ E : ℝ, x < E ∧ E < y ∧ NR (en E β) := by
  by_contra hcon
  push Not at hcon
  -- pick a level
  obtain ⟨k, hk⟩ : ∃ k : ℕ, g 0 / 64 * (1 / 2) ^ k < y - x := by
    have g0 := g_pos 0
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (y - x) / (g 0 / 64) by
      have : 0 < y - x := by linarith
      positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨k, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hk
    linarith
  have hK : 16 * g (k + 1) * (P (k + 1) + 1) < y - x := by
    have := scale_grid k
    have h2 := g_geom k 0
    rw [zero_add] at h2
    linarith
  set K := k + 1 with hKdef
  have g0 := g_pos K
  let Es : Fin (P K + 1) → ℝ := fun i => x + 16 * g K * (((i : ℕ) : ℝ) + 1)
  have hno : ∀ i, ¬ NR (en (Es i) β) := by
    intro i
    apply hcon
    · show x < x + 16 * g K * (((i : ℕ) : ℝ) + 1)
      have : 0 < 16 * g K * (((i : ℕ) : ℝ) + 1) := by positivity
      linarith
    · show x + 16 * g K * (((i : ℕ) : ℝ) + 1) < y
      have h1 : ((i : ℕ) : ℝ) ≤ (P K : ℝ) := by
        have := Nat.lt_succ_iff.mp i.2
        exact_mod_cast this
      have : 16 * g K * (((i : ℕ) : ℝ) + 1) ≤ 16 * g K * (P K + 1) := by gcongr
      linarith
  have hr : ∀ i, ∃ c n : ℤ, Hyp (en (Es i) β) c K ∧ (2 : ℤ) ^ K ∣ n - c ∧
      |v (en (Es i) β) K n| < g K := by
    intro i
    obtain ⟨c, H⟩ := resonant (Es i) β K
    by_contra hc
    push Not at hc
    exact hno i ⟨K, c, H, fun n hn => hc c n H hn⟩
  choose c n H h1 v1 using hr
  let F : Fin (P K + 1) → Pat K := fun i =>
    ((n i : ZMod (2 ^ (K + 1))), (n i : ZMod (2 ^ (K + 1))), pat β K (n i), pat β K (n i))
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    rw [card_pat, Fintype.card_fin]; omega)
  have q1 : (n i : ZMod (2 ^ (K + 1))) = n j := congrArg Prod.fst heq
  have q3 : pat β K (n i) = pat β K (n j) := congrArg (fun x => x.2.2.1) heq
  have Hi := H i
  have Hj := H j
  have vi := v1 i
  have vj := v1 j
  rw [en_eq _ β K] at Hi Hj vi vj
  have C1 := cmp_pot (st K).2 (rest_bound K) (rest_bound K) Hi Hj (h1 i) (h1 j) vi vj (zmod_eq q1)
    (pat_eq q3)
  rw [sub_self, zero_mul, sub_zero, abs_zero, add_zero] at C1
  have T16 : 16 * g K ≤ |Es i - Es j| := by
    have e : Es i - Es j = 16 * g K * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by
      show x + 16 * g K * (((i : ℕ) : ℝ) + 1) - (x + 16 * g K * (((j : ℕ) : ℝ) + 1)) = _
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have hij : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
      intro h0
      apply hne
      apply Fin.ext
      omega
    have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := Int.one_le_abs hij
    have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by exact_mod_cast this
    nlinarith
  linarith

/-! ### the noise -/

open MeasureTheory

noncomputable def nu : Measure ℝ :=
  (2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac 1

instance nu_prob : IsProbabilityMeasure nu := by
  constructor
  unfold nu
  simp [ENNReal.inv_two_add_inv_two]

lemma nu_ae : ∀ᵐ x ∂nu, x = 0 ∨ x = 1 := by
  have hs : MeasurableSet {x : ℝ | x = 0 ∨ x = 1}ᶜ := by
    have : {x : ℝ | x = 0 ∨ x = 1} = {0, 1} := by ext; simp
    rw [this]
    exact ((Set.finite_singleton (1 : ℝ)).insert 0).measurableSet.compl
  rw [ae_iff]
  have : {a : ℝ | ¬ (a = 0 ∨ a = 1)} = {x : ℝ | x = 0 ∨ x = 1}ᶜ := rfl
  rw [this]
  unfold nu
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs]
  simp

lemma nu_mem (x : ℝ) (hx : x = 0 ∨ x = 1) : x ∈ nu.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have h1 : (2⁻¹ : ENNReal) ≤ nu U := by
    unfold nu
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    rcases hx with rfl | rfl
    · refine le_trans ?_ le_self_add
      rw [Measure.dirac_apply_of_mem hxU]; simp
    · refine le_trans ?_ le_add_self
      rw [Measure.dirac_apply_of_mem hxU]; simp
  exact lt_of_lt_of_le (by simp) h1

lemma nu_compact : IsCompact nu.support := by
  have hsub : nu.support ⊆ {0, 1} := by
    apply Measure.support_subset_of_isClosed ((Set.finite_singleton (1 : ℝ)).insert 0).isClosed
    have := nu_ae
    filter_upwards [this] with x hx
    simpa using hx
  exact ((Set.finite_singleton (1 : ℝ)).insert 0).isCompact.of_isClosed_subset
    Measure.isClosed_support hsub

lemma noise_ae : ∀ᵐ ω : ℤ → ℝ ∂(Measure.infinitePi (fun _ : ℤ => nu)), ∀ n, ω n = 0 ∨ ω n = 1 := by
  rw [ae_all_iff]
  intro n
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ => nu) n).quasiMeasurePreserving.ae nu_ae

end Rsd


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_02445.main) := by
  intro H
  have hh := Rsd.h_pos 0
  obtain ⟨Sig, hae, x, y, hxy, hsub⟩ := H (fun n => Rsd.bg n / Rsd.h 0) Rsd.nu
    ⟨(Rsd.tau 0 + Rsd.g 0 / 16) / Rsd.h 0, fun n => by
      rw [abs_div, abs_of_pos hh]
      exact div_le_div_of_nonneg_right (Rsd.bg_bound n) hh.le⟩
    Rsd.nu_compact ⟨0, Rsd.nu_mem 0 (Or.inl rfl), 1, Rsd.nu_mem 1 (Or.inr rfl), by norm_num⟩
  obtain ⟨ω, h1, h2⟩ := (hae.and Rsd.noise_ae).exists
  classical
  let β : ℤ → Bool := fun n => decide (ω n = 1)
  have hβ : ∀ n, Rsd.bit (β n) = ω n := by
    intro n
    unfold Rsd.bit
    rcases h2 n with h0 | h0
    · simp [β, h0]
    · simp [β, h0]
  obtain ⟨E, hE1, hE2, k, c, HE, hN⟩ := Rsd.exists_NR β (mul_lt_mul_of_pos_left hxy hh)
  obtain ⟨K, K0, hK⟩ := Rsd.gap HE hN
  have hmem : E / Rsd.h 0 ∈ Sig := hsub ⟨by rw [lt_div_iff₀ hh]; linarith, by
    rw [div_lt_iff₀ hh]; linarith⟩
  rw [← h1] at hmem
  have he : 0 < 1 / (Rsd.h 0 * (K + 1)) := by positivity
  obtain ⟨u, -, hu1, hu2⟩ := hmem 0 _ he
  have hKu := hK u
  rw [hu1] at hKu
  have key : ∀ n : ℤ, (Rsd.en E β n * u n - Rsd.h 0 * (u (n + 1) + u (n - 1))) ^ 2
      = Rsd.h 0 ^ 2 * (OMA.S_arxiv_2112_02445.residual
        (fun n => Rsd.bg n / Rsd.h 0 + ω n) (E / Rsd.h 0) u n) ^ 2 := by
    intro n
    unfold OMA.S_arxiv_2112_02445.residual Rsd.en
    rw [hβ n]
    field_simp
    ring
  simp only [key] at hKu
  rw [tsum_mul_left] at hKu
  set Q := ∑' n : ℤ, (OMA.S_arxiv_2112_02445.residual
        (fun n => Rsd.bg n / Rsd.h 0 + ω n) (E / Rsd.h 0) u n) ^ 2 with hQ
  have h3 : Rsd.h 0 ^ 2 * Q < 1 / (K + 1) ^ 2 := by
    have : Rsd.h 0 ^ 2 * Q < Rsd.h 0 ^ 2 * (1 / (Rsd.h 0 * (K + 1))) ^ 2 := by
      apply mul_lt_mul_of_pos_left hu2 (by positivity)
    refine this.trans_eq ?_
    field_simp
  have h4 : K * (1 / (K + 1) ^ 2) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    nlinarith
  have h5 : K * (Rsd.h 0 ^ 2 * Q) ≤ K * (1 / (K + 1) ^ 2) := mul_le_mul_of_nonneg_left h3.le K0
  linarith
