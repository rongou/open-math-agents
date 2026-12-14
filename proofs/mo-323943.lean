import OMAStatements.S_mo_323943
import Mathlib
-- Credit: @pankajarm
-- Existence proof follows the standard recursive construction of Laver tables (Laver; Drapal; Dehornoy, Braids and Self-Distributivity); argument reconstructed independently.

namespace OMA.S_mo_323943

/-- one row of the recursive table, using the rows above -/
def rowOf (M : ℕ) (old : ℕ → ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => M
  | b + 1 => old (rowOf M old a b) (a + 1)

def stage (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ b => b
  | k + 1 => fun a b => if a + (k + 1) = M then rowOf M (stage M k) a b else stage M k a b

def tb (M : ℕ) : ℕ → ℕ → ℕ := stage M M

lemma stage_stable (M a k : ℕ) (h : M ≤ a + k) : ∀ j, stage M (k + j) a = stage M k a := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    funext b
    rw [← ih]
    show (if a + (k + j + 1) = M then _ else _) = _
    rw [if_neg (by omega)]
    exact rfl

lemma tb_top (M a b : ℕ) (h : M ≤ a) : tb M a b = b := by
  have := stage_stable M a 0 (by omega) M
  simp only [Nat.zero_add] at this
  unfold tb
  rw [this]
  rfl

lemma tb_eq_row (M a : ℕ) (h : a < M) : tb M a = rowOf M (stage M (M - a - 1)) a := by
  have h1 := stage_stable M a (M - a) (by omega) a
  have h2 : M - a + a = M := by omega
  rw [h2] at h1
  unfold tb
  rw [h1]
  obtain ⟨k, hk⟩ : ∃ k, M - a = k + 1 := ⟨M - a - 1, by omega⟩
  rw [hk]
  funext b
  show (if a + (k + 1) = M then _ else _) = _
  rw [if_pos (by omega), Nat.add_sub_cancel]

lemma stage_above (M a c : ℕ) (h : a < c) : stage M (M - a - 1) c = tb M c := by
  by_cases hc : M ≤ c
  · funext b
    have := stage_stable M c 0 (by omega) (M - a - 1)
    simp only [Nat.zero_add] at this
    rw [this, tb_top M c b hc]
    rfl
  · have h1 := stage_stable M c (M - a - 1) (by omega) (a + 1)
    have h2 : M - a - 1 + (a + 1) = M := by omega
    rw [h2] at h1
    unfold tb
    rw [h1]

lemma tb_inv : ∀ M k a, M - a ≤ k → a < M → ∀ b, a < tb M a b ∧ tb M a b ≤ M ∧
    tb M a (b + 1) = tb M (tb M a b) (a + 1) := by
  intro M k
  induction k with
  | zero => intro a h1 h2; omega
  | succ k ih =>
    intro a h1 h2
    have key : ∀ b, a < rowOf M (stage M (M - a - 1)) a b ∧
        rowOf M (stage M (M - a - 1)) a b ≤ M := by
      intro b
      induction b with
      | zero => exact ⟨h2, le_refl _⟩
      | succ b ihb =>
        show a < stage M (M - a - 1) _ (a + 1) ∧ stage M (M - a - 1) _ (a + 1) ≤ M
        rw [stage_above M a _ ihb.1]
        by_cases hv : rowOf M (stage M (M - a - 1)) a b = M
        · rw [hv, tb_top M M _ le_rfl]; omega
        · have hv1 := ihb.1
          have hv2 := ihb.2
          have := (ih (rowOf M (stage M (M - a - 1)) a b) (by omega) (by omega) (a + 1)).1
          have := (ih (rowOf M (stage M (M - a - 1)) a b) (by omega) (by omega) (a + 1)).2.1
          omega
    intro b
    rw [tb_eq_row M a h2]
    refine ⟨(key b).1, (key b).2, ?_⟩
    show stage M (M - a - 1) _ (a + 1) = _
    rw [stage_above M a _ (key b).1]

lemma tb_gt {M a : ℕ} (h : a < M) (b : ℕ) : a < tb M a b := (tb_inv M M a (by omega) h b).1
lemma tb_le' {M a : ℕ} (h : a < M) (b : ℕ) : tb M a b ≤ M := (tb_inv M M a (by omega) h b).2.1
lemma tb_succ {M a : ℕ} (h : a < M) (b : ℕ) : tb M a (b + 1) = tb M (tb M a b) (a + 1) :=
  (tb_inv M M a (by omega) h b).2.2
lemma tb_zero {M a : ℕ} (h : a < M) : tb M a 0 = M := by
  rw [tb_eq_row M a h]; rfl

lemma tb_le {M a : ℕ} (h : a ≤ M) (b : ℕ) (hb : b ≤ M) : tb M a b ≤ M := by
  rcases Nat.lt_or_ge a M with h1 | h1
  · exact tb_le' h1 b
  · rw [tb_top M a b h1]; exact hb

lemma tb_pos {M a : ℕ} (h : a ≤ M) (ha : 1 ≤ a) (b : ℕ) (hb : 1 ≤ b) : 1 ≤ tb M a b := by
  rcases Nat.lt_or_ge a M with h1 | h1
  · have := tb_gt h1 b; omega
  · rw [tb_top M a b h1]; exact hb

lemma tb_one {M a : ℕ} (h : a < M) : tb M a 1 = a + 1 := by
  rw [tb_succ h, tb_zero h, tb_top M M _ le_rfl]

lemma tb_shift {M a K : ℕ} (h : a < M) (hK : tb M a K = M) : ∀ y, tb M a (K + y) = tb M a y := by
  intro y
  induction y with
  | zero => rw [Nat.add_zero, hK, tb_zero h]
  | succ y ih => rw [← Nat.add_assoc, tb_succ h, ih, ← tb_succ h]

lemma tb_shift_mul {M a K : ℕ} (h : a < M) (hK : tb M a K = M) : ∀ j y, tb M a (j * K + y) = tb M a y := by
  intro j
  induction j with
  | zero => intro y; simp
  | succ j ih =>
    intro y
    rw [show (j + 1) * K + y = K + (j * K + y) by ring, tb_shift h hK, ih]

def Per (M : ℕ) : Prop := ∀ a, 1 ≤ a → a ≤ M → tb M a M = M

theorem tb_ld (M : ℕ) (hP : Per M) : ∀ k p, M - p ≤ k → 1 ≤ p → p ≤ M → ∀ q, q ≤ M → ∀ r,
    tb M p (tb M q r) = tb M (tb M p q) (tb M p r) := by
  intro k
  induction k with
  | zero =>
    intro p h1 h2 h3 q hq r
    have hp : M ≤ p := by omega
    rw [tb_top M p _ hp, tb_top M p _ hp, tb_top M p _ hp]
  | succ k ih =>
    intro p h1 h2 h3 q hq r
    rcases Nat.lt_or_ge p M with hpM | hpM
    swap
    · rw [tb_top M p _ hpM, tb_top M p _ hpM, tb_top M p _ hpM]
    -- descending induction on q
    have inner : ∀ m q, M - q ≤ m → q ≤ M → ∀ r,
        tb M p (tb M q r) = tb M (tb M p q) (tb M p r) := by
      intro m
      induction m with
      | zero =>
        intro q hq1 hq2 r
        have hq' : q = M := by omega
        rw [hq', tb_top M M _ le_rfl, hP p h2 h3, tb_top M M _ le_rfl]
      | succ m ihm =>
        intro q hq1 hq2 r
        rcases Nat.lt_or_ge q M with hqM | hqM
        swap
        · have hq' : q = M := by omega
          rw [hq', tb_top M M _ le_rfl, hP p h2 h3, tb_top M M _ le_rfl]
        induction r with
        | zero =>
          rw [tb_zero hqM, tb_zero hpM, hP p h2 h3]
          have hg := tb_gt hpM q
          have hl := tb_le' hpM q
          exact (hP _ (by omega) hl).symm
        | succ r ihr =>
          have hgq := tb_gt hqM r
          have hlq := tb_le' hqM r
          rw [tb_succ hqM, ihm _ (by omega) hlq (q + 1), ihr, tb_succ hpM q, tb_succ hpM r]
          have hg := tb_gt hpM q
          have hl := tb_le' hpM q
          have hlr := tb_le' hpM r
          exact (ih _ (by omega) (by omega) hl _ hlr (p + 1)).symm
    exact inner M q (by omega) hq r

end OMA.S_mo_323943
namespace OMA.S_mo_323943

def mu (N v : ℕ) : ℕ := (v + N - 1) % N + 1

lemma mu_low {N v : ℕ} (h1 : 1 ≤ v) (h2 : v ≤ N) : mu N v = v := by
  unfold mu
  rw [show v + N - 1 = (v - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

lemma mu_add (N v : ℕ) (hN : 1 ≤ N) : mu N (v + N) = mu N v := by
  unfold mu
  rw [show v + N + N - 1 = (v + N - 1) + N by omega, Nat.add_mod_right]

lemma mu_zero {N : ℕ} (hN : 1 ≤ N) : mu N 0 = N := by
  unfold mu
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  omega

lemma mu_high {N v : ℕ} (hN : 1 ≤ N) (h1 : N < v) (h2 : v ≤ 2 * N) : mu N v = v - N := by
  rw [show v = (v - N) + N by omega, mu_add N _ hN, mu_low (by omega) (by omega)]
  omega

section dbl
variable {N : ℕ} (hN : 1 ≤ N) (hP : Per N)
include hN hP

lemma perT {c : ℕ} (h1 : 1 ≤ c) (hc : c < N) (y : ℕ) : tb N c (N + y) = tb N c y :=
  tb_shift hc (hP c h1 hc.le) y

lemma dF1 : ∀ k a, N - a ≤ k → 1 ≤ a → a < N → ∀ q,
    tb (2 * N) (a + N) q = tb N a q + N := by
  intro k
  induction k with
  | zero => intro a h1 h2 h3; omega
  | succ k ih =>
    intro a h1 h2 h3 q
    induction q with
    | zero => rw [tb_zero (by omega), tb_zero h3]; omega
    | succ q ihq =>
      rw [tb_succ (by omega : a + N < 2 * N), ihq, tb_succ h3]
      have hc1 := tb_gt h3 q
      have hc2 := tb_le' h3 q
      rcases Nat.lt_or_ge (tb N a q) N with hc | hc
      · rw [ih _ (by omega) (by omega) hc, show a + N + 1 = N + (a + 1) by omega,
          perT hN hP (by omega) hc]
      · have he : tb N a q = N := by omega
        rw [he, tb_top (2 * N) (N + N) _ (by omega), tb_top N N _ le_rfl]
        omega

lemma dF1' {a : ℕ} (h2 : 1 ≤ a) (h3 : a < N) (q : ℕ) :
    tb (2 * N) (a + N) q = tb N a q + N := dF1 hN hP N a (by omega) h2 h3 q

lemma dF2 : ∀ q, 1 ≤ q → q ≤ N → tb (2 * N) N q = N + q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => intro _; exact tb_one (by omega)
  | succ q hq ih =>
    intro hqN
    rw [tb_succ (by omega), ih (by omega), show N + q = q + N by omega,
      dF1' hN hP hq (by omega), show N + 1 = N + 1 from rfl, perT hN hP hq (by omega) 1,
      tb_one (by omega)]
    omega

lemma rowN_mu : ∀ y, mu N (tb (2 * N) N y) = mu N y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0
      rw [tb_zero (by omega), show 2 * N = 0 + N + N by omega, mu_add N _ hN, mu_add N _ hN]
    · rcases Nat.lt_or_ge N y with hy | hy
      · have hK : tb (2 * N) N N = 2 * N := by rw [dF2 hN hP N hN le_rfl]; omega
        rw [show y = N + (y - N) by omega, tb_shift (by omega) hK, ih _ (by omega),
          show N + (y - N) = (y - N) + N by omega, mu_add N _ hN]
      · rw [dF2 hN hP y h0 hy, show N + y = y + N by omega, mu_add N _ hN]

lemma dH : ∀ k x, 2 * N - x ≤ k → 1 ≤ x → x ≤ 2 * N → ∀ y,
    mu N (tb (2 * N) x y) = mu N (tb N (mu N x) y) := by
  intro k
  induction k with
  | zero =>
    intro x h1 h2 h3 y
    have hx : x = 2 * N := by omega
    rw [hx, tb_top _ _ _ le_rfl, show 2 * N = 0 + N + N by omega, mu_add N _ hN,
      mu_add N _ hN, mu_zero hN, tb_top N N _ le_rfl]
  | succ k ih =>
    intro x h1 h2 h3 y
    rcases Nat.lt_or_ge x N with hx | hx
    · rw [mu_low h2 hx.le]
      induction y with
      | zero =>
        rw [tb_zero (by omega), tb_zero hx, show 2 * N = 0 + N + N by omega, mu_add N _ hN,
          mu_add N _ hN, mu_zero hN, mu_low hN le_rfl]
      | succ y ihy =>
        rw [tb_succ (by omega : x < 2 * N), tb_succ hx]
        have hg := tb_gt (by omega : x < 2 * N) y
        have hl := tb_le' (by omega : x < 2 * N) y
        rw [ih _ (by omega) (by omega) hl, ihy]
        have hg' := tb_gt hx y
        have hl' := tb_le' hx y
        rw [mu_low (by omega) hl']
    · rcases Nat.eq_or_lt_of_le hx with hx' | hx'
      · rw [← hx', rowN_mu hN hP, mu_low hN le_rfl, tb_top N N _ le_rfl]
      · rcases Nat.lt_or_ge x (2 * N) with hx2 | hx2
        · obtain ⟨a, rfl⟩ : ∃ a, x = a + N := ⟨x - N, by omega⟩
          rw [dF1' hN hP (by omega) (by omega), mu_add N _ hN, mu_add N a hN,
            mu_low (N := N) (v := a) (by omega) (by omega)]
        · have hx3 : x = 2 * N := by omega
          rw [hx3, tb_top _ _ _ le_rfl, show 2 * N = 0 + N + N by omega, mu_add N _ hN,
            mu_add N _ hN, mu_zero hN, tb_top N N _ le_rfl]

lemma dH' {x : ℕ} (h2 : 1 ≤ x) (h3 : x ≤ 2 * N) (y : ℕ) :
    mu N (tb (2 * N) x y) = mu N (tb N (mu N x) y) := dH hN hP _ x le_rfl h2 h3 y

lemma rowLow {a : ℕ} (h1 : 1 ≤ a) (h2 : a < N) : tb (2 * N) a (2 * N) = 2 * N := by
  classical
  have hex : ∃ P, 0 < P ∧ tb N a P = N := ⟨N, hN, hP a h1 h2.le⟩
  set P := Nat.find hex with hPdef
  have hPs : 0 < P ∧ tb N a P = N := Nat.find_spec hex
  have hmin : ∀ y, 0 < y → y < P → tb N a y ≠ N := fun y hy1 hy2 hy3 =>
    Nat.find_min hex hy2 ⟨hy1, hy3⟩
  have hdiv : P ∣ N := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have e : tb N a N = tb N a (N % P) := by
      have := tb_shift_mul h2 hPs.2 (N / P) (N % P)
      rw [Nat.div_add_mod'] at this
      exact this
    exact hmin (N % P) (by omega) (Nat.mod_lt _ hPs.1) (e ▸ hP a h1 h2.le)
  obtain ⟨j, hj⟩ := hdiv
  have hmu : mu N (tb (2 * N) a P) = N := by
    rw [dH' hN hP h1 (by omega), mu_low h1 h2.le, hPs.2, mu_low hN le_rfl]
  have hg := tb_gt (by omega : a < 2 * N) P
  have hl := tb_le' (by omega : a < 2 * N) P
  rcases Nat.lt_or_ge N (tb (2 * N) a P) with hv | hv
  · rw [mu_high hN hv hl] at hmu
    have hK : tb (2 * N) a P = 2 * N := by omega
    have e : 2 * N = (2 * j) * P + 0 := by rw [hj]; ring
    have := tb_shift_mul (by omega : a < 2 * N) hK (2 * j) 0
    rw [← e, tb_zero (by omega)] at this
    exact this
  · rw [mu_low (by omega) hv] at hmu
    have claim : ∀ y, 1 ≤ y → y ≤ P → tb (2 * N) a (P + y) = tb N a y + N := by
      intro y hy
      induction y, hy using Nat.le_induction with
      | base =>
        intro _
        rw [tb_succ (by omega), hmu, dF2 hN hP (a + 1) (by omega) (by omega), tb_one h2]
        omega
      | succ y hy ih =>
        intro hyP
        rw [← Nat.add_assoc, tb_succ (by omega), ih (by omega), tb_succ h2]
        have hc1 := tb_gt h2 y
        have hc2 := tb_le' h2 y
        have hc3 := hmin y (by omega) (by omega)
        rw [dF1' hN hP (by omega) (by omega)]
    have hK : tb (2 * N) a (P + P) = 2 * N := by
      rw [claim P hPs.1 le_rfl, hPs.2]; omega
    have e : 2 * N = j * (P + P) + 0 := by rw [hj]; ring
    have := tb_shift_mul (by omega : a < 2 * N) hK j 0
    rw [← e, tb_zero (by omega)] at this
    exact this

lemma per_double : Per (2 * N) := by
  intro a h1 h2
  rcases Nat.lt_or_ge a N with ha | ha
  · exact rowLow hN hP h1 ha
  rcases Nat.eq_or_lt_of_le ha with ha' | ha'
  · rw [← ha']
    have hK : tb (2 * N) N N = 2 * N := by rw [dF2 hN hP N hN le_rfl]; omega
    have e : tb (2 * N) N (2 * N) = tb (2 * N) N (N + N) := by congr 1; omega
    rw [e, tb_shift (by omega) hK N, hK]
  rcases Nat.lt_or_ge a (2 * N) with hb | hb
  · obtain ⟨a, rfl⟩ : ∃ b, a = b + N := ⟨a - N, by omega⟩
    rw [dF1' hN hP (by omega) (by omega),
      show 2 * N = N + N by omega, perT hN hP (by omega) (by omega), hP _ (by omega) (by omega)]
  · exact tb_top _ _ _ hb

end dbl

end OMA.S_mo_323943
namespace OMA.S_mo_323943

lemma per_pow : ∀ n, Per (2 ^ n) := by
  intro n
  induction n with
  | zero => intro a h1 h2; exact tb_top _ _ _ (by rw [pow_zero] at *; omega)
  | succ n ih =>
    rw [pow_succ']
    exact per_double (Nat.one_le_two_pow) ih

lemma ld_pow (n : ℕ) (p q r : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ 2 ^ n) (h3 : q ≤ 2 ^ n) :
    tb (2 ^ n) p (tb (2 ^ n) q r) = tb (2 ^ n) (tb (2 ^ n) p q) (tb (2 ^ n) p r) :=
  tb_ld (2 ^ n) (per_pow n) _ p le_rfl h1 h2 q h3 r

def opA (n : ℕ) (x y : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨tb (2 ^ n) (x.val + 1) (y.val + 1) - 1, by
    have := tb_le (M := 2 ^ n) (a := x.val + 1) (by omega) (y.val + 1) (by omega)
    have := x.isLt
    have := tb_pos (M := 2 ^ n) (a := x.val + 1) (by omega) (by omega) (y.val + 1) (by omega)
    omega⟩

lemma opA_val (n : ℕ) (x y : Fin (2 ^ n)) :
    (opA n x y).val = tb (2 ^ n) (x.val + 1) (y.val + 1) - 1 := rfl

lemma opA_val1 (n : ℕ) (x y : Fin (2 ^ n)) :
    (opA n x y).val + 1 = tb (2 ^ n) (x.val + 1) (y.val + 1) := by
  rw [opA_val]
  have := x.isLt
  have := tb_pos (M := 2 ^ n) (a := x.val + 1) (by omega) (by omega) (y.val + 1) (by omega)
  omega

def laverA (n : ℕ) : LaverAlg where
  size := 2 ^ n
  size_pos := Nat.two_pow_pos n
  op := opA n
  one := ⟨0, Nat.two_pow_pos n⟩
  abs := ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; omega⟩
  left_distrib x y z := by
    apply Fin.ext
    rw [opA_val n x (opA n y z), opA_val n (opA n x y) (opA n x z), opA_val1 n y z,
      opA_val1 n x y, opA_val1 n x z]
    have := x.isLt
    have := y.isLt
    rw [ld_pow n _ _ _ (by omega) (by omega) (by omega)]
  abs_left x := by
    apply Fin.ext
    show tb (2 ^ n) (2 ^ n - 1 + 1) (x.val + 1) - 1 = x.val
    have := Nat.two_pow_pos n
    rw [tb_top _ _ _ (by omega)]
    omega
  abs_right x := by
    apply Fin.ext
    show tb (2 ^ n) (x.val + 1) (2 ^ n - 1 + 1) - 1 = 2 ^ n - 1
    have := Nat.two_pow_pos n
    have := x.isLt
    rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega, per_pow n _ (by omega) (by omega)]

lemma laver_size (n : ℕ) : (laverA n).size = 2 ^ n := rfl

lemma laver_classical (n : ℕ) : IsClassicalLaverTable n (laverA n) := by
  refine ⟨rfl, rfl, rfl, fun x => ?_⟩
  show tb (2 ^ n) (x.val + 1) (0 + 1) - 1 = (x.val + 1) % 2 ^ n
  have hx : x.val < 2 ^ n := x.isLt
  rcases Nat.lt_or_ge (x.val + 1) (2 ^ n) with h | h
  · rw [tb_one h, Nat.mod_eq_of_lt h]
    omega
  · have he : x.val + 1 = 2 ^ n := by omega
    rw [tb_top _ _ _ h, he, Nat.mod_self]

lemma mu_eq {N v : ℕ} (hv : 1 ≤ v) : mu N v = (v - 1) % N + 1 := by
  unfold mu
  rw [show v + N - 1 = (v - 1) + N by omega, Nat.add_mod_right]

lemma quot_nat (N M : ℕ) (hN : 1 ≤ N) (hP : Per N) (hM : M = 2 * N) (X Y : ℕ) (hX : X < M)
    (hY : Y < M) : (tb M (X + 1) (Y + 1) - 1) % N = tb N (X % N + 1) (Y % N + 1) - 1 := by
  subst hM
  have hd := dH' hN hP (x := X + 1) (by omega) (by omega) (Y + 1)
  have hpos := tb_pos (M := 2 * N) (a := X + 1) (by omega) (by omega) (Y + 1) (by omega)
  rw [mu_eq hpos, mu_eq (v := X + 1) (by omega), Nat.add_sub_cancel] at hd
  have hc : X % N < N := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (X % N + 1) N with hc1 | hc1
  · have e : tb N (X % N + 1) (Y + 1) = tb N (X % N + 1) (Y % N + 1) := by
      have := tb_shift_mul hc1 (hP _ (by omega) hc1.le) (Y / N) (Y % N + 1)
      rw [← this]
      congr 1
      have := Nat.div_add_mod' Y N
      omega
    rw [e] at hd
    have hp2 := tb_gt hc1 (Y % N + 1)
    have hl2 := tb_le' hc1 (Y % N + 1)
    rw [mu_low (by omega) hl2] at hd
    omega
  · have he : X % N + 1 = N := by omega
    rw [he, tb_top N N _ le_rfl, mu_eq (by omega), Nat.add_sub_cancel] at hd
    rw [he, tb_top N N _ le_rfl]
    omega

def quotHom (n : ℕ) : LaverHom (laverA (n + 1)) (laverA n) where
  toFun x := ⟨x.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  map_op x y := by
    apply Fin.ext
    show (tb (2 ^ (n + 1)) (x.val + 1) (y.val + 1) - 1) % 2 ^ n =
      tb (2 ^ n) (x.val % 2 ^ n + 1) (y.val % 2 ^ n + 1) - 1
    exact quot_nat (2 ^ n) (2 ^ (n + 1)) Nat.one_le_two_pow (per_pow n) (pow_succ' 2 n)
      x.val y.val x.isLt y.isLt
  map_one := by
    apply Fin.ext
    show 0 % 2 ^ n = 0
    simp
  map_abs := by
    apply Fin.ext
    show (2 ^ (n + 1) - 1) % 2 ^ n = 2 ^ n - 1
    have := Nat.two_pow_pos n
    rw [pow_succ, show 2 ^ n * 2 - 1 = (2 ^ n - 1) + 2 ^ n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

lemma quot_surj (n : ℕ) : Function.Surjective (quotHom n).toFun := by
  intro y
  have hy := y.isLt
  have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ⟨⟨y.val, by show y.val < 2 ^ (n + 1); exact lt_trans hy this⟩, ?_⟩
  apply Fin.ext
  show y.val % 2 ^ n = y.val
  exact Nat.mod_eq_of_lt hy

def idHom (X : LaverAlg) : LaverHom X X := ⟨id, fun _ _ => rfl, rfl, rfl⟩

lemma inA (n : ℕ) : InClassA laverA (laverA n) :=
  ⟨n, laverA n, ⟨idHom _, Function.injective_id⟩, ⟨idHom _, Function.surjective_id⟩⟩

lemma fin0_eq (a b : Fin (laverA 0).size) : a = b := by
  apply Fin.ext
  have := a.isLt
  have := b.isLt
  simp only [laver_size, pow_zero] at *
  omega

def toA0 (X : LaverAlg) : LaverHom X (laverA 0) where
  toFun _ := ⟨0, Nat.two_pow_pos 0⟩
  map_op _ _ := fin0_eq _ _
  map_one := fin0_eq _ _
  map_abs := fin0_eq _ _

lemma quot_A0 (X : LaverAlg) : IsQuotient (laverA 0) X :=
  ⟨toA0 X, fun y => ⟨X.one, fin0_eq _ _⟩⟩

lemma crit_A0 : IsCriticallySimple (laverA 0) := by
  intro c ⟨x, y, hxy, _⟩
  exact absurd (fin0_eq x y) hxy

def phi1 (_ : LaverAlg) : Fin 1 := 0

def phi2 (X : LaverAlg) : Fin 2 := if X.size = 1 then 0 else 1

lemma phi2_val (X : LaverAlg) : (phi2 X).val = if X.size = 1 then 0 else 1 := by
  unfold phi2
  split_ifs <;> rfl

lemma phi2_le {X Y : LaverAlg} (h : Y.size = 1 → X.size = 1) : (phi2 X).val ≤ (phi2 Y).val := by
  rw [phi2_val, phi2_val]
  split_ifs with h1 h2 <;> simp_all

lemma calib1 : IsCalibration laverA 1 phi1 := by
  refine ⟨fun k => ⟨laverA 0, inA 0, Subsingleton.elim _ _⟩, ?_, ?_, ?_⟩ <;>
    intros <;> exact le_rfl

lemma eff1 : IsEfficient phi1 :=
  ⟨1, 0, fun _ _ => 1, fun _ _ => false, fun _ _ => by simp, fun _ _ => le_rfl,
    fun X Y => by simp [phi1]⟩

lemma calib2 : IsCalibration laverA 2 phi2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨laverA 0, inA 0, by simp [phi2, laverA]⟩
    · exact ⟨laverA 1, inA 1, by simp [phi2, laverA]⟩
  · intro X Y _ _ ⟨f, hf⟩
    apply phi2_le
    intro hY
    have h1 := Fintype.card_le_of_injective _ hf
    simp only [Fintype.card_fin] at h1
    have := X.size_pos
    omega
  · intro X Y _ _ ⟨f, hf⟩
    apply phi2_le
    intro hY
    have h1 := Fintype.card_le_of_surjective _ hf
    simp only [Fintype.card_fin] at h1
    have := Y.size_pos
    have := X.size_pos
    omega
  · intro X Y _ _ ⟨f, hf⟩
    apply phi2_le
    intro hY
    have hall : ∀ x, x = X.one := by
      intro x
      apply hf
      apply Fin.ext
      have := (f.toFun x).isLt
      have := Y.one.isLt
      omega
    have h1 : Fintype.card (Fin X.size) ≤ 1 :=
      Fintype.card_le_one_iff.2 fun a b => (hall a).trans (hall b).symm
    simp only [Fintype.card_fin] at h1
    have := X.size_pos
    omega

lemma eff2 : IsEfficient phi2 :=
  ⟨1, 0, fun _ _ => 1, fun X Y => decide ((phi2 X).val < (phi2 Y).val), fun _ _ => by simp,
    fun _ _ => le_rfl, fun X Y => decide_eq_true_iff⟩

theorem uniq_gen (M : ℕ) (hM : 0 < M) (op : Fin M → Fin M → Fin M)
    (hld : ∀ x y z, op x (op y z) = op (op x y) (op x z))
    (h1 : ∀ x : Fin M, (op x ⟨0, hM⟩).val = (x.val + 1) % M) :
    (∀ y, op ⟨M - 1, by omega⟩ y = y) ∧
    (∀ v : Fin M, ∀ hv : v.val + 1 < M, op v ⟨0, hM⟩ = ⟨v.val + 1, hv⟩) ∧
    (∀ k (a : Fin M), M - 1 - a.val ≤ k → a.val < M - 1 → ∀ b, a.val < (op a b).val) := by
  have hs : ∀ v : Fin M, ∀ hv : v.val + 1 < M, op v ⟨0, hM⟩ = ⟨v.val + 1, hv⟩ := by
    intro v hv
    apply Fin.ext
    rw [h1, Nat.mod_eq_of_lt hv]
  have htz : op ⟨M - 1, by omega⟩ ⟨0, hM⟩ = ⟨0, hM⟩ := by
    apply Fin.ext
    rw [h1]
    show (M - 1 + 1) % M = 0
    rw [show M - 1 + 1 = M by omega, Nat.mod_self]
  have htop : ∀ m (y : Fin M), y.val = m → op ⟨M - 1, by omega⟩ y = y := by
    intro m
    induction m with
    | zero =>
      intro y hy
      have : y = ⟨0, hM⟩ := Fin.ext hy
      rw [this, htz]
    | succ m ih =>
      intro y hy
      have hm : m + 1 < M := hy ▸ y.isLt
      have e : y = op ⟨m, by omega⟩ ⟨0, hM⟩ := by rw [hs _ hm]; exact Fin.ext hy
      rw [e, hld, ih _ rfl, htz]
  refine ⟨fun y => htop _ y rfl, hs, ?_⟩
  intro k
  induction k with
  | zero => intro a h h'; omega
  | succ k ih =>
    intro a ha ha' b
    have key : ∀ m (b : Fin M), b.val = m → a.val < (op a b).val := by
      intro m
      induction m with
      | zero =>
        intro b hb
        have : b = ⟨0, hM⟩ := Fin.ext hb
        rw [this, h1, Nat.mod_eq_of_lt (by omega)]
        omega
      | succ m ihm =>
        intro b hb
        have hm : m + 1 < M := hb ▸ b.isLt
        have e : b = op ⟨m, by omega⟩ ⟨0, hM⟩ := by rw [hs _ hm]; exact Fin.ext hb
        rw [e, hld]
        have hc := ihm ⟨m, by omega⟩ rfl
        set c := op a ⟨m, by omega⟩ with hcdef
        rcases Nat.lt_or_ge c.val (M - 1) with hc1 | hc1
        · have := ih c (by omega) hc1 (op a ⟨0, hM⟩)
          omega
        · have hct : c = ⟨M - 1, by omega⟩ := Fin.ext (by have := c.isLt; show c.val = M - 1; omega)
          rw [hct, htop _ _ rfl, h1, Nat.mod_eq_of_lt (by omega)]
          omega
    exact key _ b rfl

theorem uniq (M : ℕ) (hM : 0 < M) (op₁ op₂ : Fin M → Fin M → Fin M)
    (hld₁ : ∀ x y z, op₁ x (op₁ y z) = op₁ (op₁ x y) (op₁ x z))
    (hld₂ : ∀ x y z, op₂ x (op₂ y z) = op₂ (op₂ x y) (op₂ x z))
    (h₁ : ∀ x : Fin M, (op₁ x ⟨0, hM⟩).val = (x.val + 1) % M)
    (h₂ : ∀ x : Fin M, (op₂ x ⟨0, hM⟩).val = (x.val + 1) % M) : op₁ = op₂ := by
  obtain ⟨t1, s1, g1⟩ := uniq_gen M hM op₁ hld₁ h₁
  obtain ⟨t2, s2, g2⟩ := uniq_gen M hM op₂ hld₂ h₂
  have hz : ∀ a, op₁ a ⟨0, hM⟩ = op₂ a ⟨0, hM⟩ := fun a => Fin.ext (by rw [h₁, h₂])
  have eqAll : ∀ k (a : Fin M), M - 1 - a.val ≤ k → ∀ b, op₁ a b = op₂ a b := by
    intro k
    induction k with
    | zero =>
      intro a ha b
      have : a = ⟨M - 1, by omega⟩ := Fin.ext (by have := a.isLt; show a.val = M - 1; omega)
      rw [this, t1, t2]
    | succ k ih =>
      intro a ha b
      rcases Nat.lt_or_ge a.val (M - 1) with ha' | ha'
      swap
      · exact ih a (by omega) b
      have key : ∀ m (b : Fin M), b.val = m → op₁ a b = op₂ a b := by
        intro m
        induction m with
        | zero =>
          intro b hb
          have : b = ⟨0, hM⟩ := Fin.ext hb
          rw [this, hz]
        | succ m ihm =>
          intro b hb
          have hm : m + 1 < M := hb ▸ b.isLt
          set w : Fin M := ⟨m, by omega⟩ with hw
          have e1 : b = op₁ w ⟨0, hM⟩ := by rw [s1 _ hm]; exact Fin.ext hb
          have e2 : b = op₂ w ⟨0, hM⟩ := by rw [s2 _ hm]; exact Fin.ext hb
          have hc := g2 _ a (le_refl _) ha' w
          calc op₁ a b = op₁ a (op₁ w ⟨0, hM⟩) := congrArg (op₁ a) e1
            _ = op₁ (op₁ a w) (op₁ a ⟨0, hM⟩) := hld₁ _ _ _
            _ = op₁ (op₂ a w) (op₂ a ⟨0, hM⟩) := by rw [ihm w rfl, hz]
            _ = op₂ (op₂ a w) (op₂ a ⟨0, hM⟩) := ih _ (by omega) _
            _ = op₂ a (op₂ w ⟨0, hM⟩) := (hld₂ _ _ _).symm
            _ = op₂ a b := congrArg (op₂ a) e2.symm
      exact key _ b rfl
  funext a b
  exact eqAll _ a le_rfl b

theorem solution_aux : type_of% @main := by
  refine ⟨laverA, laver_classical, fun n op₁ op₂ h1 h2 h3 h4 =>
    uniq (2 ^ n) _ op₁ op₂ h1 h2 h3 h4, fun n => ⟨quotHom n, quot_surj n⟩, crit_A0,
    fun X _ => quot_A0 X, ?_, ⟨phi1, calib1, eff1⟩, ⟨phi2, calib2, eff2⟩⟩
  intro lam φ hφ
  exact ⟨fun X hX => hφ.2.2.1 _ _ (inA 0) hX (quot_A0 X),
    fun n => hφ.2.2.1 _ _ (inA n) (inA (n + 1)) ⟨quotHom n, quot_surj n⟩⟩

end OMA.S_mo_323943

theorem OMA.solution : type_of% @OMA.S_mo_323943.main := OMA.S_mo_323943.solution_aux
