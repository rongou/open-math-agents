import OMAReductions.R_oeis_a003001_R1_H2_R1_H1_R1

-- Step oeis-a003001.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a003001.R1.H2.R1.H1.R1
-- Credit: @MatEE404
-- H1 := ∀ a b d : ℕ, a ≤ 40 → b ≤ 30 → d ≤ 20 → p10^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10
-- Certificate: a structural digit function equal to Nat.digits; the kernel iterates the digit product on all 41 * 31 * 21 points of the box.

section O2PBOX

def o2_dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: o2_dg f (n / 10)

theorem o2_dg_eq : ∀ f n : ℕ, n ≤ f → o2_dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [o2_dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [o2_dg]
    · rw [o2_dg, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0),
        ih (n / 10) (by omega)]

def o2_p (n : ℕ) : ℕ := if n = 0 then 0 else (o2_dg n n).prod

theorem o2_p_eq : o2_p = OMA.S_oeis_a003001.p10 := by
  funext n
  simp only [o2_p, OMA.S_oeis_a003001.p10, o2_dg_eq n n le_rfl]

def o2_chk : Bool :=
  (List.range 41).all fun a => (List.range 31).all fun b => (List.range 21).all fun d =>
    decide (o2_p^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10)

theorem o2_cert : o2_chk = true := by
  decide +kernel

end O2PBOX

theorem OMA.solution : OMA.R_oeis_a003001_R1_H2_R1_H1_R1.H1 := by
  intro a b d ha hb hd
  have h := o2_cert
  simp only [o2_chk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h a (by omega) b (by omega) d (by omega)
  rwa [o2_p_eq] at this
