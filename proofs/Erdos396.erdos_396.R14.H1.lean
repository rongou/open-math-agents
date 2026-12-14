import OMAReductions.R_Erdos396_erdos_396_R14
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R14.H1

Part 1: Using `padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial`, when
`2 * i < p` we have `(p * q + i) / p = q` and `(2 * (p * q + i)) / p = 2 * q`, so the
linear terms cancel in `v_p((2(pq+i))!) - 2 * v_p((pq+i)!) = v_p((2q)!) - 2 * v_p(q!)`.
Part 2: `p ^ a ∣ n + 1 ∣ n.centralBinom` by `Nat.succ_dvd_centralBinom`, so
`a ≤ n.centralBinom.factorization p`.
-/

private lemma padicValNat_factorial_rec (p n : ℕ) [Fact p.Prime] :
    padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
  have hp : p.Prime := Fact.out
  let b : ℕ := Nat.log p n + 2
  have hb1 : Nat.log p n < b := by omega
  have hb2 : Nat.log p (n / p) < b - 1 := by
    by_cases hnp : n < p
    · rw [Nat.div_eq_of_lt hnp, Nat.log_zero_right]; omega
    · have hlog : Nat.log p (n / p) + 1 = Nat.log p n := by
        rw [Nat.log_div_base]
        have hpos : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using (show p ≤ n by omega))
        omega
      omega
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2]
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one]
  congr 1
  have hbij : Finset.Ico 2 b = (Finset.Ico 1 (b - 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega
  rw [hbij, Finset.sum_image (fun a _ c _ h => by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ', Nat.div_div_eq_div_mul]

private lemma centralBinom_val_eq (p n : ℕ) [Fact p.Prime] :
    padicValNat p (2 * n).factorial =
      n.centralBinom.factorization p + 2 * padicValNat p n.factorial := by
  have hp : p.Prime := Fact.out
  have hcb_eq : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    simpa [Nat.centralBinom, mul_assoc] using h
  have hcb0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hf0 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  rw [← hcb_eq, padicValNat.mul hcb0 (mul_ne_zero hf0 hf0), padicValNat.mul hf0 hf0,
    Nat.factorization_def _ hp]
  ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R14.H1 := by
  constructor
  · intro p q i hp h2i
    have : Fact p.Prime := ⟨hp⟩
    have hdiv1 : (p * q + i) / p = q := by
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hdiv2 : (2 * (p * q + i)) / p = 2 * q := by
      have heq : 2 * (p * q + i) = p * (2 * q) + 2 * i := by ring
      rw [heq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2i, add_zero]
    have h1 := centralBinom_val_eq p (p * q + i)
    have h2 := centralBinom_val_eq p q
    have hr1 := padicValNat_factorial_rec p (p * q + i)
    have hr2 := padicValNat_factorial_rec p (2 * (p * q + i))
    rw [hdiv1] at hr1
    rw [hdiv2] at hr2
    omega
  · intro p a n hp hpa
    have hdvd : p ^ a ∣ n.centralBinom := hpa.trans (Nat.succ_dvd_centralBinom n)
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hdvd
