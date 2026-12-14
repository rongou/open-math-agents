import OMAStatements.S_oeis_a364368
import Mathlib

-- Problem: A364368: An irregular triangle read by rows, the 5th row-symmetric Fibonaccian triangle: T(n,k) is the Whitney number of level k of the (5,
-- Statement: statements/oeis-a364368.lean (declaration OMA.S_oeis_a364368.main)
-- Credit: @mjkang-estrella
-- Known result: M. Tenn, arXiv:2608.13401 (2026), Corollary 3.3.7 / Theorem 3.3.11. This proof is independent of
-- that paper: the ballot walk of the letters is refined by a bonded-token vector b (local count recursion for
-- U n c d = number of valid words whose ballot vector dominates (c, d)), its antidiagonal sums satisfy the
-- peakless Motzkin prefix recursion, and the power series identity A = 1 + X A + X^2 A^2 - X^2 A finishes.


namespace OMA.S_oeis_a364368

open PowerSeries

theorem A004148_zero : A004148 0 = 1 := by rw [A004148]

theorem A004148_succ (n : ℕ) : A004148 (n + 1) = A004148 n +
    ∑ k : Fin n, if 1 ≤ (k : ℕ) then A004148 k * A004148 (n - 1 - k) else 0 := by
  rw [A004148]

theorem A004148_one : A004148 1 = 1 := by
  rw [A004148_succ, A004148_zero]; simp

noncomputable def Aps : PowerSeries ℤ := PowerSeries.mk (fun n => (A004148 n : ℤ))

theorem coeff_Aps (n : ℕ) : coeff n Aps = (A004148 n : ℤ) := by simp [Aps]

theorem conv_eq (m : ℕ) :
    ((∑ k : Fin (m + 1), if 1 ≤ (k : ℕ) then A004148 k * A004148 (m + 1 - 1 - k) else 0 : ℕ) : ℤ) + A004148 m
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (A004148 p.1 : ℤ) * A004148 p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Fin.sum_univ_eq_sum_range (fun k => if 1 ≤ k then A004148 k * A004148 (m + 1 - 1 - k) else 0)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k => (A004148 k : ℤ) * A004148 (m - k))]
  push_cast
  simp [A004148_zero]

theorem Aps_eq : Aps = 1 + X * Aps + X ^ 2 * Aps ^ 2 - X ^ 2 * Aps := by
  ext n
  rcases n with _ | _ | m
  · simp [coeff_Aps, A004148_zero, coeff_X_pow_mul']
  · simp [coeff_Aps, A004148_one, coeff_X_pow_mul', A004148_zero]
  · have h := conv_eq m
    simp only [map_add, map_sub, coeff_one, coeff_succ_X_mul, coeff_X_pow_mul']
    simp only [show 2 ≤ m + 1 + 1 from by omega, if_true, show m + 1 + 1 - 2 = m from by omega,
      show m + 1 + 1 ≠ 0 from by omega, if_false, sq Aps, coeff_mul, coeff_Aps]
    rw [A004148_succ (m + 1)]
    push_cast at h ⊢
    linear_combination h

noncomputable def Cps (h : ℕ) : PowerSeries ℤ := X ^ h * Aps ^ (h + 1)

noncomputable def cc (n h : ℕ) : ℤ := coeff n (Cps h)

theorem cc_zero (h : ℕ) : cc 0 h = if h = 0 then 1 else 0 := by
  unfold cc Cps
  rw [coeff_X_pow_mul']
  rcases h with _ | h
  · simp [Aps, A004148_zero]
  · simp

theorem Cps_rec (h : ℕ) : Cps h = (if h = 0 then 1 else X * Cps (h - 1)) + X * Cps h + X * Cps (h + 1)
    - X ^ 2 * Cps h := by
  have FE := Aps_eq
  rcases h with _ | h
  · simp only [Cps, if_true]
    linear_combination FE
  · simp only [Cps, show h + 1 ≠ 0 from by omega, if_false, show h + 1 - 1 = h from by omega]
    linear_combination (X ^ (h + 1) * Aps ^ (h + 1)) * FE

theorem cc_rec (n h : ℕ) : cc (n + 1) h = (if h = 0 then 0 else cc n (h - 1)) + cc n h + cc n (h + 1)
    - (if n = 0 then 0 else cc (n - 1) h) := by
  unfold cc
  conv_lhs => rw [Cps_rec h]
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_X_pow_mul']
  rcases h with _ | h <;> rcases n with _ | n <;> simp [coeff_one, coeff_succ_X_mul]

end OMA.S_oeis_a364368

namespace OMA.S_oeis_a364368

/-- weight of the local letter `a` (0,1,2 for the comment's 1,2,3) read at time `j`, coordinate `r` -/
def dr (r j : ℕ) (a : Fin 3) : ℤ :=
  if j % 2 = 1 then iverson ((a : ℕ) + 1 = r) - iverson ((a : ℕ) = r)
  else iverson ((a : ℕ) + r = 2) - iverson ((a : ℕ) + r = 3)

def phi {n : ℕ} (x : Fin n → Fin 3) : Fin n → ℕ := fun k => (k : ℕ) * 3 + 1 + (x k : ℕ)

def vs (n : ℕ) (x : Fin n → Fin 3) (q r : ℕ) : ℤ :=
  ∑ k : Fin n, if n + 1 - q ≤ (k : ℕ) + 1 then dr r (n - k) (x k) else 0

def V (n : ℕ) (x : Fin n → Fin 3) (r : ℕ) : ℤ := ∑ k : Fin n, dr r (n - k) (x k)

def NC (n : ℕ) (x : Fin n → Fin 3) : Prop := ∀ i j : Fin n, (i : ℕ) + 1 = j → ¬ (x i = 2 ∧ x j = 0)

def B (n : ℕ) (x : Fin n → Fin 3) : Prop := ∀ q ∈ Finset.Icc 1 n, ∀ r ∈ Finset.Icc 1 2, 0 ≤ vs n x q r

def Gr (n : ℕ) (x : Fin n → Fin 3) : Prop := NC n x ∧ B n x

instance instDecGr (n : ℕ) : DecidablePred (Gr n) := fun x => by
  unfold Gr NC B; infer_instance

theorem iverson_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : iverson p = iverson q := by
  unfold iverson
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

theorem iverson_true {p : Prop} [Decidable p] (h : p) : iverson p = 1 := if_pos h

theorem iverson_false {p : Prop} [Decidable p] (h : ¬ p) : iverson p = 0 := if_neg h

theorem ballotTerm_phi (n : ℕ) (x : Fin n → Fin 3) (r : ℕ) (k : Fin n) :
    ballotTerm 3 n (phi x) r k = dr r (n - k) (x k) := by
  have hx := (x k).isLt
  have e1 : n + 1 - ((k : ℕ) + 1) = n - k := by omega
  have hS : ((phi x k : ℕ) : ℤ) = ((k : ℕ) : ℤ) * 3 + 1 + ((x k : ℕ) : ℤ) := by simp [phi]
  simp only [ballotTerm, dr, e1, hS]
  rcases Nat.mod_two_eq_zero_or_one (n - k) with hp | hp
  · rw [iverson_false (by omega : ¬ ((n - k) % 2 = 1)), iverson_true hp, if_neg (by omega), zero_mul, one_mul,
      zero_add]
    congr 1 <;> apply iverson_congr <;> push_cast <;> omega
  · rw [iverson_true hp, iverson_false (by omega : ¬ ((n - k) % 2 = 0)), if_pos hp, zero_mul, one_mul,
      add_zero]
    congr 1 <;> apply iverson_congr <;> push_cast <;> omega

theorem vs_eq (n : ℕ) (x : Fin n → Fin 3) (q r : ℕ) :
    vs n x q r = ∑ k ∈ Finset.univ.filter (fun k : Fin n => n + 1 - q ≤ (k : ℕ) + 1),
      ballotTerm 3 n (phi x) r k := by
  rw [Finset.sum_filter]
  unfold vs
  simp only [ballotTerm_phi]

theorem ballot_iff (n : ℕ) (x : Fin n → Fin 3) : IsBallotAdmissible 3 n (phi x) ↔ B n x := by
  unfold IsBallotAdmissible B
  simp only [Finset.mem_Icc, ← vs_eq]
  constructor
  · intro h q hq r hr
    exact h q hq.1 hq.2 r hr.1 (by omega)
  · intro h q hq1 hq2 r hr1 hr2
    exact h q ⟨hq1, hq2⟩ r ⟨hr1, by omega⟩

theorem nc_iff (n : ℕ) (x : Fin n → Fin 3) : (∀ i j : Fin n, phi x i + 1 ≠ phi x j) ↔ NC n x := by
  constructor
  · intro h i j hij hx
    apply h i j
    have a1 : ((x i : Fin 3) : ℕ) = 2 := by rw [hx.1]; rfl
    have a2 : ((x j : Fin 3) : ℕ) = 0 := by rw [hx.2]; rfl
    simp only [phi]
    omega
  · intro h i j heq
    simp only [phi] at heq
    have hi := (x i).isLt
    have hj := (x j).isLt
    by_cases hij : (i : ℕ) = j
    · have : i = j := Fin.ext hij
      subst this
      omega
    · have h3 : (i : ℕ) + 1 = j ∧ ((x i : Fin 3) : ℕ) = 2 ∧ ((x j : Fin 3) : ℕ) = 0 := by omega
      exact h i j h3.1 ⟨Fin.ext h3.2.1, Fin.ext h3.2.2⟩

theorem phi_blocks (n : ℕ) (x : Fin n → Fin 3) :
    ∀ j : Fin n, (j : ℕ) * 3 + 1 ≤ phi x j ∧ phi x j ≤ ((j : ℕ) + 1) * 3 := by
  intro j
  have := (x j).isLt
  simp only [phi]
  omega

theorem phi_injective (n : ℕ) : Function.Injective (@phi n) := by
  intro x y h
  funext k
  have := congrFun h k
  simp only [phi] at this
  exact Fin.ext (by omega)

theorem set_eq (n : ℕ) : {S : Fin n → ℕ | IsFibonaccianString 3 n S ∧ IsBallotAdmissible 3 n S}
    = phi '' {x | Gr n x} := by
  ext S
  constructor
  · rintro ⟨⟨hb, hnc⟩, hbal⟩
    let x : Fin n → Fin 3 := fun k => ⟨S k - ((k : ℕ) * 3 + 1), by have := hb k; omega⟩
    have hx : phi x = S := by
      funext k
      have := hb k
      simp only [phi, x]
      omega
    refine ⟨x, ?_, hx⟩
    rw [← hx] at hnc hbal
    exact ⟨(nc_iff n x).1 hnc, (ballot_iff n x).1 hbal⟩
  · rintro ⟨x, ⟨hnc, hb⟩, rfl⟩
    exact ⟨⟨phi_blocks n x, (nc_iff n x).2 hnc⟩, (ballot_iff n x).2 hb⟩

theorem ncard_eq (n : ℕ) :
    Set.ncard {S : Fin n → ℕ | IsFibonaccianString 3 n S ∧ IsBallotAdmissible 3 n S}
      = (Finset.univ.filter (Gr n)).card := by
  rw [set_eq, Set.ncard_image_of_injective _ (phi_injective n)]
  rw [show {x | Gr n x} = ((Finset.univ.filter (Gr n) : Finset (Fin n → Fin 3)) : Set (Fin n → Fin 3)) by
    ext; simp]
  exact Set.ncard_coe_finset _

/-! cons recursions -/

theorem V_zero (x : Fin 0 → Fin 3) (r : ℕ) : V 0 x r = 0 := by simp [V]

theorem V_cons (n : ℕ) (a : Fin 3) (t : Fin n → Fin 3) (r : ℕ) :
    V (n + 1) (Fin.cons a t) r = dr r (n + 1) a + V n t r := by
  unfold V
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show n + 1 - ((k : ℕ) + 1) = n - k by omega]

theorem vs_cons_le (n : ℕ) (a : Fin 3) (t : Fin n → Fin 3) (q r : ℕ) (hq : q ≤ n) :
    vs (n + 1) (Fin.cons a t) q r = vs n t q r := by
  unfold vs
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero]
  rw [if_neg (by omega), zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [show n + 1 - ((k : ℕ) + 1) = n - k by omega]
  split_ifs <;> first | rfl | omega

theorem vs_cons_full (n : ℕ) (a : Fin 3) (t : Fin n → Fin 3) (r : ℕ) :
    vs (n + 1) (Fin.cons a t) (n + 1) r = dr r (n + 1) a + V n t r := by
  unfold vs V
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero]
  rw [if_pos (by omega), Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show n + 1 - ((k : ℕ) + 1) = n - k by omega, if_pos (by omega)]

theorem vs_self (n : ℕ) (x : Fin n → Fin 3) (r : ℕ) : vs n x n r = V n x r := by
  unfold vs V
  apply Finset.sum_congr rfl
  intro k _
  rw [if_pos (by omega)]

theorem forall_Icc12 (P : ℕ → Prop) : (∀ r ∈ Finset.Icc 1 2, P r) ↔ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 1 (by simp), h 2 (by simp)⟩
  · rintro ⟨h1, h2⟩ r hr
    simp only [Finset.mem_Icc] at hr
    obtain ⟨hr1, hr2⟩ := hr
    interval_cases r <;> assumption

theorem B_cons (n : ℕ) (a : Fin 3) (t : Fin n → Fin 3) :
    B (n + 1) (Fin.cons a t) ↔ B n t ∧ 0 ≤ V (n + 1) (Fin.cons a t) 1 ∧ 0 ≤ V (n + 1) (Fin.cons a t) 2 := by
  have hv : ∀ r, V (n + 1) (Fin.cons a t) r = vs (n + 1) (Fin.cons a t) (n + 1) r := by
    intro r; rw [vs_cons_full, V_cons]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro q hq r hr
      simp only [Finset.mem_Icc] at hq
      rw [← vs_cons_le n a t q r hq.2]
      exact h q (by simp only [Finset.mem_Icc]; omega) r hr
    · rw [hv]; exact h (n + 1) (by simp) 1 (by simp)
    · rw [hv]; exact h (n + 1) (by simp) 2 (by simp)
  · rintro ⟨h, h1, h2⟩ q hq r hr
    simp only [Finset.mem_Icc] at hq
    rcases Nat.lt_or_ge q (n + 1) with hlt | hge
    · rw [vs_cons_le n a t q r (by omega)]
      exact h q (by simp only [Finset.mem_Icc]; omega) r hr
    · have : q = n + 1 := by omega
      subst this
      rw [← hv]
      simp only [Finset.mem_Icc] at hr
      obtain ⟨hr1, hr2⟩ := hr
      interval_cases r <;> assumption

theorem NC_cons (n : ℕ) (a : Fin 3) (t : Fin n → Fin 3) :
    NC (n + 1) (Fin.cons a t) ↔ NC n t ∧ ¬ (a = 2 ∧ ∃ j : Fin n, (j : ℕ) = 0 ∧ t j = 0) := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro i j hij h
      apply H i.succ j.succ (by simp only [Fin.val_succ]; omega)
      simpa only [Fin.cons_succ] using h
    · rintro ⟨ha, j, hj0, hj⟩
      apply H 0 j.succ (by simp only [Fin.val_succ, Fin.val_zero]; omega)
      simpa only [Fin.cons_succ, Fin.cons_zero] using ⟨ha, hj⟩
  · rintro ⟨H, Hp⟩ i j hij hx
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        apply Hp
        simp only [Fin.cons_succ, Fin.cons_zero] at hx
        simp only [Fin.val_succ, Fin.val_zero] at hij
        exact ⟨hx.1, j, by omega, hx.2⟩
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ] at hx
        simp only [Fin.val_succ] at hij
        exact H i j (by omega) hx

/-- the type (1 or 2) of the letter read at time `j` -/
def tau (j : ℕ) : ℕ := if j % 2 = 1 then 1 else 2

def Vc (n : ℕ) (x : Fin n → Fin 3) : ℤ × ℤ := (V n x (tau (n + 1)), V n x (tau n))

def w1 (a : Fin 3) : ℤ := if a = 0 then 1 else if a = 1 then -1 else 0

def w2 (a : Fin 3) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1

theorem tau_add_two (j : ℕ) : tau (j + 2) = tau j := by
  unfold tau
  rw [show (j + 2) % 2 = j % 2 by omega]

theorem dr_tau (j : ℕ) (a : Fin 3) : dr (tau j) j a = w1 a := by
  unfold dr tau w1 iverson
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp <;> fin_cases a <;> simp [hp]

theorem dr_tau' (j : ℕ) (a : Fin 3) : dr (tau (j + 1)) j a = w2 a := by
  unfold dr tau w2 iverson
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp
  · rw [show (j + 1) % 2 = 1 by omega]
    fin_cases a <;> simp [hp]
  · rw [show (j + 1) % 2 = 0 by omega]
    fin_cases a <;> simp [hp]

theorem Vc_cons (n : ℕ) (a : Fin 3) (t : Fin n → Fin 3) :
    Vc (n + 1) (Fin.cons a t) = ((Vc n t).2 + w2 a, (Vc n t).1 + w1 a) := by
  have h2 : dr (tau (n + 1 + 1)) (n + 1) a = w2 a := dr_tau' (n + 1) a
  have h1 : dr (tau (n + 1)) (n + 1) a = w1 a := dr_tau (n + 1) a
  have h3 : tau (n + 1 + 1) = tau n := tau_add_two n
  unfold Vc
  rw [V_cons, V_cons, h1, h2, h3]
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem tau_pair (j : ℕ) : (tau (j + 1) = 1 ∧ tau j = 2) ∨ (tau (j + 1) = 2 ∧ tau j = 1) := by
  unfold tau
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp
  · left; rw [show (j + 1) % 2 = 1 by omega, hp]; simp
  · right; rw [show (j + 1) % 2 = 0 by omega, hp]; simp

theorem Vc_nonneg_iff (n : ℕ) (x : Fin n → Fin 3) :
    (0 ≤ V n x 1 ∧ 0 ≤ V n x 2) ↔ (0 ≤ (Vc n x).1 ∧ 0 ≤ (Vc n x).2) := by
  unfold Vc
  rcases tau_pair n with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2] <;> tauto

theorem Gr_cons (n : ℕ) (a : Fin 3) (t : Fin n → Fin 3) :
    Gr (n + 1) (Fin.cons a t) ↔ Gr n t ∧ (0 ≤ (Vc (n + 1) (Fin.cons a t)).1 ∧ 0 ≤ (Vc (n + 1) (Fin.cons a t)).2)
      ∧ ¬ (a = 2 ∧ ∃ j : Fin n, (j : ℕ) = 0 ∧ t j = 0) := by
  unfold Gr
  rw [NC_cons, B_cons, ← Vc_nonneg_iff]
  tauto

theorem Gr_nonneg (n : ℕ) (x : Fin n → Fin 3) (h : Gr n x) : 0 ≤ (Vc n x).1 ∧ 0 ≤ (Vc n x).2 := by
  rw [← Vc_nonneg_iff]
  rcases n with _ | n
  · simp [V_zero]
  · have hb := h.2
    refine ⟨?_, ?_⟩
    · rw [← vs_self]; exact hb (n + 1) (by simp) 1 (by simp)
    · rw [← vs_self]; exact hb (n + 1) (by simp) 2 (by simp)

end OMA.S_oeis_a364368

namespace OMA.S_oeis_a364368

theorem card_cons (n : ℕ) (P : (Fin (n + 1) → Fin 3) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card
      = ∑ a : Fin 3, (Finset.univ.filter (fun t : Fin n → Fin 3 => P (Fin.cons a t))).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- number of valid letter words whose (swapped) ballot vector dominates `(c, d)` -/
def U (n c d : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 3 => Gr n x ∧ (c : ℤ) ≤ (Vc n x).1 ∧ (d : ℤ) ≤ (Vc n x).2)).card

theorem pattern_card (n c d : ℕ) :
    (Finset.univ.filter (fun t : Fin n → Fin 3 =>
      (Gr n t ∧ (d : ℤ) ≤ (Vc n t).1 ∧ ((c + 1 : ℕ) : ℤ) ≤ (Vc n t).2) ∧
        ∃ j : Fin n, (j : ℕ) = 0 ∧ t j = 0)).card = if n = 0 then 0 else U (n - 1) c d := by
  rcases n with _ | n
  · simp only [if_true]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro t _ ⟨_, j, _, _⟩
    exact j.elim0
  · simp only [show n + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
    rw [card_cons, Fin.sum_univ_three]
    have e1 : (Finset.univ.filter (fun t : Fin n → Fin 3 =>
        (Gr (n + 1) (Fin.cons 1 t) ∧ (d : ℤ) ≤ (Vc (n + 1) (Fin.cons 1 t)).1 ∧
          ((c + 1 : ℕ) : ℤ) ≤ (Vc (n + 1) (Fin.cons 1 t)).2) ∧
          ∃ j : Fin (n + 1), (j : ℕ) = 0 ∧ (Fin.cons 1 t : Fin (n + 1) → Fin 3) j = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro t _ ⟨_, j, hj0, hj⟩
      have : j = 0 := Fin.ext hj0
      subst this
      simp at hj
    have e2 : (Finset.univ.filter (fun t : Fin n → Fin 3 =>
        (Gr (n + 1) (Fin.cons 2 t) ∧ (d : ℤ) ≤ (Vc (n + 1) (Fin.cons 2 t)).1 ∧
          ((c + 1 : ℕ) : ℤ) ≤ (Vc (n + 1) (Fin.cons 2 t)).2) ∧
          ∃ j : Fin (n + 1), (j : ℕ) = 0 ∧ (Fin.cons 2 t : Fin (n + 1) → Fin 3) j = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro t _ ⟨_, j, hj0, hj⟩
      have : j = 0 := Fin.ext hj0
      subst this
      simp at hj
    rw [e1, e2, add_zero, add_zero]
    unfold U
    congr 1
    apply Finset.filter_congr
    intro t _
    rw [Gr_cons, Vc_cons]
    simp only [w1, w2, if_true]
    constructor
    · rintro ⟨⟨⟨hg, _, _⟩, h1, h2⟩, _⟩
      refine ⟨hg, ?_, ?_⟩ <;> push_cast at * <;> omega
    · rintro ⟨hg, h1, h2⟩
      have hn := Gr_nonneg n t hg
      refine ⟨⟨⟨hg, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, 0, rfl, rfl⟩
      · push_cast at *; omega
      · push_cast at *; omega
      · simp
      · push_cast at *; omega
      · push_cast at *; omega

theorem U_succ (n c d : ℕ) :
    U (n + 1) c d + (if n = 0 then 0 else U (n - 1) c d) = U n (d - 1) c + U n (d + 1) (c - 1) + U n d (c + 1) := by
  rw [← pattern_card]
  unfold U
  rw [card_cons, Fin.sum_univ_three]
  have e0 : (Finset.univ.filter (fun t : Fin n → Fin 3 => Gr (n + 1) (Fin.cons 0 t) ∧
      (c : ℤ) ≤ (Vc (n + 1) (Fin.cons 0 t)).1 ∧ (d : ℤ) ≤ (Vc (n + 1) (Fin.cons 0 t)).2))
      = Finset.univ.filter (fun t : Fin n → Fin 3 => Gr n t ∧ ((d - 1 : ℕ) : ℤ) ≤ (Vc n t).1 ∧ (c : ℤ) ≤ (Vc n t).2) := by
    apply Finset.filter_congr
    intro t _
    rw [Gr_cons, Vc_cons]
    simp only [w1, w2, if_true]
    constructor
    · rintro ⟨⟨hg, _, _⟩, h1, h2⟩
      have hn := Gr_nonneg n t hg
      refine ⟨hg, ?_, ?_⟩ <;> omega
    · rintro ⟨hg, h1, h2⟩
      have hn := Gr_nonneg n t hg
      refine ⟨⟨hg, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
      · omega
      · omega
      · simp
      · omega
      · omega
  have e1 : (Finset.univ.filter (fun t : Fin n → Fin 3 => Gr (n + 1) (Fin.cons 1 t) ∧
      (c : ℤ) ≤ (Vc (n + 1) (Fin.cons 1 t)).1 ∧ (d : ℤ) ≤ (Vc (n + 1) (Fin.cons 1 t)).2))
      = Finset.univ.filter (fun t : Fin n → Fin 3 => Gr n t ∧ ((d + 1 : ℕ) : ℤ) ≤ (Vc n t).1 ∧
          ((c - 1 : ℕ) : ℤ) ≤ (Vc n t).2) := by
    apply Finset.filter_congr
    intro t _
    rw [Gr_cons, Vc_cons]
    simp only [w1, w2, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
    constructor
    · rintro ⟨⟨hg, _, _⟩, h1, h2⟩
      have hn := Gr_nonneg n t hg
      refine ⟨hg, ?_, ?_⟩ <;> omega
    · rintro ⟨hg, h1, h2⟩
      have hn := Gr_nonneg n t hg
      refine ⟨⟨hg, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
      · omega
      · omega
      · simp
      · omega
      · omega
  have e2 : (Finset.univ.filter (fun t : Fin n → Fin 3 => Gr (n + 1) (Fin.cons 2 t) ∧
      (c : ℤ) ≤ (Vc (n + 1) (Fin.cons 2 t)).1 ∧ (d : ℤ) ≤ (Vc (n + 1) (Fin.cons 2 t)).2))
      = (Finset.univ.filter (fun t : Fin n → Fin 3 => Gr n t ∧ (d : ℤ) ≤ (Vc n t).1 ∧
          ((c + 1 : ℕ) : ℤ) ≤ (Vc n t).2)).filter (fun t => ¬ ∃ j : Fin n, (j : ℕ) = 0 ∧ t j = 0) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro t _
    rw [Gr_cons, Vc_cons]
    simp only [w1, w2, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, true_and]
    constructor
    · rintro ⟨⟨hg, _, hp⟩, h1, h2⟩
      have hn := Gr_nonneg n t hg
      refine ⟨⟨hg, ?_, ?_⟩, hp⟩
      · omega
      · push_cast; omega
    · rintro ⟨⟨hg, h1, h2⟩, hp⟩
      have hn := Gr_nonneg n t hg
      push_cast at h2
      refine ⟨⟨hg, ⟨?_, ?_⟩, hp⟩, ?_, ?_⟩
      · omega
      · omega
      · omega
      · omega
  rw [e0, e1, e2]
  have key := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun t : Fin n → Fin 3 => Gr n t ∧ (d : ℤ) ≤ (Vc n t).1 ∧ ((c + 1 : ℕ) : ℤ) ≤ (Vc n t).2))
    (fun t => ∃ j : Fin n, (j : ℕ) = 0 ∧ t j = 0)
  rw [Finset.filter_filter] at key
  omega

/-! antidiagonal sums -/

def Mh (n h : ℕ) : ℤ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, (U n p.1 p.2 : ℤ)

theorem T1 (f : ℕ → ℕ → ℤ) (h : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, f (p.2 - 1) p.1
      = f 0 h + (if h = 0 then 0 else ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (h - 1), f p.1 p.2) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rcases h with _ | h
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp

theorem T2 (f : ℕ → ℕ → ℤ) (h : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, f (p.2 + 1) (p.1 - 1)
      = f (h + 1) 0 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, f p.1 p.2 - f 0 h := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rcases h with _ | h
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ' (f := fun p => f (p.1 + 1) (p.2 - 1)),
      Finset.Nat.sum_antidiagonal_succ (f := fun p => f p.1 p.2)]
    simp only [Nat.add_sub_cancel, Nat.zero_sub]
    ring

theorem T3 (f : ℕ → ℕ → ℤ) (h : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, f p.2 (p.1 + 1)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (h + 1), f p.1 p.2 - f (h + 1) 0 := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_succ' (f := fun p => f p.1 p.2)]
  simp

theorem Mh_succ (n h : ℕ) : Mh (n + 1) h = (if h = 0 then 0 else Mh n (h - 1)) + Mh n h + Mh n (h + 1)
    - (if n = 0 then 0 else Mh (n - 1) h) := by
  have hU : ∀ p : ℕ × ℕ, (U (n + 1) p.1 p.2 : ℤ) = (U n (p.2 - 1) p.1 : ℤ) + U n (p.2 + 1) (p.1 - 1)
      + U n p.2 (p.1 + 1) - (if n = 0 then 0 else (U (n - 1) p.1 p.2 : ℤ)) := by
    intro p
    have h0 := U_succ n p.1 p.2
    have h' : ((U (n + 1) p.1 p.2 + (if n = 0 then 0 else U (n - 1) p.1 p.2) : ℕ) : ℤ)
        = ((U n (p.2 - 1) p.1 + U n (p.2 + 1) (p.1 - 1) + U n p.2 (p.1 + 1) : ℕ) : ℤ) := by rw [h0]
    push_cast at h'
    split_ifs at h' ⊢ <;> linarith
  have s1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, (U n (p.2 - 1) p.1 : ℤ)
      = U n 0 h + (if h = 0 then 0 else Mh n (h - 1)) := T1 (fun a b => (U n a b : ℤ)) h
  have s2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, (U n (p.2 + 1) (p.1 - 1) : ℤ)
      = U n (h + 1) 0 + Mh n h - U n 0 h := T2 (fun a b => (U n a b : ℤ)) h
  have s3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, (U n p.2 (p.1 + 1) : ℤ)
      = Mh n (h + 1) - U n (h + 1) 0 := T3 (fun a b => (U n a b : ℤ)) h
  have s4 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, (if n = 0 then 0 else (U (n - 1) p.1 p.2 : ℤ))
      = if n = 0 then 0 else Mh (n - 1) h := by
    split_ifs
    · simp
    · rfl
  have e : Mh (n + 1) h = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, (U (n + 1) p.1 p.2 : ℤ) := rfl
  rw [e, Finset.sum_congr rfl (fun p _ => hU p), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, s1, s2, s3, s4]
  ring

theorem U_zero (c d : ℕ) : U 0 c d = if c = 0 ∧ d = 0 then 1 else 0 := by
  unfold U
  have hg : ∀ x : Fin 0 → Fin 3, Gr 0 x := by
    intro x
    refine ⟨fun i => i.elim0, ?_⟩
    intro q hq
    simp at hq
  have hv : ∀ x : Fin 0 → Fin 3, Vc 0 x = (0, 0) := by
    intro x
    simp [Vc, V_zero]
  simp only [hv, hg, true_and]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply h
    omega

theorem Mh_zero (h : ℕ) : Mh 0 h = if h = 0 then 1 else 0 := by
  unfold Mh
  rcases h with _ | h
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, U_zero]
    simp
  · simp only [show h + 1 ≠ 0 by omega, if_false]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [U_zero, if_neg (by omega)]
    simp

theorem Mh_eq_cc : ∀ n, (∀ h, Mh n h = cc n h) ∧ (∀ h, Mh (n + 1) h = cc (n + 1) h) := by
  intro n
  induction n with
  | zero =>
    have h0 : ∀ h, Mh 0 h = cc 0 h := fun h => by rw [Mh_zero, cc_zero]
    refine ⟨h0, fun h => ?_⟩
    rw [Mh_succ, cc_rec]
    simp only [if_true]
    rw [h0 h, h0 (h + 1)]
    split_ifs
    · rfl
    · rw [h0 (h - 1)]
  | succ n ih =>
    refine ⟨ih.2, fun h => ?_⟩
    rw [Mh_succ, cc_rec]
    simp only [show n + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
    rw [ih.2 h, ih.2 (h + 1), ih.1 h]
    split_ifs
    · rfl
    · rw [ih.2 (h - 1)]

theorem card_Gr (n : ℕ) : ((Finset.univ.filter (Gr n)).card : ℤ) = A004148 n := by
  have h1 : (Finset.univ.filter (Gr n)).card = U n 0 0 := by
    unfold U
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · intro hg
      have := Gr_nonneg n x hg
      exact ⟨hg, by push_cast; exact this.1, by push_cast; exact this.2⟩
    · exact fun h => h.1
  have h2 : (U n 0 0 : ℤ) = Mh n 0 := by
    unfold Mh
    simp
  rw [h1, h2, (Mh_eq_cc n).1 0]
  unfold cc Cps
  simp [coeff_Aps]

theorem main_proof : ∀ n : ℕ,
    Set.ncard {S : Fin n → ℕ | IsFibonaccianString 3 n S ∧ IsBallotAdmissible 3 n S} = A004148 n := by
  intro n
  rw [ncard_eq]
  exact_mod_cast card_Gr n

end OMA.S_oeis_a364368

theorem OMA.solution : type_of% @OMA.S_oeis_a364368.main := OMA.S_oeis_a364368.main_proof
