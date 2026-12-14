import OMAReductions.R_oeis_a053182_R1

/-
The character interval and convolution estimates are adapted from
proofs/Erdos653.erdos_653.R2.H1.lean in lefttosolve2/open-math-agents,
main commit 15a200a6aec853255730f276e1325bd6a72ac4db.
That source is distributed under Apache-2.0.
The character is changed from modulus four to modulus three.
-/

namespace A053182Local

open OMA.S_oeis_a053182

theorem vanishingResidues_lt (q : ℕ) (hq : q.Prime) : vanishingResidues q < q := by
  have hs : (Finset.range q).filter (fun r => q ∣ r * (r ^ 2 + r + 1)) ⊂
      Finset.range q := by
    apply Finset.filter_ssubset.mpr
    by_cases h3 : q = 3
    · subst q
      exact ⟨2, by decide, by decide⟩
    · refine ⟨1, Finset.mem_range.mpr hq.one_lt, ?_⟩
      change ¬q ∣ 3
      intro h
      exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h)
  simpa only [vanishingResidues, Finset.card_range] using Finset.card_lt_card hs

theorem vanishingResidues_eq_card (q : ℕ) [Fact q.Prime] :
    vanishingResidues q =
      ((Finset.univ : Finset (ZMod q)).filter fun z => z * (z ^ 2 + z + 1) = 0).card := by
  have hq : q.Prime := Fact.out
  unfold vanishingResidues
  apply Finset.card_bij (fun (r : ℕ) _ => (r : ZMod q))
  · intro r hr
    have hd := (Finset.mem_filter.mp hr).2
    have hc := (ZMod.natCast_eq_zero_iff (r * (r ^ 2 + r + 1)) q).mpr hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hc
  · intro r hr s hs he
    have hr' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hs' := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hv := congrArg ZMod.val he
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hs'] using hv
  · intro z hz
    refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr z.val_lt, ?_⟩
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    simpa using (Finset.mem_filter.mp hz).2

theorem card_cube_roots (q : ℕ) [Fact q.Prime] :
    ((Finset.univ : Finset (ZMod q)).filter fun z => z ^ 3 = 1).card =
      Nat.gcd (q - 1) 3 := by
  have hq : q.Prime := Fact.out
  let K := (powMonoidHom 3 : (ZMod q)ˣ →* (ZMod q)ˣ).ker
  have hc : Nat.card K = Nat.gcd (q - 1) 3 := by
    change Nat.card (powMonoidHom 3 : (ZMod q)ˣ →* (ZMod q)ˣ).ker = _
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← hc, Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun (z : K) _ => ((z : (ZMod q)ˣ) : ZMod q))
  · intro z hz
    have hp : (z : (ZMod q)ˣ) ^ 3 = 1 := z.property
    have hv := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa using hv
  · intro z hz w hw he
    exact Subtype.ext (Units.ext he)
  · intro z hz
    have hp : z ^ 3 = 1 := (Finset.mem_filter.mp hz).2
    have hn : z ≠ 0 := by
      intro he
      simp [he] at hp
    let u : (ZMod q)ˣ := Units.mk0 z hn
    have hu : u ^ 3 = 1 := by
      apply Units.ext
      simpa [u] using hp
    refine ⟨⟨u, hu⟩, Finset.mem_univ _, ?_⟩
    rfl

theorem vanishingResidues_eq_gcd (q : ℕ) [Fact q.Prime] (hne : q ≠ 3) :
    vanishingResidues q = Nat.gcd (q - 1) 3 := by
  have hq : q.Prime := Fact.out
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp h
    exact hne ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hd)
  let T := (Finset.univ : Finset (ZMod q)).filter fun z => z ^ 3 = 1
  have hT1 : (1 : ZMod q) ∈ T := by simp [T]
  have hT0 : (0 : ZMod q) ∉ T := by simp [T]
  have hs : ((Finset.univ : Finset (ZMod q)).filter fun z => z * (z ^ 2 + z + 1) = 0)
      = insert 0 (T.erase 1) := by
    ext z
    by_cases h0 : z = 0
    · subst z
      simp [T]
    by_cases h1 : z = 1
    · subst z
      norm_num [T, h3]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, h0, false_or, true_and, T]
    constructor
    · intro hp
      refine ⟨h1, ?_⟩
      have hz := (mul_eq_zero.mp hp).resolve_left h0
      linear_combination (z - 1) * hz
    · rintro ⟨_, hz⟩
      have hp : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz
      have hpoly := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h1)
      rw [hpoly, mul_zero]
  rw [vanishingResidues_eq_card q, hs, Finset.card_insert_of_notMem]
  · rw [Finset.card_erase_of_mem hT1]
    have hc : T.card = Nat.gcd (q - 1) 3 := card_cube_roots q
    have hp := Finset.card_pos.mpr ⟨1, hT1⟩
    omega
  · exact fun h => hT0 (Finset.mem_of_mem_erase h)

theorem vanishingResidues_formula (q : ℕ) (hq : q.Prime) :
    vanishingResidues q = if q = 3 then 2 else if q % 3 = 1 then 3 else 1 := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases h3 : q = 3
  · subst q
    decide
  rw [if_neg h3, vanishingResidues_eq_gcd q h3]
  have h0 : q % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    exact h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp hd).symm
  by_cases hm : q % 3 = 1
  · rw [if_pos hm, Nat.gcd_comm, Nat.gcd_rec]
    have h : (q - 1) % 3 = 0 := by omega
    rw [h]
    decide
  · rw [if_neg hm, Nat.gcd_comm, Nat.gcd_rec]
    have h : (q - 1) % 3 = 1 := by omega
    rw [h]
    decide

end A053182Local

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace A053182Elementary

def chi (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

def chiPartial (n : ℕ) : ℝ := if n % 3 = 2 then 1 else 0

theorem chiPartial_bounds (n : ℕ) : 0 ≤ chiPartial n ∧ chiPartial n ≤ 1 := by
  unfold chiPartial
  split <;> norm_num

theorem chi_step (n : ℕ) : chi n = chiPartial (n+1) - chiPartial n := by
  have hn : n % 3 < 3 := Nat.mod_lt n (by decide)
  unfold chi chiPartial
  rw [Nat.add_mod]
  interval_cases n % 3 <;> norm_num

theorem chi_abs (n : ℕ) : |chi n| ≤ 1 := by
  rw [chi_step,abs_le]
  constructor <;> linarith [(chiPartial_bounds n).1,(chiPartial_bounds n).2,
    (chiPartial_bounds (n+1)).1,(chiPartial_bounds (n+1)).2]

theorem chi_mul (a b : ℕ) : chi (a*b) = chi a * chi b := by
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  unfold chi
  rw [Nat.mul_mod]
  interval_cases a % 3 <;> interval_cases b % 3 <;> norm_num

/-- A decreasing nonnegative weight costs at most its first term on any interval. -/
theorem interval_cancel (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hf : ∀ k, a ≤ k → 0 ≤ f k)
    (hm : ∀ k, a ≤ k → f (k+1) ≤ f k) :
    |∑ k ∈ Ico a b, chi k * f k| ≤ f a := by
  have bounds (n : ℕ) (hn : a ≤ n) :
      f n * chiPartial n - f a * chiPartial a ≤ ∑ k ∈ Ico a n, chi k * f k ∧
      (∑ k ∈ Ico a n, chi k * f k) ≤ f n * chiPartial n - f a * chiPartial a + f a - f n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn,chi_step]
      have hp := chiPartial_bounds (n+1)
      have hd := sub_nonneg.mpr (hm n hn)
      constructor <;> nlinarith only [ih.1,ih.2,mul_nonneg hd hp.1,
        mul_nonneg hd (sub_nonneg.mpr hp.2)]
  have hb := bounds b hab
  have hfa := hf a le_rfl
  have hfb := hf b hab
  have hpa := chiPartial_bounds a
  have hpb := chiPartial_bounds b
  apply abs_le.mpr
  constructor <;> nlinarith only [hb.1,hb.2,mul_nonneg hfa hpa.1,
    mul_nonneg hfa (sub_nonneg.mpr hpa.2),mul_nonneg hfb hpb.1,
    mul_nonneg hfb (sub_nonneg.mpr hpb.2)]

def H (n : ℕ) : ℝ := ∑ k ∈ Ioc 0 n, chi k / k

theorem H_tail {m n : ℕ} (hmn : m ≤ n) : |H n - H m| ≤ 1 / ((m:ℝ)+1) := by
  have hI (j : ℕ) : Ioc 0 j = Ico 1 (j+1) := by ext k; simp; omega
  have hi : H n - H m = ∑ k ∈ Ico (m+1) (n+1), chi k * (1 / (k : ℝ)) := by
    unfold H
    simp only [hI, ← sum_Ico_consecutive (fun k : ℕ => chi k / k) (show 1 ≤ m+1 by omega) (show m+1 ≤ n+1 by omega), mul_one_div, add_sub_cancel_left]
  rw [hi]
  have h := interval_cancel (fun k : ℕ => 1/(k:ℝ)) (m+1) (n+1) (by omega)
    (by intros; positivity) (by
      intro k hk
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k by omega))
        (by exact_mod_cast (Nat.le_succ k)))
  simpa using h

theorem H_lower {n : ℕ} (hn : 1 ≤ n) : 1 / 2 ≤ H n := by
  have h := (abs_le.mp (H_tail hn)).1
  have h1 : H 1 = 1 := by norm_num [H, chi]
  rw [h1] at h
  norm_num at h
  linarith



theorem log_weight_antitone (k : ℕ) (hk : 4 ≤ k) :
    Real.log (k+1 : ℕ) / (k+1 : ℕ) ≤ Real.log k / k := by
  apply Real.log_div_self_antitoneOn
  · change Real.exp 1 ≤ (k : ℝ)
    linarith [Real.exp_one_lt_d9, (show (4:ℝ) ≤ k by exact_mod_cast hk)]
  · change Real.exp 1 ≤ ((k+1 : ℕ) : ℝ)
    linarith [Real.exp_one_lt_d9, (show (4:ℝ) ≤ (k+1 : ℕ) by exact_mod_cast (show 4 ≤ k+1 by omega))]
  · exact_mod_cast Nat.le_succ k

theorem log_chi_bounded : ∃ C : ℝ, ∀ n,
    |∑ k ∈ Ioc 0 n, chi k * (Real.log k / k)| ≤ C := by
  let f (k : ℕ) := chi k * (Real.log k / k)
  let C := ∑ k ∈ range 4, |f k|
  refine ⟨C + |Real.log 4|, ?_⟩
  intro n
  have hI : Ioc 0 n = Ico 1 (n+1) := by ext k; simp; omega
  rw [hI]
  change |∑ k ∈ Ico 1 (n+1), f k| ≤ _
  have hsmall (S : Finset ℕ) (hS : S ⊆ range 4) :
      |∑ k ∈ S, f k| ≤ C := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity))
  by_cases hn : n+1 ≤ 4
  · exact (hsmall _ (fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hn))).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · rw [← sum_Ico_consecutive f (by decide : 1 ≤ 4) (show 4 ≤ n+1 by omega)]
    have htail := interval_cancel (fun k : ℕ => Real.log k / k) 4 (n+1) (by omega)
      (by intro k hk; exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) (by positivity))
      (fun k hk => log_weight_antitone k hk)
    exact (abs_add_le _ _).trans (add_le_add (hsmall _ (fun k hk => mem_range.mpr (mem_Ico.mp hk).2))
      (htail.trans (by norm_num; linarith [le_abs_self (Real.log 4), Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])))

theorem log_convolution (N : ℕ) :
    (∑ n ∈ Ioc 0 N, chi n * (Real.log n / n)) =
       ∑ d ∈ Ioc 0 N, (chi d * Λ d / d) * H (N/d) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => chi d * Λ d / d, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun d => chi d / d, by simp⟩
  have eval (n : ℕ) : (f*g) n = chi n * (Real.log n / n) := by
    rw [ArithmeticFunction.mul_apply]
    calc
      _ = ∑ v ∈ n.divisorsAntidiagonal, chi n / n * Λ v.1 := by
        apply sum_congr rfl
        intro v hv
        obtain ⟨a,b⟩ := v
        have hm : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hv).1
        subst n
        change chi a * Λ a / a * (chi b / b) = _
        rw [chi_mul,Nat.cast_mul]
        ring
      _ = _ := by
        rw [← mul_sum, Nat.sum_divisorsAntidiagonal (fun d _ => Λ d), vonMangoldt_sum]
        ring
  calc
    _ = ∑ n ∈ Ioc 0 N, (f*g) n := sum_congr rfl (fun n _ => (eval n).symm)
    _ = _ := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g N

theorem psi_sum (N : ℕ) : ∑ d ∈ Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
  have e : (∑ d ∈ Ioc 0 N, Λ d) = Chebyshev.psi N := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    simp
  rw [e]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

theorem signed_weight_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    |∑ d ∈ Ioc 0 N, chi d * Λ d / d| ≤ C := by
  obtain ⟨c,hc⟩ := log_chi_bounded
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc 1)
  let D := Real.log 4 + 4
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨2*(c+D),by positivity,?_⟩
  intro N hN
  let V (d : ℕ) := chi d * Λ d / d
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have herr (d : ℕ) (hd : d ∈ Ioc 0 N) :
      |V d * (H N - H (N/d))| ≤ Λ d / N := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hdiv := H_tail (Nat.div_le_self N d)
    have hdN : (N:ℝ) ≤ (d:ℝ) * ((N/d:ℕ) + (1:ℝ)) := by
      exact_mod_cast (show N ≤ d * (N/d+1) by
        have hn := Nat.div_add_mod N d
        have hr := Nat.mod_lt N (mem_Ioc.mp hd).1
        rw [Nat.mul_add, Nat.mul_one]
        omega)
    have hsmall : 1 / ((N/d:ℕ) + (1:ℝ)) ≤ (d:ℝ) / N := by
      apply (div_le_div_iff₀ (by positivity) hNr).mpr
      linarith only [hdN]
    have h1 : |V d| ≤ Λ d / d := by
      rw [show V d = chi d * (Λ d / d) by dsimp [V]; ring, abs_mul,
        abs_of_nonneg (div_nonneg vonMangoldt_nonneg hd0.le)]
      simpa using mul_le_mul_of_nonneg_right (chi_abs d) (div_nonneg vonMangoldt_nonneg hd0.le)
    rw [abs_mul]
    calc
      _ ≤ (Λ d / d) * ((d:ℝ)/N) :=
        mul_le_mul h1 (hdiv.trans hsmall) (abs_nonneg _) (div_nonneg vonMangoldt_nonneg hd0.le)
      _ = _ := by field_simp
  have eh : |(∑ d ∈ Ioc 0 N, V d) * H N - (∑ n ∈ Ioc 0 N, chi n * (Real.log n/n))| ≤ D := by
    rw [log_convolution, sum_mul, ← sum_sub_distrib]
    change |∑ d ∈ Ioc 0 N, (V d * H N - V d * H (N/d))| ≤ D
    simp_rw [← mul_sub]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum herr).trans
    rw [← sum_div, div_le_iff₀ hNr]
    exact psi_sum N
  have eb := abs_add_le ((∑ d ∈ Ioc 0 N, V d) * H N - (∑ n ∈ Ioc 0 N, chi n * (Real.log n/n)))
    (∑ n ∈ Ioc 0 N, chi n * (Real.log n/n))
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (by linarith [H_lower hN] : 0 ≤ H N)] at eb
  change |∑ d ∈ Ioc 0 N, V d| ≤ _
  nlinarith only [eb,eh,hc N,mul_nonneg (abs_nonneg (∑ d ∈ Ioc 0 N, V d)) (sub_nonneg.mpr (H_lower hN))]

def primeTerm (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

def remainderTerm (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n

theorem rem_nonneg (n : ℕ) : 0 ≤ remainderTerm n := by
  unfold remainderTerm
  split_ifs <;> positivity

theorem rem_sum : Summable remainderTerm := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  apply h.congr
  intro n
  have hz : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [remainderTerm, ArithmeticFunction.vonMangoldt.residueClass, hz]

theorem mangoldt_div_eq (n : ℕ) : Λ n / n = primeTerm n + remainderTerm n := by
  by_cases h : n.Prime
  · simp [primeTerm,remainderTerm,h,vonMangoldt_apply_prime h]
  · simp [primeTerm,remainderTerm,h]

theorem primeTerm_nonneg (n : ℕ) : 0 ≤ primeTerm n := by
  unfold primeTerm
  split_ifs with h
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_lt.le)) (by positivity)
  · rfl

theorem signed_prime_weight_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    |∑ n ∈ Ioc 0 N, chi n * primeTerm n| ≤ C := by
  obtain ⟨D, hD, hs⟩ := signed_weight_bounded
  let R := ∑' n, remainderTerm n
  have hR : 0 ≤ R := tsum_nonneg rem_nonneg
  refine ⟨D + R, add_nonneg hD hR, ?_⟩
  intro N
  by_cases hN : 1 ≤ N
  · have rem_le : (∑ n ∈ Ioc 0 N, remainderTerm n) ≤ R :=
      rem_sum.sum_le_tsum _ (fun n _ => rem_nonneg n)
    have hB' : |∑ n ∈ Ioc 0 N, chi n * remainderTerm n| ≤ R := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ rem_le
      apply sum_le_sum
      intro n _
      rw [abs_mul, abs_of_nonneg (rem_nonneg n)]
      simpa using mul_le_mul_of_nonneg_right (chi_abs n) (rem_nonneg n)
    have hv := hs N hN
    simp_rw [mul_div_assoc, mangoldt_div_eq, mul_add, sum_add_distrib] at hv
    have h := abs_le.mp hv
    have h' := abs_le.mp hB'
    apply abs_le.mpr
    constructor <;> linarith only [h.1, h.2, h'.1, h'.2]
  · have hN0 : N = 0 := by omega
    simp [hN0, add_nonneg hD hR]

theorem signed_prime_weight_range_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    |∑ n ∈ range N, chi n * primeTerm n| ≤ C := by
  obtain ⟨C, hC, hb⟩ := signed_prime_weight_bounded
  refine ⟨C, hC, ?_⟩
  intro N
  cases N with
  | zero => simpa using hC
  | succ N =>
    have hset : range (N + 1) = insert 0 (Ioc 0 N) := by
      ext n
      simp
    rw [hset, sum_insert (by simp)]
    have hzero : chi 0 * primeTerm 0 = 0 := by simp [primeTerm]
    rw [hzero, zero_add]
    exact hb N

end A053182Elementary
end

noncomputable section
open Finset Filter
open scoped Topology

namespace A053182Analysis

theorem prime_reciprocal_converges (chi : ℕ → ℝ)
    (hb : ∃ C : ℝ, ∀ N : ℕ,
      |∑ n ∈ range N, if n.Prime then chi n * (Real.log n / n) else 0| ≤ C) :
    ∃ b : ℝ, Tendsto
      (fun N : ℕ => ∑ n ∈ range N, if n.Prime then chi n / n else 0)
      atTop (𝓝 b) := by
  obtain ⟨C, hC⟩ := hb
  let z (n : ℕ) : ℝ := if n.Prime then chi n * (Real.log n / n) else 0
  let f (n : ℕ) : ℝ := 1 / Real.log (n + 2 : ℕ)
  have hlog (n : ℕ) : 0 < Real.log (n + 2 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n + 2 by omega))
  have hf : Antitone f := by
    intro m n hmn
    exact one_div_le_one_div_of_le (hlog m)
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2))
  have hf0 : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have hz (n : ℕ) : ‖∑ i ∈ range n, z (i + 2)‖ ≤ C := by
    have he : (∑ i ∈ range (n + 2), z i) = ∑ i ∈ range n, z (i + 2) := by
      rw [show n + 2 = 2 + n by omega, sum_range_add]
      have hzero : ∑ i ∈ range 2, z i = 0 := by norm_num [z, sum_range_succ]
      rw [hzero, zero_add]
      exact sum_congr rfl (fun i _ => by rw [Nat.add_comm 2 i])
    rw [Real.norm_eq_abs, ← he]
    exact hC (n + 2)
  have hc := hf.cauchySeq_series_mul_of_tendsto_zero_of_bounded hf0 hz
  have he (n : ℕ) : f n * z (n + 2) =
      if (n + 2).Prime then chi (n + 2) / (n + 2 : ℕ) else 0 := by
    by_cases hp : (n + 2).Prime
    · simp only [f, z, hp, if_true]
      field_simp [(hlog n).ne']
      apply (div_eq_iff (hlog n).ne').mpr
      ring
    · simp [f, z, hp]
  simp only [smul_eq_mul, he] at hc
  apply cauchySeq_tendsto_of_complete
  rw [← cauchySeq_shift 2]
  convert hc using 1
  ext n
  rw [show n + 2 = 2 + n by omega, sum_range_add]
  have hzero : (∑ i ∈ range 2, if i.Prime then chi i / i else 0) = 0 := by
    norm_num [sum_range_succ]
  rw [hzero, zero_add]
  exact sum_congr rfl (fun i _ => by rw [Nat.add_comm 2 i])

theorem log_remainder_bound {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have ha : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le ha 1
  norm_num only [sum_range_one, Nat.cast_one, zero_add, pow_one, div_one,
    abs_of_nonneg hx0, Nat.add_one] at h
  have hden : 0 < 1 - x := by linarith
  have hb : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  simpa only [add_comm] using h.trans hb

theorem euler_factor_log_bound {q c : ℝ} (hq : 7 ≤ q) (hc : |c| ≤ 1) :
    |Real.log ((1 - (2 + c) / q) / (1 - 1 / q) ^ 2) + c / q| ≤
      22 / q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hcl : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc
  let a : ℝ := (2 + c) / q
  let b : ℝ := 1 / q
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hq0.le
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have ha : a ≤ 1 / 2 := by
    apply (div_le_iff₀ hq0).mpr
    linarith
  have hb : b ≤ 1 / 2 := by
    apply (div_le_iff₀ hq0).mpr
    linarith
  have hap : 0 < 1 - a := by linarith
  have hbp : 0 < 1 - b := by linarith
  have he : Real.log ((1 - (2 + c) / q) / (1 - 1 / q) ^ 2) + c / q =
      (Real.log (1 - a) + a) - 2 * (Real.log (1 - b) + b) := by
    change Real.log ((1 - a) / (1 - b) ^ 2) + c / q = _
    rw [Real.log_div hap.ne' (pow_ne_zero 2 hbp.ne'), Real.log_pow]
    dsimp [a, b]
    ring
  rw [he]
  have hsmall : a ≤ 3 / q := div_le_div_of_nonneg_right (by linarith) hq0.le
  have ha2 : a ^ 2 ≤ 9 / q ^ 2 := by
    calc
      a ^ 2 ≤ (3 / q) ^ 2 := pow_le_pow_left₀ ha0 hsmall 2
      _ = 9 / q ^ 2 := by ring
  have hb2 : b ^ 2 = 1 / q ^ 2 := by dsimp [b]; ring
  calc
    _ ≤ |Real.log (1 - a) + a| + |2 * (Real.log (1 - b) + b)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (Real.log (1 - a) + a) 0 (2 * (Real.log (1 - b) + b))
    _ = |Real.log (1 - a) + a| + 2 * |Real.log (1 - b) + b| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * a ^ 2 + 2 * (2 * b ^ 2) := by
      gcongr
      · exact log_remainder_bound ha0 ha
      · exact log_remainder_bound hb0 hb
    _ ≤ 2 * (9 / q ^ 2) + 2 * (2 * (1 / q ^ 2)) := by rw [hb2]; gcongr
    _ = 22 / q ^ 2 := by ring

theorem positive_euler_product (chi g : ℕ → ℝ)
    (hg : ∀ p : ℕ, p.Prime → 0 < g p)
    (hb : ∃ C : ℝ, ∀ N : ℕ,
      |∑ n ∈ range N, if n.Prime then chi n * (Real.log n / n) else 0| ≤ C)
    (he : ∀ p : ℕ, p.Prime → 7 ≤ p →
      |Real.log (g p) + chi p / p| ≤ 22 / (p : ℝ) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, g p) atTop (𝓝 C) := by
  let r (n : ℕ) : ℝ := if n.Prime then Real.log (g n) + chi n / n else 0
  have hr : Summable r := by
    have hs : Summable (fun n : ℕ => 22 / (n : ℝ) ^ 2) := by
      simpa only [mul_one_div] using
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (22 : ℝ)
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 7] with n hn
    rw [Real.norm_eq_abs]
    by_cases hp : n.Prime
    · simpa only [r, hp, if_true] using he n hp hn
    · simp only [r, hp, if_false, abs_zero]
      positivity
  obtain ⟨b, hb'⟩ := prime_reciprocal_converges chi hb
  have hl : Tendsto
      (fun N : ℕ => ∑ n ∈ range N, if n.Prime then Real.log (g n) else 0)
      atTop (𝓝 ((∑' n, r n) - b)) := by
    have h := hr.hasSum.tendsto_sum_nat.sub hb'
    convert h using 1
    ext N
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hp : n.Prime <;> simp [r, hp]
  refine ⟨Real.exp ((∑' n, r n) - b), Real.exp_pos _, ?_⟩
  have h := Real.continuous_exp.continuousAt.tendsto.comp hl
  convert h using 1
  ext N
  dsimp only [Function.comp_apply]
  rw [Real.exp_sum, Nat.primesBelow_eq_filter_range, prod_filter]
  apply prod_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [hp, Real.exp_log (hg p hp)]
  · simp [hp]

end A053182Analysis

end

noncomputable section
open Finset Filter
open scoped Topology

namespace A053182Local

open OMA.S_oeis_a053182 A053182Elementary

def localFactor (p : ℕ) : ℝ :=
  (1 - (vanishingResidues p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ 2

theorem localFactor_pos (p : ℕ) (hp : p.Prime) : 0 < localFactor p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hv : (vanishingResidues p : ℝ) < p := by
    exact_mod_cast vanishingResidues_lt p hp
  have hn : 0 < 1 - (vanishingResidues p : ℝ) / p :=
    sub_pos.mpr ((div_lt_one hp0).mpr hv)
  have hd : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
  exact div_pos hn (pow_pos hd 2)

theorem localFactor_log_bound (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    |Real.log (localFactor p) + chi p / p| ≤ 22 / (p : ℝ) ^ 2 := by
  have h3 : p ≠ 3 := by omega
  have h0 : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd).symm
  have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hv : (vanishingResidues p : ℝ) = 2 + chi p := by
    rw [vanishingResidues_formula p hp]
    rcases hr with h | h <;> norm_num [h3, h, chi]
  unfold localFactor
  rw [hv]
  exact A053182Analysis.euler_factor_log_bound (by exact_mod_cast hp7) (chi_abs p)

end A053182Local
end

theorem OMA.solution : OMA.R_oeis_a053182_R1.H1 := by
  have hb : ∃ C : ℝ, ∀ N : ℕ,
      |∑ n ∈ Finset.range N,
        if n.Prime then A053182Elementary.chi n * (Real.log n / n) else 0| ≤ C := by
    obtain ⟨C, _, hC⟩ := A053182Elementary.signed_prime_weight_range_bounded
    refine ⟨C, ?_⟩
    intro N
    simpa only [A053182Elementary.primeTerm, mul_ite, mul_zero] using hC N
  change ∃ C : ℝ, 0 < C ∧ Filter.Tendsto
    (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, A053182Local.localFactor p)
    Filter.atTop (nhds C)
  exact A053182Analysis.positive_euler_product A053182Elementary.chi
    A053182Local.localFactor A053182Local.localFactor_pos hb
    A053182Local.localFactor_log_bound
