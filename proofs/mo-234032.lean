import OMAStatements.S_mo_234032

/-!
# Selecting distinct columns with a strict majority in every row
Source: https://mathoverflow.net/questions/234032
Lean proof: @mariebks, with credit to @koganei for the circulant witness and
the counting argument. The MathOverflow answer gives the fixed-margin sampling bound.
The upper bound here uses a deterministic selection with decreasing total row weight.
-/

open Finset
open scoped BigOperators

namespace ColumnMajority

private noncomputable def factor (h : ℝ) (bit : Bool) : ℝ :=
  if bit = true then (1+h)⁻¹ else 1+h

private noncomputable def weight {ι κ : Type*} (h : ℝ) (A : ι → κ → Bool)
    (S : Finset κ) (i : ι) : ℝ := ∏ j ∈ S, factor h (A i j)

private lemma factor_pos {h : ℝ} (hh : 0 < h) (b : Bool) : 0 < factor h b := by
  cases b <;> simp [factor] <;> positivity

private lemma weight_nonneg {ι κ : Type*} {h : ℝ} (hh : 0 < h)
    (A : ι → κ → Bool) (S : Finset κ) (i : ι) : 0 ≤ weight h A S i := by
  exact Finset.prod_nonneg fun j _ => (factor_pos hh (A i j)).le

private lemma mean_factor {h u v : ℝ} (hh : 0 < h) (hu : 0 ≤ u)
    (hv : (1/2+h)*u ≤ v) :
    v*(1+h)⁻¹+(u-v)*(1+h) ≤ u*(1-h^2) := by
  have hq : 0 < 1+h := by linarith
  apply (mul_le_mul_iff_of_pos_right hq).mp
  rw [add_mul, mul_assoc v, inv_mul_cancel₀ hq.ne',mul_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 2*h+h^2 by positivity),
    mul_nonneg hu (sq_nonneg h)]

private lemma remaining {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset κ) (row : κ → Bool) {h : ℝ} (hh : 0 < h)
    (hs : (S.card : ℝ) ≤ h * Fintype.card κ)
    (hd : (1/2+2*h) * Fintype.card κ < ((univ.filter fun j => row j = true).card : ℝ)) :
    (1/2+h) * (Sᶜ.card : ℝ) ≤ ((Sᶜ.filter fun j => row j = true).card : ℝ) := by
  classical
  let G := univ.filter fun j => row j = true
  have he : G \ S = Sᶜ.filter (fun j => row j = true) := by ext j; simp [G, and_comm]
  have hcut := Finset.card_sdiff_add_card_inter G S
  rw [he] at hcut
  have hrem : (G ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  have heq : G.card ≤ (Sᶜ.filter fun j => row j = true).card + S.card := by omega
  have hcard : (Sᶜ.card : ℝ) ≤ Fintype.card κ := by exact_mod_cast Finset.card_le_univ Sᶜ
  have hge : (1/2+h) * (Sᶜ.card : ℝ) ≤ (1/2+h)*Fintype.card κ :=
    mul_le_mul_of_nonneg_left hcard (by positivity)
  change (1/2+2*h)*(Fintype.card κ : ℝ) < (G.card : ℝ) at hd
  have hex : (G.card : ℝ) ≤ ((Sᶜ.filter fun j => row j = true).card : ℝ) + S.card := by exact_mod_cast heq
  linarith

private lemma row_sum {κ : Type*} (T : Finset κ) (row : κ → Bool) {h : ℝ}
    (hh : 0 < h) (hv : (1/2+h)*(T.card : ℝ) ≤ ((T.filter fun j => row j = true).card : ℝ)) :
    ∑ j ∈ T, factor h (row j) ≤ (T.card : ℝ)*(1-h^2) := by
  classical
  have hc := T.card_filter_add_card_filter_not (fun j => row j = true)
  have hc' : ((T.filter fun j => ¬ row j = true).card : ℝ) =
      T.card - ((T.filter fun j => row j = true).card : ℝ) := by
    have hcast : ((T.filter fun j => row j = true).card : ℝ) +
      ((T.filter fun j => ¬ row j = true).card : ℝ) = T.card := by exact_mod_cast hc
    linarith
  simp only [factor, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hc']
  exact mean_factor hh (Nat.cast_nonneg T.card) hv

private lemma weight_lt_implies_majority {ι κ : Type*} {h : ℝ} (hh : 0 < h)
    (A : ι → κ → Bool) (S : Finset κ) (i : ι) (hlt : weight h A S i < 1) :
    S.card < 2*(S.filter (fun j => A i j = true)).card := by
  classical
  by_contra! hbad
  have hc := S.card_filter_add_card_filter_not (fun j => A i j = true)
  have hcomp : (S.filter (fun j => A i j = true)).card ≤
      (S.filter (fun j => ¬ A i j = true)).card := by omega
  have hq : 1 ≤ 1+h := by linarith
  have hscale := pow_le_pow_right₀ hq hcomp
  simp only [weight, factor, Finset.prod_ite, Finset.prod_const, inv_pow] at hlt
  have hpos : 0 < (1+h) ^ (S.filter fun j => A i j = true).card := by positivity
  have hone : 1 ≤ ((1+h) ^ (S.filter fun j => A i j = true).card)⁻¹ *
      (1+h) ^ (S.filter fun j => ¬ A i j = true).card := by
    rw [← div_eq_inv_mul, le_div_iff₀ hpos, one_mul]
    exact hscale
  exact (not_lt_of_ge hone) hlt

private lemma select_step {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → κ → Bool) (S : Finset κ) {h : ℝ} (hh : 0 < h)
    (hs : (S.card : ℝ) ≤ h*Fintype.card κ) (hne : Sᶜ.Nonempty)
    (hd : ∀ i, (1/2+2*h)*Fintype.card κ < ((univ.filter fun j => A i j = true).card : ℝ)) :
    ∃ j ∉ S, (∑ i, weight h A (insert j S) i) ≤ (∑ i, weight h A S i)*(1-h^2) := by
  classical
  let T := Sᶜ
  have havg : (∑ j ∈ T, ∑ i, weight h A S i * factor h (A i j)) ≤
      ∑ _j ∈ T, (∑ i, weight h A S i)*(1-h^2) := calc
    _ = ∑ i, weight h A S i * (∑ j ∈ T, factor h (A i j)) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, weight h A S i * ((T.card : ℝ)*(1-h^2)) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (row_sum T (A i) hh (remaining S (A i) hh hs (hd i))) (weight_nonneg hh A S i)
    _ = _ := by rw [← Finset.sum_mul]; simp only [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨j, hj, hj'⟩ := Finset.exists_le_of_sum_le hne havg
  have hjs : j ∉ S := Finset.mem_compl.mp hj
  refine ⟨j, hjs, ?_⟩
  simpa only [weight, Finset.prod_insert hjs, mul_comm (factor h _)] using hj'

private lemma finite_greedy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → κ → Bool) {h : ℝ} (hh : 0 < h) (h1 : h < 1)
    (hd : ∀ i, (1/2+2*h)*Fintype.card κ < ((univ.filter fun j => A i j = true).card : ℝ))
    {L : ℕ} (hL : (L : ℝ) ≤ h*Fintype.card κ) (hD : 0 < Fintype.card κ) :
    ∃ S : Finset κ, S.card = L ∧ (∑ i, weight h A S i) ≤ (Fintype.card ι : ℝ)*(1-h^2)^L := by
  classical
  induction L with
  | zero => exact ⟨∅, by simp, by simp [weight]⟩
  | succ t ih =>
    have ht : (t : ℝ) < h*Fintype.card κ := by push_cast at hL; linarith
    obtain ⟨S,hS,hpot⟩ := ih ht.le
    have hsl : (S.card : ℝ) < Fintype.card κ := by
      rw [hS]; exact ht.trans (by simpa using mul_lt_mul_of_pos_right h1 (show (0:ℝ)<Fintype.card κ by exact_mod_cast hD))
    have hne : Sᶜ.Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_compl]; exact Nat.sub_pos_of_lt (by exact_mod_cast hsl)
    obtain ⟨j,hj,hstep⟩ := select_step A S hh (by simpa [hS] using ht.le) hne hd
    have hfac : 0 ≤ 1-h^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (show 0 ≤ 1+h by linarith)]
    refine ⟨insert j S, by simp [hj,hS], hstep.trans ?_⟩
    simpa only [pow_succ,mul_assoc] using mul_le_mul_of_nonneg_right hpot hfac

/-- A dimension-free finite selection bound, with pairwise distinct columns. -/
theorem select_majorities {κ : Type*} [Fintype κ] [DecidableEq κ] (n m : ℕ) (hm : 2 ≤ m)
    (hD : 0 < Fintype.card κ) (A : Fin (2^n) → κ → Bool)
    (hd : ∀ i, (1/2+2/(m:ℝ))*(Fintype.card κ) <
      ((univ.filter fun j => A i j = true).card : ℝ)) :
    ∃ S : Finset κ, S.card ≤ (n+1)*m^3 ∧ ∀ i, S.card < 2*(S.filter (fun j => A i j = true)).card := by
  classical
  let h : ℝ := 1/m
  let L : ℕ := (n+1)*m^2
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh : 0 < h := by dsimp [h]; positivity
  have h1 : h < 1 := by dsimp [h]; rw [div_lt_iff₀ hmpos]; simp; exact_mod_cast (show 1 < m by omega)
  have hd' : ∀ i, (1/2+2*h)*(Fintype.card κ) <
      ((univ.filter fun j => A i j = true).card : ℝ) := by
    intro i; simpa [h,div_eq_mul_inv] using hd i
  by_cases small : (L:ℝ) ≤ h*Fintype.card κ
  · obtain ⟨S,hS,hs⟩ := finite_greedy A hh h1 hd' small hD
    have hN : 0 ≤ 1-h^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (show 0 ≤ 1+h by linarith)]
    have hexp : 1-h^2 ≤ Real.exp (-h^2) := by linarith [Real.add_one_le_exp (-h^2)]
    have hscale : (L:ℝ)*h^2 = (n:ℝ)+1 := by
      dsimp [L,h]; push_cast; field_simp
    have hle : (2:ℝ)^n*(1-h^2)^L < 1 := calc
      _ ≤ (Real.exp 1)^n*(Real.exp (-h^2))^L := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) n)
        (pow_le_pow_left₀ hN hexp L) (pow_nonneg hN L) (by positivity)
      _ = Real.exp ((n:ℝ) - (L:ℝ)*h^2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ < 1 := by rw [hscale, Real.exp_lt_one_iff]; linarith
    refine ⟨S, ?_, fun i => weight_lt_implies_majority hh A S i ?_⟩
    · rw [hS]; exact Nat.mul_le_mul_left (n+1) (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 2 ≤ 3))
    · have hsingle := Finset.single_le_sum (s := univ) (f := weight h A S)
          (fun j _ => weight_nonneg hh A S j) (mem_univ i)
      simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hs
      exact hsingle.trans_lt (hs.trans_lt hle)
  · refine ⟨univ, ?_, ?_⟩
    · have hc : (Fintype.card κ : ℝ) < L*m := by
        have hh' : (Fintype.card κ : ℝ) / m < L := by
          simpa [h,div_eq_mul_inv,mul_comm] using lt_of_not_ge small
        exact (div_lt_iff₀ hmpos).mp hh'
      rw [Finset.card_univ]
      have : Fintype.card κ ≤ L*m := by exact_mod_cast hc.le
      simpa [L,pow_succ, Nat.mul_assoc] using this
    · intro i
      have hpos : 0 ≤ 2*h*(Fintype.card κ : ℝ) := by positivity
      have hb := hd' i
      rw [Finset.card_univ]
      exact_mod_cast (show (Fintype.card κ : ℝ) < 2*((univ.filter fun j => A i j = true).card : ℝ) by linarith)

end ColumnMajority

open Finset
open scoped BigOperators

namespace ColumnMajority

def achieves (n b : ℕ) (β : ℝ) (k : ℕ) : Prop :=
  ∀ A : Fin (2 ^ n) → Fin (2 ^ b) → Bool,
    (∀ i, β * (2 ^ b : ℕ) < ((univ.filter fun j => A i j = true).card : ℝ)) →
    ∃ S : Finset (Fin (2^b)), S.card ≤ k ∧ ∀ i, S.card < 2*(S.filter (fun j => A i j = true)).card

noncomputable def minCols (n b : ℕ) (β : ℝ) : ℕ := sInf {k | achieves n b β k}

lemma min_achieves {n b : ℕ} {β : ℝ} (hβ : 1/2 ≤ β) : achieves n b β (minCols n b β) := by
  apply Nat.sInf_mem (s := {k | achieves n b β k})
  refine ⟨2^b, ?_⟩
  intro A hd
  refine ⟨univ, by simp, ?_⟩
  intro i
  have hi := hd i
  have hmul := mul_le_mul_of_nonneg_right hβ (show 0 ≤ ((2^b : ℕ):ℝ) by positivity)
  rw [Finset.card_univ, Fintype.card_fin]
  exact_mod_cast (show ((2^b : ℕ):ℝ) < 2*((univ.filter fun j => A i j = true).card : ℝ) by linarith)

/-- The double counting argument from @koganei's desk note, allowing repeated column types. -/
private theorem balanced_bound {ι κ : Type*} [Fintype ι] (S : Finset κ)
    (A : ι → κ → ℕ) (r d : ℕ) (hr : Fintype.card ι = 2*r)
    (hc : ∀ j ∈ S, ∑ i, A i j = r+d)
    (hm : ∀ i, S.card < 2 * ∑ j ∈ S, A i j) : r ≤ S.card*d := by
  have h : Fintype.card ι * (S.card+1) ≤ 2*(S.card*(r+d)) := calc
    _ = ∑ _i : ι, (S.card+1) := by simp
    _ ≤ ∑ i, (2*∑ j ∈ S, A i j) := Finset.sum_le_sum (fun i _ => hm i)
    _ = 2*(∑ j ∈ S, ∑ i, A i j) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by simp [Finset.sum_congr rfl hc]
  rw [hr] at h
  nlinarith only [h]

lemma regular_lower (n b : ℕ) (hn : 3 ≤ n) (hb : n ≤ b) :
    2^n ≤ 4*minCols n b (1/2 + 1/(2:ℝ)^n) := by
  classical
  let R := 2^n
  let r := 2^(n-1)
  let M := 2^(b-n)
  have hR : R = 2*r := by
    have e : n = n-1+1 := by omega
    calc R = 2^(n-1+1) := congrArg ((2:ℕ)^·) e
         _ = 2*r := pow_succ' 2 (n-1)
  have hM : 2^b = R*M := by dsimp [R,M]; rw [← pow_add]; congr 1; omega
  have hpR : 0 < R := by dsimp [R]; positivity
  have hpM : 0 < M := by dsimp [M]; positivity
  let : NeZero R := ⟨hpR.ne'⟩
  have hr2 : 2 ≤ r := by
    calc 2 = 2^1 := by decide
         _ ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : r+2 ≤ (univ : Finset (ZMod R)).card := by
    rw [card_univ, ZMod.card]; omega
  obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq hsize
  let w : ZMod R → ℕ := fun x => if x ∈ B then 1 else 0
  have hw : ∑ x, w x = r+2 := by simpa [w] using hB
  let ei : Fin (2^n) ≃ ZMod R := Fintype.equivOfCardEq (by simp [ZMod.card, R])
  let ej : Fin (2^b) ≃ ZMod R × Fin M := Fintype.equivOfCardEq (by simpa [Fintype.card_prod,ZMod.card] using hM)
  let A : Fin (2^n) → Fin (2^b) → Bool := fun i j => decide ((ej j).1-ei i ∈ B)
  have rowSum (i : Fin (2^n)) : (univ.filter fun j => A i j = true).card = (r+2)*M := calc
    _ = ∑ j, w ((ej j).1-ei i) := by simp [A,w]
    _ = ∑ p : ZMod R × Fin M, w (p.1-ei i) := ej.sum_comp (fun p => w (p.1-ei i))
    _ = _ := by
      rw [Fintype.sum_prod_type]; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hs : ∑ x : ZMod R, w (x-ei i) = r+2 := ((Equiv.subRight (ei i)).sum_comp w).trans hw
      rw [← Finset.mul_sum, hs]; exact Nat.mul_comm _ _
  have colSum (j : Fin (2^b)) : ∑ i, w ((ej j).1-ei i) = r+2 := calc
    _ = ∑ x : ZMod R, w ((ej j).1-x) := ei.sum_comp (fun x => w ((ej j).1-x))
    _ = _ := ((Equiv.subLeft (ej j).1).sum_comp w).trans hw
  obtain ⟨S, hS, hm⟩ := min_achieves (n := n) (b := b) (β := 1/2+1/(2:ℝ)^n) (by linarith [show (0:ℝ) ≤ 1/(2:ℝ)^n by positivity]) A (by
    intro i
    rw [rowSum,hM]
    have hcast : (2:ℝ)^n = R := by simp [R]
    have hrR : (R:ℝ) = 2*r := by exact_mod_cast hR
    have hnR : (R:ℝ) ≠ 0 := by positivity
    have hMR : (0:ℝ) < M := by exact_mod_cast hpM
    rw [hcast]; push_cast; field_simp [hnR]; nlinarith [mul_pos hMR (show (0:ℝ)<R by positivity)])
  have hc := balanced_bound S (fun i j => w ((ej j).1-ei i)) r 2 (by simpa using hR)
    (fun j _ => colSum j) (fun i => by simpa [A,w,Finset.sum_ite] using hm i)
  change R ≤ _
  omega

end ColumnMajority

open Finset Filter
open OMA.S_mo_234032

namespace ColumnMajority

private theorem worst_eq (n : ℕ) (α β : ℝ) :
    worst n α β = minCols n ⌊(n:ℝ)^α⌋₊ β := rfl

private theorem upper (n m : ℕ) (hm : 2 ≤ m) (α : ℝ) :
    worst n α (1/2+2/(m:ℝ)) ≤ (n+1)*m^3 := by
  rw [worst_eq]
  apply Nat.sInf_le
  intro A hA
  apply select_majorities n m hm (by simp) A
  simpa using hA

private theorem fixed_bound (α : ℝ) : boundedByPower (fun n => worst n α (3/4)) 1 := by
  refine ⟨1024, by norm_num, 1, ?_⟩
  intro n hn
  have h := upper n 8 (by decide) α
  norm_num at h
  rw [Real.rpow_one]
  have hcast : (worst n α (3/4) : ℝ) ≤ ((n:ℝ)+1)*512 := by exact_mod_cast h
  have hpos : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem slow_bound (α : ℝ) : boundedByPower (variableWorst α id) 4 := by
  refine ⟨16, by norm_num, 1, ?_⟩
  intro n hn
  have h := upper n (2*n) (by omega) α
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hi : 2/((2*n : ℕ):ℝ) = 1/(n:ℝ) := by push_cast; field_simp
  rw [hi] at h
  change (worst n α (1/2+1/(n:ℝ)) : ℝ) ≤ 16*(n:ℝ)^(4:ℝ)
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hc : (worst n α (1/2+1/(n:ℝ)):ℝ) ≤ ((n:ℝ)+1)*(2*n)^3 := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg hpos.le 3)]

private lemma nat_le_rpow (ζ : ℝ) (hζ : 1 ≤ ζ) (n : ℕ) : (n:ℝ) ≤ (n:ℝ)^ζ := by
  rcases n with _ | n
  · simp [Real.zero_rpow (by linarith : ζ ≠ 0)]
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ (n+1:ℕ) by exact_mod_cast (show 1 ≤ n+1 by omega)) hζ

private noncomputable def fast (x : ℝ) := (2:ℝ)^x

private lemma fast_ok (ζ : ℝ) (hζ : 1 ≤ ζ) : admissible fast ζ := by
  refine ⟨fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h,
    fun n => Real.rpow_le_rpow_of_exponent_le (by norm_num) (nat_le_rpow ζ hζ n), 1, ?_⟩
  intro n hn
  change (2:ℝ) ≤ 2^(n:ℝ)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (1:ℝ) ≤ n by exact_mod_cast hn)

private lemma slow_ok (ζ : ℝ) (hζ : 1 ≤ ζ) : admissible id ζ := by
  refine ⟨monotone_id, fun n => ?_, 2, fun n hn => by change (2:ℝ) ≤ n; exact_mod_cast hn⟩
  have h : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))
  exact h.trans (by simpa only [fast, Real.rpow_natCast] using (fast_ok ζ hζ).2.1 n)

private theorem fast_not_poly (α p : ℝ) (hα : 1 ≤ α) : ¬ boundedByPower (variableWorst α fast) p := by
  rintro ⟨K,hK,N,hB⟩
  have hg := (tendsto_exp_mul_div_rpow_atTop p (Real.log 2) (Real.log_pos (by norm_num))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n, hn, hnN, hn3⟩ := ((hg.eventually_gt_atTop (4*K)).and
      ((eventually_ge_atTop N).and (eventually_ge_atTop 3))).exists
  have hpow : Real.exp (Real.log 2 * (n:ℝ)) = (2:ℝ)^n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  change 4*K < Real.exp (Real.log 2 * (n:ℝ))/(n:ℝ)^p at hn
  rw [hpow, lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) p)] at hn
  have hl := regular_lower n ⌊(n:ℝ)^α⌋₊ hn3 (Nat.le_floor (nat_le_rpow α hα n))
  have hb := hB n hnN
  simp only [variableWorst, fast, Real.rpow_natCast, worst_eq] at hb
  have hc : (2:ℝ)^n ≤ 4*(minCols n ⌊(n:ℝ)^α⌋₊ (1/2+1/(2:ℝ)^n):ℝ) := by exact_mod_cast hl
  linarith

theorem full : type_of% @OMA.S_mo_234032.main := by
  constructor
  · intro α hα
    refine ⟨1/α, by positivity, ?_⟩
    rw [show α*(1/α)=1 by field_simp]; exact fixed_bound α
  · intro α ζ hζ hζα
    have hα := hζ.trans hζα
    have hetero : ¬ ∀ g, admissible g ζ → ∃ γ : ℝ, 0 ≤ γ ∧ boundedByPower (variableWorst α g) (α*γ) := by
      intro H
      obtain ⟨γ,_,hg⟩ := H fast (fast_ok ζ hζ)
      exact fast_not_poly α _ hα hg
    refine ⟨?_, hetero, ?_⟩
    · rintro ⟨γ,hγ,hu⟩; exact hetero (fun g hg => ⟨γ,hγ,hu g hg⟩)
    · intro H
      obtain ⟨K,hK,N,hN⟩ := slow_bound α
      have hα0 : 0 < α := by linarith
      have hdom := H id (slow_ok ζ hζ) tendsto_id (4/α) (by positivity)
      rw [show α*(4/α)=4 by field_simp] at hdom
      obtain ⟨M,hM⟩ := hdom K hK
      exact (not_lt_of_ge (hN (max N M) (le_max_left ..))) (hM (max N M) (le_max_right ..))

end ColumnMajority

theorem OMA.solution : type_of% @OMA.S_mo_234032.main := ColumnMajority.full
