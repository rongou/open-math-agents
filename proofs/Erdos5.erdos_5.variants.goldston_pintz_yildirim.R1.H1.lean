import OMAReductions.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1
import Mathlib

/-!
# Proof of `Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.H1`

Unweighted Selberg/GPY divisor-sieve second moment asymptotic averaged over `k`-tuples in `{1, ..., h}`.
Reduction step `H1` of `reductions/Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.lean` (credit: `@dk8827`).

The `OAI.LargePrimeGaps` singular-series, box-mean, and local/global Euler-product infrastructure below is
adapted from OpenAI, `openai/math` commit `3344da59991ed94f9ba711217b29c1d760badfa6` (Apache-2.0).
-/

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def qax (H : Finset ℤ) (p : ℕ) : ℕ :=
  (H.image fun a => a % (p:ℤ)).card
noncomputable def qR (H : Finset ℤ) (p : ℕ) : ℝ :=
  (1 - (qax H p : ℝ)/(p:ℝ)) / (1 - 1/(p:ℝ))^H.card
noncomputable def qay (H : Finset ℤ) : ℝ :=
  ∏' p : Nat.Primes, qR H p
noncomputable def qdz (H : Finset ℤ) (y : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE y, qR H p
theorem qgV (H : Finset ℤ) (p : ℕ) : qax H p ≤ H.card :=
  Finset.card_image_le
theorem qkD (s : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (1-u)^s - (1-(s:ℝ)*u) ∧
    (1-u)^s - (1-(s:ℝ)*u) ≤ (s:ℝ)^2*u^2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hid : (1-u)^(s+1) - (1-((s+1:ℕ):ℝ)*u) =
        (1-u)*((1-u)^s-(1-(s:ℝ)*u))+(s:ℝ)*u^2 := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hid]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) ih.1) (by positivity)
    · have hh := mul_le_mul_of_nonneg_left ih.2 (by linarith : 0≤1-u)
      have hpos : 0 ≤ (s:ℝ)^2*u^2 := by positivity
      have hsm : (1-u)*((s:ℝ)^2*u^2) ≤ (s:ℝ)^2*u^2 := by nlinarith
      push_cast
      nlinarith [sq_nonneg u, Nat.cast_nonneg (α:=ℝ) s]
theorem qhI (s : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    |(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s - 1| ≤
      ((s:ℝ)^2 * (2:ℝ)^s) / (p:ℝ)^2 := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hu0 : 0 ≤ (1:ℝ)/p := by positivity
  have hu1 : (1:ℝ)/p ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num) hpR)
  have hs := qkD s hu0 (by linarith)
  have hm : (s:ℝ)*(1/(p:ℝ))=(s:ℝ)/(p:ℝ) := by ring
  rw [hm] at hs
  have hd0 : 0 < (1-(1:ℝ)/p)^s := pow_pos (by linarith) _
  have hdp : (1/2:ℝ)^s ≤ (1-1/(p:ℝ))^s :=
    pow_le_pow_left₀ (by norm_num) (by linarith) s
  have hnum : (1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s ≤ 1 := by
    apply (div_le_one hd0).mpr
    nlinarith [hs.1]
  rw [abs_of_nonpos (by linarith : (1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s-1≤0)]
  calc
    _ = ((1-1/(p:ℝ))^s - (1-(s:ℝ)/(p:ℝ))) / (1-1/(p:ℝ))^s := by simp only [sub_div, div_self hd0.ne']; ring
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1-1/(p:ℝ))^s := by
      apply div_le_div_of_nonneg_right _ hd0.le
      exact hs.2
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1/2:ℝ)^s :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdp
    _ = _ := by simp only [div_pow, one_pow]; field_simp
theorem qht (H : Finset ℤ) {p : ℕ}
    (hp : 2 * H.sup Int.natAbs < p) : qax H p = H.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have hd : (p:ℤ) ∣ a-b := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hab)
  have hdN : p ∣ (a-b).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have hlt : (a-b).natAbs < p := by
    have h1 := Finset.le_sup (f:=Int.natAbs) ha
    have h2 := Finset.le_sup (f:=Int.natAbs) hb
    have h3 := Int.natAbs_sub_le a b
    omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdN hlt))
theorem qih (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hlarge : 2 * H.sup Int.natAbs < p) :
    |qR H p - 1| ≤ ((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2 := by
  simpa only [qR, qht H hlarge] using
    qhI H.card hp
theorem qhQ (H : Finset ℤ) :
    Summable (fun p : ℕ => if p.Prime then qR H p - 1 else 0) := by
  have hh : Summable (fun p : ℕ => ((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2) := by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left
        ((H.card:ℝ)^2 * (2:ℝ)^H.card))
  apply hh.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (max 2 (2*H.sup Int.natAbs+1))] with p hp
  split_ifs with hprime
  · rw [Real.norm_eq_abs]
    exact qih H (by omega) (by omega)
  · simp only [norm_zero]
    positivity
theorem qii (H : Finset ℤ) :
    Multipliable (fun p : Nat.Primes => qR H p) := by
  apply (Nat.Primes.multipliable_iff_multipliable_ite (qR H)).mpr
  have hh := Real.multipliable_one_add_of_summable (qhQ H)
  apply hh.congr
  intro p
  split_ifs <;> ring
def qaz (H : Finset ℤ) : ℕ :=
  ∏ a ∈ H, ∏ b ∈ H.erase a, (a-b).natAbs
theorem qgu (H : Finset ℤ) : 0 < qaz H := by
  classical
  apply Finset.prod_pos
  intro a _
  apply Finset.prod_pos
  intro b hb
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hba.symm)
theorem qeh {H : Finset ℤ} {p : ℕ}
    {a b : ℤ} (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hmod : a % (p:ℤ) = b % (p:ℤ)) : p ∣ qaz H := by
  have hd : (p:ℤ) ∣ a-b := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  have hdN : p ∣ (a-b).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  exact hdN.trans ((Finset.dvd_prod_of_mem (fun b => (a-b).natAbs)
    (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)).trans
    (Finset.dvd_prod_of_mem (fun a => ∏ b ∈ H.erase a, (a-b).natAbs) ha))
theorem qgG (H : Finset ℤ) {p : ℕ}
    (hp : ¬p ∣ qaz H) : qax H p = H.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  by_contra hne
  exact hp (qeh ha hb hne hab)
theorem qlr (H : Finset ℤ) {M : ℕ}
    (hM : ∀ a ∈ H, ∀ b ∈ H, (a-b).natAbs ≤ M) :
    qaz H ≤ M^(H.card*(H.card-1)) := by
  classical
  calc
    _ ≤ ∏ a ∈ H, M^(H.card-1) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro a ha
      calc
        _ ≤ ∏ _b ∈ H.erase a, M := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun b hb =>
          hM a ha b (Finset.mem_erase.mp hb).2
        _ = _ := by simp [Finset.card_erase_of_mem ha]
    _ = _ := by simp [← pow_mul, Nat.mul_comm]
theorem qek {x : ℝ} (hx : 1/2 ≤ x) :
    |Real.log x| ≤ 2*|x-1| := by
  have hx0 : 0<x := by linarith
  by_cases hx1 : 1 ≤ x
  · rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (by linarith)]
    linarith [Real.log_le_sub_one_of_pos hx0]
  · have hx1' : x ≤ 1 := le_of_not_ge hx1
    rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1'), abs_of_nonpos (by linarith)]
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [Real.log_inv] at hh
    have hi : x⁻¹-1 ≤ 2*(1-x) := by
      have hh : (1:ℝ) / x ≤ 2*(1-x)+1 := (div_le_iff₀ hx0).mpr (by nlinarith)
      simpa only [one_div] using (sub_le_iff_le_add).mpr hh
    linarith
theorem qij {u : ℝ} (hu0 : 0≤u) (hu1 : u≤1/2) :
    |Real.log (1-u)| ≤ 2*u := by
  have hh := qek (x:=1-u) (by linarith)
  simpa only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hu0] using hh
theorem qgv (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2 * H.card ≤ p) : 1/2 ≤ qR H p := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hs : (2:ℝ)*H.card ≤ p := by exact_mod_cast hps
  have hn : (qax H p:ℝ) ≤ H.card := by exact_mod_cast qgV H p
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hd0 : 0 ≤ 1-(1:ℝ)/p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hpR
    linarith
  have hd1 : 1-(1:ℝ)/p ≤ 1 := sub_le_self _ (by positivity)
  have hpow : (1-(1:ℝ)/p)^H.card ≤ 1 := pow_le_one₀ hd0 hd1
  have hn0 : 1/2 ≤ 1-(qax H p:ℝ)/p := by
    have hh : (qax H p:ℝ)/p ≤ 1/2 := (div_le_iff₀ hp0).mpr (by linarith)
    linarith
  unfold qR
  have hdpos : 0 < 1-(1:ℝ)/p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hpR
    linarith
  exact hn0.trans (le_div_self (by linarith) (pow_pos hdpos _) hpow)
theorem qjd (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2*H.card ≤ p) (hdiv : ¬p ∣ qaz H) :
    |Real.log (qR H p)| ≤
      2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2 := by
  have h1 := qek (qgv H hp hps)
  have h2 : |qR H p-1| ≤ ((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2 := by
    simpa only [qR, qgG H hdiv] using
      qhI H.card hp
  calc
    _ ≤ 2*|qR H p-1| := h1
    _ ≤ 2*(((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2) := by gcongr
    _ = _ := by ring
theorem qj8 (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2*H.card ≤ p) :
    |Real.log (qR H p)| ≤ 4*(H.card:ℝ)/(p:ℝ) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hs : (2:ℝ)*H.card ≤ p := by exact_mod_cast hps
  have hn : (qax H p:ℝ) ≤ H.card := by exact_mod_cast qgV H p
  have hn0 : 0 ≤ (qax H p:ℝ)/p := by positivity
  have hn1 : (qax H p:ℝ)/p ≤ 1/2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hq1 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hpR
  have hlog1 := qij hn0 hn1
  have hlog2 := qij (by positivity : 0≤(1:ℝ)/p) hq1
  rw [qR, Real.log_div (by linarith : (1-(qax H p:ℝ)/p) ≠ 0)
    (pow_ne_zero _ (by linarith : (1-(1:ℝ)/p) ≠ 0)), Real.log_pow]
  calc
    _ ≤ |Real.log (1-(qax H p:ℝ)/p)| +
          |(H.card:ℝ)*Real.log (1-(1:ℝ)/p)| := abs_sub _ _
    _ = |Real.log (1-(qax H p:ℝ)/p)| +
          (H.card:ℝ)*|Real.log (1-(1:ℝ)/p)| := by rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ H.card from Nat.cast_nonneg _)]
    _ ≤ 2*((qax H p:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)) := by gcongr
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_right hn hp0.le
      calc
        _ ≤ 2*((H.card:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)) := by gcongr
        _ = _ := by ring
theorem qgW {S : Finset ℕ} {y : ℕ} (hy : 0 < y)
    (hS : ∀ n ∈ S, y < n) : (∑ n ∈ S, (1:ℝ)/(n:ℝ)^2) ≤ 1/(y:ℝ) := by
  classical
  by_cases hempty : S = ∅
  · subst S
    simp
  let N := S.sup id
  have hsub : S ⊆ Finset.Ico y (N+1) := by
    intro n hn
    exact Finset.mem_Ico.mpr ⟨(hS n hn).le, Nat.lt_succ_iff.mpr (Finset.le_sup (f:=id) hn)⟩
  have hN : y ≤ N+1 := by
    obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    exact (Finset.mem_Ico.mp (hsub hn)).1.trans (Finset.mem_Ico.mp (hsub hn)).2.le
  have htel : (∑ n ∈ Finset.Ico y (N+1), ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
      1/(y:ℝ)-1/(N+1:ℕ) := by
    rw [Finset.sum_Ico_eq_sub _ hN]
    have hh (k : ℕ) : (∑ n ∈ Finset.range k, ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
        (1:ℝ)/(0:ℕ)-1/(k:ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        Finset.sum_range_sub' (fun n : ℕ => (1:ℝ)/(n:ℝ)) k
    rw [hh, hh]
    ring
  have hstep (n : ℕ) (hn : y < n) :
      (1:ℝ)/(n:ℝ)^2 ≤ (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) := by
    have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hid : (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) = 1/((n:ℝ)*((n:ℝ)-1)) := by
      field_simp [show (n:ℝ) ≠ 0 by linarith, show (n:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [hid]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

  let T := S.image (fun n => n-1)
  have hi : Set.InjOn (fun n : ℕ => n-1) ↑S := by
    intro n hn m hm he
    have := hS n hn
    have := hS m hm
    change n-1=m-1 at he
    omega
  have he : (∑ n ∈ S, ((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ))) =
      ∑ n ∈ T, ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)) := by
    rw [Finset.sum_image hi]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.cast_sub (by have := hS n hn; omega), Nat.cast_one]
    congr 2
    ring
  calc
    _ ≤ ∑ n ∈ S, ((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) :=
      Finset.sum_le_sum fun n hn => hstep n (hS n hn)
    _ = _ := he
    _ ≤ ∑ n ∈ Finset.Ico y (N+1), ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have := hS n hn
        have hsup : n ≤ N := Finset.le_sup (f:=id) hn
        simp only [Finset.mem_Ico]
        change y ≤ n-1 ∧ n-1<N+1
        omega
      · intro n hn _
        have hn0 : (0:ℝ)<n := by exact_mod_cast (hy.trans_le (Finset.mem_Ico.mp hn).1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
    _ = 1/(y:ℝ)-1/(N+1:ℕ) := htel
    _ ≤ _ := sub_le_self _ (by positivity)
theorem qgH {D y : ℕ} (hD : 0 < D) (hy : 1 < y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ y < p ∧ p ∣ D) :
    (∑ p ∈ S, (1:ℝ)/(p:ℝ)) ≤ Real.log D / ((y:ℝ)*Real.log y) := by
  have hy0 : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hy1 : (1:ℝ)<y := by exact_mod_cast hy
  have hlogy : 0 < Real.log (y:ℝ) := Real.log_pos hy1
  have hsub : S ⊆ D.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2.2, hD.ne'⟩
  have hprod : (∏ p ∈ S, p) ≤ D := Nat.le_of_dvd hD
    ((Finset.prod_dvd_prod_of_subset S D.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd D))
  have hprodpos : (0:ℝ) < ∏ p ∈ S, (p:ℝ) := Finset.prod_pos fun p hp => by
    exact_mod_cast (hS p hp).1.pos
  have hlogs : (∑ p ∈ S, Real.log (p:ℝ)) ≤ Real.log D := by
    rw [← Real.log_prod (s:=S) (f:=fun p : ℕ => (p:ℝ))
      (fun p hp => (ne_of_gt (by exact_mod_cast (hS p hp).1.pos : (0:ℝ)<p)))]
    exact Real.log_le_log hprodpos (by
      simpa only [Nat.cast_prod] using (show ((∏ p ∈ S, p : ℕ):ℝ) ≤ (D:ℝ) by exact_mod_cast hprod))
  calc
    _ ≤ ∑ p ∈ S, Real.log (p:ℝ) / ((y:ℝ)*Real.log y) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpy : (y:ℝ)≤p := by exact_mod_cast (hS p hp).2.1.le
      have hlogp := Real.log_le_log hy0 hpy
      calc
        _ ≤ 1/(y:ℝ) := one_div_le_one_div_of_le hy0 hpy
        _ = Real.log (y:ℝ)/((y:ℝ)*Real.log y) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hlogp (by positivity)
    _ = (∑ p ∈ S, Real.log (p:ℝ))/((y:ℝ)*Real.log y) := (Finset.sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hlogs (by positivity)
noncomputable def qbe (H : Finset ℤ) (y : ℕ) : ℝ :=
  2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(y:ℝ) +
    4*(H.card:ℝ)*Real.log (qaz H)/((y:ℝ)*Real.log y)
theorem qik (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ y < p) :
    (∑ p ∈ S, |Real.log (qR H p)|) ≤ qbe H y := by
  classical
  let K : ℝ := 2*((H.card:ℝ)^2*(2:ℝ)^H.card)
  have hK : 0≤K := by dsimp [K]; positivity
  have hsum : (∑ p ∈ S, |Real.log (qR H p)|) ≤
      (∑ p ∈ S, K*(1/(p:ℝ)^2)) +
      ∑ p ∈ S.filter (fun p => p ∣ qaz H), 4*(H.card:ℝ)*(1/(p:ℝ)) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hd : p ∣ qaz H
    · simp only [hd, ite_true]
      have hh := qj8 H (hS p hp).1.two_le (hys.trans (hS p hp).2.le)
      calc
        _ ≤ 4*(H.card:ℝ)/(p:ℝ) := hh
        _ ≤ K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)) := by
          have h0 : 0≤K*(1/(p:ℝ)^2) := by positivity
          simpa only [mul_one_div] using
            (le_add_of_nonneg_left h0 : 4*(H.card:ℝ)*(1/(p:ℝ)) ≤
              K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)))
    · simp only [hd, ite_false, add_zero]
      simpa only [K, mul_one_div] using
        qjd H (hS p hp).1.two_le (hys.trans (hS p hp).2.le) hd
  have hinv := qgW (show 0<y by omega) (fun p hp => (hS p hp).2)
  have hdiv := qgH (qgu H) hy
    (S.filter (fun p => p ∣ qaz H)) (by
      intro p hp
      obtain ⟨hpS, hd⟩ := Finset.mem_filter.mp hp
      exact ⟨(hS p hpS).1, (hS p hpS).2, hd⟩)
  calc
    _ ≤ _ := hsum
    _ = K*(∑ p ∈ S, 1/(p:ℝ)^2) +
        4*(H.card:ℝ)*(∑ p ∈ S.filter (fun p => p ∣ qaz H), 1/(p:ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ K*(1/(y:ℝ)) + 4*(H.card:ℝ)*(Real.log (qaz H)/((y:ℝ)*Real.log y)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hinv hK)
        (mul_le_mul_of_nonneg_left hdiv (by positivity))
    _ = _ := by unfold qbe K; ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def qaf (H : Finset ℤ) (y p : ℕ) : ℝ :=
  if p.Prime ∧ y<p then qR H p else 1
noncomputable def qcC (H : Finset ℤ) (y : ℕ) : ℝ :=
  ∏' p : ℕ, qaf H y p
theorem qfU (H : Finset ℤ) {y : ℕ} (hys : 2*H.card ≤ y) (p : ℕ) :
    0 < qaf H y p := by
  unfold qaf
  split_ifs with h
  · have hh := qgv H h.1.two_le (hys.trans h.2.le)
    linarith
  · norm_num
theorem qdm (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    Summable (fun p : ℕ => Real.log (qaf H y p)) ∧
    |∑' p : ℕ, Real.log (qaf H y p)| ≤ qbe H y := by
  have hfin (S : Finset ℕ) :
      (∑ p ∈ S, |Real.log (qaf H y p)|) ≤ qbe H y := by
    have hh := qik H hy hys (S.filter (fun p => p.Prime ∧ y<p))
      (fun p hp => (Finset.mem_filter.mp hp).2)
    simpa only [Finset.sum_filter, qaf, apply_ite Real.log,
      Real.log_one, apply_ite abs, abs_zero] using hh
  have hs := summable_of_sum_le (fun p => abs_nonneg (Real.log (qaf H y p))) hfin
  refine ⟨summable_abs_iff.mp hs, ?_⟩
  calc
    _ ≤ ∑' p : ℕ, |Real.log (qaf H y p)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=fun p : ℕ => Real.log (qaf H y p)) (by
        simpa only [Real.norm_eq_abs] using hs)
    _ ≤ _ := hs.tsum_le_of_sum_le hfin
theorem qgX (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    0 < qcC H y ∧ |Real.log (qcC H y)| ≤ qbe H y := by
  have hs := qdm H hy hys
  have he : qcC H y = Real.exp (∑' p : ℕ, Real.log (qaf H y p)) :=
    (Real.rexp_tsum_eq_tprod (qfU H hys) hs.1).symm
  rw [he, Real.log_exp]
  exact ⟨Real.exp_pos _, hs.2⟩
theorem ql9 (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) (hsmall : qbe H y ≤ 1) :
    |qcC H y - 1| ≤ 2*qbe H y := by
  obtain ⟨hpos, hlog⟩ := qgX H hy hys
  have he := Real.abs_exp_sub_one_le (hlog.trans hsmall)
  rw [Real.exp_log hpos] at he
  exact he.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
theorem qeO (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    qay H = qdz H y * qcC H y := by
  classical
  let head : ℕ → ℝ := fun p => if p ∈ Nat.primesLE y then qR H p else 1
  have hh : HasProd head (qdz H y) := by
    have hh : HasProd head (∏ p ∈ Nat.primesLE y, head p) :=
      hasProd_prod_of_ne_finset_one (s:=Nat.primesLE y) (f:=head)
      (fun p hp => if_neg hp)
    simpa only [head, qdz, Finset.prod_ite_mem, Finset.inter_self] using hh
  have ht := Real.hasProd_of_hasSum_log (qfU H hys)
    (qdm H hy hys).1.hasSum
  have hp : (fun p => head p * qaf H y p) =
      (fun p : ℕ => if p.Prime then qR H p else 1) := by
    funext p
    simp only [head, qaf, Nat.mem_primesLE]
    split_ifs <;> first | omega | simp_all
  have htt : HasProd (qaf H y) (qcC H y) := by
    simpa only [qcC, ← ht.tprod_eq] using ht
  have hfull := hh.mul htt
  rw [hp] at hfull
  simpa only [qay, Nat.Primes.tprod_eq_tprod_ite] using hfull.tprod_eq
noncomputable def qbm {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) : ℝ :=
  ∑ x : ZMod q, ∏ i : Fin s, if IsUnit (x-a i) then (1:ℝ) else 0
noncomputable def qO {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) : ℝ :=
  ((q:ℝ)/q.totient)^s * qbm a / q
theorem qma (q : ℕ) [NeZero q] :
    (∑ x : ZMod q, if IsUnit x then (1:ℝ) else 0) = (q.totient:ℝ) := by
  classical
  have he : (Finset.univ.filter fun x : ZMod q => IsUnit x) =
      Finset.univ.image (fun x : (ZMod q)ˣ => (x:ZMod q)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    change IsUnit x ↔ ∃ u : (ZMod q)ˣ, (u:ZMod q) = x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      exact u.isUnit
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, he]
  rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ,
    ZMod.card_units_eq_totient]
theorem qiJ {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ a : ZMod q, if IsUnit (x-a) then (1:ℝ) else 0) = (q.totient:ℝ) := by
  classical
  have hh := (Equiv.subLeft x).sum_comp (fun a : ZMod q => if IsUnit a then (1:ℝ) else 0)
  exact hh.trans (qma q)
theorem qmJ (s q : ℕ) [NeZero q] :
    (∑ a : Fin s → ZMod q, qbm a) = (q:ℝ)*(q.totient:ℝ)^s := by
  classical
  unfold qbm
  rw [Finset.sum_comm]
  have hf (x : ZMod q) :
      (∑ a : Fin s → ZMod q, ∏ i : Fin s, if IsUnit (x-a i) then (1:ℝ) else 0) =
      (q.totient:ℝ)^s := by
    calc
      _ = ∏ _i : Fin s, ∑ b : ZMod q, if IsUnit (x-b) then (1:ℝ) else 0 :=
        (Fintype.prod_sum (fun (_i : Fin s) (b : ZMod q) =>
          if IsUnit (x-b) then (1:ℝ) else 0)).symm
      _ = _ := by simp only [qiJ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hf]
  simp
theorem qje (s q : ℕ) [NeZero q] :
    (∑ a : Fin s → ZMod q, qO a) = (q:ℝ)^s := by
  classical
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ht : (q.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold qO
  rw [← Finset.sum_div, ← Finset.mul_sum, qmJ]
  rw [div_pow]
  field_simp
theorem qmK {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ZMod (m*n)) :
    qbm a =
      qbm (fun i => (ZMod.chineseRemainder hcop (a i)).1) *
      qbm (fun i => (ZMod.chineseRemainder hcop (a i)).2) := by
  classical
  let e := ZMod.chineseRemainder hcop
  have hu (y : ZMod (m*n)) : IsUnit y ↔ IsUnit (e y) := by
    constructor
    · intro hy
      exact hy.map e.toMonoidHom
    · intro hy
      have hh := hy.map e.symm.toMonoidHom
      change IsUnit (e.symm (e y)) at hh
      simpa only [e.symm_apply_apply] using hh
  have hi (x : ZMod (m*n)) (i : Fin s) :
      (if IsUnit (x-a i) then (1:ℝ) else 0) =
      (if IsUnit ((e x).1-(e (a i)).1) then (1:ℝ) else 0) *
      (if IsUnit ((e x).2-(e (a i)).2) then (1:ℝ) else 0) := by
    simp only [hu, e.map_sub, Prod.isUnit_iff, Prod.fst_sub, Prod.snd_sub]
    split_ifs <;> first | omega | simp_all
  unfold qbm
  simp_rw [hi, Finset.prod_mul_distrib]
  have he := e.toEquiv.sum_comp (fun x : ZMod m × ZMod n =>
      (∏ i : Fin s, if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i : Fin s, if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0))
  change _ = _ at he
  calc
    _ = ∑ x : ZMod m × ZMod n,
      (∏ i : Fin s, if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i : Fin s, if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0) := he
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun x : ZMod m => ∏ i : Fin s, if IsUnit (x-(e (a i)).1) then (1:ℝ) else 0)
        (fun x : ZMod n => ∏ i : Fin s, if IsUnit (x-(e (a i)).2) then (1:ℝ) else 0)).symm
theorem qjf {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ZMod (m*n)) :
    qO a =
      qO (fun i => (ZMod.chineseRemainder hcop (a i)).1) *
      qO (fun i => (ZMod.chineseRemainder hcop (a i)).2) := by
  rw [qO, qmK hcop, Nat.totient_mul hcop]
  simp only [qO, Nat.cast_mul, mul_div_mul_comm, mul_pow]
  ring
theorem qmo (s : ℕ) (P : Fin s → Prop) [DecidablePred P] :
    (∏ i : Fin s, if P i then (1:ℝ) else 0) = if ∀ i, P i then 1 else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem qmp {s p : ℕ} [NeZero p] (hp : Nat.Prime p) (a : Fin s → ZMod p) :
    qbm a = (p:ℝ) - (Finset.univ.image a).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have he : (Finset.univ.filter fun x : ZMod p => ∀ i, x ≠ a i) =
      Finset.univ \ Finset.univ.image a := by
    ext x
    simp [eq_comm]
  unfold qbm
  simp_rw [isUnit_iff_ne_zero, sub_ne_zero, qmo]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, he]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Nat.cast_sub]
  · simp [ZMod.card]
  · exact Finset.card_le_card (Finset.subset_univ _)
theorem qil {s p : ℕ} [NeZero p] (hp : Nat.Prime p) (a : Fin s → ZMod p) :
    qO a =
      (1 - ((Finset.univ.image a).card:ℝ)/(p:ℝ)) / (1-1/(p:ℝ))^s := by
  classical
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [qO, qmp hp, Nat.totient_prime hp]
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hd : (1:ℝ)-1/p = ((p:ℝ)-1)/p := by field_simp
  rw [hd]
  simp only [div_pow]
  field_simp
noncomputable def qao {s : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  if h : q=0 then 0 else
    let _ : NeZero q := ⟨h⟩
    qO (fun i => (a i : ZMod q))
theorem qcq {s q : ℕ} [NeZero q] (a : Fin s → ℤ) :
    qao a q = qO (fun i => (a i : ZMod q)) := by
  simp only [qao, dif_neg (NeZero.ne q)]
theorem qmL {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ℤ) :
    qao a (m*n) = qao a m * qao a n := by
  simp only [qcq]
  rw [qjf hcop]
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast]
theorem qmM {s : ℕ} (a : Fin s → ℤ) : qao a 1 = 1 := by
  classical
  have hu (x : ZMod 1) : IsUnit x := by
    convert isUnit_one (M:=ZMod 1) using 1
    exact Subsingleton.elim _ _
  simp only [qcq, qO, qbm, hu, ite_true]
  simp
theorem qlU {s : ℕ} (a : Fin s → ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    qao a (∏ p ∈ P, p) = ∏ p ∈ P, qao a p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [qmM]
  | @insert p P hp ih =>
    have hpP := hP p (Finset.mem_insert_self p P)
    have hP' (q) (hq : q ∈ P) := hP q (Finset.mem_insert_of_mem hq)
    let hp0 : NeZero p := ⟨hpP.ne_zero⟩
    let hprod0 : NeZero (∏ q ∈ P, q) := ⟨Finset.prod_ne_zero_iff.mpr
      (fun q hq => (hP' q hq).ne_zero)⟩
    have hc : p.Coprime (∏ q ∈ P, q) := Nat.Coprime.prod_right fun q hq => by
      apply hpP.coprime_iff_not_dvd.mpr
      intro hd
      have he := ((hP' q hq).dvd_iff_eq hpP.ne_one).mp hd
      exact hp (he.symm ▸ hq)
    simp only [Finset.prod_insert hp]
    rw [qmL hc, ih hP']
theorem qim {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    0 ≤ qbm a := by
  unfold qbm
  positivity
theorem qmQ {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    qbm a ≤ (q:ℝ) := by
  classical
  calc
    _ ≤ ∑ _x : ZMod q, (1:ℝ) := by
      unfold qbm
      apply Finset.sum_le_sum
      intro x _
      exact Finset.prod_le_one (fun _ _ => by positivity) (fun _ _ => by split_ifs <;> norm_num)
    _ = _ := by simp
theorem qcr {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    0 ≤ qO a :=
  div_nonneg (mul_nonneg (by positivity) (qim a)) (Nat.cast_nonneg _)
theorem qjD {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    qO a ≤ (q:ℝ)^s := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hdiv : (q:ℝ)/q.totient ≤ q := (div_le_self hq.le ht)
  unfold qO
  calc
    _ ≤ (q:ℝ)^s * q / q := div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv s) (qmQ a)
        (qim a) (by positivity)) hq.le
    _ = _ := mul_div_cancel_right₀ _ hq.ne'
theorem qjg (H : Finset ℤ) {q : ℕ} [NeZero q] :
    qax H q = (H.image fun a : ℤ => (a : ZMod q)).card := by
  classical
  have he : (H.image fun a => a % (q:ℤ)).image (fun a : ℤ => (a : ZMod q)) =
      H.image (fun a : ℤ => (a : ZMod q)) := by
    rw [Finset.image_image]
    congr 1
    funext a
    exact ZMod.intCast_mod a q
  rw [← he]
  symm
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
  have hh := (ZMod.intCast_eq_intCast_iff _ _ q).mp heq
  change (a' % (q:ℤ)) % (q:ℤ) = (b' % (q:ℤ)) % (q:ℤ) at hh
  simpa only [Int.emod_emod] using hh
theorem qls {s p : ℕ} (hp : Nat.Prime p) (a : Fin s → ℤ)
    (ha : Function.Injective a) :
    qao a p = qR (Finset.univ.image a) p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [qcq, qil hp, qR,
    qjg, Finset.image_image,
    Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  rfl
theorem qjE {s y : ℕ} (a : Fin s → ℤ) (ha : Function.Injective a) :
    qao a (∏ p ∈ Nat.primesLE y, p) = qdz (Finset.univ.image a) y := by
  rw [qlU a _ (fun p hp => (Nat.mem_primesLE.mp hp).2)]
  exact Finset.prod_congr rfl fun p hp => qls (Nat.mem_primesLE.mp hp).2 a ha
def qe0 (h q c : ℕ) : Finset ℕ := (Finset.range h).filter fun n => n%q=c
theorem qjF (h : ℕ) {q c : ℕ} (hq : 0<q) (hc : c<q) :
    h/q ≤ (qe0 h q c).card ∧ (qe0 h q c).card ≤ h/q+1 := by
  have hlo : (Finset.range (h/q)).card ≤ (qe0 h q c).card := by
    apply Finset.card_le_card_of_injOn (fun k => q*k+c)
    · intro k hk
      have hh := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      have hh' : q*k+q ≤ q*(h/q) := by simpa only [Nat.mul_succ] using hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        change q*k+c<h
        have hd : q*(h/q) ≤ h := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self h q
        omega), ?_⟩
      simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt hc]
    · intro k _ l _ heq
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel heq)
  have hup : (qe0 h q c).card ≤ (Finset.range (h/q+1)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n/q)
    · intro n hn
      have hh : n/q ≤ h/q := Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro n hn m hm heq
      have hnmod := (Finset.mem_filter.mp hn).2
      have hmmod := (Finset.mem_filter.mp hm).2
      have hnform := Nat.div_add_mod n q
      have hmform := Nat.div_add_mod m q
      change n/q=m/q at heq
      rw [heq, hnmod] at hnform
      rw [hmmod] at hmform
      omega
  simpa only [Finset.card_range] using And.intro hlo hup
noncomputable def qew (a : ℤ) (h q : ℕ) [NeZero q] (r : ZMod q) : Finset (Fin h) :=
  Finset.univ.filter fun n => (a:ZMod q)+(n:ℕ)=r
theorem qfr (a : ℤ) (h q : ℕ) [NeZero q] (r : ZMod q) :
    h/q ≤ (qew a h q r).card ∧ (qew a h q r).card ≤ h/q+1 := by
  classical
  have hpred (n : ℕ) : (a:ZMod q)+(n:ZMod q)=r ↔ n%q=(r-(a:ZMod q)).val := by
    rw [← eq_sub_iff_add_eq']
    constructor
    · intro he
      simpa only [ZMod.val_natCast] using congrArg ZMod.val he
    · intro he
      apply ZMod.val_injective q
      simpa only [ZMod.val_natCast] using he
  have hc : (qew a h q r).card = (qe0 h q (r-(a:ZMod q)).val).card := by
    apply Finset.card_bij (fun (n : Fin h) _ => (n:ℕ))
    · intro n hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr n.isLt, ?_⟩
      exact (hpred n).mp (Finset.mem_filter.mp hn).2
    · intro n _ m _ he
      exact Fin.ext he
    · intro n hn
      obtain ⟨hn, hmod⟩ := Finset.mem_filter.mp hn
      refine ⟨⟨n, Finset.mem_range.mp hn⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpred n).mpr hmod⟩
  rw [hc]
  exact qjF h (NeZero.pos q) (ZMod.val_lt _)
noncomputable def qa5 {s h q : ℕ} (a : Fin s → ℤ) (n : Fin s → Fin h) : Fin s → ZMod q :=
  fun i => (a i:ZMod q)+(n i:ℕ)
theorem qj9 {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) (r : Fin s → ZMod q) :
    (Finset.univ.filter fun n : Fin s → Fin h => qa5 a n = r).card =
      ∏ i : Fin s, (qew (a i) h q (r i)).card := by
  classical
  have he : (Finset.univ.filter fun n : Fin s → Fin h => qa5 a n = r) =
      Fintype.piFinset (fun i => qew (a i) h q (r i)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      qew, funext_iff, qa5]
  rw [he, Fintype.card_piFinset]
theorem qka {s h q : ℕ} [NeZero q] (a : Fin s → ℤ)
    (f : (Fin s → ZMod q) → ℝ) (hf : ∀ r, 0≤f r) :
    ((h/q:ℕ):ℝ)^s * (∑ r, f r) ≤ (∑ n : Fin s → Fin h, f (qa5 a n)) ∧
    (∑ n : Fin s → Fin h, f (qa5 a n)) ≤ ((h/q+1:ℕ):ℝ)^s * (∑ r, f r) := by
  classical
  have he : (∑ n : Fin s → Fin h, f (qa5 a n)) =
      ∑ r : Fin s → ZMod q,
        ((Finset.univ.filter fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) * f r := by
    rw [← Finset.sum_fiberwise Finset.univ (qa5 (q:=q) a) (fun n => f (qa5 a n))]
    apply Finset.sum_congr rfl
    intro r _
    calc
      _ = ∑ _n ∈ Finset.univ.filter (fun n : Fin s → Fin h => qa5 a n = r), f r := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [(Finset.mem_filter.mp hn).2]
      _ = _ := by simp
  rw [he]
  have hcard (r : Fin s → ZMod q) : ((h/q:ℕ):ℝ)^s ≤
      ((Finset.univ.filter fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) ∧
      ((Finset.univ.filter fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) ≤
        ((h/q+1:ℕ):ℝ)^s := by
    rw [qj9, Nat.cast_prod]
    constructor
    · calc
        _ = ∏ _i : Fin s, ((h/q:ℕ):ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
          exact_mod_cast (qfr (a i) h q (r i)).1
    · calc
        _ ≤ ∏ _i : Fin s, ((h/q+1:ℕ):ℝ) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
            exact_mod_cast (qfr (a i) h q (r i)).2
        _ = _ := by simp
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hcard r).1 (hf r),
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hcard r).2 (hf r)⟩
def qt {s h : ℕ} (a : Fin s → ℤ) (n : Fin s → Fin h) : Fin s → ℤ :=
  fun i => a i + (n i:ℕ)
theorem qjG {s h : ℕ} (a : Fin s → ℤ) {i j : Fin s} (hij : i≠j) :
    (Finset.univ.filter fun n : Fin s → Fin h => qt a n i = qt a n j).card ≤
      h^(s-1) := by
  classical
  have hc : Fintype.card {k : Fin s // k ≠ j} = s-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  calc
    _ ≤ (Finset.univ : Finset ({k : Fin s // k ≠ j} → Fin h)).card := by
      apply Finset.card_le_card_of_injOn (fun n k => n k.val)
      · intro n _
        exact Finset.mem_univ _
      · intro n hn m hm he
        have hi := congrFun he ⟨i, hij⟩
        have hn' := (Finset.mem_filter.mp hn).2
        have hm' := (Finset.mem_filter.mp hm).2
        funext k
        by_cases hk : k=j
        · subst k
          unfold qt at hn' hm'
          have hci : (n i:ℕ)=(m i:ℕ) := congrArg Fin.val hi
          apply Fin.ext
          omega
        · exact congrFun he ⟨k, hk⟩
    _ = _ := by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hc]
theorem qiK {s h : ℕ} (a : Fin s → ℤ) :
    (Finset.univ.filter fun n : Fin s → Fin h => ¬ Function.Injective (qt a n)).card ≤
      s^2 * h^(s-1) := by
  classical
  let pairs : Finset (Fin s × Fin s) := Finset.univ.filter fun ij => ij.1 ≠ ij.2
  let bad (ij : Fin s × Fin s) := Finset.univ.filter fun n : Fin s → Fin h =>
    qt a n ij.1 = qt a n ij.2
  have hsub : (Finset.univ.filter fun n : Fin s → Fin h => ¬ Function.Injective (qt a n)) ⊆
      pairs.biUnion bad := by
    intro n hn
    have hni := (Finset.mem_filter.mp hn).2
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, he, hne⟩ := hni
    exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  calc
    _ ≤ (pairs.biUnion bad).card := Finset.card_le_card hsub
    _ ≤ pairs.card * h^(s-1) := Finset.card_biUnion_le_card_mul pairs bad _ fun ij hij =>
      qjG a (Finset.mem_filter.mp hij).2
    _ ≤ s^2 * h^(s-1) := Nat.mul_le_mul_right _ (by
      calc
        pairs.card ≤ (Finset.univ : Finset (Fin s × Fin s)).card := Finset.card_filter_le _ _
        _ = _ := by simp [pow_two])
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def qh {s h : ℕ} (a : Fin s → ℤ) : Finset (Fin s → Fin h) :=
  Finset.univ.filter fun n => Function.Injective (qt a n)
noncomputable def qb3 {s h : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  (∑ n : Fin s → Fin h, qao (qt a n) q)/(h:ℝ)^s
noncomputable def q9 {s h : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  (∑ n ∈ qh (h:=h) a, qao (qt a n) q)/(h:ℝ)^s
noncomputable def qaH {s h : ℕ} (a : Fin s → ℤ) : ℝ :=
  (∑ n ∈ qh (h:=h) a, qay (Finset.univ.image (qt a n)))/(h:ℝ)^s
theorem qlt {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) (n : Fin s → Fin h) :
    qao (qt a n) q = qO (qa5 (q:=q) a n) := by
  rw [qcq]
  congr 1
  funext i
  simp only [qt, qa5, Int.cast_add, Int.cast_natCast]
theorem qfs {s h q : ℕ} [NeZero q] (hh : 0<h) (hq : q≤h)
    (a : Fin s → ℤ) :
    (1-(q:ℝ)/h)^s ≤ qb3 (h:=h) a q ∧
    qb3 (h:=h) a q ≤ (1+(q:ℝ)/h)^s := by
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hqR : (q:ℝ)≤h := by exact_mod_cast hq
  have hdiv : ((h/q:ℕ):ℝ)*(q:ℝ) ≤ h := by exact_mod_cast Nat.div_mul_le_self h q
  have hfloor : (h:ℝ)-(q:ℝ) ≤ ((h/q:ℕ):ℝ)*(q:ℝ) := by
    have he := Nat.div_add_mod h q
    have hm := Nat.mod_lt h (NeZero.pos q)
    have heR : ((h/q:ℕ):ℝ)*(q:ℝ)+(h%q:ℕ)=h := by
      exact_mod_cast (by simpa only [Nat.mul_comm] using he : h/q*q+h%q=h)
    have hmR : ((h%q:ℕ):ℝ)<q := by exact_mod_cast hm
    linarith
  have hb := qka (h:=h) a (@qO s q _) qcr
  rw [qje] at hb
  simp_rw [← qlt] at hb
  unfold qb3
  constructor
  · calc
      _ = ((h:ℝ)-(q:ℝ))^s/(h:ℝ)^s := by rw [← div_pow]; congr 1; field_simp
      _ ≤ (((h/q:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hqR) hfloor s) (by positivity)
      _ ≤ _ := by rw [mul_pow]; exact div_le_div_of_nonneg_right hb.1 (by positivity)
  · calc
      _ ≤ (((h/q+1:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s := by
        rw [mul_pow]; exact div_le_div_of_nonneg_right hb.2 (by positivity)
      _ ≤ ((h:ℝ)+(q:ℝ))^s/(h:ℝ)^s := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) s) (by positivity)
      _ = _ := by rw [← div_pow]; congr 1; field_simp
theorem qd9 {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) :
    q9 (h:=h) a q ≤ qb3 (h:=h) a q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro n _ _
  rw [qcq]
  exact qcr _
theorem qgf {s h q : ℕ} [NeZero q] (hh : 0<h)
    (a : Fin s → ℤ) :
    qb3 (h:=h) a q - q9 (h:=h) a q ≤
      (s:ℝ)^2*(q:ℝ)^s/(h:ℝ) := by
  classical
  by_cases hs : s=0
  · subst s
    have hall : qh (h:=h) a = Finset.univ := by
      ext n
      simp [qh, Function.Injective]
    simp [qb3, q9, hall]
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s → Fin h))
    (fun n => Function.Injective (qt a n)) (fun n => qao (qt a n) q)
  have hb : (∑ n ∈ Finset.univ.filter (fun n : Fin s → Fin h => ¬Function.Injective (qt a n)),
      qao (qt a n) q) ≤ (s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s := by
    calc
      _ ≤ ((Finset.univ.filter fun n : Fin s → Fin h => ¬Function.Injective (qt a n)).card:ℝ) *
          (q:ℝ)^s := by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ ((q:ℝ)^s) (fun n _ => by
          rw [qcq]
          exact qjD _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast qiK (h:=h) a)
        (by positivity)
  unfold qb3 q9 qh
  rw [← sub_div]
  calc
    _ ≤ ((s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s)/(h:ℝ)^s := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hsum]
    _ = _ := by
      have hp : (h:ℝ)^s=(h:ℝ)^(s-1)*(h:ℝ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hp]
      field_simp
noncomputable def qbo (s h q : ℕ) : ℝ :=
  |(1-(q:ℝ)/h)^s-1| + |(1+(q:ℝ)/h)^s-1| + (s:ℝ)^2*(q:ℝ)^s/h
theorem qgY {s h q : ℕ} [NeZero q] (hh : 0<h) (hq : q≤h)
    (a : Fin s → ℤ) :
    |q9 (h:=h) a q-1| ≤ qbo s h q := by
  have hb := qfs hh hq a
  have hd := qgf (q:=q) hh a
  have hle := qd9 (q:=q) (h:=h) a
  unfold qbo
  apply abs_le.mpr
  constructor
  · have hl := neg_abs_le ((1-(q:ℝ)/h)^s-1)
    have hpos := abs_nonneg ((1+(q:ℝ)/h)^s-1)
    linarith
  · have hu := le_abs_self ((1+(q:ℝ)/h)^s-1)
    have hpos := abs_nonneg ((1-(q:ℝ)/h)^s-1)
    have hnn : 0≤(s:ℝ)^2*(q:ℝ)^s/h := by positivity
    linarith
noncomputable def qG (s M y : ℕ) : ℝ :=
  2*((s:ℝ)^2*(2:ℝ)^s)/(y:ℝ) +
    4*(s:ℝ)*((s*(s-1):ℕ):ℝ)*Real.log M/((y:ℝ)*Real.log y)
theorem qhR {s M y : ℕ} (a : Fin s → ℤ)
    (ha : Function.Injective a) (hy : 1<y)
    (hd : ∀ i j, (a i-a j).natAbs ≤ M) :
    qbe (Finset.univ.image a) y ≤ qG s M y := by
  have hc : (Finset.univ.image a).card=s := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hb := qlr (Finset.univ.image a) (M:=M) (by
    intro x hx z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact hd i j)
  rw [hc] at hb
  have hl : Real.log (qaz (Finset.univ.image a)) ≤
      ((s*(s-1):ℕ):ℝ)*Real.log M := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · exact_mod_cast qgu (Finset.univ.image a)
    · exact_mod_cast hb
  unfold qbe qG
  rw [hc]
  apply add_le_add le_rfl
  calc
    _ ≤ 4*(s:ℝ)*(((s*(s-1):ℕ):ℝ)*Real.log M)/((y:ℝ)*Real.log y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤y by omega))))
    _ = _ := by ring
def qcs {s h : ℕ} (a : Fin s → ℤ) (M : ℕ) : Prop :=
  ∀ (n : Fin s → Fin h) i j, (qt a n i-qt a n j).natAbs ≤ M
theorem qgI (s : ℕ) {M y : ℕ} (hM : 0<M) (hy : 1<y) :
    0 ≤ qG s M y := by
  have hlogM : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hlogy : 0≤Real.log (y:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤y by omega))
  unfold qG
  positivity
theorem qgZ {s h M y : ℕ} (a : Fin s → ℤ)
    (hy : 1<y) (hys : 2*s≤y) (hd : qcs (h:=h) a M)
    (hB : qG s M y≤1) :
    |qaH (h:=h) a-q9 (h:=h) a (primorial y)| ≤
      2*qG s M y*q9 (h:=h) a (primorial y) := by
  classical
  let : NeZero (primorial y) := ⟨(primorial_pos y).ne'⟩
  have hpoint (n : Fin s → Fin h) (hn : n∈qh a) :
      |qay (Finset.univ.image (qt a n))-qao (qt a n) (primorial y)| ≤
      2*qG s M y*qao (qt a n) (primorial y) := by
    have hi := (Finset.mem_filter.mp hn).2
    have hc : (Finset.univ.image (qt a n)).card=s := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    have hut := qhR (qt a n) hi hy (hd n)
    have ht := ql9 (Finset.univ.image (qt a n)) hy (by simpa only [hc] using hys)
      (hut.trans hB)
    have hp : 0 ≤ qao (qt a n) (primorial y) := by
      rw [qcq]
      exact qcr _
    rw [qeO _ hy (by simpa only [hc] using hys),
      ← qjE _ hi, ← primorial_eq_prod_primesLE]
    calc
      _ = qao (qt a n) (primorial y)*|qcC (Finset.univ.image (qt a n)) y-1| := by
        rw [← mul_sub_one, abs_mul, abs_of_nonneg hp]
      _ ≤ qao (qt a n) (primorial y)*(2*qG s M y) :=
        mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hut (by norm_num))) hp
      _ = _ := by ring
  unfold qaH q9
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0≤(h:ℝ)^s), ← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ n ∈ qh a, |qay (Finset.univ.image (qt a n))-
        qao (qt a n) (primorial y)|)/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ n ∈ qh a, 2*qG s M y*
        qao (qt a n) (primorial y))/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring
theorem qk3 {s h M y : ℕ} (a : Fin s → ℤ) (hh : 0<h)
    (hM : 0<M) (hy : 1<y) (hys : 2*s≤y) (hd : qcs (h:=h) a M)
    (hB : qG s M y≤1) (hq : primorial y≤h) :
    |qaH (h:=h) a-1| ≤ qbo s h (primorial y) +
      2*qG s M y*(1+(primorial y:ℝ)/h)^s := by
  let : NeZero (primorial y) := ⟨(primorial_pos y).ne'⟩
  have hb := qgI s hM hy
  calc
    _ ≤ |qaH (h:=h) a-q9 (h:=h) a (primorial y)| +
        |q9 (h:=h) a (primorial y)-1| := abs_sub_le _ _ _
    _ ≤ 2*qG s M y*q9 (h:=h) a (primorial y) +
        qbo s h (primorial y) := add_le_add
      (qgZ a hy hys hd hB) (qgY hh hq a)
    _ ≤ 2*qG s M y*(1+(primorial y:ℝ)/h)^s +
        qbo s h (primorial y) := add_le_add_left
      (mul_le_mul_of_nonneg_left ((qd9 (q:=primorial y) a).trans (qfs hh hq a).2)
        (show 0 ≤ 2*qG s M y from mul_nonneg (by norm_num) hb)) _
    _ = _ := by ring
noncomputable def qaX (s : ℕ) : ℝ := 2*((s:ℝ)+1)*Real.log 4
noncomputable def q2 (s h : ℕ) : ℕ := ⌊Real.log h/qaX s⌋₊
theorem qbQ (s : ℕ) : 0<qaX s := by
  unfold qaX
  positivity
theorem qcz (s : ℕ) : Tendsto (q2 s) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const (qbQ s)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
theorem qhS (s : ℕ) :
    Tendsto (fun h : ℕ => (q2 s h:ℝ)/Real.log h) atTop (𝓝 (1/qaX s)) := by
  have hh := (tendsto_nat_floor_mul_div_atTop (a:=1/qaX s)
    (one_div_nonneg.mpr (qbQ s).le)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [q2, one_div_mul_eq_div, Function.comp_def] using hh
theorem qg0 (s : ℕ) :
    Tendsto (fun h : ℕ => Real.log h/(q2 s h:ℝ)) atTop (𝓝 (qaX s)) := by
  simpa only [inv_div, one_div, inv_inv] using (qhS s).inv₀
    (one_div_ne_zero (qbQ s).ne')
theorem qe1 (s : ℕ) {h : ℕ} (hh : 0<h) :
    (primorial (q2 s h):ℝ)^(s+1) ≤ (h:ℝ)^(1/2:ℝ) := by
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hlog : 0≤Real.log (h:ℝ) := Real.log_nonneg (by exact_mod_cast hh)
  have hfloor := Nat.floor_le (div_nonneg hlog (qbQ s).le)
  change (q2 s h:ℝ) ≤ Real.log h/qaX s at hfloor
  have hb := (le_div_iff₀ (qbQ s)).mp hfloor
  have hexp : ((q2 s h:ℝ)*((s:ℝ)+1))*Real.log 4 ≤ Real.log h*(1/2) := by
    unfold qaX at hb
    nlinarith
  calc
    _ ≤ ((4:ℝ)^(q2 s h))^(s+1) := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast primorial_le_four_pow (q2 s h)) _
    _ = Real.exp (((q2 s h:ℝ)*((s:ℝ)+1))*Real.log 4) := by
      rw [← pow_mul, ← Real.exp_log (by norm_num : (0:ℝ)<4), ← Real.exp_nat_mul]
      rw [Real.log_exp]
      push_cast
      congr 1
    _ ≤ _ := by rw [Real.rpow_def_of_pos hhR]; exact Real.exp_le_exp.mpr hexp
theorem qco (s r : ℕ) (hr : r ≤ s+1) :
    Tendsto (fun h : ℕ => (primorial (q2 s h):ℝ)^r/(h:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ => (h:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Filter.Eventually.of_forall fun h => by positivity
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have hhR : (0:ℝ)<h := by exact_mod_cast hh
    calc
      _ ≤ (primorial (q2 s h):ℝ)^(s+1)/(h:ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (Nat.pow_le_pow_right
          (primorial_pos (q2 s h)) hr)) hhR.le
      _ ≤ (h:ℝ)^(1/2:ℝ)/(h:ℝ) := div_le_div_of_nonneg_right
        (qe1 s (by omega)) hhR.le
      _ = _ := by
        have he := Real.rpow_sub hhR (1/2:ℝ) 1
        norm_num only [Real.rpow_one, show (1/2:ℝ)-1=-(1/2) by norm_num] at he
        exact he.symm
theorem qbH (s : ℕ) :
    Tendsto (fun h : ℕ => (primorial (q2 s h):ℝ)/(h:ℝ)) atTop (𝓝 0) := by
  simpa only [pow_one] using qco s 1 (by omega)
theorem qfG (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (fun h : ℕ => Real.log (K*h:ℕ)/(q2 s h:ℝ)) atTop (𝓝 (qaX s)) := by
  have hy := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (qcz s)
  have hz : Tendsto (fun h : ℕ => Real.log (K:ℝ)/(q2 s h:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Pi.inv_apply, Function.comp_apply] using hy.inv_tendsto_atTop.const_mul (Real.log (K:ℝ))
  have ht := hz.add (qg0 s)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hK.ne') (by exact_mod_cast (show h≠0 by omega)), add_div]
theorem qc9 (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (fun h : ℕ => qG s (K*h) (q2 s h)) atTop (𝓝 0) := by
  have hy := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (qcz s)
  have hl := Real.tendsto_log_atTop.comp hy
  have ht := (hy.inv_tendsto_atTop.const_mul (2*((s:ℝ)^2*(2:ℝ)^s))).add
    (((qfG s hK).mul hl.inv_tendsto_atTop).const_mul
      (4*(s:ℝ)*((s*(s-1):ℕ):ℝ)))
  simp only [mul_zero, add_zero] at ht
  convert ht using 1
  ext h
  unfold qG
  simp only [div_eq_mul_inv, mul_inv_rev, Pi.inv_apply, Function.comp_apply]
  ring
theorem qiL (s : ℕ) :
    Tendsto (fun h : ℕ => qbo s h (primorial (q2 s h))) atTop (𝓝 0) := by
  have hq := qbH s
  have hl := ((tendsto_const_nhds (x:=(1:ℝ)).sub hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hu := ((tendsto_const_nhds (x:=(1:ℝ)).add hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hd := (qco s s (by omega)).const_mul ((s:ℝ)^2)
  have ht := (hl.abs.add hu.abs).add hd
  simp only [sub_zero, one_pow, sub_self, add_zero, abs_zero, mul_zero] at ht
  convert ht using 1
  ext h
  unfold qbo
  ring
noncomputable def qjH (s K h : ℕ) : ℝ :=
  qbo s h (primorial (q2 s h)) +
    2*qG s (K*h) (q2 s h)*
      (1+(primorial (q2 s h):ℝ)/h)^s
theorem qjI (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (qjH s K) atTop (𝓝 0) := by
  have ht := (qiL s).add
    (((qc9 s hK).const_mul 2).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).add (qbH s) |>.pow s))
  simp only [mul_zero, zero_mul, add_zero] at ht
  exact ht
theorem qgg (s : ℕ) {K : ℕ} (hK : 0<K) :
    ∀ᶠ h : ℕ in atTop, ∀ a : Fin s → ℤ, qcs (h:=h) a (K*h) →
      |qaH (h:=h) a-1| ≤ qjH s K h := by
  have hB := (qc9 s hK).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hq := (qbH s).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop 1, (qcz s).eventually_ge_atTop 2,
      (qcz s).eventually_ge_atTop (2*s), hB, hq] with h hh hy hys hB hq
  intro a hd
  have hqh : primorial (q2 s h) ≤ h := by
    have hhR : (0:ℝ)<h := by exact_mod_cast hh
    have ht := (div_lt_one hhR).mp hq
    exact_mod_cast ht.le
  exact qk3 a (by omega) (Nat.mul_pos hK (by omega)) (by omega) hys hd hB.le hqh
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
theorem qca (s : ℝ) (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / ((n:ℝ)^s*Real.log n) := by
  positivity
theorem qg1 (s : ℝ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / ((n:ℝ)^s*Real.log n) ≤ 1/(n:ℝ)^s := by
  by_cases hn : n≤1
  · interval_cases n <;> simp
    positivity
  have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos hnR
  have hpow : 0<(n:ℝ)^s := Real.rpow_pos_of_pos (by linarith) _
  calc
    _ ≤ Real.log (n:ℝ)/((n:ℝ)^s*Real.log n) :=
      div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (mul_pos hpow hlog).le
    _ = _ := by field_simp
theorem qin (X : ℕ) {s : ℝ} (hs : 1<s) :
    (∑ p ∈ Nat.primesLE X, 1/(p:ℝ)^s) ≤ Real.log (riemannZeta (s:ℂ)).re := by
  have hsum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / ((n:ℝ)^s*Real.log n)) :=
    (Real.summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le
      (qca s) (qg1 s)
  rw [log_riemannZeta_eq hs]
  calc
    _ = ∑ p ∈ Nat.primesLE X, ArithmeticFunction.vonMangoldt p / ((p:ℝ)^s*Real.log p) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpP := (Nat.mem_primesLE.mp hp).2
      have hl : Real.log (p:ℝ)≠0 := (Real.log_pos (by exact_mod_cast hpP.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpP]
      field_simp
    _ ≤ _ := Summable.sum_le_tsum _ (fun n _ => qca s n) hsum
theorem qkc (X : ℕ) (hX : 2≤X) :
    (∑ p ∈ Nat.primesLE X, (1:ℝ)/p) ≤
      Real.exp 1*Real.log (riemannZeta ((1+1/Real.log X:ℝ):ℂ)).re := by
  have hlog : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hs : 1<(1:ℝ)+1/Real.log X := lt_add_of_pos_right 1 (one_div_pos.mpr hlog)
  calc
    _ ≤ ∑ p ∈ Nat.primesLE X, Real.exp 1*(1/(p:ℝ)^(1+1/Real.log X)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpP := (Nat.mem_primesLE.mp hp).2
      have hpX := (Nat.mem_primesLE.mp hp).1
      have hp0 : (0:ℝ)<p := by exact_mod_cast hpP.pos
      have hpY : Real.log (p:ℝ)≤Real.log (X:ℝ) := Real.log_le_log hp0 (by exact_mod_cast hpX)
      have he : (p:ℝ)^(1/Real.log X:ℝ) ≤ Real.exp 1 := by
        rw [Real.rpow_def_of_pos hp0]
        apply Real.exp_le_exp.mpr
        simpa only [mul_one_div] using (div_le_one hlog).mpr hpY
      calc
        _ = (p:ℝ)^(1/Real.log X:ℝ)/(p:ℝ)^(1+1/Real.log X:ℝ) := by
          rw [Real.rpow_add hp0, Real.rpow_one]
          field_simp
        _ ≤ Real.exp 1/(p:ℝ)^(1+1/Real.log X:ℝ) := div_le_div_of_nonneg_right he (by positivity)
        _ = _ := by ring
    _ = Real.exp 1*(∑ p ∈ Nat.primesLE X, 1/(p:ℝ)^(1+1/Real.log X:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (qin X hs) (Real.exp_pos _).le
theorem qc5 :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ Nat.primesLE X, (1:ℝ)/p) ≤
      Real.exp 1*(1+Real.log (Real.log X)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun X : ℕ => (1:ℝ)+1/Real.log X) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [one_div, add_zero, Pi.inv_apply, Function.comp_def] using tendsto_const_nhds.add hlog.inv_tendsto_atTop
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact lt_add_of_pos_right 1 (one_div_pos.mpr (Real.log_pos (by exact_mod_cast hX)))
  have hζ : Tendsto (fun s : ℝ => Real.log (riemannZeta (s:ℂ)).re + Real.log (s-1))
      (𝓝[>] 1) (𝓝 0) :=
    log_riemannZeta_add_log_sub_isLittleO_ofReal.tendsto_zero_of_tendsto tendsto_const_nhds
  have hb := (hζ.comp hx).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hb, eventually_ge_atTop 2] with X hζX hX
  have he : Real.log (riemannZeta ((1+1/Real.log X:ℝ):ℂ)).re ≤ 1+Real.log (Real.log X) := by
    dsimp only [Function.comp_apply] at hζX
    rw [add_sub_cancel_left, one_div, Real.log_inv] at hζX
    simp only [one_div] at *
    linarith
  exact (qkc X hX).trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
open Asymptotics
theorem qkE :
    ∃ c>0, ∃ ε>0, ∀ z : ℂ, z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖ := by
  obtain ⟨c,hc,hbound⟩ := (differentiable_riemannZeta₁ 1).isBigO_sub.exists_pos
  have hb := hbound.bound
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨ε,hε,hεb⟩ := hb
  refine ⟨c,hc,ε,hε,fun z hz hze => ?_⟩
  have hs : (1:ℂ)+z≠1 := by simpa using hz
  have ht := @hεb (1+z) (by simpa only [dist_eq_norm, add_sub_cancel_left] using hze)
  have he : z*riemannZeta (1+z) = riemannZeta₁ (1+z) := by
    rw [riemannZeta_eq_inv_sub_mul hs, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  simpa only [riemannZeta₁_one, add_sub_cancel_left, he] using ht
theorem qhJ :
    ∃ c>0, ∃ ε>0, ∀ z : ℂ, z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖ ∧
      1/2 ≤ ‖z*riemannZeta (1+z)‖ ∧ ‖z*riemannZeta (1+z)‖ ≤ 3/2 := by
  obtain ⟨c,hc,ε,hε,hb⟩ := qkE
  refine ⟨c,hc,min ε (1/(2*c)), lt_min hε (by positivity), fun z hz hze => ?_⟩
  have he := hb z hz (hze.trans_le (min_le_left _ _))
  have hzbound : c*‖z‖<1/2 := by
    have hh := hze.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (show 0<2*c by positivity)).mp hh
    nlinarith
  refine ⟨he,?_,?_⟩
  · have ht := norm_sub_norm_le (1:ℂ) (z*riemannZeta (1+z))
    rw [norm_one, norm_sub_rev] at ht
    linarith
  · have ht := norm_sub_norm_le (z*riemannZeta (1+z)) (1:ℂ)
    rw [norm_one] at ht
    linarith
theorem qdS {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (B e : ι → ℝ) (hB : ∀ i∈s, 1≤B i)
    (hf : ∀ i∈s, ‖f i‖≤B i) (hg : ∀ i∈s, ‖g i‖≤B i)
    (he : ∀ i∈s, ‖f i-g i‖≤e i) :
    ‖(∏ i∈s, f i)-(∏ i∈s, g i)‖ ≤ (∏ i∈s, B i)*(∑ i∈s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hBas : ∀ i∈s, 1≤B i := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    have hfs : ∀ i∈s, ‖f i‖≤B i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i∈s, ‖g i‖≤B i := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hes : ∀ i∈s, ‖f i-g i‖≤e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
    have hBa := hB a (Finset.mem_insert_self _ _)
    have hga := hg a (Finset.mem_insert_self _ _)
    have hea := he a (Finset.mem_insert_self _ _)
    have hea0 : 0≤e a := (norm_nonneg _).trans hea
    have hprod0 : 0≤∏ i∈s, B i := Finset.prod_nonneg (fun i hi => (hBas i hi).trans' zero_le_one)
    have hsum0 : 0≤∑ i∈s, e i := Finset.sum_nonneg fun i hi => (norm_nonneg _).trans (hes i hi)
    have hprod : ‖∏ i∈s, f i‖≤∏ i∈s, B i := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) hfs
    have hi := ih hBas hfs hgs hes
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ = ‖(f a-g a)*(∏ i∈s, f i)+g a*((∏ i∈s, f i)-(∏ i∈s, g i))‖ := by congr 1; ring
      _ ≤ ‖f a-g a‖*‖∏ i∈s, f i‖+‖g a‖*‖(∏ i∈s, f i)-(∏ i∈s, g i)‖ := by
        simpa only [norm_mul] using norm_add_le ((f a-g a)*(∏ i∈s, f i)) (g a*((∏ i∈s, f i)-(∏ i∈s, g i)))
      _ ≤ e a*(∏ i∈s, B i)+B a*((∏ i∈s, B i)*(∑ i∈s, e i)) := by
        gcongr
      _ ≤ (B a*(∏ i∈s, B i))*(e a+∑ i∈s, e i) := by
        nlinarith [mul_nonneg hea0 hprod0, mul_nonneg (sub_nonneg.mpr hBa) (mul_nonneg hea0 hprod0)]
theorem qlu {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {B e : ℝ} (hB : 1≤B) (hf : ∀ i∈s, ‖f i‖≤B) (he : ∀ i∈s, ‖f i-1‖≤e) :
    ‖(∏ i∈s, f i)-1‖ ≤ B^s.card*(s.card*e) := by
  simpa only [Finset.prod_const, Finset.sum_const, nsmul_eq_mul, Finset.prod_const_one, one_pow]
    using qdS s f (fun _ => 1) (fun _ => B) (fun _ => e)
      (fun _ _ => hB) hf (by simpa using fun _ _ => hB) he
noncomputable def qaI {ι : Type*} (s : Finset ι) : Finset (Finset ι) := by
  classical
  exact s.powerset.erase ∅
theorem qey {ι : Type*} {s S : Finset ι} :
    S∈qaI s ↔ S.Nonempty ∧ S⊆s := by
  classical
  simp [qaI, Finset.nonempty_iff_ne_empty]
theorem qjJ {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (∑ S∈qaI s, (-1:ℤ)^S.card) = -1 := by
  classical
  have h := Finset.sum_erase_add s.powerset (fun S => (-1:ℤ)^S.card) (Finset.empty_mem_powerset s)
  rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty hs] at h
  simpa only [Finset.card_empty, pow_zero, add_eq_zero_iff_eq_neg, qaI] using h
theorem qkw {ι : Type*} (s : Finset ι) (f : ι → ℤ) {c : ℂ} (hc : c≠0) :
    (∏ i∈s, c^(f i)) = c^(∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hc, ih]
theorem qlV {a : ℂ} (ha : 1/2≤‖a‖) : ‖a⁻¹-1‖≤2*‖a-1‖ := by
  have ha0 : a≠0 := norm_pos_iff.mp (by linarith)
  have he : a⁻¹-1 = -(a-1)/a := by field_simp; ring
  rw [he, norm_div, norm_neg]
  apply (div_le_iff₀ (by linarith : 0<‖a‖)).mpr
  nlinarith [norm_nonneg (a-1)]
noncomputable def qz (u : ℝ) : ℂ := 1+Complex.I*(u:ℂ)
@[simp] theorem qlO (u : ℝ) : (qz u).re=1 := by simp [qz]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
theorem qiM {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {e : ℝ} (he : 0≤e) (hf : ∀ i∈s, ‖f i‖≤2) (hd : ∀ i∈s, ‖f i-1‖≤e) :
    ‖(∏ i∈s, f i)-1-(∑ i∈s, (f i-1))‖ ≤ (s.card:ℝ)^2*2^s.card*e^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i∈s, ‖f i‖≤2 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hds : ∀ i∈s, ‖f i-1‖≤e := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hda := hd a (Finset.mem_insert_self _ _)
    have hi := ih hfs hds
    have hsum : ‖∑ i∈s, (f i-1)‖≤ s.card*e := by
      exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum hds)
    have hcard : 0≤(s.card:ℝ) := Nat.cast_nonneg _
    have hpow : (1:ℝ)≤2^s.card := one_le_pow₀ (by norm_num)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = ‖f a*((∏ i∈s, f i)-1-(∑ i∈s, (f i-1)))+(f a-1)*(∑ i∈s, (f i-1))‖ := by congr 1; ring
      _ ≤ ‖f a‖*‖(∏ i∈s, f i)-1-(∑ i∈s, (f i-1))‖+‖f a-1‖*‖∑ i∈s, (f i-1)‖ := by
        simpa only [norm_mul] using norm_add_le (f a*((∏ i∈s, f i)-1-(∑ i∈s, (f i-1)))) ((f a-1)*(∑ i∈s, (f i-1)))
      _ ≤ 2*((s.card:ℝ)^2*2^s.card*e^2)+e*(s.card*e) := by gcongr
      _ ≤ ((s.card:ℝ)+1)^2*(2^s.card*2)*e^2 := by
        have hcoeff : (s.card:ℝ)≤(4*(s.card:ℝ)+2)*2^s.card := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg e)]
theorem qdA {a : ℂ} {r : ℝ} (ha : ‖a‖≤r) :
    1-r≤‖1-a‖ := by
  have hh := norm_sub_norm_le (1:ℂ) a
  rw [norm_one] at hh
  linarith
theorem qb8 {a : ℂ} {r : ℝ} (hr : r≤1/2) (ha : ‖a‖≤r)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1‖≤2*r := by
  have hr0 : 0≤r := (norm_nonneg _).trans ha
  have hl := qdA ha
  have hn : 1-a≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simpa only [zpow_one, sub_sub_cancel_left, norm_neg] using ha.trans (by linarith : r≤2*r)
  · rw [zpow_neg_one]
    have hid : (1-a)⁻¹-1=a/(1-a) := by field_simp; ring
    rw [hid, norm_div]
    apply (div_le_iff₀ (by linarith : 0<‖1-a‖)).mpr
    nlinarith
theorem qjK {a : ℂ} {r : ℝ} (hr : r≤1/2) (ha : ‖a‖≤r)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1+(σ:ℂ)*a‖≤2*r^2 := by
  have hr0 : 0≤r := (norm_nonneg _).trans ha
  have hl := qdA ha
  have hn : 1-a≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simp; positivity
  · simp only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hid : (1-a)⁻¹-1+-a=a^2/(1-a) := by field_simp; ring
    rw [hid, norm_div, norm_pow]
    apply (div_le_iff₀ (by linarith : 0<‖1-a‖)).mpr
    nlinarith [sq_nonneg r, norm_nonneg a, sq_nonneg (r-‖a‖)]
noncomputable def qcb {ι : Type*} (s : Finset ι) (σ : ι → ℤ)
    (a : ι → ℂ) (ρ : ℝ) : ℂ :=
  (1+(ρ:ℂ)*(∑ i∈s, (σ i:ℂ)*a i))*(∏ i∈s, (1-a i)^(σ i))
theorem qiN {ι : Type*} (s : Finset ι) (σ : ι → ℤ)
    (a : ι → ℂ) {ρ r : ℝ} (hr0 : 0≤r) (hr : r≤1/2)
    (hρ0 : 0≤ρ) (hρ : ρ≤2) (hρ1 : |ρ-1|≤2*r)
    (hσ : ∀ i∈s, σ i=1 ∨ σ i= -1) (ha : ∀ i∈s, ‖a i‖≤r) :
    ‖qcb s σ a ρ-1‖ ≤
      ((1+s.card)*(4*(s.card:ℝ)^2*2^s.card+2*s.card)+2*s.card+2*(s.card:ℝ)^2)*r^2 := by
  classical
  let A : ℂ := ∑ i∈s, (σ i:ℂ)*a i
  let T : ℂ := ∏ i∈s, (1-a i)^(σ i)
  have hsig (i : ι) (hi : i∈s) : ‖(σ i:ℂ)‖=1 := by
    rcases hσ i hi with hh | hh <;> simp [hh]
  have hA : ‖A‖≤ s.card*r := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i∈s, r := Finset.sum_le_sum fun i hi => by rw [norm_mul, hsig i hi, one_mul]; exact ha i hi
      _ = _ := by simp
  have he : ‖T-1+A‖≤(4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2 := by
    have hf : ∀ i∈s, ‖(1-a i)^(σ i)‖≤2 := by
      intro i hi
      have hh := qb8 hr (ha i hi) (hσ i hi)
      have hn := norm_sub_norm_le ((1-a i)^(σ i)) (1:ℂ)
      rw [norm_one] at hn
      linarith
    have hprod := qiM s (fun i => (1-a i)^(σ i)) (by positivity : 0≤2*r)
      hf (fun i hi => qb8 hr (ha i hi) (hσ i hi))
    have herr : ‖∑ i∈s, ((1-a i)^(σ i)-1+(σ i:ℂ)*a i)‖≤ s.card*(2*r^2) := by
      exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (fun i hi => qjK hr (ha i hi) (hσ i hi)))
    have hid : T-1+A = (T-1-(∑ i∈s, ((1-a i)^(σ i)-1)))+
        (∑ i∈s, ((1-a i)^(σ i)-1+(σ i:ℂ)*a i)) := by
      rw [Finset.sum_add_distrib]; dsimp [A]; ring
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add hprod herr).trans (by ring_nf; rfl))
  have hP : ‖1+(ρ:ℂ)*A‖≤1+s.card := by
    calc
      _ ≤ 1+ρ*‖A‖ := by simpa only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0] using norm_add_le (1:ℂ) ((ρ:ℂ)*A)
      _ ≤ 1+2*(s.card*r) := by gcongr
      _ ≤ 1+s.card := by nlinarith [Nat.cast_nonneg (α:=ℝ) s.card]
  have hid : qcb s σ a ρ-1 =
      (1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A-(ρ:ℂ)*A^2 := by dsimp [qcb, A, T]; ring
  rw [hid]
  calc
    _ ≤ ‖1+(ρ:ℂ)*A‖*‖T-1+A‖+‖(ρ:ℂ)-1‖*‖A‖+‖(ρ:ℂ)‖*‖A‖^2 := by
      have h1 := norm_sub_le ((1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A) ((ρ:ℂ)*A^2)
      have h2 := norm_add_le ((1+(ρ:ℂ)*A)*(T-1+A)) (((ρ:ℂ)-1)*A)
      simp only [norm_mul, norm_pow] at h1 h2
      linarith

    _ ≤ (1+s.card)*((4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2)+(2*r)*(s.card*r)+2*(s.card*r)^2 := by
      have hρn : ‖(ρ:ℂ)‖≤2 := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0] using hρ
      have hρd : ‖(ρ:ℂ)-1‖≤2*r := by exact_mod_cast hρ1
      gcongr
    _ = _ := by ring
theorem qgh {z : ℂ} (hz : z.re≤0) :
    ‖Complex.exp z-1‖ ≤ ‖z‖ := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)*z))
      (Complex.exp ((t:ℂ)*z)*z) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).cexp
  have hb (t : ℝ) (ht : t∈Set.Ico (0:ℝ) 1) :
      ‖Complex.exp ((t:ℂ)*z)*z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_exp]
    have he : Real.exp ((t:ℂ)*z).re ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        using mul_nonpos_of_nonneg_of_nonpos ht.1 hz
    exact mul_le_of_le_one_left (norm_nonneg z) he
  simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hd t).hasDerivWithinAt) hb
noncomputable def qr {ι : Type*} (p : ℕ) (z : ι → ℂ) (S : Finset ι) : ℂ :=
  Complex.exp (-(Real.log p : ℂ)*(∑ i∈S, z i))
theorem qgw {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖qr p z S‖ ≤ 1 := by
  rw [qr, Complex.norm_exp, Real.exp_le_one_iff]
  have hlog : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hs : 0≤∑ i∈S, (z i).re := Finset.sum_nonneg hz
  simpa only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.re_sum]
    using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
theorem qgx {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖qr p z S-1‖ ≤ Real.log p*(∑ i∈S, ‖z i‖) := by
  have hlog : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hexp : (-(Real.log p : ℂ)*(∑ i∈S, z i)).re≤0 := by
    have hs : 0≤∑ i∈S, (z i).re := Finset.sum_nonneg hz
    simpa only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.re_sum]
      using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
  calc
    _ ≤ ‖-(Real.log p : ℂ)*(∑ i∈S, z i)‖ := qgh hexp
    _ = Real.log p*‖∑ i∈S, z i‖ := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hlog
@[simp] theorem qcD {ι : Type*} (p : ℕ) (S : Finset ι) :
    qr p (fun _ => (0:ℂ)) S = 1 := by simp [qr]
theorem qdB (n : ℕ) : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1 := by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow
theorem qby {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖(p:ℂ)⁻¹*qr p z S‖ ≤ (p:ℝ)⁻¹ := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (qgw hp z S hz)
theorem qk4 {a b : ℂ} (ha : ‖a‖≤1/2) (hb : ‖b‖≤1/2)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-(1-b)^σ‖≤4*‖a-b‖ := by
  have hla := qdA ha
  have hlb := qdA hb
  have hna : 1-a≠0 := norm_pos_iff.mp (by linarith)
  have hnb : 1-b≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simp only [zpow_one]
    have hid : (1-a)-(1-b)= -(a-b) := by ring
    rw [hid, norm_neg]
    nlinarith [norm_nonneg (a-b)]
  · simp only [zpow_neg_one]
    have hid : (1-a)⁻¹-(1-b)⁻¹=(a-b)/((1-a)*(1-b)) := by field_simp; ring
    rw [hid, norm_div, norm_mul]
    have hp : 1/4≤‖1-a‖*‖1-b‖ := by nlinarith
    apply (div_le_iff₀ (by positivity : 0<‖1-a‖*‖1-b‖)).mpr
    nlinarith [norm_nonneg (a-b)]
theorem qcU {p : ℕ} (hp : 2≤p) : (p:ℝ)⁻¹≤1/2 := by
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast (by omega : 0<p)) (by norm_num)).mpr
  have hh : (2:ℝ)≤p := by exact_mod_cast hp
  linarith
theorem qk6 {ι : Type*} {p : ℕ} (hp : 2≤p)
    (B : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ S∈B, ∀ i∈S, 0≤(z i).re) :
    ‖∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)‖ ≤
      Real.exp (2*B.card*(p:ℝ)⁻¹) := by
  have hb (S : Finset ι) (hS : S∈B) :
      ‖(1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)‖≤Real.exp (2*(p:ℝ)⁻¹) := by
    have hh := qb8 (qcU hp)
      (qby (by omega) z S (hz S hS)) (qdB S.card)
    have hn := norm_sub_norm_le ((1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (Real.add_one_le_exp _)
  calc
    _ ≤ ∏ _S∈B, Real.exp (2*(p:ℝ)⁻¹) := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) hb
    _ = Real.exp (2*B.card*(p:ℝ)⁻¹) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
theorem qke {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : 2≤p) (B : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) :
    ‖(∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)) -
      (∏ S∈B, (1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))‖ ≤
      Real.exp (2*B.card*(p:ℝ)⁻¹)*(4*B.card*(p:ℝ)⁻¹*Real.log p*(∑ i, ‖z i‖)) := by
  classical
  have hlog : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤p))
  have hs (S : Finset ι) : ∑ i∈S, ‖z i‖≤∑ i, ‖z i‖ :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)
  have he (S : Finset ι) : ‖qr p z S-1‖≤Real.log p*(∑ i, ‖z i‖) :=
    (qgx (by omega) z S (fun i _ => hz i)).trans (mul_le_mul_of_nonneg_left (hs S) hlog)
  have hbn (w : ι → ℂ) (hw : ∀ i, 0≤(w i).re) (S : Finset ι) :
      ‖(1-(p:ℂ)⁻¹*qr p w S)^((-1:ℤ)^S.card)‖≤Real.exp (2*(p:ℝ)⁻¹) := by
    have hh := qb8 (qcU hp)
      (qby (by omega) w S (fun i _ => hw i)) (qdB S.card)
    have hn := norm_sub_norm_le ((1-(p:ℂ)⁻¹*qr p w S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (Real.add_one_le_exp _)
  have hg (S : Finset ι) : ‖(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤Real.exp (2*(p:ℝ)⁻¹) := by
    simpa only [qcD, mul_one] using hbn (fun _ => 0) (by simp) S
  have hd (S : Finset ι) :
      ‖(1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)-(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤
        4*(p:ℝ)⁻¹*Real.log p*(∑ i, ‖z i‖) := by
    have ha := (qby (by omega : 1≤p) z S (fun i _ => hz i)).trans (qcU hp)
    have hb : ‖(p:ℂ)⁻¹‖≤1/2 := by simpa only [norm_inv, Complex.norm_natCast] using qcU hp
    calc
      _ ≤ 4*‖(p:ℂ)⁻¹*qr p z S-(p:ℂ)⁻¹‖ := qk4 ha hb (qdB S.card)
      _ = 4*(p:ℝ)⁻¹*‖qr p z S-1‖ := by
        rw [← mul_sub_one, norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
      _ ≤ 4*(p:ℝ)⁻¹*(Real.log p*(∑ i, ‖z i‖)) := mul_le_mul_of_nonneg_left (he S) (by positivity)
      _ = _ := by ring
  have hh := qdS B
    (fun S => (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card))
    (fun S => (1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))
    (fun _ => Real.exp (2*(p:ℝ)⁻¹)) (fun _ => 4*(p:ℝ)⁻¹*Real.log p*(∑ i, ‖z i‖))
    (fun _ _ => Real.one_le_exp (by positivity)) (fun S _ => hbn z hz S)
    (fun S _ => hg S) (fun S _ => hd S)
  have ht : ∏ _S∈B, Real.exp (2*(p:ℝ)⁻¹)=Real.exp (2*B.card*(p:ℝ)⁻¹) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [ht] at hh
  convert hh using 1
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
theorem qcX {p : ℕ} (hp : 2≤p) : 1-(p:ℂ)⁻¹≠0 := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hr : 1-(p:ℝ)⁻¹≠0 := by
    have := (inv_lt_one₀ (by linarith : 0<(p:ℝ))).mpr (by linarith : 1<(p:ℝ))
    linarith
  have hc : ((1-(p:ℝ)⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast hr
  simpa using hc
theorem qa2 {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) : Multipliable f := by
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hf
theorem qeF {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    ‖(∏' i, f i)-1‖≤Real.exp (∑' i, ‖f i-1‖)-1 := by
  have hm := qa2 hf
  apply le_of_tendsto ((hm.hasProd.sub_const 1).norm)
  filter_upwards [] with S
  calc
    _ ≤ Real.exp (∑ i∈S, ‖f i-1‖)-1 := by
      simpa only [add_sub_cancel] using Finset.norm_prod_one_add_sub_one_le S (fun i => f i-1)
    _ ≤ _ := sub_le_sub_right (Real.exp_le_exp.mpr (hf.sum_le_tsum S (fun _ _ => norm_nonneg _))) 1
theorem qfV {ι : Type*} (S : Finset ι) {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    (∏' i, f i) = (∏ i∈S, f i)*(∏' i : {i // i∉S}, f i) := by
  classical
  have hs := qa2 (hf.subtype (fun i => i∈S))
  have ht := qa2 (hf.subtype (fun i => i∉S))
  have hh := hs.tprod_mul_tprod_compl ht
  rw [Finset.tprod_subtype'] at hh
  exact hh.symm
theorem qfW {ι : Type*} (S : Finset ι) {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    ‖(∏' i, f i)-(∏ i∈S, f i)‖ ≤
      ‖∏ i∈S, f i‖*(Real.exp (∑' i : {i // i∉S}, ‖f i-1‖)-1) := by
  rw [qfV S hf, ← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (qeF (hf.subtype (fun i => i∉S))) (norm_nonneg _)
theorem qkg {ι : Type*} (S : Finset ι) {f g : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) (hg : Summable (fun i => ‖g i-1‖))
    (B e : ι → ℝ) (hB : ∀ i∈S, 1≤B i)
    (hfn : ∀ i∈S, ‖f i‖≤B i) (hgn : ∀ i∈S, ‖g i‖≤B i)
    (he : ∀ i∈S, ‖f i-g i‖≤e i) :
    ‖(∏' i, f i)-(∏' i, g i)‖ ≤ (∏ i∈S, B i)*
      ((∑ i∈S, e i)+(Real.exp (∑' i : {i // i∉S}, ‖f i-1‖)-1)+
        (Real.exp (∑' i : {i // i∉S}, ‖g i-1‖)-1)) := by
  have hpf : ‖∏ i∈S, f i‖≤∏ i∈S, B i := by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfn
  have hpg : ‖∏ i∈S, g i‖≤∏ i∈S, B i := by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) hgn
  have hdf := qfW S hf
  have hdg := qfW S hg
  have hp := qdS S f g B e hB hfn hgn he
  have hfp : 0≤Real.exp (∑' i : {i // i∉S}, ‖f i-1‖)-1 :=
    sub_nonneg.mpr (Real.one_le_exp (tsum_nonneg fun _ => norm_nonneg _))
  have hgp : 0≤Real.exp (∑' i : {i // i∉S}, ‖g i-1‖)-1 :=
    sub_nonneg.mpr (Real.one_le_exp (tsum_nonneg fun _ => norm_nonneg _))
  have htri := norm_sub_le_norm_sub_add_norm_sub (∏' i, f i) (∏ i∈S, f i) (∏' i, g i)
  have htri' := norm_sub_le_norm_sub_add_norm_sub (∏ i∈S, f i) (∏ i∈S, g i) (∏' i, g i)
  rw [norm_sub_rev (∏ i∈S, g i)] at htri'
  calc
    _ ≤ ‖(∏' i, f i)-(∏ i∈S, f i)‖+‖(∏ i∈S, f i)-(∏ i∈S, g i)‖+
        ‖(∏' i, g i)-(∏ i∈S, g i)‖ := by linarith
    _ ≤ (∏ i∈S, B i)*(Real.exp (∑' i : {i // i∉S}, ‖f i-1‖)-1)+
        (∏ i∈S, B i)*(∑ i∈S, e i)+
        (∏ i∈S, B i)*(Real.exp (∑' i : {i // i∉S}, ‖g i-1‖)-1) := by
      exact add_le_add (add_le_add (hdf.trans (mul_le_mul_of_nonneg_right hpf hfp)) hp)
        (hdg.trans (mul_le_mul_of_nonneg_right hpg hgp))
    _ = _ := by ring
theorem qg3 {ι : Type*} (S : Finset ι) (n : ι → ℕ)
    (hn : Function.Injective n) {y : ℕ} (hy : 0<y) (hl : ∀ i∈S, y<n i) :
    (∑ i∈S, (1:ℝ)/(n i:ℝ)^2) ≤ 1/(y:ℝ) := by
  classical
  rw [← Finset.sum_image (f := fun k : ℕ => (1:ℝ)/(k:ℝ)^2) (fun _ _ _ _ h => hn h)]
  apply qgW hy
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨i,hi,rfl⟩
  exact hl i hi
theorem qc7 {ι : Type*} (n : ι → ℕ)
    (hn : Function.Injective n) {y : ℕ} (hy : 0<y) (hl : ∀ i, y<n i)
    (f : ι → ℝ) {K : ℝ} (hK : 0≤K) (hf : ∀ i, 0≤f i)
    (hbound : ∀ i, f i≤K/(n i:ℝ)^2) :
    Summable f ∧ (∑' i, f i)≤K/(y:ℝ) := by
  have hh (S : Finset ι) : (∑ i∈S, f i)≤K/(y:ℝ) := by
    calc
      _ ≤ ∑ i∈S, K/(n i:ℝ)^2 := Finset.sum_le_sum fun i _ => hbound i
      _ = K*(∑ i∈S, (1:ℝ)/(n i:ℝ)^2) := by rw [Finset.mul_sum]; simp [div_eq_mul_inv]
      _ ≤ K*(1/(y:ℝ)) := mul_le_mul_of_nonneg_left
        (qg3 S n hn hy (fun i _ => hl i)) hK
      _ = _ := by ring
  exact ⟨summable_of_sum_le hf hh, Real.tsum_le_of_sum_le hf hh⟩
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter Set MeasureTheory Asymptotics
open scoped Topology ContDiff Classical
def qaK (y : ℕ) : Finset Nat.Primes := (Nat.primesLE y).subtype Nat.Prime
@[simp] theorem qdD (y : ℕ) (p : Nat.Primes) :
    p∈qaK y ↔ (p:ℕ)≤y := by
  exact (Finset.mem_subtype (p := Nat.Prime) (s := Nat.primesLE y) (a := p)).trans
    (by rw [Nat.mem_primesLE]; exact and_iff_left p.property)
noncomputable def qM (m : ℕ) : ℝ :=
  (1+m)*(4*(m:ℝ)^2*2^m+2*m)+2*m+2*(m:ℝ)^2
theorem qbp (m : ℕ) : 0≤qM m := by
  unfold qM
  positivity
noncomputable def qC (y : ℕ) : ℝ :=
  ∑ p∈qaK y, (p:ℝ)⁻¹
theorem qea (H : Finset ℤ) :
    HasProd (fun p : Nat.Primes => (qR H p : ℂ)) (qay H : ℂ) := by
  exact (qii H).hasProd.map Complex.ofRealHom.toMonoidHom
    Complex.continuous_ofReal
theorem qmc {ι : Type*} {p : ℕ} (hp : 0<p)
    (z : ι → ℂ) (S : Finset ι) :
    (p:ℂ)^(-(1+∑ i∈S, z i)) = (p:ℂ)⁻¹*qr p z S := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]
  rw [show (Real.log p : ℂ)*(-(1+∑ i∈S, z i)) =
    -(Real.log p : ℂ)+(-(Real.log p : ℂ)*(∑ i∈S, z i)) by ring,
    Complex.exp_add, Complex.exp_neg, Complex.natCast_log, Complex.exp_log hp0]
  simp only [qr, Complex.natCast_log]
noncomputable def qb4 {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ) : ℂ :=
  ∏ S∈B, riemannZeta (1+∑ i∈S, z i)^((-1:ℤ)^S.card)
theorem qjM {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ)
    (hB : ∀ S∈B, S.Nonempty) (hz : ∀ i, 0<(z i).re) :
    HasProd (fun p : Nat.Primes =>
      ∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^(-((-1:ℤ)^S.card)))
      (qb4 B z) := by
  apply hasProd_prod
  intro S hS
  have hs : 1<(1+∑ i∈S, z i).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.re_sum]
    exact lt_add_of_pos_right _ (Finset.sum_pos (fun i _ => hz i) (hB S hS))
  have he := riemannZeta_eulerProduct_hasProd hs
  have hc (p : Nat.Primes) : (p:ℂ)^(-(1+∑ i∈S, z i)) =
      (p:ℂ)⁻¹*qr p z S := qmc p.property.pos z S
  rcases qdB S.card with hp | hn
  · simpa only [hp, zpow_neg_one, zpow_one, hc] using he
  · have he' := he.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
    simpa only [hn, neg_neg, zpow_one, zpow_neg_one, inv_inv, hc] using he'
theorem qji {ι : Type*} {p : ℕ} (hp : 2≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    1-(p:ℂ)⁻¹*qr p z S ≠ 0 := by
  have hpR : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
  have hb := (qby (by omega) z S hz).trans_lt
    ((inv_lt_one₀ (by positivity : (0:ℝ)<p)).mpr hpR)
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hb
  exact hb.false
abbrev q4 {κ : Type*} (A : κ → Type*) :=
  Σ P : Finset κ, (p : P) → A p
noncomputable def qaS {κ : Type*} {A : κ → Type*}
    (w : (p : κ) → A p → ℂ) (c : q4 A) : ℂ :=
  ∏ p : c.1, w p (c.2 p)
noncomputable def qaT {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (p : κ) : ℝ := ∑ a, ‖w p a‖
theorem qbw {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (p : κ) : 0≤qaT w p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem qg6 {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (P : Finset κ) :
    (∑ c : (p : P) → A p, ‖qaS w ⟨P,c⟩‖) = ∏ p∈P, qaT w p := by
  classical
  simp only [qaS, norm_prod, qaT]
  rw [← Fintype.prod_sum (fun (p : P) (a : A p) => ‖w p a‖)]
  exact Finset.prod_coe_sort P (fun p => ∑ a, ‖w p a‖)
theorem qmO {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (P : Finset κ) :
    (∑ c : (p : P) → A p, qaS w ⟨P,c⟩) = ∏ p∈P, ∑ a, w p a := by
  classical
  simp only [qaS]
  rw [← Fintype.prod_sum (fun (p : P) (a : A p) => w p a)]
  exact Finset.prod_coe_sort P (fun p => ∑ a, w p a)
theorem qcZ {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (hw : Summable (qaT w)) :
    Summable (fun c : q4 A => ‖qaS w c‖) := by
  classical
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp_rw [tsum_fintype, qg6]
  exact summable_finsetProd_of_summable_nonneg (qbw w) hw
theorem qlx {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (hw : Summable (qaT w)) :
    HasProd (fun p => 1+∑ a, w p a) (∑' c : q4 A, qaS w c) := by
  classical
  have hs := (qcZ w hw).of_norm
  apply hasProd_one_add_of_hasSum_prod
  exact hs.hasSum.sigma fun P => by
    simpa only [qmO] using
      hasSum_fintype (fun c : (p : P) → A p => qaS w ⟨P,c⟩)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
theorem qiO {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hS : S.Nonempty) {ε : ℝ} (hε : 0≤ε)
    (hz : ∀ i∈S, ε≤(z i).re) :
    ‖qr p z S‖ ≤ (p:ℝ)^(-ε) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have hl : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  obtain ⟨i,hi⟩ := hS
  have hs : ε≤∑ j∈S, (z j).re := (hz i hi).trans
    (Finset.single_le_sum (fun j hj => hε.trans (hz j hj)) hi)
  rw [qr, Complex.norm_exp, Real.rpow_def_of_pos hpR]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.re_sum]
  nlinarith
noncomputable def qai {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (p : Nat.Primes) : Finset ι := by
  classical
  exact if hp : p∈c.1 then (c.2 ⟨p,hp⟩).val else ∅
@[simp] theorem qbc {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) {p : Nat.Primes} (hp : p∈c.1) :
    qai c p = (c.2 ⟨p,hp⟩).val := by simp [qai, hp]
@[simp] theorem qdu {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) {p : Nat.Primes} (hp : p∉c.1) :
    qai c p = ∅ := by simp [qai, hp]
noncomputable def qag {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (i : ι) : ℕ := by
  classical
  exact ∏ p∈c.1.filter (fun p => i∈qai c p), (p:ℕ)
theorem qc0 {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (i : ι) :
    Squarefree (qag c i) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes p.property q.property).mpr
      (fun he => hpq (Subtype.ext he)))
  · intro p _
    exact p.property.prime.squarefree
theorem qe4 {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (p : Nat.Primes) (i : ι) :
    (p:ℕ) ∣ qag c i ↔ i∈qai c p := by
  classical
  rw [qag, p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hpq⟩
    have he : p=q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hpq)
    simpa [he] using (Finset.mem_filter.mp hq).2
  · intro hi
    have hp : p∈c.1 := by
      by_contra hn
      simp [qdu c hn] at hi
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hi⟩,dvd_refl _⟩
noncomputable def qaZ {ι : Type*} [Fintype ι] (d : ι → ℕ) : Finset Nat.Primes := by
  classical
  exact (Finset.univ.biUnion fun i => (d i).primeFactors).subtype Nat.Prime
theorem qgz {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, d i≠0) (p : Nat.Primes) : p∈qaZ d ↔ ∃ i, (p:ℕ)∣d i := by
  classical
  refine (Finset.mem_subtype (a := (⟨p.val,p.property⟩ : {n : ℕ // Nat.Prime n}))).trans ?_
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Nat.mem_primeFactors,
    p.property, true_and]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,hd i⟩
noncomputable def qK {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : Nat.Primes) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => (p:ℕ)∣d i
@[simp] theorem qly {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : Nat.Primes) (i : ι) : i∈qK d p ↔ (p:ℕ)∣d i := by
  classical
  simp [qK]
theorem qcj {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (hd : ∀ i, d i≠0) (p : Nat.Primes) :
    (qK d p).Nonempty ↔ p∈qaZ d := by
  rw [qgz hd]
  simp [Finset.Nonempty]
theorem qhV {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (p : Nat.Primes)
    (h : (qai c p).Nonempty) : qai c p∈A p := by
  classical
  by_cases hp : p∈c.1
  · rw [qbc c hp]
    exact (c.2 ⟨p,hp⟩).property
  · simp [qdu c hp] at h
theorem qe5 {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (p : Nat.Primes) :
    qK (qag c) p = qai c p := by
  ext i
  simp [qe4]
theorem qmz {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    {c e : q4 (fun p : Nat.Primes => {S // S∈A p})}
    (h : ∀ p, qai c p = qai e p) : c=e := by
  classical
  have hc (p : Nat.Primes) : p∈c.1 ↔ (qai c p).Nonempty := by
    by_cases hp : p∈c.1
    · simp only [hp, true_iff, qbc c hp]
      exact hA p _ (c.2 ⟨p,hp⟩).property
    · simp [hp]
  have he (p : Nat.Primes) : p∈e.1 ↔ (qai e p).Nonempty := by
    by_cases hp : p∈e.1
    · simp only [hp, true_iff, qbc e hp]
      exact hA p _ (e.2 ⟨p,hp⟩).property
    · simp [hp]
  have hce : c.1=e.1 := Finset.ext fun p => by rw [hc,he,h]
  rcases c with ⟨P,c⟩
  rcases e with ⟨Q,e⟩
  dsimp only at hce
  subst Q
  congr 1
  funext p
  apply Subtype.ext
  simpa only [qbc ⟨P,c⟩ p.property,
    qbc ⟨P,e⟩ p.property] using h p
def qB {ι : Type*} [Fintype ι] (A : ℕ → Finset (Finset ι)) :=
  {d : ι → ℕ // (∀ i, Squarefree (d i)) ∧
    ∀ p : Nat.Primes, (qK d p).Nonempty → qK d p∈A p}
noncomputable def qdU {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) : q4 (fun p : Nat.Primes => {S // S∈A p}) :=
  ⟨qaZ d.val, fun p => ⟨qK d.val p,
    d.property.2 p ((qcj d.val
      (fun i => (d.property.1 i).ne_zero) p).mpr p.property)⟩⟩
theorem qhK {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) (p : Nat.Primes) :
    qai (qdU d) p = qK d.val p := by
  classical
  by_cases hp : p∈qaZ d.val
  · exact qbc (qdU d) hp
  · rw [qdu (qdU d) hp]
    apply Eq.symm
    exact Finset.not_nonempty_iff_eq_empty.mp (fun h => hp
      ((qcj d.val (fun i => (d.property.1 i).ne_zero) p).mp h))
theorem qio {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) : qag (qdU d) = d.val := by
  funext i
  apply (Nat.Squarefree.ext_iff (qc0 _ i) (d.property.1 i)).mpr
  intro p hp
  let p' : Nat.Primes := ⟨p,hp⟩
  exact (qe4 (qdU d) p' i).trans
    ((Iff.of_eq (congrArg (fun S : Finset ι => i∈S) (qhK d p'))).trans
      (qly d.val p' i))
noncomputable def qm3 {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) : qB A :=
  ⟨qag c, qc0 c, fun p h => by
    rw [qe5] at h ⊢
    exact qhV c p h⟩
noncomputable def qdI {ι : Type*} [Fintype ι]
    (A : ℕ → Finset (Finset ι)) (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty) :
    q4 (fun p : Nat.Primes => {S // S∈A p}) ≃ qB A where
  toFun := qm3
  invFun := qdU
  left_inv c := by
    apply qmz hA
    intro p
    rw [qhK]
    exact qe5 c p
  right_inv d := Subtype.ext (qio d)
theorem qip {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    {M : Type*} [CommMonoid M]
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (f : Nat.Primes → ι → M) :
    (∏ i, ∏ p∈c.1.filter (fun p => i∈qai c p), f p i) =
      ∏ p∈c.1, ∏ i∈qai c p, f p i := by
  classical
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp
theorem qkH {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (i : ι) :
    ArithmeticFunction.moebius (qag c i) =
      ∏ _p∈c.1.filter (fun p => i∈qai c p), (-1:ℤ) := by
  classical
  unfold qag
  rw [ArithmeticFunction.IsMultiplicative.map_prod (fun p : Nat.Primes => (p:ℕ))
    ArithmeticFunction.isMultiplicative_moebius _ (fun p _ q _ hpq =>
      (Nat.coprime_primes p.property q.property).mpr (fun h => hpq (Subtype.ext h)))]
  apply Finset.prod_congr rfl
  intro p _
  exact ArithmeticFunction.moebius_apply_prime p.property
theorem qiq {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) :
    (∏ i, ArithmeticFunction.moebius (qag c i)) =
      ∏ p∈c.1, (-1:ℤ)^(qai c p).card := by
  classical
  simp_rw [qkH]
  rw [qip c (fun _ _ => (-1:ℤ))]
  simp only [Finset.prod_const]
theorem qmd {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (i : ι) :
    Real.log (qag c i) =
      ∑ p∈c.1.filter (fun p => i∈qai c p), Real.log (p:ℕ) := by
  classical
  rw [qag, Nat.cast_prod]
  exact Real.log_prod (fun p _ => by exact_mod_cast p.property.ne_zero)
theorem qjN {ι : Type*} (p : ℕ) (z : ι → ℂ) (S : Finset ι) :
    qr p z S = ∏ i∈S, Complex.exp (-(Real.log p : ℂ)*z i) := by
  rw [qr, Finset.mul_sum, Complex.exp_sum]
theorem qlX {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : Nat.Primes => {S // S∈A p})) (z : ι → ℂ) :
    (∏ p∈c.1, qr p z (qai c p)) =
      Complex.exp (-∑ i, (Real.log (qag c i) : ℂ)*z i) := by
  classical
  simp_rw [qjN]
  rw [← qip c (fun p i => Complex.exp (-(Real.log (p:ℕ) : ℂ)*z i)),
    ← Finset.sum_neg_distrib, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.exp_sum, qmd, Complex.ofReal_sum]
  congr 1
  simp only [Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter Set MeasureTheory Asymptotics
open scoped Topology ContDiff Classical
theorem qlB {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i≠j) :
    qaI {i,j} = {{i},{j},{i,j}} := by
  classical
  ext S
  simp only [qaI, Finset.mem_erase, Finset.mem_powerset,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hne,he⟩
    have h : S=∅ ∨ S={i} ∨ S={j} ∨ S={i,j} := by
      have hp := Finset.mem_powerset.mpr he
      simp [Finset.powerset_insert] at hp
      aesop
    exact h.resolve_left (hne)
  · rintro (rfl|rfl|rfl) <;> simp
@[simp] theorem qe6 (y : ℕ) :
    qC y = ∑ p∈Nat.primesLE y, (1:ℝ)/p := by
  simp only [qC,qaK,one_div]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (p:ℝ)⁻¹) (fun p hp => (Nat.mem_primesLE.mp hp).2)
theorem qct (y : ℕ) : 0≤qC y := by
  unfold qC
  exact Finset.sum_nonneg (fun _ _ => by positivity)
theorem qkL {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    Real.exp x-1≤2*x := by
  have h := Real.norm_exp_sub_one_sub_id_le (x:=x) (by simpa only [Real.norm_eq_abs,abs_of_nonneg hx] using hx1)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx] at h
  have hh := (abs_le.mp h).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
theorem qck (a : ℝ) {s : ℝ} (hs : 0<s) :
    Tendsto (fun y : ℕ => (Real.log (y:ℝ))^a/(y:ℝ)^s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop a hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
end LargePrimeGaps
end OAI

namespace GPYH1

open Filter Finset Real
open scoped Topology BigOperators

noncomputable def singNat (S : Finset ℕ) : ℝ :=
  OAI.LargePrimeGaps.qay (S.image Nat.cast)

lemma qR_nonneg (H : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    0 ≤ OAI.LargePrimeGaps.qR H p := by
  unfold OAI.LargePrimeGaps.qR
  apply div_nonneg
  · have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hsub : H.image (fun a => a % (p : ℤ)) ⊆ Finset.Ico (0 : ℤ) (p : ℤ) := by
      intro r hr
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpZ⟩
    have hc : OAI.LargePrimeGaps.qax H p ≤ p := by
      have h1 := Finset.card_le_card hsub
      simpa only [OAI.LargePrimeGaps.qax, Int.card_Ico, sub_zero, Int.toNat_natCast] using h1
    have hcR : (OAI.LargePrimeGaps.qax H p : ℝ) ≤ p := by exact_mod_cast hc
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact sub_nonneg.mpr ((div_le_one hp0).mpr hcR)
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact pow_nonneg (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1]) _

lemma singNat_nonneg (S : Finset ℕ) : 0 ≤ singNat S :=
  tprod_nonneg fun p => qR_nonneg _ p.property

lemma powersetCard_singular_sum_eq (k h : ℕ) :
    (∑ n ∈ OAI.LargePrimeGaps.qh (h := h) (fun _ : Fin k => (1 : ℤ)),
      OAI.LargePrimeGaps.qay (Finset.univ.image (OAI.LargePrimeGaps.qt (fun _ : Fin k => (1 : ℤ)) n))) =
    (k.factorial : ℝ) * ∑ S ∈ (Finset.Icc 1 h).powersetCard k, singNat S := by
  classical
  let a0 : Fin k → ℤ := fun _ => 1
  let B := OAI.LargePrimeGaps.qh (h := h) a0
  let Φ : (Fin k → Fin h) → Finset ℕ := fun n => Finset.univ.image (fun i => (n i : ℕ) + 1)
  have hmaps : ∀ n ∈ B, Φ n ∈ (Finset.Icc 1 h).powersetCard k := by
    intro n hn
    have hinjZ : Function.Injective (OAI.LargePrimeGaps.qt a0 n) := (Finset.mem_filter.mp hn).2
    have hinjN : Function.Injective (fun i : Fin k => (n i : ℕ) + 1) := by
      intro i j hij
      have hval : (n i : ℕ) = (n j : ℕ) := Nat.add_right_cancel hij
      exact hinjZ (by simp [OAI.LargePrimeGaps.qt, a0, hval])
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, by have := (n i).isLt; omega⟩
    · rw [Finset.card_image_of_injective _ hinjN, Finset.card_univ, Fintype.card_fin]
  have himg_eq : ∀ n : Fin k → Fin h,
      Finset.univ.image (OAI.LargePrimeGaps.qt a0 n) = (Φ n).image Nat.cast := by
    intro n
    ext z
    simp only [Φ, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      OAI.LargePrimeGaps.qt, a0]
    constructor <;> (rintro ⟨i, rfl⟩; refine ⟨i, ?_⟩; push_cast; ring)
  have hfib_card : ∀ S ∈ (Finset.Icc 1 h).powersetCard k,
      (B.filter (fun n => Φ n = S)).card = k.factorial := by
    intro S hS
    obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
    let iso : Fin k ≃o S := S.orderIsoOfFin hS_card
    have hh_pos_of_mem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ h := fun x hx => Finset.mem_Icc.mp (hS_sub hx)
    let ψ : Equiv.Perm (Fin k) → (Fin k → Fin h) := fun σ i =>
      ⟨(iso (σ i)).1 - 1, by
        have := hh_pos_of_mem (iso (σ i)).1 (iso (σ i)).2
        omega⟩
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_perm]
    symm
    refine Finset.card_bij (fun σ _ => ψ σ) ?_ ?_ ?_
    · intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i j hij
        dsimp [OAI.LargePrimeGaps.qt, a0, ψ] at hij
        have h1 := hh_pos_of_mem (iso (σ i)).1 (iso (σ i)).2
        have h2 := hh_pos_of_mem (iso (σ j)).1 (iso (σ j)).2
        have heq_val : (iso (σ i)).1 = (iso (σ j)).1 := by omega
        exact σ.injective (iso.injective (Subtype.ext heq_val))
      · ext x
        simp only [Φ, ψ, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have h1 := hh_pos_of_mem (iso (σ i)).1 (iso (σ i)).2
          have heq : (iso (σ i)).1 - 1 + 1 = (iso (σ i)).1 := by omega
          rw [heq]
          exact (iso (σ i)).2
        · intro hxS
          let j : Fin k := σ.symm (iso.symm ⟨x, hxS⟩)
          refine ⟨j, ?_⟩
          have hj_eq : iso (σ j) = ⟨x, hxS⟩ := by simp [j]
          have h1 := hh_pos_of_mem x hxS
          rw [hj_eq]
          dsimp
          omega
    · intro σ₁ _ σ₂ _ hψ
      apply Equiv.ext
      intro i
      have hi := congrFun hψ i
      have hi' : ((ψ σ₁ i : Fin h) : ℕ) = (ψ σ₂ i : ℕ) := congrArg Fin.val hi
      dsimp [ψ] at hi'
      have h1 := hh_pos_of_mem (iso (σ₁ i)).1 (iso (σ₁ i)).2
      have h2 := hh_pos_of_mem (iso (σ₂ i)).1 (iso (σ₂ i)).2
      have heq_val : (iso (σ₁ i)).1 = (iso (σ₂ i)).1 := by omega
      exact iso.injective (Subtype.ext heq_val)
    · intro n hn
      obtain ⟨hnB, hnΦ⟩ := Finset.mem_filter.mp hn
      have hinjZ : Function.Injective (OAI.LargePrimeGaps.qt a0 n) := (Finset.mem_filter.mp hnB).2
      have hinjN : Function.Injective (fun i : Fin k => (n i : ℕ) + 1) := by
        intro i j hij
        have hval : (n i : ℕ) = (n j : ℕ) := Nat.add_right_cancel hij
        exact hinjZ (by simp [OAI.LargePrimeGaps.qt, a0, hval])
      let g : Fin k → S := fun i => ⟨(n i : ℕ) + 1, by
        rw [← hnΦ]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have hginj : Function.Injective g := fun i j hij => hinjN (congrArg Subtype.val hij)
      have hcard_eq : Fintype.card (Fin k) = Fintype.card S := by
        rw [Fintype.card_fin, Fintype.card_coe, hS_card]
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩
      let σ : Equiv.Perm (Fin k) := (Equiv.ofBijective g hg_bij).trans iso.toEquiv.symm
      refine ⟨σ, Finset.mem_univ σ, ?_⟩
      funext i
      apply Fin.ext
      dsimp [ψ, σ]
      have hiso : iso (iso.symm (g i)) = g i := iso.apply_symm_apply (g i)
      change (iso (iso.symm (g i))).1 - 1 = (n i : ℕ)
      rw [hiso]
      dsimp [g]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcongr : ∑ x ∈ B.filter (fun n => Φ n = S),
      OAI.LargePrimeGaps.qay (Finset.univ.image (OAI.LargePrimeGaps.qt a0 x)) =
      ∑ _x ∈ B.filter (fun n => Φ n = S), singNat S := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [himg_eq x, (Finset.mem_filter.mp hx).2]
    rfl
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfib_card S hS]

theorem tendsto_powersetCard_singular_mean {k : ℕ} (_hk : 0 < k) :
    Tendsto (fun h : ℕ => ((k.factorial : ℝ) / (h : ℝ) ^ k) *
      ∑ S ∈ (Finset.Icc 1 h).powersetCard k, singNat S) atTop (𝓝 1) := by
  have herr := OAI.LargePrimeGaps.qjI k (K := 1) zero_lt_one
  have hbd := OAI.LargePrimeGaps.qgg k (K := 1) zero_lt_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbd, herr.eventually (Iio_mem_nhds hε), eventually_ge_atTop 1] with h hbd_h herr_h _hh1
  have hd : OAI.LargePrimeGaps.qcs (h := h) (fun _ : Fin k => (1 : ℤ)) (1 * h) := by
    intro n i j
    dsimp [OAI.LargePrimeGaps.qt]
    have hi := (n i).isLt
    have hj := (n j).isLt
    omega
  have h1 := hbd_h (fun _ => 1) hd
  rw [Real.dist_eq]
  have heq : ((k.factorial : ℝ) / (h : ℝ) ^ k) *
      (∑ S ∈ (Finset.Icc 1 h).powersetCard k, singNat S) =
      OAI.LargePrimeGaps.qaH (h := h) (fun _ : Fin k => (1 : ℤ)) := by
    unfold OAI.LargePrimeGaps.qaH
    rw [powersetCard_singular_sum_eq k h]
    ring
  rw [heq]
  exact lt_of_le_of_lt h1 herr_h

end GPYH1

namespace GPYH1

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

def nuNat (S : Finset ℕ) (p : ℕ) : ℕ :=
  (S.image (fun a => a % p)).card

def nuProd (S : Finset ℕ) (D : ℕ) : ℕ :=
  ∏ p ∈ D.primeFactors, nuNat S p

lemma nuNat_le_card (S : Finset ℕ) (p : ℕ) : nuNat S p ≤ S.card :=
  Finset.card_image_le

lemma mod_prime_solutions_card (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ((Finset.range p).filter (fun r => p ∣ ∏ a ∈ S, (r + a))).card = nuNat S p := by
  classical
  have hiff : ∀ r < p, (p ∣ ∏ a ∈ S, (r + a)) ↔ ∃ b ∈ S.image (fun a => a % p), r = (p - b) % p := by
    intro r hr
    rw [hp.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨a, haS, hdvd⟩
      refine ⟨a % p, Finset.mem_image_of_mem _ haS, ?_⟩
      set b := a % p
      have h1 : (r + b) % p = 0 := by
        have h0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
        rw [Nat.add_mod, Nat.mod_eq_of_lt hr] at h0
        exact h0
      have hb_lt : b < p := Nat.mod_lt a hp.pos
      by_cases hb0 : b = 0
      · rw [hb0, Nat.sub_zero, Nat.mod_self]
        rw [hb0, add_zero, Nat.mod_eq_of_lt hr] at h1
        exact h1
      · have hpb : p - b < p := by omega
        rw [Nat.mod_eq_of_lt hpb]
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h1
        have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
        have hq2 : q < 2 := by
          by_contra hge
          have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega)
          omega
        have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at hq
        omega
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨a, haS, Nat.dvd_of_mod_eq_zero ?_⟩
      set u := a % p
      have hu_lt : u < p := Nat.mod_lt a hp.pos
      rw [Nat.add_mod, Nat.mod_mod]
      by_cases hu0 : u = 0
      · simp [u, hu0]
      · have hpu : p - u < p := by omega
        rw [Nat.mod_eq_of_lt hpu]
        have : p - u + u = p := by omega
        rw [this, Nat.mod_self]
  symm
  refine Finset.card_bij (fun b _ => (p - b) % p) ?_ ?_ ?_
  · intro b hb
    have hlt : (p - b) % p < p := Nat.mod_lt _ hp.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (hiff _ hlt).mpr ⟨b, hb, rfl⟩⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hb₂
    set u₁ := a₁ % p
    set u₂ := a₂ % p
    have h1 : u₁ < p := Nat.mod_lt a₁ hp.pos
    have h2 : u₂ < p := Nat.mod_lt a₂ hp.pos
    by_cases z1 : u₁ = 0 <;> by_cases z2 : u₂ = 0
    · omega
    · have hp2 : p - u₂ < p := by omega
      rw [z1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hp2] at heq; omega
    · have hp1 : p - u₁ < p := by omega
      rw [z2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hp1] at heq; omega
    · have hp1 : p - u₁ < p := by omega
      have hp2 : p - u₂ < p := by omega
      rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2] at heq; omega
  · intro r hr
    obtain ⟨hr_lt, hdvd⟩ := Finset.mem_filter.mp hr
    obtain ⟨b, hb, rfl⟩ := (hiff r (Finset.mem_range.mp hr_lt)).mp hdvd
    exact ⟨b, hb, rfl⟩

lemma prod_add_mod_eq (S : Finset ℕ) (m : ℕ) (x : ℕ) :
    (∏ a ∈ S, (x + a)) % m = (∏ a ∈ S, (x % m + a)) % m := by
  classical
  have h : x ≡ x % m [MOD m] := (Nat.mod_modEq x m).symm
  have hprod : (∏ a ∈ S, (x + a)) ≡ (∏ a ∈ S, (x % m + a)) [MOD m] := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (h.add_right a).mul ih
  exact hprod

lemma dvd_prod_add_mod_iff (S : Finset ℕ) (m x : ℕ) :
    m ∣ ∏ a ∈ S, (x + a) ↔ m ∣ ∏ a ∈ S, (x % m + a) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, prod_add_mod_eq]

lemma crt_solutions_mul (S : Finset ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    ((Finset.range (m * n)).filter (fun c => m * n ∣ ∏ a ∈ S, (c + a))).card =
    ((Finset.range m).filter (fun c => m ∣ ∏ a ∈ S, (c + a))).card *
    ((Finset.range n).filter (fun c => n ∣ ∏ a ∈ S, (c + a))).card := by
  classical
  rw [← Finset.card_product]
  have hinj : Set.InjOn (fun c : ℕ => (c % m, c % n)) ↑(Finset.range (m * n)) := by
    intro x hx y hy heq
    have hx_lt : x < m * n := Finset.mem_range.mp (Finset.mem_coe.mp hx)
    have hy_lt : y < m * n := Finset.mem_range.mp (Finset.mem_coe.mp hy)
    have hxm : x ≡ y [MOD m] := Prod.mk.inj heq |>.1
    have hxn : x ≡ y [MOD n] := Prod.mk.inj heq |>.2
    wlog hle : x ≤ y generalizing x y
    · exact (this hy hx heq.symm hy_lt hx_lt hxm.symm hxn.symm (by omega)).symm
    have hdm : m ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hxm
    have hdn : n ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hxn
    have hdmn : m * n ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd hdm hdn
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdmn (by omega)
    omega
  have hmaps_all : Set.MapsTo (fun c : ℕ => (c % m, c % n)) ↑(Finset.range (m * n))
      ↑(Finset.range m ×ˢ Finset.range n) := by
    intro c _
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hm),
      Finset.mem_range.mpr (Nat.mod_lt c hn)⟩)
  have hsurj : Set.SurjOn (fun c : ℕ => (c % m, c % n)) ↑(Finset.range (m * n))
      ↑(Finset.range m ×ˢ Finset.range n) := by
    apply Finset.surjOn_of_injOn_of_card_le _ hmaps_all hinj
    simp [Finset.card_product]
  refine Finset.card_bij (fun c _ => (c % m, c % n)) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc_lt, hdvd⟩ := Finset.mem_filter.mp hc
    have hdm : m ∣ ∏ a ∈ S, (c % m + a) :=
      (dvd_prod_add_mod_iff S m c).mp (dvd_trans ⟨n, rfl⟩ hdvd)
    have hdn : n ∣ ∏ a ∈ S, (c % n + a) :=
      (dvd_prod_add_mod_iff S n c).mp (dvd_trans ⟨m, mul_comm m n⟩ hdvd)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hm), hdm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hn), hdn⟩⟩
  · intro x hx y hy heq
    exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) heq
  · intro pr hpr
    obtain ⟨hpr1, hpr2⟩ := Finset.mem_product.mp hpr
    obtain ⟨h1_lt, hd1⟩ := Finset.mem_filter.mp hpr1
    obtain ⟨h2_lt, hd2⟩ := Finset.mem_filter.mp hpr2
    obtain ⟨c, hc_mem, hceq⟩ := hsurj (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h1_lt, h2_lt⟩))
    have hc1 : c % m = pr.1 := Prod.mk.inj hceq |>.1
    have hc2 : c % n = pr.2 := Prod.mk.inj hceq |>.2
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hc_mem, ?_⟩, hceq⟩
    apply hcop.mul_dvd_of_dvd_of_dvd
    · rw [dvd_prod_add_mod_iff, hc1]; exact hd1
    · rw [dvd_prod_add_mod_iff, hc2]; exact hd2

lemma squarefree_solutions_card (S : Finset ℕ) {D : ℕ} (hD : Squarefree D) :
    ((Finset.range D).filter (fun c => D ∣ ∏ a ∈ S, (c + a))).card = nuProd S D := by
  classical
  have hprod : ∏ p ∈ D.primeFactors, p = D := Nat.prod_primeFactors_of_squarefree hD
  unfold nuProd
  conv_lhs => rw [← hprod]
  suffices ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ((Finset.range (∏ p ∈ P, p)).filter (fun c => (∏ p ∈ P, p) ∣ ∏ a ∈ S, (c + a))).card =
      ∏ p ∈ P, nuNat S p by
    exact this D.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  intro P
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    intro hPs
    have hpP := hPs p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hPs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpP (hsP q hq)).mpr (fun e => hp (e ▸ hq))
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hsP q hq).pos
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      crt_solutions_mul S hpP.pos hs_pos hcop, mod_prime_solutions_card S hpP, ih hsP]

lemma range_residue_count_approx (M : ℕ) {D c : ℕ} (hD : 0 < D) (hc : c < D) :
    |(((Finset.range M).filter (fun m => m % D = c)).card : ℝ) - (M : ℝ) / D| ≤ 1 := by
  classical
  have hlo : M / D ≤ ((Finset.range M).filter (fun m => m % D = c)).card := by
    rw [← Finset.card_range (M / D)]
    refine Finset.card_le_card_of_injOn (fun q => D * q + c) ?_ ?_
    · intro q hq
      have hq' : q < M / D := Finset.mem_range.mp (Finset.mem_coe.mp hq)
      have hd : D * (M / D) ≤ M := Nat.mul_div_le M D
      have hstep : D * q + D ≤ D * (M / D) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left D (Nat.succ_le_of_lt hq')
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
      · dsimp; omega
      · simp [Nat.add_mod, Nat.mod_eq_of_lt hc]
    · intro q₁ _ q₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_right_cancel heq)
  have hhi : ((Finset.range M).filter (fun m => m % D = c)).card ≤ M / D + 1 := by
    rw [← Finset.card_range (M / D + 1)]
    refine Finset.card_le_card_of_injOn (fun m => m / D) ?_ ?_
    · intro m hm
      have hm' : m < M := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1
      have : m / D ≤ M / D := Nat.div_le_div_right hm'.le
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
      dsimp; omega
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Nat.div_add_mod m₁ D
      have h2 := Nat.div_add_mod m₂ D
      have r1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
      have r2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
      dsimp at heq
      rw [heq, r1] at h1
      rw [r2] at h2
      omega
  have hdiv_eq : ((M / D : ℕ) : ℝ) * D + (M % D : ℕ) = M := by
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_add_mod M D)
  have hrem_lt : ((M % D : ℕ) : ℝ) < D := by exact_mod_cast Nat.mod_lt M hD
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hloR : (M : ℝ) / D - 1 ≤ ((M / D : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hDR]; linarith
  have hhiR : ((M / D + 1 : ℕ) : ℝ) ≤ (M : ℝ) / D + 1 := by
    push_cast
    have : ((M / D : ℕ) : ℝ) ≤ (M : ℝ) / D := by
      rw [le_div_iff₀ hDR]
      have : (0 : ℝ) ≤ (M % D : ℕ) := Nat.cast_nonneg _
      linarith
    linarith
  have hc_lo : ((M / D : ℕ) : ℝ) ≤ (((Finset.range M).filter (fun m => m % D = c)).card : ℝ) := by
    exact_mod_cast hlo
  have hc_hi : (((Finset.range M).filter (fun m => m % D = c)).card : ℝ) ≤ ((M / D + 1 : ℕ) : ℝ) := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

lemma interval_residue_count_approx (N : ℕ) {D c : ℕ} (hD : 0 < D) (hc : c < D) :
    |(((Finset.Ioc N (2 * N)).filter (fun n => n % D = c)).card : ℝ) - (N : ℝ) / D| ≤ 2 := by
  classical
  let A := (Finset.range (2 * N + 1)).filter (fun n => n % D = c)
  let B := (Finset.range (N + 1)).filter (fun n => n % D = c)
  have hsub : B ⊆ A := by
    intro n hn
    obtain ⟨hn_lt, hmod⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hn_lt; omega), hmod⟩
  have hdiff : (Finset.Ioc N (2 * N)).filter (fun n => n % D = c) = A \ B := by
    ext n
    simp only [A, B, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hmod⟩; exact ⟨⟨by omega, hmod⟩, fun h => by omega⟩
    · rintro ⟨⟨h2, hmod⟩, hnot⟩
      have h1 : N < n := by by_contra hle; exact hnot ⟨by omega, hmod⟩
      exact ⟨⟨h1, by omega⟩, hmod⟩
  have hcard : (((Finset.Ioc N (2 * N)).filter (fun n => n % D = c)).card : ℝ) = (A.card : ℝ) - (B.card : ℝ) := by
    rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hcard]
  have hA := range_residue_count_approx (2 * N + 1) hD hc
  have hB := range_residue_count_approx (N + 1) hD hc
  have heq : ((A.card : ℝ) - (B.card : ℝ)) - (N : ℝ) / D =
      ((A.card : ℝ) - ((2 * N + 1 : ℕ) : ℝ) / D) - ((B.card : ℝ) - ((N + 1 : ℕ) : ℝ) / D) := by
    push_cast; ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

lemma sifted_interval_approx (S : Finset ℕ) (N : ℕ) {D : ℕ} (hD : Squarefree D) :
    |(((Finset.Ioc N (2 * N)).filter (fun n => D ∣ ∏ a ∈ S, (n + a))).card : ℝ) -
      (N : ℝ) * (nuProd S D : ℝ) / D| ≤ 2 * (nuProd S D : ℝ) := by
  classical
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
  let Ω := (Finset.range D).filter (fun c => D ∣ ∏ a ∈ S, (c + a))
  have hΩ_card : Ω.card = nuProd S D := squarefree_solutions_card S hD
  have hpart : ((Finset.Ioc N (2 * N)).filter (fun n => D ∣ ∏ a ∈ S, (n + a))).card =
      ∑ c ∈ Ω, ((Finset.Ioc N (2 * N)).filter (fun n => n % D = c)).card := by
    have hmaps : ∀ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => D ∣ ∏ a ∈ S, (n + a)),
        n % D ∈ Ω := by
      intro n hn
      obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hDpos),
        (dvd_prod_add_mod_iff S D n).mp hdvd⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    congr 1
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnI, _⟩, rfl⟩; exact ⟨hnI, rfl⟩
    · rintro ⟨hnI, rfl⟩
      exact ⟨⟨hnI, (dvd_prod_add_mod_iff S D n).mpr (Finset.mem_filter.mp hc).2⟩, rfl⟩
  rw [hpart, Nat.cast_sum, ← hΩ_card]
  have hmain : (N : ℝ) * (Ω.card : ℝ) / D = ∑ _c ∈ Ω, (N : ℝ) / D := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ c ∈ Ω, ((((Finset.Ioc N (2 * N)).filter (fun n => n % D = c)).card : ℝ) - (N : ℝ) / D)|
      ≤ ∑ c ∈ Ω, |(((Finset.Ioc N (2 * N)).filter (fun n => n % D = c)).card : ℝ) - (N : ℝ) / D| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Ω, (2 : ℝ) := Finset.sum_le_sum fun c hc =>
        interval_residue_count_approx N hDpos (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
    _ = 2 * (Ω.card : ℝ) := by simp [mul_comm]

lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma one_le_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma nuProd_bound {k : ℕ} (hk : 0 < k) {S : Finset ℕ} (hS : S.card = k) {D : ℕ} (hD : Squarefree D) :
    (nuProd S D : ℝ) ≤ (k ^ (k ^ 4) : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  unfold nuProd
  rw [Nat.cast_prod]
  let P_small := D.primeFactors.filter (fun p => p < k ^ 4)
  let P_large := D.primeFactors.filter (fun p => ¬ p < k ^ 4)
  rw [← Finset.prod_filter_mul_prod_filter_not D.primeFactors (fun p => p < k ^ 4)]
  have h1 : (∏ p ∈ P_small, (nuNat S p : ℝ)) ≤ (k : ℝ) ^ (k ^ 4) := by
    have hsub : P_small ⊆ Finset.range (k ^ 4) := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hcard : P_small.card ≤ k ^ 4 := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    calc (∏ p ∈ P_small, (nuNat S p : ℝ))
        ≤ ∏ _p ∈ P_small, (k : ℝ) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
            (fun p _ => by exact_mod_cast (hS ▸ nuNat_le_card S p))
      _ = (k : ℝ) ^ P_small.card := by simp
      _ ≤ (k : ℝ) ^ (k ^ 4) := by exact_mod_cast Nat.pow_le_pow_right hk hcard
  have h2 : (∏ p ∈ P_large, (nuNat S p : ℝ)) ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
    calc (∏ p ∈ P_large, (nuNat S p : ℝ))
        ≤ ∏ p ∈ P_large, (p : ℝ) ^ (1 / 4 : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
          have hp_ge : k ^ 4 ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
          have hnu : (nuNat S p : ℝ) ≤ k := by exact_mod_cast (hS ▸ nuNat_le_card S p)
          have hk_rpow : (k : ℝ) = ((k : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
            norm_num
          have hle : ((k : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
            exact_mod_cast hp_ge
          linarith
      _ ≤ ∏ p ∈ D.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Finset.prod_filter_mul_prod_filter_not D.primeFactors (fun p => ¬ p < k ^ 4)]
          have hone : 1 ≤ ∏ p ∈ D.primeFactors.filter (fun p => ¬¬p < k ^ 4), (p : ℝ) ^ (1 / 4 : ℝ) := by
            refine one_le_finset_prod_real _ _ fun p hp => ?_
            have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            exact Real.one_le_rpow (by exact_mod_cast hpP.one_le) (by norm_num)
          exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => by positivity) hone
      _ = (∏ p ∈ D.primeFactors, (p : ℝ)) ^ (1 / 4 : ℝ) :=
          (finset_prod_rpow_nonneg _ _ (fun _ _ => Nat.cast_nonneg _) (1 / 4 : ℝ)).symm
      _ = (D : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hD]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)

end GPYH1

namespace GPYH1

open Filter MeasureTheory Set
open scoped Topology FourierTransform

lemma integrableOn_pow_div_fac_exp_real {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k / (k.factorial : ℝ) * Real.exp (-σ * x)) (Ioi 0) := by
  set c : ℝ := σ / 2
  have hc : 0 < c := half_pos hσ
  have hdom : IntegrableOn (fun x : ℝ => c ^ (-(k : ℤ)) * Real.exp (-c * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _
  refine Integrable.mono' hdom (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  have hcx : 0 ≤ c * x := mul_nonneg hc.le hx0
  have hpow_le : (c * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * x) :=
    Real.pow_div_factorial_le_exp (x := c * x) hcx k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hx0 k) (Nat.cast_nonneg _)) (Real.exp_pos _).le)]
  have hc_pow : x ^ k / (k.factorial : ℝ) = c ^ (-(k : ℤ)) * ((c * x) ^ k / (k.factorial : ℝ)) := by
    rw [zpow_neg, zpow_natCast, mul_pow]
    have hcne : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
    field_simp
  rw [hc_pow]
  calc c ^ (-(k : ℤ)) * ((c * x) ^ k / (k.factorial : ℝ)) * Real.exp (-σ * x)
      ≤ c ^ (-(k : ℤ)) * Real.exp (c * x) * Real.exp (-σ * x) := by gcongr
    _ = c ^ (-(k : ℤ)) * (Real.exp (c * x) * Real.exp (-σ * x)) := by ring
    _ = c ^ (-(k : ℤ)) * Real.exp (-c * x) := by
        rw [← Real.exp_add]; congr 2; dsimp [c]; ring

lemma integrableOn_pow_div_fac_exp {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (((x ^ k / k.factorial : ℝ) : ℂ) * Complex.exp (-z * x))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_pow_div_fac_exp_real hz k)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    abs_of_nonneg (div_nonneg (pow_nonneg (le_of_lt hx) k) (Nat.cast_nonneg _))]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, le_refl]

/-- Laplace transform of `x^m / m! * exp(-z * x)` on `(0, ∞)` for `0 < z.re`. -/
lemma laplace_pow_div_factorial {z : ℂ} (hz : 0 < z.re) :
    ∀ m : ℕ, ∫ x in Ioi (0 : ℝ), (((x ^ m / m.factorial : ℝ) : ℂ) * Complex.exp (-z * x)) =
      1 / z ^ (m + 1) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  intro m
  induction m with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero,
      Complex.ofReal_one, one_mul, zero_add]
    simpa [one_div, neg_div] using integral_exp_mul_complex_Ioi (a := -z) (by simp [hz]) 0
  | succ m ih =>
    let F : ℝ → ℂ := fun t => -(((t ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ) * Complex.exp (-z * t)) / z
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F
        ((((x ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ) * Complex.exp (-z * x)) -
          (((x ^ m / m.factorial : ℝ) : ℂ) * Complex.exp (-z * x)) / z) x := by
      intro x _
      have hp_real : HasDerivAt (fun t : ℝ => t ^ (m + 1) / ((m + 1).factorial : ℝ))
          (x ^ m / (m.factorial : ℝ)) x := by
        have h1 := (hasDerivAt_pow (m + 1) x).div_const ((m + 1).factorial : ℝ)
        exact h1.congr_deriv (by
          simp only [Nat.add_sub_cancel]
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp)
      have hp : HasDerivAt (fun t : ℝ => ((t ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ))
          ((x ^ m / m.factorial : ℝ) : ℂ) x :=
        hp_real.ofReal_comp
      have he : HasDerivAt (fun t : ℝ => Complex.exp (-z * t)) (-z * Complex.exp (-z * x)) x := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)).cexp
        exact h1.congr_deriv (by simp [mul_comm])
      have hprod := ((hp.mul he).neg).div_const z
      exact hprod.congr_deriv (by field_simp; ring)
    have hint_m : ∀ k : ℕ, IntegrableOn (fun x : ℝ => (((x ^ k / k.factorial : ℝ) : ℂ) * Complex.exp (-z * x))) (Ioi 0) :=
      integrableOn_pow_div_fac_exp hz
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Tendsto (fun t : ℝ => (z.re * t) ^ (m + 1) * Real.exp (-(z.re * t))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp (tendsto_id.const_mul_atTop hz)
      have hscaled : Tendsto (fun t : ℝ => (z.re ^ (m + 1))⁻¹ / ((m + 1).factorial : ℝ) / ‖z‖ *
          ((z.re * t) ^ (m + 1) * Real.exp (-(z.re * t)))) atTop (𝓝 0) := by
        simpa using hreal.const_mul ((z.re ^ (m + 1))⁻¹ / ((m + 1).factorial : ℝ) / ‖z‖)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hscaled
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp [F]
      rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)), Complex.norm_exp]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, mul_pow]
      have hzre_ne : z.re ^ (m + 1) ≠ 0 := pow_ne_zero _ hz.ne'
      exact le_of_eq (by field_simp)
    have htotal := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((hint_m (m + 1)).sub ((hint_m m).div_const z)) htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, zero_sub, neg_zero, integral_sub (hint_m (m + 1)) ((hint_m m).div_const z),
      integral_div, ih, sub_eq_zero] at htotal
    rw [htotal]
    field_simp
    ring

/-- Perron integral on `Re(s) = σ > 0` for `m ≥ 1` via 1D Fourier inversion. -/
theorem perron_integral_eq {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    ((2 * Real.pi)⁻¹ : ℂ) * (∫ t : ℝ, Complex.exp (((σ : ℂ) + Complex.I * t) * Real.log y) /
        ((σ : ℂ) + Complex.I * t) ^ (m + 1)) =
      if 1 ≤ y then ((Real.log y ^ m / m.factorial : ℝ) : ℂ) else 0 := by
  let f : ℝ → ℂ := fun x => if 0 ≤ x then (((x ^ m / m.factorial : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * x)) else 0
  have hf_cont : Continuous f := by
    have hfeq_max : f = fun x : ℝ => (((max x 0 ^ m / m.factorial : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * x)) := by
      ext x; dsimp [f]
      by_cases hx : 0 ≤ x
      · rw [if_pos hx, max_eq_left hx]
      · rw [if_neg hx, max_eq_right (le_of_not_ge hx), zero_pow (by omega : m ≠ 0)]; simp
    rw [hfeq_max]
    fun_prop
  have hf_int : Integrable f volume := by
    have h1 : IntegrableOn (fun x : ℝ => (((x ^ m / m.factorial : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * x))) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_pow_div_fac_exp (by simp [hσ]) m
    have hfeq : f = (Ici (0 : ℝ)).indicator
        (fun x : ℝ => (((x ^ m / m.factorial : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * x))) := by
      ext x; simp [f, Set.indicator_apply]
    rwa [hfeq, integrable_indicator_iff measurableSet_Ici]
  have hfour_eq : ∀ ξ : ℝ, (𝓕 f) ξ = 1 / ((σ : ℂ) + 2 * Real.pi * Complex.I * ξ) ^ (m + 1) := by
    intro ξ
    rw [Real.fourier_eq']
    have hfeq : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • f v) =
        (Ici (0 : ℝ)).indicator (fun v : ℝ => (((v ^ m / m.factorial : ℝ) : ℂ) *
          Complex.exp (-((σ : ℂ) + 2 * Real.pi * Complex.I * ξ) * v))) := by
      ext v
      by_cases hv : 0 ≤ v
      · simp only [f, hv, ↓reduceIte, mem_Ici, Set.indicator_of_mem, smul_eq_mul, Real.inner_apply]
        rw [← mul_left_comm, ← Complex.exp_add]
        congr 2
        simp; ring
      · simp [f, hv]
    rw [hfeq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    refine laplace_pow_div_factorial ?_ m
    simp [hσ]
  have hfour_int : Integrable (𝓕 f) volume := by
    rw [funext hfour_eq]
    have hdom2 : Integrable (fun ξ : ℝ => σ ^ (-(m : ℤ) + 1) * (1 / (σ ^ 2 + (2 * Real.pi * ξ) ^ 2))) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h2 := (h1.comp_mul_left' (show 2 * Real.pi / σ ≠ 0 by positivity)).const_mul (σ ^ (-(m : ℤ) - 1))
      refine h2.congr (Eventually.of_forall fun ξ => ?_)
      dsimp
      have hσ0 : σ ≠ 0 := hσ.ne'
      have hsq : 1 + (2 * Real.pi / σ * ξ) ^ 2 = (σ ^ 2 + (2 * Real.pi * ξ) ^ 2) / σ ^ 2 := by
        field_simp
      rw [hsq, inv_div, show (-(m : ℤ) - 1 : ℤ) = (-(m : ℤ) + 1) - 2 by omega, zpow_sub₀ hσ0, zpow_two]
      field_simp
    refine Integrable.mono' hdom2 (Continuous.aestronglyMeasurable (by
      refine Continuous.div continuous_const (by fun_prop) fun ξ => ?_
      refine pow_ne_zero (m + 1) fun h0 => ?_
      have := congrArg Complex.re h0
      simp at this; linarith)) (Eventually.of_forall fun ξ => ?_)
    rw [norm_div, norm_one, norm_pow]
    set z : ℂ := (σ : ℂ) + 2 * Real.pi * Complex.I * ξ
    have hz_norm_ge : σ ≤ ‖z‖ := by
      have := Complex.re_le_norm z
      simpa [z] using this
    have hz_sq : ‖z‖ ^ 2 = σ ^ 2 + (2 * Real.pi * ξ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : z.re = σ := by simp [z]
      have him : z.im = 2 * Real.pi * ξ := by simp [z]
      rw [hre, him]; ring
    have hm_sub : m + 1 = 2 + (m - 1) := by omega
    rw [hm_sub, pow_add, hz_sq]
    have hpow_ge : σ ^ (m - 1) ≤ ‖z‖ ^ (m - 1) := pow_le_pow_left₀ hσ.le hz_norm_ge (m - 1)
    have hpow_z : σ ^ (-(m : ℤ) + 1) = (σ ^ (m - 1))⁻¹ := by
      have : (-(m : ℤ) + 1 : ℤ) = -((m - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow_z]
    have hpos1 : 0 < σ ^ 2 + (2 * Real.pi * ξ) ^ 2 := by positivity
    have hpos2 : 0 < σ ^ (m - 1) := pow_pos hσ _
    calc 1 / ((σ ^ 2 + (2 * Real.pi * ξ) ^ 2) * ‖z‖ ^ (m - 1))
        ≤ 1 / ((σ ^ 2 + (2 * Real.pi * ξ) ^ 2) * σ ^ (m - 1)) :=
          one_div_le_one_div_of_le (mul_pos hpos1 hpos2) (mul_le_mul_of_nonneg_left hpow_ge hpos1.le)
      _ = (σ ^ (m - 1))⁻¹ * (1 / (σ ^ 2 + (2 * Real.pi * ξ) ^ 2)) := by
          rw [one_div, mul_inv, one_div, mul_comm]
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hfour_int) (Real.log y)
  rw [Real.fourierInv_eq'] at hinv
  have hinv' : (∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * ↑(ξ * Real.log y) * Complex.I) • (𝓕 f) ξ) =
      f (Real.log y) := by
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp
    congr 2
    simp; ring
  have hsub_var : (∫ t : ℝ, Complex.exp (((σ : ℂ) + Complex.I * t) * Real.log y) /
      ((σ : ℂ) + Complex.I * t) ^ (m + 1)) =
      (2 * Real.pi : ℂ) * Complex.exp ((σ : ℂ) * Real.log y) *
        ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * ↑(ξ * Real.log y) * Complex.I) • (𝓕 f) ξ := by
    have hA : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => Complex.exp (((σ : ℂ) + Complex.I * t) * Real.log y) / ((σ : ℂ) + Complex.I * t) ^ (m + 1))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr hA), Complex.real_smul, Complex.ofReal_inv] at hcomp
    have hpull : (∫ x : ℝ, Complex.exp (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * x)) * ↑(Real.log y)) /
        ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * x)) ^ (m + 1)) =
        Complex.exp ((σ : ℂ) * Real.log y) *
          ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * ↑(ξ * Real.log y) * Complex.I) • (𝓕 f) ξ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp
      rw [hfour_eq ξ]
      have hexp : Complex.exp (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ)) * ↑(Real.log y)) =
          Complex.exp ((σ : ℂ) * Real.log y) * Complex.exp (2 * ↑Real.pi * ↑(ξ * Real.log y) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]
      have hden : (σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) = (σ : ℂ) + 2 * Real.pi * Complex.I * ξ := by
        push_cast; ring
      rw [hden]
      ring
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have hcomp' : (2 * Real.pi : ℂ) * (∫ x : ℝ, Complex.exp (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * x)) * ↑(Real.log y)) /
        ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * x)) ^ (m + 1)) =
        ∫ t : ℝ, Complex.exp (((σ : ℂ) + Complex.I * t) * Real.log y) / ((σ : ℂ) + Complex.I * t) ^ (m + 1) := by
      have hmul := congrArg (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) * z) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at hmul
      simpa [Complex.ofReal_mul] using hmul
    rw [← hcomp', hpull]
    ring
  rw [hsub_var, hinv']
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hcancel : ((2 * Real.pi)⁻¹ : ℂ) * ((2 * Real.pi : ℂ) * Complex.exp ((σ : ℂ) * Real.log y) * f (Real.log y)) =
      Complex.exp ((σ : ℂ) * Real.log y) * f (Real.log y) := by
    field_simp
  rw [hcancel]
  dsimp [f]
  by_cases hy1 : 1 ≤ y
  · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    rw [if_pos hlog_nn, if_pos hy1]
    calc Complex.exp ((σ : ℂ) * Real.log y) * (((Real.log y ^ m / m.factorial : ℝ) : ℂ) *
          Complex.exp (-(σ : ℂ) * Real.log y))
        = ((Real.log y ^ m / m.factorial : ℝ) : ℂ) *
            (Complex.exp ((σ : ℂ) * Real.log y) * Complex.exp (-(σ : ℂ) * Real.log y)) := by ring
      _ = ((Real.log y ^ m / m.factorial : ℝ) : ℂ) := by
          rw [← Complex.exp_add]; simp
  · have hlog_neg : ¬ 0 ≤ Real.log y := by
      push Not at hy1 ⊢
      exact Real.log_neg hy hy1
    rw [if_neg hlog_neg, if_neg hy1, mul_zero]

/-- Elementary Beta integral `∫_0^1 v^a * (1 - v)^b dv = a! * b! / (a + b + 1)!`. -/
lemma beta_integral_nat (a b : ℕ) :
    ∫ v in (0 : ℝ)..1, v ^ a * (1 - v) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : (a : ℝ) + 1 ≠ 0 := by positivity
    have : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    let F : ℝ → ℝ := fun v => v ^ (a + 1) * (1 - v) ^ (b + 1) / (a + 1 : ℝ)
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
        (v ^ a * (1 - v) ^ (b + 1) - ((b + 1 : ℝ) / (a + 1 : ℝ)) * (v ^ (a + 1) * (1 - v) ^ b)) v := by
      intro v _
      have h1 : HasDerivAt (fun t : ℝ => t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * v ^ a) v := hasDerivAt_pow (a + 1) v
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1)) (-(((b + 1 : ℕ) : ℝ) * (1 - v) ^ b)) v :=
        ((hasDerivAt_pow (b + 1) (1 - v)).comp v ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v))).congr_deriv (by
          simp only [Nat.add_sub_cancel]; ring)
      exact ((h1.mul h2).div_const (a + 1 : ℝ)).congr_deriv (by
        push_cast
        have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring)
    have hint1 : IntervalIntegrable (fun v : ℝ => v ^ a * (1 - v) ^ (b + 1)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hint2 : IntervalIntegrable (fun v : ℝ => ((b + 1 : ℝ) / (a + 1 : ℝ)) * (v ^ (a + 1) * (1 - v) ^ b)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have htot := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hF0 : F 0 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero a)]
    have hF1 : F 1 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero b)]
    rw [hF1, hF0, sub_zero, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, sub_eq_zero] at htot
    rw [htot, ih (a + 1)]
    have h1 : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfac : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- The 2D limiting Perron-Beta constant equals `choose (2*l) l / (k + 2*l)!`. -/
theorem double_perron_beta_const {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (((2 * Real.pi) ^ 2)⁻¹ : ℂ) *
      (∫ u₁ : ℝ, ∫ u₂ : ℝ,
        Complex.exp ((1 + Complex.I * u₁) + (1 + Complex.I * u₂)) /
          (((1 + Complex.I * u₁) + (1 + Complex.I * u₂)) ^ k *
            ((1 + Complex.I * u₁) * (1 + Complex.I * u₂)) ^ (l + 1))) =
      ((Nat.choose (2 * l) l : ℝ) / ((k + 2 * l).factorial : ℝ) : ℂ) := by
  let z : ℝ → ℂ := fun u => 1 + Complex.I * u
  have hk_sub : k - 1 + 1 = k := by omega
  have hschw : ∀ u₁ u₂ : ℝ, 1 / (z u₁ + z u₂) ^ k =
      ∫ v in Ioi (0 : ℝ), (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
        Complex.exp (-(z u₁ + z u₂) * v)) := by
    intro u₁ u₂
    have hre : 0 < (z u₁ + z u₂).re := by simp [z]
    conv_lhs => rw [← hk_sub]
    exact (laplace_pow_div_factorial hre (k - 1)).symm
  let K : ℝ → ℝ → ℂ := fun v u => Complex.exp (z u * (1 - v)) / (z u) ^ (l + 1)
  have hrew : ∀ u₁ u₂ : ℝ,
      Complex.exp (z u₁ + z u₂) / ((z u₁ + z u₂) ^ k * (z u₁ * z u₂) ^ (l + 1)) =
      ∫ v in Ioi (0 : ℝ), (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * K v u₁ * K v u₂) := by
    intro u₁ u₂
    have heq : Complex.exp (z u₁ + z u₂) / ((z u₁ + z u₂) ^ k * (z u₁ * z u₂) ^ (l + 1)) =
        (Complex.exp (z u₁ + z u₂) / (z u₁ * z u₂) ^ (l + 1)) * (1 / (z u₁ + z u₂) ^ k) := by
      ring
    rw [heq, hschw u₁ u₂, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    dsimp [K]
    have hexp : Complex.exp (z u₁ * (1 - v)) * Complex.exp (z u₂ * (1 - v)) =
        Complex.exp (z u₁ + z u₂) * Complex.exp (-(z u₁ + z u₂) * v) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hmul : (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
        (Complex.exp (z u₁ * (1 - v)) / z u₁ ^ (l + 1)) *
        (Complex.exp (z u₂ * (1 - v)) / z u₂ ^ (l + 1))) =
        (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
          (Complex.exp (z u₁ * (1 - v)) * Complex.exp (z u₂ * (1 - v)))) /
          ((z u₁ * z u₂) ^ (l + 1)) := by
      rw [mul_pow]; ring
    rw [hmul, hexp]; ring
  have hK_norm : ∀ v u : ℝ, ‖K v u‖ ≤ Real.exp (1 - v) * (1 + u ^ 2)⁻¹ := by
    intro v u
    dsimp [K]
    rw [norm_div, Complex.norm_exp, norm_pow]
    have hre : (z u * (1 - (v : ℂ))).re = 1 - v := by simp [z]
    rw [hre]
    have hznorm : ‖z u‖ ^ 2 = 1 + u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hr : (z u).re = 1 := by simp [z]
      have hi : (z u).im = u := by simp [z]
      rw [hr, hi]; ring
    have hge1 : 1 ≤ ‖z u‖ := by
      have := Complex.re_le_norm (z u)
      simpa [z] using this
    have hl_sub : l + 1 = 2 + (l - 1) := by omega
    rw [hl_sub, pow_add, hznorm]
    have hp : 1 ≤ ‖z u‖ ^ (l - 1) := one_le_pow₀ hge1
    calc Real.exp (1 - v) / ((1 + u ^ 2) * ‖z u‖ ^ (l - 1))
        ≤ Real.exp (1 - v) / ((1 + u ^ 2) * 1) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith)
      _ = Real.exp (1 - v) * (1 + u ^ 2)⁻¹ := by ring
  have hu_int : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hv_int : IntegrableOn (fun v : ℝ => v ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (2 - 2 * v)) (Ioi 0) := by
    have h1 : IntegrableOn (fun v : ℝ => Real.exp 2 * (v ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (-2 * v))) (Ioi 0) :=
      (integrableOn_pow_div_fac_exp_real (by norm_num : (0 : ℝ) < 2) (k - 1)).const_mul (Real.exp 2)
    refine h1.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp
    rw [show 2 - 2 * v = 2 + (-2 * v) by ring, Real.exp_add]
    ring
  let G : (ℝ × ℝ) → ℝ → ℂ := fun p v =>
    (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * K v p.1 * K v p.2)
  have hG_int_prod : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom_u : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) volume :=
      hu_int.mul_prod hu_int
    have hdom_all : Integrable (fun x : (ℝ × ℝ) × ℝ =>
        ((1 + x.1.1 ^ 2)⁻¹ * (1 + x.1.2 ^ 2)⁻¹) *
          (x.2 ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (2 - 2 * x.2)))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hdom_u.mul_prod hv_int
    refine Integrable.mono' hdom_all (Continuous.aestronglyMeasurable ?_) ?_
    · unfold Function.uncurry G K z
      refine Continuous.mul (Continuous.mul (by fun_prop) ?_) ?_
      · refine Continuous.div (by fun_prop) (by fun_prop) fun x => pow_ne_zero (l + 1) fun h0 => ?_
        have := congrArg Complex.re h0; simp at this
      · refine Continuous.div (by fun_prop) (by fun_prop) fun x => pow_ne_zero (l + 1) fun h0 => ?_
        have := congrArg Complex.re h0; simp at this
    · have hmeas_eq : (volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioi (0 : ℝ))) =
          ((volume : Measure (ℝ × ℝ)).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure (ℝ × ℝ))), Measure.prod_restrict,
          Measure.restrict_univ]
      rw [hmeas_eq]
      refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr (Eventually.of_forall fun x hx => ?_)
      have hv : 0 < x.2 := hx.2
      dsimp [Function.uncurry, G]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (pow_nonneg (le_of_lt hv) _) (Nat.cast_nonneg _))]
      calc (x.2 ^ (k - 1) / (k - 1).factorial) * ‖K x.2 x.1.1‖ * ‖K x.2 x.1.2‖
          ≤ (x.2 ^ (k - 1) / (k - 1).factorial) * (Real.exp (1 - x.2) * (1 + x.1.1 ^ 2)⁻¹) *
              (Real.exp (1 - x.2) * (1 + x.1.2 ^ 2)⁻¹) := by gcongr <;> exact hK_norm x.2 _
        _ = ((1 + x.1.1 ^ 2)⁻¹ * (1 + x.1.2 ^ 2)⁻¹) *
              (x.2 ^ (k - 1) / (k - 1).factorial * (Real.exp (1 - x.2) * Real.exp (1 - x.2))) := by ring
        _ = ((1 + x.1.1 ^ 2)⁻¹ * (1 + x.1.2 ^ 2)⁻¹) *
              (x.2 ^ (k - 1) / (k - 1).factorial * Real.exp (2 - 2 * x.2)) := by
              rw [← Real.exp_add]; congr 3; ring
  have h1 : (∫ u₁ : ℝ, ∫ u₂ : ℝ, ∫ v in Ioi (0 : ℝ), G (u₁, u₂) v) =
      ∫ p : ℝ × ℝ, ∫ v in Ioi (0 : ℝ), G p v :=
    (integral_prod (fun p => ∫ v in Ioi (0 : ℝ), G p v) hG_int_prod.integral_prod_left).symm
  change (((2 * Real.pi) ^ 2)⁻¹ : ℂ) *
      (∫ u₁ : ℝ, ∫ u₂ : ℝ, Complex.exp (z u₁ + z u₂) / ((z u₁ + z u₂) ^ k * (z u₁ * z u₂) ^ (l + 1))) = _
  simp_rw [hrew]
  change (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * (∫ u₁ : ℝ, ∫ u₂ : ℝ, ∫ v in Ioi (0 : ℝ), G (u₁, u₂) v) = _
  rw [h1, integral_integral_swap hG_int_prod]
  have hinner : ∀ v : ℝ, (∫ p : ℝ × ℝ, G p v) =
      (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * (∫ u : ℝ, K v u) * (∫ u : ℝ, K v u)) := by
    intro v
    have hp_eq : (fun p : ℝ × ℝ => G p v) =
        fun p : ℝ × ℝ => (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * K v p.1) * K v p.2 := by
      ext p; simp [G, mul_assoc]
    rw [Measure.volume_eq_prod, hp_eq, integral_prod_mul (fun u₁ : ℝ => (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * K v u₁))
      (fun u₂ : ℝ => K v u₂), integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ => hinner v), ← integral_const_mul]
  have hperron_v : ∀ v : ℝ, ((2 * Real.pi)⁻¹ : ℂ) * (∫ u : ℝ, K v u) =
      if v ≤ 1 then (((1 - v) ^ l / l.factorial : ℝ) : ℂ) else 0 := by
    intro v
    have hp := perron_integral_eq zero_lt_one hl (Real.exp_pos (1 - v))
    rw [Real.log_exp] at hp
    have hexp_le : (1 : ℝ) ≤ Real.exp (1 - v) ↔ v ≤ 1 := by
      rw [Real.one_le_exp_iff]; constructor <;> intro h <;> linarith
    simp only [hexp_le] at hp
    simpa [K, z] using hp
  have hrew_v : ∀ v ∈ Ioi (0 : ℝ),
      (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ((((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
        (∫ u : ℝ, K v u) * (∫ u : ℝ, K v u))) =
      if v ≤ 1 then (((v ^ (k - 1) / (k - 1).factorial * ((1 - v) ^ l / l.factorial) ^ 2 : ℝ) : ℂ)) else 0 := by
    intro v _
    have hsplit : (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ((((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
        (∫ u : ℝ, K v u) * (∫ u : ℝ, K v u))) =
        (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
          (((2 * Real.pi)⁻¹ : ℂ) * (∫ u : ℝ, K v u)) *
          (((2 * Real.pi)⁻¹ : ℂ) * (∫ u : ℝ, K v u))) := by
      push_cast; ring
    rw [hsplit, hperron_v v]
    split_ifs with hv1
    · push_cast; ring
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi hrew_v]
  have hind_eq : Set.EqOn (fun v : ℝ => if v ≤ 1 then (((v ^ (k - 1) / (k - 1).factorial *
      ((1 - v) ^ l / l.factorial) ^ 2 : ℝ) : ℂ)) else 0)
      ((Iic (1 : ℝ)).indicator (fun v : ℝ => (((v ^ (k - 1) / (k - 1).factorial *
      ((1 - v) ^ l / l.factorial) ^ 2 : ℝ) : ℂ)))) (Ioi 0) := by
    intro v _; simp [Set.indicator_apply]
  rw [setIntegral_congr_fun measurableSet_Ioi hind_eq, setIntegral_indicator measurableSet_Iic]
  have hinter : Ioi (0 : ℝ) ∩ Iic 1 = Ioc 0 1 := rfl
  rw [hinter, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal]
  congr 1
  have hpull_const : (∫ x in (0 : ℝ)..1, x ^ (k - 1) / ((k - 1).factorial : ℝ) *
      ((1 - x) ^ l / (l.factorial : ℝ)) ^ 2) =
      (1 / (((k - 1).factorial : ℝ) * (l.factorial : ℝ) ^ 2)) *
        ∫ x in (0 : ℝ)..1, x ^ (k - 1) * (1 - x) ^ (2 * l) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [div_pow, ← pow_mul, show l * 2 = 2 * l by ring]
    ring
  rw [hpull_const, beta_integral_nat (k - 1) (2 * l)]
  have hks : k - 1 + 2 * l + 1 = k + 2 * l := by omega
  rw [hks, Nat.choose_eq_factorial_div_factorial (Nat.le_mul_of_pos_left l zero_lt_two),
    show 2 * l - l = l by omega]
  have hdvd : l.factorial * l.factorial ∣ (2 * l).factorial := by
    simpa [show 2 * l - l = l by omega] using Nat.factorial_mul_factorial_dvd_factorial (Nat.le_mul_of_pos_left l zero_lt_two)
  rw [Nat.cast_div hdvd (by positivity), Nat.cast_mul]
  push_cast
  have h1 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (l.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((k + 2 * l).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  refine (div_eq_div_iff ?_ ?_).mpr ?_
  · simp [Nat.factorial_ne_zero]
  · simp [Nat.factorial_ne_zero]
  · ring

end GPYH1

namespace GPYH1

open Filter MeasureTheory Set Finset Asymptotics
open scoped Topology BigOperators

/-- Harmonic sum bound `∑_{n=1}^K 1/n ≤ 1 + log K` for `K ≥ 1`. -/
lemma sum_Icc_inv_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / n) ≤ 1 + Real.log K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hprev := ih hm1
    have hsplit : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 + 1 ∉ Finset.Icc 1 (m + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hpos2 : (0 : ℝ) < (m + 1 + 1 : ℕ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤
        Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
      have hdiff : ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Euler-Maclaurin tail representation of `riemannZeta w` for `1 < w.re` and `1 ≤ K`. -/
lemma zeta_tail_formula {w : ℂ} (hw : 1 < w.re) {K : ℕ} (hK : 1 ≤ K) :
    riemannZeta w = (∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w) +
      w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1) -
      (K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w) -
      w * ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw; linarith
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hw; simp at hw)
  let fK : ℕ → ℝ := fun n => if K < n then 1 else 0
  let gK : ℕ → ℂ := fun n => if n ≤ K then 1 else 0
  have hfK_nn : ∀ n, 0 ≤ fK n := fun n => by dsimp [fK]; split_ifs <;> norm_num
  have hfK_sum_le : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, fK k‖ ≤ 1 * ‖(n : ℝ) ^ (1 : ℝ)‖ := by
    intro n
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, fK k := Finset.sum_nonneg fun k _ => hfK_nn k
    have hle : ∑ k ∈ Finset.Icc 1 n, fK k ≤ n := by
      calc ∑ k ∈ Finset.Icc 1 n, fK k
          ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by dsimp [fK]; split_ifs <;> norm_num
        _ = n := by simp
    rw [Real.norm_of_nonneg hnn, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n), one_mul]
    exact hle
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, fK k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) :=
    IsBigO.of_bound 1 (Eventually.of_forall hfK_sum_le)
  have hL_int := LSeries_eq_mul_integral_of_nonneg fK zero_le_one hw hO hfK_nn
  have hzeta_L : riemannZeta w = LSeries (fun _ : ℕ => (1 : ℂ)) w := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw]
    exact LSeries_congr (fun {n} hn => by simp [ArithmeticFunction.zeta_apply, hn]) w
  have hgK_sum : LSeriesSummable gK w := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 K) fun n hn => ?_
    by_cases hn0 : n = 0
    · simp [LSeries.term, hn0]
    · have hgt : K < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨by omega, not_lt.mp hle⟩)
      simp [LSeries.term, hn0, gK, not_le.mpr hgt]
  have hfK_sum : LSeriesSummable (fun n => (fK n : ℂ)) w := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hw
    dsimp [fK]; split_ifs <;> simp
  have hsplit_zeta : riemannZeta w = (∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w) +
      LSeries (fun n => (fK n : ℂ)) w := by
    rw [hzeta_L]
    have hfun_eq : (fun _ : ℕ => (1 : ℂ)) = gK + (fun n => (fK n : ℂ)) := by
      ext n; dsimp [gK, fK]; by_cases h : n ≤ K
      · rw [if_pos h, if_neg (not_lt.mpr h)]; simp
      · rw [if_neg h, if_pos (not_le.mp h)]; simp
    rw [hfun_eq, LSeries_add hgK_sum hfK_sum]
    congr 1
    unfold LSeries
    rw [tsum_eq_sum (s := Finset.Icc 1 K)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      rw [LSeries.term_of_ne_zero hn0]
      simp [gK, hnK, one_div]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [LSeries.term, hn0]
      · have hgt : K < n := by
          by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨by omega, not_lt.mp hle⟩)
        simp [LSeries.term, hn0, gK, not_le.mpr hgt]
  let cK : ℝ := ((K + 1 : ℕ) : ℝ)
  have hcK_pos : 0 < cK := by dsimp [cK]; positivity
  have hcK_ge1 : (1 : ℝ) ≤ cK := by dsimp [cK]; exact_mod_cast (show 1 ≤ K + 1 by omega)
  let h_integrand : ℝ → ℂ := fun t => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (fK k : ℂ)) * (t : ℂ) ^ (-(w + 1))
  have hint_t1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-w)) (Ioi cK) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hcK_pos
  have hint_t2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(w + 1))) (Ioi cK) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hcK_pos
  have hint_fract : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Ioi cK) := by
    refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt (a := -(w + 1)) (by simp; linarith) hcK_pos) ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ hint_t2.aestronglyMeasurable
      exact (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le
  have h_eqOn_Ioi : EqOn h_integrand
      (fun t : ℝ => (t : ℂ) ^ (-w) - (K : ℂ) * (t : ℂ) ^ (-(w + 1)) -
        ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Ioi cK) := by
    intro t ht
    have ht_gt : ((K + 1 : ℕ) : ℝ) < t := ht
    have ht0 : 0 < t := hcK_pos.trans ht_gt
    have hfl_ge : K + 1 ≤ ⌊t⌋₊ := Nat.le_floor ht_gt.le
    have hsum_eq : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (fK k : ℂ) = ((⌊t⌋₊ - K : ℕ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      have hfilt : (Finset.Icc 1 ⌊t⌋₊).filter (fun k => K < k) = Finset.Ioc K ⌊t⌋₊ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hreal_sum : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, fK k = ((⌊t⌋₊ - K : ℕ) : ℝ) := by
        simp only [fK, Finset.sum_boole, hfilt, Nat.card_Ioc]
      exact_mod_cast hreal_sum
    have hfloor_real : ((⌊t⌋₊ - K : ℕ) : ℂ) = (t : ℂ) - (K : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      have h1 : ((⌊t⌋₊ - K : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) - (K : ℝ) := Nat.cast_sub (by omega)
      have h2 : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
        have hf_int : ⌊t⌋ = (⌊t⌋₊ : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le ht0.le, by exact_mod_cast Nat.lt_floor_add_one t⟩
        have hf : (⌊t⌋ : ℝ) = (⌊t⌋₊ : ℝ) := by exact_mod_cast hf_int
        linarith [Int.fract_add_floor t]
      have h3 : ((⌊t⌋₊ - K : ℕ) : ℝ) = t - K - Int.fract t := by linarith
      exact_mod_cast h3
    have hcpow_mul : (t : ℂ) * (t : ℂ) ^ (-(w + 1)) = (t : ℂ) ^ (-w) := by
      have h1 : (t : ℂ) * (t : ℂ) ^ (-(w + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
        rw [Complex.cpow_one]
      rw [h1, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      congr 1; ring
    dsimp [h_integrand]
    rw [hsum_eq, hfloor_real, sub_mul, sub_mul, hcpow_mul]
  have hint_cK : IntegrableOn h_integrand (Ioi cK) :=
    ((hint_t1.sub (hint_t2.const_mul (K : ℂ))).sub hint_fract).congr_fun h_eqOn_Ioi.symm measurableSet_Ioi
  have hzero_Ioo : EqOn h_integrand 0 (Ioo (1 : ℝ) cK) := by
    intro t ⟨ht1, htcK⟩
    have hfl_lt : ⌊t⌋₊ < K + 1 := (Nat.floor_lt (by linarith)).mpr htcK
    have hsum0 : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (fK k : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_le : k ≤ K := by have := (Finset.mem_Icc.mp hk).2; omega
      simp [fK, not_lt.mpr hk_le]
    simp [h_integrand, hsum0]
  have hint_Ioc : IntegrableOn h_integrand (Ioc (1 : ℝ) cK) :=
    (integrableOn_zero.congr_fun hzero_Ioo.symm measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hsplit_Ioi : Ioi (1 : ℝ) = Ioc (1 : ℝ) cK ∪ Ioi cK := (Ioc_union_Ioi_eq_Ioi hcK_ge1).symm
  have hdisj : Disjoint (Ioc (1 : ℝ) cK) (Ioi cK) := Ioc_disjoint_Ioi_same
  have hint_split : ∫ t in Ioi (1 : ℝ), h_integrand t = ∫ t in Ioi cK, h_integrand t := by
    rw [hsplit_Ioi, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_cK]
    have h0_Ioc : ∫ t in Ioc (1 : ℝ) cK, h_integrand t = 0 := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hzero_Ioo]
      simp
    rw [h0_Ioc, zero_add]
  change LSeries (fun n => (fK n : ℂ)) w = w * ∫ t in Ioi (1 : ℝ), h_integrand t at hL_int
  have hint_sub1 : ∫ t in Ioi cK, ((t : ℂ) ^ (-w) - (K : ℂ) * (t : ℂ) ^ (-(w + 1)) -
      ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) =
      (∫ t in Ioi cK, ((t : ℂ) ^ (-w) - (K : ℂ) * (t : ℂ) ^ (-(w + 1)))) -
      ∫ t in Ioi cK, ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) :=
    integral_sub (hint_t1.sub (hint_t2.const_mul (K : ℂ))) hint_fract
  have hint_sub2 : ∫ t in Ioi cK, ((t : ℂ) ^ (-w) - (K : ℂ) * (t : ℂ) ^ (-(w + 1))) =
      (∫ t in Ioi cK, (t : ℂ) ^ (-w)) - ∫ t in Ioi cK, (K : ℂ) * (t : ℂ) ^ (-(w + 1)) :=
    integral_sub hint_t1 (hint_t2.const_mul (K : ℂ))
  rw [hsplit_zeta, hL_int, hint_split, setIntegral_congr_fun measurableSet_Ioi h_eqOn_Ioi,
    hint_sub1, hint_sub2, integral_const_mul]
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) hcK_pos,
    integral_Ioi_cpow_of_lt (by simp; linarith) hcK_pos]
  have he1 : -w + 1 = 1 - w := by ring
  have he2 : -(w + 1) + 1 = -w := by ring
  rw [he1, he2]
  have hden1 : (1 - w) = -(w - 1) := by ring
  rw [hden1]
  dsimp only [cK]
  push_cast
  field_simp
  ring

/-- Norm difference of `x^(-w₁) - x^(-w₂)` for `x ≥ 1` and `w₁ = σ + I*τ`, `w₂ = σ₀ + I*τ` with `0 < σ ≤ σ₀`. -/
lemma norm_cpow_neg_sub_le {x σ σ₀ τ : ℝ} (hx : 1 ≤ x) (_hσ : 0 < σ) (hle : σ ≤ σ₀) :
    ‖(x : ℂ) ^ (-((σ : ℂ) + Complex.I * τ)) - (x : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * τ))‖ ≤
      x ^ (-σ) * (σ₀ - σ) * Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hδ : 0 ≤ σ₀ - σ := sub_nonneg.mpr hle
  let w₁ : ℂ := (σ : ℂ) + Complex.I * τ
  let w₂ : ℂ := (σ₀ : ℂ) + Complex.I * τ
  have hfac : (x : ℂ) ^ (-w₂) = (x : ℂ) ^ (-w₁) * (x : ℂ) ^ (-((σ₀ - σ : ℝ) : ℂ)) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
    congr 1; dsimp [w₁, w₂]; push_cast; ring
  rw [hfac, show (x : ℂ) ^ (-w₁) - (x : ℂ) ^ (-w₁) * (x : ℂ) ^ (-((σ₀ - σ : ℝ) : ℂ)) =
    (x : ℂ) ^ (-w₁) * (1 - (x : ℂ) ^ (-((σ₀ - σ : ℝ) : ℂ))) by ring, norm_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre1 : (-w₁).re = -σ := by simp [w₁]
  rw [hre1]
  have hreal_cpow : (1 : ℂ) - (x : ℂ) ^ (-((σ₀ - σ : ℝ) : ℂ)) = ((1 - x ^ (-(σ₀ - σ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx0.le, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hreal_cpow, Complex.norm_real, Real.norm_eq_abs]
  have hle1 : x ^ (-(σ₀ - σ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hδ)
  rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
  have hexp : 1 - x ^ (-(σ₀ - σ)) ≤ (σ₀ - σ) * Real.log x := by
    rw [Real.rpow_def_of_pos hx0]
    have h1 := Real.add_one_le_exp (Real.log x * -(σ₀ - σ))
    linarith
  calc x ^ (-σ) * (1 - x ^ (-(σ₀ - σ)))
      ≤ x ^ (-σ) * ((σ₀ - σ) * Real.log x) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = x ^ (-σ) * (σ₀ - σ) * Real.log x := by ring

/-- Integral `∫_{c}^∞ log t / t^2 dt = (1 + log c) / c` for `c ≥ 1`. -/
lemma integral_Ioi_log_div_sq {c : ℝ} (hc : 1 ≤ c) :
    ∫ t in Ioi c, Real.log t / t ^ 2 = (1 + Real.log c) / c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  let F : ℝ → ℝ := fun t => -(1 + Real.log t) / t
  have hderiv : ∀ t ∈ Ici c, HasDerivAt F (Real.log t / t ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := hc0.trans_le ht
    have h1 : HasDerivAt (fun x : ℝ => -(1 + Real.log x)) (-(0 + t⁻¹)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_log ht0.ne')).neg
    have h2 := h1.div (hasDerivAt_id t) ht0.ne'
    exact h2.congr_deriv (by dsimp; field_simp; ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (-1 : ℝ) / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h3 : Tendsto (fun t : ℝ => (-1 : ℝ) / t - Real.log t / t) atTop (𝓝 0) := by
      simpa using h1.sub h2
    refine h3.congr fun t => ?_
    dsimp [F]; ring
  have hint : IntegrableOn (fun t : ℝ => Real.log t / t ^ 2) (Ioi c) := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * t ^ (-(3 / 2 : ℝ))) (Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc0).const_mul 2
    refine Integrable.mono' hdom (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · refine ContinuousOn.div (Real.continuousOn_log.mono fun t ht => (hc0.trans ht).ne') (by fun_prop) fun t ht => ?_
      exact pow_ne_zero 2 (hc0.trans ht).ne'
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 ≤ t := hc.trans (le_of_lt ht)
      have ht0 : 0 < t := hc0.trans ht
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn (sq_nonneg t))]
      have hlog_half : Real.log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
        have hpos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht0 _
        have hl := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_rpow ht0] at hl
        linarith
      calc Real.log t / t ^ 2
          ≤ (2 * t ^ (1 / 2 : ℝ)) / t ^ (2 : ℝ) := by rw [Real.rpow_two]; gcongr
        _ = 2 * t ^ ((1 / 2 : ℝ) - 2) := by rw [mul_div_assoc, Real.rpow_sub ht0]
        _ = 2 * t ^ (-(3 / 2 : ℝ)) := by norm_num
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hres]
  dsimp [F]; ring

/-- Upper bound `‖riemannZeta (σ + I*τ)‖ ≤ 10 * log(|τ| + 4)` for `1 < σ ≤ 3` and `2 ≤ |τ|`. -/
lemma zeta_upper_large_im {σ τ : ℝ} (hσ1 : 1 < σ) (hσ3 : σ ≤ 3) (hτ : 2 ≤ |τ|) :
    ‖riemannZeta ((σ : ℂ) + Complex.I * τ)‖ ≤ 10 * Real.log (|τ| + 4) := by
  let w : ℂ := (σ : ℂ) + Complex.I * τ
  have hw : 1 < w.re := by simp [w, hσ1]
  let K : ℕ := ⌊|τ|⌋₊
  have hK2 : 2 ≤ K := (Nat.le_floor_iff (by positivity)).mpr hτ
  have hK1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ |τ| := Nat.floor_le (by positivity)
  have hτ_lt_K1 : |τ| < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one |τ|
  rw [zeta_tail_formula hw hK1]
  have hw_norm : ‖w‖ ≤ 3 * |τ| := by
    calc ‖w‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ := norm_add_le _ _
      _ = |σ| + |τ| := by simp
      _ = σ + |τ| := by rw [abs_of_pos (zero_lt_one.trans hσ1)]
      _ ≤ 3 * |τ| := by linarith
  have hw1_ge : |τ| ≤ ‖w - 1‖ := by
    have him : (w - 1).im = τ := by simp [w]
    simpa [him] using Complex.abs_im_le_norm (w - 1)
  have hb1 : ‖∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w‖ ≤ 1 + Real.log (|τ| + 4) := by
    calc ‖∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w‖
        ≤ ∑ n ∈ Finset.Icc 1 K, ‖1 / (n : ℂ) ^ w‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          rw [norm_div, norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
          have hre : w.re = σ := by simp [w]
          rw [hre]
          have hge : (n : ℝ) ≤ (n : ℝ) ^ σ := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) hσ1.le
          exact one_div_le_one_div_of_le hn0 hge
      _ ≤ 1 + Real.log K := sum_Icc_inv_le_one_add_log hK1
      _ ≤ 1 + Real.log (|τ| + 4) := by
          have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
          linarith [Real.log_le_log hK_pos (by linarith : (K : ℝ) ≤ |τ| + 4)]
  have hcK_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hcK_ge1 : (1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast (show 1 ≤ K + 1 by omega)
  have hb2 : ‖w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1)‖ ≤ 3 := by
    rw [norm_div, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hcK_pos]
    have hre : (1 - w).re = 1 - σ := by simp [w]
    rw [hre]
    have hrpow_le : ((K + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hcK_ge1 (by linarith)
    have hden_pos : 0 < ‖w - 1‖ := lt_of_lt_of_le (by linarith) hw1_ge
    rw [div_le_iff₀ hden_pos]
    calc ‖w‖ * ((K + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ (3 * |τ|) * 1 :=
          mul_le_mul hw_norm hrpow_le (by positivity) (by positivity)
      _ ≤ 3 * ‖w - 1‖ := by linarith
  have hb3 : ‖(K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hcK_pos]
    have hre : (-w).re = -σ := by simp [w]
    rw [hre]
    have hrpow_le : ((K + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hcK_ge1 (by linarith)
    calc (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)
        ≤ ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
          refine mul_le_mul (by exact_mod_cast Nat.le_succ K) hrpow_le (by positivity) (by positivity)
      _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hcK_pos.ne']
  have hb4 : ‖w * ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ ≤ 3 := by
    rw [norm_mul]
    have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi ((K + 1 : ℕ) : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hcK_pos
    have hint_norm : IntegrableOn (fun t : ℝ => ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖) (Ioi ((K + 1 : ℕ) : ℝ)) := by
      refine Integrable.mono' hint_dom ?_ ?_
      · refine Continuous.comp_aestronglyMeasurable continuous_norm ?_
        refine AEStronglyMeasurable.mul
          (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable ?_
        exact (integrableOn_Ioi_cpow_of_lt (a := -(w + 1)) (by simp [w]; linarith) hcK_pos).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
        have ht0 : 0 < t := zero_lt_one.trans_le ht1
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Int.fract_nonneg t), Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre : (-(w + 1)).re = -(σ + 1) := by simp [w]
        rw [hre]
        calc Int.fract t * t ^ (-(σ + 1)) ≤ 1 * t ^ (-2 : ℝ) :=
              mul_le_mul (Int.fract_lt_one t).le (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity) zero_le_one
          _ = t ^ (-2 : ℝ) := one_mul _
    have hint_le : ‖∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ ≤
        1 / ((K + 1 : ℕ) : ℝ) := by
      calc ‖∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖
          ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), t ^ (-2 : ℝ) := by
            refine setIntegral_mono_on hint_norm hint_dom measurableSet_Ioi fun t ht => ?_
            have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
            have ht0 : 0 < t := zero_lt_one.trans_le ht1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
              Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            have hre : (-(w + 1)).re = -(σ + 1) := by simp [w]
            rw [hre]
            exact (mul_le_mul (Int.fract_lt_one t).le
              (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = 1 / ((K + 1 : ℕ) : ℝ) := by
            rw [integral_Ioi_rpow_of_lt (by norm_num) hcK_pos]
            have : (-2 : ℝ) + 1 = -1 := by norm_num
            rw [this, Real.rpow_neg_one]; ring
    calc ‖w‖ * ‖∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖
        ≤ (3 * |τ|) * (1 / ((K + 1 : ℕ) : ℝ)) :=
          mul_le_mul hw_norm hint_le (norm_nonneg _) (by positivity)
      _ ≤ (3 * ((K + 1 : ℕ) : ℝ)) * (1 / ((K + 1 : ℕ) : ℝ)) := by gcongr
      _ = 3 := by field_simp
  have hlog4 : 1 ≤ Real.log (|τ| + 4) := by
    have h4 : (4 : ℝ) ≤ |τ| + 4 := by linarith [abs_nonneg τ]
    have hl4 : (1 : ℝ) < Real.log 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
    exact hl4.le.trans (Real.log_le_log (by norm_num) h4)
  have htri1 := norm_sub_le ((∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w) +
    w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1) - (K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w))
    (w * ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
  have htri2 := norm_sub_le ((∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w) +
    w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1)) ((K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w))
  have htri3 := norm_add_le (∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w)
    (w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1))
  linarith

/-- Horizontal Lipschitz bound on `riemannZeta` for `1 < σ ≤ σ₀ ≤ 2` and `2 ≤ |τ|`. -/
lemma zeta_horizontal_lipschitz {σ σ₀ τ : ℝ} (hσ1 : 1 < σ) (hle : σ ≤ σ₀) (hσ₀2 : σ₀ ≤ 2) (hτ : 2 ≤ |τ|) :
    ‖riemannZeta ((σ : ℂ) + Complex.I * τ) - riemannZeta ((σ₀ : ℂ) + Complex.I * τ)‖ ≤
      20 * (σ₀ - σ) * (Real.log (|τ| + 4)) ^ 2 := by
  let w₁ : ℂ := (σ : ℂ) + Complex.I * τ
  let w₂ : ℂ := (σ₀ : ℂ) + Complex.I * τ
  let δ : ℝ := σ₀ - σ
  have hδ : 0 ≤ δ := sub_nonneg.mpr hle
  have hw₁ : 1 < w₁.re := by simp [w₁, hσ1]
  have hw₂ : 1 < w₂.re := by simp [w₂]; linarith
  let K : ℕ := ⌊|τ|⌋₊
  have hK2 : 2 ≤ K := (Nat.le_floor_iff (by positivity)).mpr hτ
  have hK1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ |τ| := Nat.floor_le (by positivity)
  have hτ_lt_K1 : |τ| < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one |τ|
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ |τ| + 4 := by push_cast; linarith
  have hcK_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hcK_ge1 : (1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast (show 1 ≤ K + 1 by omega)
  let Lτ : ℝ := Real.log (|τ| + 4)
  have hLτ_ge1 : 1 ≤ Lτ := by
    have h4 : (4 : ℝ) ≤ |τ| + 4 := by linarith [abs_nonneg τ]
    have hl4 : (1 : ℝ) < Real.log 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
    exact hl4.le.trans (Real.log_le_log (by norm_num) h4)
  rw [zeta_tail_formula hw₁ hK1, zeta_tail_formula hw₂ hK1]
  let S₁ := ∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w₁
  let S₂ := ∑ n ∈ Finset.Icc 1 K, 1 / (n : ℂ) ^ w₂
  let B₁ := w₁ * ((K + 1 : ℕ) : ℂ) ^ (1 - w₁) / (w₁ - 1)
  let B₂ := w₂ * ((K + 1 : ℕ) : ℂ) ^ (1 - w₂) / (w₂ - 1)
  let C₁ := (K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₁)
  let C₂ := (K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₂)
  let I₁ := ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₁ + 1))
  let I₂ := ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₂ + 1))
  have hrew : (S₁ + B₁ - C₁ - w₁ * I₁) - (S₂ + B₂ - C₂ - w₂ * I₂) =
      (S₁ - S₂) + (B₁ - B₂) - (C₁ - C₂) - ((w₁ - w₂) * I₁ + w₂ * (I₁ - I₂)) := by ring
  rw [hrew]
  have hdS : ‖S₁ - S₂‖ ≤ 2 * δ * Lτ ^ 2 := by
    dsimp [S₁, S₂]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ Finset.Icc 1 K, (1 / (n : ℂ) ^ w₁ - 1 / (n : ℂ) ^ w₂)‖
        ≤ ∑ n ∈ Finset.Icc 1 K, ‖1 / (n : ℂ) ^ w₁ - 1 / (n : ℂ) ^ w₂‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 K, δ * Lτ * ((1 : ℝ) / n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hn
          have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have hnR0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR1
          have hinv1 : (1 : ℂ) / (n : ℂ) ^ w₁ = ((n : ℝ) : ℂ) ^ (-w₁) := by
            rw [one_div, Complex.cpow_neg, Complex.ofReal_natCast]
          have hinv2 : (1 : ℂ) / (n : ℂ) ^ w₂ = ((n : ℝ) : ℂ) ^ (-w₂) := by
            rw [one_div, Complex.cpow_neg, Complex.ofReal_natCast]
          rw [hinv1, hinv2]
          have h1 := norm_cpow_neg_sub_le hnR1 (zero_lt_one.trans hσ1) hle (τ := τ)
          have hrpow_le : (n : ℝ) ^ (-σ) ≤ (1 : ℝ) / n := by
            rw [one_div, ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith)
          have hn_le_K : (n : ℝ) ≤ K := by exact_mod_cast hnK
          have hlog_le : Real.log (n : ℝ) ≤ Lτ := Real.log_le_log hnR0 (by linarith)
          calc ‖((n : ℝ) : ℂ) ^ (-w₁) - ((n : ℝ) : ℂ) ^ (-w₂)‖
              ≤ (n : ℝ) ^ (-σ) * δ * Real.log n := h1
            _ ≤ ((1 : ℝ) / n) * δ * Lτ := by
                have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR1
                exact mul_le_mul (mul_le_mul_of_nonneg_right hrpow_le hδ) hlog_le hlog0 (by positivity)
            _ = δ * Lτ * ((1 : ℝ) / n) := by ring
      _ = δ * Lτ * ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / n := by rw [← Finset.mul_sum]
      _ ≤ δ * Lτ * (1 + Real.log K) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hK1) (by positivity)
      _ ≤ δ * Lτ * (2 * Lτ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : Real.log (K : ℝ) ≤ Lτ := Real.log_le_log (by positivity) (by linarith)
          linarith
      _ = 2 * δ * Lτ ^ 2 := by ring
  have hw₂_norm : ‖w₂‖ ≤ 2 * |τ| := by
    calc ‖w₂‖ ≤ ‖(σ₀ : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ := norm_add_le _ _
      _ = σ₀ + |τ| := by simp [abs_of_pos (by linarith : 0 < σ₀)]
      _ ≤ 2 * |τ| := by linarith
  have hw₁_sub1 : |τ| ≤ ‖w₁ - 1‖ := by
    have him : (w₁ - 1).im = τ := by simp [w₁]
    simpa [him] using Complex.abs_im_le_norm (w₁ - 1)
  have hw₂_sub1 : |τ| ≤ ‖w₂ - 1‖ := by
    have him : (w₂ - 1).im = τ := by simp [w₂]
    simpa [him] using Complex.abs_im_le_norm (w₂ - 1)
  have hw_diff : ‖w₁ - w₂‖ = δ := by
    have heq : w₁ - w₂ = -((δ : ℝ) : ℂ) := by dsimp [w₁, w₂, δ]; push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  have hdB : ‖B₁ - B₂‖ ≤ 3 * δ * Lτ := by
    have hsplitB : B₁ - B₂ = (w₁ / (w₁ - 1) - w₂ / (w₂ - 1)) * ((K + 1 : ℕ) : ℂ) ^ (1 - w₁) +
        (w₂ / (w₂ - 1)) * (((K + 1 : ℕ) : ℂ) ^ (1 - w₁) - ((K + 1 : ℕ) : ℂ) ^ (1 - w₂)) := by
      dsimp [B₁, B₂]; ring
    rw [hsplitB]
    have h1 : ‖(w₁ / (w₁ - 1) - w₂ / (w₂ - 1)) * ((K + 1 : ℕ) : ℂ) ^ (1 - w₁)‖ ≤ δ := by
      have hw1_ne : w₁ - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hw2_ne : w₂ - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hrat : w₁ / (w₁ - 1) - w₂ / (w₂ - 1) = -(w₁ - w₂) / ((w₁ - 1) * (w₂ - 1)) := by
        field_simp; ring
      rw [norm_mul, hrat, norm_div, norm_neg, hw_diff, norm_mul,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hcK_pos]
      have hre : (1 - w₁).re = 1 - σ := by simp [w₁]
      rw [hre]
      have hrp : ((K + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hcK_ge1 (by linarith)
      have hden : 1 ≤ ‖w₁ - 1‖ * ‖w₂ - 1‖ := by nlinarith
      calc δ / (‖w₁ - 1‖ * ‖w₂ - 1‖) * ((K + 1 : ℕ) : ℝ) ^ (1 - σ)
          ≤ (δ / 1) * 1 := mul_le_mul (div_le_div_of_nonneg_left hδ zero_lt_one hden) hrp (by positivity) (by positivity)
        _ = δ := by ring
    have h2 : ‖(w₂ / (w₂ - 1)) * (((K + 1 : ℕ) : ℂ) ^ (1 - w₁) - ((K + 1 : ℕ) : ℂ) ^ (1 - w₂))‖ ≤ 2 * δ * Lτ := by
      rw [norm_mul, norm_div]
      have hrat2 : ‖w₂‖ / ‖w₂ - 1‖ ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hcK_ne0 : ((K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcpow_diff : ((K + 1 : ℕ) : ℂ) ^ (1 - w₁) - ((K + 1 : ℕ) : ℂ) ^ (1 - w₂) =
          ((K + 1 : ℕ) : ℂ) * ((((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)) := by
        have hp1 : ((K + 1 : ℕ) : ℂ) ^ (1 - w₁) = ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₁) := by
          have ha : ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₁) = ((K + 1 : ℕ) : ℂ) ^ (1 : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₁) := by
            rw [Complex.cpow_one]
          rw [ha, ← Complex.cpow_add _ _ hcK_ne0]; congr 1
        have hp2 : ((K + 1 : ℕ) : ℂ) ^ (1 - w₂) = ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₂) := by
          have ha : ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₂) = ((K + 1 : ℕ) : ℂ) ^ (1 : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₂) := by
            rw [Complex.cpow_one]
          rw [ha, ← Complex.cpow_add _ _ hcK_ne0]; congr 1
        rw [hp1, hp2, Complex.ofReal_natCast, mul_sub]
      rw [hcpow_diff, norm_mul, Complex.norm_natCast]
      have hd_cp := norm_cpow_neg_sub_le hcK_ge1 (zero_lt_one.trans hσ1) hle (τ := τ)
      have hrp : ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 := by
        calc ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hcK_ge1 (by linarith)) hcK_pos.le
          _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hcK_pos.ne']
      have hlog_cK : Real.log ((K + 1 : ℕ) : ℝ) ≤ Lτ := Real.log_le_log hcK_pos hK1_le
      have hprod_le : ((K + 1 : ℕ) : ℝ) * ‖(((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)‖ ≤ δ * Lτ := by
        calc ((K + 1 : ℕ) : ℝ) * ‖(((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)‖
            ≤ ((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-σ) * δ * Real.log ((K + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hd_cp hcK_pos.le
          _ = (((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)) * δ * Real.log ((K + 1 : ℕ) : ℝ) := by ring
          _ ≤ 1 * δ * Lτ := mul_le_mul (mul_le_mul_of_nonneg_right hrp hδ) hlog_cK
              (Real.log_nonneg hcK_ge1) (by positivity)
          _ = δ * Lτ := by ring
      calc (‖w₂‖ / ‖w₂ - 1‖) * (((K + 1 : ℕ) : ℝ) * ‖(((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)‖)
          ≤ 2 * (δ * Lτ) := mul_le_mul hrat2 hprod_le (by positivity) (by norm_num)
        _ = 2 * δ * Lτ := by ring
    exact (norm_add_le _ _).trans (by nlinarith)
  have hdC : ‖C₁ - C₂‖ ≤ δ * Lτ := by
    dsimp [C₁, C₂]
    rw [← mul_sub, norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast]
    have hd_cp := norm_cpow_neg_sub_le hcK_ge1 (zero_lt_one.trans hσ1) hle (τ := τ)
    have hrp : (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 := by
      calc (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)
          ≤ ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul (by exact_mod_cast Nat.le_succ K)
              (Real.rpow_le_rpow_of_exponent_le hcK_ge1 (by linarith)) (by positivity) hcK_pos.le
        _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hcK_pos.ne']
    have hlog_cK : Real.log ((K + 1 : ℕ) : ℝ) ≤ Lτ := Real.log_le_log hcK_pos hK1_le
    calc (K : ℝ) * ‖(((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)‖
        ≤ (K : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-σ) * δ * Real.log ((K + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd_cp (Nat.cast_nonneg K)
      _ = ((K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)) * δ * Real.log ((K + 1 : ℕ) : ℝ) := by ring
      _ ≤ 1 * δ * Lτ := mul_le_mul (mul_le_mul_of_nonneg_right hrp hδ) hlog_cK
          (Real.log_nonneg hcK_ge1) (by positivity)
      _ = δ * Lτ := by ring
  have hint_fract_w : ∀ w : ℂ, 1 < w.re →
      IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Ioi ((K + 1 : ℕ) : ℝ)) := by
    intro w hw
    refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt (a := -(w + 1)) (by simp; linarith) hcK_pos) ?_ ?_
    · refine AEStronglyMeasurable.mul
        (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
        (integrableOn_Ioi_cpow_of_lt (a := -(w + 1)) (by simp; linarith) hcK_pos).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le
  have hI₁_norm : ‖I₁‖ ≤ 1 := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi ((K + 1 : ℕ) : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hcK_pos
    calc ‖I₁‖ ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₁ + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), t ^ (-2 : ℝ) := by
          refine setIntegral_mono_on (hint_fract_w w₁ hw₁).norm hdom measurableSet_Ioi fun t ht => ?_
          have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
          have ht0 : 0 < t := zero_lt_one.trans_le ht1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre : (-(w₁ + 1)).re = -(σ + 1) := by simp [w₁]
          rw [hre]
          exact (mul_le_mul (Int.fract_lt_one t).le
            (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul _)
      _ = 1 / ((K + 1 : ℕ) : ℝ) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hcK_pos]
          have : (-2 : ℝ) + 1 = -1 := by norm_num
          rw [this, Real.rpow_neg_one]; ring
      _ ≤ 1 := div_le_one_of_le₀ hcK_ge1 hcK_pos.le
  have hI_diff : ‖I₁ - I₂‖ ≤ δ * ((1 + Real.log ((K + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ)) := by
    dsimp [I₁, I₂]
    rw [← integral_sub (hint_fract_w w₁ hw₁) (hint_fract_w w₂ hw₂)]
    have hdom_log : IntegrableOn (fun t : ℝ => δ * (Real.log t / t ^ 2)) (Ioi ((K + 1 : ℕ) : ℝ)) := by
      have hd : IntegrableOn (fun t : ℝ => 2 * t ^ (-(3 / 2 : ℝ))) (Ioi ((K + 1 : ℕ) : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hcK_pos).const_mul 2
      refine (Integrable.mono' hd (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_).const_mul δ
      · refine ContinuousOn.div (Real.continuousOn_log.mono fun t ht => (hcK_pos.trans ht).ne') (by fun_prop) fun t ht => ?_
        exact pow_ne_zero 2 (hcK_pos.trans ht).ne'
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
        have ht0 : 0 < t := hcK_pos.trans ht
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg ht1) (sq_nonneg t))]
        have hlog_half : Real.log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
          have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (1 / 2 : ℝ))
          rw [Real.log_rpow ht0] at hl; linarith
        calc Real.log t / t ^ 2
            ≤ (2 * t ^ (1 / 2 : ℝ)) / t ^ (2 : ℝ) := by rw [Real.rpow_two]; gcongr
          _ = 2 * t ^ ((1 / 2 : ℝ) - 2) := by rw [mul_div_assoc, Real.rpow_sub ht0]
          _ = 2 * t ^ (-(3 / 2 : ℝ)) := by norm_num
    calc ‖∫ t in Ioi ((K + 1 : ℕ) : ℝ), (((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₁ + 1)) -
            ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₂ + 1)))‖
        ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₁ + 1)) -
            ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₂ + 1))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), δ * (Real.log t / t ^ 2) := by
          refine setIntegral_mono_on ((hint_fract_w w₁ hw₁).sub (hint_fract_w w₂ hw₂)).norm
            hdom_log measurableSet_Ioi fun t ht => ?_
          have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
          have hw1_shift : w₁ + 1 = ((σ + 1 : ℝ) : ℂ) + Complex.I * τ := by dsimp [w₁]; push_cast; ring
          have hw2_shift : w₂ + 1 = ((σ₀ + 1 : ℝ) : ℂ) + Complex.I * τ := by dsimp [w₂]; push_cast; ring
          rw [hw1_shift, hw2_shift]
          have hcp := norm_cpow_neg_sub_le ht1 (by linarith) (by linarith : σ + 1 ≤ σ₀ + 1) (τ := τ)
          have hsub_eq : (σ₀ + 1) - (σ + 1) = δ := by dsimp [δ]; ring
          rw [hsub_eq] at hcp
          have hrp : t ^ (-(σ + 1)) ≤ 1 / t ^ 2 := by
            rw [one_div, ← Real.rpow_two, ← Real.rpow_neg (by linarith)]
            exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
          calc Int.fract t * ‖(t : ℂ) ^ (-(((σ + 1 : ℝ) : ℂ) + Complex.I * τ)) -
                (t : ℂ) ^ (-(((σ₀ + 1 : ℝ) : ℂ) + Complex.I * τ))‖
              ≤ 1 * (t ^ (-(σ + 1)) * δ * Real.log t) :=
                mul_le_mul (Int.fract_lt_one t).le hcp (norm_nonneg _) zero_le_one
            _ ≤ (1 / t ^ 2) * δ * Real.log t := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrp hδ) (Real.log_nonneg ht1)
            _ = δ * (Real.log t / t ^ 2) := by ring
      _ = δ * ((1 + Real.log ((K + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ)) := by
          rw [integral_const_mul, integral_Ioi_log_div_sq hcK_ge1]
  have hdI : ‖(w₁ - w₂) * I₁ + w₂ * (I₁ - I₂)‖ ≤ 5 * δ * Lτ := by
    have h1 : ‖(w₁ - w₂) * I₁‖ ≤ δ := by
      rw [norm_mul, hw_diff]; exact mul_le_of_le_one_right hδ hI₁_norm
    have h2 : ‖w₂ * (I₁ - I₂)‖ ≤ 4 * δ * Lτ := by
      rw [norm_mul]
      have hlog_cK : Real.log ((K + 1 : ℕ) : ℝ) ≤ Lτ := Real.log_le_log hcK_pos hK1_le
      calc ‖w₂‖ * ‖I₁ - I₂‖
          ≤ (2 * ((K + 1 : ℕ) : ℝ)) * (δ * ((1 + Real.log ((K + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ))) :=
            mul_le_mul (hw₂_norm.trans (by linarith)) hI_diff (norm_nonneg _) (by positivity)
        _ = 2 * δ * (1 + Real.log ((K + 1 : ℕ) : ℝ)) := by field_simp
        _ ≤ 4 * δ * Lτ := by nlinarith
    exact (norm_add_le _ _).trans (by nlinarith)
  have htri1 := norm_sub_le ((S₁ - S₂) + (B₁ - B₂) - (C₁ - C₂)) ((w₁ - w₂) * I₁ + w₂ * (I₁ - I₂))
  have htri2 := norm_sub_le ((S₁ - S₂) + (B₁ - B₂)) (C₁ - C₂)
  have htri3 := norm_add_le (S₁ - S₂) (B₁ - B₂)
  have hLτ_sq : δ * Lτ ≤ δ * Lτ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg hδ (zero_le_one.trans hLτ_ge1)) hLτ_ge1
  have hnn_sq : 0 ≤ δ * Lτ ^ 2 := mul_nonneg hδ (sq_nonneg Lτ)
  change _ ≤ 20 * δ * Lτ ^ 2
  linarith

/-- Real-axis bound `‖riemannZeta (1 + x)‖ ≤ 5 / x` for `0 < x ≤ 1`. -/
lemma zeta_real_upper {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖riemannZeta (1 + (x : ℂ))‖ ≤ 5 / x := by
  let w : ℂ := 1 + (x : ℂ)
  have hw : 1 < w.re := by simp [w, hx0]
  rw [zeta_tail_formula hw (le_refl 1)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow, div_one]
  have hw_sub : w - 1 = (x : ℂ) := by simp [w]
  have h1w : 1 - w = -(x : ℂ) := by simp [w]
  have h2R : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  have h2C : ((1 + 1 : ℕ) : ℂ) = 2 := by norm_num
  rw [hw_sub, h1w, h2R, h2C]
  have hw_norm : ‖w‖ ≤ 2 := by
    calc ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ = 1 + x := by simp [abs_of_pos hx0]
      _ ≤ 2 := by linarith
  have hb2 : ‖w * (2 : ℂ) ^ (-(x : ℂ)) / (x : ℂ)‖ ≤ 2 / x := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp only [Complex.neg_re, Complex.ofReal_re]
    have hrp : (2 : ℝ) ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    exact div_le_div_of_nonneg_right ((mul_le_mul hw_norm hrp (by positivity) (by norm_num)).trans_eq (mul_one 2)) hx0.le
  have hb3 : ‖(1 : ℂ) * (2 : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [one_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (-w).re = -(1 + x) := by simp [w]
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hb4 : ‖w * ∫ t in Ioi (2 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ ≤ 1 := by
    rw [norm_mul]
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (2 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)
    have hint : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Ioi (2 : ℝ)) := by
      refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt (a := -(w + 1)) (by simp [w]; linarith) (by positivity)) ?_ ?_
      · refine AEStronglyMeasurable.mul
          (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
          (integrableOn_Ioi_cpow_of_lt (a := -(w + 1)) (by simp [w]; linarith) (by positivity)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le
    have hint_le : ‖∫ t in Ioi (2 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ ≤ 1 / 2 := by
      calc ‖∫ t in Ioi (2 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖
          ≤ ∫ t in Ioi (2 : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) := by
            refine setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun t ht => ?_
            have ht2 : (2 : ℝ) < t := ht
            have ht1 : 1 ≤ t := by linarith
            have ht0 : 0 < t := by linarith
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
              Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            have hre : (-(w + 1)).re = -(2 + x) := by simp [w]; ring
            rw [hre]
            exact (mul_le_mul (Int.fract_lt_one t).le
              (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = 1 / 2 := by
            rw [integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
            have : (-2 : ℝ) + 1 = -1 := by norm_num
            rw [this]; norm_num
    calc ‖w‖ * ‖∫ t in Ioi (2 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖
        ≤ 2 * (1 / 2) := mul_le_mul hw_norm hint_le (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hone_le_inv : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
  have htri1 := norm_sub_le (1 + w * (2 : ℂ) ^ (-(x : ℂ)) / (x : ℂ) - (1 : ℂ) * (2 : ℂ) ^ (-w))
    (w * ∫ t in Ioi (2 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
  have htri2 := norm_sub_le (1 + w * (2 : ℂ) ^ (-(x : ℂ)) / (x : ℂ)) ((1 : ℂ) * (2 : ℂ) ^ (-w))
  have htri3 := norm_add_le (1 : ℂ) (w * (2 : ℂ) ^ (-(x : ℂ)) / (x : ℂ))
  rw [norm_one] at htri3
  have h2x : (2 : ℝ) / x = 2 * (1 / x) := by ring
  have h5x : (5 : ℝ) / x = 5 * (1 / x) := by ring
  linarith

/-- Trigonometric `3-4-1` inequality for `riemannZeta` on `1 < re`. -/
lemma norm_zeta_product_ge_one {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    1 ≤ ‖riemannZeta (1 + x)‖ ^ 3 * ‖riemannZeta (1 + x + Complex.I * τ)‖ ^ 4 *
      ‖riemannZeta (1 + x + 2 * Complex.I * τ)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (N := 1) (1 : DirichletCharacter ℂ 1) hx τ
  simp only [DirichletCharacter.LFunctionTrivChar, one_pow, DirichletCharacter.LFunction_modOne_eq,
    norm_mul, norm_pow] at h
  exact h

/-- Quantitative de la Vallée Poussin lower bound for `0 < y ≤ 1` and `2 ≤ |τ|`. -/
lemma zeta_lower_large_im {y τ : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (hτ : 2 ≤ |τ|) :
    ((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (Real.log (|τ| + 4))⁻¹ ^ 10 ≤
      ‖riemannZeta (1 + (y : ℂ) + Complex.I * τ)‖ := by
  let Lτ : ℝ := Real.log (|τ| + 4)
  have hLτ_ge1 : 1 ≤ Lτ := by
    have h4 : (4 : ℝ) ≤ |τ| + 4 := by linarith [abs_nonneg τ]
    have hl4 : (1 : ℝ) < Real.log 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
    exact hl4.le.trans (Real.log_le_log (by norm_num) h4)
  have hLτ_pos : 0 < Lτ := zero_lt_one.trans_le hLτ_ge1
  have hpt : ∀ x : ℝ, 0 < x → x ≤ 1 →
      x ^ 3 / (10 ^ 4 * Lτ) ≤ ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 := by
    intro x hx0 hx1
    have h341 := norm_zeta_product_ge_one hx0 τ
    have hu1 := zeta_real_upper hx0 hx1
    have hu2 : ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * τ)‖ ≤ 20 * Lτ := by
      have heq : (1 : ℂ) + (x : ℂ) + 2 * Complex.I * τ = ((1 + x : ℝ) : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq]
      have h2τ : 2 ≤ |2 * τ| := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
      have hb := zeta_upper_large_im (σ := 1 + x) (τ := 2 * τ) (by linarith) (by linarith) h2τ
      have hlog2 : Real.log (|2 * τ| + 4) ≤ 2 * Lτ := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have hle_sq : 2 * |τ| + 4 ≤ (|τ| + 4) ^ 2 := by nlinarith
        have hpos_arg : 0 < 2 * |τ| + 4 := by positivity
        calc Real.log (2 * |τ| + 4) ≤ Real.log ((|τ| + 4) ^ 2) :=
              Real.log_le_log hpos_arg hle_sq
          _ = 2 * Lτ := by rw [Real.log_pow]; push_cast; rfl
      linarith
    have hprod_ub : 1 ≤ (5 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 * (20 * Lτ) := by
      calc (1 : ℝ) ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 *
              ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * τ)‖ := h341
        _ ≤ (5 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 * (20 * Lτ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu1 3) (by positivity))
              hu2 (norm_nonneg _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hclear : (5 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 * (20 * Lτ) * x ^ 3 =
        2500 * Lτ * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 := by
      field_simp; ring
    have hx3_pos : 0 < x ^ 3 := pow_pos hx0 3
    have hm := mul_le_mul_of_nonneg_right hprod_ub hx3_pos.le
    rw [one_mul, hclear] at hm
    nlinarith [pow_nonneg (norm_nonneg (riemannZeta (1 + (x : ℂ) + Complex.I * τ))) 4]
  let r₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * Lτ⁻¹ ^ 3
  let x₀ : ℝ := r₀ ^ 4
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hx₀_pos : 0 < x₀ := pow_pos hr₀_pos 4
  have hx₀_le1 : x₀ ≤ 1 := by
    have hr1 : r₀ ≤ 1 := by
      dsimp [r₀]
      have hL_inv : Lτ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLτ_ge1
      have hL3 : Lτ⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hL_inv
      nlinarith
    exact pow_le_one₀ hr₀_pos.le hr1
  let m : ℝ := (10 : ℝ)⁻¹ ^ 10 * Lτ⁻¹ ^ 10
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hgoal_eq : ((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * Lτ⁻¹ ^ 10 = (1 / 2 : ℝ) * m := by
    dsimp [m]; ring
  rw [hgoal_eq]
  have hm_at : ∀ x : ℝ, x₀ ≤ x → x ≤ 1 → m ≤ ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ := by
    intro x hx_ge hx1
    have hx_pos : 0 < x := hx₀_pos.trans_le hx_ge
    have h4 := hpt x hx_pos hx1
    have hm4 : m ^ 4 ≤ x ^ 3 / (10 ^ 4 * Lτ) := by
      rw [le_div_iff₀ (by positivity)]
      have hL14 : Lτ ≤ Lτ ^ 4 := by
        have h1 : Lτ ^ 1 ≤ Lτ ^ 4 := pow_le_pow_right₀ hLτ_ge1 (by omega)
        simpa using h1
      calc m ^ 4 * (10 ^ 4 * Lτ)
          ≤ m ^ 4 * (10 ^ 4 * Lτ ^ 4) := by gcongr
        _ = x₀ ^ 3 := by dsimp [m, x₀, r₀]; field_simp
        _ ≤ x ^ 3 := pow_le_pow_left₀ hx₀_pos.le hx_ge 3
    exact (pow_le_pow_iff_left₀ hm_pos.le (norm_nonneg _) (by omega : 4 ≠ 0)).mp (hm4.trans h4)
  by_cases hy_ge : x₀ ≤ y
  · have h1 := hm_at y hy_ge hy1
    linarith
  · push Not at hy_ge
    have h_at_x0 := hm_at x₀ le_rfl hx₀_le1
    have h1y : (1 : ℂ) + (y : ℂ) + Complex.I * τ = ((1 + y : ℝ) : ℂ) + Complex.I * τ := by push_cast; ring
    have h1x0 : (1 : ℂ) + (x₀ : ℂ) + Complex.I * τ = ((1 + x₀ : ℝ) : ℂ) + Complex.I * τ := by push_cast; ring
    have hlip := zeta_horizontal_lipschitz (σ := 1 + y) (σ₀ := 1 + x₀) (τ := τ)
      (by linarith) (by linarith) (by linarith) hτ
    rw [← h1y, ← h1x0, show (1 + x₀) - (1 + y) = x₀ - y by ring] at hlip
    have hlip_small : 20 * (x₀ - y) * Lτ ^ 2 ≤ (1 / 2 : ℝ) * m := by
      have hsub : x₀ - y ≤ x₀ := by linarith
      have hL2 : Lτ⁻¹ ^ 12 * Lτ ^ 2 = Lτ⁻¹ ^ 10 := by field_simp
      calc 20 * (x₀ - y) * Lτ ^ 2
          ≤ 20 * x₀ * Lτ ^ 2 := by gcongr
        _ = (20 * (10 : ℝ)⁻¹ ^ 12) * (Lτ⁻¹ ^ 12 * Lτ ^ 2) := by dsimp [x₀, r₀]; ring
        _ = (1 / 5 : ℝ) * m := by rw [hL2]; dsimp [m]; norm_num; ring
        _ ≤ (1 / 2 : ℝ) * m := by linarith
    have htri := norm_sub_norm_le (riemannZeta (1 + (x₀ : ℂ) + Complex.I * τ))
      (riemannZeta (1 + (y : ℂ) + Complex.I * τ))
    rw [norm_sub_rev] at htri
    dsimp [Lτ] at hlip_small
    linarith

/-- Global vertical-line bounds on `z = (1 + I*u)/L` and `z₁ + z₂` for all `u, u₁, u₂ ∈ ℝ` and `L ≥ 2`. -/
theorem zeta_vertical_line_bounds :
    ∃ C_z > 0, ∀ {L : ℝ}, 2 ≤ L →
      (∀ u : ℝ, ‖((((1 : ℂ) + Complex.I * u) / L) *
          riemannZeta (1 + ((1 : ℂ) + Complex.I * u) / L))⁻¹‖ ≤
        C_z * (Real.log (|u| + 4)) ^ 10) ∧
      (∀ u₁ u₂ : ℝ, ‖riemannZeta (1 + ((1 : ℂ) + Complex.I * u₁) / L + ((1 : ℂ) + Complex.I * u₂) / L) / (L : ℂ)‖ ≤
        C_z * Real.log (|u₁| + 4) * Real.log (|u₂| + 4)) := by
  obtain ⟨_, _, ε_p, hε_p, hpole⟩ := OAI.LargePrimeGaps.qhJ
  let ε₁ : ℝ := min ε_p (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε_p (by norm_num)
  let K_box : Set ℂ := (Set.Icc (1 : ℝ) 3) ×ℂ (Set.Icc (-2 : ℝ) 2)
  let K_mid : Set ℂ := K_box ∩ {w : ℂ | ε₁ ≤ ‖w - 1‖}
  have hK_compact : IsCompact K_mid := by
    have hb : IsCompact K_box := isCompact_Icc.reProdIm isCompact_Icc
    exact hb.inter_right (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
  have hcont_zeta : ContinuousOn riemannZeta K_mid := by
    intro w hw
    have hw_ne1 : w ≠ 1 := by
      intro h; subst h; simp [K_mid] at hw; linarith
    exact (differentiableAt_riemannZeta hw_ne1).continuousAt.continuousWithinAt
  have hcont_norm : ContinuousOn (fun w : ℂ => ‖riemannZeta w‖) K_mid :=
    continuous_norm.comp_continuousOn hcont_zeta
  have hex_min : ∃ m₀ > 0, ∀ w ∈ K_mid, m₀ ≤ ‖riemannZeta w‖ := by
    by_cases hne : K_mid.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := hK_compact.exists_isMinOn hne hcont_norm
      have hw₀_re : 1 ≤ w₀.re := hw₀.1.1.1
      have hpos : 0 < ‖riemannZeta w₀‖ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re hw₀_re)
      exact ⟨‖riemannZeta w₀‖, hpos, fun w hw => hmin hw⟩
    · exact ⟨1, zero_lt_one, fun w hw => (hne ⟨w, hw⟩).elim⟩
  obtain ⟨m₀, hm₀_pos, hK_min⟩ := hex_min
  have hex_max : ∃ M₀ > 0, ∀ w ∈ K_mid, ‖riemannZeta w‖ ≤ M₀ := by
    by_cases hne : K_mid.Nonempty
    · obtain ⟨w₀, _, hmax⟩ := hK_compact.exists_isMaxOn hne hcont_norm
      exact ⟨‖riemannZeta w₀‖ + 1, by positivity, fun w hw => (hmax hw).trans (by linarith)⟩
    · exact ⟨1, zero_lt_one, fun w hw => (hne ⟨w, hw⟩).elim⟩
  obtain ⟨M₀, hM₀_pos, hK_max⟩ := hex_max
  let C_z : ℝ := max (max 4 ((ε₁ * m₀)⁻¹ + 1)) (max (10 ^ 10) (M₀ + 40))
  have hCz_pos : 0 < C_z := by positivity
  refine ⟨C_z, hCz_pos, ?_⟩
  intro L hL2
  have hL0 : 0 < L := by linarith
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
  have hlog_ge1 : ∀ x : ℝ, 1 ≤ Real.log (|x| + 4) := by
    intro x
    have h4 : (4 : ℝ) ≤ |x| + 4 := by linarith [abs_nonneg x]
    have hl4 : (1 : ℝ) < Real.log 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
    exact hl4.le.trans (Real.log_le_log (by norm_num) h4)
  constructor
  · -- Part 1: `‖(z * ζ(1 + z))⁻¹‖ ≤ C_z * (log(|u| + 4))^10`
    intro u
    let z : ℂ := ((1 : ℂ) + Complex.I * u) / L
    have hz_split : z = ((1 / L : ℝ) : ℂ) + Complex.I * ((u / L : ℝ) : ℂ) := by
      dsimp [z]; push_cast; field_simp
    have hz_re : z.re = 1 / L := by rw [hz_split]; simp
    have hz_im : z.im = u / L := by rw [hz_split]; simp
    have hz_ne0 : z ≠ 0 := by intro h; have := congrArg Complex.re h; rw [hz_re] at this; simp at this; linarith [one_div_pos.mpr hL0]
    have hpow_ge1 : 1 ≤ (Real.log (|u| + 4)) ^ 10 := one_le_pow₀ (hlog_ge1 u)
    rw [norm_inv]
    by_cases hsmall : ‖z‖ < ε₁
    · have hp := (hpole z hz_ne0 (hsmall.trans_le (min_le_left _ _))).2.1
      have hinv : ‖z * riemannZeta (1 + z)‖⁻¹ ≤ 2 :=
        (inv_le_comm₀ (by linarith) zero_lt_two).mpr (by linarith)
      have hC_ge : 2 ≤ C_z := (by norm_num : (2 : ℝ) ≤ 4).trans ((le_max_left _ _).trans (le_max_left _ _))
      nlinarith
    · push Not at hsmall
      by_cases him_le : |u / L| ≤ 2
      · have hmem : 1 + z ∈ K_mid := by
          refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
          · simp [hz_re]; positivity
          · have h1L : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL0.le
            have hre1 : (1 + z).re = 1 + 1 / L := by simp [hz_re]
            linarith
          · simp [hz_im]; exact (abs_le.mp him_le).1
          · simp [hz_im]; exact (abs_le.mp him_le).2
          · simpa using hsmall
        have hmin_z := hK_min (1 + z) hmem
        have hprod_ge : ε₁ * m₀ ≤ ‖z * riemannZeta (1 + z)‖ := by
          rw [norm_mul]
          exact mul_le_mul hsmall hmin_z hm₀_pos.le (norm_nonneg z)
        have hinv : ‖z * riemannZeta (1 + z)‖⁻¹ ≤ (ε₁ * m₀)⁻¹ :=
          inv_anti₀ (mul_pos hε₁_pos hm₀_pos) hprod_ge
        have hC_ge : (ε₁ * m₀)⁻¹ ≤ C_z :=
          (by linarith : (ε₁ * m₀)⁻¹ ≤ (ε₁ * m₀)⁻¹ + 1).trans ((le_max_right _ _).trans (le_max_left _ _))
        nlinarith
      · push Not at him_le
        have hy0 : 0 < 1 / L := by positivity
        have hy1 : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL0.le
        have h1z : 1 + z = 1 + ((1 / L : ℝ) : ℂ) + Complex.I * ((u / L : ℝ) : ℂ) := by
          rw [hz_split]; ring
        have hlow := zeta_lower_large_im hy0 hy1 him_le.le
        rw [← h1z] at hlow
        have hnorm_z_ge : 2 ≤ ‖z‖ := him_le.le.trans (hz_im ▸ Complex.abs_im_le_norm z)
        have htau_le_u : |u / L| ≤ |u| := by
          rw [abs_div, abs_of_pos hL0]
          exact div_le_self (abs_nonneg u) (by linarith)
        have hlog_tau_le : Real.log (|u / L| + 4) ≤ Real.log (|u| + 4) :=
          Real.log_le_log (by positivity) (by linarith)
        have hlog_pos : 0 < Real.log (|u / L| + 4) := zero_lt_one.trans_le (hlog_ge1 (u / L))
        have hlog_u_pos : 0 < Real.log (|u| + 4) := zero_lt_one.trans_le (hlog_ge1 u)
        have hinv_pow_ge : (Real.log (|u| + 4))⁻¹ ^ 10 ≤ (Real.log (|u / L| + 4))⁻¹ ^ 10 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hlog_u_pos.le) (inv_anti₀ hlog_pos hlog_tau_le) 10
        have hlow_pos : 0 < ((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (Real.log (|u / L| + 4))⁻¹ ^ 10 :=
          mul_pos (by positivity) (pow_pos (inv_pos.mpr hlog_pos) 10)
        have hprod_ge : (10 : ℝ)⁻¹ ^ 10 * (Real.log (|u| + 4))⁻¹ ^ 10 ≤ ‖z * riemannZeta (1 + z)‖ := by
          rw [norm_mul]
          calc (10 : ℝ)⁻¹ ^ 10 * (Real.log (|u| + 4))⁻¹ ^ 10
              = 2 * (((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (Real.log (|u| + 4))⁻¹ ^ 10) := by ring
            _ ≤ 2 * (((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (Real.log (|u / L| + 4))⁻¹ ^ 10) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_pow_ge (by positivity)) zero_le_two
            _ ≤ ‖z‖ * ‖riemannZeta (1 + z)‖ := mul_le_mul hnorm_z_ge hlow hlow_pos.le (norm_nonneg z)
        have hpos_lhs : 0 < (10 : ℝ)⁻¹ ^ 10 * (Real.log (|u| + 4))⁻¹ ^ 10 :=
          mul_pos (by positivity) (pow_pos (inv_pos.mpr hlog_u_pos) 10)
        have hinv_le := inv_anti₀ hpos_lhs hprod_ge
        have hinv_simp : ((10 : ℝ)⁻¹ ^ 10 * (Real.log (|u| + 4))⁻¹ ^ 10)⁻¹ =
            10 ^ 10 * (Real.log (|u| + 4)) ^ 10 := by
          rw [mul_inv, inv_pow, inv_inv, inv_pow, inv_inv]
        rw [hinv_simp] at hinv_le
        have hC_ge : (10 : ℝ) ^ 10 ≤ C_z := (le_max_left _ _).trans (le_max_right _ _)
        exact hinv_le.trans (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hlog_u_pos.le 10))
  · -- Part 2: `‖ζ(1 + z₁ + z₂) / L‖ ≤ C_z * log(|u₁| + 4) * log(|u₂| + 4)`
    intro u₁ u₂
    let z₁ : ℂ := ((1 : ℂ) + Complex.I * u₁) / L
    let z₂ : ℂ := ((1 : ℂ) + Complex.I * u₂) / L
    let zs : ℂ := z₁ + z₂
    have hzs_split : zs = ((2 / L : ℝ) : ℂ) + Complex.I * (((u₁ + u₂) / L : ℝ) : ℂ) := by
      dsimp [zs, z₁, z₂]; push_cast; field_simp; ring
    have hzs_re : zs.re = 2 / L := by rw [hzs_split]; simp
    have hzs_im : zs.im = (u₁ + u₂) / L := by rw [hzs_split]; simp
    have hzs_ne0 : zs ≠ 0 := by
      intro h; have := congrArg Complex.re h; rw [hzs_re] at this; simp at this; linarith [div_pos zero_lt_two hL0]
    have hzs_norm_ge : 2 / L ≤ ‖zs‖ := hzs_re ▸ Complex.re_le_norm zs
    have h1zs : 1 + z₁ + z₂ = 1 + zs := by dsimp [zs]; ring
    rw [h1zs, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
    have hprod_logs_ge1 : 1 ≤ Real.log (|u₁| + 4) * Real.log (|u₂| + 4) :=
      one_le_mul_of_one_le_of_one_le (hlog_ge1 u₁) (hlog_ge1 u₂)
    by_cases hsmall : ‖zs‖ < ε₁
    · have hp := (hpole zs hzs_ne0 (hsmall.trans_le (min_le_left _ _))).2.2
      rw [norm_mul] at hp
      have hzeta_le : ‖riemannZeta (1 + zs)‖ ≤ (3 / 4 : ℝ) * L := by
        have h1 : (2 / L) * ‖riemannZeta (1 + zs)‖ ≤ 3 / 2 :=
          (mul_le_mul_of_nonneg_right hzs_norm_ge (norm_nonneg _)).trans hp
        rw [div_mul_eq_mul_div, div_le_iff₀ hL0] at h1
        linarith
      have hdiv_le : ‖riemannZeta (1 + zs)‖ / L ≤ 1 := by
        rw [div_le_one hL0]; linarith
      have hC_ge : 1 ≤ C_z := (by norm_num : (1 : ℝ) ≤ 4).trans ((le_max_left _ _).trans (le_max_left _ _))
      nlinarith
    · push Not at hsmall
      by_cases him_le : |(u₁ + u₂) / L| ≤ 2
      · have hmem : 1 + zs ∈ K_mid := by
          refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
          · simp [hzs_re]; positivity
          · have h2L : 2 / L ≤ 1 := div_le_one_of_le₀ hL2 hL0.le
            have hre1 : (1 + zs).re = 1 + 2 / L := by simp [hzs_re]
            linarith
          · simp [hzs_im]; exact (abs_le.mp him_le).1
          · simp [hzs_im]; exact (abs_le.mp him_le).2
          · simpa using hsmall
        have hmax_z := hK_max (1 + zs) hmem
        have hdiv_le : ‖riemannZeta (1 + zs)‖ / L ≤ M₀ :=
          (div_le_self (norm_nonneg _) (by linarith)).trans hmax_z
        have hC_ge : M₀ ≤ C_z := (by linarith : M₀ ≤ M₀ + 40).trans ((le_max_right _ _).trans (le_max_right _ _))
        nlinarith
      · push Not at him_le
        have h1zs_eq : 1 + zs = ((1 + 2 / L : ℝ) : ℂ) + Complex.I * (((u₁ + u₂) / L : ℝ) : ℂ) := by
          rw [hzs_split]; push_cast; ring
        have h2L : 2 / L ≤ 1 := div_le_one_of_le₀ hL2 hL0.le
        have h1_lt_sig : 1 < 1 + 2 / L := by linarith [div_pos zero_lt_two hL0]
        have hub := zeta_upper_large_im (σ := 1 + 2 / L) (τ := (u₁ + u₂) / L)
          h1_lt_sig (by linarith) him_le.le
        rw [← h1zs_eq] at hub
        have htau_le : |(u₁ + u₂) / L| + 4 ≤ (|u₁| + 4) * (|u₂| + 4) := by
          have h1 : |(u₁ + u₂) / L| ≤ |u₁ + u₂| := by
            rw [abs_div, abs_of_pos hL0]; exact div_le_self (abs_nonneg _) (by linarith)
          have h2 : |u₁ + u₂| ≤ |u₁| + |u₂| := abs_add_le u₁ u₂
          nlinarith [abs_nonneg u₁, abs_nonneg u₂]
        have hpos_arg : 0 < |(u₁ + u₂) / L| + 4 := by positivity
        have hpos_u1 : 0 < |u₁| + 4 := by linarith [abs_nonneg u₁]
        have hpos_u2 : 0 < |u₂| + 4 := by linarith [abs_nonneg u₂]
        have hlog_prod : Real.log (|(u₁ + u₂) / L| + 4) ≤
            2 * Real.log (|u₁| + 4) * Real.log (|u₂| + 4) := by
          calc Real.log (|(u₁ + u₂) / L| + 4)
              ≤ Real.log ((|u₁| + 4) * (|u₂| + 4)) := Real.log_le_log hpos_arg htau_le
            _ = Real.log (|u₁| + 4) + Real.log (|u₂| + 4) := Real.log_mul hpos_u1.ne' hpos_u2.ne'
            _ ≤ 2 * Real.log (|u₁| + 4) * Real.log (|u₂| + 4) := by
                nlinarith [hlog_ge1 u₁, hlog_ge1 u₂]
        have hdiv_le : ‖riemannZeta (1 + zs)‖ / L ≤ 20 * Real.log (|u₁| + 4) * Real.log (|u₂| + 4) := by
          calc ‖riemannZeta (1 + zs)‖ / L ≤ ‖riemannZeta (1 + zs)‖ := div_le_self (norm_nonneg _) (by linarith)
            _ ≤ 10 * Real.log (|(u₁ + u₂) / L| + 4) := hub
            _ ≤ 10 * (2 * Real.log (|u₁| + 4) * Real.log (|u₂| + 4)) := by gcongr
            _ = 20 * Real.log (|u₁| + 4) * Real.log (|u₂| + 4) := by ring
        have hC_ge : (20 : ℝ) ≤ C_z :=
          (by linarith : (20 : ℝ) ≤ M₀ + 40).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact hdiv_le.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge (zero_le_one.trans (hlog_ge1 u₁)))
          (zero_le_one.trans (hlog_ge1 u₂)))

/-- Polynomial domination of `(log(|u| + 4))^m` by `(1 + u^2)^(1/8)` for any `m : ℕ`. -/
lemma log_pow_le_one_add_sq_rpow_eighth (m : ℕ) :
    ∃ C_m > 0, ∀ u : ℝ, (Real.log (|u| + 4)) ^ m ≤ C_m * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by
  refine ⟨4 ^ m * (m.factorial : ℝ) * 4, by positivity, fun u => ?_⟩
  have hu4 : 0 < |u| + 4 := by linarith [abs_nonneg u]
  have hlog_nn : 0 ≤ (1 / 4 : ℝ) * Real.log (|u| + 4) := by
    have h1 : 1 ≤ |u| + 4 := by linarith [abs_nonneg u]
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
  have hexp := Real.pow_div_factorial_le_exp (x := (1 / 4 : ℝ) * Real.log (|u| + 4)) hlog_nn m
  have hexp_eq : Real.exp ((1 / 4 : ℝ) * Real.log (|u| + 4)) = (|u| + 4) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hu4, mul_comm]
  rw [hexp_eq, mul_pow] at hexp
  have hpow_le : (Real.log (|u| + 4)) ^ m ≤ 4 ^ m * (m.factorial : ℝ) * (|u| + 4) ^ (1 / 4 : ℝ) := by
    have hmfac : (0 : ℝ) < m.factorial := by positivity
    have h4m : (0 : ℝ) < 4 ^ m := by positivity
    rw [div_le_iff₀ hmfac] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp h4m.le
    have hcancel : 4 ^ m * ((1 / 4 : ℝ) ^ m * (Real.log (|u| + 4)) ^ m) = (Real.log (|u| + 4)) ^ m := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [hcancel] at hmul
    linarith
  have hsq_le : (|u| + 4) ^ (1 / 4 : ℝ) ≤ 4 * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by
    have hbase : |u| + 4 ≤ 16 * (1 + u ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (|u| + 4) ^ 2 ≤ (16 * Real.sqrt (1 + u ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : |u| ^ 2 = u ^ 2 := sq_abs u
        nlinarith [sq_nonneg (|u| - 4)]
      exact le_of_sq_le_sq hsq (by positivity)
    calc (|u| + 4) ^ (1 / 4 : ℝ)
        ≤ (16 * (1 + u ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hu4.le hbase (by norm_num)
      _ = (16 : ℝ) ^ (1 / 4 : ℝ) * ((1 + u ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 4 * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 by norm_num]
          have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
            have : (16 : ℝ) ≤ 4 ^ (4 : ℝ) := by norm_num
            calc (16 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (by norm_num) this (by norm_num)
              _ = 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right h16 (by positivity)
  calc (Real.log (|u| + 4)) ^ m
      ≤ 4 ^ m * (m.factorial : ℝ) * (|u| + 4) ^ (1 / 4 : ℝ) := hpow_le
    _ ≤ 4 ^ m * (m.factorial : ℝ) * (4 * (1 + u ^ 2) ^ (1 / 8 : ℝ)) := by gcongr
    _ = 4 ^ m * (m.factorial : ℝ) * 4 * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by ring

end GPYH1

namespace GPYH1
open Filter Finset Real MeasureTheory Set
open scoped Topology BigOperators ArithmeticFunction.Moebius

def B2 : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

lemma B2_eq_qaI_univ : B2 = OAI.LargePrimeGaps.qaI (Finset.univ : Finset (Fin 2)) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [huniv, OAI.LargePrimeGaps.qlB (by decide : (0 : Fin 2) ≠ 1)]
  rfl

lemma B2_card : B2.card = 3 := by decide

lemma B2_nonempty_mem : ∀ T ∈ B2, T.Nonempty := by
  intro T hT
  rw [B2_eq_qaI_univ] at hT
  exact (OAI.LargePrimeGaps.qey.mp hT).1

noncomputable def locZ (p : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  ∏ T ∈ B2, (1 - (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z T) ^ ((-1 : ℤ) ^ T.card)

noncomputable def locE (S : Finset ℕ) (p : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  1 + ((nuNat S p : ℝ) / (p : ℝ) : ℂ) *
    ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T

noncomputable def locG (S : Finset ℕ) (k : ℕ) (p : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  locE S p z * (locZ p z) ^ k

noncomputable def globalG (S : Finset ℕ) (k : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  ∏' p : Nat.Primes, locG S k p z

lemma qb4_B2_eq (z : Fin 2 → ℂ) :
    OAI.LargePrimeGaps.qb4 B2 z =
      riemannZeta (1 + z 0 + z 1) / (riemannZeta (1 + z 0) * riemannZeta (1 + z 1)) := by
  unfold OAI.LargePrimeGaps.qb4 B2
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Finset.card_singleton, Finset.card_pair h01,
    Finset.sum_singleton, Finset.sum_pair h01]
  norm_num [zpow_neg_one, zpow_two]
  rw [div_eq_mul_inv, mul_inv, add_assoc]
  ring

lemma qax_image_natCast (S : Finset ℕ) (p : ℕ) :
    OAI.LargePrimeGaps.qax (S.image Nat.cast) p = nuNat S p := by
  unfold OAI.LargePrimeGaps.qax nuNat
  have himg : (S.image (Nat.cast : ℕ → ℤ)).image (fun a : ℤ => a % (p : ℤ)) =
      (S.image (fun a : ℕ => a % p)).image (Nat.cast : ℕ → ℤ) := by
    ext x
    simp only [Finset.mem_image, exists_exists_and_eq_and]
    constructor <;> (rintro ⟨a, ha, rfl⟩; refine ⟨a, ha, ?_⟩; exact_mod_cast (Int.natCast_emod a p))
  rw [himg, Finset.card_image_of_injective _ Nat.cast_injective]

lemma locG_zero_eq_qR {S : Finset ℕ} {k p : ℕ} (hS : S.card = k) (hp : 2 ≤ p) :
    locG S k p (fun _ => 0) = (OAI.LargePrimeGaps.qR (S.image Nat.cast) p : ℂ) := by
  have hp_inv_ne : 1 - (p : ℂ)⁻¹ ≠ 0 := OAI.LargePrimeGaps.qcX hp
  have hcardZ : (S.image (Nat.cast : ℕ → ℤ)).card = k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, hS]
  have hsumB2 : (∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T) = -1 := by
    simp only [OAI.LargePrimeGaps.qcD, mul_one, B2_eq_qaI_univ]
    have hZ : (∑ T ∈ OAI.LargePrimeGaps.qaI (Finset.univ : Finset (Fin 2)), (-1 : ℤ) ^ T.card) = -1 :=
      OAI.LargePrimeGaps.qjJ ⟨0, Finset.mem_univ 0⟩
    exact_mod_cast hZ
  have hlocE : locE S p (fun _ => 0) = 1 - ((nuNat S p : ℝ) / (p : ℝ) : ℂ) := by
    unfold locE; rw [hsumB2]; ring
  have hlocZ : locZ p (fun _ => 0) = (1 - (p : ℂ)⁻¹)⁻¹ := by
    unfold locZ
    simp only [OAI.LargePrimeGaps.qcD, mul_one]
    rw [OAI.LargePrimeGaps.qkw B2 _ hp_inv_ne]
    have hZ : (∑ T ∈ B2, (-1 : ℤ) ^ T.card) = -1 := by decide
    rw [hZ, zpow_neg_one]
  unfold locG OAI.LargePrimeGaps.qR
  rw [hlocE, hlocZ, qax_image_natCast, hcardZ]
  push_cast
  simp only [inv_pow, div_eq_mul_inv, one_mul]

lemma globalG_zero_eq_singNat {S : Finset ℕ} {k : ℕ} (hS : S.card = k) :
    globalG S k (fun _ => 0) = (singNat S : ℂ) := by
  unfold globalG singNat
  exact ((OAI.LargePrimeGaps.qea (S.image Nat.cast)).congr_fun fun p =>
    locG_zero_eq_qR hS p.property.two_le).tprod_eq

lemma nuNat_eq_card_of_gt {S : Finset ℕ} {h p : ℕ} (hS_sub : S ⊆ Finset.Icc 1 h) (hp : h < p) :
    nuNat S p = S.card := by
  unfold nuNat
  have hid : S.image (fun a => a % p) = S := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha_lt : a < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS_sub ha)).2 hp
      rwa [Nat.mod_eq_of_lt ha_lt]
    · intro hx
      have hx_lt : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS_sub hx)).2 hp
      exact ⟨x, hx, Nat.mod_eq_of_lt hx_lt⟩
  rw [hid]

/-- For `p > h` and `S ∈ (Icc 1 h).powersetCard k`, `‖locG S k p z - 1‖ ≤ qM (3 * k) / p^2`. -/
lemma locG_tail_sub_one {S : Finset ℕ} {k h p : ℕ}
    (hS : S ∈ (Finset.Icc 1 h).powersetCard k) (hp_gt : h < p) (hp2 : 2 ≤ p)
    (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖locG S k p z - 1‖ ≤ OAI.LargePrimeGaps.qM (3 * k) / (p : ℝ) ^ 2 := by
  obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
  have hnu : nuNat S p = k := (nuNat_eq_card_of_gt hS_sub hp_gt).trans hS_card
  let sk : Finset (Fin k × Finset (Fin 2)) := (Finset.univ : Finset (Fin k)) ×ˢ B2
  have hsk_card : sk.card = 3 * k := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, B2_card, mul_comm]
  have hloc_qcb : locG S k p z = OAI.LargePrimeGaps.qcb sk
      (fun x => (-1 : ℤ) ^ x.2.card)
      (fun x => (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z x.2) 1 := by
    unfold locG locE locZ OAI.LargePrimeGaps.qcb
    rw [hnu]
    congr 1
    · rw [Complex.ofReal_one, one_mul]
      congr 1
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      ring
    · rw [Finset.prod_product]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hloc_qcb]
  have hr : (p : ℝ)⁻¹ ≤ 1 / 2 := OAI.LargePrimeGaps.qcU hp2
  have hb := OAI.LargePrimeGaps.qiN sk
    (fun x => (-1 : ℤ) ^ x.2.card)
    (fun x => (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z x.2)
    (by positivity : 0 ≤ (p : ℝ)⁻¹) hr
    zero_le_one (by norm_num : (1 : ℝ) ≤ 2) (by simp)
    (fun x _ => OAI.LargePrimeGaps.qdB x.2.card)
    (fun x _ => OAI.LargePrimeGaps.qby (by omega) z x.2 (fun i _ => hz i))
  rw [hsk_card] at hb
  simpa only [OAI.LargePrimeGaps.qM, Nat.cast_mul, Nat.cast_ofNat, inv_pow, div_eq_mul_inv] using hb

/-- Pointwise exponential bound `‖locG S k p z‖ ≤ exp(9 * k * p⁻¹)` for `p ≥ 2` and `0 ≤ (z i).re`. -/
lemma locG_norm_le {S : Finset ℕ} {k p : ℕ} (hS : S.card = k) (hp2 : 2 ≤ p)
    (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖locG S k p z‖ ≤ Real.exp (9 * (k : ℝ) * (p : ℝ)⁻¹) := by
  have hnu : (nuNat S p : ℝ) ≤ k := by exact_mod_cast (hS ▸ nuNat_le_card S p)
  have hsum_norm : ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖ ≤ 3 := by
    calc ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖
        ≤ ∑ T ∈ B2, ‖(-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖ := norm_sum_le _ _
      _ ≤ ∑ _T ∈ B2, (1 : ℝ) := Finset.sum_le_sum fun T _ => by
          simpa using OAI.LargePrimeGaps.qgw (by omega) z T (fun i _ => hz i)
      _ = 3 := by simp [B2_card]
  have hE_le : ‖locE S p z‖ ≤ Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) := by
    unfold locE
    have hnn : 0 ≤ (nuNat S p : ℝ) / p := by positivity
    have hc_norm : ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ = (nuNat S p : ℝ) / p := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ‖1 + ((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖
        ≤ 1 + ((nuNat S p : ℝ) / p) * ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖ := by
          simpa [norm_mul, hc_norm] using norm_add_le (1 : ℂ)
            (((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T)
      _ ≤ 1 + ((k : ℝ) / p) * 3 := by gcongr
      _ = 3 * (k : ℝ) * (p : ℝ)⁻¹ + 1 := by ring
      _ ≤ Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) := Real.add_one_le_exp _
  have hZ_le : ‖(locZ p z) ^ k‖ ≤ Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) := by
    rw [norm_pow]
    have h1 := OAI.LargePrimeGaps.qk6 hp2 B2 z (fun _ _ i _ => hz i)
    rw [B2_card] at h1
    calc ‖locZ p z‖ ^ k ≤ (Real.exp (2 * (3 : ℕ) * (p : ℝ)⁻¹)) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) h1 k
      _ = Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  unfold locG
  rw [norm_mul]
  calc ‖locE S p z‖ * ‖locZ p z ^ k‖
      ≤ Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) * Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) :=
        mul_le_mul hE_le hZ_le (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (9 * (k : ℝ) * (p : ℝ)⁻¹) := by rw [← Real.exp_add]; congr 1; ring

/-- Lipschitz bound in `z` for `locG S k p z - locG S k p 0` at a single prime `p ≥ 2`. -/
lemma locG_sub_zero_le {S : Finset ℕ} {k p : ℕ} (hS : S.card = k) (hp2 : 2 ≤ p)
    (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖locG S k p z - locG S k p (fun _ => 0)‖ ≤
      Real.exp (9 * (k : ℝ) * (p : ℝ)⁻¹) *
        ((3 + 12 * Real.exp 3) * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * ∑ i : Fin 2, ‖z i‖) := by
  let Z : ℝ := ∑ i : Fin 2, ‖z i‖
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hnu : (nuNat S p : ℝ) ≤ k := by exact_mod_cast (hS ▸ nuNat_le_card S p)
  have hp_inv_half : (p : ℝ)⁻¹ ≤ 1 / 2 := OAI.LargePrimeGaps.qcU hp2
  have hdE : ‖locE S p z - locE S p (fun _ => 0)‖ ≤ 3 * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z := by
    have hid : locE S p z - locE S p (fun _ => 0) =
        ((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1) := by
      simp only [locE, OAI.LargePrimeGaps.qcD, mul_one, Finset.sum_sub_distrib, mul_sub]; ring
    rw [hid, norm_mul]
    have hnn : 0 ≤ (nuNat S p : ℝ) / p := by positivity
    have hcoeff : ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ ≤ (k : ℝ) * (p : ℝ)⁻¹ := by
      have : ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ = (nuNat S p : ℝ) / p := by
        rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [this, div_eq_mul_inv]; gcongr
    have hsum : ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1)‖ ≤ 3 * (Real.log p * Z) := by
      calc ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1)‖
          ≤ ∑ T ∈ B2, ‖(-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _T ∈ B2, Real.log p * Z := Finset.sum_le_sum fun T _ => by
            rw [norm_mul, show ‖(-1 : ℂ) ^ T.card‖ = 1 by simp, one_mul]
            exact (OAI.LargePrimeGaps.qgx (by omega) z T (fun i _ => hz i)).trans
              (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _) hlog_nn)
        _ = 3 * (Real.log p * Z) := by simp [B2_card]
    calc ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ * ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1)‖
        ≤ ((k : ℝ) * (p : ℝ)⁻¹) * (3 * (Real.log p * Z)) := mul_le_mul hcoeff hsum (norm_nonneg _) (by positivity)
      _ = 3 * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z := by ring
  have hZ1_z : ‖locZ p z‖ ≤ Real.exp (6 * (p : ℝ)⁻¹) := by
    have h := OAI.LargePrimeGaps.qk6 hp2 B2 z (fun _ _ i _ => hz i)
    rw [B2_card] at h; exact h.trans_eq (by congr 1; push_cast; ring)
  have hZ1_0 : ‖locZ p (fun _ => 0)‖ ≤ Real.exp (6 * (p : ℝ)⁻¹) := by
    have h := OAI.LargePrimeGaps.qk6 hp2 B2 (fun _ : Fin 2 => (0 : ℂ)) (by simp)
    rw [B2_card] at h; exact h.trans_eq (by congr 1; push_cast; ring)
  have hdZ1 : ‖locZ p z - locZ p (fun _ => 0)‖ ≤
      12 * Real.exp 3 * (p : ℝ)⁻¹ * Real.log p * Z := by
    have h := OAI.LargePrimeGaps.qke hp2 B2 z hz
    have h0_eq : locZ p (fun _ => 0) = ∏ T ∈ B2, (1 - (p : ℂ)⁻¹) ^ ((-1 : ℤ) ^ T.card) := by
      unfold locZ; simp [OAI.LargePrimeGaps.qcD]
    rw [B2_card] at h
    have hexp_le3 : Real.exp (2 * (3 : ℕ) * (p : ℝ)⁻¹) ≤ Real.exp 3 :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hstep : ‖locZ p z - locZ p (fun _ => 0)‖ ≤
        Real.exp (2 * (3 : ℕ) * (p : ℝ)⁻¹) * (4 * (3 : ℕ) * (p : ℝ)⁻¹ * Real.log p * Z) := by
      rw [h0_eq]; exact h
    calc ‖locZ p z - locZ p (fun _ => 0)‖
        ≤ Real.exp 3 * (4 * (3 : ℕ) * (p : ℝ)⁻¹ * Real.log p * Z) :=
          hstep.trans (mul_le_mul_of_nonneg_right hexp_le3 (by positivity))
      _ = 12 * Real.exp 3 * (p : ℝ)⁻¹ * Real.log p * Z := by push_cast; ring
  have hdZk : ‖(locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k‖ ≤
      Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) * (12 * Real.exp 3 * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z) := by
    have hpow_prod : ∀ w : ℂ, w ^ k = ∏ _i ∈ Finset.range k, w := fun w => by simp [Finset.prod_const]
    rw [hpow_prod (locZ p z), hpow_prod (locZ p (fun _ => 0))]
    have hds := OAI.LargePrimeGaps.qdS (Finset.range k)
      (fun _ => locZ p z) (fun _ => locZ p (fun _ => 0))
      (fun _ => Real.exp (6 * (p : ℝ)⁻¹))
      (fun _ => 12 * Real.exp 3 * (p : ℝ)⁻¹ * Real.log p * Z)
      (fun _ _ => Real.one_le_exp (by positivity))
      (fun _ _ => hZ1_z) (fun _ _ => hZ1_0) (fun _ _ => hdZ1)
    refine hds.trans_eq ?_
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Real.exp_nat_mul]
    congr 1 <;> ring
  have hE0_le : ‖locE S p (fun _ => 0)‖ ≤ Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) := by
    unfold locE
    have hnn : 0 ≤ (nuNat S p : ℝ) / p := by positivity
    have hc_norm : ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ = (nuNat S p : ℝ) / p := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hsum0 : ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T‖ ≤ 3 := by
      calc ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T‖
          ≤ ∑ T ∈ B2, ‖(-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T‖ := norm_sum_le _ _
        _ = 3 := by simp [OAI.LargePrimeGaps.qcD, B2_card]
    calc ‖1 + ((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T‖
        ≤ 1 + ((nuNat S p : ℝ) / p) * 3 := by
          have h1 := norm_add_le (1 : ℂ) (((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T)
          rw [norm_one, norm_mul, hc_norm] at h1
          exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum0 hnn) 1)
      _ ≤ 1 + ((k : ℝ) / p) * 3 := by gcongr
      _ = 3 * (k : ℝ) * (p : ℝ)⁻¹ + 1 := by ring
      _ ≤ Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) := Real.add_one_le_exp _
  have hZk_le : ‖(locZ p z) ^ k‖ ≤ Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hZ1_z k).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hsplitG : locG S k p z - locG S k p (fun _ => 0) =
      (locE S p z - locE S p (fun _ => 0)) * (locZ p z) ^ k +
        locE S p (fun _ => 0) * ((locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k) := by
    unfold locG; ring
  rw [hsplitG]
  have hexp3_ge1 : 1 ≤ Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) := Real.one_le_exp (by positivity)
  calc ‖(locE S p z - locE S p (fun _ => 0)) * (locZ p z) ^ k +
        locE S p (fun _ => 0) * ((locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k)‖
      ≤ ‖locE S p z - locE S p (fun _ => 0)‖ * ‖(locZ p z) ^ k‖ +
          ‖locE S p (fun _ => 0)‖ * ‖(locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k‖ := by
        simpa only [norm_mul] using norm_add_le
          ((locE S p z - locE S p (fun _ => 0)) * (locZ p z) ^ k)
          (locE S p (fun _ => 0) * ((locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k))
    _ ≤ (3 * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z) * Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) +
          Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) *
            (Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) * (12 * Real.exp 3 * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z)) := by
        gcongr
    _ ≤ Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) *
          ((3 * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z) * Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹)) +
          Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) *
            (Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) * (12 * Real.exp 3 * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z)) := by
        exact add_le_add (le_mul_of_one_le_left (by positivity) hexp3_ge1) le_rfl
    _ = Real.exp (9 * (k : ℝ) * (p : ℝ)⁻¹) *
          ((3 + 12 * Real.exp 3) * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z) := by
        have : Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) * Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹) =
            Real.exp (9 * (k : ℝ) * (p : ℝ)⁻¹) := by rw [← Real.exp_add]; congr 1; ring
        calc _ = (Real.exp (3 * (k : ℝ) * (p : ℝ)⁻¹) * Real.exp (6 * (k : ℝ) * (p : ℝ)⁻¹)) *
              ((3 + 12 * Real.exp 3) * (k : ℝ) * (p : ℝ)⁻¹ * Real.log p * Z) := by ring
          _ = _ := by rw [this]

/-- Summability and tail bound of `‖locG S k p z - 1‖` for `p > h` (`h ≥ 1`). -/
lemma summable_locG_sub_one {S : Finset ℕ} {k h : ℕ} (hh : 1 ≤ h)
    (hS : S ∈ (Finset.Icc 1 h).powersetCard k) (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    Summable (fun p : Nat.Primes => ‖locG S k p z - 1‖) ∧
      (∑' p : {p : Nat.Primes // p ∉ OAI.LargePrimeGaps.qaK h}, ‖locG S k p.val z - 1‖) ≤
        OAI.LargePrimeGaps.qM (3 * k) / (h : ℝ) := by
  have htail := OAI.LargePrimeGaps.qc7
    (fun p : {p : Nat.Primes // p ∉ OAI.LargePrimeGaps.qaK h} => (p.val : ℕ))
    (fun _ _ he => Subtype.ext (Subtype.ext he)) (by omega : 0 < h)
    (fun p => by have := p.property; simpa only [OAI.LargePrimeGaps.qdD, not_le] using this)
    (fun p => ‖locG S k p.val z - 1‖)
    (OAI.LargePrimeGaps.qbp (3 * k)) (fun _ => norm_nonneg _)
    (fun p => locG_tail_sub_one hS
      (by have := p.property; simpa only [OAI.LargePrimeGaps.qdD, not_le] using this)
      p.val.property.two_le z hz)
  exact ⟨(OAI.LargePrimeGaps.qaK h).summable_compl_iff.mp htail.1, htail.2⟩

/-- Uniform upper bound and singular-series approximation for `globalG S k z` (`h ≥ 2`). -/
theorem globalG_bounds {S : Finset ℕ} {k h : ℕ} (hh2 : 2 ≤ h)
    (hS : S ∈ (Finset.Icc 1 h).powersetCard k) (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖globalG S k z‖ ≤ Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h + OAI.LargePrimeGaps.qM (3 * k) / h) ∧
      ‖globalG S k z - (singNat S : ℂ)‖ ≤
        Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) *
          ((Real.exp (9 * (k : ℝ)) * ((3 + 12 * Real.exp 3) * (k : ℝ)) * Real.log h *
              (∑ i : Fin 2, ‖z i‖) * OAI.LargePrimeGaps.qC h) +
            2 * (Real.exp (OAI.LargePrimeGaps.qM (3 * k) / h) - 1)) := by
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hh1 : 1 ≤ h := by omega
  obtain ⟨hf_sum, hf_tail⟩ := summable_locG_sub_one hh1 hS z hz
  obtain ⟨hg_sum, hg_tail⟩ := summable_locG_sub_one hh1 hS (fun _ => 0) (by simp)
  constructor
  · -- Upper bound on `‖globalG S k z‖`
    unfold globalG
    rw [OAI.LargePrimeGaps.qfV (OAI.LargePrimeGaps.qaK h) hf_sum, norm_mul]
    have hpref : ‖∏ p ∈ OAI.LargePrimeGaps.qaK h, locG S k p z‖ ≤
        Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) := by
      rw [norm_prod]
      calc ∏ p ∈ OAI.LargePrimeGaps.qaK h, ‖locG S k p z‖
          ≤ ∏ p ∈ OAI.LargePrimeGaps.qaK h, Real.exp (9 * (k : ℝ) * (p : ℝ)⁻¹) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => locG_norm_le hS_card p.property.two_le z hz
        _ = Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) := by
            rw [← Real.exp_sum]; congr 1; simp [OAI.LargePrimeGaps.qC, Finset.mul_sum]
    have hcompl : ‖∏' p : {p : Nat.Primes // p ∉ OAI.LargePrimeGaps.qaK h}, locG S k p.val z‖ ≤
        Real.exp (OAI.LargePrimeGaps.qM (3 * k) / h) := by
      have ht := OAI.LargePrimeGaps.qeF (hf_sum.subtype (fun p => p ∉ OAI.LargePrimeGaps.qaK h))
      have htri := norm_le_norm_sub_add (∏' p : {p : Nat.Primes // p ∉ OAI.LargePrimeGaps.qaK h}, locG S k p.val z) 1
      rw [norm_one] at htri
      have hexp := Real.exp_le_exp.mpr hf_tail
      linarith
    exact (mul_le_mul hpref hcompl (norm_nonneg _) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  · -- Difference bound `‖globalG S k z - singNat S‖`
    rw [← globalG_zero_eq_singNat hS_card]
    unfold globalG
    let b : Nat.Primes → ℝ := fun p => Real.exp (9 * (k : ℝ) * (p : ℝ)⁻¹)
    let Z : ℝ := ∑ i : Fin 2, ‖z i‖
    have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ => norm_nonneg _
    let e : Nat.Primes → ℝ := fun p =>
      Real.exp (9 * (k : ℝ)) * ((3 + 12 * Real.exp 3) * (k : ℝ)) * Real.log h * Z * (p : ℝ)⁻¹
    have hkg := OAI.LargePrimeGaps.qkg (OAI.LargePrimeGaps.qaK h) hf_sum hg_sum b e
      (fun p _ => Real.one_le_exp (by positivity))
      (fun p _ => locG_norm_le hS_card p.property.two_le z hz)
      (fun p _ => locG_norm_le hS_card p.property.two_le (fun _ => 0) (by simp))
      (fun p hp => by
        have hp_le_h : (p.val : ℕ) ≤ h := (OAI.LargePrimeGaps.qdD h p).mp hp
        have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
        have hlog_le : Real.log (p.val : ℝ) ≤ Real.log h := Real.log_le_log hp0 (by exact_mod_cast hp_le_h)
        have hp_inv_le1 : (p.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast p.property.one_le)
        have hexp_le : Real.exp (9 * (k : ℝ) * (p.val : ℝ)⁻¹) ≤ Real.exp (9 * (k : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hp_inv_le1)
        have h1 := locG_sub_zero_le hS_card p.property.two_le z hz
        calc ‖locG S k p z - locG S k p (fun _ => 0)‖
            ≤ Real.exp (9 * (k : ℝ)) * ((3 + 12 * Real.exp 3) * (k : ℝ) * (p.val : ℝ)⁻¹ * Real.log h * Z) := by
              refine h1.trans (mul_le_mul hexp_le ?_ (by positivity) (Real.exp_pos _).le)
              gcongr
          _ = e p := by dsimp [e]; ring)
    have hb_prod : (∏ p ∈ OAI.LargePrimeGaps.qaK h, b p) = Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) := by
      dsimp [b, OAI.LargePrimeGaps.qC]; rw [← Real.exp_sum, Finset.mul_sum]
    have he_sum : (∑ p ∈ OAI.LargePrimeGaps.qaK h, e p) =
        Real.exp (9 * (k : ℝ)) * ((3 + 12 * Real.exp 3) * (k : ℝ)) * Real.log h * Z * OAI.LargePrimeGaps.qC h := by
      simp only [e, OAI.LargePrimeGaps.qC, Finset.mul_sum]
    rw [hb_prod, he_sum] at hkg
    calc _ ≤ Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) *
            ((Real.exp (9 * (k : ℝ)) * ((3 + 12 * Real.exp 3) * (k : ℝ)) * Real.log h * Z * OAI.LargePrimeGaps.qC h) +
              (Real.exp (OAI.LargePrimeGaps.qM (3 * k) / h) - 1) +
              (Real.exp (OAI.LargePrimeGaps.qM (3 * k) / h) - 1)) := by
          refine hkg.trans ?_; gcongr
      _ = _ := by dsimp [Z]; ring

/-- 2-variable squarefree Dirichlet series term at `(d₁, d₂) : ℕ × ℕ`. -/
noncomputable def sqfreePairTerm (S : Finset ℕ) (z : Fin 2 → ℂ) (d : ℕ × ℕ) : ℂ :=
  if Squarefree d.1 ∧ Squarefree d.2 then
    (μ d.1 : ℂ) * (μ d.2 : ℂ) * (nuProd S (Nat.lcm d.1 d.2) : ℂ) / (Nat.lcm d.1 d.2 : ℂ) *
      (d.1 : ℂ) ^ (-z 0) * (d.2 : ℂ) ^ (-z 1)
  else 0

/-- Exact Euler product factorization of `∑' d : ℕ × ℕ, sqfreePairTerm S z d` on `Re(z_i) ≥ ε > 0`. -/
theorem sqfree_pair_euler_eq {S : Finset ℕ} {k h : ℕ} (hh1 : 1 ≤ h)
    (hS : S ∈ (Finset.Icc 1 h).powersetCard k) {z : Fin 2 → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ i : Fin 2, ε ≤ (z i).re) :
    Summable (fun d : ℕ × ℕ => ‖sqfreePairTerm S z d‖) ∧
      (∑' d : ℕ × ℕ, sqfreePairTerm S z d) =
        globalG S k z * (riemannZeta (1 + z 0 + z 1) / (riemannZeta (1 + z 0) * riemannZeta (1 + z 1))) ^ k := by
  classical
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hz_nn : ∀ i : Fin 2, 0 ≤ (z i).re := fun i => hε.le.trans (hz i)
  let Ac : ℕ → Finset (Finset (Fin 2)) := fun _ => B2
  let wS : (p : Nat.Primes) → {T // T ∈ Ac p} → ℂ := fun p T =>
    ((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ((-1 : ℂ) ^ T.val.card * OAI.LargePrimeGaps.qr p z T.val)
  -- 1. Summability of `qaT wS`
  have hwS_bound : ∀ p : Nat.Primes, OAI.LargePrimeGaps.qaT wS p ≤ (3 * (k : ℝ)) / (p : ℝ) ^ (1 + ε) := by
    intro p
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hnu : (nuNat S p : ℝ) ≤ k := by exact_mod_cast (hS_card ▸ nuNat_le_card S p)
    have hpt : ∀ T : {T // T ∈ Ac p}, ‖wS p T‖ ≤ (k : ℝ) / (p : ℝ) ^ (1 + ε) := by
      intro T
      change ‖((nuNat S p.val : ℝ) / (p.val : ℝ) : ℂ) * ((-1 : ℂ) ^ T.val.card * OAI.LargePrimeGaps.qr p.val z T.val)‖ ≤ _
      rw [norm_mul, norm_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have h1 : ‖(-1 : ℂ) ^ T.val.card‖ = 1 := by simp
      rw [h1, one_mul]
      have hqr := OAI.LargePrimeGaps.qiO p.property.one_le z T.val (B2_nonempty_mem T.val T.property)
        hε.le (fun i _ => hz i)
      calc ((nuNat S p : ℝ) / p.val) * ‖OAI.LargePrimeGaps.qr p z T.val‖
          ≤ ((k : ℝ) / p.val) * (p.val : ℝ) ^ (-ε) :=
            mul_le_mul (div_le_div_of_nonneg_right hnu hp0.le) hqr (norm_nonneg _) (by positivity)
        _ = (k : ℝ) / (p.val : ℝ) ^ (1 + ε) := by
            rw [Real.rpow_neg hp0.le, Real.rpow_add hp0, Real.rpow_one]; field_simp
    calc OAI.LargePrimeGaps.qaT wS p
        ≤ ∑ _T : {T // T ∈ Ac p}, (k : ℝ) / (p : ℝ) ^ (1 + ε) := Finset.sum_le_sum fun T _ => hpt T
      _ = (3 * (k : ℝ)) / (p : ℝ) ^ (1 + ε) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Ac, B2_card, nsmul_eq_mul]
          push_cast; ring
  have hsum_qaT : Summable (OAI.LargePrimeGaps.qaT wS) := by
    have hs := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + ε)).comp_injective
      (fun p q : Nat.Primes => Subtype.ext)
    have hs' : Summable (fun p : Nat.Primes => (3 * (k : ℝ)) / (p : ℝ) ^ (1 + ε)) := by
      simpa only [Function.comp_def, mul_one_div] using hs.mul_left (3 * (k : ℝ))
    exact hs'.of_nonneg_of_le (OAI.LargePrimeGaps.qbw wS) hwS_bound
  -- 2. `HasProd` of `locE S p z` equals `∑' c, qaS wS c` AND `globalG S k z * (qb4 B2 z) ^ k`
  have hHasProd_E1 : HasProd (fun p : Nat.Primes => locE S p z)
      (∑' c : OAI.LargePrimeGaps.q4 (fun p : Nat.Primes => {T // T ∈ Ac p}), OAI.LargePrimeGaps.qaS wS c) := by
    refine (OAI.LargePrimeGaps.qlx wS hsum_qaT).congr_fun fun p => ?_
    unfold locE
    dsimp only [wS, Ac]
    rw [← Finset.mul_sum, Finset.sum_coe_sort B2 (fun T => (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p.val z T)]
  have hHasProd_G : HasProd (fun p : Nat.Primes => locG S k p z) (globalG S k z) :=
    (OAI.LargePrimeGaps.qa2 (summable_locG_sub_one hh1 hS z hz_nn).1).hasProd
  have hHasProd_Z : HasProd (fun p : Nat.Primes =>
      (∏ T ∈ B2, (1 - (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z T) ^ (-((-1 : ℤ) ^ T.card))) ^ k)
      ((OAI.LargePrimeGaps.qb4 B2 z) ^ k) :=
    (OAI.LargePrimeGaps.qjM B2 z B2_nonempty_mem (fun i => hε.trans_le (hz i))).pow k
  have hHasProd_E2 : HasProd (fun p : Nat.Primes => locE S p z)
      (globalG S k z * (OAI.LargePrimeGaps.qb4 B2 z) ^ k) := by
    refine (hHasProd_G.mul hHasProd_Z).congr_fun fun p => ?_
    unfold locG locZ
    rw [mul_assoc, ← mul_pow]
    have hcancel : (∏ T ∈ B2, (1 - (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z T) ^ ((-1 : ℤ) ^ T.card)) *
        (∏ T ∈ B2, (1 - (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z T) ^ (-((-1 : ℤ) ^ T.card))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun T _ => ?_
      rw [← zpow_add₀ (OAI.LargePrimeGaps.qji p.property.two_le z T (fun i _ => hz_nn i)),
        add_neg_cancel, zpow_zero]
    rw [hcancel, one_pow, mul_one]
  have htsum_c_eq : (∑' c : OAI.LargePrimeGaps.q4 (fun p : Nat.Primes => {T // T ∈ Ac p}), OAI.LargePrimeGaps.qaS wS c) =
      globalG S k z * (riemannZeta (1 + z 0 + z 1) / (riemannZeta (1 + z 0) * riemannZeta (1 + z 1))) ^ k := by
    rw [hHasProd_E1.unique hHasProd_E2, qb4_B2_eq]
  -- 3. Bijection `e : q4 ... ≃ S_set`
  let S_set : Set (ℕ × ℕ) := {d | Squarefree d.1 ∧ Squarefree d.2}
  let e1 := OAI.LargePrimeGaps.qdI Ac (fun _ => B2_nonempty_mem)
  let e2 : OAI.LargePrimeGaps.qB Ac ≃ S_set :=
    { toFun := fun d => ⟨(d.val 0, d.val 1), ⟨d.property.1 0, d.property.1 1⟩⟩
      invFun := fun x => ⟨![x.val.1, x.val.2], ⟨fun i => by fin_cases i <;> simp [x.property.1, x.property.2],
        fun p hne => by
          dsimp [Ac]; rw [B2_eq_qaI_univ, OAI.LargePrimeGaps.qey]
          exact ⟨hne, Finset.subset_univ _⟩⟩⟩
      left_inv := fun d => Subtype.ext (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun x => Subtype.ext rfl }
  let e := e1.trans e2
  -- Show `qaS wS c = sqfreePairTerm S z (e c).val` for every `c`
  have hterm_eq : ∀ c : OAI.LargePrimeGaps.q4 (fun p : Nat.Primes => {T // T ∈ Ac p}),
      OAI.LargePrimeGaps.qaS wS c = sqfreePairTerm S z (e c).val := by
    intro c
    let d₀ := OAI.LargePrimeGaps.qag c 0
    let d₁ := OAI.LargePrimeGaps.qag c 1
    have hd₀_sq : Squarefree d₀ := OAI.LargePrimeGaps.qc0 c 0
    have hd₁_sq : Squarefree d₁ := OAI.LargePrimeGaps.qc0 c 1
    have he_val : (e c).val = (d₀, d₁) := rfl
    -- Show `Nat.lcm d₀ d₁ = ∏ p ∈ c.1, (p.val : ℕ)` and `Squarefree (Nat.lcm d₀ d₁)`
    let P : ℕ := ∏ p ∈ c.1, (p.val : ℕ)
    have hP_sq : Squarefree P := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p _ q _ hpq
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes p.property q.property).mpr
          fun he => hpq (Subtype.ext he))
      · intro p _; exact p.property.prime.squarefree
    have hd₀_dvd : d₀ ∣ P := by
      rw [← Nat.prod_primeFactors_of_squarefree hd₀_sq, ← Nat.prod_primeFactors_of_squarefree hP_sq]
      apply Finset.prod_dvd_prod_of_subset
      intro q hq
      obtain ⟨hqP, hdvd0, _⟩ := Nat.mem_primeFactors.mp hq
      rw [Nat.mem_primeFactors]
      refine ⟨hqP, ?_, hP_sq.ne_zero⟩
      let qp : Nat.Primes := ⟨q, hqP⟩
      have hi0 : (0 : Fin 2) ∈ OAI.LargePrimeGaps.qai c qp := (OAI.LargePrimeGaps.qe4 c qp 0).mp hdvd0
      have hmem : qp ∈ c.1 := by by_contra hnot; simp [OAI.LargePrimeGaps.qdu c hnot] at hi0
      exact Finset.dvd_prod_of_mem _ hmem
    have hd₁_dvd : d₁ ∣ P := by
      rw [← Nat.prod_primeFactors_of_squarefree hd₁_sq, ← Nat.prod_primeFactors_of_squarefree hP_sq]
      apply Finset.prod_dvd_prod_of_subset
      intro q hq
      obtain ⟨hqP, hdvd1, _⟩ := Nat.mem_primeFactors.mp hq
      rw [Nat.mem_primeFactors]
      refine ⟨hqP, ?_, hP_sq.ne_zero⟩
      let qp : Nat.Primes := ⟨q, hqP⟩
      have hi1 : (1 : Fin 2) ∈ OAI.LargePrimeGaps.qai c qp := (OAI.LargePrimeGaps.qe4 c qp 1).mp hdvd1
      have hmem : qp ∈ c.1 := by by_contra hnot; simp [OAI.LargePrimeGaps.qdu c hnot] at hi1
      exact Finset.dvd_prod_of_mem _ hmem
    have hlcm_dvd_P : Nat.lcm d₀ d₁ ∣ P := Nat.lcm_dvd hd₀_dvd hd₁_dvd
    have hlcm_sq : Squarefree (Nat.lcm d₀ d₁) := hP_sq.squarefree_of_dvd hlcm_dvd_P
    have hlcm_eq_P : Nat.lcm d₀ d₁ = P := by
      apply (Nat.Squarefree.ext_iff hlcm_sq hP_sq).mpr
      intro q hq
      let qp : Nat.Primes := ⟨q, hq⟩
      have hq_P : q ∣ P ↔ qp ∈ c.1 := by
        rw [hq.prime.dvd_finsetProd_iff]
        constructor
        · rintro ⟨p, hp_mem, hpq⟩
          have heq : qp = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq hq p.property).mp hpq)
          rwa [heq]
        · intro hmem; exact ⟨qp, hmem, dvd_refl q⟩
      have hq_lcm : q ∣ Nat.lcm d₀ d₁ ↔ qp ∈ c.1 := by
        constructor
        · intro hdvd
          rcases hq.dvd_mul.mp (dvd_trans hdvd (Nat.lcm_dvd_mul d₀ d₁)) with h0 | h1
          · have hi0 : (0 : Fin 2) ∈ OAI.LargePrimeGaps.qai c qp := (OAI.LargePrimeGaps.qe4 c qp 0).mp h0
            by_contra hnot; simp [OAI.LargePrimeGaps.qdu c hnot] at hi0
          · have hi1 : (1 : Fin 2) ∈ OAI.LargePrimeGaps.qai c qp := (OAI.LargePrimeGaps.qe4 c qp 1).mp h1
            by_contra hnot; simp [OAI.LargePrimeGaps.qdu c hnot] at hi1
        · intro hmem
          obtain ⟨i, hi⟩ := B2_nonempty_mem _ (c.2 ⟨qp, hmem⟩).property
          have hi' : i ∈ OAI.LargePrimeGaps.qai c qp := by rwa [OAI.LargePrimeGaps.qbc c hmem]
          have hd_i : q ∣ OAI.LargePrimeGaps.qag c i := (OAI.LargePrimeGaps.qe4 c qp i).mpr hi'
          fin_cases i
          · exact dvd_trans hd_i (Nat.dvd_lcm_left d₀ d₁)
          · exact dvd_trans hd_i (Nat.dvd_lcm_right d₀ d₁)
      rw [hq_lcm, hq_P]
    let valP : Nat.Primes → ℕ := fun p => (p : ℕ)
    have hvalP_inj : Function.Injective valP := fun _ _ h => Subtype.ext h
    have hpf_eq : (Nat.lcm d₀ d₁).primeFactors = c.1.image valP := by
      rw [hlcm_eq_P]
      ext q
      simp only [Nat.mem_primeFactors, hP_sq.ne_zero, ne_eq, not_false_eq_true, and_true, Finset.mem_image, valP]
      constructor
      · rintro ⟨hqP, hdvd⟩
        rw [hqP.prime.dvd_finsetProd_iff] at hdvd
        obtain ⟨p, hp_mem, hpq⟩ := hdvd
        exact ⟨p, hp_mem, ((Nat.prime_dvd_prime_iff_eq hqP p.property).mp hpq).symm⟩
      · rintro ⟨p, hp_mem, rfl⟩
        exact ⟨p.property, Finset.dvd_prod_of_mem _ hp_mem⟩
    have hnuProd_eq : (nuProd S (Nat.lcm d₀ d₁) : ℂ) = ∏ p ∈ c.1, (nuNat S p.val : ℂ) := by
      unfold nuProd
      rw [hpf_eq, Finset.prod_image (fun p _ q _ h => hvalP_inj h), Nat.cast_prod]
    have hlcm_cast : (Nat.lcm d₀ d₁ : ℂ) = ∏ p ∈ c.1, (p.val : ℂ) := by
      rw [hlcm_eq_P, Nat.cast_prod]
    have hmu_eq : (μ d₀ : ℂ) * (μ d₁ : ℂ) = ∏ p ∈ c.1, (-1 : ℂ) ^ (OAI.LargePrimeGaps.qai c p).card := by
      have hZ := OAI.LargePrimeGaps.qiq c
      rw [Fin.prod_univ_two] at hZ
      dsimp [d₀, d₁]
      exact_mod_cast hZ
    have hcpow_eq : (d₀ : ℂ) ^ (-z 0) * (d₁ : ℂ) ^ (-z 1) =
        ∏ p ∈ c.1, OAI.LargePrimeGaps.qr p.val z (OAI.LargePrimeGaps.qai c p) := by
      have hd0_ne : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_sq.ne_zero
      have hd1_ne : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_sq.ne_zero
      rw [OAI.LargePrimeGaps.qlX c z, Fin.sum_univ_two, neg_add, Complex.exp_add,
        Complex.cpow_def_of_ne_zero hd0_ne, Complex.cpow_def_of_ne_zero hd1_ne,
        ← Complex.natCast_log, ← Complex.natCast_log]
      congr 1 <;> (congr 1; ring)
    -- Assemble `qaS wS c`
    rw [he_val]
    unfold sqfreePairTerm
    rw [if_pos ⟨hd₀_sq, hd₁_sq⟩]
    have hlcm_ne : (Nat.lcm d₀ d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hlcm_sq.ne_zero
    have hdiv_prod : ((nuProd S (Nat.lcm d₀ d₁) : ℂ) / (Nat.lcm d₀ d₁ : ℂ)) =
        ∏ p ∈ c.1, ((nuNat S p.val : ℝ) / (p.val : ℝ) : ℂ) := by
      rw [hnuProd_eq, hlcm_cast, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      push_cast; rfl
    have hrhs : (μ d₀ : ℂ) * (μ d₁ : ℂ) * (nuProd S (Nat.lcm d₀ d₁) : ℂ) / (Nat.lcm d₀ d₁ : ℂ) *
        (d₀ : ℂ) ^ (-z 0) * (d₁ : ℂ) ^ (-z 1) =
        ((nuProd S (Nat.lcm d₀ d₁) : ℂ) / (Nat.lcm d₀ d₁ : ℂ)) *
          ((μ d₀ : ℂ) * (μ d₁ : ℂ)) * ((d₀ : ℂ) ^ (-z 0) * (d₁ : ℂ) ^ (-z 1)) := by ring
    rw [hrhs, hdiv_prod, hmu_eq, hcpow_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    unfold OAI.LargePrimeGaps.qaS wS
    rw [← Finset.prod_coe_sort c.1]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← OAI.LargePrimeGaps.qbc c p.property]
    ring
  -- 4. Transport summability and `tsum` from `q4` to `ℕ × ℕ`!
  have hsum_c_norm : Summable (fun c => ‖OAI.LargePrimeGaps.qaS wS c‖) :=
    OAI.LargePrimeGaps.qcZ wS hsum_qaT
  have hsum_sub_norm : Summable (fun x : S_set => ‖sqfreePairTerm S z x.val‖) := by
    rw [← e.summable_iff]
    exact hsum_c_norm.congr fun c => congrArg norm (hterm_eq c)
  have hsum_all_norm : Summable (fun d : ℕ × ℕ => ‖sqfreePairTerm S z d‖) := by
    refine summable_of_sum_le (c := ∑' x : S_set, ‖sqfreePairTerm S z x.val‖)
      (fun _ => norm_nonneg _) fun F_fin => ?_
    have hfilt : ∑ d ∈ F_fin, ‖sqfreePairTerm S z d‖ =
        ∑ d ∈ F_fin.filter (fun d => d ∈ S_set), ‖sqfreePairTerm S z d‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d ∈ S_set
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        dsimp [S_set] at hd
        simp [sqfreePairTerm, hd]
    rw [hfilt]
    have hsub_sum : ∑ d ∈ F_fin.filter (fun d => d ∈ S_set), ‖sqfreePairTerm S z d‖ =
        ∑ x ∈ F_fin.subtype (fun d => d ∈ S_set), ‖sqfreePairTerm S z x.val‖ := by
      refine Finset.sum_bij (fun d hd => (⟨d, (Finset.mem_filter.mp hd).2⟩ : S_set)) ?_ ?_ ?_ ?_
      · intro d hd; exact Finset.mem_subtype.mpr (Finset.mem_filter.mp hd).1
      · intro d₁ _ d₂ _ h; exact congrArg Subtype.val h
      · intro x hx; exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hx, x.property⟩, Subtype.ext rfl⟩
      · intro _ _; rfl
    rw [hsub_sum]
    exact hsum_sub_norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  refine ⟨hsum_all_norm, ?_⟩
  have hind_eq : S_set.indicator (sqfreePairTerm S z) = sqfreePairTerm S z := by
    ext d
    by_cases hd : d ∈ S_set
    · exact Set.indicator_of_mem hd _
    · rw [Set.indicator_of_notMem hd]
      dsimp [S_set] at hd
      simp [sqfreePairTerm, hd]
  rw [← hind_eq, ← tsum_subtype S_set (sqfreePairTerm S z),
    ← e.tsum_eq (fun x : S_set => sqfreePairTerm S z x.val)]
  have hcongr_c : (∑' c, sqfreePairTerm S z (e c).val) = ∑' c, OAI.LargePrimeGaps.qaS wS c :=
    tsum_congr fun c => (hterm_eq c).symm
  rw [hcongr_c, htsum_c_eq]

end GPYH1

namespace GPYH1

open Filter Finset Real MeasureTheory Set Asymptotics
open scoped Topology BigOperators ArithmeticFunction.Moebius

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have ha_pp : ¬ p * p ∣ a := Nat.squarefree_iff_prime_squarefree.mp ha p hp
  have hb_pp : ¬ p * p ∣ b := Nat.squarefree_iff_prime_squarefree.mp hb p hp
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · obtain ⟨qa, rfl⟩ := hpa
      obtain ⟨qb, rfl⟩ := hpb
      have hqa : ¬ p ∣ qa := fun ⟨c, hc⟩ => ha_pp ⟨c, by rw [hc]; ring⟩
      have hqb : ¬ p ∣ qb := fun ⟨c, hc⟩ => hb_pp ⟨c, by rw [hc]; ring⟩
      have hg : p ∣ Nat.gcd (p * qa) (p * qb) :=
        Nat.dvd_gcd ⟨qa, rfl⟩ ⟨qb, rfl⟩
      obtain ⟨qg, hqg⟩ := hg
      obtain ⟨ql, hql⟩ := hpp
      have hprod := Nat.gcd_mul_lcm (p * qa) (p * qb)
      rw [hqg, hql] at hprod
      have heq : (p * p) * (p * (qg * ql)) = (p * p) * (qa * qb) := by
        calc (p * p) * (p * (qg * ql)) = (p * qg) * (p * p * ql) := by ring
          _ = (p * qa) * (p * qb) := hprod
          _ = (p * p) * (qa * qb) := by ring
      have hcancel := Nat.eq_of_mul_eq_mul_left (mul_pos hp.pos hp.pos) heq
      rcases hp.dvd_mul.mp ⟨qg * ql, hcancel.symm⟩ with h1 | h2
      · exact hqa h1
      · exact hqb h2
    · have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
      have hcop2 : Nat.Coprime (p * p) b := hcop.mul_left hcop
      have hdvd : p * p ∣ b * a := by
        rw [mul_comm b a]
        exact dvd_trans hpp (Nat.lcm_dvd_mul a b)
      exact ha_pp (hcop2.dvd_of_dvd_mul_left hdvd)
  · have hcop : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hpa
    have hcop2 : Nat.Coprime (p * p) a := hcop.mul_left hcop
    have hdvd : p * p ∣ a * b := dvd_trans hpp (Nat.lcm_dvd_mul a b)
    exact hb_pp (hcop2.dvd_of_dvd_mul_left hdvd)

noncomputable def truncTerm (R : ℝ) (m d : ℕ) : ℝ :=
  (μ d : ℝ) * (Real.log (R / d)) ^ m / (m.factorial : ℝ)

noncomputable def TS (S : Finset ℕ) (R : ℝ) (m : ℕ) : ℝ :=
  ∑ d₁ ∈ Finset.Icc 1 ⌊R⌋₊, ∑ d₂ ∈ Finset.Icc 1 ⌊R⌋₊,
    if Squarefree d₁ ∧ Squarefree d₂ then
      truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
    else 0

lemma abs_truncTerm_le {R : ℝ} (hR : 1 ≤ R) (m : ℕ) {d : ℕ} (hd : d ∈ Finset.Icc 1 ⌊R⌋₊) :
    |truncTerm R m d| ≤ (Real.log R) ^ m := by
  obtain ⟨hd1, hdR⟩ := Finset.mem_Icc.mp hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd_leR : (d : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp hdR
  have hdiv_ge1 : 1 ≤ R / d := (one_le_div hd_pos).mpr hd_leR
  have hdiv_leR : R / d ≤ R := div_le_self (by linarith) hd_ge1
  have hlog_nn : 0 ≤ Real.log (R / d) := Real.log_nonneg hdiv_ge1
  have hlog_le : Real.log (R / d) ≤ Real.log R := Real.log_le_log (by positivity) hdiv_leR
  have hmu_le : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hfac_ge1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  unfold truncTerm
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hlog_nn m), abs_of_pos (by positivity : (0 : ℝ) < m.factorial)]
  calc |(μ d : ℝ)| * Real.log (R / d) ^ m / m.factorial
      ≤ 1 * (Real.log R) ^ m / 1 := by
        refine div_le_div₀ (mul_nonneg zero_le_one (pow_nonneg hlogR_nn m)) ?_ zero_lt_one hfac_ge1
        exact mul_le_mul hmu_le (pow_le_pow_left₀ hlog_nn hlog_le m) (pow_nonneg hlog_nn m) zero_le_one
    _ = (Real.log R) ^ m := by ring

lemma sum_w_approx_TS {k : ℕ} (hk : 0 < k) {S : Finset ℕ} (hS : S.card = k)
    (N : ℕ) {R : ℝ} (hR : 2 ≤ R) (m : ℕ) :
    |(∑ n ∈ Finset.Ioc N (2 * N),
        ((∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
            (μ d : ℝ) * (Real.log (R / d)) ^ m) / (m.factorial : ℝ)) ^ 2) -
      (N : ℝ) * TS S R m| ≤
      2 * (k ^ (k ^ 4) : ℝ) * R ^ (5 / 2 : ℝ) * (Real.log R) ^ (2 * m) := by
  classical
  let I_R := Finset.Icc 1 ⌊R⌋₊
  let P : ℕ → ℕ := fun n => ∏ a ∈ S, (n + a)
  have hR1 : 1 ≤ R := by linarith
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hterm_sq : ∀ n : ℕ,
      ((∑ d ∈ I_R.filter (fun d => d ∣ P n), (μ d : ℝ) * (Real.log (R / d)) ^ m) / (m.factorial : ℝ)) ^ 2 =
      ∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R,
        if Squarefree d₁ ∧ Squarefree d₂ then
          truncTerm R m d₁ * truncTerm R m d₂ * (if Nat.lcm d₁ d₂ ∣ P n then (1 : ℝ) else 0)
        else 0 := by
    intro n
    have hdiv : (∑ d ∈ I_R.filter (fun d => d ∣ P n), (μ d : ℝ) * (Real.log (R / d)) ^ m) / (m.factorial : ℝ) =
        ∑ d ∈ I_R, if d ∣ P n then truncTerm R m d else 0 := by
      rw [Finset.sum_div, Finset.sum_filter]
      rfl
    rw [hdiv, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hsq : Squarefree d₁ ∧ Squarefree d₂
    · rw [if_pos hsq]
      by_cases hd1 : d₁ ∣ P n <;> by_cases hd2 : d₂ ∣ P n
      · have hlcm : Nat.lcm d₁ d₂ ∣ P n := Nat.lcm_dvd hd1 hd2
        simp [hd1, hd2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ P n := fun h => hd2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) h)
        simp [hd1, hd2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ P n := fun h => hd1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
        simp [hd1, hd2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ P n := fun h => hd1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
        simp [hd1, hd2, hlcm]
    · rw [if_neg hsq]
      by_cases hsq1 : Squarefree d₁
      · have hsq2 : ¬ Squarefree d₂ := fun h2 => hsq ⟨hsq1, h2⟩
        have h0 : truncTerm R m d₂ = 0 := by
          unfold truncTerm; rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq2]; simp
        simp [h0]
      · have h0 : truncTerm R m d₁ = 0 := by
          unfold truncTerm; rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq1]; simp
        simp [h0]
  have hsum_n : (∑ n ∈ Finset.Ioc N (2 * N),
      ((∑ d ∈ I_R.filter (fun d => d ∣ P n), (μ d : ℝ) * (Real.log (R / d)) ^ m) / (m.factorial : ℝ)) ^ 2) =
      ∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R,
        if Squarefree d₁ ∧ Squarefree d₂ then
          truncTerm R m d₁ * truncTerm R m d₂ *
            (((Finset.Ioc N (2 * N)).filter (fun n => Nat.lcm d₁ d₂ ∣ P n)).card : ℝ)
        else 0 := by
    simp_rw [hterm_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hsq : Squarefree d₁ ∧ Squarefree d₂
    · simp only [if_pos hsq, ← Finset.mul_sum, Finset.sum_boole]
    · simp [hsq]
  change |(∑ n ∈ Finset.Ioc N (2 * N),
      ((∑ d ∈ I_R.filter (fun d => d ∣ P n), (μ d : ℝ) * (Real.log (R / d)) ^ m) / (m.factorial : ℝ)) ^ 2) -
      (N : ℝ) * TS S R m| ≤ _
  rw [hsum_n]
  unfold TS
  let diff_term : ℕ → ℕ → ℝ := fun d₁ d₂ =>
    (if Squarefree d₁ ∧ Squarefree d₂ then
      truncTerm R m d₁ * truncTerm R m d₂ *
        (((Finset.Ioc N (2 * N)).filter (fun n => Nat.lcm d₁ d₂ ∣ P n)).card : ℝ)
    else 0) -
    (N : ℝ) * (if Squarefree d₁ ∧ Squarefree d₂ then
      truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
    else 0)
  have hsum_diff : (∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R,
      if Squarefree d₁ ∧ Squarefree d₂ then
        truncTerm R m d₁ * truncTerm R m d₂ *
          (((Finset.Ioc N (2 * N)).filter (fun n => Nat.lcm d₁ d₂ ∣ P n)).card : ℝ)
      else 0) -
      (N : ℝ) * (∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R,
        if Squarefree d₁ ∧ Squarefree d₂ then
          truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
        else 0) = ∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, diff_term d₁ d₂ := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rfl
  change |(∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, _) - (N : ℝ) * (∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, _)| ≤ _
  rw [hsum_diff]
  let B_term : ℝ := 2 * (k ^ (k ^ 4) : ℝ) * R ^ (5 / 2 - 2 : ℝ) * (Real.log R) ^ (2 * m)
  have hB_eq : B_term = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (Real.log R) ^ (2 * m) := by
    dsimp [B_term]; norm_num
  rw [hB_eq] at *
  have hB_nn : 0 ≤ 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (Real.log R) ^ (2 * m) := by positivity
  have hpt : ∀ d₁ ∈ I_R, ∀ d₂ ∈ I_R,
      |diff_term d₁ d₂| ≤ 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (Real.log R) ^ (2 * m) := by
    intro d₁ hd₁ d₂ hd₂
    dsimp [diff_term]
    by_cases hsq : Squarefree d₁ ∧ Squarefree d₂
    · rw [if_pos hsq, if_pos hsq]
      let D := Nat.lcm d₁ d₂
      have hD_sq : Squarefree D := squarefree_lcm hsq.1 hsq.2
      have hrew : truncTerm R m d₁ * truncTerm R m d₂ *
            (((Finset.Ioc N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
          (N : ℝ) * (truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S D : ℝ) / (D : ℝ)) =
          (truncTerm R m d₁ * truncTerm R m d₂) *
            ((((Finset.Ioc N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
              (N : ℝ) * (nuProd S D : ℝ) / (D : ℝ)) := by ring
      change |truncTerm R m d₁ * truncTerm R m d₂ *
            (((Finset.Ioc N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
          (N : ℝ) * (truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S D : ℝ) / (D : ℝ))| ≤ _
      rw [hrew, abs_mul, abs_mul]
      have ht1 := abs_truncTerm_le hR1 m hd₁
      have ht2 := abs_truncTerm_le hR1 m hd₂
      have hsift := sifted_interval_approx S N hD_sq
      have hnu := nuProd_bound hk hS hD_sq
      have hd1_pos : 0 < d₁ := by have := (Finset.mem_Icc.mp hd₁).1; omega
      have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
      have hD_le_mul : D ≤ d₁ * d₂ := by
        calc D ≤ Nat.gcd d₁ d₂ * D := Nat.le_mul_of_pos_left D hgcd_pos
          _ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
      have hd1_R : (d₁ : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hd₁).2
      have hd2_R : (d₂ : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hd₂).2
      have hD_le_R2 : (D : ℝ) ≤ R ^ 2 := by
        calc (D : ℝ) ≤ ((d₁ * d₂ : ℕ) : ℝ) := by exact_mod_cast hD_le_mul
          _ = (d₁ : ℝ) * (d₂ : ℝ) := Nat.cast_mul d₁ d₂
          _ ≤ R * R := mul_le_mul hd1_R hd2_R (by positivity) (by linarith)
          _ = R ^ 2 := (sq R).symm
      have hD_rpow : (D : ℝ) ^ (1 / 4 : ℝ) ≤ R ^ (1 / 2 : ℝ) := by
        calc (D : ℝ) ^ (1 / 4 : ℝ) ≤ (R ^ 2) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg D) hD_le_R2 (by norm_num)
          _ = R ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast R 2, ← Real.rpow_mul (by linarith)]
              norm_num
      have hsift_le : |(((Finset.Ioc N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
          (N : ℝ) * (nuProd S D : ℝ) / (D : ℝ)| ≤ 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) := by
        calc |(((Finset.Ioc N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
              (N : ℝ) * (nuProd S D : ℝ) / (D : ℝ)|
            ≤ 2 * (nuProd S D : ℝ) := hsift
          _ ≤ 2 * ((k ^ (k ^ 4) : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
          _ ≤ 2 * ((k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ)) := by gcongr
          _ = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) := by ring
      have hprod_t : |truncTerm R m d₁| * |truncTerm R m d₂| ≤ (Real.log R) ^ (2 * m) := by
        calc |truncTerm R m d₁| * |truncTerm R m d₂|
            ≤ (Real.log R) ^ m * (Real.log R) ^ m :=
              mul_le_mul ht1 ht2 (abs_nonneg _) (pow_nonneg hlogR_nn m)
          _ = (Real.log R) ^ (2 * m) := by rw [← pow_add, two_mul]
      calc (|truncTerm R m d₁| * |truncTerm R m d₂|) *
            |(((Finset.Ioc N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
              (N : ℝ) * (nuProd S D : ℝ) / (D : ℝ)|
          ≤ (Real.log R) ^ (2 * m) * (2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ)) :=
            mul_le_mul hprod_t hsift_le (abs_nonneg _) (pow_nonneg hlogR_nn _)
        _ = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (Real.log R) ^ (2 * m) := by ring
    · rw [if_neg hsq, if_neg hsq]; simp only [mul_zero, sub_zero, abs_zero]; positivity
  have hcard_IR : (I_R.card : ℝ) ≤ R := by
    dsimp [I_R]
    rw [Nat.card_Icc]
    have hfl_pos : 1 ≤ ⌊R⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hR1)
    have hsub : ⌊R⌋₊ + 1 - 1 = ⌊R⌋₊ := by omega
    rw [hsub]
    exact Nat.floor_le (by linarith)
  let B0 : ℝ := 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (Real.log R) ^ (2 * m)
  calc |∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, diff_term d₁ d₂|
      ≤ ∑ d₁ ∈ I_R, |∑ d₂ ∈ I_R, diff_term d₁ d₂| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, |diff_term d₁ d₂| := Finset.sum_le_sum fun d₁ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d₁ ∈ I_R, ∑ _d₂ ∈ I_R, B0 :=
        Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hpt d₁ hd₁ d₂ hd₂
    _ = (I_R.card : ℝ) * ((I_R.card : ℝ) * B0) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ R * (R * B0) := by
        refine mul_le_mul hcard_IR (mul_le_mul_of_nonneg_right hcard_IR hB_nn) (by positivity) (by linarith)
    _ = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (5 / 2 : ℝ) * (Real.log R) ^ (2 * m) := by
        dsimp [B0]
        have hR_pow : R * R * R ^ (1 / 2 : ℝ) = R ^ (5 / 2 : ℝ) := by
          have hR0 : 0 < R := by linarith
          calc R * R * R ^ (1 / 2 : ℝ) = R ^ (1 : ℝ) * R ^ (1 : ℝ) * R ^ (1 / 2 : ℝ) := by simp [Real.rpow_one]
            _ = R ^ ((1 : ℝ) + 1 + 1 / 2) := by rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
            _ = R ^ (5 / 2 : ℝ) := by norm_num
        calc R * (R * (2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (Real.log R) ^ (2 * m)))
            = 2 * (k ^ (k ^ 4) : ℝ) * (R * R * R ^ (1 / 2 : ℝ)) * (Real.log R) ^ (2 * m) := by ring
          _ = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (5 / 2 : ℝ) * (Real.log R) ^ (2 * m) := by rw [hR_pow]

noncomputable def wC (u : ℝ) : ℂ := 1 + Complex.I * u

lemma wC_re (u : ℝ) : (wC u).re = 1 := by simp [wC]
lemma wC_im (u : ℝ) : (wC u).im = u := by simp [wC]
lemma wC_ne_zero (u : ℝ) : wC u ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [wC] at this
lemma norm_wC_sq (u : ℝ) : ‖wC u‖ ^ 2 = 1 + u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, wC_re, wC_im]; ring
lemma one_le_norm_wC (u : ℝ) : 1 ≤ ‖wC u‖ := by
  simpa [wC_re] using Complex.re_le_norm (wC u)
lemma norm_wC_le (u : ℝ) : ‖wC u‖ ≤ 1 + |u| := by
  simpa [wC] using norm_add_le (1 : ℂ) (Complex.I * (u : ℂ))

lemma norm_exp_div_wC_pow_le {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    ‖Complex.exp (wC u) / (wC u) ^ (m + 1)‖ ≤ Real.exp 1 * (1 + u ^ 2)⁻¹ := by
  rw [norm_div, Complex.norm_exp, wC_re, norm_pow]
  have hm_sub : m + 1 = 2 + (m - 1) := by omega
  rw [hm_sub, pow_add, norm_wC_sq]
  have hp : 1 ≤ ‖wC u‖ ^ (m - 1) := one_le_pow₀ (one_le_norm_wC u)
  calc Real.exp 1 / ((1 + u ^ 2) * ‖wC u‖ ^ (m - 1))
      ≤ Real.exp 1 / ((1 + u ^ 2) * 1) :=
        div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) (by nlinarith)
    _ = Real.exp 1 * (1 + u ^ 2)⁻¹ := by ring

lemma perron_rescaled_eq {R : ℝ} (hR : 1 < R) {m : ℕ} (hm : 1 ≤ m) {d : ℕ} (hd : d ≠ 0) :
    ((Real.log R : ℂ) ^ m * ((2 * Real.pi)⁻¹ : ℂ)) *
      (∫ u : ℝ, (d : ℂ) ^ (-(wC u / (Real.log R : ℂ))) *
        (Complex.exp (wC u) / (wC u) ^ (m + 1))) =
      if (d : ℝ) ≤ R then ((Real.log (R / d) ^ m / m.factorial : ℝ) : ℂ) else 0 := by
  let L : ℝ := Real.log R
  have hL : 0 < L := Real.log_pos hR
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hd_neC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hp := perron_integral_eq (one_div_pos.mpr hL) hm (div_pos hR0 hd0)
  have hiff : (1 : ℝ) ≤ R / d ↔ (d : ℝ) ≤ R := one_le_div hd0
  simp only [hiff] at hp
  rw [← hp]
  let g : ℝ → ℂ := fun t =>
    Complex.exp ((((1 / L : ℝ) : ℂ) + Complex.I * t) * Real.log (R / d)) /
      (((1 / L : ℝ) : ℂ) + Complex.I * t) ^ (m + 1)
  have hcomp := Measure.integral_comp_mul_left g L⁻¹
  rw [inv_inv, abs_of_pos hL, Complex.real_smul] at hcomp
  have hg_eq : ∀ u : ℝ, g (L⁻¹ * u) =
      (L : ℂ) ^ (m + 1) * ((d : ℂ) ^ (-(wC u / (L : ℂ))) * (Complex.exp (wC u) / (wC u) ^ (m + 1))) := by
    intro u
    dsimp [g]
    have harg : (((1 / L : ℝ) : ℂ) + Complex.I * ((L⁻¹ * u : ℝ) : ℂ)) = wC u / (L : ℂ) := by
      dsimp [wC]; push_cast; field_simp
    rw [harg, Real.log_div hR0.ne' hd0.ne', Complex.ofReal_sub]
    have hexp_split : (wC u / (L : ℂ)) * ((L : ℂ) - (Real.log d : ℂ)) =
        Complex.log (d : ℂ) * (-(wC u / (L : ℂ))) + wC u := by
      rw [← Complex.natCast_log]; field_simp; ring
    rw [hexp_split, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hd_neC, div_pow]
    have hw_ne : (wC u) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (wC_ne_zero u)
    have hL_pow_ne : (L : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hLc_ne
    field_simp
  have hint_eq : (∫ u : ℝ, g (L⁻¹ * u)) =
      (L : ℂ) ^ (m + 1) * ∫ u : ℝ, (d : ℂ) ^ (-(wC u / (L : ℂ))) * (Complex.exp (wC u) / (wC u) ^ (m + 1)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hg_eq)
  rw [hint_eq] at hcomp
  change ((L : ℂ) ^ m * ((2 * Real.pi)⁻¹ : ℂ)) *
      (∫ u : ℝ, (d : ℂ) ^ (-(wC u / (L : ℂ))) * (Complex.exp (wC u) / (wC u) ^ (m + 1))) =
    ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, g t
  have hcancel : (∫ t : ℝ, g t) =
      (L : ℂ) ^ m * ∫ u : ℝ, (d : ℂ) ^ (-(wC u / (L : ℂ))) * (Complex.exp (wC u) / (wC u) ^ (m + 1)) := by
    have hm_mul := congrArg (fun z : ℂ => (L : ℂ)⁻¹ * z) hcomp
    rw [pow_succ' (L : ℂ) m, mul_assoc (L : ℂ), inv_mul_cancel_left₀ hLc_ne,
      inv_mul_cancel_left₀ hLc_ne] at hm_mul
    exact hm_mul.symm
  rw [hcancel]
  ring

noncomputable def poleFactor (L u₁ u₂ : ℝ) : ℂ :=
  (riemannZeta (1 + ((1 : ℂ) + Complex.I * u₁) / L + ((1 : ℂ) + Complex.I * u₂) / L) / (L : ℂ)) *
    ((((1 : ℂ) + Complex.I * u₁) / L) * riemannZeta (1 + ((1 : ℂ) + Complex.I * u₁) / L))⁻¹ *
    ((((1 : ℂ) + Complex.I * u₂) / L) * riemannZeta (1 + ((1 : ℂ) + Complex.I * u₂) / L))⁻¹

noncomputable def Psi0 (k l : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (wC p.1 + wC p.2) /
    ((wC p.1 + wC p.2) ^ k * (wC p.1 * wC p.2) ^ (l + 1))

noncomputable def PsiL (S : Finset ℕ) (k l : ℕ) (L : ℝ) (p : ℝ × ℝ) : ℂ :=
  globalG S k ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)] *
    (poleFactor L p.1 p.2) ^ k *
    (Complex.exp (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1)))

lemma norm_sqfreePairTerm_eq_re (S : Finset ℕ) {z : Fin 2 → ℂ} {σ : ℝ}
    (hz0 : (z 0).re = σ) (hz1 : (z 1).re = σ) (d : ℕ × ℕ) :
    ‖sqfreePairTerm S z d‖ = ‖sqfreePairTerm S ![(σ : ℂ), (σ : ℂ)] d‖ := by
  unfold sqfreePairTerm
  split_ifs with hd
  · have hd1_pos : (0 : ℝ) < d.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd.1.ne_zero)
    have hd2_pos : (0 : ℝ) < d.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd.2.ne_zero)
    simp only [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd1_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hd2_pos, Complex.neg_re, Matrix.cons_val_zero,
      Matrix.cons_val_one, hz0, hz1, Complex.ofReal_re]
  · rfl

lemma TS_eq_double_perron {k l h : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hh1 : 1 ≤ h)
    {S : Finset ℕ} (hS : S ∈ (Finset.Icc 1 h).powersetCard k)
    {R : ℝ} (hR1 : 1 < R) :
    ((TS S R (k + l) / (Real.log R) ^ (k + 2 * l) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, PsiL S k l (Real.log R) p := by
  classical
  let m : ℕ := k + l
  have hm : 1 ≤ m := by omega
  let L : ℝ := Real.log R
  have hL0 : 0 < L := Real.log_pos hR1
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
  let K1 : ℝ → ℂ := fun u => Complex.exp (wC u) / (wC u) ^ (m + 1)
  let F : (ℕ × ℕ) → (ℝ × ℝ) → ℂ := fun d p =>
    sqfreePairTerm S ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)] d * (K1 p.1 * K1 p.2)
  let z_real : Fin 2 → ℂ := ![((1 / L : ℝ) : ℂ), ((1 / L : ℝ) : ℂ)]
  have hz_re : ∀ p : ℝ × ℝ, (wC p.1 / (L : ℂ)).re = 1 / L ∧ (wC p.2 / (L : ℂ)).re = 1 / L := by
    intro p
    have h1 : wC p.1 / (L : ℂ) = ((1 / L : ℝ) : ℂ) + Complex.I * ((p.1 / L : ℝ) : ℂ) := by
      dsimp [wC]; push_cast; field_simp
    have h2 : wC p.2 / (L : ℂ) = ((1 / L : ℝ) : ℂ) + Complex.I * ((p.2 / L : ℝ) : ℂ) := by
      dsimp [wC]; push_cast; field_simp
    rw [h1, h2]; simp
  have hdom_u : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hdom_p : Integrable (fun p : ℝ × ℝ => Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) volume :=
    (hdom_u.mul_prod hdom_u).const_mul (Real.exp 2)
  have hK_norm : ∀ p : ℝ × ℝ, ‖K1 p.1 * K1 p.2‖ ≤ Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    intro p
    rw [norm_mul]
    calc ‖K1 p.1‖ * ‖K1 p.2‖
        ≤ (Real.exp 1 * (1 + p.1 ^ 2)⁻¹) * (Real.exp 1 * (1 + p.2 ^ 2)⁻¹) :=
          mul_le_mul (norm_exp_div_wC_pow_le hm p.1) (norm_exp_div_wC_pow_le hm p.2)
            (norm_nonneg _) (by positivity)
      _ = (Real.exp 1 * Real.exp 1) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by ring
      _ = Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
          rw [← Real.exp_add]; norm_num
  have hF_norm_le : ∀ d : ℕ × ℕ, ∀ p : ℝ × ℝ,
      ‖F d p‖ ≤ ‖sqfreePairTerm S z_real d‖ * (Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) := by
    intro d p
    dsimp [F]
    rw [norm_mul, norm_sqfreePairTerm_eq_re S (hz_re p).1 (hz_re p).2 d]
    exact mul_le_mul_of_nonneg_left (hK_norm p) (norm_nonneg _)
  have hF_int : ∀ d : ℕ × ℕ, Integrable (F d) volume := by
    intro d
    by_cases hd : Squarefree d.1 ∧ Squarefree d.2
    · refine Integrable.mono' (hdom_p.const_mul ‖sqfreePairTerm S z_real d‖)
        (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall (hF_norm_le d))
      have hd1_ne : (d.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.1.ne_zero
      have hd2_ne : (d.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.2.ne_zero
      have hF_eq : F d = fun p : ℝ × ℝ =>
          ((μ d.1 : ℂ) * (μ d.2 : ℂ) * (nuProd S (Nat.lcm d.1 d.2) : ℂ) / (Nat.lcm d.1 d.2 : ℂ)) *
            Complex.exp (Complex.log (d.1 : ℂ) * -(wC p.1 / (L : ℂ))) *
            Complex.exp (Complex.log (d.2 : ℂ) * -(wC p.2 / (L : ℂ))) *
            (K1 p.1 * K1 p.2) := by
        ext p
        dsimp [F, sqfreePairTerm]
        rw [if_pos hd, Complex.cpow_def_of_ne_zero hd1_ne, Complex.cpow_def_of_ne_zero hd2_ne]
      rw [hF_eq]
      dsimp [K1, wC]
      refine Continuous.mul (by fun_prop) (Continuous.mul ?_ ?_)
      · exact Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero (m + 1) (wC_ne_zero p.1)
      · exact Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero (m + 1) (wC_ne_zero p.2)
    · have h0 : F d = 0 := by ext p; simp [F, sqfreePairTerm, hd]
      rw [h0]; exact integrable_zero _ _ _
  have hsum_real := (sqfree_pair_euler_eq hh1 hS (one_div_pos.mpr hL0)
    (z := z_real) (fun i => by fin_cases i <;> simp [z_real])).1
  have hF_sum : Summable (fun d : ℕ × ℕ => ∫ p : ℝ × ℝ, ‖F d p‖) := by
    let C_I : ℝ := ∫ p : ℝ × ℝ, Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
    refine (hsum_real.mul_right C_I).of_nonneg_of_le
      (fun d => integral_nonneg fun p => norm_nonneg _) fun d => ?_
    calc (∫ p : ℝ × ℝ, ‖F d p‖)
        ≤ ∫ p : ℝ × ℝ, ‖sqfreePairTerm S z_real d‖ *
            (Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
          integral_mono (hF_int d).norm (hdom_p.const_mul _) (hF_norm_le d)
      _ = ‖sqfreePairTerm S z_real d‖ * C_I := integral_const_mul _ _
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  -- Evaluate LHS (`∑' d, ∫ p, F d p`)
  let I_R := Finset.Icc 1 ⌊R⌋₊
  have hlhs_term : ∀ d : ℕ × ℕ,
      ((L : ℂ) ^ (2 * m) * (((2 * Real.pi) ^ 2)⁻¹ : ℂ)) * (∫ p : ℝ × ℝ, F d p) =
      if d ∈ I_R ×ˢ I_R then
        if Squarefree d.1 ∧ Squarefree d.2 then
          ((truncTerm R m d.1 * truncTerm R m d.2 * (nuProd S (Nat.lcm d.1 d.2) : ℝ) /
            (Nat.lcm d.1 d.2 : ℝ) : ℝ) : ℂ)
        else 0
      else 0 := by
    intro d
    by_cases hd : Squarefree d.1 ∧ Squarefree d.2
    · let c_d : ℂ := (μ d.1 : ℂ) * (μ d.2 : ℂ) * (nuProd S (Nat.lcm d.1 d.2) : ℂ) / (Nat.lcm d.1 d.2 : ℂ)
      let g₁ : ℝ → ℂ := fun u => (d.1 : ℂ) ^ (-(wC u / (L : ℂ))) * K1 u
      let g₂ : ℝ → ℂ := fun u => (d.2 : ℂ) ^ (-(wC u / (L : ℂ))) * K1 u
      have hF_prod : F d = fun p : ℝ × ℝ => (c_d * g₁ p.1) * g₂ p.2 := by
        ext p; dsimp [F, sqfreePairTerm, c_d, g₁, g₂]; rw [if_pos hd]; ring
      have hint_prod : (∫ p : ℝ × ℝ, F d p) = c_d * (∫ u₁ : ℝ, g₁ u₁) * (∫ u₂ : ℝ, g₂ u₂) := by
        rw [Measure.volume_eq_prod, hF_prod, integral_prod_mul (fun u₁ : ℝ => c_d * g₁ u₁) g₂,
          integral_const_mul, mul_assoc]
      rw [hint_prod]
      have hsplit_pre : ((L : ℂ) ^ (2 * m) * (((2 * Real.pi) ^ 2)⁻¹ : ℂ)) *
          (c_d * (∫ u₁ : ℝ, g₁ u₁) * (∫ u₂ : ℝ, g₂ u₂)) =
          c_d * (((L : ℂ) ^ m * ((2 * Real.pi)⁻¹ : ℂ)) * ∫ u₁ : ℝ, g₁ u₁) *
            (((L : ℂ) ^ m * ((2 * Real.pi)⁻¹ : ℂ)) * ∫ u₂ : ℝ, g₂ u₂) := by
        rw [two_mul, pow_add]; push_cast; ring
      rw [hsplit_pre, perron_rescaled_eq hR1 hm hd.1.ne_zero, perron_rescaled_eq hR1 hm hd.2.ne_zero]
      have hd1_ge1 : 1 ≤ d.1 := Nat.pos_of_ne_zero hd.1.ne_zero
      have hd2_ge1 : 1 ≤ d.2 := Nat.pos_of_ne_zero hd.2.ne_zero
      have hmem1 : d.1 ∈ I_R ↔ (d.1 : ℝ) ≤ R := by
        simp only [I_R, Finset.mem_Icc, hd1_ge1, true_and]
        exact Nat.le_floor_iff (zero_lt_one.trans hR1).le
      have hmem2 : d.2 ∈ I_R ↔ (d.2 : ℝ) ≤ R := by
        simp only [I_R, Finset.mem_Icc, hd2_ge1, true_and]
        exact Nat.le_floor_iff (zero_lt_one.trans hR1).le
      simp only [Finset.mem_product, hmem1, hmem2, hd]
      by_cases h1 : (d.1 : ℝ) ≤ R <;> by_cases h2 : (d.2 : ℝ) ≤ R
      · simp only [h1, h2, and_self, ↓reduceIte]
        dsimp [c_d, truncTerm]
        push_cast
        ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · have h0 : ∀ p, F d p = 0 := fun p => by simp [F, sqfreePairTerm, hd]
      simp only [h0, integral_zero, mul_zero]
      split_ifs <;> rfl
  have hlhs_eq : ((L : ℂ) ^ (2 * m) * (((2 * Real.pi) ^ 2)⁻¹ : ℂ)) *
      (∑' d : ℕ × ℕ, ∫ p : ℝ × ℝ, F d p) = ((TS S R m : ℝ) : ℂ) := by
    rw [← tsum_mul_left, tsum_congr hlhs_term, tsum_eq_sum (s := I_R ×ˢ I_R)]
    · simp only [Finset.sum_ite_mem, Finset.inter_self]
      rw [Finset.sum_product]
      unfold TS
      push_cast
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs
      · push_cast; rfl
      · rfl
    · intro d hd; simp [hd]
  -- Evaluate RHS (`∫ p, ∑' d, F d p`)
  have hrhs_pt : ∀ p : ℝ × ℝ,
      (L : ℂ) ^ k * (∑' d : ℕ × ℕ, F d p) = PsiL S k l L p := by
    intro p
    dsimp [F]
    rw [tsum_mul_right]
    have heul := (sqfree_pair_euler_eq hh1 hS (one_div_pos.mpr hL0)
      (z := ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)])
      (fun i => by fin_cases i <;> simp [(hz_re p).1, (hz_re p).2])).2
    rw [heul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold PsiL poleFactor K1
    have hw1_ne : wC p.1 ≠ 0 := wC_ne_zero p.1
    have hw2_ne : wC p.2 ≠ 0 := wC_ne_zero p.2
    have hζ1_ne : riemannZeta (1 + wC p.1 / (L : ℂ)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp [(hz_re p).1]; positivity)
    have hζ2_ne : riemannZeta (1 + wC p.2 / (L : ℂ)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp [(hz_re p).2]; positivity)
    have hpole_id : (L : ℂ) * (riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) /
        (riemannZeta (1 + wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ)))) =
        ((riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L + ((1 : ℂ) + Complex.I * p.2) / L) / (L : ℂ)) *
          ((((1 : ℂ) + Complex.I * p.1) / L) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L))⁻¹ *
          ((((1 : ℂ) + Complex.I * p.2) / L) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.2) / L))⁻¹) *
          (wC p.1 * wC p.2) := by
      change (L : ℂ) * (riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) /
        (riemannZeta (1 + wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ)))) =
        ((riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) / (L : ℂ)) *
          ((wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.1 / (L : ℂ)))⁻¹ *
          ((wC p.2 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ)))⁻¹) *
          (wC p.1 * wC p.2)
      field_simp
    have hm_split : m + 1 = k + (l + 1) := by dsimp [m]; omega
    rw [hm_split, pow_add (wC p.1) k (l + 1), pow_add (wC p.2) k (l + 1), Complex.exp_add]
    calc (L : ℂ) ^ k * (globalG S k ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)] *
            (riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) /
              (riemannZeta (1 + wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ)))) ^ k *
            ((Complex.exp (wC p.1) / (wC p.1 ^ k * wC p.1 ^ (l + 1))) *
              (Complex.exp (wC p.2) / (wC p.2 ^ k * wC p.2 ^ (l + 1)))))
        = globalG S k ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)] *
            ((L : ℂ) * (riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) /
              (riemannZeta (1 + wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ))))) ^ k *
            ((Complex.exp (wC p.1) * Complex.exp (wC p.2)) /
              ((wC p.1 * wC p.2) ^ k * (wC p.1 * wC p.2) ^ (l + 1))) := by
          simp only [mul_pow]; ring
      _ = _ := by
          rw [hpole_id, mul_pow]
          have hwk_ne : (wC p.1 * wC p.2) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero hw1_ne hw2_ne)
          have hwl_ne : (wC p.1 * wC p.2) ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) (mul_ne_zero hw1_ne hw2_ne)
          field_simp
  rw [Complex.ofReal_div, Complex.ofReal_pow]
  change ((TS S R m : ℂ)) / (L : ℂ) ^ (k + 2 * l) = _
  rw [← hlhs_eq, hswap]
  have hpow_div : ((L : ℂ) ^ (2 * m) * (((2 * Real.pi) ^ 2)⁻¹ : ℂ)) * (∫ p : ℝ × ℝ, ∑' d : ℕ × ℕ, F d p) /
      (L : ℂ) ^ (k + 2 * l) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ((L : ℂ) ^ k * ∫ p : ℝ × ℝ, ∑' d : ℕ × ℕ, F d p) := by
    have hm_exp : 2 * m = (k + 2 * l) + k := by dsimp [m]; omega
    rw [hm_exp, pow_add]
    have hL_kl_ne : (L : ℂ) ^ (k + 2 * l) ≠ 0 := pow_ne_zero _ hLc_ne
    field_simp
  rw [hpow_div, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hrhs_pt)

/-- Integrability of `(1 + u^2)^(-3/4)` on `ℝ`. -/
lemma integrable_one_add_sq_rpow_neg_three_fourths :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
  have h1 : Integrable (Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp [Real.volume_Icc]))
  have h2_on : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have h2 : Integrable (Set.indicator (Ioi (1 : ℝ)) (fun u : ℝ => u ^ (-(3 / 2 : ℝ)))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h2_on
  have h3 : Integrable (fun u : ℝ => Set.indicator (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-u)) volume :=
    h2.comp_neg
  refine Integrable.mono' ((h1.add h2).add h3)
    (Continuous.aestronglyMeasurable (Continuous.rpow_const (by fun_prop) fun u => Or.inl (by positivity)))
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  by_cases hu_mid : u ∈ Icc (-1 : ℝ) 1
  · have h_i1 : Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) u = 1 := Set.indicator_of_mem hu_mid _
    have h_i2 : 0 ≤ Set.indicator (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) u :=
      Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (zero_lt_one.trans hx).le _) u
    have h_i3 : 0 ≤ Set.indicator (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-u) :=
      Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (zero_lt_one.trans hx).le _) (-u)
    have hle1 : (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
    linarith
  · have h_out : 1 < u ∨ u < -1 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu_mid
      exact hu_mid.symm
    rcases h_out with hu_gt | hu_lt
    · have h_i2 : Set.indicator (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) u = u ^ (-(3 / 2 : ℝ)) :=
        Set.indicator_of_mem hu_gt _
      have h_i1 : 0 ≤ Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) u :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) u
      have h_i3 : 0 ≤ Set.indicator (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-u) :=
        Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (zero_lt_one.trans hx).le _) (-u)
      have hu0 : 0 < u := zero_lt_one.trans hu_gt
      have hle : (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ u ^ (-(3 / 2 : ℝ)) := by
        calc (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
            ≤ (u ^ 2) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) (by linarith) (by norm_num)
          _ = u ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]; norm_num
      linarith
    · have hneg_gt : 1 < -u := by linarith
      have h_i3 : Set.indicator (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-u) = (-u) ^ (-(3 / 2 : ℝ)) :=
        Set.indicator_of_mem hneg_gt _
      have h_i1 : 0 ≤ Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) u :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) u
      have h_i2 : 0 ≤ Set.indicator (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) u :=
        Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (zero_lt_one.trans hx).le _) u
      have hnu0 : 0 < -u := zero_lt_one.trans hneg_gt
      have hle : (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (-u) ^ (-(3 / 2 : ℝ)) := by
        calc (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
            ≤ ((-u) ^ 2) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnu0) (by nlinarith) (by norm_num)
          _ = (-u) ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast (-u) 2, ← Real.rpow_mul hnu0.le]; norm_num
      linarith

/-- Box pole-product approximation on `|u₁| ≤ √L ∧ |u₂| ≤ √L`. -/
lemma poleFactor_pow_sub_box {k : ℕ} :
    ∃ C_p > 0, ∃ L_p ≥ 4, ∀ {L : ℝ}, L_p ≤ L →
      ∀ {u₁ u₂ : ℝ}, |u₁| ≤ Real.sqrt L → |u₂| ≤ Real.sqrt L →
        ‖(poleFactor L u₁ u₂) ^ k - 1 / (wC u₁ + wC u₂) ^ k‖ ≤ C_p * L ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c, hc, ε, hε, hpole⟩ := OAI.LargePrimeGaps.qhJ
  let δ_coeff : ℝ := 8 * max c 1
  have hδ_pos : 0 < δ_coeff := by dsimp [δ_coeff]; positivity
  let L_p : ℝ := max 4 (max ((8 / ε) ^ 2 + 1) ((14 * δ_coeff) ^ 2 + 1))
  have hLp_ge4 : 4 ≤ L_p := le_max_left _ _
  let C_p : ℝ := 2 ^ k * (k : ℝ) * (7 * δ_coeff) + 1
  refine ⟨C_p, by dsimp [C_p]; positivity, L_p, hLp_ge4, ?_⟩
  intro L hL u₁ u₂ hu₁ hu₂
  have hL4 : 4 ≤ L := hLp_ge4.trans hL
  have hL0 : 0 < L := by linarith
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hsqrt_ge1 : 1 ≤ Real.sqrt L := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have h1_add_sqrt : 1 + Real.sqrt L ≤ 2 * Real.sqrt L := by linarith
  have hdiv_sqrt : (1 + Real.sqrt L) / L ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
    calc (1 + Real.sqrt L) / L ≤ (2 * Real.sqrt L) / L := by gcongr
      _ = 2 * (L ^ (1 / 2 : ℝ) * L ^ (-1 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_neg_one]; ring
      _ = 2 * L ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hL0]; norm_num
  have hL_half_lt_eps : 4 * L ^ (-(1 / 2 : ℝ)) < ε := by
    have hgt : (8 / ε) ^ 2 < L :=
      lt_of_lt_of_le (by linarith) (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
    have hsqrt_gt : 8 / ε < Real.sqrt L := by
      have hpos8 : 0 ≤ 8 / ε := by positivity
      simpa [Real.sqrt_sq hpos8] using Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have heq : L ^ (-(1 / 2 : ℝ)) = (Real.sqrt L)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL0.le]
    rw [heq]
    have hinv_lt : (Real.sqrt L)⁻¹ < ε / 8 := by
      have := inv_strictAnti₀ (by positivity : 0 < 8 / ε) hsqrt_gt
      simpa [inv_div] using this
    linarith
  have hδL_le1 : 7 * (δ_coeff * L ^ (-(1 / 2 : ℝ))) ≤ 1 := by
    have hgt : (14 * δ_coeff) ^ 2 < L :=
      lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans hL)
    have hsqrt_gt : 14 * δ_coeff < Real.sqrt L := by
      have hpos : 0 ≤ 14 * δ_coeff := by positivity
      simpa [Real.sqrt_sq hpos] using Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have heq : L ^ (-(1 / 2 : ℝ)) = (Real.sqrt L)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL0.le]
    rw [heq]
    have hle : (Real.sqrt L)⁻¹ ≤ (14 * δ_coeff)⁻¹ :=
      inv_anti₀ (by positivity) hsqrt_gt.le
    calc 7 * (δ_coeff * (Real.sqrt L)⁻¹)
        ≤ 7 * (δ_coeff * (14 * δ_coeff)⁻¹) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
      _ ≤ 1 := by norm_num
  let z₁ : ℂ := wC u₁ / (L : ℂ)
  let z₂ : ℂ := wC u₂ / (L : ℂ)
  let zs : ℂ := z₁ + z₂
  have hz₁_norm : ‖z₁‖ ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
    dsimp [z₁]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
    exact (div_le_div_of_nonneg_right ((norm_wC_le u₁).trans (by linarith)) hL0.le).trans hdiv_sqrt
  have hz₂_norm : ‖z₂‖ ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
    dsimp [z₂]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
    exact (div_le_div_of_nonneg_right ((norm_wC_le u₂).trans (by linarith)) hL0.le).trans hdiv_sqrt
  have hzs_norm : ‖zs‖ ≤ 4 * L ^ (-(1 / 2 : ℝ)) :=
    (norm_add_le z₁ z₂).trans (by linarith)
  have hz₁_ne : z₁ ≠ 0 := div_ne_zero (wC_ne_zero u₁) hLc_ne
  have hz₂_ne : z₂ ≠ 0 := div_ne_zero (wC_ne_zero u₂) hLc_ne
  have hws_re : (wC u₁ + wC u₂).re = 2 := by simp [wC]; norm_num
  have hws_ge1 : 1 ≤ ‖wC u₁ + wC u₂‖ := by
    have := Complex.re_le_norm (wC u₁ + wC u₂); linarith
  have hws_ne : wC u₁ + wC u₂ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hws_ge1)
  have hzs_eq : zs = (wC u₁ + wC u₂) / (L : ℂ) := by dsimp [zs, z₁, z₂]; ring
  have hzs_ne : zs ≠ 0 := by rw [hzs_eq]; exact div_ne_zero hws_ne hLc_ne
  have hp1 := hpole z₁ hz₁_ne (lt_of_le_of_lt (hz₁_norm.trans (by linarith [Real.rpow_pos_of_pos hL0 (-(1 / 2 : ℝ))])) hL_half_lt_eps)
  have hp2 := hpole z₂ hz₂_ne (lt_of_le_of_lt (hz₂_norm.trans (by linarith [Real.rpow_pos_of_pos hL0 (-(1 / 2 : ℝ))])) hL_half_lt_eps)
  have hps := hpole zs hzs_ne (lt_of_le_of_lt hzs_norm hL_half_lt_eps)
  let A : ℂ := zs * riemannZeta (1 + zs)
  let B : ℂ := (z₁ * riemannZeta (1 + z₁))⁻¹
  let C : ℂ := (z₂ * riemannZeta (1 + z₂))⁻¹
  let δ : ℝ := δ_coeff * L ^ (-(1 / 2 : ℝ))
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hc_le : c ≤ max c 1 := le_max_left c 1
  have hA_sub : ‖A - 1‖ ≤ δ := by
    calc ‖A - 1‖ ≤ c * ‖zs‖ := hps.1
      _ ≤ max c 1 * (4 * L ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hc_le hzs_norm (norm_nonneg _) (by positivity)
      _ ≤ δ := by dsimp [δ, δ_coeff]; nlinarith [Real.rpow_pos_of_pos hL0 (-(1 / 2 : ℝ))]
  have hB_sub : ‖B - 1‖ ≤ δ := by
    calc ‖B - 1‖ ≤ 2 * ‖z₁ * riemannZeta (1 + z₁) - 1‖ := OAI.LargePrimeGaps.qlV hp1.2.1
      _ ≤ 2 * (c * ‖z₁‖) := mul_le_mul_of_nonneg_left hp1.1 zero_le_two
      _ ≤ 2 * (max c 1 * (2 * L ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc_le hz₁_norm (norm_nonneg _) (by positivity)) zero_le_two
      _ ≤ δ := by dsimp [δ, δ_coeff]; nlinarith [Real.rpow_pos_of_pos hL0 (-(1 / 2 : ℝ))]
  have hC_sub : ‖C - 1‖ ≤ δ := by
    calc ‖C - 1‖ ≤ 2 * ‖z₂ * riemannZeta (1 + z₂) - 1‖ := OAI.LargePrimeGaps.qlV hp2.2.1
      _ ≤ 2 * (c * ‖z₂‖) := mul_le_mul_of_nonneg_left hp2.1 zero_le_two
      _ ≤ 2 * (max c 1 * (2 * L ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc_le hz₂_norm (norm_nonneg _) (by positivity)) zero_le_two
      _ ≤ δ := by dsimp [δ, δ_coeff]; nlinarith [Real.rpow_pos_of_pos hL0 (-(1 / 2 : ℝ))]
  have hA_le2 : ‖A‖ ≤ 2 := hps.2.2.trans (by norm_num)
  have hB_le2 : ‖B‖ ≤ 2 := by
    dsimp [B]; rw [norm_inv]; exact (inv_le_comm₀ (by linarith [hp1.2.1]) zero_lt_two).mpr (by linarith [hp1.2.1])
  have hC_le2 : ‖C‖ ≤ 2 := by
    dsimp [C]; rw [norm_inv]; exact (inv_le_comm₀ (by linarith [hp2.2.1]) zero_lt_two).mpr (by linarith [hp2.2.1])
  have hABC_sub : ‖A * B * C - 1‖ ≤ 7 * δ := by
    have hid : A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) := by ring
    rw [hid]
    have ht1 := norm_add_le ((A - 1) * B * C + (B - 1) * C) (C - 1)
    have ht2 := norm_add_le ((A - 1) * B * C) ((B - 1) * C)
    simp only [norm_mul] at ht1 ht2
    have hm1 : ‖A - 1‖ * ‖B‖ * ‖C‖ ≤ δ * 2 * 2 :=
      mul_le_mul (mul_le_mul hA_sub hB_le2 (norm_nonneg _) hδ_nn) hC_le2 (norm_nonneg C) (mul_nonneg hδ_nn zero_le_two)
    have hm2 : ‖B - 1‖ * ‖C‖ ≤ δ * 2 := mul_le_mul hB_sub hC_le2 (norm_nonneg _) hδ_nn
    linarith
  have hABC_le2 : ‖A * B * C‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add (A * B * C) 1
    rw [norm_one] at ht
    linarith
  have hpow_sub : ‖(A * B * C) ^ k - 1‖ ≤ 2 ^ k * ((k : ℝ) * (7 * δ)) := by
    have hprod_eq : (A * B * C) ^ k = ∏ _i ∈ Finset.range k, (A * B * C) := by simp [Finset.prod_const]
    rw [hprod_eq]
    simpa [Finset.card_range] using OAI.LargePrimeGaps.qlu (Finset.range k) (fun _ => A * B * C)
      (by norm_num : (1 : ℝ) ≤ 2) (fun _ _ => hABC_le2) (fun _ _ => hABC_sub)
  have hpole_eq : poleFactor L u₁ u₂ = (A * B * C) / (wC u₁ + wC u₂) := by
    unfold poleFactor
    change (riemannZeta (1 + z₁ + z₂) / (L : ℂ)) * B * C = (zs * riemannZeta (1 + zs) * B * C) / (wC u₁ + wC u₂)
    have h1 : 1 + z₁ + z₂ = 1 + zs := by dsimp [zs]; ring
    rw [h1, hzs_eq]
    field_simp
  rw [hpole_eq, div_pow, ← sub_div, norm_div, norm_pow]
  have hden_ge1 : 1 ≤ ‖wC u₁ + wC u₂‖ ^ k := one_le_pow₀ hws_ge1
  calc ‖(A * B * C) ^ k - 1‖ / ‖wC u₁ + wC u₂‖ ^ k
      ≤ ‖(A * B * C) ^ k - 1‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
    _ ≤ 2 ^ k * ((k : ℝ) * (7 * δ)) := by rw [div_one]; exact hpow_sub
    _ ≤ C_p * L ^ (-(1 / 2 : ℝ)) := by
        dsimp [C_p, δ]
        nlinarith [Real.rpow_pos_of_pos hL0 (-(1 / 2 : ℝ))]

set_option maxHeartbeats 800000 in
/-- Uniform asymptotic for `TS S (R N) (k + l) / (L N)^(k + 2*l)` across all `S ∈ T N`. -/
lemma TS_uniform_asymp {η r : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hr0 : 0 < r)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∃ E_B : ℕ → ℝ, Tendsto E_B atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ S ∈ (Finset.Icc 1 ⌊η * Real.log (N : ℝ)⌋₊).powersetCard k,
        |TS S ((N : ℝ) ^ r) (k + l) / (Real.log ((N : ℝ) ^ r)) ^ (k + 2 * l) -
          ((Nat.choose (2 * l) l : ℝ) / ((k + 2 * l).factorial : ℝ)) * singNat S| ≤ E_B N := by
  let h : ℕ → ℕ := fun N => ⌊η * Real.log (N : ℝ)⌋₊
  let R : ℕ → ℝ := fun N => (N : ℝ) ^ r
  let L : ℕ → ℝ := fun N => Real.log (R N)
  let c_kl : ℝ := (Nat.choose (2 * l) l : ℝ) / ((k + 2 * l).factorial : ℝ)
  have hk1 : 1 ≤ k := hk
  have hl1 : 1 ≤ l := hl
  obtain ⟨C_z, hCz_pos, hzeta_bd⟩ := zeta_vertical_line_bounds
  obtain ⟨C_m, hCm_pos, hlog_bd⟩ := log_pow_le_one_add_sq_rpow_eighth (11 * k)
  obtain ⟨C_p, hCp_pos, L_p, hLp_ge4, hpole_box⟩ := poleFactor_pow_sub_box (k := k)
  -- Integrable 1D and 2D dominators
  have hu_inv : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hp_inv : Integrable (fun p : ℝ × ℝ => Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) volume :=
    (hu_inv.mul_prod hu_inv).const_mul (Real.exp 2)
  have hu_34 : Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) volume :=
    integrable_one_add_sq_rpow_neg_three_fourths
  have hp_34 : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) volume :=
    hu_34.mul_prod hu_34
  let I_inv : ℝ := ∫ p : ℝ × ℝ, Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
  let I_34 : ℝ := ∫ p : ℝ × ℝ, (1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))
  have hI_inv_nn : 0 ≤ I_inv := integral_nonneg fun p => by positivity
  have hI_34_nn : 0 ≤ I_34 := integral_nonneg fun p => by positivity
  -- Integrability and integral of `Psi0 k l`
  have hK0_norm : ∀ p : ℝ × ℝ,
      ‖Complex.exp (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1))‖ ≤
        Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    intro p
    have heq : Complex.exp (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1)) =
        (Complex.exp (wC p.1) / (wC p.1) ^ (l + 1)) * (Complex.exp (wC p.2) / (wC p.2) ^ (l + 1)) := by
      rw [Complex.exp_add, mul_pow]; ring
    rw [heq, norm_mul]
    calc ‖Complex.exp (wC p.1) / (wC p.1) ^ (l + 1)‖ * ‖Complex.exp (wC p.2) / (wC p.2) ^ (l + 1)‖
        ≤ (Real.exp 1 * (1 + p.1 ^ 2)⁻¹) * (Real.exp 1 * (1 + p.2 ^ 2)⁻¹) :=
          mul_le_mul (norm_exp_div_wC_pow_le hl1 p.1) (norm_exp_div_wC_pow_le hl1 p.2)
            (norm_nonneg _) (by positivity)
      _ = Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
          rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; ring
  have hPsi0_norm : ∀ p : ℝ × ℝ, ‖Psi0 k l p‖ ≤ Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    intro p
    have heq : Psi0 k l p = (1 / (wC p.1 + wC p.2) ^ k) *
        (Complex.exp (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1))) := by
      unfold Psi0; simp only [div_eq_mul_inv, mul_inv, one_mul]; ring
    rw [heq, norm_mul, norm_div, norm_one, norm_pow]
    have hre : (wC p.1 + wC p.2).re = 2 := by simp [wC]; norm_num
    have hge1 : 1 ≤ ‖wC p.1 + wC p.2‖ := by
      have := Complex.re_le_norm (wC p.1 + wC p.2); linarith
    have hinv_le1 : 1 / ‖wC p.1 + wC p.2‖ ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hge1) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) hinv_le1).trans (hK0_norm p)
  have hPsi0_int : Integrable (Psi0 k l) volume := by
    refine Integrable.mono' hp_inv (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall hPsi0_norm)
    unfold Psi0 wC
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => mul_ne_zero (pow_ne_zero k ?_) (pow_ne_zero (l + 1) ?_)
    · intro h0; have := congrArg Complex.re h0; simp at this
    · exact mul_ne_zero (wC_ne_zero p.1) (wC_ne_zero p.2)
  have hPsi0_eval : (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * (∫ p : ℝ × ℝ, Psi0 k l p) = (c_kl : ℂ) := by
    rw [Measure.volume_eq_prod, integral_prod (Psi0 k l) hPsi0_int]
    dsimp only [Psi0, wC, c_kl]
    push_cast
    exact double_perron_beta_const hk1 hl1
  -- Asymptotic filters as `N → ∞`
  have hlogN_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL_ev_eq : ∀ᶠ N : ℕ in atTop, L N = r * Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    dsimp [L, R]
    rw [Real.log_rpow (by exact_mod_cast hN1 : (0 : ℝ) < N)]
  have hL_top : Tendsto L atTop atTop :=
    (hlogN_top.const_mul_atTop hr0).congr' (hL_ev_eq.mono fun _ h => h.symm)
  have hh_top : Tendsto h atTop atTop :=
    tendsto_nat_floor_atTop.comp (hlogN_top.const_mul_atTop hη0)
  -- Growth bound on `M_G (h N)`, `Real.log (h N)`, `qC (h N)` by `(L N) ^ (1 / 16 : ℝ)`
  let a_G : ℝ := 9 * (k : ℝ) * Real.exp 1
  let K_M : ℝ := OAI.LargePrimeGaps.qM (3 * k)
  let C_lip : ℝ := Real.exp (9 * (k : ℝ)) * ((3 + 12 * Real.exp 3) * (k : ℝ))
  have h_log_pow_o : Tendsto (fun y : ℕ => Real.exp (a_G + 1) * (Real.log (y : ℝ)) ^ a_G / (y : ℝ) ^ (1 / 16 : ℝ))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (OAI.LargePrimeGaps.qck a_G (s := 1 / 16) (by norm_num)).const_mul (Real.exp (a_G + 1))
  have h_log1_o : Tendsto (fun y : ℕ => Real.log (y : ℝ) / (y : ℝ) ^ (1 / 16 : ℝ)) atTop (𝓝 0) := by
    simpa using OAI.LargePrimeGaps.qck 1 (s := 1 / 16) (by norm_num)
  have hev_y : ∀ᶠ y : ℕ in atTop,
      Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC y + K_M / (y : ℝ)) ≤ (y : ℝ) ^ (1 / 16 : ℝ) ∧
        Real.log (y : ℝ) ≤ (y : ℝ) ^ (1 / 16 : ℝ) ∧
        OAI.LargePrimeGaps.qC y ≤ Real.exp 1 * (y : ℝ) ^ (1 / 16 : ℝ) ∧
        Real.exp (K_M / (y : ℝ)) - 1 ≤ 2 * K_M / (y : ℝ) := by
    have hlog_y_top := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [OAI.LargePrimeGaps.qc5, hlog_y_top.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max K_M 2),
      h_log_pow_o.eventually (Iio_mem_nhds zero_lt_one),
      h_log1_o.eventually (Iio_mem_nhds zero_lt_one)] with y hqc5 hlogy1 hy_ge ho1 ho2
    change 1 ≤ Real.log (y : ℝ) at hlogy1
    have hy0 : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_two ((le_max_right _ _).trans hy_ge)
    have hy_rpow_pos : 0 < (y : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hy0 _
    have hKM0 : 0 ≤ K_M := OAI.LargePrimeGaps.qbp (3 * k)
    have hKMy_le1 : K_M / (y : ℝ) ≤ 1 := (div_le_one hy0).mpr ((le_max_left _ _).trans hy_ge)
    have hqC_le1 : OAI.LargePrimeGaps.qC y ≤ Real.exp 1 * (1 + Real.log (Real.log (y : ℝ))) := by
      simpa only [OAI.LargePrimeGaps.qe6] using hqc5
    have hll_le : 1 + Real.log (Real.log (y : ℝ)) ≤ Real.log (y : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log (y : ℝ) by linarith)]
    have hqC_le_log : OAI.LargePrimeGaps.qC y ≤ Real.exp 1 * Real.log (y : ℝ) :=
      hqC_le1.trans (mul_le_mul_of_nonneg_left hll_le (Real.exp_pos 1).le)
    have hlog_le_rpow : Real.log (y : ℝ) ≤ (y : ℝ) ^ (1 / 16 : ℝ) :=
      ((div_lt_one hy_rpow_pos).mp ho2).le
    have hexp_le : Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC y + K_M / (y : ℝ)) ≤ (y : ℝ) ^ (1 / 16 : ℝ) := by
      have h1 : Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC y + K_M / (y : ℝ)) ≤
          Real.exp (a_G + 1) * (Real.log (y : ℝ)) ^ a_G := by
        calc Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC y + K_M / (y : ℝ))
            ≤ Real.exp (9 * (k : ℝ) * (Real.exp 1 * (1 + Real.log (Real.log (y : ℝ)))) + 1) := by gcongr
          _ = Real.exp (a_G + 1) * (Real.log (y : ℝ)) ^ a_G := by
              rw [Real.rpow_def_of_pos (show 0 < Real.log (y : ℝ) by linarith), ← Real.exp_add]
              congr 1; dsimp [a_G]; ring
      exact h1.trans ((div_lt_one hy_rpow_pos).mp ho1).le
    refine ⟨hexp_le, hlog_le_rpow, hqC_le_log.trans (mul_le_mul_of_nonneg_left hlog_le_rpow (Real.exp_pos 1).le), ?_⟩
    exact (OAI.LargePrimeGaps.qkL (by positivity) hKMy_le1).trans_eq (by ring)
  -- Define explicit constant `C_tot` so `E_B N := C_tot * (L N) ^ (-(1 / 16 : ℝ))`
  let A_scale : ℝ := (1 / r) ^ (1 / 16 : ℝ)
  let B_tail_coeff : ℝ := A_scale * (C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2 + Real.exp 2) * I_34
  let B_box1_coeff : ℝ := A_scale * C_p * I_inv
  let B_box2_coeff : ℝ := (A_scale ^ 3 * C_lip * 4 * Real.exp 1 + A_scale * (8 * r / η) * K_M) * I_inv
  let C_tot : ℝ := B_tail_coeff + B_box1_coeff + B_box2_coeff + 1
  let E_B : ℕ → ℝ := fun N => C_tot * (L N) ^ (-(1 / 16 : ℝ))
  have hEB_tend : Tendsto E_B atTop (𝓝 0) := by
    simpa [E_B] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hL_top).const_mul C_tot
  refine ⟨E_B, hEB_tend, ?_⟩
  filter_upwards [hL_ev_eq, hL_top.eventually_ge_atTop (max L_p (max 4 (2 * r / η))),
    hh_top.eventually_ge_atTop 2, hh_top.eventually hev_y, eventually_ge_atTop 2] with
    N hL_eq hL_big hh2 hy_bds hN2 S hS
  have hL_ge_Lp : L_p ≤ L N := (le_max_left _ _).trans hL_big
  have hL_ge4 : 4 ≤ L N := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_big
  have hL0 : 0 < L N := by linarith
  have hR_gt1 : 1 < R N := Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) hr0
  have hh1 : 1 ≤ h N := by omega
  -- Relate `h N` and `L N`: `(η / (2 * r)) * L N ≤ h N ≤ (1 / r) * L N`
  have hh_le_L : (h N : ℝ) ≤ (1 / r) * L N := by
    have h1 : (h N : ℝ) ≤ η * Real.log (N : ℝ) :=
      Nat.floor_le (mul_nonneg hη0.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))))
    have h2 : η * Real.log (N : ℝ) ≤ 1 * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hη1 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
    rw [hL_eq]; field_simp; linarith
  have hh_ge_L : (η / (2 * r)) * L N ≤ (h N : ℝ) := by
    have hlt : η * Real.log (N : ℝ) < (h N : ℝ) + 1 := Nat.lt_floor_add_one (η * Real.log (N : ℝ))
    have h1 : η * Real.log (N : ℝ) - 1 ≤ (h N : ℝ) := by linarith
    have h2r : 2 * r / η ≤ L N := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_big
    have h1_le_half : 1 ≤ (η / (2 * r)) * L N := by
      have hpos : 0 < 2 * r / η := by positivity
      calc (1 : ℝ) = (η / (2 * r)) * (2 * r / η) := by field_simp
        _ ≤ (η / (2 * r)) * L N := mul_le_mul_of_nonneg_left h2r (by positivity)
    have heq_eta : η * Real.log (N : ℝ) = (η / r) * L N := by rw [hL_eq]; field_simp
    have hdouble : (η / r) * L N = 2 * ((η / (2 * r)) * L N) := by ring
    linarith
  have hh_rpow_le : (h N : ℝ) ^ (1 / 16 : ℝ) ≤ A_scale * (L N) ^ (1 / 16 : ℝ) := by
    calc (h N : ℝ) ^ (1 / 16 : ℝ) ≤ ((1 / r) * L N) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hh_le_L (by norm_num)
      _ = A_scale * (L N) ^ (1 / 16 : ℝ) := Real.mul_rpow (by positivity) hL0.le
  obtain ⟨hMG_le, hlogh_le, hqC_le, hexp_KM_le⟩ := hy_bds
  have hMG_L : Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC (h N) + K_M / (h N : ℝ)) ≤
      A_scale * (L N) ^ (1 / 16 : ℝ) := hMG_le.trans hh_rpow_le
  -- Pointwise bound and integrability of `PsiL S k l (L N)`
  have hPsiL_pt_bd : ∀ p : ℝ × ℝ, ‖PsiL S k l (L N) p‖ ≤
      (A_scale * (L N) ^ (1 / 16 : ℝ)) * C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2 *
        ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) := by
    intro p
    unfold PsiL
    rw [norm_mul, norm_mul, norm_pow]
    have hz_nn : ∀ i : Fin 2, 0 ≤ (![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)] i).re := by
      intro i; fin_cases i
      · have : wC p.1 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.1 / L N : ℝ) : ℂ) := by
          dsimp [wC]; push_cast; field_simp
        simp [this]; positivity
      · have : wC p.2 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.2 / L N : ℝ) : ℂ) := by
          dsimp [wC]; push_cast; field_simp
        simp [this]; positivity
    have hG_bd : ‖globalG S k ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)]‖ ≤ A_scale * (L N) ^ (1 / 16 : ℝ) :=
      (globalG_bounds hh2 hS _ hz_nn).1.trans hMG_L
    obtain ⟨hz1_bd, hzs_bd⟩ := hzeta_bd (by linarith : 2 ≤ L N)
    have hpole_bd : ‖poleFactor (L N) p.1 p.2‖ ≤
        C_z ^ 3 * (Real.log (|p.1| + 4)) ^ 11 * (Real.log (|p.2| + 4)) ^ 11 := by
      unfold poleFactor
      rw [norm_mul, norm_mul]
      calc ‖riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L N + ((1 : ℂ) + Complex.I * p.2) / L N) / (L N : ℂ)‖ *
            ‖((((1 : ℂ) + Complex.I * p.1) / L N) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L N))⁻¹‖ *
            ‖((((1 : ℂ) + Complex.I * p.2) / L N) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.2) / L N))⁻¹‖
          ≤ (C_z * Real.log (|p.1| + 4) * Real.log (|p.2| + 4)) *
              (C_z * (Real.log (|p.1| + 4)) ^ 10) * (C_z * (Real.log (|p.2| + 4)) ^ 10) := by
            have b1 := hzs_bd p.1 p.2
            have b2 := hz1_bd p.1
            have b3 := hz1_bd p.2
            have hlog1 : 0 ≤ Real.log (|p.1| + 4) := Real.log_nonneg (by linarith [abs_nonneg p.1])
            have hlog2 : 0 ≤ Real.log (|p.2| + 4) := Real.log_nonneg (by linarith [abs_nonneg p.2])
            exact mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)) b3 (norm_nonneg _) (by positivity)
        _ = C_z ^ 3 * (Real.log (|p.1| + 4)) ^ 11 * (Real.log (|p.2| + 4)) ^ 11 := by ring
    have hpole_k : ‖poleFactor (L N) p.1 p.2‖ ^ k ≤
        C_z ^ (3 * k) * (C_m * (1 + p.1 ^ 2) ^ (1 / 8 : ℝ)) * (C_m * (1 + p.2 ^ 2) ^ (1 / 8 : ℝ)) := by
      calc ‖poleFactor (L N) p.1 p.2‖ ^ k
          ≤ (C_z ^ 3 * (Real.log (|p.1| + 4)) ^ 11 * (Real.log (|p.2| + 4)) ^ 11) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) hpole_bd k
        _ = C_z ^ (3 * k) * (Real.log (|p.1| + 4)) ^ (11 * k) * (Real.log (|p.2| + 4)) ^ (11 * k) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ C_z ^ (3 * k) * (C_m * (1 + p.1 ^ 2) ^ (1 / 8 : ℝ)) * (C_m * (1 + p.2 ^ 2) ^ (1 / 8 : ℝ)) := by
            have hlog1 : 0 ≤ (Real.log (|p.1| + 4)) ^ (11 * k) := pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg p.1])) _
            have hlog2 : 0 ≤ (Real.log (|p.2| + 4)) ^ (11 * k) := pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg p.2])) _
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hlog_bd p.1) (by positivity)) (hlog_bd p.2) hlog2 (by positivity)
    have hrpow_78 : ∀ u : ℝ, (1 + u ^ 2) ^ (1 / 8 : ℝ) * (1 + u ^ 2)⁻¹ = (1 + u ^ 2) ^ (-(7 / 8 : ℝ)) := by
      intro u
      rw [← Real.rpow_neg_one (1 + u ^ 2), ← Real.rpow_add (by positivity)]
      norm_num
    calc ‖globalG S k ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)]‖ *
          ‖poleFactor (L N) p.1 p.2‖ ^ k *
          ‖Complex.exp (wC p.1 + wC p.2) / (wC p.1 * wC p.2) ^ (l + 1)‖
        ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) *
            (C_z ^ (3 * k) * (C_m * (1 + p.1 ^ 2) ^ (1 / 8 : ℝ)) * (C_m * (1 + p.2 ^ 2) ^ (1 / 8 : ℝ))) *
            (Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
          mul_le_mul (mul_le_mul hG_bd hpole_k (by positivity) (by positivity)) (hK0_norm p) (norm_nonneg _) (by positivity)
      _ = (A_scale * (L N) ^ (1 / 16 : ℝ)) * C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2 *
            (((1 + p.1 ^ 2) ^ (1 / 8 : ℝ) * (1 + p.1 ^ 2)⁻¹) * ((1 + p.2 ^ 2) ^ (1 / 8 : ℝ) * (1 + p.2 ^ 2)⁻¹)) := by ring
      _ = _ := by rw [hrpow_78 p.1, hrpow_78 p.2]
  -- Continuity / measurability of `PsiL` to get `Integrable (PsiL S k l (L N)) volume`
  have hPsiL_int : Integrable (PsiL S k l (L N)) volume := by
    -- We ALREADY know `PsiL S k l (L N) p = (L N : ℂ) ^ k * ∑' d, F d p` from `TS_eq_double_perron`'s `hasSum_integral_of_summable_integral_norm`!
    -- Even faster: dominate by `hp_34.const_mul _` and check `Continuous (PsiL S k l (L N))`!
    have hdom_PsiL : Integrable (fun p : ℝ × ℝ =>
        ((A_scale * (L N) ^ (1 / 16 : ℝ)) * C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2) *
          ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ)))) volume :=
      hp_34.const_mul _
    -- Avoid proving continuity of `globalG` directly: use `hasSum_integral_of_summable_integral_norm`!
    let m := k + l
    have hm : 1 ≤ m := by omega
    let K1 : ℝ → ℂ := fun u => Complex.exp (wC u) / (wC u) ^ (m + 1)
    let F : (ℕ × ℕ) → (ℝ × ℝ) → ℂ := fun d p =>
      sqfreePairTerm S ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)] d * (K1 p.1 * K1 p.2)
    let z_real : Fin 2 → ℂ := ![((1 / L N : ℝ) : ℂ), ((1 / L N : ℝ) : ℂ)]
    have hz_re : ∀ p : ℝ × ℝ, (wC p.1 / (L N : ℂ)).re = 1 / L N ∧ (wC p.2 / (L N : ℂ)).re = 1 / L N := by
      intro p
      have h1 : wC p.1 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.1 / L N : ℝ) : ℂ) := by
        dsimp [wC]; push_cast; field_simp
      have h2 : wC p.2 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.2 / L N : ℝ) : ℂ) := by
        dsimp [wC]; push_cast; field_simp
      rw [h1, h2]; simp
    have hK_norm : ∀ p : ℝ × ℝ, ‖K1 p.1 * K1 p.2‖ ≤ Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
      intro p; rw [norm_mul]
      calc ‖K1 p.1‖ * ‖K1 p.2‖
          ≤ (Real.exp 1 * (1 + p.1 ^ 2)⁻¹) * (Real.exp 1 * (1 + p.2 ^ 2)⁻¹) :=
            mul_le_mul (norm_exp_div_wC_pow_le hm p.1) (norm_exp_div_wC_pow_le hm p.2) (norm_nonneg _) (by positivity)
        _ = Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
            rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; ring
    have hF_meas : ∀ d : ℕ × ℕ, AEStronglyMeasurable (F d) volume := by
      intro d
      by_cases hd : Squarefree d.1 ∧ Squarefree d.2
      · refine Continuous.aestronglyMeasurable ?_
        have hd1_ne : (d.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.1.ne_zero
        have hd2_ne : (d.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.2.ne_zero
        have hF_eq : F d = fun p : ℝ × ℝ =>
            ((μ d.1 : ℂ) * (μ d.2 : ℂ) * (nuProd S (Nat.lcm d.1 d.2) : ℂ) / (Nat.lcm d.1 d.2 : ℂ)) *
              Complex.exp (Complex.log (d.1 : ℂ) * -(wC p.1 / (L N : ℂ))) *
              Complex.exp (Complex.log (d.2 : ℂ) * -(wC p.2 / (L N : ℂ))) *
              (K1 p.1 * K1 p.2) := by
          ext p; dsimp [F, sqfreePairTerm]
          rw [if_pos hd, Complex.cpow_def_of_ne_zero hd1_ne, Complex.cpow_def_of_ne_zero hd2_ne]
        rw [hF_eq]; dsimp [K1, wC]
        refine Continuous.mul (by fun_prop) (Continuous.mul ?_ ?_)
        · exact Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero (m + 1) (wC_ne_zero p.1)
        · exact Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero (m + 1) (wC_ne_zero p.2)
      · have h0 : F d = 0 := by ext p; simp [F, sqfreePairTerm, hd]
        rw [h0]; exact aestronglyMeasurable_const
    have hPsiL_meas : AEStronglyMeasurable (PsiL S k l (L N)) volume := by
      have htsum_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => (L N : ℂ) ^ k * ∑' d : ℕ × ℕ, F d p) volume :=
        ((AEMeasurable.tsum fun d => (hF_meas d).aemeasurable).aestronglyMeasurable).const_mul _
      refine htsum_meas.congr (Eventually.of_forall fun p => ?_)
      dsimp [F]; rw [tsum_mul_right]
      have heul := (sqfree_pair_euler_eq hh1 hS (one_div_pos.mpr hL0)
        (z := ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)])
        (fun i => by fin_cases i <;> simp [(hz_re p).1, (hz_re p).2])).2
      rw [heul]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      unfold PsiL poleFactor K1
      have hw1_ne : wC p.1 ≠ 0 := wC_ne_zero p.1
      have hw2_ne : wC p.2 ≠ 0 := wC_ne_zero p.2
      have hLc_ne : (L N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
      have hζ1_ne : riemannZeta (1 + wC p.1 / (L N : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp [(hz_re p).1]; positivity)
      have hζ2_ne : riemannZeta (1 + wC p.2 / (L N : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp [(hz_re p).2]; positivity)
      have hpole_id : (L N : ℂ) * (riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) /
          (riemannZeta (1 + wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ)))) =
          ((riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L N + ((1 : ℂ) + Complex.I * p.2) / L N) / (L N : ℂ)) *
            ((((1 : ℂ) + Complex.I * p.1) / L N) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L N))⁻¹ *
            ((((1 : ℂ) + Complex.I * p.2) / L N) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.2) / L N))⁻¹) *
            (wC p.1 * wC p.2) := by
        change (L N : ℂ) * (riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) /
          (riemannZeta (1 + wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ)))) =
          ((riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) / (L N : ℂ)) *
            ((wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.1 / (L N : ℂ)))⁻¹ *
            ((wC p.2 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ)))⁻¹) *
            (wC p.1 * wC p.2)
        field_simp
      have hm_split : m + 1 = k + (l + 1) := by dsimp [m]; omega
      rw [hm_split, pow_add (wC p.1) k (l + 1), pow_add (wC p.2) k (l + 1), Complex.exp_add]
      calc (L N : ℂ) ^ k * (globalG S k ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)] *
              (riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) /
                (riemannZeta (1 + wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ)))) ^ k *
              ((Complex.exp (wC p.1) / (wC p.1 ^ k * wC p.1 ^ (l + 1))) *
                (Complex.exp (wC p.2) / (wC p.2 ^ k * wC p.2 ^ (l + 1)))))
          = globalG S k ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)] *
              ((L N : ℂ) * (riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) /
                (riemannZeta (1 + wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ))))) ^ k *
              ((Complex.exp (wC p.1) * Complex.exp (wC p.2)) /
                ((wC p.1 * wC p.2) ^ k * (wC p.1 * wC p.2) ^ (l + 1))) := by
            simp only [mul_pow]; ring
        _ = _ := by
            rw [hpole_id, mul_pow]
            have hwk_ne : (wC p.1 * wC p.2) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero hw1_ne hw2_ne)
            have hwl_ne : (wC p.1 * wC p.2) ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) (mul_ne_zero hw1_ne hw2_ne)
            field_simp
    refine Integrable.mono' hdom_PsiL hPsiL_meas (Eventually.of_forall fun p => ?_)
    refine (hPsiL_pt_bd p).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg p.1)) (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg p.2)) (by norm_num))
      (by positivity) (by positivity)
  -- Split `ℝ × ℝ` into `B_U` and `B_Uᶜ`
  let U : ℝ := Real.sqrt (L N)
  let B_U : Set (ℝ × ℝ) := Icc (-U) U ×ˢ Icc (-U) U
  have hBU_meas : MeasurableSet B_U := measurableSet_Icc.prod measurableSet_Icc
  -- Bound `singNat S`
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hsing_le : singNat S ≤ A_scale * (L N) ^ (1 / 16 : ℝ) := by
    have h0 := (globalG_bounds hh2 hS (fun _ => 0) (by simp)).1.trans hMG_L
    rw [globalG_zero_eq_singNat hS_card, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (singNat_nonneg S)] at h0
    exact h0
  -- Tail factor on `B_Uᶜ`
  have htail_rpow : ∀ p ∈ B_Uᶜ,
      (1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ)) ≤
        (L N) ^ (-(1 / 8 : ℝ)) * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by
    intro p hp
    have hsplit : ∀ u : ℝ, (1 + u ^ 2) ^ (-(7 / 8 : ℝ)) =
        (1 + u ^ 2) ^ (-(1 / 8 : ℝ)) * (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) := by
      intro u; rw [← Real.rpow_add (by positivity)]; norm_num
    rw [hsplit p.1, hsplit p.2]
    have hprod_eq : ((1 + p.1 ^ 2) ^ (-(1 / 8 : ℝ)) * (1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ))) *
        ((1 + p.2 ^ 2) ^ (-(1 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) =
        ((1 + p.1 ^ 2) ^ (-(1 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(1 / 8 : ℝ))) *
          ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by ring
    rw [hprod_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hnot : ¬ (|p.1| ≤ U ∧ |p.2| ≤ U) := by
      intro habs
      exact hp ⟨abs_le.mp habs.1, abs_le.mp habs.2⟩
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hp1 | hp2
    · have hsq_gt : L N ≤ 1 + p.1 ^ 2 := by
        have h1 : U ^ 2 < |p.1| ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (L N)]) hp1
        rw [Real.sq_sqrt hL0.le, sq_abs] at h1; linarith
      have hr1 : (1 + p.1 ^ 2) ^ (-(1 / 8 : ℝ)) ≤ (L N) ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hL0 hsq_gt (by norm_num)
      have hr2 : (1 + p.2 ^ 2) ^ (-(1 / 8 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg p.2)) (by norm_num)
      exact (mul_le_of_le_one_right (by positivity) hr2).trans hr1
    · have hsq_gt : L N ≤ 1 + p.2 ^ 2 := by
        have h1 : U ^ 2 < |p.2| ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (L N)]) hp2
        rw [Real.sq_sqrt hL0.le, sq_abs] at h1; linarith
      have hr2 : (1 + p.2 ^ 2) ^ (-(1 / 8 : ℝ)) ≤ (L N) ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hL0 hsq_gt (by norm_num)
      have hr1 : (1 + p.1 ^ 2) ^ (-(1 / 8 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg p.1)) (by norm_num)
      exact (mul_le_of_le_one_left (by positivity) hr1).trans hr2
  -- Tail integral bound
  have hD_int_all : Integrable (fun p => PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p) volume :=
    hPsiL_int.sub (hPsi0_int.const_mul _)
  have hInt_tail : ‖∫ p in B_Uᶜ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖ ≤
      B_tail_coeff * (L N) ^ (-(1 / 16 : ℝ)) := by
    let C_tail_N : ℝ := A_scale * (C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2 + Real.exp 2) * (L N) ^ (-(1 / 16 : ℝ))
    have hpt_tail : ∀ p ∈ B_Uᶜ,
        ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ ≤
          C_tail_N * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by
      intro p hp
      have h1 := hPsiL_pt_bd p
      have hsing_Psi0 : ‖(singNat S : ℂ) * Psi0 k l p‖ ≤
          (A_scale * (L N) ^ (1 / 16 : ℝ)) * Real.exp 2 *
            ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (singNat_nonneg S)]
        have h_inv_78 : ∀ u : ℝ, (1 + u ^ 2)⁻¹ ≤ (1 + u ^ 2) ^ (-(7 / 8 : ℝ)) := by
          intro u; rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg u)) (by norm_num)
        have hPsi0_78 : ‖Psi0 k l p‖ ≤ Real.exp 2 * ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) :=
          (hPsi0_norm p).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul (h_inv_78 p.1) (h_inv_78 p.2) (by positivity) (by positivity)) (Real.exp_pos 2).le)
        calc singNat S * ‖Psi0 k l p‖
            ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) *
                (Real.exp 2 * ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ)))) :=
              mul_le_mul hsing_le hPsi0_78 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hsum_78 : ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ ≤
          (A_scale * (C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2 + Real.exp 2) * (L N) ^ (1 / 16 : ℝ)) *
            ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) := by
        calc ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖
            ≤ ‖PsiL S k l (L N) p‖ + ‖(singNat S : ℂ) * Psi0 k l p‖ := norm_sub_le _ _
          _ ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) * C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2 *
                ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) +
              (A_scale * (L N) ^ (1 / 16 : ℝ)) * Real.exp 2 *
                ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) := add_le_add h1 hsing_Psi0
          _ = _ := by ring
      have hrpow_comb : (L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 8 : ℝ)) = (L N) ^ (-(1 / 16 : ℝ)) := by
        rw [← Real.rpow_add hL0]; norm_num
      calc ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖
          ≤ (A_scale * (C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2 + Real.exp 2) * (L N) ^ (1 / 16 : ℝ)) *
              ((L N) ^ (-(1 / 8 : ℝ)) * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ)))) :=
            hsum_78.trans (mul_le_mul_of_nonneg_left (htail_rpow p hp) (by positivity))
        _ = (A_scale * (C_z ^ (3 * k) * C_m ^ 2 * Real.exp 2 + Real.exp 2) *
              ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 8 : ℝ)))) *
              ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by ring
        _ = C_tail_N * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by
            rw [hrpow_comb]
    calc ‖∫ p in B_Uᶜ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖
        ≤ ∫ p in B_Uᶜ, ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p in B_Uᶜ, C_tail_N * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) :=
          setIntegral_mono_on hD_int_all.norm.integrableOn (hp_34.const_mul C_tail_N).integrableOn
            hBU_meas.compl hpt_tail
      _ ≤ ∫ p : ℝ × ℝ, C_tail_N * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) :=
          setIntegral_le_integral (hp_34.const_mul C_tail_N) (Eventually.of_forall fun p => by dsimp [C_tail_N]; positivity)
      _ = B_tail_coeff * (L N) ^ (-(1 / 16 : ℝ)) := by
          rw [integral_const_mul]; dsimp [C_tail_N, B_tail_coeff, I_34]; ring
  -- Box integral bound on `B_U`
  have hInt_box : ‖∫ p in B_U, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖ ≤
      (B_box1_coeff + B_box2_coeff) * (L N) ^ (-(1 / 16 : ℝ)) := by
    let C_box_N : ℝ := (A_scale * C_p + (A_scale ^ 3 * C_lip * 4 * Real.exp 1 + A_scale * (8 * r / η) * K_M)) *
      (L N) ^ (-(1 / 16 : ℝ))
    have hL_ge1 : 1 ≤ L N := by linarith
    have hpt_box : ∀ p ∈ B_U,
        ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ ≤
          C_box_N * (Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) := by
      intro p hp
      have hp1_abs : |p.1| ≤ U := abs_le.mpr hp.1
      have hp2_abs : |p.2| ≤ U := abs_le.mpr hp.2
      let z : Fin 2 → ℂ := ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)]
      have hz_nn : ∀ i : Fin 2, 0 ≤ (z i).re := by
        intro i; fin_cases i
        · have : wC p.1 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.1 / L N : ℝ) : ℂ) := by
            dsimp [wC]; push_cast; field_simp
          simp [z, this]; positivity
        · have : wC p.2 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.2 / L N : ℝ) : ℂ) := by
            dsimp [wC]; push_cast; field_simp
          simp [z, this]; positivity
      have hg_bds := globalG_bounds hh2 hS z hz_nn
      have hsplit_D : PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p =
          (globalG S k z * ((poleFactor (L N) p.1 p.2) ^ k - 1 / (wC p.1 + wC p.2) ^ k) +
            (globalG S k z - (singNat S : ℂ)) * (1 / (wC p.1 + wC p.2) ^ k)) *
          (Complex.exp (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1))) := by
        unfold PsiL Psi0
        dsimp only [z]
        simp only [div_eq_mul_inv, mul_inv, one_mul]
        ring
      rw [hsplit_D, norm_mul]
      -- Piece 1 bound
      have hP1 : ‖globalG S k z * ((poleFactor (L N) p.1 p.2) ^ k - 1 / (wC p.1 + wC p.2) ^ k)‖ ≤
          A_scale * C_p * (L N) ^ (-(1 / 16 : ℝ)) := by
        rw [norm_mul]
        have hp_sub := hpole_box hL_ge_Lp hp1_abs hp2_abs
        calc ‖globalG S k z‖ * ‖(poleFactor (L N) p.1 p.2) ^ k - 1 / (wC p.1 + wC p.2) ^ k‖
            ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) * (C_p * (L N) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (hg_bds.1.trans hMG_L) hp_sub (norm_nonneg _) (by positivity)
          _ = A_scale * C_p * ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 2 : ℝ))) := by ring
          _ = A_scale * C_p * (L N) ^ (-(7 / 16 : ℝ)) := by
              rw [← Real.rpow_add hL0]; norm_num
          _ ≤ A_scale * C_p * (L N) ^ (-(1 / 16 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      -- Piece 2 bound
      have hP2 : ‖(globalG S k z - (singNat S : ℂ)) * (1 / (wC p.1 + wC p.2) ^ k)‖ ≤
          (A_scale ^ 3 * C_lip * 4 * Real.exp 1 + A_scale * (8 * r / η) * K_M) * (L N) ^ (-(1 / 16 : ℝ)) := by
        rw [norm_mul]
        have hws_re : (wC p.1 + wC p.2).re = 2 := by simp [wC]; norm_num
        have hws_ge1 : 1 ≤ ‖wC p.1 + wC p.2‖ := by
          have := Complex.re_le_norm (wC p.1 + wC p.2); linarith
        have hinv_le1 : ‖1 / (wC p.1 + wC p.2) ^ k‖ ≤ 1 := by
          rw [norm_div, norm_one, norm_pow]; exact div_le_one_of_le₀ (one_le_pow₀ hws_ge1) (by positivity)
        have hsum_z : ∑ i : Fin 2, ‖z i‖ ≤ 4 * (L N) ^ (-(1 / 2 : ℝ)) := by
          rw [Fin.sum_univ_two]
          have hsqrt_ge1 : 1 ≤ U := by dsimp [U]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL_ge1
          have hdiv_U : (1 + U) / L N ≤ 2 * (L N) ^ (-(1 / 2 : ℝ)) := by
            calc (1 + U) / L N ≤ (2 * U) / L N := by gcongr; linarith
              _ = 2 * ((L N) ^ (1 / 2 : ℝ) * (L N) ^ (-1 : ℝ)) := by
                  dsimp [U]; rw [Real.sqrt_eq_rpow, Real.rpow_neg_one]; ring
              _ = 2 * (L N) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hL0]; norm_num
          have hz0_le : ‖z 0‖ ≤ 2 * (L N) ^ (-(1 / 2 : ℝ)) := by
            dsimp [z]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
            exact (div_le_div_of_nonneg_right ((norm_wC_le p.1).trans (by linarith)) hL0.le).trans hdiv_U
          have hz1_le : ‖z 1‖ ≤ 2 * (L N) ^ (-(1 / 2 : ℝ)) := by
            dsimp [z]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
            exact (div_le_div_of_nonneg_right ((norm_wC_le p.2).trans (by linarith)) hL0.le).trans hdiv_U
          linarith
        have hexp_pref_le : Real.exp (9 * (k : ℝ) * OAI.LargePrimeGaps.qC (h N)) ≤ A_scale * (L N) ^ (1 / 16 : ℝ) := by
          have hKM_nn : 0 ≤ K_M / (h N : ℝ) := div_nonneg (OAI.LargePrimeGaps.qbp (3 * k)) (Nat.cast_nonneg _)
          exact (Real.exp_le_exp.mpr (le_add_of_nonneg_right hKM_nn)).trans hMG_L
        have htail_KM_le : 2 * (Real.exp (K_M / (h N : ℝ)) - 1) ≤ (8 * r / η) * K_M * (L N) ^ (-1 : ℝ) := by
          have hKM_nn : 0 ≤ K_M := OAI.LargePrimeGaps.qbp (3 * k)
          have hpos_low : 0 < (η / (2 * r)) * L N := by positivity
          calc 2 * (Real.exp (K_M / (h N : ℝ)) - 1)
              ≤ 2 * (2 * K_M / (h N : ℝ)) := mul_le_mul_of_nonneg_left hexp_KM_le zero_le_two
            _ = (4 * K_M) / (h N : ℝ) := by ring
            _ ≤ (4 * K_M) / ((η / (2 * r)) * L N) :=
                div_le_div_of_nonneg_left (by positivity) hpos_low hh_ge_L
            _ = (8 * r / η) * K_M * (L N) ^ (-1 : ℝ) := by
                rw [Real.rpow_neg_one]; field_simp; ring
        have hlogh_L : Real.log (h N : ℝ) ≤ A_scale * (L N) ^ (1 / 16 : ℝ) := hlogh_le.trans hh_rpow_le
        have hqC_L : OAI.LargePrimeGaps.qC (h N) ≤ Real.exp 1 * (A_scale * (L N) ^ (1 / 16 : ℝ)) :=
          hqC_le.trans (mul_le_mul_of_nonneg_left hh_rpow_le (Real.exp_pos 1).le)
        have hlogh_nn : 0 ≤ Real.log (h N : ℝ) := Real.log_nonneg (by exact_mod_cast hh1)
        have hqC_nn : 0 ≤ OAI.LargePrimeGaps.qC (h N) := OAI.LargePrimeGaps.qct (h N)
        have hterm1 : C_lip * Real.log (h N : ℝ) * (∑ i : Fin 2, ‖z i‖) * OAI.LargePrimeGaps.qC (h N) ≤
            (A_scale ^ 2 * C_lip * 4 * Real.exp 1) * (L N) ^ (-(3 / 8 : ℝ)) := by
          have hrpow_38 : (L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 2 : ℝ)) * (L N) ^ (1 / 16 : ℝ) =
              (L N) ^ (-(3 / 8 : ℝ)) := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
          calc C_lip * Real.log (h N : ℝ) * (∑ i : Fin 2, ‖z i‖) * OAI.LargePrimeGaps.qC (h N)
              ≤ C_lip * (A_scale * (L N) ^ (1 / 16 : ℝ)) * (4 * (L N) ^ (-(1 / 2 : ℝ))) *
                  (Real.exp 1 * (A_scale * (L N) ^ (1 / 16 : ℝ))) := by
                have m1 : C_lip * Real.log (h N : ℝ) ≤ C_lip * (A_scale * (L N) ^ (1 / 16 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlogh_L (by dsimp [C_lip]; positivity)
                have m2 := mul_le_mul m1 hsum_z (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
                exact mul_le_mul m2 hqC_L hqC_nn (by positivity)
            _ = (A_scale ^ 2 * C_lip * 4 * Real.exp 1) *
                  ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 2 : ℝ)) * (L N) ^ (1 / 16 : ℝ)) := by ring
            _ = _ := by rw [hrpow_38]
        have hg_diff : ‖globalG S k z - (singNat S : ℂ)‖ ≤
            (A_scale ^ 3 * C_lip * 4 * Real.exp 1 + A_scale * (8 * r / η) * K_M) * (L N) ^ (-(1 / 16 : ℝ)) := by
          have hr1 : (L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(3 / 8 : ℝ)) ≤ (L N) ^ (-(1 / 16 : ℝ)) := by
            rw [← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
          have hr2 : (L N) ^ (1 / 16 : ℝ) * (L N) ^ (-1 : ℝ) ≤ (L N) ^ (-(1 / 16 : ℝ)) := by
            rw [← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
          have hexp_sub_nn : 0 ≤ Real.exp (K_M / (h N : ℝ)) - 1 :=
            sub_nonneg.mpr (Real.one_le_exp (div_nonneg (OAI.LargePrimeGaps.qbp (3 * k)) (Nat.cast_nonneg _)))
          calc ‖globalG S k z - (singNat S : ℂ)‖
              ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) *
                  ((A_scale ^ 2 * C_lip * 4 * Real.exp 1) * (L N) ^ (-(3 / 8 : ℝ)) +
                    (8 * r / η) * K_M * (L N) ^ (-1 : ℝ)) := by
                refine hg_bds.2.trans (mul_le_mul hexp_pref_le (add_le_add hterm1 htail_KM_le) ?_ (by positivity))
                exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlogh_nn)
                  (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hqC_nn) (mul_nonneg zero_le_two hexp_sub_nn)
            _ = (A_scale ^ 3 * C_lip * 4 * Real.exp 1) * ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(3 / 8 : ℝ))) +
                  (A_scale * (8 * r / η) * K_M) * ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-1 : ℝ)) := by ring
            _ ≤ (A_scale ^ 3 * C_lip * 4 * Real.exp 1) * (L N) ^ (-(1 / 16 : ℝ)) +
                  (A_scale * (8 * r / η) * K_M) * (L N) ^ (-(1 / 16 : ℝ)) := by
                have c1 : 0 ≤ A_scale ^ 3 * C_lip * 4 * Real.exp 1 := by dsimp [A_scale, C_lip]; positivity
                have c2 : 0 ≤ A_scale * (8 * r / η) * K_M := by
                  have := OAI.LargePrimeGaps.qbp (3 * k); dsimp [A_scale]; positivity
                exact add_le_add (mul_le_mul_of_nonneg_left hr1 c1) (mul_le_mul_of_nonneg_left hr2 c2)
            _ = _ := by ring
        exact (mul_le_of_le_one_right (norm_nonneg _) hinv_le1).trans hg_diff
      have hsum_P12 : ‖globalG S k z * ((poleFactor (L N) p.1 p.2) ^ k - 1 / (wC p.1 + wC p.2) ^ k) +
            (globalG S k z - (singNat S : ℂ)) * (1 / (wC p.1 + wC p.2) ^ k)‖ ≤ C_box_N := by
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ A_scale * C_p * (L N) ^ (-(1 / 16 : ℝ)) +
                (A_scale ^ 3 * C_lip * 4 * Real.exp 1 + A_scale * (8 * r / η) * K_M) * (L N) ^ (-(1 / 16 : ℝ)) :=
              add_le_add hP1 hP2
          _ = C_box_N := by dsimp [C_box_N]; ring
      have hC_box_nn : 0 ≤ C_box_N :=
        (norm_nonneg _).trans hsum_P12
      exact mul_le_mul hsum_P12 (hK0_norm p) (norm_nonneg _) hC_box_nn
    have hC_box_nn : 0 ≤ C_box_N := by
      have := OAI.LargePrimeGaps.qbp (3 * k)
      dsimp [C_box_N, A_scale, C_lip]; positivity
    calc ‖∫ p in B_U, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖
        ≤ ∫ p in B_U, ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p in B_U, C_box_N * (Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
          setIntegral_mono_on hD_int_all.norm.integrableOn (hp_inv.const_mul C_box_N).integrableOn hBU_meas hpt_box
      _ ≤ ∫ p : ℝ × ℝ, C_box_N * (Real.exp 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
          setIntegral_le_integral (hp_inv.const_mul C_box_N) (Eventually.of_forall fun p => by positivity)
      _ = (B_box1_coeff + B_box2_coeff) * (L N) ^ (-(1 / 16 : ℝ)) := by
          rw [integral_const_mul]; dsimp [C_box_N, B_box1_coeff, B_box2_coeff, I_inv]; ring
  -- Combine `B_U` and `B_Uᶜ` with `TS_eq_double_perron` and `hPsi0_eval`
  have hdiff_C : (((TS S (R N) (k + l) / (L N) ^ (k + 2 * l) - c_kl * singNat S : ℝ)) : ℂ) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, TS_eq_double_perron hk1 hl1 hh1 hS hR_gt1]
    have hsing_Psi0 : ((c_kl : ℂ) * (singNat S : ℂ)) =
        (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, (singNat S : ℂ) * Psi0 k l p := by
      rw [integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi) ^ 2)⁻¹ : ℂ) (singNat S : ℂ),
        mul_assoc, hPsi0_eval, mul_comm]
    rw [hsing_Psi0, ← mul_sub, ← integral_sub hPsiL_int (hPsi0_int.const_mul _)]
  have habs_eq_norm : |TS S (R N) (k + l) / (L N) ^ (k + 2 * l) - c_kl * singNat S| =
      ‖(((TS S (R N) (k + l) / (L N) ^ (k + 2 * l) - c_kl * singNat S : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq_norm, hdiff_C, norm_mul, ← integral_add_compl hBU_meas hD_int_all]
  have h2pi_inv_le1 : ‖(((2 * Real.pi) ^ 2)⁻¹ : ℂ)‖ ≤ 1 := by
    push_cast
    rw [norm_inv, norm_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hge1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hge1)
  calc ‖(((2 * Real.pi) ^ 2)⁻¹ : ℂ)‖ *
        ‖(∫ p in B_U, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)) +
          ∫ p in B_Uᶜ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖
      ≤ 1 * (‖∫ p in B_U, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖ +
          ‖∫ p in B_Uᶜ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖) :=
        mul_le_mul h2pi_inv_le1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ (B_box1_coeff + B_box2_coeff) * (L N) ^ (-(1 / 16 : ℝ)) +
          B_tail_coeff * (L N) ^ (-(1 / 16 : ℝ)) := by rw [one_mul]; exact add_le_add hInt_box hInt_tail
    _ ≤ E_B N := by
        dsimp [E_B, C_tot]
        nlinarith [Real.rpow_pos_of_pos hL0 (-(1 / 16 : ℝ))]

end GPYH1

open Filter in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1.H1 := by
  intro η r hη0 hη1 hr0 hr4 k l hk hl
  dsimp only []
  let h : ℕ → ℕ := fun N => ⌊η * Real.log (N : ℝ)⌋₊
  let R : ℕ → ℝ := fun N => (N : ℝ) ^ r
  let L : ℕ → ℝ := fun N => Real.log (R N)
  let T : ℕ → Finset (Finset ℕ) := fun N => (Finset.Icc 1 (h N)).powersetCard k
  let w : ℕ → ℕ → Finset ℕ → ℝ := fun N n S =>
    ((∑ d ∈ (Finset.Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (ArithmeticFunction.moebius d : ℝ) * (Real.log (R N / d)) ^ (k + l)) /
      (Nat.factorial (k + l) : ℝ)) ^ 2
  let C : ℕ → ℝ := fun N =>
    (N : ℝ) * (h N : ℝ) ^ k * (Real.log (R N)) ^ (k + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 2 * l) : ℝ))
  let c_kl : ℝ := (Nat.choose (2 * l) l : ℝ) / ((k + 2 * l).factorial : ℝ)
  have hc_kl_pos : 0 < c_kl := by
    dsimp [c_kl]
    have hch : 0 < Nat.choose (2 * l) l := Nat.choose_pos (by omega)
    positivity
  let M_sing : ℕ → ℝ := fun N => ((k.factorial : ℝ) / (h N : ℝ) ^ k) * ∑ S ∈ T N, GPYH1.singNat S
  have hlogN_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Filter.Tendsto.comp Real.tendsto_log_atTop tendsto_natCast_atTop_atTop
  have hh_top : Tendsto h atTop atTop :=
    Filter.Tendsto.comp tendsto_nat_floor_atTop (hlogN_top.const_mul_atTop hη0)
  have hMsing_tend : Tendsto M_sing atTop (nhds 1) :=
    (GPYH1.tendsto_powersetCard_singular_mean hk).comp hh_top
  obtain ⟨E_B, hEB_tend, hEB_ev⟩ := GPYH1.TS_uniform_asymp hη0 hη1 hr0 hk hl
  -- Sieve interval error sequence `E_A N → 0`
  let s_gap : ℝ := 1 - (5 / 2 : ℝ) * r
  have hs_gap_pos : 0 < s_gap := by dsimp [s_gap]; linarith
  let E_A : ℕ → ℝ := fun N =>
    (2 * (k ^ (k ^ 4) : ℝ) * r ^ k / c_kl) * ((Real.log (N : ℝ)) ^ (k : ℝ) / (N : ℝ) ^ s_gap)
  have hEA_tend : Tendsto E_A atTop (nhds 0) := by
    simpa [E_A] using (OAI.LargePrimeGaps.qck (k : ℝ) hs_gap_pos).const_mul _
  let err : ℕ → ℝ := fun N => E_A N + E_B N / c_kl
  have herr_tend : Tendsto err atTop (nhds 0) := by
    simpa [err, add_zero, zero_div] using hEA_tend.add (hEB_tend.div_const c_kl)
  have hR_top : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop hr0).comp tendsto_natCast_atTop_atTop
  have hbound_ev : ∀ᶠ N : ℕ in atTop,
      |(∑ S ∈ T N, ∑ n ∈ Finset.Ioc N (2 * N), w N n S) / C N - M_sing N| ≤ err N := by
    filter_upwards [hEB_ev, hh_top.eventually_ge_atTop k, hR_top.eventually_ge_atTop 2,
      eventually_ge_atTop 2] with N hEB_N hhk hR2 hN2
    have hh1 : 1 ≤ h N := le_trans hk hhk
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hh0 : (0 : ℝ) < h N := by exact_mod_cast hh1
    have hL_eq : L N = r * Real.log (N : ℝ) := by
      dsimp [L, R]; rw [Real.log_rpow hN0]
    have hL0 : 0 < L N := Real.log_pos (by linarith)
    have hC_eq : C N = ((h N : ℝ) ^ k / (k.factorial : ℝ)) * ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) := by
      dsimp [C, L, c_kl]; ring
    have hC_pos : 0 < C N := by rw [hC_eq]; positivity
    have hMsing_div : M_sing N =
        (∑ S ∈ T N, (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)) / C N := by
      rw [hC_eq]
      have : (∑ S ∈ T N, (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)) =
          ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * ∑ S ∈ T N, GPYH1.singNat S := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      rw [this]
      dsimp [M_sing]
      have hhk_ne : (h N : ℝ) ^ k ≠ 0 := pow_ne_zero k hh0.ne'
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      have hN_ne : (N : ℝ) * (L N) ^ (k + 2 * l) * c_kl ≠ 0 := by positivity
      field_simp
    have hcard_T : ((T N).card : ℝ) ≤ (h N : ℝ) ^ k / (k.factorial : ℝ) := by
      dsimp [T]
      rw [Finset.card_powersetCard, Nat.card_Icc, show h N + 1 - 1 = h N by omega]
      rw [le_div_iff₀ (by positivity)]
      have hnat : (h N).choose k * k.factorial ≤ (h N) ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (h N) k
      exact_mod_cast hnat
    have hS_err : ∀ S ∈ T N,
        |(∑ n ∈ Finset.Ioc N (2 * N), w N n S) -
          (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)| ≤
          ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N := by
      intro S hS
      have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have h1 := GPYH1.sum_w_approx_TS hk hS_card N hR2 (k + l)
      have h2 := hEB_N S hS
      have h2_scaled : |(N : ℝ) * GPYH1.TS S (R N) (k + l) -
          (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)| ≤
          (N : ℝ) * (L N) ^ (k + 2 * l) * E_B N := by
        have hid : (N : ℝ) * GPYH1.TS S (R N) (k + l) -
            (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S) =
            ((N : ℝ) * (L N) ^ (k + 2 * l)) *
              (GPYH1.TS S (R N) (k + l) / (L N) ^ (k + 2 * l) - c_kl * GPYH1.singNat S) := by
          have hLk_ne : (L N) ^ (k + 2 * l) ≠ 0 := pow_ne_zero _ hL0.ne'
          field_simp
        rw [hid, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hEA_id : 2 * (k ^ (k ^ 4) : ℝ) * (R N) ^ (5 / 2 : ℝ) * (Real.log (R N)) ^ (2 * (k + l)) =
          ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * E_A N := by
        dsimp [E_A, L]
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
        have hR_pow : (R N) ^ (5 / 2 : ℝ) = (N : ℝ) * ((N : ℝ) ^ s_gap)⁻¹ := by
          dsimp [R, s_gap]
          rw [← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le, ← Real.rpow_one_add' hN0.le (by linarith)]
          congr 1; ring
        have hL_pow1 : (Real.log (R N)) ^ (2 * (k + l)) =
            (Real.log (R N)) ^ (k + 2 * l) * (r ^ k * (Real.log (N : ℝ)) ^ (k : ℝ)) := by
          have hexp : 2 * (k + l) = (k + 2 * l) + k := by omega
          rw [hexp, pow_add, show Real.log (R N) = L N by rfl]
          congr 1
          rw [hL_eq, mul_pow, Real.rpow_natCast]
        rw [hR_pow, hL_pow1]
        have hc_ne : c_kl ≠ 0 := hc_kl_pos.ne'
        field_simp
      calc |(∑ n ∈ Finset.Ioc N (2 * N), w N n S) -
            (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)|
          ≤ |(∑ n ∈ Finset.Ioc N (2 * N), w N n S) - (N : ℝ) * GPYH1.TS S (R N) (k + l)| +
              |(N : ℝ) * GPYH1.TS S (R N) (k + l) -
                (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)| :=
            abs_sub_le _ _ _
        _ ≤ 2 * (k ^ (k ^ 4) : ℝ) * (R N) ^ (5 / 2 : ℝ) * (Real.log (R N)) ^ (2 * (k + l)) +
              (N : ℝ) * (L N) ^ (k + 2 * l) * E_B N := add_le_add h1 h2_scaled
        _ = ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * E_A N +
              (N : ℝ) * (L N) ^ (k + 2 * l) * E_B N := by rw [hEA_id]
        _ = ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N := by
            dsimp [err]; have hc_ne : c_kl ≠ 0 := hc_kl_pos.ne'; field_simp
    have hT_ne : (T N).Nonempty := by
      refine ⟨Finset.Icc 1 k, Finset.mem_powersetCard.mpr ⟨Finset.Icc_subset_Icc_right hhk, ?_⟩⟩
      rw [Nat.card_Icc]; omega
    obtain ⟨S₀, hS₀⟩ := hT_ne
    have herr_prod_nn : 0 ≤ ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N :=
      (abs_nonneg _).trans (hS_err S₀ hS₀)
    rw [hMsing_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hC_pos, div_le_iff₀ hC_pos]
    calc |∑ S ∈ T N, ((∑ n ∈ Finset.Ioc N (2 * N), w N n S) -
            (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S))|
        ≤ ∑ S ∈ T N, |(∑ n ∈ Finset.Ioc N (2 * N), w N n S) -
            (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ T N, ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N := Finset.sum_le_sum hS_err
      _ = ((T N).card : ℝ) * (((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((h N : ℝ) ^ k / (k.factorial : ℝ)) * (((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N) :=
          mul_le_mul_of_nonneg_right hcard_T herr_prod_nn
      _ = err N * C N := by rw [hC_eq]; ring
  have hlo_ev : ∀ᶠ N : ℕ in atTop, M_sing N - err N ≤ (∑ S ∈ T N, ∑ n ∈ Finset.Ioc N (2 * N), w N n S) / C N :=
    hbound_ev.mono fun N hN => by linarith [(abs_le.mp hN).1]
  have hhi_ev : ∀ᶠ N : ℕ in atTop, (∑ S ∈ T N, ∑ n ∈ Finset.Ioc N (2 * N), w N n S) / C N ≤ M_sing N + err N :=
    hbound_ev.mono fun N hN => by linarith [(abs_le.mp hN).2]
  have hlo_tend : Tendsto (fun N => M_sing N - err N) atTop (nhds 1) := by
    simpa using hMsing_tend.sub herr_tend
  have hhi_tend : Tendsto (fun N => M_sing N + err N) atTop (nhds 1) := by
    simpa using hMsing_tend.add herr_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend hlo_ev hhi_ev
