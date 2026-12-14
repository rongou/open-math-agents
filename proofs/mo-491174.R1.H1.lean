import OMAReductions.R_mo_491174_R1

-- Credit: @longvvy

/-!
Joint distribution of factorial valuations by periodic approximation.

For a coordinate vector e we test the difference between the frequencies
of v and v + e. A quadratic penalty forces an almost optimal periodic
test to agree in mean square with its translate by a prime power h.
On the other hand, as the next multiple of h runs through two prescribed
residue classes, its valuation changes by one. The other coordinates
can be held fixed by the Chinese remainder theorem. This forces the
optimal score to vanish.
-/

namespace FactorialResidues

open Finset Filter
open scoped Topology
noncomputable section

/-- Work along an arbitrary ultrafilter tending to infinity. -/
structure Sample where
  u : Ultrafilter ℕ
  top : (u : Filter ℕ) ≤ atTop

def avg (f : ℕ → ℝ) (N : ℕ) := (∑ n ∈ range N, f n) / (N : ℝ)

def HasMean (U : Sample) (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (avg f) U.u (𝓝 x)

variable {U : Sample} {f g : ℕ → ℝ} {x y : ℝ}

lemma HasMean.le (a : HasMean U f x) (b : HasMean U g y) (h : ∀ n, f n ≤ g n) :
    x ≤ y := by
  apply le_of_tendsto_of_tendsto' a b
  intro N
  exact div_le_div_of_nonneg_right (sum_le_sum fun n _ => h n) (by positivity)

lemma HasMean.const (U : Sample) (c : ℝ) : HasMean U (fun _ => c) c := by
  apply (tendsto_const_nhds (x := c)).congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono U.top] with N hN
  simp only [avg, sum_const, card_range, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp

lemma HasMean.add (a : HasMean U f x) (b : HasMean U g y) :
    HasMean U (fun n => f n + g n) (x + y) := by
  unfold HasMean at *
  exact (a.add b).congr fun N => by simp [avg, sum_add_distrib, add_div]

lemma HasMean.sub (a : HasMean U f x) (b : HasMean U g y) :
    HasMean U (fun n => f n - g n) (x - y) := by
  unfold HasMean at *
  exact (a.sub b).congr fun N => by simp [avg, sum_sub_distrib, sub_div]

lemma HasMean.scale (a : HasMean U f x) (c : ℝ) :
    HasMean U (fun n => c * f n) (c * x) := by
  unfold HasMean at *
  exact (a.const_mul c).congr fun N => by simp [avg, ← mul_sum, mul_div_assoc]

lemma HasMean.sum {ι : Type} (s : Finset ι) {F : ι → ℕ → ℝ} {X : ι → ℝ}
    (h : ∀ i ∈ s, HasMean U (F i) (X i)) :
    HasMean U (fun n => ∑ i ∈ s, F i n) (∑ i ∈ s, X i) := by
  unfold HasMean at *
  apply (tendsto_finsetSum s h).congr
  intro N
  simp only [avg, ← sum_div]
  rw [sum_comm]

lemma mean_exists (U : Sample) {C : ℝ} (h : ∀ n, |f n| ≤ C) :
    ∃ x, HasMean U f x := by
  have hm : Set.Icc (-C) C ∈ Ultrafilter.map (avg f) U.u := by
    rw [← Ultrafilter.mem_coe, Ultrafilter.coe_map, Filter.mem_map]
    change ∀ᶠ N in (U.u : Filter ℕ), avg f N ∈ Set.Icc (-C) C
    filter_upwards [(eventually_gt_atTop 0).filter_mono U.top] with N hN
    rw [Set.mem_Icc, ← abs_le, avg, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),
      div_le_iff₀ (by positivity : (0 : ℝ) < N)]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans
      (by simp [mul_comm]))
  obtain ⟨x, _, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc _ hm
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

lemma HasMean.shift (a : HasMean U f x) {C : ℝ} (h : ∀ n, |f n| ≤ C) (k : ℕ) :
    HasMean U (fun n => f (n + k)) x := by
  have lim : Tendsto (fun N : ℕ => (2 * k * C) / (N : ℝ)) U.u (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left U.top
  have hh : Tendsto (fun N => avg (fun n => f (n + k)) N - avg f N) U.u (𝓝 0) := by
    apply squeeze_zero_norm _ lim
    intro N
    have hb (j : ℕ) : |∑ i ∈ range k, f (j+i)| ≤ k * C :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h (j+i))).trans (by simp))
    have he := (sum_range_add f N k).symm.trans
      ((congrArg (fun m => ∑ i ∈ range m, f i) (Nat.add_comm N k)).trans
        (sum_range_add f k N))
    simp only [avg, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp_rw [show ∀ n, n + k = k + n from fun n => Nat.add_comm _ _]
    have h0 := hb 0
    simp only [zero_add] at h0
    rw [show (∑ i ∈ range N, f (k+i)) - ∑ i ∈ range N, f i =
        (∑ i ∈ range k, f (N+i)) - ∑ i ∈ range k, f i by linarith only [he]]
    exact (abs_sub _ _).trans (by linarith [hb N])
  unfold HasMean at *
  simpa using hh.add a

lemma range_one (F : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, F (n+1) = ∑ n ∈ Icc 1 N, F n := by
  rw [← Nat.Ico_zero_eq_range, sum_Ico_add']
  have he : Ico (0+1) (N+1) = Icc 1 N := by ext; simp
  rw [he]

def hit (d n : ℕ) : ℝ := if d ∣ n + 1 then 1 else 0

lemma hit_mean (U : Sample) {d : ℕ} (hd : 0 < d) :
    ∃ b, HasMean U (hit d) b ∧ b ≤ 1 / (d : ℝ) := by
  obtain ⟨b, hb⟩ := mean_exists (f := hit d) (C := 1) U
    (fun n => by unfold hit; split <;> norm_num)
  refine ⟨b,hb,le_of_tendsto_of_tendsto' hb tendsto_const_nhds ?_⟩
  intro N
  have he : Icc 1 N = Ioc 0 N := rfl
  unfold avg hit
  rw [range_one (fun n => if d ∣ n then (1:ℝ) else 0), he, sum_boole,
    Nat.Ioc_filter_dvd_card_eq_div]
  by_cases hn : N = 0
  · subst N; simp
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.div_mul_le_self N d

/-- Valuations below the cutoff are determined by a residue class. -/
lemma val_congr {p B x y : ℕ} (hp : p.Prime) (h : x ≡ y [MOD p^B])
    (hy : ¬p^B ∣ y) : x.factorization p = y.factorization p := by
  have hx := mt (h.dvd_iff (dvd_refl _)).mp hy
  have xn : x ≠ 0 := fun e => hx (e.symm ▸ dvd_zero _)
  have yn : y ≠ 0 := fun e => hy (e.symm ▸ dvd_zero _)
  have bx := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization xn).mpr hx)
  have by' := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization yn).mpr hy)
  apply le_antisymm
  · rw [← hp.pow_dvd_iff_le_factorization yn, ← h.dvd_iff (pow_dvd_pow p bx.le),
      hp.pow_dvd_iff_le_factorization xn]
  · rw [← hp.pow_dvd_iff_le_factorization xn, h.dvd_iff (pow_dvd_pow p by'.le),
      hp.pow_dvd_iff_le_factorization yn]

def cut (p B h n : ℕ) := ∑ i ∈ range h, ((n+1+i+1) % (p^B)).factorization p

lemma cut_period (p B h n t : ℕ) (ht : p^B ∣ t) :
    cut p B h (n+t) = cut p B h n := by
  apply sum_congr rfl
  intro i _
  rw [show n+t+1+i+1 = n+1+i+1+t by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd ht,
    add_zero, Nat.mod_mod]

lemma pick_digit {d m : ℕ} (hm : 0 < m) (hd : d ≡ 1 [MOD m]) (a b : ℕ) :
    ∃ j ∈ range m, a+j*d ≡ b [MOD m] := by
  let z := b + m - a % m
  refine ⟨z % m, mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  have e : a % m + z = b + m := Nat.add_sub_of_le (by have := Nat.mod_lt a hm; omega)
  have h := (Nat.mod_modEq z m).mul hd
  rw [mul_one] at h
  apply (h.add_left a).trans
  apply ((Nat.mod_modEq a m).symm.add_right z).trans
  rw [e]
  exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)).symm

/-- Exactly one entry in the window is a multiple of h. Moving the window
by multiples of h preserves all the lower valuations. -/
lemma cut_pair {p k d B : ℕ} (hp : p.Prime) (hd : d ≡ 1 [MOD p^2])
    (hB : k + 2 ≤ B) (n : ℕ) :
    ∃ a ∈ range (p^2), ∃ b ∈ range (p^2),
      cut p B (p^k) (n+b*(p^k*d)) = cut p B (p^k) (n+a*(p^k*d)) + 1 := by
  let h := p^k
  have hh : 0 < h := pow_pos hp.pos _
  let r := h - (n+1) % h - 1
  have hr : r < h := by unfold r; omega
  let w := (n+1)/h + 1
  have hw : n+1+r+1 = h*w := by
    unfold w r
    rw [mul_add, mul_one]
    have := Nat.mod_add_div (n+1) h
    have := Nat.mod_lt (n+1) hh
    omega
  have he (i j : ℕ) : n+j*(h*d)+1+i+1 = n+1+i+1+h*(j*d) := by ring
  have hm : 0 < p^2 := pow_pos hp.pos _
  obtain ⟨a,ha,ea⟩ := pick_digit hm hd w 1
  obtain ⟨b,hb,eb⟩ := pick_digit hm hd w p
  refine ⟨a,ha,b,hb,?_⟩
  let F (j i : ℕ) := ((n+j*(h*d)+1+i+1) % (p^B)).factorization p
  have top (j z : ℕ) (e : w+j*d ≡ p^z [MOD p^2]) (hz : z < 2) :
      F j r = k+z := by
    unfold F
    rw [he, hw, ← mul_add]
    have H : h*(w+j*d) ≡ p^(k+z) [MOD p^(k+2)] := by
      rw [pow_add, pow_add]
      exact Nat.ModEq.mul_left' h e
    rw [val_congr hp (((Nat.mod_modEq _ (p^B)).of_dvd (pow_dvd_pow p hB)).trans H)
      (by rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt]; omega), Nat.factorization_pow_self hp]
  have off (j i : ℕ) (hi : i < h) (hne : i ≠ r) :
      F j i = (n+1+i+1).factorization p := by
    have nd : ¬h ∣ n+1+i+1 := by
      intro hi'
      have hr' : h ∣ n+1+r+1 := hw.symm ▸ dvd_mul_right _ _
      have H : n+1+i+1 ≡ n+1+r+1 [MOD h] :=
        hi'.modEq_zero_nat.trans hr'.zero_modEq_nat
      have H' := (H.add_right_cancel' 1).add_left_cancel' (n+1)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hr] at H'
      exact hne H'
    unfold F
    rw [he]
    apply val_congr (B := k) hp _ nd
    apply ((Nat.mod_modEq _ (p^B)).of_dvd (pow_dvd_pow p (by omega : k ≤ B))).trans
    exact (Nat.left_modEq_add_iff.mpr (dvd_mul_right _ _)).symm
  change ∑ i ∈ range h, F b i = (∑ i ∈ range h, F a i) + 1
  have e : ∀ i ∈ range h, F b i = F a i + if r = i then 1 else 0 := by
    intro i hi
    by_cases hir : i = r
    · subst i
      rw [top b 1 (by simpa using eb) (by decide), top a 0 (by simpa using ea) (by decide)]
      simp
    · rw [off b i (mem_range.mp hi) hir, off a i (mem_range.mp hi) hir, if_neg (Ne.symm hir), add_zero]
  rw [sum_congr rfl e, sum_add_distrib]
  simp [hr]

section Arithmetic

variable {s : Finset ℕ} {q : ℕ}

abbrev Vec (s : Finset ℕ) (q : ℕ) := s → ZMod q

def vals (s : Finset ℕ) (q n : ℕ) : Vec s q :=
  fun p => ((n+1).factorial.factorization p : ℕ)

def inc (s : Finset ℕ) (q B h n : ℕ) : Vec s q := fun p => (cut p B h n : ℕ)

def err (s : Finset ℕ) (B h n : ℕ) : ℝ :=
  ∑ r : s, ∑ i ∈ range h, hit (r.val^B) (n+(i+1))

lemma inc_correct (hs : ∀ p ∈ s, Nat.Prime p) (q B h n : ℕ) :
    0 ≤ err s B h n ∧
    (vals s q (n+h) = vals s q n + inc s q B h n ∨ 1 ≤ err s B h n) := by
  have hn (r : s) (i : ℕ) : 0 ≤ hit (r.val^B) (n+(i+1)) := by
    unfold hit; split <;> norm_num
  have hr (r : s) : 0 ≤ ∑ i ∈ range h, hit (r.val^B) (n+(i+1)) :=
    sum_nonneg fun i _ => hn r i
  refine ⟨sum_nonneg fun r _ => hr r, ?_⟩
  by_cases H : ∃ r : s, ∃ i ∈ range h, r.val^B ∣ n+1+i+1
  · right
    obtain ⟨r,i,hi,hri⟩ := H
    have hw : hit (r.val^B) (n+(i+1)) = 1 := by
      unfold hit
      rw [show n+(i+1)+1 = n+1+i+1 by omega, if_pos hri]
    rw [← hw]
    exact (single_le_sum (fun j _ => hn r j) hi).trans
      (single_le_sum (fun t _ => hr t) (mem_univ r))
  left
  push Not at H
  funext r
  have e : (n+h+1).factorial.factorization r.val =
      (n+1).factorial.factorization r.val + cut r.val B h n := by
    unfold cut
    rw [sum_congr rfl (g := fun i => (n+1+i+1).factorization r.val)
      (fun i hi => val_congr (hs _ r.property) (Nat.mod_modEq _ _) (H r i hi))]
    clear H hr
    induction h with
    | zero => simp
    | succ h ih =>
      rw [sum_range_succ, ← add_assoc ((n+1).factorial.factorization r.val), ← ih, ← add_assoc n h 1,
        Nat.factorial_succ (n+h+1), Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
      rw [show n+1+h+1 = n+h+1+1 by omega]
      exact add_comm _ _
  simp only [vals, inc, Pi.add_apply, e, Nat.cast_add]

lemma err_small (U : Sample) (hs : ∀ p ∈ s, Nat.Prime p) (h K : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B ≥ K, ∃ y, HasMean U (err s B h) y ∧ y < δ := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((s.card : ℝ) * h / δ)
  let B := K + b
  have hp (r : s) : Nat.Prime r.val := hs _ r.property
  choose z hz hz' using fun r : s => hit_mean U (pow_pos (hp r).pos B)
  refine ⟨B, by unfold B; omega, ∑ r : s, ∑ _i ∈ range h, z r, ?_, ?_⟩
  · unfold err
    apply HasMean.sum
    intro r _
    apply HasMean.sum
    intro i _
    exact (hz r).shift (C := 1) (fun n => by unfold hit; split <;> norm_num) (i+1)
  calc
    _ ≤ ∑ _r : s, ∑ _i ∈ range h, (1 : ℝ) / (2^B) := by
      refine sum_le_sum fun r _ => sum_le_sum fun _ _ => (hz' r).trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.pow_le_pow_left (hp r).two_le B
    _ = (s.card : ℝ) * h / 2^B := by simp; ring
    _ < δ := by
      rw [div_lt_iff₀ (by positivity), mul_comm δ, ← div_lt_iff₀ hδ]
      exact hb.trans_le (by exact_mod_cast
        (show b ≤ 2 ^ B from (Nat.le_add_left b K).trans Nat.lt_two_pow_self.le))

lemma inc_period (hs : ∀ p ∈ s, Nat.Prime p) (q B h : ℕ) :
    ∃ l > 0, Function.Periodic (inc s q B h) l := by
  refine ⟨∏ r ∈ s, r^B, prod_pos (fun r hr => pow_pos (hs r hr).pos _), ?_⟩
  intro n
  funext r
  unfold inc
  rw [cut_period _ _ _ _ _ (dvd_prod_of_mem (fun r : ℕ => r^B) r.property)]

def unitVec (q : ℕ) (p : s) : Vec s q := Pi.single p 1

/-- Preserve the test's period and all truncations away from p. -/
lemma inc_pair (hs : ∀ p ∈ s, Nat.Prime p) (q : ℕ) (p : s)
    {m : ℕ} (hm : 0 < m) (B : ℕ) (hB : m.factorization p.val + 2 ≤ B) :
    let h := p.val ^ m.factorization p.val
    ∃ t, m ∣ t ∧ ∀ n, ∃ a ∈ range (p.val^2), ∃ b ∈ range (p.val^2),
      inc s q B h (n+b*t) = inc s q B h (n+a*t) + unitVec q p := by
  let h := p.val ^ m.factorization p.val
  let L := ∏ r ∈ s.erase p.val, r^B
  have hp := hs p.val p.property
  have co : Nat.Coprime p.val L := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    exact ((Nat.coprime_primes hp (hs r hr)).mpr (Ne.symm hne)).pow_right B
  obtain ⟨d,hd,hd'⟩ := Nat.chineseRemainder
    (((Nat.coprime_ordCompl hp hm.ne').mul_right co).pow_left 2) 1 0
  obtain ⟨c,hc⟩ := Nat.modEq_zero_iff_dvd.mp hd'
  refine ⟨h*d, ?_, ?_⟩
  · refine ⟨L*c, ?_⟩
    rw [hc, mul_assoc _ L c, ← mul_assoc h]
    exact congrArg (· * (L*c)) (Nat.ordProj_mul_ordCompl_eq_self m p.val)
  intro n
  obtain ⟨a,ha,b,hb,e⟩ := cut_pair hp hd hB n
  refine ⟨a,ha,b,hb,?_⟩
  funext r
  by_cases hr : r = p
  · subst r
    simp only [inc, Pi.add_apply, unitVec, Pi.single_eq_same, e, Nat.cast_add, Nat.cast_one, h]
  have hdL : L ∣ d := hc.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hrd : r.val^B ∣ d :=
    (dvd_prod_of_mem (fun r : ℕ => r^B)
      (mem_erase.mpr ⟨fun eq => hr (Subtype.ext eq), r.property⟩)).trans hdL
  have E (j : ℕ) : cut r.val B h (n+j*(h*d)) = cut r.val B h n :=
    cut_period _ _ _ _ _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hrd _) _)
  simp only [inc, Pi.add_apply, unitVec, Pi.single_eq_of_ne hr, add_zero]
  rw [E b, E a]

end Arithmetic

section Comparison

variable {G : Type} [AddCommGroup G] [Fintype G]

def Test (g : ℕ → G → ℝ) : Prop :=
  (∀ n v, |g n v| ≤ 1) ∧ ∃ m > 0, Function.Periodic g m

def score (V : ℕ → G) (e : G) (g : ℕ → G → ℝ) (n : ℕ) : ℝ :=
  g n (V n) - g n (V n + e) - ∑ v, (g n v)^2

def scores (U : Sample) (V : ℕ → G) (e : G) : Set ℝ :=
  {x | ∃ g, Test g ∧ HasMean U (score V e g) x}

def move (g : ℕ → G → ℝ) (C : ℕ → G) (h n : ℕ) (v : G) :=
  g (n+h) (v + C n)

def mid (g : ℕ → G → ℝ) (C : ℕ → G) (h n : ℕ) (v : G) :=
  (g n v + move g C h n v) / 2

def defect (g : ℕ → G → ℝ) (C : ℕ → G) (h n : ℕ) :=
  ∑ v, (g n v - move g C h n v)^2

variable {V C : ℕ → G} {e : G} {g : ℕ → G → ℝ} {h : ℕ}

lemma period_dvd {α : Type} {F : ℕ → α} {m t : ℕ}
    (hf : Function.Periodic F m) (ht : m ∣ t) (n : ℕ) : F (n+t) = F n := by
  obtain ⟨a,rfl⟩ := ht
  simpa [mul_comm] using hf.nat_mul a n

omit [Fintype G] in
lemma test_mid (hg : Test g) (hc : ∃ l > 0, Function.Periodic C l) (h : ℕ) :
    Test (mid g C h) := by
  obtain ⟨m,hm,hg'⟩ := hg.2
  obtain ⟨l,hl,hc'⟩ := hc
  constructor
  · intro n v
    unfold mid move
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (abs_add_le _ _).trans (by linarith [hg.1 n v, hg.1 (n+h) (v+C n)])
  refine ⟨m*l, by positivity, ?_⟩
  intro n
  funext v
  unfold mid move
  rw [period_dvd hg' (dvd_mul_right m l), period_dvd hc' (dvd_mul_left l m),
    add_right_comm n (m*l) h, period_dvd hg' (dvd_mul_right m l)]

lemma score_bd (V : ℕ → G) (e : G) (hg : Test g) (n : ℕ) :
    |score V e g n| ≤ 2 + Fintype.card G := by
  unfold score
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (abs_sub _ _).trans (by linarith [hg.1 n (V n), hg.1 n (V n + e)])
  · apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _v : G, (1:ℝ) := sum_le_sum fun v _ => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg.1 n v)
      _ = _ := by simp

lemma defect_bd (C : ℕ → G) (h : ℕ) (hg : Test g) (n : ℕ) :
    |defect g C h n| ≤ Fintype.card G * 4 := by
  unfold defect move
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _v : G, (2:ℝ)^2 := sum_le_sum fun v _ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [hg.1 n v, hg.1 (n+h) (v+C n)])) _
    _ = _ := by simp; ring

/-- The gain from taking a midpoint is a quarter of the squared discrepancy. -/
lemma gain (hg : Test g) {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hc : V (n+h) = V n + C n ∨ 1 ≤ b) (e : G) :
    defect g C h n ≤ 4 * score V e (mid g C h) n - 2 * score V e g n -
      2 * score V e g (n+h) + 8*b := by
  have sq : (∑ v, (move g C h n v)^2) = ∑ v, (g (n+h) v)^2 :=
    Fintype.sum_equiv (Equiv.addRight (C n)) _ _ fun _ => rfl
  have par : defect g C h n = 2 * (∑ v, (g n v)^2) + 2 * (∑ v, (g (n+h) v)^2) -
      4 * ∑ v, (mid g C h n v)^2 := by
    rw [← sq, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    unfold mid
    ring
  have lin : move g C h n (V n) - move g C h n (V n + e) + 4*b ≥
      g (n+h) (V (n+h)) - g (n+h) (V (n+h)+e) := by
    unfold move
    rcases hc with hc|hc
    · rw [hc, add_right_comm (V n) e]; linarith
    · linarith [(abs_le.mp (hg.1 (n+h) (V n+C n))).1,
        (abs_le.mp (hg.1 (n+h) (V n+e+C n))).2,
        (abs_le.mp (hg.1 (n+h) (V (n+h)))).2,
        (abs_le.mp (hg.1 (n+h) (V (n+h)+e))).1]
  unfold score
  rw [par]
  simp only [mid] at *
  linarith only [lin]

lemma small_defect (hg : Test g) (hx : HasMean U (score V e g) x)
    (hc : ∃ l > 0, Function.Periodic C l) {b : ℕ → ℝ} (hb : HasMean U b y)
    (he : ∀ n, 0 ≤ b n ∧ (V (n+h) = V n + C n ∨ 1 ≤ b n)) :
    ∃ d, HasMean U (defect g C h) d ∧ d ≤ 4 * (sSup (scores U V e) - x) + 8*y := by
  obtain ⟨d,hd⟩ := mean_exists U (defect_bd C h hg)
  have hm := test_mid hg hc h
  obtain ⟨z,hz⟩ := mean_exists U (score_bd V e hm)
  have hu : BddAbove (scores U V e) := by
    refine ⟨2 + Fintype.card G, ?_⟩
    rintro w ⟨f,hf,hw⟩
    exact hw.le (HasMean.const U _) fun n => (le_abs_self _).trans (score_bd V e hf n)
  have hmax := le_csSup hu (show z ∈ scores U V e from ⟨_,hm,hz⟩)
  have H := hd.le ((((hz.scale 4).sub (hx.scale 2)).sub
    ((hx.shift (score_bd V e hg) h).scale 2)).add (hb.scale 8))
      (fun n => gain hg (he n).1 (he n).2 e)
  exact ⟨d,hd,by linarith⟩

/-- In each family of J translates, two increments differ by e.
The corresponding moved tests evaluate at the very same argument. -/
lemma compare_pair (V : ℕ → G) {J t m : ℕ} (hg : Function.Periodic g m)
    (ht : m ∣ t) (hp : ∀ n, ∃ a ∈ range J, ∃ b ∈ range J,
      C (n+b*t) = C (n+a*t) + e) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    c * score V e g n ≤ c^2 + 2 * ∑ j ∈ range J, defect g C h (n+j*t) := by
  have H (j : ℕ) (hj : j ∈ range J) (v : G) :
      (g n v - g (n+h) (v+C (n+j*t)))^2 ≤ ∑ i ∈ range J, defect g C h (n+i*t) := by
    have hd : ∀ i, 0 ≤ defect g C h (n+i*t) := fun i =>
      sum_nonneg fun _ _ => sq_nonneg _
    apply le_trans _ (single_le_sum (fun i _ => hd i) hj)
    have hm : m ∣ j*t := dvd_mul_of_dvd_right ht _
    have h1 : (g (n+j*t) v - move g C h (n+j*t) v)^2 ≤ defect g C h (n+j*t) :=
      single_le_sum (f := fun w => (g (n+j*t) w - move g C h (n+j*t) w)^2)
        (fun _ _ => sq_nonneg _) (mem_univ v)
    unfold move at h1
    rw [period_dvd hg hm, add_right_comm n (j*t) h, period_dvd hg hm] at h1
    exact h1
  obtain ⟨a,ha,b,hb,he⟩ := hp n
  have h1 := H b hb (V n)
  have h2 := H a ha (V n+e)
  rw [he, ← add_assoc, add_right_comm (V n) (C (n+a*t)) e] at h1
  let z := g (n+h) (V n+e+C (n+a*t))
  have hp' : 0 ≤ ∑ v, (g n v)^2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold score
  linarith only [h1, h2, sq_nonneg (g n (V n) - z - c/2),
    sq_nonneg (g n (V n+e) - z + c/2), sq_nonneg c, mul_nonneg hc hp']

lemma compare_mean {d : ℝ} {J t m : ℕ} (hg : Test g) (hg' : Function.Periodic g m)
    (ht : m ∣ t) (hp : ∀ n, ∃ a ∈ range J, ∃ b ∈ range J,
      C (n+b*t) = C (n+a*t) + e)
    (hx : HasMean U (score V e g) x) (hd : HasMean U (defect g C h) d)
    {c : ℝ} (hc : 0 ≤ c) : c*x ≤ c^2 + 2 * (J*d) := by
  have hsum : HasMean U (fun n => ∑ j ∈ range J, defect g C h (n+j*t))
      (∑ _j ∈ range J, d) :=
    HasMean.sum _ (fun j _ => hd.shift (defect_bd C h hg) (j*t))
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  exact (hx.scale c).le ((HasMean.const U (c^2)).add (hsum.scale 2))
    (compare_pair V hg' ht hp hc)

end Comparison

section Uniformity

variable {s : Finset ℕ} {q : ℕ} [NeZero q]

theorem score_nonpos (hs : ∀ p ∈ s, Nat.Prime p) (p : s)
    (hx : x ∈ scores U (vals s q) (unitVec q p)) : x ≤ 0 := by
  let V := vals s q
  let e := unitVec q p
  let S := sSup (scores U V e)
  have hupper : BddAbove (scores U V e) := by
    refine ⟨2 + Fintype.card (Vec s q), ?_⟩
    rintro w ⟨f,hf,hw⟩
    exact hw.le (HasMean.const U _) fun n => (le_abs_self _).trans (score_bd V e hf n)
  have hxS : x ≤ S := le_csSup hupper hx
  by_contra! hpos
  have hS : 0 < S := hpos.trans_le hxS
  let J := p.val^2
  have hJ : (0:ℝ) < J := Nat.cast_pos.mpr (pow_pos (hs _ p.property).pos _)
  let δ := S^2 / (1000 * J)
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : max (S-δ) (S/2) < S := max_lt (by linarith) (by linarith)
  obtain ⟨z,⟨g,hg,hz⟩,hz'⟩ := exists_lt_of_lt_csSup (s := scores U V e) ⟨x,hx⟩ ha
  obtain ⟨m,hm,hper⟩ := hg.2
  let k := m.factorization p.val
  let h := p.val ^ k
  obtain ⟨B,hB,y,hy,hy'⟩ := err_small U hs h (k+2) hδ
  obtain ⟨t,ht,hpair⟩ := inc_pair hs q p hm B hB
  obtain ⟨d,hd,hd'⟩ := small_defect hg hz (inc_period hs q B h) hy (inc_correct hs q B h)
  have hh : S/4*z ≤ (S/4)^2 + 2*((J:ℝ)*d) :=
    compare_mean hg hper ht hpair hz hd (by positivity)
  change d ≤ 4 * (S - z) + 8*y at hd'
  have hdz : d < 12 * δ := by linarith [(max_lt_iff.mp hz').1]
  have hδeq : δ * (1000 * J) = S^2 := div_mul_cancel₀ _ (by positivity)
  linarith only [hh, hδeq, mul_lt_mul_of_pos_left hdz hJ,
    mul_lt_mul_of_pos_left (max_lt_iff.mp hz').2 hS, sq_nonneg S]

def freq (v : Vec s q) (n : ℕ) : ℝ :=
  if vals s q n = v then 1 else 0

lemma neighbor (hs : ∀ p ∈ s, Nat.Prime p) (p : s) (v : Vec s q)
    (hx : HasMean U (freq v) x) (hy : HasMean U (freq (v+unitVec q p)) y) :
    y = x := by
  let e := unitVec q p
  let t := (y-x)/2
  have bd {w : Vec s q} {z : ℝ} (hz : HasMean U (freq w) z) : 0 ≤ z ∧ z ≤ 1 := by
    constructor
    · exact (HasMean.const U 0).le hz fun n => by unfold freq; split <;> norm_num
    · exact hz.le (HasMean.const U 1) fun n => by unfold freq; split <;> norm_num
  have ht : |t| ≤ 1 := by
    unfold t
    rw [abs_le]
    constructor <;> linarith [(bd hx).1, (bd hx).2, (bd hy).1, (bd hy).2]
  let g : ℕ → Vec s q → ℝ := fun _ w => if w = v+e then t else 0
  have hg : Test g := by
    refine ⟨?_, 1, by decide, fun _ => rfl⟩
    intro n w
    unfold g
    split
    · exact ht
    · norm_num
  have eval : score (vals s q) e g =
      fun n => t * (freq (v+e) n - freq v n) - t^2 := by
    funext n
    have pen : ∑ w, (g n w)^2 = t^2 := by
      rw [sum_eq_single (v+e)]
      · simp [g]
      · intro w _ hne
        simp [g,hne]
      · simp
    unfold score
    rw [pen]
    simp [g, freq, mul_sub]
  have H : t*(y-x) - t^2 ∈ scores U (vals s q) e := by
    refine ⟨g,hg,?_⟩
    rw [eval]
    exact ((hy.sub hx).scale t).sub (HasMean.const U _)
  have hn := score_nonpos hs p H
  unfold t at hn
  exact sub_eq_zero.mp (by nlinarith [sq_nonneg (y-x)] : y-x = 0)

lemma invariant_all (F : Vec s q → ℝ)
    (h : ∀ v p, F (v + unitVec q p) = F v) (v w : Vec s q) : F w = F v := by
  have step (p : s) (a : ℕ) (u : Vec s q) : F (u + a • unitVec q p) = F u := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul, ← add_assoc, h, ih]
  let d := w - v
  have hs (T : Finset s) : F (v + ∑ p ∈ T, Pi.single p (d p)) = F v := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [sum_insert hp, ← add_assoc, add_right_comm v]
      have he : Pi.single p (d p) = (d p).val • unitVec q p := by
        unfold unitVec
        rw [← Pi.single_smul', nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [he, step, ih]
  have he : ∑ p, Pi.single p (d p) = d := by
    funext r
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single r d
  specialize hs univ
  rw [he, show v + d = w by unfold d; abel] at hs
  exact hs

lemma uniform (U : Sample) (hs : ∀ p ∈ s, Nat.Prime p) (v : Vec s q) :
    HasMean U (freq v) (1 / (q : ℝ)^s.card) := by
  choose F hF using fun w : Vec s q =>
    mean_exists U (f := freq w) (C := 1) (fun _ => by unfold freq; split <;> norm_num)
  have hn (u : Vec s q) (p : s) : F (u+unitVec q p) = F u :=
    neighbor hs p u (hF _) (hF _)
  have hall := HasMean.sum (univ : Finset (Vec s q)) (fun w _ => hF w)
  have hs1 : (fun n => ∑ w : Vec s q, freq w n) = fun _ => (1 : ℝ) := by
    funext n
    simp [freq]
  rw [hs1] at hall
  have htot : ∑ w, F w = 1 := tendsto_nhds_unique hall (HasMean.const U 1)
  have he : (∑ w, F w) = ∑ _w : Vec s q, F v :=
    sum_congr rfl fun w _ => invariant_all F hn v w
  rw [he] at htot
  simp only [sum_const, card_univ, Vec, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow] at htot
  have hv : F v = 1 / (q : ℝ)^s.card := by
    rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))), mul_comm]
    exact htot
  rw [← hv]
  exact hF v

end Uniformity

end
end FactorialResidues

open FactorialResidues Filter Finset

theorem OMA.solution : OMA.R_mo_491174_R1.H1 := by
  intro q hq s hs v
  let : NeZero q := ⟨by omega⟩
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  have h := uniform (q := q) ⟨u,hu⟩ hs v
  unfold HasMean at h
  apply h.congr
  intro N
  let f (j : ℕ) : ℝ := if (fun p : s => (j.factorial.factorization p : ZMod q)) = v then 1 else 0
  change (∑ n ∈ range N, f (n+1)) / (N:ℝ) = _
  rw [FactorialResidues.range_one]
  unfold f
  rw [sum_boole]
