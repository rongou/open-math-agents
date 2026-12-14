import OMAReductions.R_Erdos890_erdos_890_parts_b_R1

-- Reduction Erdos890.erdos_890.parts.b.R1.H1.R2 of step Erdos890.erdos_890.parts.b.R1.H1
-- Credit: @Eloitor

namespace OMA.R_Erdos890_erdos_890_parts_b_R1_H1_R2

open Finset Filter Real

/-
At scale N = t^(u*t), use binomial weights counting squarefree divisors
with primes in (t,t^D]. Compare the weighted count at fixed spacings
with the average over distances for pairs, and with N times the product
of the one-site averages over [1,N] for higher correlations.

The two inputs bound only the excess over these averages. The total
degree is (u+1)t, while deleting any one site leaves at most (u-1)t.

The independent contribution is at most one eventually, by a divisor
expansion with parameter t/log t. A block with enough extra factors can
leave t unused at each selected site. This gives at least 2^t choices
per site in that one block, beating even an exponential error allowance.
-/

/-- Excess in the weighted pair count at a fixed positive distance. -/
def H1 : Prop := ∀ h u D : ℕ, 1 ≤ h → ∀ᶠ t : ℕ in atTop,
    ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = u + 1 →
    let N := t^(u*t)
    let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
    let C := fun j : ℕ => ∑ m ∈ Icc 1 (N-j), (w m).choose (a*t) * (w (m+j)).choose (b*t)
    (C h : ℝ) - (↑(∑ j ∈ range N, C j) : ℝ) / N ≤ 2^t

/-- Excess for a fixed set of three or more shifts. Only complete blocks count. -/
def H2 : Prop := ∀ (S : Finset ℕ) (u D : ℕ), 3 ≤ S.card → ∀ᶠ t : ℕ in atTop,
    ∀ q : ℕ → ℕ, (∀ i ∈ S, 2 ≤ q i) → ∑ i ∈ S, q i = u + 1 →
    let N := t^(u*t)
    let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
    let μ := fun c : ℕ => (∑ m ∈ Icc 1 N, ((w m).choose (c*t) : ℝ)) / N
    (↑(∑ m ∈ Icc 1 (N-S.sup id), ∏ i ∈ S, (w (m+i)).choose (q i*t)) : ℝ) -
      N * (∏ i ∈ S, μ (q i)) ≤ 2^t

/-- A one-site binomial moment. Expand over sets of distinct primes.
After counting multiples, enlarge the Euler product to all positive
integers up to M, so the harmonic sum suffices. -/
lemma moment (t M N d : ℕ) (z : ℝ) (hz : 0 < z) :
    let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ M)).card
    (∑ m ∈ Icc 1 N, ((w m).choose d : ℝ)) * z^d ≤
      N * exp (z * (1 + log M)) := by
  let F := fun m : ℕ => m.primeFactors.filter (fun p => t < p ∧ p ≤ M)
  let P := Icc 1 M
  let hit := fun (m : ℕ) (s : Finset ℕ) => if (∏ p ∈ s, p) ∣ m then z^s.card else 0
  have row (m : ℕ) :
      ((F m).card.choose d : ℝ) * z^d ≤ ∑ s ∈ P.powerset, hit m s := by
    have sub : F m ⊆ P := by
      intro p hp
      obtain ⟨_,gt,le⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨by omega,le⟩
    calc
      _ = ∑ _s ∈ (F m).powersetCard d, z^d := by simp [card_powersetCard]
      _ = ∑ s ∈ (F m).powersetCard d, hit m s := by
        refine sum_congr rfl fun s hs => ?_
        obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
        have dvd := (prod_dvd_prod_of_subset s m.primeFactors (fun p => p)
          (hsub.trans (filter_subset ..))).trans (Nat.prod_primeFactors_dvd m)
        simp [hit,dvd,hcard]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun s hs => mem_powerset.mpr ((mem_powersetCard.mp hs).1.trans sub)
        · intro s _ _
          unfold hit
          split <;> positivity
  have col (s : Finset ℕ) (hs : s ∈ P.powerset) :
      (∑ m ∈ Icc 1 N, hit m s) ≤ N * ∏ p ∈ s, (z * (p : ℝ)⁻¹) := by
    let r := ∏ p ∈ s, p
    have hr : 0 < r := prod_pos fun p hp => (mem_Icc.mp (mem_powerset.mp hs hp)).1
    have count : (Icc 1 N).filter (fun m => r ∣ m) = (range N.succ).filter
        (fun m => m ≠ 0 ∧ r ∣ m) := by
      ext m
      simp only [mem_filter,mem_Icc,mem_range]
      omega
    change (∑ m ∈ Icc 1 N, if r ∣ m then z^s.card else 0) ≤ _
    rw [← sum_filter,count,sum_const, Nat.card_multiples', nsmul_eq_mul]
    have hdiv : ((N/r : ℕ) : ℝ) * r ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N r
    rw [prod_mul_distrib, prod_const, prod_inv_distrib, ← Nat.cast_prod]
    change _ ≤ (N : ℝ) * (z^s.card * (r:ℝ)⁻¹)
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (r:ℝ))]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have harmonic_bound : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 1 + log M := by
    simpa only [P,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log M
  dsimp only
  rw [sum_mul]
  apply le_trans (sum_le_sum (s := Icc 1 N) (fun m _ => row m))
  rw [sum_comm]
  apply le_trans (sum_le_sum col)
  rw [← mul_sum, ← prod_one_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∏ p ∈ P, exp (z * (p : ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · intro p _; positivity
      · intro p _; rw [add_comm]; exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harmonic_bound hz.le)

/-- With z = t/log t the cost of l Euler products is absorbed by the
extra degree t, since any fixed power of log t grows slower than t. -/
lemma ratio_bound (u D l : ℕ) :
    ∀ᶠ t : ℕ in atTop, 1 ≤ log t ∧
    ((t : ℝ)^(u*t)) * (exp ((t:ℝ)/log t * (1 + log (↑(t^D) : ℝ))))^l ≤
      ((t : ℝ)/log t)^((u+1)*t) := by
  let C := exp ((1+(D:ℝ))*l)
  have hc : 0 < C := exp_pos _
  have small := (Real.isLittleO_pow_log_id_atTop (n := u+1)).bound (inv_pos.mpr hc)
  have grows : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,grows.eventually_ge_atTop 1]
    with t ht hl
  have hp : 0 < log t := by linarith
  have he : C * (log t)^(u+1) ≤ t := by
    rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by positivity)] at ht
    exact (le_inv_mul_iff₀ hc).mp ht
  have he' : (t:ℝ)^u * C ≤ ((t:ℝ)/log t)^(u+1) := by
    rw [div_pow, le_div_iff₀ (by positivity), mul_assoc, pow_succ (t:ℝ)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hx : exp ((t:ℝ)/log t * (1 + log (↑(t^D) : ℝ))) ≤ exp (1+(D:ℝ))^t := by
    rw [Nat.cast_pow, Real.log_pow, ← Real.exp_nat_mul, Real.exp_le_exp]
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith
  refine ⟨hl, ?_⟩
  calc
    _ ≤ (t:ℝ)^(u*t) * (exp (1+(D:ℝ))^t)^l :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hx _) (by positivity)
    _ = ((t:ℝ)^u * C)^t := by
      unfold C
      rw [mul_comm (1+(D:ℝ)), Real.exp_nat_mul, mul_pow, pow_mul _ u,
        ← pow_mul _ t l, ← pow_mul _ l t, mul_comm t l]
    _ ≤ _ := by
      rw [pow_mul _ (u+1)]
      exact pow_le_pow_left₀ (by positivity) he' t

/-- The independent contribution is eventually at most one, uniformly
over all ways of distributing the total degree among the sites. -/
lemma independent (u D : ℕ) (S : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ q : ℕ → ℕ, ∑ i ∈ S, q i = u+1 →
    let N := t^(u*t)
    let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
    let μ := fun a : ℕ => (∑ m ∈ Icc 1 N, ((w m).choose (a*t) : ℝ)) / N
    (N : ℝ) * (∏ i ∈ S, μ (q i)) ≤ 1 := by
  filter_upwards [ratio_bound u D S.card, eventually_ge_atTop 1] with t ratio ht
  intro q hq
  let N := t^(u*t)
  let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
  let μ := fun a : ℕ => (∑ m ∈ Icc 1 N, ((w m).choose (a*t) : ℝ)) / N
  let z := (t:ℝ)/log t
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have hz : 0 < z := div_pos hp (lt_of_lt_of_le zero_lt_one ratio.1)
  have hn : 0 < (N:ℝ) := by unfold N; positivity
  have hμ (i : ℕ) (_hi : i ∈ S) :
      μ (q i) * z^(q i*t) ≤ exp (z * (1 + log (↑(t^D) : ℝ))) := by
    unfold μ
    rw [div_mul_eq_mul_div, div_le_iff₀ hn, mul_comm _ (N:ℝ)]
    exact moment t (t^D) N (q i*t) z hz
  have prod := prod_le_prod (fun i _ => by unfold μ; positivity) hμ
  rw [prod_mul_distrib, prod_const, Finset.prod_pow_eq_pow_sum, ← sum_mul, hq] at prod
  apply le_of_mul_le_mul_right _ (pow_pos hz ((u+1)*t))
  rw [one_mul, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left prod hn.le)
  unfold N
  rw [Nat.cast_pow]
  exact ratio.2

/-- Summing over distances injects the counted pairs into the full rectangle. -/
lemma sum_distances (N : ℕ) (f g : ℕ → ℕ) :
    (∑ j ∈ range N, ∑ m ∈ Icc 1 (N-j), f m * g (m+j)) ≤
      (∑ m ∈ Icc 1 N, f m) * ∑ m ∈ Icc 1 N, g m := by
  let A := (range N).sigma (fun j => Icc 1 (N-j))
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.2+x.1)
  have he : Function.Injective e := by
    rintro ⟨j,m⟩ ⟨j',m'⟩ h
    simp only [e,Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    rw [Nat.add_left_cancel h]
  have sub : A.image e ⊆ Icc 1 N ×ˢ Icc 1 N := by
    intro x hx
    obtain ⟨⟨j,m⟩,hm,rfl⟩ := mem_image.mp hx
    simp only [A,mem_sigma,mem_range,mem_Icc] at hm
    simp only [e,mem_product,mem_Icc]
    omega
  calc
    _ = ∑ x ∈ A.image e, f x.1 * g x.2 := by
      rw [sum_image he.injOn, sum_sigma']
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, f x.1 * g x.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [sum_product, sum_mul]; simp_rw [mul_sum]

/-- At these degrees the average weighted count per distance is at most one.
In particular, at most N / 2^t distances can carry weight at least 2^t. -/
lemma average_pairs (u D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ a b : ℕ, a+b = u+1 →
    let N := t^(u*t)
    let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
    let C := fun j : ℕ => ∑ m ∈ Icc 1 (N-j), (w m).choose (a*t) * (w (m+j)).choose (b*t)
    (∑ j ∈ range N, C j) ≤ N := by
  filter_upwards [independent u D {0,1}, eventually_ge_atTop 1] with t he ht
  intro a b eq
  let N := t^(u*t)
  let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
  let F := fun c m : ℕ => (w m).choose (c*t)
  let A := fun c : ℕ => ∑ m ∈ Icc 1 N, F c m
  have hn : 0 < (N:ℝ) := by unfold N; positivity
  have base : (N:ℝ) * ((A a / (N:ℝ)) * (A b / (N:ℝ))) ≤ 1 := by
    have he' := he (fun i => if i = 0 then a else b) (by simp [eq])
    simpa only [A,F,N,w,Nat.cast_sum,prod_insert (by simp : (0:ℕ) ∉ ({1} : Finset ℕ)),
      prod_singleton,if_true,if_neg (by decide : (1:ℕ) ≠ 0)] using he'
  rw [← mul_assoc, mul_div_cancel₀ _ hn.ne', ← mul_div_assoc, div_le_iff₀ hn, one_mul] at base
  exact (sum_distances N (F a) (F b)).trans (show A a * A b ≤ N by exact_mod_cast base)

lemma absorb {J t : ℕ} {E : ℝ} (ht : 1 ≤ t) (h : (J:ℝ) - E ≤ 2^t)
    (he : E ≤ 1) : J < (2^t)^2 := by
  have two : (2:ℝ) ≤ 2^t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  have hh : (J:ℝ) < ((2:ℝ)^t)^2 := by nlinarith
  exact_mod_cast hh

lemma pairs (h1 : H1) (h u D : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ t : ℕ in atTop, ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a+b = u+1 →
    let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
    (∑ m ∈ Icc 1 (t^(u*t)-h), (w m).choose (a*t) * (w (m+h)).choose (b*t)) < (2^t)^2 := by
  filter_upwards [h1 h u D hh, average_pairs u D, eventually_ge_atTop 1] with t hx he ht
  intro a b ha hb eq
  apply absorb ht (hx a b ha hb eq)
  rw [div_le_iff₀ (by positivity : 0 < (↑(t^(u*t)) : ℝ)),one_mul]
  exact_mod_cast he a b eq

lemma many_sites (h2 : H2) (S : Finset ℕ) (u D : ℕ) (hs : 3 ≤ S.card) :
    ∀ᶠ t : ℕ in atTop, ∀ q : ℕ → ℕ, (∀ i ∈ S, 2 ≤ q i) → ∑ i ∈ S, q i = u+1 →
    let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
    (∑ m ∈ Icc 1 (t^(u*t)-S.sup id), ∏ i ∈ S, (w (m+i)).choose (q i*t)) < (2^t)^S.card := by
  filter_upwards [h2 S u D hs, independent u D S, eventually_ge_atTop 1] with t hx he ht
  intro q hq eq
  exact (absorb ht (hx q hq eq) (he q eq)).trans_le
    (Nat.pow_le_pow_right (by positivity) (by omega))

lemma row_bound (s : Finset ℕ) (u t : ℕ) (ht : 2 ≤ t) (h : ∀ p ∈ s, t < p)
    (hprod : ∏ p ∈ s, p ≤ t^(u*t)) : s.card ≤ u*t := by
  have hp : t^s.card ≤ ∏ p ∈ s, p := by
    simpa using prod_le_prod (s := s) (f := fun _ => t) (g := fun p => p)
      (fun _ _ => Nat.zero_le _) (fun p hp => (h p hp).le)
  exact (pow_le_pow_iff_right₀ (by omega : 1 < t)).mp (hp.trans hprod)

-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_1030.lean#L372-L388 (via LTS Wiki)
lemma pow_two_le_central_binom (b : ℕ) : 2 ^ b ≤ Nat.choose (2 * b) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show 2 * (b+1) = 2*b+1+1 by omega, Nat.choose_succ_succ, pow_succ]
    have hs : Nat.choose (2*b+1) (b+1) = Nat.choose (2*b+1) b := by
      rw [show 2*b+1 = b+(b+1) by omega, Nat.choose_symm_add]
    have hm := Nat.choose_le_choose b (Nat.le_succ (2*b))
    rw [hs, ← mul_two]
    exact Nat.mul_le_mul_right _ (ih.trans hm)

lemma amplify {a t c : ℕ} (h : t ≤ a) (hc : a+t ≤ c) : 2^t ≤ c.choose a := by
  apply le_trans _ (Nat.choose_le_choose a hc)
  rw [Nat.choose_symm_add]
  exact (pow_two_le_central_binom t).trans (Nat.choose_le_choose t (by omega))

/-- Fill integer boxes up to their capacities, keeping at least two in each. -/
lemma trim (s : Finset ℕ) (c : ℕ → ℕ) (m : ℕ) (hc : ∀ i ∈ s, 2 ≤ c i)
    (lo : 2*s.card ≤ m) (hi : m ≤ ∑ i ∈ s, c i) :
    ∃ q : ℕ → ℕ, (∀ i ∈ s, 2 ≤ q i ∧ q i ≤ c i) ∧ ∑ i ∈ s, q i = m := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp at hi
    exact ⟨c, by simp [hi]⟩
  | @insert i s his ih =>
    rw [card_insert_of_notMem his] at lo
    rw [sum_insert his] at hi
    have ci := hc i (mem_insert_self ..)
    have cs : ∀ j ∈ s, 2 ≤ c j := fun j hj => hc j (mem_insert_of_mem hj)
    have hs : 2*s.card ≤ ∑ j ∈ s, c j := by
      simpa [mul_comm] using sum_le_sum cs
    let a := max 2 (m - ∑ j ∈ s, c j)
    obtain ⟨q,hq,eq⟩ := ih (m-a) cs (by unfold a; omega) (by unfold a; omega)
    refine ⟨fun j => if j = i then a else q j, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp only [if_true]
        unfold a
        omega
      · simpa [ne_of_mem_of_not_mem hj his] using hq j hj
    · rw [sum_insert his, if_pos rfl]
      have he : (∑ j ∈ s, if j = i then a else q j) = ∑ j ∈ s, q j := by
        exact sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj his)
      rw [he, eq]
      unfold a
      omega

/-- Discard light sites, reserve t primes per remaining site, then round down.
The reserve and rounding together cost at most three units of t per site. -/
lemma select_profile (k u t : ℕ) (hu : 2*k ≤ u) (ht : 2 ≤ t)
    (w : ℕ → ℕ) (hw : ∀ i ∈ range k, w i ≤ u*t)
    (large : (u+3*k)*t < ∑ i ∈ range k, w i) :
    ∃ (s : Finset ℕ) (q : ℕ → ℕ), s ⊆ range k ∧ 2 ≤ s.card ∧
      (∀ i ∈ s, 2 ≤ q i ∧ q i*t+t ≤ w i) ∧ ∑ i ∈ s, q i = u+1 := by
  let c i := w i / t - 1
  let s := (range k).filter (fun i => 2 ≤ c i)
  have sub : s ⊆ range k := filter_subset ..
  have sk := card_le_card sub
  rw [card_range] at sk
  have cap : u+1 ≤ ∑ i ∈ s, c i := by
    have est : (∑ i ∈ range k, w i) ≤ ((∑ i ∈ s, c i) + 3*k)*t := by
      unfold s
      rw [sum_filter, add_mul, sum_mul]
      have h3 : 3*k*t = ∑ _i ∈ range k, 3*t := by simp; ring
      rw [h3, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have he := Nat.mod_add_div (w i) t
      have hm := Nat.mod_lt (w i) (by omega : 0 < t)
      unfold c
      split
      · rw [Nat.mul_comm t] at he
        rw [Nat.sub_mul, one_mul]
        omega
      · have hb := Nat.mul_le_mul_right t (show w i / t ≤ 2 by omega)
        rw [Nat.mul_comm t] at he
        omega
    exact Nat.succ_le_of_lt (by
      have := lt_of_lt_of_le large est
      exact Nat.lt_of_add_lt_add_right (Nat.lt_of_mul_lt_mul_right this))
  obtain ⟨q,hq,eq⟩ := trim s c (u+1) (fun _ hi => (mem_filter.mp hi).2) (by omega) cap
  have fit (i) (hi : i ∈ s) : 2 ≤ q i ∧ q i*t+t ≤ w i := by
    obtain ⟨h1,h2⟩ := hq i hi
    unfold c at h2
    refine ⟨h1, ?_⟩
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right t (show q i + 1 ≤ w i / t by omega)).trans
      (Nat.div_mul_le_self _ _)
  refine ⟨s,q,sub,?_,fit,eq⟩
  by_contra! h
  rcases Nat.eq_zero_or_pos s.card with he | he
  · rw [card_eq_zero.mp he, sum_empty] at eq
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp (show s.card = 1 by omega)
  rw [hi, sum_singleton] at eq
  have hj : i ∈ s := by simp [hi]
  have hl := (fit i hj).2
  rw [eq, Nat.succ_mul] at hl
  have := hw i (sub hj)
  omega

/-- Transfer a fixed pair estimate to any two offsets in the block. -/
lemma pair_bound (h1 : H1) (k u D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n+k ≤ t^(u*t) →
    ∀ i j a b : ℕ, i < j → j < k → 2 ≤ a → 2 ≤ b → a+b = u+1 →
    let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
    (w (n+i)).choose (a*t) * (w (n+j)).choose (b*t) < (2^t)^2 := by
  have hall := (eventually_all_finset (Icc 1 k)).mpr
    (fun h hh => pairs h1 h u D (mem_Icc.mp hh).1)
  filter_upwards [hall] with t ht
  intro n hn hk i j a b hij hj ha hb hab
  let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
  have bound := ht (j-i) (mem_Icc.mpr ⟨by omega,by omega⟩) a b ha hb hab
  have hm : n+i ∈ Icc 1 (t^(u*t)-(j-i)) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hbnd := lt_of_le_of_lt (single_le_sum
    (f := fun m => (w m).choose (a*t) * (w (m+(j-i))).choose (b*t))
    (fun _ _ => Nat.zero_le _) hm) bound
  rwa [show n+i+(j-i) = n+j by omega] at hbnd

/-- At the integer scales the hypotheses imply a simultaneous bound over all
block starts, with additive loss independent of the scale exponent u. -/
lemma block_bound (h1 : H1) (h2 : H2) (k u D : ℕ) (hu : 2*k ≤ u) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n+k ≤ t^(u*t) →
    (∑ i ∈ range k, ((n+i).primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card)
      ≤ (u+3*k)*t := by
  have hall := (eventually_all_finset ((range k).powerset.filter (fun s => 3 ≤ s.card))).mpr
    (fun s hs => many_sites h2 s u D (mem_filter.mp hs).2)
  filter_upwards [hall,pair_bound h1 k u D,eventually_ge_atTop 2] with t many pair ht
  intro n hn hk
  let w := fun m : ℕ => (m.primeFactors.filter (fun p => t < p ∧ p ≤ t^D)).card
  have hw (i) (hi : i ∈ range k) : w (n+i) ≤ u*t := by
    have := mem_range.mp hi
    apply row_bound _ u t ht (fun p hp => (mem_filter.mp hp).2.1)
    have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset
      (fun p => t < p ∧ p ≤ t^D) (n+i).primeFactors)).trans (Nat.prod_primeFactors_dvd (n+i))
    exact (Nat.le_of_dvd (by omega : 0 < n+i) hd).trans (by omega)
  by_contra! h
  obtain ⟨s,q,sub,sz,fit,eq⟩ := select_profile k u t hu ht (fun i => w (n+i)) hw h
  have gain (i) (hi : i ∈ s) : 2^t ≤ (w (n+i)).choose (q i*t) :=
    amplify (Nat.le_mul_of_pos_left _ (by have := (fit i hi).1; omega)) (fit i hi).2
  rcases eq_or_lt_of_le sz with two | three
  · obtain ⟨i,j,hij,hs⟩ := card_eq_two.mp two.symm
    have hi : i ∈ s := by simp [hs]
    have hj : j ∈ s := by simp [hs]
    rw [hs, sum_insert (by simpa using hij : i ∉ ({j} : Finset ℕ)), sum_singleton] at eq
    have bad : (2^t)^2 ≤ (w (n+i)).choose (q i*t) * (w (n+j)).choose (q j*t) := by
      rw [pow_two]
      exact Nat.mul_le_mul (gain i hi) (gain j hj)
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact (pair n hn hk i j _ _ lt (mem_range.mp (sub hj)) (fit i hi).1 (fit j hj).1 eq).not_ge bad
    · rw [mul_comm] at bad
      exact (pair n hn hk j i _ _ gt (mem_range.mp (sub hi)) (fit j hj).1 (fit i hi).1
        ((add_comm ..).trans eq)).not_ge bad
  · have hs : s ∈ (range k).powerset.filter (fun v => 3 ≤ v.card) :=
      mem_filter.mpr ⟨mem_powerset.mpr sub,three⟩
    have bound := many s hs q (fun i hi => (fit i hi).1) eq
    have hsup : s.sup id ≤ k := Finset.sup_le fun i hi => (mem_range.mp (sub hi)).le
    have hm : n ∈ Icc 1 (t^(u*t)-s.sup id) := mem_Icc.mpr ⟨hn,by omega⟩
    apply bound.not_ge
    apply le_trans _ (single_le_sum (f := fun m => ∏ i ∈ s, (w (m+i)).choose (q i*t))
      (fun _ _ => Nat.zero_le _) hm)
    simpa using prod_le_prod (fun _ _ => Nat.zero_le _) gain

/-- The gap between consecutive integer scales is absorbed by reducing
the exponent parameter by two. -/
lemma scale_gap (v r : ℕ) (hv : v ≤ r) (hr : 2*(v+1)^(v+1) ≤ r) :
    2 * (v*(r+1))^(v*(r+1)) ≤ r^((v+2)*r) := by
  let a := v+1
  have ha : 0 < a := Nat.succ_pos _
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have h : v*(r+1) ≤ a*r := by unfold a; nlinarith
  calc
    _ ≤ 2^r * (a*r)^(a*r) := by
      apply Nat.mul_le_mul (Nat.le_self_pow rp.ne' _)
      exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by positivity) h)
    _ = (2 * (a*r)^a)^r := by rw [mul_pow 2, ← pow_mul]
    _ ≤ (r^(a+1))^r := by
      apply Nat.pow_le_pow_left
      rw [mul_pow, ← mul_assoc, pow_succ r a, mul_comm (r^a)]
      exact Nat.mul_le_mul_right _ hr
    _ = _ := by rw [← pow_mul]

lemma scales (v k T : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ t : ℕ, T ≤ t ∧ v+2 ≤ t ∧ n+k ≤ t^((v+2)*t) ∧ (v*t)^(v*t) ≤ n := by
  let U := T + (v+2) + 2*(v+1)^(v+1)
  have hU : 0 < U := by unfold U; omega
  filter_upwards [eventually_gt_atTop (U^((v+2)*U)),eventually_ge_atTop k] with n hn hk
  have ex : ∃ t : ℕ, n+k ≤ t^((v+2)*t) := by
    refine ⟨n+k+1, ?_⟩
    exact (Nat.le_succ _).trans (Nat.le_self_pow (by positivity) _)
  let t := Nat.find ex
  have upper : n+k ≤ t^((v+2)*t) := Nat.find_spec ex
  have big : U < t := by
    by_contra! h
    have e := (Nat.pow_le_pow_left h ((v+2)*t)).trans
      (Nat.pow_le_pow_right hU (Nat.mul_le_mul_left (v+2) h))
    omega
  unfold U at big
  refine ⟨t,by omega,by omega,upper,?_⟩
  have low := Nat.find_min ex (show t-1 < t by omega)
  have gap := scale_gap v (t-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at gap
  omega

lemma cutoff (u t n B : ℕ) (hu : u ≤ t) (hn : 1 ≤ n) (h : n ≤ t^(u*t)) :
    (log n)^B ≤ (↑(t^(3*B)) : ℝ) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hu' : (u : ℝ) ≤ t := by exact_mod_cast hu
  have h' : (n : ℝ) ≤ (t : ℝ)^(u*t) := by exact_mod_cast h
  have hlog := Real.log_le_log (by linarith : 0 < (n : ℝ)) h'
  rw [Real.log_pow, Nat.cast_mul] at hlog
  rw [Nat.cast_pow, pow_mul]
  apply pow_le_pow_left₀ (Real.log_nonneg hn') _ B
  calc
    _ ≤ (u:ℝ)*t * log t := hlog
    _ ≤ (u:ℝ)*t * t := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ ≤ (t:ℝ)*t * t := by gcongr
    _ = _ := by ring

/-- Adding back primes up to t costs at most k*t. -/
lemma total (h1 : H1) (h2 : H2) (k B v : ℕ) (hv : 2*k ≤ v) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, v+2 ≤ t ∧ (v*t)^(v*t) ≤ n ∧
    (∑ i ∈ range k, ((n+i).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (log n)^B)).card)
      ≤ (v+2+4*k)*t := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (block_bound h1 h2 k (v+2) (3*B) (by omega))
  filter_upwards [scales v k T,eventually_ge_atTop 1] with n hs hn
  obtain ⟨t,hT,hv',upper,lower⟩ := hs
  have small := cutoff (v+2) t n B hv' hn ((Nat.le_add_right n k).trans upper)
  let F := fun m : ℕ => m.primeFactors.filter (fun p => t < p ∧ p ≤ t^(3*B))
  have row (m : ℕ) :
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (log n)^B)).card ≤ (F m).card+t := by
    have sub : m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (log n)^B) ⊆ F m ∪ Icc 1 t := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      rcases le_or_gt p t with le | gt
      · exact mem_union_right _ (mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.pos,le⟩)
      · have := hp'.trans small
        exact mem_union_left _ (mem_filter.mpr ⟨hp,gt,by exact_mod_cast this⟩)
    simpa using (card_le_card sub).trans (card_union_le _ _)
  refine ⟨t,hv',lower,?_⟩
  apply le_trans (sum_le_sum (s := range k) (fun i _ => row (n+i)))
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have bound : (∑ i ∈ range k, (F (n+i)).card) ≤ (v+2+3*k)*t := ht t hT n hn upper
  exact (Nat.add_le_add_right bound _).trans (le_of_eq (by ring))

/-- Use the parent logarithmic estimate at v*t. The difference between
the count bound and v*t costs at most the remaining epsilon budget. -/
lemma normalize (k v t n : ℕ) (hv : 0 < v) (ht : v+2 ≤ t)
    (hlow : (v*t)^(v*t) ≤ n) (ε : ℝ)
    (margin : (2+4*(k:ℝ))*(1+ε/2) ≤ (v:ℝ)*(ε/2))
    (aux : ∀ a : ℕ, (a : ℝ)*log a - a ≤ log n →
      (a : ℝ)*(log (log n) / log n) ≤ 1+ε/2) :
    (↑((v+2+4*k)*t) : ℝ)*(log (log n) / log n) ≤ 1+ε := by
  have hp : 0 < (↑(v*t) : ℝ) := by
    have : 0 < t := by omega
    positivity
  have below : (↑(v*t) : ℝ)^(v*t) ≤ n := by exact_mod_cast hlow
  have hlog := Real.log_le_log (by positivity) below
  rw [Real.log_pow] at hlog
  have hx := aux (v*t) (by linarith)
  push_cast at hx ⊢
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (v:ℝ))
  calc
    _ = ((v:ℝ)+2+4*k)*(v*t*(log (log n) / log n)) := by ring
    _ ≤ ((v:ℝ)+2+4*k)*(1+ε/2) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ _ := by linarith

theorem main : H1 → H2 → OMA.R_Erdos890_erdos_890_parts_b_R1.H1 := by
  intro h1 h2 k _ B _ ε he
  have he' : 0 < ε/2 := by positivity
  obtain ⟨v,hv⟩ := exists_nat_gt
    (max (2*(k:ℝ)) ((2+4*(k:ℝ))*(1+ε/2)/(ε/2)))
  have vk : 2*k < v := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hv)
  have margin := ((div_lt_iff₀ he').mp (lt_of_le_of_lt (le_max_right _ _) hv)).le
  have grows : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [total h1 h2 k B v vk.le, grows.eventually (Erdos890OmegaFC.upper_aux he'),
    grows.eventually_ge_atTop 1] with n block aux hn
  obtain ⟨t,ht,low,bound⟩ := block
  have pos := Real.log_nonneg hn
  have hp : 0 ≤ log (n:ℝ) := by linarith
  rw [← Nat.cast_sum]
  apply le_trans _ (normalize k v t n (by omega) ht low ε margin aux)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (div_nonneg pos hp)

end OMA.R_Erdos890_erdos_890_parts_b_R1_H1_R2
