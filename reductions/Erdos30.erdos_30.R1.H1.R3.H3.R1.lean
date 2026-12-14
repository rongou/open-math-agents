import OMAReductions.R_Erdos30_erdos_30_R1_H1_R3

/-!
# Short intervals via correlations at distinct shifts

Credit: @Ethant35
Source: https://arxiv.org/abs/math/0409258

Consider windows of length t^4 at the first t^k starting points. We
separate the signed aggregate of correlations of order 2k into the
centered Hardy–Littlewood singular series and an averaged remainder.
The first estimate is weaker than the asymptotic in Montgomery and
Soundararajan, Primes in short intervals, Theorem 2. The second estimate
is a new hypothesis here, beyond what we infer from that paper.

The argument below controls all repeated shifts deterministically.
It compares the 2k-th power of a sum with the normalized elementary
symmetric sum, allowing a loss on the scale of the Euclidean norm.
This avoids assuming separate estimates for every multiplicity pattern.
The two averaged estimates then force a uniform lower bound on the
Mangoldt mass. The polynomial scale is chosen after the exponent ε.

Independently, prime_window_iff shows that asking for every exponent
in the problem is equivalent to asking for genuine primes in the same
windows. The proof packs disjoint shorter blocks and uses the spacing
of powers. It makes no hypothesis on the zeros of the zeta function.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1

/-- An upper bound for the centered singular series averaged over
sets of distinct shifts. The factorial restores ordered tuples. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ᶠ t : ℕ in Filter.atTop,
    let series (D : Finset ℕ) : ℝ := ∏' p : Nat.Primes,
      (1 - ((D.image fun j => j % p.val).card:ℝ)/p.val) /
        (1 - 1/(p.val:ℝ))^D.card
    let centered (A : Finset ℕ) :=
      ∑ D ∈ A.powerset, (-1:ℝ)^(A.card-D.card) * series D
    let sets := (Finset.range (t^4)).powersetCard (2*k)
    ((2*k).factorial:ℝ) * (∑ A ∈ sets, centered A) ≤ (t:ℝ)^(5*k)

/-- Only one signed aggregate error bound is requested for each k.
No bound for an individual tuple of shifts is required. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ᶠ t : ℕ in Filter.atTop,
    let series (D : Finset ℕ) : ℝ := ∏' p : Nat.Primes,
      (1 - ((D.image fun j => j % p.val).card:ℝ)/p.val) /
        (1 - 1/(p.val:ℝ))^D.card
    let centered (A : Finset ℕ) :=
      ∑ D ∈ A.powerset, (-1:ℝ)^(A.card-D.card) * series D
    let sets := (Finset.range (t^4)).powersetCard (2*k)
    ((2*k).factorial:ℝ) * (∑ A ∈ sets,
      ((∑ x ∈ Finset.range (t^k), ∏ j ∈ A, (ArithmeticFunction.vonMangoldt (x+j+1) - 1))
        - (t:ℝ)^k * centered A)) ≤ (t:ℝ)^(7*k)

section

open Finset

/-- Remove a specified member of a set of shifts. -/
private theorem remove_point (s : Finset ℕ) (f : ℕ → ℝ) (j x : ℕ) (hx : x ∈ s) :
    (∑ a ∈ s.powersetCard (j+1) with x ∈ a, ∏ i ∈ a, f i) =
      f x * (∑ a ∈ (s.erase x).powersetCard j, ∏ i ∈ a, f i) := by
  rw [mul_sum]
  refine sum_bij' (fun a _ => a.erase x) (fun a _ => insert x a) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hax,hx'⟩ := mem_filter.mp ha
    obtain ⟨hs,hj⟩ := mem_powersetCard.mp hax
    exact mem_powersetCard.mpr ⟨erase_subset_erase x hs,by rw [card_erase_of_mem hx',hj]; omega⟩
  · intro a ha
    obtain ⟨hs,hj⟩ := mem_powersetCard.mp ha
    have h : x ∉ a := fun e => (mem_erase.mp (hs e)).1 rfl
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx (hs.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem h,hj]⟩,mem_insert_self _ _⟩
  · intro a ha
    exact insert_erase (mem_filter.mp ha).2
  · intro a ha
    have h : x ∉ a := fun e => (mem_erase.mp ((mem_powersetCard.mp ha).1 e)).1 rfl
    exact erase_insert h
  · intro a ha
    exact (mul_prod_erase a f (mem_filter.mp ha).2).symm

private theorem split_point (s : Finset ℕ) (f : ℕ → ℝ) (j x : ℕ) (hx : x ∈ s) :
    (∑ a ∈ s.powersetCard (j+1), ∏ i ∈ a, f i) =
      (∑ a ∈ (s.erase x).powersetCard (j+1), ∏ i ∈ a, f i) +
      f x * (∑ a ∈ (s.erase x).powersetCard j, ∏ i ∈ a, f i) := by
  rw [← remove_point s f j x hx]
  have eq : (s.erase x).powersetCard (j+1) =
      (s.powersetCard (j+1)).filter (fun a => x ∉ a) := by
    ext a
    simp only [mem_powersetCard,mem_filter,subset_erase]
    tauto
  rw [eq]
  symm
  rw [add_comm]
  exact sum_filter_add_sum_filter_not _ (fun a : Finset ℕ => x ∈ a) (fun a => ∏ i ∈ a, f i)

private theorem count_point (s : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) :
    ((j+1:ℕ):ℝ) * (∑ a ∈ s.powersetCard (j+1), ∏ i ∈ a, f i) =
      ∑ x ∈ s, f x * (∑ a ∈ (s.erase x).powersetCard j, ∏ i ∈ a, f i) := by
  calc
    _ = ∑ a ∈ s.powersetCard (j+1), ∑ x ∈ s,
        if x ∈ a then (∏ i ∈ a, f i) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      obtain ⟨hs,hj⟩ := mem_powersetCard.mp ha
      rw [← sum_filter,show s.filter (fun x => x ∈ a) = a by
        rw [filter_mem_eq_inter,inter_eq_right.mpr hs],sum_const,nsmul_eq_mul,hj]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      exact remove_point s f j x hx

/-- Peel an index off the ordered distinct sum. The second term
accounts for its possible coincidence with one of the other indices. -/
theorem distinct_recurrence (s : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) :
    ((j+2).factorial:ℝ) * (∑ a ∈ s.powersetCard (j+2), ∏ i ∈ a, f i) =
    (∑ x ∈ s, f x) * (((j+1).factorial:ℝ) * (∑ a ∈ s.powersetCard (j+1), ∏ i ∈ a, f i)) -
      (j+1:ℕ) * (∑ x ∈ s, f x^2 *
        ((j.factorial:ℝ) * (∑ a ∈ (s.erase x).powersetCard j, ∏ i ∈ a, f i))) := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ ((Nat.factorial (j+1)):ℝ),
    mul_assoc, count_point s f (j+1),sum_mul,mul_sum s _ ((j+1).factorial:ℝ),
    mul_sum s _ ((j+1:ℕ):ℝ),← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [split_point s f j x hx,Nat.factorial_succ,Nat.cast_mul]
  ring

private theorem erase_norm {s : Finset ℕ} (f : ℕ → ℝ) {x : ℕ} (hx : x ∈ s)
    {R B : ℝ} (r : 0 < R) (b : R ≤ B) (sq : ∑ i ∈ s, f i ^ 2 ≤ R^2)
    (hs : |∑ i ∈ s, f i| ≤ B) :
    (∑ i ∈ s.erase x, f i^2) ≤ R^2 ∧ |∑ i ∈ s.erase x, f i| ≤ 2*B := by
  have he := sum_erase_add s (fun i => f i ^ 2) hx
  have h0 : 0 ≤ ∑ i ∈ s.erase x, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : |f x| ≤ R := by nlinarith [sq_abs (f x)]
  have eq := sum_erase_add s f hx
  refine ⟨by nlinarith [sq_nonneg (f x)],?_⟩
  rw [show ∑ i ∈ s.erase x, f i = (∑ i ∈ s, f i) - f x by linarith]
  exact (abs_sub _ _).trans (by linarith)

private theorem bounded_of_error {a u B R C : ℝ} (r : 0 < R) (b : R ≤ B)
    (c : 0 ≤ C) {j : ℕ} (hu : |u| ≤ B)
    (err : |a - u^j| * B ≤ C * R * B^j) :
    |a| ≤ (C+1) * B^j := by
  have bp := r.trans_le b
  have h : |a-u^j| ≤ C * B^j := by
    apply le_of_mul_le_mul_right _ bp
    exact err.trans (by rw [mul_right_comm C R]; exact
      mul_le_mul_of_nonneg_left b (by positivity))
  have p : |u^j| ≤ B^j := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have t := abs_add_le (a-u^j) (u^j)
  rw [sub_add_cancel] at t
  linarith

private theorem combine_errors (j : ℕ) {C D R B u A W : ℝ}
    (r : 0 < R) (b : R ≤ B) (hc : 0 ≤ C) (_hd : 0 ≤ D)
    (hu : |u| ≤ B) (ha : |A-u^(j+1)| * B ≤ D*R*B^(j+1))
    (hw : |W| ≤ R^2*((C+1)*(2*B)^j)) :
    |u*A - ((j+1:ℕ):ℝ)*W - u^(j+2)| * B ≤
      (D + ((j+1:ℕ):ℝ)*(C+1)*2^j) * R * B^(j+2) := by
  have bp := r.trans_le b
  let m := ((j+1:ℕ):ℝ)
  have mp : 0 ≤ m := by unfold m; positivity
  rw [show u*A - m*W - u^(j+2) = u*(A-u^(j+1)) - m*W by ring]
  calc
    _ ≤ (|u*(A-u^(j+1))| + |m*W|)*B := by gcongr; exact abs_sub _ _
    _ = |u| * (|A-u^(j+1)| * B) + m*|W| * B := by
      rw [abs_mul,abs_mul,abs_of_nonneg mp]; ring
    _ ≤ B*(D*R*B^(j+1)) + m*(R^2*((C+1)*(2*B)^j))*B := by gcongr
    _ ≤ B*(D*R*B^(j+1)) + m*((R*B)*((C+1)*(2*B)^j))*B := by
      rw [sq R]; gcongr
    _ = _ := by unfold m; ring

/-- A deterministic comparison of ordinary powers and sums over
ordered distinct indices, uniform in the support and in the weights. -/
theorem distinct_error (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Finset ℕ) (f : ℕ → ℝ) (R B : ℝ),
      0 < R → R ≤ B → (∑ i ∈ s, f i ^ 2) ≤ R^2 → |∑ i ∈ s, f i| ≤ B →
      |(j.factorial:ℝ) * (∑ a ∈ s.powersetCard j, ∏ i ∈ a, f i) - (∑ i ∈ s, f i)^j| * B ≤
        C * R * B^j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro s f R B r _ _ _
    simp [r.le]
  | one =>
    refine ⟨1,le_rfl,?_⟩
    intro s f R B r b _ _
    have bp := r.trans_le b
    simp [powersetCard_one]
    positivity
  | more j h0 h1 =>
    obtain ⟨C,hc,bound0⟩ := h0
    obtain ⟨D,hd,bound1⟩ := h1
    have hc' : 0 ≤ C := by linarith
    have hd' : 0 ≤ D := by linarith
    refine ⟨D + ((j+1:ℕ):ℝ)*(C+1)*2^j,le_add_of_le_of_nonneg hd (by positivity),?_⟩
    intro s f R B r b sq z
    have bp := r.trans_le b
    rw [distinct_recurrence]
    apply combine_errors j r b hc' hd' z (bound1 s f R B r b sq z)
    apply le_trans (abs_sum_le_sum_abs _ _)
    have weight := mul_le_mul_of_nonneg_right sq (show 0 ≤ (C+1)*(2*B)^j by positivity)
    rw [sum_mul] at weight
    apply le_trans _ weight
    apply sum_le_sum
    intro x hx
    obtain ⟨sq',z'⟩ := erase_norm f hx r b sq z
    have b' : R ≤ 2*B := by linarith
    rw [abs_mul,abs_of_nonneg (sq_nonneg (f x))]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact bounded_of_error r b' hc' z' (bound0 (s.erase x) f R (2*B) r b' sq' z')

private theorem even_control {C R u A : ℝ} {j : ℕ} (hc : 1 ≤ C)
    (r : 0 < R) (ev : Even j)
    (err : |A-u^j| * max R |u| ≤ C * R * (max R |u|)^j) :
    |u|^j ≤ 2*A + (2*C*(2*C)^j)*R^j := by
  let B := max R |u|
  have b : R ≤ B := le_max_left _ _
  have bp := r.trans_le b
  have cp : 0 < C := by linarith
  have hu : |u|^j = u^j := ev.pow_abs _
  have low := (abs_le.mp (le_refl |A-u^j|)).1
  by_cases h : B ≤ 2*C*R
  · have bd : |A-u^j| ≤ C * (2*C*R)^j := by
      apply le_of_mul_le_mul_right _ bp
      apply err.trans
      change C * R * B^j ≤ _
      rw [mul_right_comm C R]
      gcongr
    rw [mul_pow] at bd
    have nn : 0 ≤ |u|^j := by positivity
    linarith
  · have rb : R < B := lt_of_le_of_lt
      (by nlinarith : R ≤ 2*C*R) (lt_of_not_ge h)
    have beq : B = |u| := by
      unfold B at rb ⊢
      apply max_eq_right
      exact le_of_not_gt fun h' => (not_lt.mpr (max_le le_rfl h'.le)) rb
    have bd : 2 * |A-u^j| ≤ B^j := by
      apply le_of_mul_le_mul_right _ bp
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left err (by norm_num : (0:ℝ) ≤ 2)).trans
      change 2 * (C * R * B^j) ≤ B^j * B
      rw [← mul_assoc,← mul_assoc,mul_comm (B^j)]
      exact mul_le_mul_of_nonneg_right (lt_of_not_ge h).le (by positivity)
    rw [beq] at bd
    have nn : 0 ≤ 2*C*(2*C)^j*R^j := by positivity
    linarith

/-- Recover a nonnegative even moment from the signed sum over distinct
shifts, up to a constant times the corresponding power of the L² norm. -/
theorem moment_control (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (f : ℕ → ℝ) (R : ℝ),
      0 < R → (∑ i ∈ s, f i ^ 2) ≤ R^2 →
      |∑ i ∈ s, f i|^(2*k) ≤
        2*((2*k).factorial:ℝ)*(∑ a ∈ s.powersetCard (2*k), ∏ i ∈ a, f i) +
          K*R^(2*k) := by
  obtain ⟨C,hc,err⟩ := distinct_error (2*k)
  have cp : 0 < C := by linarith
  refine ⟨2*C*(2*C)^(2*k),by positivity,?_⟩
  intro s f R r sq
  rw [mul_assoc 2 ((2*k).factorial:ℝ)]
  exact even_control hc r (even_two_mul k) (err s f R _ r (le_max_left _ _) sq
    (le_max_right _ _))

private theorem log_control {k t : ℕ} (ht : 2 ≤ t) (hk : 5 ≤ k)
    (large : (2*(k+1))^2 ≤ t) (x j : ℕ)
    (hx : x ∈ range (t^k)) (hj : j ∈ range (t^4)) :
    |ArithmeticFunction.vonMangoldt (x+j+1) - 1| ≤ (t:ℝ) := by
  have tp : 0 < t := by omega
  have step : x+j+1 ≤ t^(k+1) := by
    have h := Nat.pow_le_pow_right tp (by omega : 4 ≤ k)
    have hx' := mem_range.mp hx
    have hj' := mem_range.mp hj
    rw [pow_succ]
    exact le_trans (by omega : x+j+1 ≤ t^k*2) (Nat.mul_le_mul_left _ ht)
  have one : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  apply abs_le.mpr
  constructor
  · linarith [ArithmeticFunction.vonMangoldt_nonneg (n := x+j+1)]
  have le := Real.log_le_log (by positivity : (0:ℝ) < ↑(x+j+1))
    (by exact_mod_cast step : ((x+j+1:ℕ):ℝ) ≤ (t:ℝ)^(k+1))
  rw [Real.log_pow] at le
  have p : (2:ℝ)*(k+1:ℕ) ≤ Real.sqrt t :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast large)
  have log := Real.log_le_rpow_div (by positivity : (0:ℝ) ≤ t) (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at log
  have p' : ((k+1:ℕ):ℝ)*Real.log t ≤ (t:ℝ) := by
    calc
      _ ≤ ((k+1:ℕ):ℝ)*(Real.sqrt t/(1/2)) := by gcongr
      _ = 2*(k+1:ℕ)*Real.sqrt t := by ring
      _ ≤ Real.sqrt t * Real.sqrt t := by gcongr
      _ = (t:ℝ) := Real.mul_self_sqrt (by positivity)
  linarith [ArithmeticFunction.vonMangoldt_le_log (n := x+j+1)]

private theorem square_budget {k t : ℕ} (ht : 2 ≤ t) (hk : 5 ≤ k)
    (large : (2*(k+1))^2 ≤ t) (x : ℕ) (hx : x ∈ range (t^k)) :
    (∑ i ∈ range (t^4), (ArithmeticFunction.vonMangoldt (x+i+1)-1)^2) ≤
      ((t:ℝ)^3)^2 := by
  calc
    _ ≤ ∑ _i ∈ range (t^4), (t:ℝ)^2 := by
      apply sum_le_sum
      intro i hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (log_control ht hk large x i hx hi) 2
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
      ring

/-- Combine the distinct-shift main term and the signed discrepancy. -/
theorem correlation_upper (h₁ : H1) (h₂ : H2) {k : ℕ} (hk : 5 ≤ k) :
    ∀ᶠ t : ℕ in Filter.atTop,
      (∑ x ∈ range (t^k), ((2*k).factorial:ℝ) *
        (∑ a ∈ (range (t^4)).powersetCard (2*k),
          ∏ i ∈ a, (ArithmeticFunction.vonMangoldt (x+i+1)-1))) ≤ 2*(t:ℝ)^(7*k) := by
  filter_upwards [h₁ k hk,h₂ k hk,Filter.eventually_ge_atTop 1] with t hm he ht
  dsimp only at hm he
  rw [sum_sub_distrib,← mul_sum] at he
  rw [← mul_sum,sum_comm]
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have main := mul_le_mul_of_nonneg_left hm (show 0 ≤ (t:ℝ)^k by positivity)
  have cmp : (t:ℝ)^k * t^(5*k) ≤ (t:ℝ)^(7*k) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ tp (by omega)
  linarith only [he,main,cmp]

/-- The average estimates yield a uniform asymptotic over all starts
on these scales, including the last partly overlapping window. -/
theorem uniform_windows (h₁ : H1) (h₂ : H2) {k : ℕ} (hk : 5 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ x ∈ range (t^k),
      |∑ j ∈ range (t^4), (ArithmeticFunction.vonMangoldt (x+j+1) - 1)| < δ * (t:ℝ)^4 := by
  obtain ⟨K,hK,control⟩ := moment_control k
  obtain ⟨M,hM⟩ := exists_nat_gt ((4+K) / δ^(2*k))
  filter_upwards [correlation_upper h₁ h₂ hk,Filter.eventually_ge_atTop M,
    Filter.eventually_ge_atTop ((2*(k+1))^2),Filter.eventually_ge_atTop 2]
    with t corr big large ht
  let w (x j : ℕ) := ArithmeticFunction.vonMangoldt (x+j+1) - 1
  let value (x : ℕ) := |∑ j ∈ range (t^4), w x j|^(2*k)
  let mass (x : ℕ) := ((2*k).factorial:ℝ) *
    (∑ a ∈ (range (t^4)).powersetCard (2*k), ∏ j ∈ a, w x j)
  have tp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have point : ∀ x ∈ range (t^k), value x ≤ 2*mass x + K*((t:ℝ)^3)^(2*k) := by
    intro x hx
    unfold mass value
    rw [← mul_assoc]
    exact control _ (w x) _ (by positivity) (square_budget ht hk large x hx)
  have total := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow] at total
  have id₁ : (t:ℝ)^k * (K*((t:ℝ)^3)^(2*k)) = K*t^(7*k) := by
    rw [mul_left_comm,← pow_mul,← pow_add,show k+3*(2*k) = 7*k by omega]
  rw [id₁] at total
  change (∑ x ∈ range (t^k), mass x) ≤ 2*(t:ℝ)^(7*k) at corr
  have sumBd : (∑ x ∈ range (t^k), value x) ≤ (4+K)*(t:ℝ)^(7*k) := by
    linarith only [total,corr]
  have gt : 4+K < (t:ℝ)^k * δ^(2*k) := by
    apply (div_lt_iff₀ (by positivity : 0 < δ^(2*k))).mp
    exact hM.trans_le (by exact_mod_cast big.trans (Nat.le_self_pow (by omega : k ≠ 0) t))
  have cmp : (4+K)*(t:ℝ)^(7*k) < (δ*(t:ℝ)^4)^(2*k) := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right gt (by positivity : 0 < (t:ℝ)^(7*k)))
    rw [mul_comm ((t:ℝ)^k),mul_assoc,← pow_add,mul_pow,← pow_mul,
      show k+7*k = 4*(2*k) by omega]
  intro x hx
  have one := (single_le_sum (f := value) (fun i _ => by unfold value; positivity) hx).trans sumBd
  by_contra! no
  exact (not_le.mpr (one.trans_lt cmp))
    (pow_le_pow_left₀ (by positivity) no (2*k))

/-- The open lower endpoint is important: a jump there is excluded. -/
theorem jump_iff {n : ℕ} {y : ℝ} (hy : y ≤ n) :
    Chebyshev.psi y < Chebyshev.psi (n:ℝ) ↔
    ∃ q : ℕ, IsPrimePow q ∧ y < (q:ℝ) ∧ q ≤ n := by
  have lo : ⌊y⌋₊ ≤ n := by simpa using Nat.floor_mono hy
  have sub : Ioc 0 ⌊y⌋₊ ⊆ Ioc 0 n := fun q h => by
    obtain ⟨a,b⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨a,b.trans lo⟩
  unfold Chebyshev.psi
  rw [Nat.floor_natCast,← sum_sdiff sub,lt_add_iff_pos_left]
  constructor
  · intro h
    by_contra no
    have z : ∀ i ∈ Ioc 0 n \ Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt i = 0 := by
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨pos,upper⟩ := mem_Ioc.mp a
      have lower : ⌊y⌋₊ < i := lt_of_not_ge fun le => b (mem_Ioc.mpr ⟨pos,le⟩)
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        fun e => no ⟨i,e,(Nat.floor_lt' pos.ne').mp lower,upper⟩
    exact (ne_of_gt h) (sum_eq_zero z)
  · rintro ⟨q,hq,low,up⟩
    have pos : 0 < q := (isPrimePow_nat_iff q).mp hq |>.elim fun p hp => by
      obtain ⟨j,pp,_,e⟩ := hp
      rw [← e]
      exact pow_pos pp.pos _
    have lower := (Nat.floor_lt' pos.ne').mpr low
    exact sum_pos' (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      ⟨q,mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨pos,up⟩,fun h => (not_le.mpr lower) (mem_Ioc.mp h).2⟩,
        ArithmeticFunction.vonMangoldt_pos_iff.mpr hq⟩

private theorem choose_scale {ε : ℝ} (he : 0 < ε) {k : ℕ}
    (hk : 5 ≤ k) (hke : 8 ≤ (k:ℝ)*ε) (M n : ℕ) (hn : (M+3)^k < n) :
    ∃ t : ℕ, M ≤ t ∧ 2 ≤ t ∧ n ≤ t^k ∧ (t:ℝ)^4 ≤ (n:ℝ)^ε := by
  have witness : ∃ t : ℕ, n ≤ t^k := ⟨n,Nat.le_self_pow (by omega) n⟩
  let t := Nat.find witness
  have big : M+3 < t := by
    by_contra! h
    exact (not_le.mpr hn) ((Nat.find_spec witness).trans (Nat.pow_le_pow_left h k))
  have pred : (t-1)^k < n :=
    lt_of_not_ge (Nat.find_min witness (show t-1 < t by omega))
  let u := ((t-1:ℕ):ℝ)
  have u1 : 1 ≤ u := by unfold u; exact_mod_cast (by omega : 1 ≤ t-1)
  have u2 : (t:ℝ) ≤ u^2 := by
    have a : t ≤ (t-1)^2 := by nlinarith [show 3 ≤ t by omega, Nat.sub_add_cancel (by omega : 1 ≤ t)]
    unfold u
    exact_mod_cast a
  refine ⟨t,by omega,by omega,Nat.find_spec witness,?_⟩
  calc
    _ ≤ (u^2)^4 := pow_le_pow_left₀ (by positivity) u2 _
    _ = u^(8:ℝ) := by rw [← pow_mul,show (8:ℝ) = ((2*4:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
    _ ≤ u^((k:ℝ)*ε) := Real.rpow_le_rpow_of_exponent_le u1 hke
    _ = (u^k)^ε := Real.rpow_natCast_mul (by linarith) k ε
    _ ≤ (n:ℝ)^ε := Real.rpow_le_rpow (by positivity) (by unfold u; exact_mod_cast pred.le) he.le

private theorem power_spacing {a b k : ℕ} (h : a < b) (hk : 2 ≤ k) :
    (b:ℝ)^k ≤ ((b:ℝ)^k-(a:ℝ)^k)^2 := by
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have aa : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast h
  have d : (b:ℝ)^(k-1) ≤ (b:ℝ)^k - (a:ℝ)^k := by
    have le := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ a) (by linarith : (a:ℝ) ≤ b) (k-1)
    have m := mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ a)
    have v := mul_le_mul_of_nonneg_right aa (show 0 ≤ (b:ℝ)^(k-1) by positivity)
    have ep (z : ℝ) : z^k = z * z^(k-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [ep (a:ℝ),ep (b:ℝ)]
    linarith
  calc
    _ ≤ (b:ℝ)^((k-1)*2) := pow_le_pow_right₀ hb (by omega)
    _ = _ := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) d 2

/-- No two distinct powers with a common exponent at least two fit in
a terminal interval shorter than half the square root. -/
theorem unique_power {n a b k : ℕ} {L : ℝ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (short : 4*L^2 ≤ (n:ℝ))
    (lo : (n:ℝ)-L < (a:ℝ)^k) (up : b^k ≤ n) (h : a ≤ b) : a = b := by
  by_contra ne
  have lt := lt_of_le_of_ne h ne
  have ha := power_spacing lt hk
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have aux : (b:ℝ)^k ≤ n := by exact_mod_cast up
  have opp : (a:ℝ)^k ≤ (b:ℝ)^k := by exact_mod_cast Nat.pow_le_pow_left h k
  have nonneg : 0 ≤ (b:ℝ)^k-(a:ℝ)^k := sub_nonneg.mpr opp
  have bound := pow_le_pow_left₀ nonneg (by linarith : (b:ℝ)^k - (a:ℝ)^k ≤ L) 2
  have mid : L ≤ (n:ℝ)/2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  linarith

/-- There is room for more short windows than possible exponents.
We only need the elementary comparison of the logarithm with powers. -/
private theorem log_room {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (((Nat.log 2 n + 1) * ⌈(n:ℝ)^δ⌉₊ : ℕ):ℝ) ≤ (n:ℝ)^(4*δ)/2 := by
  have lt : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have lim : Filter.Tendsto (fun n : ℕ => (n:ℝ)^δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_atTop hd).bound lt
  have hnlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [lim.eventually_ge_atTop 4,hnlog,Filter.eventually_ge_atTop 1]
    with n big logs hn
  let T := (n:ℝ)^δ
  have nn : 0 ≤ T := by unfold T; positivity
  have z : (4:ℝ) ≤ T := big
  have a : (Nat.log 2 n:ℝ) ≤ T := by
    have g := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 n))
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0) :
        (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ))
    rw [Real.log_pow] at g
    apply le_of_mul_le_mul_right _ lt
    apply g.trans
    change ‖Real.log (n:ℝ)‖ ≤ Real.log 2 * ‖T‖ at logs
    rw [Real.norm_of_nonneg nn, Real.norm_of_nonneg (Real.log_natCast_nonneg n),
      mul_comm] at logs
    exact logs
  have c : (⌈T⌉₊:ℝ) < T+1 := Nat.ceil_lt_add_one nn
  have e : (n:ℝ)^(4*δ) = T^4 := by
    unfold T
    rw [mul_comm,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast (by positivity)]
  rw [e,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change ((Nat.log 2 n:ℝ)+1) * (⌈T⌉₊:ℝ) ≤ T^4/2
  apply le_trans (show ((Nat.log 2 n:ℝ)+1) * (⌈T⌉₊:ℝ) ≤ (2*T)*(2*T) from
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have q : 8 ≤ T^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right q (sq_nonneg T)]

/-- Pack one prime power in each of log₂ n + 1 disjoint blocks.
If every exponent were at least two, two different blocks would use
the same exponent, contradicting the spacing of powers. -/
theorem blocks_prime {n D : ℕ} {L : ℝ} (hn : 1 ≤ n) (short : 4*L^2 ≤ (n:ℝ))
    (room : (((Nat.log 2 n+1)*D:ℕ):ℝ) ≤ L)
    (hit : ∀ i < Nat.log 2 n+1, ∃ q : ℕ, IsPrimePow q ∧
      n-(i+1)*D < q ∧ q ≤ n-i*D) :
    ∃ p : ℕ, p.Prime ∧ (n:ℝ)-L < (p:ℝ) ∧ p ≤ n := by
  classical
  let K := Nat.log 2 n+1
  have choice : ∀ i < K, ∃ a k : ℕ, a.Prime ∧ 0 < k ∧ n-(i+1)*D < a^k ∧ a^k ≤ n-i*D := by
    intro i hi
    obtain ⟨q,hq,low,up⟩ := hit i hi
    obtain ⟨a,k,prime,pos,rfl⟩ := (isPrimePow_nat_iff q).mp hq
    exact ⟨a,k,prime,pos,low,up⟩
  choose! a k ha hk low up using choice
  have upper (i : ℕ) (hi : i < K) : a i ^ k i ≤ n := (up i hi).trans (Nat.sub_le _ _)
  have lower (i : ℕ) (hi : i < K) : (n:ℝ)-L < (a i:ℝ)^k i := by
    have d : (((i+1)*D:ℕ):ℝ) ≤ L := le_trans
      (by exact_mod_cast Nat.mul_le_mul_right D hi : (((i+1)*D:ℕ):ℝ) ≤ ((K*D:ℕ):ℝ)) room
    have h' := low i hi
    have h : (n:ℝ) < ((i+1:ℕ):ℝ)*D+(a i:ℝ)^k i := by
      exact_mod_cast (by omega : n < (i+1)*D + a i ^ k i)
    rw [Nat.cast_mul] at d
    linarith
  by_contra none
  have k2 (i : ℕ) (hi : i < K) : 2 ≤ k i := by
    have h := hk i hi
    by_contra! h'
    have e : k i = 1 := by omega
    have l := lower i hi
    have r := upper i hi
    rw [e,pow_one] at l r
    exact none ⟨a i,ha i hi,l,r⟩
  have map : Set.MapsTo k (↑(range K)) (↑(Icc 1 (Nat.log 2 n))) := by
    intro i hi
    have h := mem_range.mp hi
    exact mem_Icc.mpr ⟨hk i h, Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left (ha i h).two_le _).trans (upper i h))⟩
  have lt : (Icc 1 (Nat.log 2 n)).card < (range K).card := by
    rw [Nat.card_Icc,card_range]
    unfold K
    omega
  have clash : ∀ i < K, ∀ j < K, i < j → k i ≠ k j := by
    intro i hi j hj hij eq
    have dis := lt_of_le_of_lt ((up j hj).trans
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right D hij) n)) (low i hi)
    have l := lower j hj
    rw [← eq] at l dis
    have base : a j < a i := by
      by_contra! h
      exact dis.not_ge (Nat.pow_le_pow_left h _)
    exact base.ne (unique_power hn (k2 i hi) short l (upper i hi) base.le)
  obtain ⟨i,hi,j,hj,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt map
  rcases ne.lt_or_gt with h|h
  · exact clash i (mem_range.mp hi) j (mem_range.mp hj) h e
  · exact clash j (mem_range.mp hj) i (mem_range.mp hi) h e.symm

/-- Requiring all sub-square-root exponents makes the prime-power
version equivalent to the genuine-prime version. This implication
does not use either correlation estimate. -/
theorem prime_window_iff :
    OMA.R_Erdos30_erdos_30_R1_H1_R3.H3 ↔
    ∀ ε : ℝ, 0 < ε → ε < (1:ℝ)/2 → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ (n:ℝ) - (n:ℝ)^ε < (p:ℝ) ∧ p ≤ n := by
  constructor
  · intro jumps ε he hhalf
    let δ := ε/4
    have hd : 0 < δ := by unfold δ; linarith
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (jumps δ hd (by unfold δ; linarith))
    filter_upwards [log_room hd,Filter.eventually_ge_atTop (2*N+1)] with n room hn
    let D := ⌈(n:ℝ)^δ⌉₊
    let L := (n:ℝ)^ε/2
    rw [show 4*δ = ε by unfold δ; ring] at room
    have one : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have nn : (0:ℝ) ≤ n := by positivity
    have short : 4*L^2 ≤ (n:ℝ) := by
      calc
        _ = ((n:ℝ)^ε)^2 := by unfold L; ring
        _ = (n:ℝ)^(ε*(2:ℕ)) := (Real.rpow_mul_natCast nn ε 2).symm
        _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le one (by push_cast; linarith)
        _ = _ := Real.rpow_one _
    have mid : L ≤ (n:ℝ)/2 := by
      unfold L
      have z := Real.rpow_le_rpow_of_exponent_le one (show ε ≤ 1 by linarith)
      rw [Real.rpow_one] at z
      linarith
    have hit : ∀ i < Nat.log 2 n+1, ∃ q : ℕ, IsPrimePow q ∧
        n-(i+1)*D < q ∧ q ≤ n-i*D := by
      intro i hi
      have fit : 2*((i+1)*D) ≤ n := by
        have le : (((i+1)*D:ℕ):ℝ) ≤ (((Nat.log 2 n+1)*D:ℕ):ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right D hi
        have h := (le.trans room).trans mid
        exact_mod_cast (show 2*(((i+1)*D:ℕ):ℝ) ≤ (n:ℝ) by linarith)
      rw [add_mul,one_mul] at fit
      let x := n-i*D
      have large : N ≤ x := by unfold x; omega
      have bound : (x:ℝ)^δ ≤ D := (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show x ≤ n from Nat.sub_le _ _)) hd.le).trans (Nat.le_ceil _)
      obtain ⟨q,hq,hx,up⟩ := (jump_iff (sub_le_self (x:ℝ) (by positivity : 0 ≤ (x:ℝ)^δ))).mp
        (hN x large)
      have a : x < q+D := by exact_mod_cast (by linarith : (x:ℝ) < q + (D:ℝ))
      refine ⟨q,hq,?_,up⟩
      rw [add_mul,one_mul]
      unfold x at a
      omega
    obtain ⟨p,pp,hp,le⟩ := blocks_prime (by omega : 1 ≤ n) short room hit
    refine ⟨p,pp,?_,le⟩
    unfold L at hp
    linarith [show 0 ≤ (n:ℝ)^ε by positivity]
  · intro primes ε he hhalf
    filter_upwards [primes ε he hhalf] with n h
    obtain ⟨p,pp,hp,up⟩ := h
    exact (jump_iff (sub_le_self (n:ℝ) (by positivity : 0 ≤ (n:ℝ)^ε))).mpr
      ⟨p,pp.isPrimePow,hp,up⟩

end

open Finset in
theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R3.H3 := by
  intro h₁ h₂ ε he half
  obtain ⟨k,hk⟩ := exists_nat_gt (max (5:ℝ) (8/ε))
  have k5 : 5 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk.le)
  have hke : 8 ≤ (k:ℝ)*ε := (div_le_iff₀ he).mp ((le_max_right _ _).trans hk.le)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
    (uniform_windows h₁ h₂ k5 (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [Filter.eventually_gt_atTop ((M+3)^k)] with n hn
  obtain ⟨t,big,ht,upper,fit⟩ := choose_scale he k5 hke M n hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : (n:ℝ)^ε ≤ n := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le one (show ε ≤ 1 by linarith))
  have h : t^4 ≤ n := by exact_mod_cast (fit.trans hn')
  let x := n-t^4
  have sm : x ∈ range (t^k) := mem_range.mpr (by
    have p : 0 < t^4 := pow_pos (by omega) _
    unfold x
    omega)
  have approx := hM t big x sm
  apply (jump_iff (sub_le_self (n:ℝ) (by positivity : 0 ≤ (n:ℝ)^ε))).mpr
  by_contra no
  have z : ∀ j ∈ range (t^4), ArithmeticFunction.vonMangoldt (x+j+1) - 1 = -1 := by
    intro j hj
    have le := mem_range.mp hj
    have gap : n - t^4 < x+j+1 := by unfold x; omega
    have l : (n:ℝ) - (n:ℝ)^ε < ↑(x+j+1) := by
      have v : (n:ℝ) - t^4 < ((x+j+1:ℕ):ℝ) := by
        simpa only [Nat.cast_sub h,Nat.cast_pow] using
          (show ((n-t^4:ℕ):ℝ) < ↑(x+j+1) by exact_mod_cast gap)
      linarith
    have mz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (show ¬ IsPrimePow (x+j+1) from fun p => no ⟨_,p,l,by unfold x; omega⟩)
    rw [mz,zero_sub]
  rw [sum_congr rfl z,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,mul_neg_one,
      abs_neg,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^4)] at approx
  linarith [show 0 ≤ (t:ℝ)^4 by positivity]

end OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1
