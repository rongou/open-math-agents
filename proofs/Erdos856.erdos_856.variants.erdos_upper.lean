import FormalConjectures.ErdosProblems.«856»

/-!
Proof. Let `P` be the primes up to `N`, `A` an admissible set, and count the representations `t = a * p`
with `a ∈ A`, `p ∈ P`. If `k` elements of `A` had such a representation of the same `t`, any two of them,
`a` and `b`, would satisfy `lcm a b = t`: the lcm is `a * m` with `m ∣ p`, and `m = 1` forces `b ∣ a`,
hence `p ∣ q`, hence `a = b`. So `(∑ 1/a) * (∑ 1/p) ≤ k * harmonic (N ^ 2)`. The Euler product over
smooth numbers and `(1 - 1/p)⁻¹ ≤ exp (2/p)` give `log (log N) ≤ 2 * ∑ 1/p`.

Reused from the incumbent proof: the whole strategy, namely counting representations as a product of a
member of the set and a prime, the fibre bound `≤ k` from the equal-lcm condition by taking a `k`-subset
of a larger fibre, the bound by `k * harmonic (N ^ 2)` and `harmonic (N ^ 2) ≤ 1 + 2 log N`, the lower
bound `log log N ≤ 2 * ∑ 1/p` through `log N ≤ harmonic N ≤ ∏ (1 - 1/p)⁻¹` (Euler product over smooth
numbers) with `1/p ≤ 1/2`, the constant `6 * k`, and the final combination.
New here: fibres are subsets of `A` (double sum swapped with `sum_comm'`) instead of sets of pairs, the
divisibility proof of `lcm a b = t`, the geometric-series form of the Euler product with indicator sums,
the exponential comparison instead of summing logarithms, and `Real.sSup_le`.
-/

open Finset Nat Filter Real

theorem OMA.solution : type_of% @Erdos856.erdos_856.variants.erdos_upper := by
  intro k hk
  refine ⟨6 * k, by positivity, ?_⟩
  filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0] with N (h : 0 < log (log N))
  have l := (log_pos_iff (log_natCast_nonneg N)).1 h
  have H (n : ℕ) : ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ = harmonic n := by simp [harmonic_eq_sum_Icc]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨A, B, F, rfl⟩
  let P := (N + 1).primesBelow
  have r {p} (u : p ∈ P) : p.Prime := prime_of_mem_primesBelow u
  have o {a} (x : a ∈ A) := mem_Icc.1 (B x)
  have e : log (log N) ≤ 2 * ∑ p ∈ P, (p : ℝ)⁻¹ := by
    have u (p : ℕ) (hp : p.Prime) : (p : ℝ)⁻¹ ≤ 1 / 2 := one_div (2 : ℝ) ▸ inv_anti₀ two_pos (mod_cast hp.two_le)
    have s := sum_le_hasSum (Icc 1 N) (fun n _ => Set.indicator_nonneg (fun m _ => inv_nonneg.2 m.cast_nonneg) n)
      (hasSum_subtype_iff_indicator.1 (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
        (f := ⟨⟨fun n : ℕ => (n : ℝ)⁻¹, by simp⟩, by simp [mul_comm]⟩)
        (fun hp => by simpa using (u _ hp).trans_lt one_half_lt_one) (N + 1)).2)
    rw [sum_congr rfl fun n hn => Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (by grind) (by grind)) _] at s
    rw [log_le_iff_le_exp (by linarith), mul_sum, exp_sum]
    have t := log_le_harmonic_floor N N.cast_nonneg
    rw [Nat.floor_natCast, ← H] at t
    refine t.trans (s.trans (prod_le_prod (fun p hp => ?_) fun p hp => ?_)) <;>
    have := u p (r hp)
    · simp; linarith
    · simp
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [add_one_le_exp (2 * (p : ℝ)⁻¹), inv_nonneg.2 (p.cast_nonneg (α := ℝ))]
  have d : (∑ a ∈ A, (a : ℝ)⁻¹) * ∑ p ∈ P, (p : ℝ)⁻¹ ≤ k * harmonic (N ^ 2) := by
    rw [← H, sum_mul_sum, mul_sum]
    calc
      _ = ∑ a ∈ A, ∑ t ∈ P.image (a * ·), (t : ℝ)⁻¹ := sum_congr rfl fun a x => by
        rw [sum_image fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left (o x).1]
        simp [mul_comm]
      _ = ∑ t ∈ Icc 1 (N ^ 2), ∑ a ∈ A with t ∈ P.image (a * ·), (t : ℝ)⁻¹ := sum_comm' fun a t => by
        simp only [mem_filter, mem_Icc, mem_image, P, mem_primesBelow]
        refine ⟨fun ⟨x, p, u, e⟩ => ⟨⟨x, p, u, e⟩, ?_⟩, (·.1)⟩
        have := o x
        have := u.2.pos
        constructor <;> nlinarith
      _ ≤ _ := sum_le_sum fun t _ => by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        by_contra! g
        obtain ⟨S, i, c⟩ := exists_subset_card_eq g.le
        refine F ⟨S, i.trans (filter_subset ..), c, t, fun a y b z n => ?_⟩
        obtain ⟨x, p, u, rfl⟩ := by simpa using i y
        obtain ⟨y, q, v, w⟩ := by simpa using i z
        obtain ⟨m, z⟩ := Nat.dvd_lcm_left a b
        obtain rfl | rfl := (Nat.dvd_prime (r u)).1 (Nat.dvd_of_mul_dvd_mul_left (o x).1 (z ▸ Nat.lcm_dvd ⟨p, rfl⟩ ⟨q, w.symm⟩))
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq (r u) (r v)).1 (Nat.dvd_of_mul_dvd_mul_left (o y).1 (w ▸ mul_dvd_mul_right (a.mul_one ▸ z ▸ Nat.dvd_lcm_right a b) p))
          cases n (Nat.eq_of_mul_eq_mul_right (r u).pos w.symm)
        · exact z
  have b := harmonic_le_one_add_log (N ^ 2)
  push_cast [Real.log_pow] at b
  rw [← mul_div_assoc, le_div_iff₀ h]
  grw [e, mul_left_comm, d, b]
  nlinarith [k.cast_nonneg (α := ℝ)]
