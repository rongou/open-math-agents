import OMAReductions.R_Green45_green_45_R1
import Mathlib

/-!
# Choosing the small-prime residue classes for Green 45

For a parameter t between zero and one, put weight t^c on an integer
covered c times. Averaging over the residues of each new prime gives a
choice for which total weight is at most the old total times 1-(1-t)/p.
A finite Euler-product bound supplies the required sum of prime reciprocals.
The reduction is by @green-notes.
-/

namespace SmallPrimeCover

open Finset Filter Real
open scoped Topology

private def hits (P : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  (P.filter (fun p => a p % p = m % p)).card

private noncomputable def potential (t : ℝ) (S P : Finset ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑ m ∈ S, t ^ hits P a m

private theorem hits_insert_update {P : Finset ℕ} {a : ℕ → ℕ} {p r m : ℕ}
    (hp : p ∉ P) (hr : r < p) :
    hits (insert p P) (Function.update a p r) m = hits P a m + if m % p = r then 1 else 0 := by
  have unchanged : P.filter (fun q => Function.update a p r q % q = m % q) =
      P.filter (fun q => a q % q = m % q) := by
    apply filter_congr
    intro q hq
    have hqp : q ≠ p := fun h => hp (by simpa [h] using hq)
    rw [Function.update_of_ne hqp]
  unfold hits
  rw [filter_insert, unchanged, Function.update_self, Nat.mod_eq_of_lt hr]
  by_cases h : m % p = r
  · rw [if_pos h.symm, if_pos h, card_insert_of_notMem (fun hm => hp (mem_filter.mp hm).1)]
  · rw [if_neg (Ne.symm h), if_neg h, add_zero]

private theorem potential_update {t : ℝ} {S P : Finset ℕ} {a : ℕ → ℕ} {p r : ℕ}
    (hp : p ∉ P) (hr : r < p) :
    potential t S (insert p P) (Function.update a p r) =
      potential t S P a - (1-t) * ∑ m ∈ S.filter (fun m => m % p = r), t ^ hits P a m := by
  unfold potential
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [hits_insert_update hp hr]
  by_cases h : m % p = r
  · simp only [if_pos h, pow_succ]
    ring
  · simp [h]

private theorem has_heavy_residue (p : ℕ) (hp : 0 < p) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∃ r < p, (∑ m ∈ S, w m) / p ≤ ∑ m ∈ S.filter (fun m => m % p = r), w m := by
  have fibers (m : ℕ) (_ : m ∈ S) : m % p ∈ range p := mem_range.mpr (Nat.mod_lt _ hp)
  have part := sum_fiberwise_of_maps_to fibers w
  by_contra! none
  have hl : (∑ r ∈ range p, ∑ m ∈ S.filter (fun m => m % p = r), w m) <
      ∑ r ∈ range p, (∑ m ∈ S, w m) / p := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hp.ne')
    intro i hi
    exact none i (mem_range.mp hi)
  rw [part, sum_const, card_range, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hp.ne')] at hl
  exact (lt_irrefl _ hl)

private theorem good_residues (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (S P : Finset ℕ) :
    (∀ p ∈ P, p.Prime) → ∃ a : ℕ → ℕ,
      potential t S P a ≤ S.card * ∏ p ∈ P, (1 - (1-t)/(p:ℝ)) := by
  induction P using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 0, ?_⟩
    have no_hits (m : ℕ) : hits ∅ (fun _ => 0) m = 0 := by
      unfold hits
      rw [Finset.filter_empty, Finset.card_empty]
    simp [potential, no_hits]
  | insert p P hp ih =>
    intro primes
    have prime := primes p (mem_insert_self ..)
    obtain ⟨a, ha⟩ := ih (fun q hq => primes q (mem_insert_of_mem hq))
    obtain ⟨r, hr, heavy⟩ := has_heavy_residue p prime.pos S (fun m => t ^ hits P a m)
    refine ⟨Function.update a p r, ?_⟩
    have fac : 0 ≤ 1 - (1-t)/(p:ℝ) := by
      have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast prime.one_lt.le
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    rw [potential_update hp hr, prod_insert hp]
    calc
      _ ≤ potential t S P a - (1-t) * (potential t S P a / p) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left heavy (sub_nonneg.mpr t1)) _
      _ = potential t S P a * (1-(1-t)/(p:ℝ)) := by ring
      _ ≤ (S.card * ∏ q ∈ P, (1-(1-t)/(q:ℝ))) * (1-(1-t)/(p:ℝ)) := mul_le_mul_of_nonneg_right ha fac
      _ = _ := by ring

private noncomputable def reciprocal : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, mul_comm]

private theorem harmonic_le_prime_product (X : ℕ) :
    (harmonic X : ℝ) ≤ ∏ p ∈ X.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have contract {p : ℕ} (hp : p.Prime) : ‖reciprocal p‖ < 1 := by
    have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    change |(p : ℝ)⁻¹| < 1
    rw [abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ h
  have summation := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := reciprocal) (fun hp => contract hp) (X+1)).2
  let e : (Icc 1 X) ↪ (X+1).smoothNumbers :=
    ⟨fun k => ⟨k.val, Nat.mem_smoothNumbers_iff_forall_le.mpr
      ⟨by have := (mem_Icc.mp k.property).1; omega,
        fun p hpk _ _ => by have := (mem_Icc.mp k.property).2; omega⟩⟩,
      fun a b eq => Subtype.ext (congrArg (fun v : (X+1).smoothNumbers => v.val) eq)⟩
  let S := (Icc 1 X).attach.map e
  have hsum := summation.summable.sum_le_tsum S (fun m _ => (show 0 ≤ reciprocal m.val from
    (show 0 ≤ (m.val : ℝ)⁻¹ by positivity)))
  rw [summation.tsum_eq] at hsum
  have total : (∑ i ∈ S, reciprocal i.val) = ∑ i ∈ Icc 1 X, (i : ℝ)⁻¹ := by
    rw [show S = (Icc 1 X).attach.map e from rfl, Finset.sum_map]
    change (∑ i ∈ (Icc 1 X).attach, (i.val : ℝ)⁻¹) = _
    exact Finset.sum_attach (Icc 1 X) (fun i : ℕ => (i : ℝ)⁻¹)
  rw [total] at hsum
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simpa [reciprocal, Nat.primesLE] using hsum

private noncomputable def squareTail : ℝ := ∑' n : ℕ, (2 : ℝ) / (n : ℝ)^2

private theorem squareTail_nonneg : 0 ≤ squareTail := tsum_nonneg (fun n => by positivity)

private theorem reciprocal_sum (X : ℕ) (hX : 1 ≤ X) :
    Real.log (Real.log (X + 1 : ℕ)) ≤ squareTail + ∑ p ∈ X.primesLE, (p : ℝ)⁻¹ := by
  have hx : 1 < ((X + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < X+1 by omega)
  have low : Real.log (Real.log (X + 1 : ℕ)) ≤
      Real.log (∏ p ∈ X.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) :=
    Real.log_le_log (Real.log_pos hx) ((log_add_one_le_harmonic X).trans (harmonic_le_prime_product X))
  have pos (p : ℕ) (hp : p ∈ X.primesLE) : 0 < 1 - (p : ℝ)⁻¹ := by
    have prime := (Nat.mem_primesLE.mp hp).2
    apply sub_pos.mpr (inv_lt_one_of_one_lt₀ _)
    exact_mod_cast prime.one_lt
  rw [Real.log_prod (fun p hp => (inv_pos.mpr (pos p hp)).ne')] at low
  have each (p : ℕ) (hp : p ∈ X.primesLE) :
      Real.log (1 - (p : ℝ)⁻¹)⁻¹ ≤ (p : ℝ)⁻¹ + 2 / (p : ℝ)^2 := by
    have two : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have p0 : 0 < (p : ℝ) := by linarith
    have p1 : 0 < (p : ℝ) - 1 := by linarith
    apply (Real.log_le_sub_one_of_pos (inv_pos.mpr (pos p hp))).trans
    have he : (1 - (p : ℝ)⁻¹)⁻¹ - 1 = (p : ℝ)⁻¹ + (1 / ((p : ℝ) * (p - 1))) := by
      have h : 1 - (p : ℝ)⁻¹ = (p-1)/p := by field_simp
      rw [h, inv_div]
      field_simp [p0.ne', p1.ne']
      ring
    have hm : (p : ℝ)^2 ≤ 2 * ((p : ℝ) * (p - 1)) := by nlinarith [mul_nonneg p0.le (sub_nonneg.mpr two)]
    rw [he]
    have rem : 1 / ((p : ℝ) * (p - 1)) ≤ 2 / (p : ℝ)^2 :=
      (div_le_div_iff₀ (mul_pos p0 p1) (by positivity)).mpr (by simpa only [one_mul] using hm)
    exact add_le_add (le_refl _) rem
  have summable : Summable (fun p : ℕ => (2 : ℝ) / (p : ℝ)^2) := by
    simpa only [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (2 : ℝ)
  calc
    _ ≤ ∑ p ∈ X.primesLE, Real.log (1 - (p : ℝ)⁻¹)⁻¹ := low
    _ ≤ ∑ p ∈ X.primesLE, ((p : ℝ)⁻¹ + 2 / (p : ℝ)^2) := sum_le_sum each
    _ ≤ _ := by
      rw [sum_add_distrib, add_comm]
      exact add_le_add_left (summable.sum_le_tsum _ fun _ _ => by positivity) _

private theorem small_prime_mass (N : ℕ) (hn : 2 ≤ N) :
    Real.log (Real.log (N : ℝ)) - (squareTail + Real.log 2) ≤
      ∑ p ∈ N.sqrt.primesLE, (p : ℝ)⁻¹ := by
  have hn1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hs : (N : ℝ) ≤ ((N.sqrt + 1 : ℕ) : ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' N).le
  have hlog := Real.log_le_log (show 0 < (N : ℝ) by linarith) hs
  rw [Real.log_pow] at hlog
  have half : Real.log (N : ℝ) / 2 ≤ Real.log (N.sqrt + 1 : ℕ) := by
    norm_num at hlog ⊢
    linarith only [hlog]
  have h := Real.log_le_log (by have := Real.log_pos hn1; positivity) half
  rw [Real.log_div (Real.log_pos hn1).ne' (by norm_num)] at h
  have := reciprocal_sum N.sqrt (Nat.le_sqrt.mpr (by omega))
  linarith only [h, this]

private noncomputable def thresholdConstant : ℝ := Real.exp (squareTail + Real.log 2 + 1)

private theorem small_prime_product (N : ℕ) (hn : 2 ≤ N)
    (hL : 1 ≤ Real.log (Real.log (N : ℝ))) :
    (∏ p ∈ N.sqrt.primesLE, (1 - (1- (Real.log (Real.log (N : ℝ)))⁻¹)/(p : ℝ))) ≤
      thresholdConstant / Real.log (N : ℝ) := by
  let L := Real.log (Real.log (N : ℝ))
  let C := squareTail + Real.log 2
  let P := N.sqrt.primesLE
  let t := L⁻¹
  have Lp : 0 < L := zero_lt_one.trans_le hL
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := inv_le_one_of_one_le₀ hL
  have C0 : 0 ≤ C := add_nonneg squareTail_nonneg (Real.log_nonneg (by norm_num))
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmass : L - C ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := small_prime_mass N hn
  have htL : t * L = 1 := inv_mul_cancel₀ Lp.ne'
  change (∏ p ∈ P, (1 - (1-t)/(p:ℝ))) ≤ thresholdConstant / Real.log (N : ℝ)
  calc
    _ ≤ ∏ p ∈ P, Real.exp ((t-1)*(p:ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · intro p hp
        have p1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
      · intro p _
        have h : 1 - (1-t)/(p:ℝ) = (t-1)*(p:ℝ)⁻¹ + 1 := by
          rw [div_eq_mul_inv]
          ring
        rw [h]
        exact Real.add_one_le_exp _
    _ = Real.exp ((t-1) * ∑ p ∈ P, (p:ℝ)⁻¹) := by rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp (C + 1 - L) := by
      apply Real.exp_le_exp.mpr
      have bound := mul_le_mul_of_nonpos_left hmass (show t-1 ≤ 0 by linarith)
      nlinarith only [bound, htL, mul_nonneg t0 C0]
    _ = thresholdConstant / Real.log (N : ℝ) := by rw [Real.exp_sub, show Real.exp L = Real.log (N : ℝ) from Real.exp_log hlog]; rfl

private theorem deficit_le_weight (L : ℝ) (hL : 1 ≤ L) (c : ℕ) :
    ((10-c : ℕ) : ℝ) ≤ 10 * L^9 * L⁻¹^c := by
  have Lp : 0 < L := zero_lt_one.trans_le hL
  by_cases h : 10 ≤ c
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    positivity
  · have ht1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    have powBound : L⁻¹^9 ≤ L⁻¹^c := pow_le_pow_of_le_one (by positivity) ht1 (by omega)
    have one : L^9 * L⁻¹^9 = 1 := by rw [← mul_pow, mul_inv_cancel₀ Lp.ne', one_pow]
    have mult := mul_le_mul_of_nonneg_left powBound (show 0 ≤ L^9 by positivity)
    rw [one] at mult
    have cast : ((10-c : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (Nat.sub_le 10 c)
    calc
      _ ≤ 10 := cast
      _ ≤ 10 * (L^9 * L⁻¹^c) := by linarith only [mult]
      _ = _ := by ring

theorem small_primes_cover : OMA.R_Green45_green_45_R1.H2 := by
  have Llimit : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, Llimit.eventually_ge_atTop (max 1 (10*thresholdConstant))] with n hn hlarge
  let L := Real.log (Real.log (n : ℝ))
  let S := Icc 1 n
  let P := n.sqrt.primesLE
  have L1 : 1 ≤ L := (le_max_left _ _).trans hlarge
  have Llarge : 10 * thresholdConstant ≤ L := (le_max_right _ _).trans hlarge
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn.trans_lt' (by decide : 1 < 2))
  obtain ⟨a, ha⟩ := good_residues L⁻¹ (by positivity) (inv_le_one_of_one_le₀ L1) S P
    (fun p hp => (Nat.mem_primesLE.mp hp).2)
  refine ⟨a, ?_⟩
  have card_eq (m : ℕ) : ((Icc 1 (Nat.sqrt n)).filter (fun p => p.Prime ∧ a p ≡ m [MOD p])).card =
      hits P a m := by
    unfold hits
    apply congrArg Finset.card
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
    dsimp only [P, Nat.ModEq]
    rw [Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hle⟩, hp, hm⟩
      exact ⟨⟨hle, hp⟩, hm⟩
    · rintro ⟨⟨hle, hp⟩, hm⟩
      exact ⟨⟨hp.pos, hle⟩, hp, hm⟩
  simp_rw [card_eq]
  change ((∑ m ∈ S, (10 - hits P a m) : ℕ) : ℝ) ≤ (n : ℝ)*L^10/Real.log n
  have hcard : S.card = n := by simp [S, Nat.card_Icc]
  have hscore : potential L⁻¹ S P a ≤ (n : ℝ)*thresholdConstant/Real.log n := by
    rw [hcard] at ha
    have b := mul_le_mul_of_nonneg_left (small_prime_product n hn L1) (show 0 ≤ (n : ℝ) by positivity)
    rw [← mul_div_assoc] at b
    exact ha.trans b
  push_cast only [Nat.cast_sum]
  calc
    _ ≤ 10*L^9*potential L⁻¹ S P a := by
      unfold potential
      rw [mul_sum]
      exact sum_le_sum (fun m _ => deficit_le_weight L L1 (hits P a m))
    _ ≤ 10*L^9*((n : ℝ)*thresholdConstant/Real.log n) :=
      mul_le_mul_of_nonneg_left hscore (by positivity)
    _ = ((n : ℝ)*L^9)*(10*thresholdConstant)/Real.log n := by ring
    _ ≤ ((n : ℝ)*L^9)*L/Real.log n := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left Llarge (by positivity)) hlog.le
    _ = _ := by ring

end SmallPrimeCover

theorem OMA.solution : OMA.R_Green45_green_45_R1.H2 := SmallPrimeCover.small_primes_cover
