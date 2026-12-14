import FormalConjectures.Wikipedia.CramerConjecture
import Mathlib.Tactic

-- Credit: @Ethant35

/-!
# Cramér gaps from two independent sieve moments

Write X = 2^(5k). The first test uses only residue information at divisors up to
4 X^(2/5). The second uses products of two primes, each at most 16 X^(3/5),
and residues at divisors up to k. Neither test counts primes of size X.

In a window let U count integers coprime to k!, R count those coprime to
the larger factorial, and B count distinct products of two primes in the
specified range. The common reference level is
  D = floor(2 floor(log₂ k) U / (7k)).
The two sums are exponential moments of D - R and B - D. The shift by the
window width keeps the exponents natural. The independent widths need
not agree. Tiling at a common multiple combines the tests without rounding
loss, and gives a quantitative surplus even before passing to gaps.

The factor 2/7 places the reference level between the two expected
densities. This is only motivation. Both moment bounds remain open.
The general tiling lemma works with any common reference weight.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_R3

open Finset Filter

/-- Lower tail for sieving by divisors up to 2^(2k+2). -/
def H1 : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ᶠ k : ℕ in atTop,
    let w := a * k^2
    let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
    let G (z : ℕ) := if z.Coprime (2^(2*k+2)).factorial then 7*k else 0
    (∑ x ∈ Icc (2^(5*k)) (2^(5*k+6)),
      (2 : ℕ) ^ (w + (∑ z ∈ Ioc x (x+w), F z) / (7*k) -
        (∑ z ∈ Ioc x (x+w), G z) / (7*k))) < 2^w

/-- Upper tail for products of primes between 2^(2k+2) and 2^(3k+4). -/
def H2 : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ k : ℕ in atTop,
    let w := b * k^2
    let P := (Ioc (2^(2*k+2)) (2^(3*k+4))).filter Nat.Prime
    let Q := (P ×ˢ P).image fun t => t.1 * t.2
    let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
    let B (z : ℕ) := if z ∈ Q then 7*k else 0
    (∑ x ∈ Icc (2^(5*k)) (2^(5*k+6)),
      (2 : ℕ) ^ (w + (∑ z ∈ Ioc x (x+w), B z) / (7*k) -
        (∑ z ∈ Ioc x (x+w), F z) / (7*k))) < 2^w

/-- A strict exponential budget at one width yields an additive
surplus for every tile, hence for every integral multiple of that width. -/
lemma tile_budget {L U w d x : ℕ} (f g : ℕ → ℕ)
    (h : (∑ y ∈ Icc L U,
        (2 : ℕ) ^ (w + (∑ z ∈ Ioc y (y+w), f z) / d -
          (∑ z ∈ Ioc y (y+w), g z) / d)) < 2^w)
    (hl : L ≤ x) (m : ℕ) (hu : x + m*w ≤ U) :
    (∑ z ∈ Ioc x (x+m*w), f z) + m ≤ ∑ z ∈ Ioc x (x+m*w), g z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc x (m*w) w] at hu ⊢
    have hu' : x + m*w ≤ U := by omega
    have ht : (2 : ℕ) ^ (w + (∑ z ∈ Ioc (x+m*w) (x+m*w+w), f z) / d -
        (∑ z ∈ Ioc (x+m*w) (x+m*w+w), g z) / d) < 2^w :=
      lt_of_le_of_lt (single_le_sum (f := fun y => (2 : ℕ) ^ (w +
        (∑ z ∈ Ioc y (y+w), f z) / d - (∑ z ∈ Ioc y (y+w), g z) / d))
        (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨by omega, hu'⟩)) h
    have he : (∑ z ∈ Ioc (x+m*w) (x+m*w+w), f z) / d <
        (∑ z ∈ Ioc (x+m*w) (x+m*w+w), g z) / d := by
      by_contra! hn
      exact ht.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
    have hc := Nat.lt_of_div_lt_div he
    have hx : x ≤ x + m*w := by omega
    have hy : x + m*w ≤ x + m*w + w := by omega
    rw [← sum_Ioc_consecutive f hx hy, ← sum_Ioc_consecutive g hx hy]
    specialize ih hu'
    omega

lemma rough_divisor {z y p : ℕ} (hc : z.Coprime y.factorial)
    (hp : p.Prime) (hd : p ∣ z) : y < p := by
  by_contra! h
  exact hp.ne_one ((hc.of_dvd_left hd).eq_one_of_dvd (hp.dvd_factorial.mpr h))

/-- Below the cube of the sieve cutoff, any remaining composite is
a product of two primes. The extra bound y*t bounds both factors by t. -/
lemma rough_composite {z y t : ℕ} (hz : 1 < z) (hub : z ≤ y*t)
    (ht : t ≤ y^2) (hc : z.Coprime y.factorial) (hn : ¬z.Prime) :
    ∃ p ∈ (Ioc y t).filter Nat.Prime, ∃ q ∈ (Ioc y t).filter Nat.Prime, p*q = z := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
  have hpy := rough_divisor hc hp hpd
  obtain ⟨q, he⟩ := hpd
  have hqn : q ≠ 1 := by
    intro h
    rw [h, mul_one] at he
    exact hn (he.symm ▸ hp)
  have hq0 : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, mul_zero] at he
    omega
  have hqd : q ∣ z := ⟨p, by rw [he, mul_comm]⟩
  have hqt : q < t := by
    apply Nat.lt_of_mul_lt_mul_left (a := y)
    exact (Nat.mul_lt_mul_of_pos_right hpy hq0).trans_le (he ▸ hub)
  have hq : q.Prime := by
    by_contra h
    have hm := Nat.minFac_prime hqn
    have hy := rough_divisor hc hm ((Nat.minFac_dvd q).trans hqd)
    exact (hqt.trans_le ht).not_ge
      ((Nat.pow_le_pow_left hy.le 2).trans (Nat.minFac_sq_le_self hq0 h))
  have hqy := rough_divisor hc hq hqd
  have hpt : p < t := by
    apply Nat.lt_of_mul_lt_mul_left (a := y)
    apply (Nat.mul_lt_mul_of_pos_right hqy hp.pos).trans_le
    rw [mul_comm q, ← he]
    exact hub
  exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpy, hpt.le⟩, hp⟩,
    q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqy, hqt.le⟩, hq⟩, he.symm⟩

/-- A general transference statement. The reference weight can be arbitrary,
the tile widths can differ, and no common error term is required. -/
lemma prime_by_tiling {L U y t d x w v a b : ℕ} (F : ℕ → ℕ)
    (hG : (∑ r ∈ Icc L U, (2 : ℕ) ^ (w + (∑ z ∈ Ioc r (r+w), F z) / d -
      (∑ z ∈ Ioc r (r+w), if z.Coprime y.factorial then d else 0) / d)) < 2^w)
    (hB : let P := (Ioc y t).filter Nat.Prime
          let Q := (P ×ˢ P).image fun u => u.1 * u.2
          (∑ r ∈ Icc L U, (2 : ℕ) ^ (v +
            (∑ z ∈ Ioc r (r+v), if z ∈ Q then d else 0) / d -
            (∑ z ∈ Ioc r (r+v), F z) / d)) < 2^v)
    (hx : 1 ≤ x) (hl : L ≤ x) (hu : x + b*w ≤ U) (ht : t ≤ y^2) (hm : U ≤ y*t)
    (he : a*v = b*w) (ha : 0 < a) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + b*w := by
  let P := (Ioc y t).filter Nat.Prime
  let Q := (P ×ˢ P).image fun u => u.1 * u.2
  let G := fun z : ℕ => if z.Coprime y.factorial then d else 0
  let B := fun z : ℕ => if z ∈ Q then d else 0
  have h₁ := tile_budget (w := w) (d := d) F G hG hl b hu
  have h₂ := tile_budget (w := v) (d := d) B F hB hl a (by rwa [he])
  rw [he] at h₂
  by_contra! h
  have hle : (∑ z ∈ Ioc x (x+b*w), G z) ≤ ∑ z ∈ Ioc x (x+b*w), B z := by
    refine sum_le_sum fun z hz => ?_
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hz
    have hn : ¬ z.Prime := fun hp => (h z hp hlo).not_ge hhi
    dsimp [G, B]
    split_ifs with hc hb
    · exact le_rfl
    · obtain ⟨p, hp, q, hq, hpq⟩ :=
        rough_composite (hx.trans_lt hlo) (hhi.trans (hu.trans hm)) ht hc hn
      exact (hb (mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩, hpq⟩)).elim
    all_goals exact Nat.zero_le _
  omega

/-- Leave enough room to concatenate windows, including near a block endpoint. -/
lemma tile_space {k a b x : ℕ} (hc : a*b ≤ k)
    (hx : x < 2^(5*k+5)) : x + b*(a*k^2) ≤ 2^(5*k+6) := by
  have hk : k ≤ 2^k := Nat.lt_two_pow_self.le
  have he : b*(a*k^2) ≤ 2^(5*k+5) := by
    calc
      b*(a*k^2) = (a*b)*k^2 := by ring
      _ ≤ 2^k * (2^k)^2 := Nat.mul_le_mul (hc.trans hk) (Nat.pow_le_pow_left hk 2)
      _ = 2^(k+k*2) := by rw [pow_add, pow_mul]
      _ ≤ 2^(5*k+5) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 5*k+6 = 5*k+5+1 by omega, pow_succ (2 : ℕ) (5*k+5)]
  omega

lemma log_step {p k : ℕ} (hp : 32^k ≤ p) : (k : ℝ) ≤ Real.log p := by
  have h₁ : 1 ≤ Real.log 32 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  calc
    (k : ℝ) ≤ k * Real.log 32 := le_mul_of_one_le_right (by positivity) h₁
    _ = Real.log ((32 : ℝ)^k) := (Real.log_pow _ _).symm
    _ ≤ Real.log p := Real.log_le_log (by positivity) (by exact_mod_cast hp)

-- Related result for the next prime (here using strict monotonicity directly).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/CramerConjecture.cramer_conjecture.R2.H2.R1.H1.lean#L22-L30 (via LTS Wiki)
/-- Any prime in the open-closed interval bounds the next gap. -/
lemma gap_from_window {n w : ℕ}
    (h : ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime n < q ∧ q ≤ Nat.nth Nat.Prime n + w) :
    primeGap n ≤ w := by
  obtain ⟨q, hq, hlo, hhi⟩ := h
  have hq' := Nat.nth_count (p := Nat.Prime) hq
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi : n < Nat.count Nat.Prime q := hmono.lt_iff_lt.mp (hq'.symm ▸ hlo)
  have hs : Nat.nth Nat.Prime (n+1) ≤ q := (hmono.monotone hi).trans_eq hq'
  unfold primeGap
  omega

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture := by
  rintro ⟨a, ha, h₁⟩ ⟨b, hb, h₂⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (h₁.and (h₂.and (eventually_ge_atTop (a*b))))
  refine Asymptotics.IsBigO.of_bound ((b : ℝ) * a) ?_
  filter_upwards [eventually_ge_atTop (32^K)] with n hn
  let p := Nat.nth Nat.Prime n
  let k := Nat.log 32 p
  have hp : p.Prime := Nat.prime_nth_prime n
  have hpn : n ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (hn.trans hpn)
  obtain ⟨hG, hB, hc⟩ := hK k hk
  have hl : 32^k ≤ p := Nat.pow_log_le_self _ hp.ne_zero
  have hlow : 2^(5*k) ≤ p := by rw [pow_mul]; exact hl
  have hhigh : p < 2^(5*k+5) := by
    rw [show 5*k+5 = 5*(k+1) by ring, pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 32) p
  have ht : 2^(3*k+4) ≤ (2^(2*k+2) : ℕ)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 2^(5*k+6) ≤ (2 : ℕ)^(2*k+2)*2^(3*k+4) := by
    rw [← pow_add, show 2*k+2+(3*k+4) = 5*k+6 by omega]
  have h := prime_by_tiling (w := a*k^2) (v := b*k^2) (a := a) (d := 7*k)
    (fun z : ℕ => if z.Coprime k.factorial then 2 * Nat.log 2 k else 0)
    hG hB hp.pos hlow (tile_space hc hhigh) ht hm (by ring) ha
  have hg : (primeGap n : ℝ) ≤ (b : ℝ)*(a*(k : ℝ)^2) := by
    exact_mod_cast gap_from_window (n := n) h
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact hg.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (log_step hl) 2)
      (by positivity)) (by positivity))

end OMA.R_CramerConjecture_cramer_conjecture_R3
