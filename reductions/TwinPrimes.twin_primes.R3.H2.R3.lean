import OMAReductions.R_TwinPrimes_twin_primes_R3
import Mathlib

-- Credit: @mattdax

/-
# A quadratic cutoff and squarefree products with two or three prime factors

Write L = log x. For p prime in (x,2x] put m = p+2 and
Q(m,t) = ∑_{d|m} μ(d) max(t-log d,0)². We use the exact center
t = log m / 2 after removing factors below a small fixed power of x.

H1 bounds the full smoothed sum, averaging Q on [e-w,e] below L/2.
H2 permits passage to the exact center on rough squarefree shifts
with a small error. It reserves a fixed multiple of the tenth-root
candidate count. H3 controls all the terms with four or more factors.

H4 is the open bound on the two- and three-factor terms alone. It
would suffice to use 1.24 for c. On shifts m = qr with q,r distinct
primes, Q at the center equals log q times log r. For m prime the
weight equals (log m)²/4. The proof sums a local comparison of the
two counts by halving the upper endpoint.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R3
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/-- Smoothed quadratic mean over primes, with no restriction on p+2. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let P := (Ioc x (2*x)).filter Nat.Prime
    let w := Real.sqrt (Real.log x)
    let e := Real.log x/2 - (Real.log x)^((400:ℝ)⁻¹)
    let F := fun y : ℝ => (max y 0)^3 - (max (y-w) 0)^3
    let M := ∑ p ∈ P, Real.log p *
      ((∑ d ∈ (p+2).divisors, (μ d:ℝ) * F (e-Real.log d)) / (3*w))
    1.32003 * (x*Real.log x) < M

/-- Small prime factors, repeated factors and the change of cutoff. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b D : ℝ, 0 < b ∧ 0 < D ∧
    ∀ u ∈ Set.Ioc (0:ℝ) b, ∀ᶠ x : ℕ in atTop,
      let A := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
        2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
      let P := (Ioc x (2*x)).filter Nat.Prime
      let w := Real.sqrt (Real.log x)
      let e := Real.log x/2 - (Real.log x)^((400:ℝ)⁻¹)
      let F := fun y : ℝ => (max y 0)^3 - (max (y-w) 0)^3
      let M := ∑ p ∈ P, Real.log p *
        ((∑ d ∈ (p+2).divisors, (μ d:ℝ) * F (e-Real.log d)) / (3*w))
      let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
        ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
      let G := fun p : ℕ => Real.log p *
        ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
      M + D * (A.card * Real.log x^3) ≤ (∑ p ∈ B, G p) + ε * (x*Real.log x)

/-- Signed upper estimate for the remaining factor counts at fixed roughness. -/
def H3 : Prop :=
  ∀ u : ℝ, 0 < u → ∀ᶠ x : ℕ in atTop,
    let P := (Ioc x (2*x)).filter Nat.Prime
    let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
      ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
    let R := B.filter fun p => 4 ≤ (p+2).primeFactorsList.length
    let G := fun p : ℕ => Real.log p *
      ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
    (∑ p ∈ R, G p) ≤ 0.07836 * (x*Real.log x)

/-- The open estimate. Only squarefree products of two or three primes occur. -/
def H4 : Prop :=
  ∃ c : ℝ, c < 1.24167 ∧ ∀ b : ℝ, 0 < b → ∃ u ∈ Set.Ioc (0:ℝ) b, ∀ᶠ x : ℕ in atTop,
    let P := (Ioc x (2*x)).filter Nat.Prime
    let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
      ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
    let V := B.filter fun p => (p+2).primeFactorsList.length ∈ Set.Icc 2 3
    let G := fun p : ℕ => Real.log p *
      ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
    (∑ p ∈ V, G p) ≤ c * (x*Real.log x)

lemma prime_of_one {m : ℕ} (hm : 1 < m) (hl : m.primeFactorsList.length ≤ 1) :
    m.Prime := by
  have he := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  interval_cases e : m.primeFactorsList.length
  · rw [List.length_eq_zero_iff.mp e,List.prod_nil] at he
    omega
  obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp e
  have hp := Nat.prime_of_mem_primeFactorsList (show q ∈ m.primeFactorsList by simp [hq])
  rw [hq,List.prod_singleton] at he
  exact he ▸ hp

lemma prime_value {m : ℕ} (hm : Nat.Prime m) :
    (∑ d ∈ m.divisors, (μ d:ℝ) * (max (Real.log m/2 - Real.log d) 0)^2) =
      Real.log m^2/4 := by
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hm.one_lt)
  rw [hm.divisors,sum_pair hm.ne_one.symm,moebius_apply_prime hm]
  simp only [Nat.cast_one,Real.log_one,sub_zero,moebius_apply_one,Int.cast_one,one_mul]
  rw [max_eq_left (show 0 ≤ Real.log m/2 by positivity),
    max_eq_right (show Real.log m/2-Real.log m ≤ 0 by linarith)]
  ring

lemma bound_prime {x p : ℕ} (hx : 3 ≤ x) (hp : p ≤ 2*x) (hq : Nat.Prime (p+2)) :
    Real.log p * (∑ d ∈ (p+2).divisors, (μ d:ℝ) *
      (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2) ≤ 2*Real.log x^3 := by
  have hl := Real.log_natCast_nonneg x
  have hp' := Real.log_natCast_nonneg p
  have h : Real.log (p+2:ℕ) ≤ 2*Real.log x := by
    have h1 := Real.log_le_log (by positivity : 0 < ((p+2:ℕ):ℝ))
      (Nat.cast_le (α:=ℝ) |>.mpr (show p+2 ≤ x^2 by nlinarith))
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h1
    exact h1
  have hv : Real.log p ≤ 2*Real.log x := by
    by_cases h0 : p = 0
    · simp [h0,hl]
    exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega : p ≤ p+2))).trans h
  rw [prime_value hq]
  have hi := pow_le_pow_left₀ (Real.log_natCast_nonneg _) h 2
  refine (mul_le_mul hv (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)).trans_eq ?_
  ring

lemma partition (u : ℝ) {x : ℕ} (hx : 3 ≤ x) :
    let T := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
    let P := (Ioc x (2*x)).filter Nat.Prime
    let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
      ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
    let R := B.filter fun p => 4 ≤ (p+2).primeFactorsList.length
    let V := B.filter fun p => (p+2).primeFactorsList.length ∈ Set.Icc 2 3
    let G := fun p : ℕ => Real.log p *
      ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
    (∑ p ∈ B, G p) ≤ T.card * (2*Real.log x^3) + (∑ p ∈ V, G p) + ∑ p ∈ R, G p := by
  let T := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
  let P := (Ioc x (2*x)).filter Nat.Prime
  let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
    ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
  let R := B.filter fun p => 4 ≤ (p+2).primeFactorsList.length
  let V := B.filter fun p => (p+2).primeFactorsList.length ∈ Set.Icc 2 3
  let G := fun p : ℕ => Real.log p *
    ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
  let U := B.filter fun p => (p+2).primeFactorsList.length ≤ 1
  have hU : U ⊆ T := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    have hh' := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_filter.mpr ⟨hh'.1,decide_eq_true_eq.mpr ⟨hh'.2,prime_of_one (by omega) hh⟩⟩
  have hu : (∑ p ∈ U, G p) ≤ T.card * (2*Real.log x^3) := by
    refine (sum_le_card_nsmul _ _ (2*Real.log x^3) ?_).trans ?_
    · intro p hp
      have hh := mem_filter.mp (hU hp)
      exact bound_prime hx (mem_Ioc.mp hh.1).2 (decide_eq_true_eq.mp hh.2).2
    rw [nsmul_eq_mul]
    have h0 := Real.log_natCast_nonneg x
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hU)) (by positivity)
  change (∑ p ∈ B, G p) ≤ T.card * (2*Real.log x^3) + (∑ p ∈ V, G p) + ∑ p ∈ R, G p
  refine le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_left hu _) _)
  unfold U V R
  conv => rhs; lhs; lhs; rw [sum_filter]
  conv => rhs; lhs; rhs; rw [sum_filter]
  conv => rhs; rhs; rw [sum_filter]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [Set.mem_Icc]
  split_ifs <;> first | omega | simp

lemma local_ratio (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∃ K : ℕ, ∀ᶠ x : ℕ in atTop,
      let A := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
        2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
      let T := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
      A.card ≤ K*T.card := by
  unfold H1 at h1
  obtain ⟨c,hc,hh⟩ := h4
  obtain ⟨b,D,hb,hD,hm⟩ := h2 (1.24167-c) (by linarith)
  obtain ⟨u,hu,hi⟩ := hh b hb
  obtain ⟨K,hK⟩ := exists_nat_gt (2/D)
  have hk := (div_lt_iff₀ hD).mp hK
  refine ⟨K,?_⟩
  filter_upwards [h1,hm u hu,h3 u hu.1,hi,eventually_ge_atTop 3] with x ha hq hr hv hx
  let A := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
    2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
  let T := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
  let P := (Ioc x (2*x)).filter Nat.Prime
  let w := Real.sqrt (Real.log x)
  let e := Real.log x/2 - (Real.log x)^((400:ℝ)⁻¹)
  let F := fun y : ℝ => (max y 0)^3 - (max (y-w) 0)^3
  let M := ∑ p ∈ P, Real.log p *
    ((∑ d ∈ (p+2).divisors, (μ d:ℝ) * F (e-Real.log d)) / (3*w))
  let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
    ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
  let R := B.filter fun p => 4 ≤ (p+2).primeFactorsList.length
  let V := B.filter fun p => (p+2).primeFactorsList.length ∈ Set.Icc 2 3
  let G := fun p : ℕ => Real.log p *
    ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
  change 1.32003 * (x*Real.log x) < M at ha
  change M + D * (A.card * Real.log x^3) ≤
    (∑ p ∈ B, G p) + (1.24167-c) * (x*Real.log x) at hq
  change (∑ p ∈ R, G p) ≤ 0.07836 * (x*Real.log x) at hr
  change (∑ p ∈ V, G p) ≤ c * (x*Real.log x) at hv
  have hs : (∑ p ∈ B, G p) ≤ T.card * (2*Real.log x^3) + (∑ p ∈ V, G p) +
      ∑ p ∈ R, G p := partition u hx
  change A.card ≤ K*T.card
  have hl := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < x))
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < D * Real.log x^3)
  linarith only [ha,hq,hr,hv,hs,mul_le_mul_of_nonneg_right hk.le
    (show 0 ≤ T.card * Real.log x^3 by positivity)]

lemma aggregate {K : ℕ} (f g : ℕ → Prop) [DecidablePred f] [DecidablePred g]
    (hg : ∀ n, g n → n.Prime)
    (h : ∀ᶠ x : ℕ in atTop, ((Ioc x (2*x)).filter f).card ≤
      K*((Ioc x (2*x)).filter g).card) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ,
      ((range X).filter f).card ≤ C*((range X).filter g).card+C := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  let C := K + 2*n + 4
  refine ⟨C,by unfold C;omega,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hs : X ≤ C
    · exact ((card_filter_le _ _).trans (card_range X).le).trans
        (hs.trans (Nat.le_add_left _ _))
    let x := X/2
    have h₁ : n ≤ x := by unfold x C at *;omega
    have h₂ : 1 < x := by unfold x C at *;omega
    have h₃ : x+1 < X := by unfold x;omega
    have sub : (range X).filter f ⊆ (range (x+1)).filter f ∪ (Ioc x (2*x)).filter f := by
      intro p hp
      simp only [mem_filter,mem_range,mem_union,mem_Ioc] at hp ⊢
      by_cases hh : p ≤ x
      · exact Or.inl ⟨by omega,hp.2⟩
      exact Or.inr ⟨⟨by omega,by unfold x;omega⟩,hp.2⟩
    have both : ((range (x+1)).filter g).card + ((Ioc x (2*x)).filter g).card ≤
        ((range X).filter g).card := by
      have hd : Disjoint ((range (x+1)).filter g) ((Ioc x (2*x)).filter g) := by
        rw [disjoint_left]
        intro p hp ht
        have := mem_range.mp (mem_filter.mp hp).1
        have := (mem_Ioc.mp (mem_filter.mp ht).1).1
        omega
      rw [←card_union_of_disjoint hd]
      apply card_le_card
      intro p hp
      rcases mem_union.mp hp with hp|hp
      · exact mem_filter.mpr ⟨mem_range.mpr
          ((mem_range.mp (mem_filter.mp hp).1).trans h₃),(mem_filter.mp hp).2⟩
      obtain ⟨hu,hgp⟩ := mem_filter.mp hp
      have hu' := (mem_Ioc.mp hu).2
      have hne : p ≠ 2*x := by
        intro he
        have hp' := hg p hgp
        rw [he] at hp'
        exact (Nat.not_prime_mul (by decide : (2:ℕ) ≠ 1) h₂.ne') hp'
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold x at *;omega),hgp⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have hw := (hn _ h₁).trans (Nat.mul_le_mul_right _ (by unfold C;omega : K ≤ C))
    refine (Nat.add_le_add (ih _ h₃) hw).trans ?_
    rw [add_right_comm,←Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ both) _

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨K,h⟩ := local_ratio h1 h2 h3 h4
  exact aggregate (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
      2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
    (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
    (fun _ h => (decide_eq_true_eq.mp h).1) h

end OMA.R_TwinPrimes_twin_primes_R3_H2_R3
