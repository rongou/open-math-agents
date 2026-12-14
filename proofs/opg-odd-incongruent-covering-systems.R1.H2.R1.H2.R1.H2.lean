import OMAReductions.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1
import Mathlib

-- Step opg-odd-incongruent-covering-systems.R1.H2.R1.H2.R1.H2
-- Credit: @lastguru-net
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos7.erdos_7.R1.H1.R1.H2.R1.H1.lean
-- The E7H1 distortion, cylinder and CRT arguments are adapted from @prathameshnium.

/-!
# Odd squarefree moduli cannot form a distinct covering system

The squarefree theorem is due to Balister, Bollobás, Morris, Sahasrabudhe
and Tiba (https://arxiv.org/abs/1901.11465). We use distortion with parameter
1/4 at every prime and a finite computation with a uniform tail estimate.

At p, suppose H classes with largest prime p have passed all earlier tests.
The distorted probability of coverage at p is at most (4H-p)₊/(3p).
The function of H is convex. Working backwards, we can therefore replace
all the residue tests at each earlier prime q by a single shared Bernoulli
bit of mean 4/(3q). If i bits succeed, distinct squarefree moduli leave
at most 2^i classes. This gives the bound computed by SquarefreeBudget.budget.

For p ≤ 3000 we use exact integer arithmetic. For larger primes a sieve
bounds the j-th prime beyond 3000 below by 2680 + 5j, so the second moment
bound telescopes. The combined bound is less than 919/1000.
-/

/-!
Numerical part of the squarefree odd covering bound.

All quantities have the same denominator den. At a stage p, write S for
the number of previous Bernoulli successes. The fields c0,...,c9 store
Pr[S=i], first and second are E[2^S] and E[4^S], and cost is accumulated loss.
For p ≤ 3000, (p - 4*2^i)₊ vanishes for i ≥ 10. Thus
  E[(4*2^S - p)₊] = 4*first - p + ∑ (p - 4*2^i)₊ Pr[S=i].
This file checks the integer recurrence and its terminal inequality.
The covering argument and the interpretation of the recurrence are in the note.
-/
namespace SquarefreeBudget

structure State where
  den : Nat
  first : Nat
  second : Nat
  cost : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  c8 : Nat
  c9 : Nat

def start : State := ⟨1,1,1,0,1,0,0,0,0,0,0,0,0,0⟩

def step (p : Nat) (s : State) : State :=
  let t := 3*p
  let m := t-4
  let corr := (p-4)*s.c0 + (p-8)*s.c1 + (p-16)*s.c2 + (p-32)*s.c3 +
    (p-64)*s.c4 + (p-128)*s.c5 + (p-256)*s.c6 + (p-512)*s.c7 +
    (p-1024)*s.c8 + (p-2048)*s.c9
  ⟨t*s.den, (t+4)*s.first, (t+12)*s.second,
   t*s.cost + (4*s.first + corr - p*s.den),
   m*s.c0, m*s.c1+4*s.c0, m*s.c2+4*s.c1, m*s.c3+4*s.c2, m*s.c4+4*s.c3,
   m*s.c5+4*s.c4, m*s.c6+4*s.c5, m*s.c7+4*s.c6, m*s.c8+4*s.c7, m*s.c9+4*s.c8⟩

def keep (n : Nat) : Bool :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53].all fun q => n == q || n % q != 0

def loop : Nat → State
  | 0 => start
  | k+1 => let p := 2*k+3
           if keep p then step p (loop k) else loop k

def underBudget (s : State) : Bool :=
  1000 * (8040*s.cost + 4*s.second) < 919*8040*s.den

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem finite_check : underBudget (loop 1499) = true := by decide +kernel
end SquarefreeBudget

/-! Local inequalities for the squarefree odd covering argument. -/
namespace SquarefreeBudget

/-- An entire family of tests on one prime can be bounded by a single
Bernoulli variable. X is the sum of the active weights and W their total. -/
theorem align {ι : Type*} (s : Finset ι) (μ X : ι → ℚ) (C W t r : ℚ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hs : ∑ i ∈ s, μ i = 1)
    (hW : 0 < W) (hX : ∀ i ∈ s, 0 ≤ X i ∧ X i ≤ W)
    (hm : ∑ i ∈ s, μ i * X i ≤ r*W) :
    ∑ i ∈ s, μ i * max 0 (C + X i - t) ≤
      (1-r) * max 0 (C-t) + r * max 0 (C+W-t) := by
  let A := max 0 (C-t)
  let B := max 0 (C+W-t)
  have hA : 0 ≤ A := le_max_left _ _
  have hB : 0 ≤ B := le_max_left _ _
  have hAB : A ≤ B := max_le_max le_rfl (by linarith)
  have ha : C-t ≤ A := le_max_right _ _
  have hb : C+W-t ≤ B := le_max_right _ _
  apply le_of_mul_le_mul_left _ hW
  calc
    _ ≤ ∑ i ∈ s, (μ i * (W * A) + μ i * X i * (B-A)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hl,hu⟩ := hX i hi
        have h : W * max 0 (C + X i - t) ≤ (W-X i)*A + X i*B := by
          rw [mul_max_of_nonneg _ _ hW.le, mul_zero]
          apply max_le
          · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hA) (mul_nonneg hl hB)
          · nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
                        mul_le_mul_of_nonneg_left hb hl]
        nlinarith only [mul_le_mul_of_nonneg_left h (hμ i hi)]
    _ ≤ 1 * (W * A) + r*W * (B-A) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hAB))
    _ = _ := by change _ = W * ((1-r)*A + r*B); ring

/-- Quadratic bound on a stage with H available classes. -/
theorem quadratic (p H : ℚ) (hp : 0 < p) :
    max 0 (4*H-p)/(3*p) ≤ 4*H^2/(3*p^2) := by
  have hh : max 0 (4*H-p) * p ≤ 4*H^2 := by
    rw [max_mul_of_nonneg _ _ hp.le, zero_mul]
    exact max_le (by positivity) (by nlinarith [sq_nonneg (2*H-p)])
  field_simp
  nlinarith

/-- One step of the infinite tail estimate, in potential form. -/
theorem tail (p R B : ℚ) (hR : 5 < R) (hp : R ≤ p) (hB : 0 ≤ B) :
    B / p^2 + B * (1+4/p) / R ≤ B / (R-5) := by
  have hl : 0 < R := by linarith
  have h : 0 < p := hl.trans_le hp
  calc
    _ ≤ B / R^2 + B * (1+4/R) / R := by
      exact add_le_add (div_le_div_of_nonneg_left hB (by positivity) (by gcongr))
        (by gcongr)
    _ ≤ _ := by
      have hd : 0 < R-5 := by linarith
      field_simp
      nlinarith

end SquarefreeBudget

namespace SquarefreeBudget

def chance (q : ℕ) : ℚ := 4 / (3*(q:ℚ))
def Ebits : List ℕ → (ℕ → ℚ) → ℚ
  | [], f => f 0
  | q::qs, f => (1-chance q)* Ebits qs f + chance q*Ebits qs (fun i=> f (i+1))

def costAt (p i : ℕ) : ℚ := max 0 (4*(2:ℚ)^i-p)/(3*p)
def budget : List ℕ → ℚ
  | [] => 0
  | p::ps => budget ps + Ebits ps (costAt p)
def mom (qs : List ℕ) : ℚ := Ebits qs (fun i=> (4:ℚ)^i)
def headList : ℕ → List ℕ
  | 0 => []
  | k+1 => let p := 2*k+3
           if keep p then p :: headList k else headList k

lemma chance_nonneg (p : ℕ) : 0 ≤ chance p := by unfold chance; positivity
lemma chance_le {p : ℕ} (h : 2 ≤ p) : chance p ≤ 1 := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  unfold chance
  rw [div_le_iff₀ (by linarith : 0 < (3 : ℚ)*p)]
  linarith

lemma Ebits_mono (ps : List ℕ) (hp : ∀ q ∈ ps, 2 ≤ q) {f g : ℕ → ℚ}
    (h : ∀ i, f i ≤ g i) : Ebits ps f ≤ Ebits ps g := by
  induction ps generalizing f g with
  | nil => exact h 0
  | cons p ps ih =>
    have hp' := fun q hq => hp q (List.mem_cons_of_mem p hq)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hp' h)
      (sub_nonneg.mpr (chance_le (hp p List.mem_cons_self))))
      (mul_le_mul_of_nonneg_left (ih hp' (f := fun i => f (i+1)) (g := fun i => g (i+1))
        (fun i => h (i+1))) (chance_nonneg p))

lemma Ebits_const (ps : List ℕ) (a : ℚ) : Ebits ps (fun _ => a) = a := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [Ebits, ih]; ring

lemma Ebits_nonneg (ps : List ℕ) (hp : ∀ q ∈ ps, 2 ≤ q) {f : ℕ → ℚ}
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ Ebits ps f := (Ebits_const ps 0).symm.le.trans (Ebits_mono ps hp hf)

lemma Ebits_add (ps : List ℕ) (f g : ℕ → ℚ) :
    Ebits ps (fun i => f i + g i) = Ebits ps f + Ebits ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    simp only [Ebits, ih f g, ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

lemma Ebits_smul (ps : List ℕ) (a : ℚ) (f : ℕ → ℚ) :
    Ebits ps (fun i => a * f i) = a * Ebits ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [Ebits, ih f, ih (fun i => f (i+1))]
    ring

lemma mom_cons (p : ℕ) (ps : List ℕ) : mom (p::ps) = (1 + 4/(p:ℚ))*mom ps := by
  unfold mom
  rw [Ebits]
  simp only [pow_succ', Ebits_smul]
  unfold chance
  by_cases h : p = 0
  · simp [h]
  field_simp
  ring

end SquarefreeBudget

namespace SquarefreeBudget

/-! A density estimate for the large primes. The discrepancy on any interval
is at most one before sieving, and at most doubles for each discarded prime. -/

private def sifted (p d : ℕ) (l : List ℕ) : Finset ℕ :=
  (Finset.Ioc 3000 p).filter fun x => d ∣ x ∧ ∀ q ∈ l, ¬ q ∣ x

private lemma sifted_nil (p d : ℕ) (hd : 0 < d) :
    (sifted p d []).card = p / d - 3000 / d := by
  have he : sifted p d [] =
      (Finset.Ioc (3000 / d) (p / d)).image (fun n => n * d) := by
    ext x
    simp only [sifted, Finset.mem_filter, Finset.mem_Ioc, List.not_mem_nil, false_implies,
      implies_true, and_true, Finset.mem_image, Nat.div_lt_iff_lt_mul hd,
      Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨hl,hu⟩,hdx⟩
      exact ⟨x / d, by rw [Nat.div_mul_cancel hdx]; exact ⟨hl,hu⟩, Nat.div_mul_cancel hdx⟩
    · rintro ⟨n,h,rfl⟩
      exact ⟨h, dvd_mul_left _ _⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h),
    Nat.card_Ioc]

private lemma sifted_split (p d q : ℕ) (l : List ℕ) (hc : Nat.Coprime d q) :
    (sifted p (d*q) l).card + (sifted p d (q::l)).card = (sifted p d l).card := by
  have h₁ : sifted p (d*q) l = (sifted p d l).filter (fun x => q ∣ x) := by
    ext x
    simp only [sifted, Finset.mem_filter]
    constructor
    · rintro ⟨hx,hm,hl⟩
      exact ⟨⟨hx,dvd_trans (dvd_mul_right _ _) hm,hl⟩,dvd_trans (dvd_mul_left _ _) hm⟩
    · rintro ⟨⟨hx,hd,hl⟩,hq⟩
      exact ⟨hx,hc.mul_dvd_of_dvd_of_dvd hd hq,hl⟩
  have h₂ : sifted p d (q::l) = (sifted p d l).filter (fun x => ¬ q ∣ x) := by
    ext x
    simp only [sifted, Finset.mem_filter, List.forall_mem_cons]
    constructor
    · rintro ⟨hx,hd,hq,hl⟩
      exact ⟨⟨hx,hd,hl⟩,hq⟩
    · rintro ⟨⟨hx,hd,hl⟩,hq⟩
      exact ⟨hx,hd,hq,hl⟩
  rw [h₁,h₂]
  exact Finset.card_filter_add_card_filter_not _

private def density (l : List ℕ) : ℚ := (l.map (fun q : ℕ => (1:ℚ) - 1/q)).prod

private lemma sifted_error {p : ℕ} (hp : 3000 < p) (l : List ℕ) (hn : l.Nodup)
    (d : ℕ) (hd : 0 < d) (hl : ∀ q ∈ l, Nat.Prime q ∧ ¬ q ∣ d) :
    |((sifted p d l).card : ℚ) - ((p:ℚ)-3000)/d * density l| ≤ 2^l.length := by
  induction l generalizing d with
  | nil =>
    rw [sifted_nil p d hd, Nat.cast_sub (Nat.div_le_div_right hp.le), abs_sub_le_iff]
    have h1 : (↑(p/d) : ℚ)*d ≤ p := by exact_mod_cast Nat.div_mul_le_self p d
    have h2 : (↑(3000/d) : ℚ)*d ≤ 3000 := by exact_mod_cast Nat.div_mul_le_self 3000 d
    have h3 : (p:ℚ) < (↑(p/d) : ℚ)*d+d := by exact_mod_cast Nat.lt_div_mul_add hd
    have h4 : (3000:ℚ) < (↑(3000/d) : ℚ)*d+d := by exact_mod_cast Nat.lt_div_mul_add hd
    have hd' : (0:ℚ) < d := by exact_mod_cast hd
    simp only [density, List.map_nil, List.prod_nil, List.length_nil, pow_zero, mul_one]
    constructor <;> field_simp <;> linarith
  | cons q l ih =>
    rw [List.nodup_cons] at hn
    rw [List.forall_mem_cons] at hl
    have hq := hl.1.1
    have h₁ := ih hn.2 d hd hl.2
    have h₂ := ih hn.2 (d*q) (Nat.mul_pos hd hq.pos) (by
      intro r hr
      obtain ⟨hrp,hrd⟩ := hl.2 r hr
      refine ⟨hrp, fun h => ?_⟩
      rcases hrp.dvd_mul.mp h with h | h
      · exact hrd h
      · exact hn.1 ((Nat.prime_dvd_prime_iff_eq hrp hq).mp h ▸ hr))
    have h₃ := sifted_split p d q l (hq.coprime_iff_not_dvd.mpr hl.1.2).symm
    have h₄ : ((sifted p (d*q) l).card : ℚ) + (sifted p d (q::l)).card =
        (sifted p d l).card := by exact_mod_cast h₃
    have eq : ((p:ℚ)-3000)/d * density (q::l) =
        ((p:ℚ)-3000)/d * density l - ((p:ℚ)-3000)/(↑(d*q):ℚ) * density l := by
      simp only [density, List.map_cons, List.prod_cons, Nat.cast_mul]
      have hq' := hq.pos
      field_simp
    rw [eq, List.length_cons, pow_succ, abs_sub_le_iff]
    rw [abs_sub_le_iff] at h₁ h₂
    constructor <;> linarith

theorem count_tail {p : ℕ} (hp : 3000 < p) (ps : List ℕ) (hn : ps.Nodup)
    (hs : ∀ q ∈ ps, Nat.Prime q ∧ 3000 < q ∧ q ≤ p) :
    2680 + 5 * ps.length ≤ p := by
  let l : List ℕ := [2,3,5,7,11,13]
  have h := sifted_error hp l (by decide) 1 (by decide) (by decide)
  have he : density l = 5760/30030 := by norm_num [density, l]
  have hc : ps.toFinset ⊆ sifted p 1 l := by
    intro q hq
    obtain ⟨hq',hlo,hhi⟩ := hs q (List.mem_toFinset.mp hq)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo,hhi⟩,one_dvd _,?_⟩
    intro r hr hdiv
    have hr' : 1 < r ∧ r ≤ 13 := by simp [l] at hr; omega
    rcases (Nat.dvd_prime hq').mp hdiv with h1 | h2 <;> omega
  have hcard : (ps.length : ℚ) ≤ (sifted p 1 l).card := by
    rw [← List.toFinset_card_of_nodup hn]
    exact_mod_cast Finset.card_le_card hc
  rw [he, abs_sub_le_iff, Nat.cast_one, div_one, show l.length = 6 by rfl] at h
  have hp' : (3000:ℚ) < p := by exact_mod_cast hp
  have : (2680:ℚ) + 5*ps.length ≤ p := by linarith
  exact_mod_cast this

end SquarefreeBudget

namespace SquarefreeBudget

private lemma cost_le_mom {p : ℕ} (hp : 0 < p) (L : List ℕ) (hl : ∀ q ∈ L, 2 ≤ q) :
    Ebits L (costAt p) ≤ 4 * mom L / 3 / (p:ℚ)^2 := by
  calc
    _ ≤ Ebits L (fun i => (4 / (3 * (p:ℚ)^2)) * (4:ℚ)^i) := by
        apply Ebits_mono L hl
        intro i
        refine (quadratic p ((2:ℚ)^i) (by positivity)).trans_eq ?_
        rw [show (4:ℚ)^i = ((2:ℚ)^i)^2 by rw [← pow_mul, mul_comm i, pow_mul]; norm_num]
        ring
    _ = _ := by
        rw [Ebits_smul L _ (fun i => (4:ℚ)^i)]
        unfold mom
        ring

/-- Adding the next prime spends at most the decrease in the moment term. -/
private lemma tail_aux (ps : List ℕ) (hs : ps.Pairwise (· > ·))
    (hp : ∀ q ∈ ps, Nat.Prime q ∧ 3000 < q) (L : List ℕ) (hl : ∀ p ∈ L, 2 ≤ p) :
    budget (ps ++ L) + 4 * mom (ps ++ L) / 3 / (2680 + 5 * (ps.length : ℚ)) ≤
      budget L + 4 * mom L / (3*2680) := by
  induction ps with
  | nil => simp only [List.nil_append, List.length_nil, Nat.cast_zero]; apply le_of_eq; ring
  | cons p ps ih =>
    have hsort := List.pairwise_cons.mp hs
    have hps := (List.forall_mem_cons.mp hp).2
    have hp' := (hp p List.mem_cons_self).2
    have hn : (p :: ps).Nodup := hs.imp fun h => ne_of_gt h
    have hcount := count_tail hp' (p :: ps) hn (by
      intro q hq
      refine ⟨(hp q hq).1, (hp q hq).2, ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact le_rfl
      · exact (hsort.1 q hq').le)
    have hL : ∀ q ∈ ps ++ L, 2 ≤ q := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact (hps q h).1.two_le
      · exact hl q h
    let R : ℚ := 2680 + 5 * ((p :: ps).length : ℚ)
    have hR : 5 < R := by unfold R; linarith [Nat.cast_nonneg (α := ℚ) (p :: ps).length]
    have hRp : R ≤ (p:ℚ) := by unfold R; exact_mod_cast hcount
    have hsub : R - 5 = 2680 + 5 * (ps.length : ℚ) := by
      simp only [R, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    have hm : 0 ≤ mom (ps ++ L) := Ebits_nonneg _ hL (fun i => by positivity)
    have ht := tail p R (4 * mom (ps ++ L) / 3) hR hRp (by positivity)
    rw [hsub] at ht
    rw [List.cons_append, budget, mom_cons]
    refine le_trans ?_ (ih hsort.2 hps)
    rw [show 4 * ((1 + 4 / (p:ℚ)) * mom (ps ++ L)) / 3 =
        4 * mom (ps ++ L) / 3 * (1 + 4 / (p:ℚ)) by ring, add_assoc]
    exact add_le_add le_rfl ((add_le_add (cost_le_mom (by omega : 0 < p) _ hL) le_rfl).trans ht)

theorem tail_ok (ps : List ℕ) (hs : ps.Pairwise (· > ·))
    (hp : ∀ q ∈ ps, Nat.Prime q ∧ 3000 < q) (L : List ℕ) (hl : ∀ p ∈ L, 2 ≤ p) :
    budget (ps ++ L) ≤ budget L + 4 * mom L / (3*2680) := by
  have hm : 0 ≤ mom (ps ++ L) := by
    refine Ebits_nonneg _ ?_ (fun i => by positivity)
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact (hp q h).1.two_le
    · exact hl q h
  exact (le_add_of_nonneg_right (by positivity)).trans (tail_aux ps hs hp L hl)

end SquarefreeBudget

namespace SquarefreeBudget

/-! The recurrence tests the odd integers from 3 to 2999 against the
odd primes below 55. Each composite in this range has a factor below 55. -/

private def trialPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]

private lemma keep_prime (k : ℕ) (hk : k < 1499) :
    keep (2*k+3) = true ↔ Nat.Prime (2*k+3) := by
  let n := 2*k+3
  change (trialPrimes.all fun q => n == q || n % q != 0) = true ↔ Nat.Prime n
  rw [List.all_eq_true]
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · intro test
    by_contra hn
    have hn' : 2 < n := by unfold n; omega
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.minFac_dvd n
    have hu : n.minFac < 55 := by
      have ht : n ≤ 3000 := by unfold n; omega
      have hh := Nat.minFac_sq_le_self (show 0 < n by omega) hn
      by_contra! h
      nlinarith
    have h2 : n.minFac ≠ 2 := by
      intro h
      rw [h] at hd
      unfold n at hd
      omega
    have hsmall : ∀ q : Fin 55, Nat.Prime q.val → q.val ≠ 2 → q.val ∈ trialPrimes := by
      decide
    rcases test _ (hsmall ⟨_,hu⟩ hq h2) with he | hne
    · exact hn (he.symm ▸ hq)
    · exact hne (Nat.mod_eq_zero_of_dvd hd)
  · intro hn q hq
    have h1 : ∀ q ∈ trialPrimes, q ≠ 1 := by decide
    by_cases h : n % q = 0
    · exact Or.inl (((Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left
        (h1 q hq)).symm
    · exact Or.inr h

private theorem head_mem_aux (k : ℕ) (hk : k ≤ 1499) (p : ℕ) :
    p ∈ headList k ↔ p.Prime ∧ 2 < p ∧ p ≤ 2*k+2 := by
  induction k with
  | zero => simp [headList]
  | succ k ih =>
    have prev := ih (by omega)
    have he : headList (k+1) =
        if keep (2*k+3) then (2*k+3)::headList k else headList k := by rw [headList]
    rw [he]
    split <;> rename_i h
    · have hq := (keep_prime k hk).mp h
      rw [List.mem_cons, prev]
      constructor
      · rintro (rfl | ⟨hp,hl,hu⟩)
        · exact ⟨hq, by omega, by omega⟩
        · exact ⟨hp, hl, by omega⟩
      · rintro ⟨hp,hl,hu⟩
        have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
        by_cases heq : p = 2*k+3
        · exact Or.inl heq
        · exact Or.inr ⟨hp,hl,by omega⟩
    · rw [prev]
      constructor
      · rintro ⟨hp,hl,hu⟩
        exact ⟨hp, hl, by omega⟩
      · rintro ⟨hp,hl,hu⟩
        have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
        have hne : p ≠ 2*k+3 := fun heq => h ((keep_prime k hk).mpr (heq ▸ hp))
        exact ⟨hp,hl,by omega⟩

private theorem head_sorted_aux (k : ℕ) (hk : k ≤ 1499) :
    (headList k).Pairwise (· > ·) := by
  induction k with
  | zero => simp [headList]
  | succ k ih =>
    have prev := ih (by omega)
    have he : headList (k+1) =
        if keep (2*k+3) then (2*k+3)::headList k else headList k := by rw [headList]
    rw [he]
    split
    · refine List.pairwise_cons.mpr ⟨?_,prev⟩
      intro q hq
      have := ((head_mem_aux k (by omega) q).mp hq).2.2
      omega
    · exact prev

theorem head_sorted : (headList 1499).Pairwise (· > ·) :=
  head_sorted_aux 1499 (le_refl _)

theorem head_mem (p : ℕ) : p ∈ headList 1499 ↔ p.Prime ∧ 2 < p ∧ p ≤ 3000 :=
  head_mem_aux 1499 (le_refl _) p

end SquarefreeBudget

namespace SquarefreeBudget

/-! Interpretation of the finite arithmetic check.

The denominator in the state multiplies all the probabilities, the first two
moments and the running charge. Natural number subtraction can only overestimate
the final charge, so that component needs just a one-sided invariant.
-/

private def bitHit (k i : ℕ) : ℚ := if i = k then 1 else 0
private def bitMass (ps : List ℕ) (k : ℕ) : ℚ := Ebits ps (bitHit k)

private lemma hinge_cast (p a : ℕ) :
    max 0 ((a : ℚ) - p) + p = a + (↑(p-a) : ℚ) := by
  by_cases h : a ≤ p
  · have hh : (a : ℚ) ≤ p := by exact_mod_cast h
    rw [max_eq_left (sub_nonpos.mpr hh), Nat.cast_sub h]
    ring
  · have hh : (p : ℚ) ≤ a := by exact_mod_cast le_of_not_ge h
    rw [max_eq_right (sub_nonneg.mpr hh), Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    simp

set_option maxHeartbeats 500000 in
private lemma correction_terms (f : ℕ → ℚ) (hf : ∀ i, 10 ≤ i → f i = 0) (i : ℕ) :
    f i = f 0 * bitHit 0 i + f 1 * bitHit 1 i + f 2 * bitHit 2 i + f 3 * bitHit 3 i +
      f 4 * bitHit 4 i + f 5 * bitHit 5 i + f 6 * bitHit 6 i + f 7 * bitHit 7 i +
      f 8 * bitHit 8 i + f 9 * bitHit 9 i := by
  by_cases hi : i ≤ 9
  · interval_cases i <;> norm_num [bitHit]
  · rw [hf i (by omega)]
    simp [bitHit, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
      show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega,
      show i ≠ 7 by omega, show i ≠ 8 by omega, show i ≠ 9 by omega]

private lemma hinge_small (p i : ℕ) (hp : 0 < p) (h : p ≤ 3000) :
    3 * (p : ℚ) * costAt p i + p = 4 * (2 : ℚ)^i +
    ((↑(p-4) : ℚ) * bitHit 0 i + (↑(p-8) : ℚ) * bitHit 1 i +
    (↑(p-16) : ℚ) * bitHit 2 i + (↑(p-32) : ℚ) * bitHit 3 i +
    (↑(p-64) : ℚ) * bitHit 4 i + (↑(p-128) : ℚ) * bitHit 5 i +
    (↑(p-256) : ℚ) * bitHit 6 i + (↑(p-512) : ℚ) * bitHit 7 i +
    (↑(p-1024) : ℚ) * bitHit 8 i + (↑(p-2048) : ℚ) * bitHit 9 i) := by
  have hn : (3 : ℚ) * p ≠ 0 := by positivity
  unfold costAt
  rw [mul_div_cancel₀ _ hn]
  have hc := hinge_cast p (4 * 2^i)
  push_cast at hc
  rw [hc]
  congr 1
  refine correction_terms (fun j => (↑(p - 4 * 2^j) : ℚ)) ?_ i
  intro j hj
  have hh : p ≤ 4 * 2^j := calc
    _ ≤ 4 * 2^10 := by omega
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hj)
  rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero]

private lemma hinge_mean (p : ℕ) (hp : 0 < p) (h : p ≤ 3000) (ps : List ℕ) :
    3 * (p : ℚ) * Ebits ps (costAt p) + p = 4 * Ebits ps (fun i => (2 : ℚ)^i) +
    ((↑(p-4) : ℚ) * bitMass ps 0 + (↑(p-8) : ℚ) * bitMass ps 1 +
    (↑(p-16) : ℚ) * bitMass ps 2 + (↑(p-32) : ℚ) * bitMass ps 3 +
    (↑(p-64) : ℚ) * bitMass ps 4 + (↑(p-128) : ℚ) * bitMass ps 5 +
    (↑(p-256) : ℚ) * bitMass ps 6 + (↑(p-512) : ℚ) * bitMass ps 7 +
    (↑(p-1024) : ℚ) * bitMass ps 8 + (↑(p-2048) : ℚ) * bitMass ps 9) := by
  have hm := congrArg (Ebits ps) (funext (fun i => hinge_small p i hp h))
  simp only [Ebits_add, Ebits_smul, Ebits_const] at hm
  exact hm

private structure Agrees (s : State) (ps : List ℕ) : Prop where
  den : 0 < s.den
  first : (s.first : ℚ) = s.den * Ebits ps (fun i => (2 : ℚ)^i)
  second : (s.second : ℚ) = s.den * mom ps
  cost : (s.den : ℚ) * budget ps ≤ s.cost
  c0 : (s.c0 : ℚ) = s.den * bitMass ps 0
  c1 : (s.c1 : ℚ) = s.den * bitMass ps 1
  c2 : (s.c2 : ℚ) = s.den * bitMass ps 2
  c3 : (s.c3 : ℚ) = s.den * bitMass ps 3
  c4 : (s.c4 : ℚ) = s.den * bitMass ps 4
  c5 : (s.c5 : ℚ) = s.den * bitMass ps 5
  c6 : (s.c6 : ℚ) = s.den * bitMass ps 6
  c7 : (s.c7 : ℚ) = s.den * bitMass ps 7
  c8 : (s.c8 : ℚ) = s.den * bitMass ps 8
  c9 : (s.c9 : ℚ) = s.den * bitMass ps 9

private lemma agrees_start : Agrees start [] := by
  constructor <;> norm_num [start, budget, bitMass, bitHit, mom, Ebits]

private lemma mass_next {p d a b : ℕ} (k : ℕ) (ps : List ℕ) (hp : 2 ≤ p)
    (ha : (a : ℚ) = d * bitMass ps (k+1)) (hb : (b : ℚ) = d * bitMass ps k) :
    (↑((3*p-4)*a+4*b) : ℚ) = ↑(3*p*d) * bitMass (p::ps) (k+1) := by
  have h : 0 < (p : ℚ) := by exact_mod_cast show 0 < p by omega
  have hsub : 4 ≤ 3*p := by omega
  have hr : bitMass (p::ps) (k+1) =
      (1-chance p) * bitMass ps (k+1) + chance p * bitMass ps k := by
    unfold bitMass
    rw [Ebits]
    simp only [bitHit, Nat.add_right_cancel_iff]
    rfl
  rw [hr, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub, ha, hb]
  push_cast
  unfold chance
  field_simp

private lemma nat_sub_bound (u v : ℕ) :
    (u : ℚ) - v ≤ (↑(u-v) : ℚ) := by
  by_cases hv : v ≤ u
  · rw [Nat.cast_sub hv]
  · have hh : (u : ℚ) ≤ v := by exact_mod_cast le_of_not_ge hv
    exact (sub_nonpos.mpr hh).trans (Nat.cast_nonneg _)

set_option maxHeartbeats 700000 in
private lemma cost_next {p : ℕ} (hp : 2 ≤ p) (h : p ≤ 3000)
    {ps : List ℕ} {s : State} (ha : Agrees s ps) :
    ((step p s).den : ℚ) * budget (p::ps) ≤ (step p s).cost := by
  have hm := congrArg (fun x : ℚ => s.den * x) (hinge_mean p (by omega) h ps)
  have hc := mul_le_mul_of_nonneg_left ha.cost (show (0:ℚ) ≤ 3*p by positivity)
  simp only [step, budget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine le_trans ?_ (add_le_add le_rfl (nat_sub_bound _ _))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ha.first,
    ha.c0, ha.c1, ha.c2, ha.c3, ha.c4, ha.c5, ha.c6, ha.c7, ha.c8, ha.c9]
  linarith only [hm, hc]

private lemma agrees_step {p : ℕ} (hp : 2 ≤ p) (h : p ≤ 3000)
    {ps : List ℕ} {s : State} (ha : Agrees s ps) : Agrees (step p s) (p::ps) := by
  have hp0 : 0 < p := by omega
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp0
  have hsub : 4 ≤ 3*p := by omega
  constructor
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hp0) ha.den
  · simp only [step, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ha.first]
    rw [Ebits]
    simp only [pow_succ', Ebits_smul]
    unfold chance
    field_simp
    ring
  · simp only [step, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ha.second, mom_cons]
    field_simp
    ring
  · exact cost_next hp h ha
  · have hr : bitMass (p::ps) 0 = (1-chance p) * bitMass ps 0 := by
      unfold bitMass
      rw [Ebits]
      have hzero : (fun i => bitHit 0 (i+1)) = (fun _ => 0) := by funext i; simp [bitHit]
      rw [hzero, Ebits_const, mul_zero, add_zero]
    simp only [step, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_ofNat, ha.c0, hr]
    unfold chance
    field_simp
  · exact mass_next 0 ps hp ha.c1 ha.c0
  · exact mass_next 1 ps hp ha.c2 ha.c1
  · exact mass_next 2 ps hp ha.c3 ha.c2
  · exact mass_next 3 ps hp ha.c4 ha.c3
  · exact mass_next 4 ps hp ha.c5 ha.c4
  · exact mass_next 5 ps hp ha.c6 ha.c5
  · exact mass_next 6 ps hp ha.c7 ha.c6
  · exact mass_next 7 ps hp ha.c8 ha.c7
  · exact mass_next 8 ps hp ha.c9 ha.c8

private lemma agrees_loop (k : ℕ) (hk : k ≤ 1499) : Agrees (loop k) (headList k) := by
  induction k with
  | zero => exact agrees_start
  | succ k ih =>
    rw [loop, headList]
    split
    · exact agrees_step (by omega) (by omega) (ih (by omega))
    · exact ih (by omega)

private lemma head_bound {ps : List ℕ} {s : State} (ha : Agrees s ps)
    (hu : underBudget s = true) :
    budget ps + 4 * mom ps / (3 * 2680) < 1 := by
  have hd : 0 < (s.den : ℚ) := by exact_mod_cast ha.den
  have hu' : 1000 * (8040 * s.cost + 4 * s.second) < 919 * 8040 * s.den :=
    of_decide_eq_true hu
  have hh : (1000:ℚ) * (8040 * s.cost + 4 * s.second) < 919 * 8040 * s.den := by exact_mod_cast hu'
  rw [ha.second] at hh
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hd, ha.cost, hh]

theorem head_ok : budget (headList 1499) + 4 * mom (headList 1499) / (3 * 2680) < 1 :=
  head_bound (agrees_loop 1499 le_rfl) finite_check

end SquarefreeBudget

-- Adapted from @prathameshnium, proofs/Erdos7.erdos_7.R1.H1.R1.H2.R1.H1.lean
namespace E7H1

open Classical

noncomputable section

/-- A stage: coordinate range `N`, and which values `y` of the new coordinate are covered,
given the earlier coordinates `x` (latest first). -/
structure Stage where
  N : ℕ
  cov : List ℕ → ℕ → Prop

/-- Covered proportion of the fibre over `x`. -/
def alpha (S : Stage) (x : List ℕ) : ℚ :=
  (((Finset.range S.N).filter (fun y => S.cov x y)).card : ℚ) / S.N

/-- Weight of a covered point (distortion `δ = 1/4`). -/
def wc (a : ℚ) : ℚ := if a < 1 / 4 then 0 else 4 / 3 * (a - 1 / 4) / a

/-- Weight of an uncovered point. -/
def wu (a : ℚ) : ℚ := if a < 1 / 4 then 1 / (1 - a) else 4 / 3

def wt (S : Stage) (x : List ℕ) (y : ℕ) : ℚ :=
  if S.cov x y then wc (alpha S x) else wu (alpha S x)

/-- Average over the new coordinate with the distorted weights. -/
def avg (S : Stage) (x : List ℕ) (F : List ℕ → ℚ) : ℚ :=
  (∑ y ∈ Finset.range S.N, wt S x y * F (y :: x)) / S.N

/-- Distorted expectation; the list holds the stages latest first. -/
def E : List Stage → (List ℕ → ℚ) → ℚ
  | [], F => F []
  | S :: L, F => E L (fun x => avg S x F)

/-- Points of the product box. -/
def box : List Stage → List ℕ → Prop
  | [], x => x = []
  | _ :: _, [] => False
  | S :: L, y :: x => y < S.N ∧ box L x

/-- Covered at some stage. -/
def covAny : List Stage → List ℕ → Prop
  | [], _ => False
  | _ :: _, [] => False
  | S :: L, y :: x => S.cov x y ∨ covAny L x

def ind (P : Prop) : ℚ := if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma alpha_nonneg (S : Stage) (x : List ℕ) : 0 ≤ alpha S x := by
  unfold alpha; positivity

lemma alpha_le_one (S : Stage) (x : List ℕ) : alpha S x ≤ 1 := by
  unfold alpha
  rcases Nat.eq_zero_or_pos S.N with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    have := Finset.card_filter_le (Finset.range S.N) (fun y => S.cov x y)
    rw [Finset.card_range] at this
    exact_mod_cast this

lemma wc_nonneg {a : ℚ} (_h0 : 0 ≤ a) : 0 ≤ wc a := by
  unfold wc; split_ifs with h
  · exact le_refl _
  · push Not at h
    have : 0 < a := by linarith
    have : 0 ≤ a - 1 / 4 := by linarith
    positivity

lemma wu_nonneg {a : ℚ} (_h1 : a ≤ 1) : 0 ≤ wu a := by
  unfold wu; split_ifs with h
  · have : 0 < 1 - a := by linarith
    positivity
  · norm_num

lemma wc_le {a : ℚ} (_h0 : 0 ≤ a) : wc a ≤ 4 / 3 := by
  unfold wc; split_ifs with h
  · norm_num
  · push Not at h
    have ha : 0 < a := by linarith
    rw [div_le_iff₀ ha]; linarith

lemma wu_le {a : ℚ} : wu a ≤ 4 / 3 := by
  unfold wu; split_ifs with h
  · by_cases h0 : 1 - a ≤ 0
    · have : 1 / (1 - a) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) h0
      linarith
    · push Not at h0
      rw [div_le_iff₀ h0]; linarith
  · exact le_refl _

lemma balance {a : ℚ} (_h0 : 0 ≤ a) (_h1 : a ≤ 1) : a * wc a + (1 - a) * wu a = 1 := by
  unfold wc wu; split_ifs with h
  · have : 1 - a ≠ 0 := by linarith
    field_simp
    ring
  · push Not at h
    have : a ≠ 0 := by linarith
    field_simp
    ring

lemma wt_nonneg (S : Stage) (x : List ℕ) (y : ℕ) : 0 ≤ wt S x y := by
  unfold wt; split_ifs
  · exact wc_nonneg (alpha_nonneg S x)
  · exact wu_nonneg (alpha_le_one S x)

lemma wt_le (S : Stage) (x : List ℕ) (y : ℕ) : wt S x y ≤ 4 / 3 := by
  unfold wt; split_ifs
  · exact wc_le (alpha_nonneg S x)
  · exact wu_le

lemma sum_ind (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ y ∈ s, ind (P y) = ((s.filter P).card : ℚ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  unfold ind
  split_ifs <;> simp_all

lemma ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind Q + ind P := by
  unfold ind
  by_cases hP : P <;> by_cases hQ : Q <;> norm_num [hP, hQ]

/-- The weights average to one. -/
lemma sum_wt (S : Stage) (hN : 0 < S.N) (x : List ℕ) :
    (∑ y ∈ Finset.range S.N, wt S x y) / S.N = 1 := by
  set c := ((Finset.range S.N).filter (fun y => S.cov x y)).card with hc
  have hsplit : ∑ y ∈ Finset.range S.N, wt S x y =
      c * wc (alpha S x) + (S.N - c) * wu (alpha S x) := by
    have hw : ∀ y ∈ Finset.range S.N, wt S x y =
        wu (alpha S x) + ind (S.cov x y) * (wc (alpha S x) - wu (alpha S x)) := by
      intro y _; unfold wt ind; split_ifs <;> ring
    rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ind,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hc]
    ring
  have hNq : (0 : ℚ) < S.N := by exact_mod_cast hN
  have ha : alpha S x = c / S.N := rfl
  rw [hsplit]
  have hb := balance (alpha_nonneg S x) (alpha_le_one S x)
  rw [ha] at hb ⊢
  field_simp at hb ⊢
  linarith [hb]

lemma avg_tail (S : Stage) (hN : 0 < S.N) (x : List ℕ) (G : List ℕ → ℚ) :
    avg S x (fun z => G z.tail) = G x := by
  unfold avg
  simp only [List.tail_cons]
  rw [← Finset.sum_mul, mul_div_right_comm, sum_wt S hN x, one_mul]

lemma avg_cov (S : Stage) (x : List ℕ) (F : List ℕ → ℚ) (hF : ∀ y, F (y :: x) = ind (S.cov x y)) :
    avg S x F = alpha S x * wc (alpha S x) := by
  unfold avg
  have : ∀ y ∈ Finset.range S.N, wt S x y * F (y :: x) = wc (alpha S x) * ind (S.cov x y) := by
    intro y _; rw [hF]; unfold wt ind; split_ifs <;> simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_ind]
  unfold alpha
  ring

lemma avg_mono (S : Stage) (x : List ℕ) {F G : List ℕ → ℚ}
    (h : ∀ y < S.N, F (y :: x) ≤ G (y :: x)) : avg S x F ≤ avg S x G := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro y hy
  exact mul_le_mul_of_nonneg_left (h y (Finset.mem_range.mp hy)) (wt_nonneg S x y)

lemma avg_add (S : Stage) (x : List ℕ) (F G : List ℕ → ℚ) :
    avg S x (fun z => F z + G z) = avg S x F + avg S x G := by
  unfold avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _; ring

lemma avg_smul (S : Stage) (x : List ℕ) (c : ℚ) (F : List ℕ → ℚ) :
    avg S x (fun z => c * F z) = c * avg S x F := by
  unfold avg
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _; ring

lemma E_mono : ∀ (L : List Stage) {F G : List ℕ → ℚ},
    (∀ x, box L x → F x ≤ G x) → E L F ≤ E L G
  | [], F, G, h => h [] rfl
  | S :: L, F, G, h => by
    apply E_mono L
    intro x hx
    apply avg_mono
    intro y hy
    exact h (y :: x) ⟨hy, hx⟩

lemma E_add : ∀ (L : List Stage) (F G : List ℕ → ℚ),
    E L (fun x => F x + G x) = E L F + E L G
  | [], F, G => rfl
  | S :: L, F, G => by
    show E L (fun x => avg S x (fun z => F z + G z)) = E L _ + E L _
    rw [← E_add L]
    simp only [avg_add]

lemma E_smul : ∀ (L : List Stage) (c : ℚ) (F : List ℕ → ℚ),
    E L (fun x => c * F x) = c * E L F
  | [], c, F => rfl
  | S :: L, c, F => by
    show E L (fun x => avg S x (fun z => c * F z)) = c * E L _
    rw [← E_smul L]
    simp only [avg_smul]

lemma E_const : ∀ (L : List Stage), (∀ S ∈ L, 0 < S.N) → ∀ c : ℚ, E L (fun _ => c) = c
  | [], _, c => rfl
  | S :: L, hL, c => by
    show E L (fun x => avg S x (fun _ => c)) = c
    have h2 : (fun x => avg S x (fun _ => c)) = fun _ => c := by
      funext x; exact avg_tail S (hL S List.mem_cons_self) x (fun _ => c)
    rw [h2]
    exact E_const L (fun T hT => hL T (List.mem_cons_of_mem _ hT)) c

/-- Covered mass of a stage, as a function of the earlier coordinates. -/
def cm (S : Stage) (x : List ℕ) : ℚ := alpha S x * wc (alpha S x)

/-- The union bound over the stages. -/
def budget : List Stage → ℚ
  | [] => 0
  | S :: L => budget L + E L (cm S)

lemma E_covAny_le : ∀ (L : List Stage), (∀ S ∈ L, 0 < S.N) →
    E L (fun x => ind (covAny L x)) ≤ budget L
  | [], _ => by simp [E, covAny, ind, budget]
  | S :: L, hL => by
    have hN : 0 < S.N := hL S List.mem_cons_self
    have hL' : ∀ T ∈ L, 0 < T.N := fun T hT => hL T (List.mem_cons_of_mem _ hT)
    show E L (fun x => avg S x (fun z => ind (covAny (S :: L) z))) ≤ budget L + E L (cm S)
    have hpt : ∀ x, avg S x (fun z => ind (covAny (S :: L) z)) ≤
        ind (covAny L x) + cm S x := by
      intro x
      have h1 : avg S x (fun z => ind (covAny (S :: L) z)) ≤
          avg S x (fun z => ind (covAny L z.tail) + ind (S.cov x z.head!)) := by
        apply avg_mono
        intro y _
        exact ind_or_le _ _
      rw [avg_add, avg_tail S hN x (fun z => ind (covAny L z)),
        avg_cov S x (fun z => ind (S.cov x z.head!)) (fun y => rfl)] at h1
      exact h1
    calc E L (fun x => avg S x (fun z => ind (covAny (S :: L) z)))
        ≤ E L (fun x => ind (covAny L x) + cm S x) := E_mono L (fun x _ => hpt x)
      _ = E L (fun x => ind (covAny L x)) + E L (cm S) := E_add L _ _
      _ ≤ budget L + E L (cm S) := by linarith [E_covAny_le L hL']

/-- If the budget is below one, some point of the box is never covered. -/
theorem exists_uncovered (L : List Stage) (hL : ∀ S ∈ L, 0 < S.N) (hb : budget L < 1) :
    ∃ x, box L x ∧ ¬ covAny L x := by
  by_contra hcon
  push Not at hcon
  have h1 : E L (fun _ => (1 : ℚ)) ≤ E L (fun x => ind (covAny L x)) := by
    apply E_mono L
    intro x hx
    simp [ind, hcon x hx]
  rw [E_const L hL] at h1
  linarith [E_covAny_le L hL]

end

end E7H1

/- Part 2: cylinder bound and the covered-proportion bound. -/

namespace E7H1

open Classical

noncomputable section

lemma avg_congr (S : Stage) (x : List ℕ) {F G : List ℕ → ℚ}
    (h : ∀ y < S.N, F (y :: x) = G (y :: x)) : avg S x F = avg S x G :=
  le_antisymm (avg_mono S x fun y hy => (h y hy).le) (avg_mono S x fun y hy => (h y hy).ge)

lemma count_le (N μ : ℕ) (c : ℤ) (hd : μ ∣ N) :
    ((Finset.range N).filter (fun y : ℕ => (μ : ℤ) ∣ (y : ℤ) - c)).card ≤ N / μ := by
  rw [← Finset.card_range (N / μ)]
  apply Finset.card_le_card_of_injOn (fun y => y / μ)
  · intro y hy
    have hy' : y < N ∧ (μ : ℤ) ∣ (y : ℤ) - c := by simpa using hy
    simpa using Nat.div_lt_div_of_lt_of_dvd hd hy'.1
  · intro y1 hy1 y2 hy2 heq
    have h1 : y1 < N ∧ (μ : ℤ) ∣ (y1 : ℤ) - c := by simpa using hy1
    have h2 : y2 < N ∧ (μ : ℤ) ∣ (y2 : ℤ) - c := by simpa using hy2
    simp only at heq
    have h : (μ : ℤ) ∣ (y1 : ℤ) - y2 := by
      have := dvd_sub h1.2 h2.2; simpa using this
    have hm : y2 % μ = y1 % μ := (Nat.modEq_iff_dvd).2 h
    rw [← Nat.div_add_mod y1 μ, ← Nat.div_add_mod y2 μ, heq, hm]

def rf (μ : ℕ) : ℚ := if μ = 1 then 1 else 4 / (3 * μ)

lemma avg_cyl_le (S : Stage) (hN : 0 < S.N) (x : List ℕ) (μ : ℕ) (c : ℤ) (hμ : 0 < μ)
    (hd : μ ∣ S.N) (g : ℚ) (hg : 0 ≤ g) :
    avg S x (fun z => ind ((μ : ℤ) ∣ (z.head! : ℤ) - c) * g) ≤ rf μ * g := by
  by_cases h1 : μ = 1
  · subst h1
    have : avg S x (fun z => ind (((1 : ℕ) : ℤ) ∣ (z.head! : ℤ) - c) * g) =
        avg S x (fun _ => g) := by
      apply avg_congr; intro y _; simp [ind]
    have h2 : avg S x (fun _ => g) = g := avg_tail S hN x (fun _ => g)
    rw [this, h2]
    simp [rf]
  · have hNq : (0 : ℚ) < S.N := by exact_mod_cast hN
    have hμq : (0 : ℚ) < μ := by exact_mod_cast hμ
    unfold avg
    simp only [List.head!_cons]
    have hle : ∑ y ∈ Finset.range S.N, wt S x y * (ind ((μ : ℤ) ∣ (y : ℤ) - c) * g) ≤
        ∑ y ∈ Finset.range S.N, 4 / 3 * g * ind ((μ : ℤ) ∣ (y : ℤ) - c) := by
      apply Finset.sum_le_sum
      intro y _
      calc wt S x y * (ind ((μ : ℤ) ∣ (y : ℤ) - c) * g)
          ≤ 4 / 3 * (ind ((μ : ℤ) ∣ (y : ℤ) - c) * g) :=
            mul_le_mul_of_nonneg_right (wt_le S x y) (mul_nonneg (ind_nonneg _) hg)
        _ = _ := by ring
    rw [← Finset.mul_sum] at hle
    have hcnt : ∑ y ∈ Finset.range S.N, ind ((μ : ℤ) ∣ (y : ℤ) - c) ≤ (S.N : ℚ) / μ := by
      rw [sum_ind]
      have := count_le S.N μ c hd
      rw [← Nat.cast_div hd (by exact_mod_cast hμ.ne')]
      exact_mod_cast this
    rw [div_le_iff₀ hNq]
    calc _ ≤ 4 / 3 * g * ∑ y ∈ Finset.range S.N, ind ((μ : ℤ) ∣ (y : ℤ) - c) := hle
      _ ≤ 4 / 3 * g * ((S.N : ℚ) / μ) := by
          apply mul_le_mul_of_nonneg_left hcnt; positivity
      _ = rf μ * g * S.N := by
          unfold rf; rw [if_neg h1]; field_simp

/-- Cylinder: a (modulus, residue) pair per coordinate, latest first. -/
def cyl : List (ℕ × ℤ) → List ℕ → Prop
  | [], [] => True
  | (μ, c) :: K, y :: x => (μ : ℤ) ∣ (y : ℤ) - c ∧ cyl K x
  | _, _ => False

lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind; split_ifs <;> simp_all

/-- The covered proportion is at most the sum of the active constraint densities. -/
lemma alpha_le {ι : Type*} (S : Stage) (hN : 0 < S.N) (T : Finset ι) (pre : ι → List ℕ → Prop)
    (μ : ι → ℕ) (c : ι → ℤ)
    (hcov : ∀ x y, S.cov x y → ∃ k ∈ T, pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)
    (hμ : ∀ k ∈ T, 0 < μ k ∧ μ k ∣ S.N) (x : List ℕ) :
    alpha S x ≤ ∑ k ∈ T, ind (pre k x) / μ k := by
  have hNq : (0 : ℚ) < S.N := by exact_mod_cast hN
  have hsub : (Finset.range S.N).filter (fun y => S.cov x y) ⊆
      T.biUnion (fun k => (Finset.range S.N).filter
        (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨k, hk, hp, hdv⟩ := hcov x y hy.2
    rw [Finset.mem_biUnion]
    exact ⟨k, hk, Finset.mem_filter.2 ⟨hy.1, hp, hdv⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ k ∈ T, ((((Finset.range S.N).filter
        (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)).card : ℕ) : ℚ) ≤
        ind (pre k x) * (S.N / μ k) := by
    intro k hk
    obtain ⟨hμk, hdk⟩ := hμ k hk
    by_cases hp : pre k x
    · have : (Finset.range S.N).filter (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k) =
          (Finset.range S.N).filter (fun y : ℕ => (μ k : ℤ) ∣ (y : ℤ) - c k) := by
        apply Finset.filter_congr; intro y _; simp [hp]
      rw [this, ind, if_pos hp, one_mul, ← Nat.cast_div hdk (by exact_mod_cast hμk.ne')]
      exact_mod_cast count_le S.N (μ k) (c k) hdk
    · have : (Finset.range S.N).filter (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k) = ∅ := by
        apply Finset.filter_false_of_mem; intro y _; simp [hp]
      rw [this, ind, if_neg hp]; simp
  unfold alpha
  rw [div_le_iff₀ hNq, Finset.sum_mul]
  have hc' : (((Finset.range S.N).filter (fun y => S.cov x y)).card : ℚ) ≤
      ∑ k ∈ T, ((((Finset.range S.N).filter
        (fun y : ℕ => pre k x ∧ (μ k : ℤ) ∣ (y : ℤ) - c k)).card : ℕ) : ℚ) := by
    exact_mod_cast hc
  refine hc'.trans (Finset.sum_le_sum fun k hk => (hterm k hk).trans (le_of_eq ?_))
  have := (hμ k hk).1
  field_simp

end

end E7H1
namespace E7H1

open Classical

noncomputable section

/-- Largest prime factor. -/
def topP (d : ℕ) : ℕ := d.primeFactors.sup id

def pre (r : ℕ → ℤ) (qs : List ℕ) (d : ℕ) : List (ℕ × ℤ) :=
  qs.map (fun q' => (q' ^ d.factorization q', r d))

/-- The stage of the prime `q`; `qs` are the smaller primes. -/
def stgS (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) (q : ℕ) (qs : List ℕ) : Stage :=
  ⟨q ^ a q, fun x y => ∃ d ∈ D, topP d = q ∧ cyl (pre r qs d) x ∧
      ((q ^ d.factorization q : ℕ) : ℤ) ∣ (y : ℤ) - r d⟩

/-- One stage per prime in the list, largest prime first. -/
def stg (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : List ℕ → List Stage
  | [] => []
  | q :: qs => stgS D r a q qs :: stg D r a qs

lemma stg_pos (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : ∀ qs : List ℕ, (∀ q ∈ qs, 0 < q) →
    ∀ S ∈ stg D r a qs, 0 < S.N
  | [], _, S, hS => by simp [stg] at hS
  | q :: qs, h, S, hS => by
    simp only [stg, List.mem_cons] at hS
    rcases hS with rfl | hS
    · exact pow_pos (h q List.mem_cons_self) _
    · exact stg_pos D r a qs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) S hS

lemma uncov (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : ∀ (qs x : List ℕ),
    box (stg D r a qs) x → ¬ covAny (stg D r a qs) x →
    ∀ d ∈ D, topP d ∈ qs → ¬ cyl (pre r qs d) x
  | [], _, _, _, d, _, h => by simp at h
  | _ :: _, [], hb, _, _, _, _ => by simp [stg, box] at hb
  | q :: qs, y :: x, hb, hc, d, hd, ht => by
    simp only [stg, stgS, covAny, not_or] at hc
    simp only [stg, box] at hb
    simp only [pre, List.map_cons, cyl]
    intro hcyl
    by_cases hq : topP d = q
    · exact hc.1 ⟨d, hd, hq, hcyl.2, hcyl.1⟩
    · have ht' : topP d ∈ qs := by
        rcases List.mem_cons.1 ht with h | h
        · exact absurd h hq
        · exact h
      exact uncov D r a qs x hb.2 hc.2 d hd ht' hcyl.2

/-- Coordinates match `z` modulo the full prime powers. -/
def mt (a : ℕ → ℕ) : List ℕ → List ℕ → ℕ → Prop
  | q :: qs, y :: x, z => ((q ^ a q : ℕ) : ℤ) ∣ (z : ℤ) - y ∧ mt a qs x z
  | _, _, _ => True

def MP (a : ℕ → ℕ) (qs : List ℕ) : ℕ := (qs.map (fun q => q ^ a q)).prod

lemma mt_shift (a : ℕ → ℕ) : ∀ (qs x : List ℕ) (z z' : ℕ), mt a qs x z' →
    ((MP a qs : ℕ) : ℤ) ∣ (z : ℤ) - z' → mt a qs x z
  | [], _, _, _, _, _ => by simp [mt]
  | _ :: _, [], _, _, _, _ => by simp [mt]
  | q :: qs, y :: x, z, z', h, hd => by
    simp only [mt] at h ⊢
    have hM : ((MP a (q :: qs) : ℕ) : ℤ) = ((q ^ a q : ℕ) : ℤ) * ((MP a qs : ℕ) : ℤ) := by
      simp [MP, List.map_cons, List.prod_cons]
    rw [hM] at hd
    refine ⟨?_, mt_shift a qs x z z' h.2 (dvd_trans (Dvd.intro_left _ rfl) hd)⟩
    have h1 : ((q ^ a q : ℕ) : ℤ) ∣ (z : ℤ) - z' := dvd_trans (Dvd.intro _ rfl) hd
    have := dvd_add h1 h.1
    rw [show (z : ℤ) - z' + (z' - y) = z - y by ring] at this
    exact this

lemma crt (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : ∀ (qs x : List ℕ),
    qs.Pairwise (· > ·) → (∀ q ∈ qs, q.Prime) → box (stg D r a qs) x → ∃ z : ℕ, mt a qs x z
  | [], _, _, _, _ => ⟨0, by simp [mt]⟩
  | _ :: _, [], _, _, hb => by simp [stg, box] at hb
  | q :: qs, y :: x, hs, hp, hb => by
    simp only [stg, box] at hb
    rw [List.pairwise_cons] at hs
    obtain ⟨z', hz'⟩ := crt D r a qs x hs.2 (fun q' h => hp q' (List.mem_cons_of_mem _ h)) hb.2
    have hq := hp q List.mem_cons_self
    have co : Nat.Coprime (q ^ a q) (MP a qs) := by
      unfold MP
      rw [Nat.coprime_list_prod_right_iff]
      intro n hn
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hn
      have hne : q ≠ q' := (hs.1 q' hq').ne'
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hq (hp q' (List.mem_cons_of_mem _ hq'))).2 hne)
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co y z'
    refine ⟨k, ?_, mt_shift a qs x k z' hz' ?_⟩
    · exact Nat.modEq_iff_dvd.1 hk1.symm
    · exact Nat.modEq_iff_dvd.1 hk2.symm

lemma cyl_of_dvd (r : ℕ → ℤ) (a : ℕ → ℕ) (d : ℕ) : ∀ (qs x : List ℕ) (z : ℕ),
    x.length = qs.length → mt a qs x z → (∀ q ∈ qs, d.factorization q ≤ a q) →
    (d : ℤ) ∣ (z : ℤ) - r d → cyl (pre r qs d) x
  | [], [], _, _, _, _, _ => by simp [pre, cyl]
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | q :: qs, y :: x, z, hl, hm, hle, hd => by
    simp only [mt] at hm
    simp only [pre, List.map_cons, cyl]
    refine ⟨?_, cyl_of_dvd r a d qs x z (by simpa using hl) hm.2
      (fun q' h => hle q' (List.mem_cons_of_mem _ h)) hd⟩
    have h1 : ((q ^ d.factorization q : ℕ) : ℤ) ∣ (d : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd d q)
    have h2 : ((q ^ d.factorization q : ℕ) : ℤ) ∣ ((q ^ a q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (pow_dvd_pow q (hle q List.mem_cons_self))
    have := dvd_sub (dvd_trans h1 hd) (dvd_trans h2 hm.1)
    rw [show (z : ℤ) - r d - (z - y) = y - r d by ring] at this
    exact this

lemma box_length (D : Finset ℕ) (r : ℕ → ℤ) (a : ℕ → ℕ) : ∀ (qs x : List ℕ),
    box (stg D r a qs) x → x.length = qs.length
  | [], x, h => by simp [stg, box] at h; simp [h]
  | _ :: _, [], h => by simp [stg, box] at h
  | q :: qs, y :: x, h => by
    simp only [stg, box] at h
    simp [box_length D r a qs x h.2]

end
end E7H1

/-! Replace each earlier coordinate by a common bit for all tests at that prime. -/

namespace SquarefreeBudget

open E7H1 Classical

noncomputable section

private def charge (p : ℕ) (u : ℚ) : ℚ := max 0 (4*u-p) / (3*p)

/-- Alignment also applies when the two endpoint counts coincide. -/
private lemma align_charge (s : Finset ℕ) (μ X : ℕ → ℚ) (L H r : ℚ) (p : ℕ)
    (hμ : ∀ y ∈ s, 0 ≤ μ y) (hs : ∑ y ∈ s, μ y = 1)
    (hL : ∀ y, L ≤ X y) (hH : ∀ y, X y ≤ H)
    (hm : ∑ y ∈ s, μ y * X y ≤ (1-r)*L + r*H) :
    ∑ y ∈ s, μ y * charge p (X y) ≤ (1-r)*charge p L + r*charge p H := by
  rcases ((hL 0).trans (hH 0)).eq_or_lt with he | ht
  · subst H
    have h : ∀ y, X y = L := fun y => le_antisymm (hH y) (hL y)
    simp only [h, ← Finset.sum_mul, hs]
    exact le_of_eq (by ring)
  have he : ∑ y ∈ s, μ y * (4 * X y - 4 * L) =
      4 * (∑ y ∈ s, μ y * X y) - 4 * L := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    ring
  have ha := align s μ (fun y => 4 * X y - 4 * L) (4*L) (4*H-4*L) (p : ℚ) r hμ hs
    (by linarith) (by intro y _; constructor <;> linarith [hL y, hH y]) (by rw [he]; linarith)
  simp only [add_sub_cancel] at ha
  unfold charge
  simp only [← mul_div_assoc, ← Finset.sum_div, ← add_div]
  exact div_le_div_of_nonneg_right ha (by positivity)

private def score (T : Finset ℕ) (r : ℕ → ℤ) (qs : List ℕ) (x : List ℕ) : ℚ :=
  ∑ d ∈ T, ind (cyl (pre r qs d) x)

private def inactive (T : Finset ℕ) (q : ℕ) : Finset ℕ :=
  T.filter (fun d => d.factorization q = 0)

/-- An exponent zero leaves a test unchanged. A positive exponent costs
at most the Bernoulli probability of the new coordinate. -/
private lemma score_mean (T : Finset ℕ) (r : ℕ → ℤ) (q : ℕ) (hq : 2 ≤ q) (qs : List ℕ)
    (he : ∀ d ∈ T, d.factorization q ≤ 1) (S : Stage) (hS : S.N = q) (x : List ℕ) :
    avg S x (score T r (q::qs)) ≤
      (1-chance q) * score (inactive T q) r qs x + chance q * score T r qs x := by
  have hN : 0 < S.N := by omega
  unfold avg score inactive
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  let g := ind (cyl (pre r qs d) x)
  by_cases h : d.factorization q = 0
  · simp only [pre, List.map_cons, cyl, h, pow_zero, Nat.cast_one, one_dvd,
      true_and, if_true, ← Finset.sum_mul]
    rw [mul_div_right_comm, sum_wt S hN x]
    exact le_of_eq (by ring)
  · have h1 : d.factorization q = 1 := by have := he d hd; omega
    have ha := avg_cyl_le S hN x q (r d) (by omega) (by rw [hS]) g (ind_nonneg _)
    simp only [avg, List.head!_cons, rf, if_neg (by omega : q ≠ 1), g] at ha
    simp only [if_neg one_ne_zero, mul_zero, zero_add, pre, List.map_cons, cyl, h1, pow_one, ind_and]
    exact ha

private lemma align_coord (T : Finset ℕ) (r : ℕ → ℤ) (q : ℕ) (hq : 2 ≤ q) (qs : List ℕ)
    (he : ∀ d ∈ T, d.factorization q ≤ 1) (S : Stage) (hS : S.N = q) (x : List ℕ) (p : ℕ) :
    avg S x (fun z => charge p (score T r (q::qs) z)) ≤
      (1-chance q) * charge p (score (inactive T q) r qs x) +
        chance q * charge p (score T r qs x) := by
  let μ := fun y => wt S x y / S.N
  have heq : ∀ f : List ℕ → ℚ, avg S x f = ∑ y ∈ Finset.range S.N, μ y * f (y::x) := by
    intro f
    simp only [avg, μ, div_mul_eq_mul_div, Finset.sum_div]
  rw [heq]
  apply align_charge _ μ (fun y => score T r (q::qs) (y::x))
  · intro y _
    exact div_nonneg (wt_nonneg S x y) (by positivity)
  · unfold μ
    rw [← Finset.sum_div]
    exact sum_wt S (by omega) x
  · intro y
    unfold score inactive
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro d _
    split_ifs with h
    · simp [pre, cyl, h]
    · exact ind_nonneg _
  · intro y
    apply Finset.sum_le_sum
    intro d _
    simp only [pre, List.map_cons, cyl, ind_and]
    exact mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)
  · rw [← heq]
    exact score_mean T r q hq qs he S hS x

/-- Replace all tests along each coordinate by one shared Bernoulli test.
The exponent offset counts the coordinates on which every test passed. -/
theorem aligned (D : Finset ℕ) (r : ℕ → ℤ) (p : ℕ) (hp : 2 ≤ p) (qs : List ℕ)
    (hq : ∀ q ∈ qs, 2 ≤ q) (T : Finset ℕ) (he : ∀ d ∈ T, ∀ q ∈ qs, d.factorization q ≤ 1)
    (k : ℕ) (hcap : ∀ F : Finset ℕ,
      (T.filter fun d => ∀ q ∈ qs, d.factorization q ≠ 0 → q ∈ F).card ≤ 2 ^ (F.card+k)) :
    E (stg D r (fun _ => 1) qs)
      (fun x => max 0 (4 * (∑ d ∈ T, ind (cyl (pre r qs d) x)) - p) / (3*p)) ≤
        Ebits qs (fun i => costAt p (i+k)) := by
  change E _ (fun x => charge p (score T r qs x)) ≤ _
  induction qs generalizing T k with
  | nil =>
    have hcard : T.card ≤ 2 ^ k := by simpa using hcap ∅
    have hc : score T r [] [] ≤ (2:ℚ) ^ k := by
      calc
        _ ≤ ∑ _ ∈ T, (1:ℚ) := Finset.sum_le_sum (fun _ _ => ind_le_one _)
        _ = T.card := by simp
        _ ≤ _ := by exact_mod_cast hcard
    rw [stg, E, Ebits, Nat.zero_add]
    unfold charge costAt
    have hp' : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    gcongr
  | cons q qs ih =>
    have hq0 := hq q List.mem_cons_self
    have hqs : ∀ a ∈ qs, 2 ≤ a := fun a ha => hq a (List.mem_cons_of_mem q ha)
    have ht : ∀ d ∈ T, ∀ a ∈ qs, d.factorization a ≤ 1 :=
      fun d hd a ha => he d hd a (List.mem_cons_of_mem q ha)
    have hoff := ih hqs (inactive T q)
      (fun d hd => ht d (Finset.mem_filter.mp hd).1) k (by
        intro F
        apply le_trans _ (hcap F)
        apply Finset.card_le_card
        intro d hd
        obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd,h0⟩ := Finset.mem_filter.mp hd
        refine Finset.mem_filter.mpr ⟨hd, ?_⟩
        intro a ha hn
        rcases List.mem_cons.mp ha with rfl | ha
        · exact absurd h0 hn
        · exact hs a ha hn)
    have hon := ih hqs T ht (k+1) (by
      intro F
      refine le_trans (le_trans (Finset.card_le_card ?_) (hcap (insert q F))) ?_
      · intro d hd
        obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
        refine Finset.mem_filter.mpr ⟨hd, ?_⟩
        intro a ha hn
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hs a ha hn)
      · apply Nat.pow_le_pow_right (by decide)
        have := Finset.card_insert_le q F
        omega)
    rw [stg, E, Ebits]
    simp only [show ∀ i : ℕ, i+1+k = i+(k+1) by intro i; omega]
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left hoff (sub_nonneg.mpr (chance_le hq0)))
      (mul_le_mul_of_nonneg_left hon (chance_nonneg q)))
    rw [← E_smul, ← E_smul, ← E_add]
    apply E_mono
    intro x _
    exact align_coord T r q hq0 qs (fun d hd => he d hd q List.mem_cons_self) _
      (by simp [stgS]) x p

end
end SquarefreeBudget

/-! Compare the two bounds and construct an uncovered integer. -/

namespace SquarefreeBudget

open E7H1 Classical

noncomputable section

lemma top_mem {d : ℕ} (h : 1 < d) : topP d ∈ d.primeFactors := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.2 h) id
  rwa [show topP d = p from he]

/-- At each prime p, the surviving moduli inject into the subsets of the
earlier successful primes by removing p from their sets of prime factors. -/
lemma subsets_bound (T : Finset ℕ) (p : ℕ) (qs : List ℕ)
    (ht : ∀ d ∈ T, Squarefree d ∧ p ∈ d.primeFactors ∧
        ∀ q ∈ d.primeFactors, q ∈ p :: qs) (F : Finset ℕ) :
    (T.filter fun d => ∀ q ∈ qs, d.factorization q ≠ 0 → q ∈ F).card ≤ 2 ^ (F.card+0) := by
  rw [Nat.add_zero, ← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun d : ℕ => d.primeFactors.erase p)
  · intro d hd
    obtain ⟨hdT, hf⟩ := Finset.mem_filter.mp hd
    apply Finset.mem_powerset.mpr
    intro q hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    exact hf q ((List.mem_cons.mp ((ht d hdT).2.2 q hq)).resolve_left hne)
      (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  · intro d hd e he heq
    obtain ⟨hd', hp, _⟩ := ht d (Finset.mem_filter.mp hd).1
    obtain ⟨he', hp', _⟩ := ht e (Finset.mem_filter.mp he).1
    have hpf : d.primeFactors = e.primeFactors := by
      rw [← Finset.insert_erase hp, ← Finset.insert_erase hp']
      exact congrArg (insert p) heq
    exact (Nat.prod_primeFactors_of_squarefree hd').symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ q ∈ s, q) hpf).trans
        (Nat.prod_primeFactors_of_squarefree he'))

lemma mass_bound (a H p : ℚ) (hp : 0 < p) (ha : a ≤ H / p) :
    a * wc a ≤ max 0 (4 * H - p) / (3*p) := by
  unfold wc
  split_ifs with h
  · rw [mul_zero]
    exact div_nonneg (le_max_left _ _) (by positivity)
  have hpos : 0 < a := by linarith
  have hh := (le_div_iff₀ hp).mp ha
  apply (le_div_iff₀ (by positivity : 0 < 3*p)).mpr
  apply le_trans _ (le_max_right _ _)
  field_simp
  nlinarith

lemma stage_bound (D : Finset ℕ) (r : ℕ → ℤ)
    (hd : ∀ d ∈ D, 1 < d ∧ Squarefree d)
    (p : ℕ) (hp : 2 ≤ p) (qs x : List ℕ) :
    cm (stgS D r (fun _ => 1) p qs) x ≤
      max 0 (4 * (∑ d ∈ D.filter (fun d => topP d = p), ind (cyl (pre r qs d) x)) - p) /
        (3*p) := by
  let S := stgS D r (fun _ => 1) p qs
  have hN : S.N = p := by simp [S, stgS]
  have hpos : 0 < p := by omega
  have ha := alpha_le S (hN.symm ▸ hpos) (D.filter (fun d => topP d = p))
    (fun d y => cyl (pre r qs d) y) (fun _ => p) r (by
      rintro y z ⟨d, hdD, he, hc, hv⟩
      have hm : p ∈ d.primeFactors := he ▸ top_mem (hd d hdD).1
      have hf := Nat.factorization_eq_one_of_squarefree (hd d hdD).2
        (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)
      exact ⟨d, Finset.mem_filter.mpr ⟨hdD, he⟩, hc, by simpa [hf] using hv⟩)
    (fun _ _ => ⟨hpos, hN.symm.dvd⟩) x
  rw [← Finset.sum_div] at ha
  exact mass_bound _ _ _ (by exact_mod_cast hpos) ha

theorem budget_bound (D : Finset ℕ) (r : ℕ → ℤ)
    (hd : ∀ d ∈ D, 1 < d ∧ Squarefree d)
    (ps : List ℕ) (hs : ps.Pairwise (· > ·)) (hp : ∀ p ∈ ps, 2 ≤ p)
    (hinv : ∀ d ∈ D, topP d ∈ ps → ∀ q ∈ d.primeFactors, q ∈ ps) :
    E7H1.budget (stg D r (fun _ => 1) ps) ≤ SquarefreeBudget.budget ps := by
  induction ps with
  | nil => exact le_refl (0 : ℚ)
  | cons p qs ih =>
    rw [List.pairwise_cons] at hs
    have hq : ∀ q ∈ qs, 2 ≤ q := fun q h => hp q (List.mem_cons_of_mem _ h)
    have hsmall : ∀ d ∈ D, topP d ∈ qs → ∀ q ∈ d.primeFactors, q ∈ qs := by
      intro d hdD ht q h
      have hle : q ≤ topP d := Finset.le_sup (f := id) h
      exact (List.mem_cons.mp (hinv d hdD (List.mem_cons_of_mem _ ht) q h)).resolve_left
        (ne_of_lt (lt_of_le_of_lt hle (hs.1 _ ht)))
    rw [stg, E7H1.budget, SquarefreeBudget.budget]
    refine add_le_add (ih hs.2 hq hsmall) ?_
    have hp2 := hp p List.mem_cons_self
    let T := D.filter (fun d => topP d = p)
    have ht : ∀ d ∈ T, Squarefree d ∧ p ∈ d.primeFactors ∧
        ∀ q ∈ d.primeFactors, q ∈ p :: qs := by
      intro d h
      obtain ⟨hdD, he⟩ := Finset.mem_filter.mp h
      exact ⟨(hd d hdD).2, he ▸ top_mem (hd d hdD).1,
        hinv d hdD (List.mem_cons.mpr (.inl he))⟩
    have ha := aligned D r p hp2 qs hq T
      (fun d hdT q _ => (ht d hdT).1.natFactorization_le_one q) 0 (subsets_bound T p qs ht)
    exact le_trans (E_mono _ (fun x _ => stage_bound D r hd p hp2 qs x)) ha

end
end SquarefreeBudget

namespace SquarefreeBudget

open E7H1 Classical

/-- Every finite set of distinct odd squarefree moduli greater than one
leaves some integer uncovered, for every choice of residue classes. -/
theorem avoids (D : Finset ℕ) (r : ℕ → ℤ)
    (hd : ∀ d ∈ D, Odd d ∧ 1 < d ∧ Squarefree d) :
    ∃ z : ℤ, ∀ d ∈ D, ¬ (d : ℤ) ∣ z - r d := by
  let large := (D.biUnion Nat.primeFactors).filter (3000 < ·)
  let ps := (large.sort (· ≤ ·)).reverse
  have hmem : ∀ p, p ∈ ps ↔ p ∈ large := by
    intro p
    simp only [ps, List.mem_reverse, Finset.mem_sort]
  have hs : ps.Pairwise (· > ·) := List.pairwise_reverse.mpr (Finset.sortedLT_sort _).pairwise
  have hp : ∀ p ∈ ps, Nat.Prime p ∧ 3000 < p := by
    intro p h
    obtain ⟨hw, hgt⟩ := Finset.mem_filter.mp ((hmem p).mp h)
    obtain ⟨d, _, hpd⟩ := Finset.mem_biUnion.mp hw
    exact ⟨Nat.prime_of_mem_primeFactors hpd, hgt⟩
  let qs := ps ++ headList 1499
  have hqs : qs.Pairwise (· > ·) := List.pairwise_append.mpr
    ⟨hs, head_sorted, fun p h q hq => lt_of_le_of_lt ((head_mem q).mp hq).2.2 (hp p h).2⟩
  have hprime : ∀ p ∈ qs, Nat.Prime p := by
    intro p h
    rcases List.mem_append.mp h with h | h
    · exact (hp p h).1
    · exact ((head_mem p).mp h).1
  have hin : ∀ d ∈ D, ∀ q ∈ d.primeFactors, q ∈ qs := by
    intro d hdD q hq
    apply List.mem_append.mpr
    by_cases h : 3000 < q
    · exact .inl ((hmem q).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨d, hdD, hq⟩, h⟩))
    have hpr := Nat.prime_of_mem_primeFactors hq
    refine .inr ((head_mem q).mpr ⟨hpr, lt_of_le_of_ne hpr.two_le ?_, le_of_not_gt h⟩)
    rintro rfl
    exact Nat.not_even_iff_odd.mpr (hd d hdD).1
      (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have hb := budget_bound D r (fun d h => (hd d h).2) qs hqs
    (fun p h => (hprime p h).two_le) (fun d h _ => hin d h)
  have ht := tail_ok ps hs hp (headList 1499) (fun q h => ((head_mem q).mp h).1.two_le)
  have hlt : E7H1.budget (stg D r (fun _ => 1) qs) < 1 := (hb.trans ht).trans_lt head_ok
  obtain ⟨x, hbox, hnc⟩ := exists_uncovered _ (stg_pos D r (fun _ => 1) qs
    (fun p h => (hprime p h).pos)) hlt
  obtain ⟨z, hz⟩ := crt D r (fun _ => 1) qs x hqs hprime hbox
  refine ⟨z, fun d h hdvd => ?_⟩
  exact uncov D r (fun _ => 1) qs x hbox hnc d h (hin d h _ (top_mem (hd d h).2.1))
    (cyl_of_dvd r (fun _ => 1) d qs x z (box_length D r (fun _ => 1) qs x hbox) hz
      (fun p _ => (hd d h).2.2.natFactorization_le_one p) hdvd)

end SquarefreeBudget

theorem OMA.solution : OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨k, a, n, _, hn, hinj, hcov, _⟩
  let D := Finset.univ.image n
  let r := Function.extend n a (fun _ => 0)
  have hd : ∀ d ∈ D, Odd d ∧ 1 < d ∧ Squarefree d := by
    intro d h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hn i
  obtain ⟨z, hz⟩ := SquarefreeBudget.avoids D r hd
  obtain ⟨i, hi⟩ := hcov z
  apply hz (n i) (Finset.mem_image_of_mem n (Finset.mem_univ i))
  rw [show r (n i) = a i from hinj.extend_apply _ _ _]
  exact Int.modEq_iff_dvd.mp hi.symm
