import OMAReductions.R_oeis_a263979_R1_H2_R1_H2_R1
import Mathlib
open Real

/-! The Euler prime-power sum differs from its positive Gaussian-prime lattice moment by less than
13/10000. The proof bounds higher prime powers and compares the split-prime angle with the
three Chebyshev polynomials in the canonical moment. -/

namespace GaussianH3Comparison

namespace A263979Uniform

def point (v : ℕ × ℕ) : ℂ := ⟨v.1, v.2⟩

end A263979Uniform

namespace A263979Uniform

def vectorNorm (v : ℕ × ℕ) : ℕ := v.1^2 + v.2^2

end A263979Uniform

namespace A263979Uniform

theorem gaussian_prime_of_prime_norm (z : GaussianInt) (hp : z.norm.natAbs.Prime) : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · exact fun h => hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr h)
  · intro a b hab
    rw [hab,Zsqrtd.norm_mul,Int.natAbs_mul] at hp
    rcases Nat.prime_mul_iff.mp hp with h | h
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h.2)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h.2)

end A263979Uniform

namespace A263979Uniform

private theorem pair_of_dvd {z w : GaussianInt}
    (hz : z.norm.natAbs ≠ 0) (hn : z.norm.natAbs = w.norm.natAbs) (hd : z ∣ w) :
    (w.re.natAbs, w.im.natAbs) = (z.re.natAbs, z.im.natAbs) ∨
      (w.re.natAbs, w.im.natAbs) = (z.im.natAbs, z.re.natAbs) := by
  obtain ⟨t,rfl⟩ := hd
  rw [Zsqrtd.norm_mul, Int.natAbs_mul] at hn
  have ht : t.norm.natAbs = 1 := by
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz) (by simpa using hn.symm)
  rw [GaussianInt.natAbs_norm_eq] at ht
  have h : t.re.natAbs = 0 ∨ t.im.natAbs = 0 := by
    by_contra! hab
    have ha : 1 ≤ t.re.natAbs := by omega
    have hb : 1 ≤ t.im.natAbs := by omega
    nlinarith [Nat.mul_self_le_mul_self ha, Nat.mul_self_le_mul_self hb]
  rcases h with h | h
  · have hre := Int.natAbs_eq_zero.mp h
    have him : t.im.natAbs = 1 := by
      simpa [h] using ht
    right
    simp [Zsqrtd.re_mul,Zsqrtd.im_mul,hre,Int.natAbs_mul,him]
  · have him := Int.natAbs_eq_zero.mp h
    have hre : t.re.natAbs = 1 := by
      simpa [h] using ht
    left
    simp [Zsqrtd.re_mul,Zsqrtd.im_mul,him,Int.natAbs_mul,hre]

/-- Any two ordered natural representations of a rational prime as a sum
of two squares agree up to interchanging their coordinates. -/
theorem prime_representation_unique {p a b x y : ℕ} (hp : p.Prime)
    (hab : a^2 + b^2 = p) (hxy : x^2 + y^2 = p) :
    (x,y) = (a,b) ∨ (x,y) = (b,a) := by
  let z : GaussianInt := ⟨a,b⟩
  let w : GaussianInt := ⟨x,y⟩
  have hz : z.norm.natAbs = p := by
    simpa [z,GaussianInt.natAbs_norm_eq,sq] using hab
  have hw : w.norm.natAbs = p := by
    simpa [w,GaussianInt.natAbs_norm_eq,sq] using hxy
  have norms : z.norm = w.norm := by
    have hz' := GaussianInt.abs_natCast_norm z
    have hw' := GaussianInt.abs_natCast_norm w
    rw [hz] at hz'
    rw [hw] at hw'
    exact hz'.symm.trans hw'
  have he : z * star z = w * star w := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj, norms]
  have primez := gaussian_prime_of_prime_norm z (hz ▸ hp)
  have hd : z ∣ w * star w := he ▸ dvd_mul_right z _
  rcases primez.dvd_or_dvd hd with hd | hd
  · simpa [z,w] using pair_of_dvd (hz ▸ hp.ne_zero) (hz.trans hw.symm) hd
  · have hws : (star w).norm.natAbs = p := by simpa using hw
    simpa [z,w] using pair_of_dvd (hz ▸ hp.ne_zero) (hz.trans hws.symm) hd

theorem prime_norm_fibre (B : Finset (ℕ × ℕ)) {p a b : ℕ} (hp : p.Prime)
    (hab : a^2+b^2 = p) (h₁ : (a,b) ∈ B) (h₂ : (b,a) ∈ B) :
    B.filter (fun v => vectorNorm v = p) = {(a,b),(b,a)} := by
  ext v
  obtain ⟨x,y⟩ := v
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    exact prime_representation_unique hp hab h.2
  · rintro (h | h)
    · cases h
      exact ⟨h₁,hab⟩
    · cases h
      exact ⟨h₂,by simpa [vectorNorm,add_comm] using hab⟩

theorem sum_prime_norm_fibre {R : Type*} [AddCommMonoid R]
    (B : Finset (ℕ × ℕ)) (f : ℕ × ℕ → R) {p a b : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hab : a^2+b^2 = p) (h₁ : (a,b) ∈ B) (h₂ : (b,a) ∈ B) :
    ∑ v ∈ B.filter (fun v => vectorNorm v = p), f v = f (a,b) + f (b,a) := by
  have hne : a ≠ b := by
    rintro rfl
    have hd : 2 ∣ p := ⟨a^2,by omega⟩
    exact ho ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  rw [prime_norm_fibre B hp hab h₁ h₂]
  simp [hne]

theorem arg_swap_positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (point (b,a)).arg = Real.pi/2 - (point (a,b)).arg := by
  have nonzero {x y : ℕ} (hx : 0 < x) : point (x,y) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp [point,hx.ne'] at he
  have bounds (x y : ℕ) : 0 ≤ (point (x,y)).arg ∧ (point (x,y)).arg ≤ Real.pi/2 :=
    ⟨Complex.arg_nonneg_iff.mpr (Nat.cast_nonneg _),
      Complex.arg_le_pi_div_two_iff.mpr (Or.inl (Nat.cast_nonneg _))⟩
  have hm := Complex.arg_mul (nonzero (y:=b) ha) (nonzero (y:=a) hb)
    (show (point (a,b)).arg + (point (b,a)).arg ∈ Set.Ioc (-Real.pi) Real.pi from
      ⟨by linarith [(bounds a b).1,(bounds b a).1,pi_pos],
       by linarith [(bounds a b).2,(bounds b a).2]⟩)
  have hi : (point (a,b) * point (b,a)).arg = Real.pi/2 := by
    apply Complex.arg_eq_pi_div_two_iff.mpr
    simp only [Complex.mul_re,Complex.mul_im,point]
    constructor
    · ring
    · positivity
  linarith

/-- All cosine moments of orders divisible by four agree on the two
positive representations of a split prime. -/
theorem cos_swap_positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    cos (4*(j:ℝ)*(point (b,a)).arg) = cos (4*(j:ℝ)*(point (a,b)).arg) := by
  rw [arg_swap_positive ha hb]
  convert cos_nat_mul_two_pi_sub (4*(j:ℝ)*(point (a,b)).arg) j using 2
  ring

theorem coordinates_below_floor {a b : ℕ} {Y : ℝ}
    (h : ((a^2+b^2 : ℕ) : ℝ) < 2*Y) :
    a ≤ ⌊sqrt (2*Y)⌋₊ ∧ b ≤ ⌊sqrt (2*Y)⌋₊ := by
  push_cast at h
  constructor
  · exact Nat.le_floor (le_sqrt_of_sq_le (by linarith [sq_nonneg (b:ℝ)]))
  · exact Nat.le_floor (le_sqrt_of_sq_le (by linarith [sq_nonneg (a:ℝ)]))

end A263979Uniform

namespace A263979ConstantMode

open Finset MeasureTheory

private noncomputable def peakTerm (k : ℕ) : ℝ :=
  (169/16:ℝ)^k / ((k.factorial:ℝ) * ((k+1).factorial:ℝ))

private theorem peakTerm_nonneg (k : ℕ) : 0 ≤ peakTerm k := by unfold peakTerm; positivity

private theorem peakTerm_succ (k : ℕ) :
    peakTerm (k+1) = peakTerm k * ((169/16:ℝ) / ((k+1)*(k+2))) := by
  simp only [peakTerm,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

private theorem peakTerm_tail (k : ℕ) :
    peakTerm (k+8) ≤ peakTerm 8 * (1/4:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+8 = (k+8)+1 by omega, peakTerm_succ, pow_succ, ← mul_assoc (peakTerm 8)]
    apply mul_le_mul ih _ (by positivity) (by positivity [peakTerm_nonneg 8])
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]

private theorem peakTerm_sum : (∑' k : ℕ, peakTerm k) < 301/10 := by
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).mul_left (peakTerm 8)
  have htail : Summable (fun k : ℕ => peakTerm (k+8)) :=
    Summable.of_nonneg_of_le (fun k => peakTerm_nonneg _) peakTerm_tail hgeom.summable
  have hsum : Summable peakTerm := (summable_nat_add_iff 8).mp htail
  have ht := htail.tsum_le_tsum peakTerm_tail hgeom.summable
  rw [hgeom.tsum_eq] at ht
  rw [← hsum.sum_add_tsum_nat_add 8]
  apply (add_le_add (le_refl _) ht).trans_lt
  norm_num [peakTerm, Finset.sum_range_succ, Nat.factorial_succ]

/-- The peak estimate is proved for the exact infinite series in R2. -/
theorem radial_peak :
    let b : ℝ := 13/2
    let h := log 2/2
    let D := (b*cosh b-sinh b)/b^3
    (∑' k : ℕ, (b^2/4)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))) / (4*h*D) < 17/5 := by
  dsimp only
  have hexp : 650 < exp (13/2) := by
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 16)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have hneg := exp_pos (-(13/2))
  have hD : (13/2*cosh (13/2)-sinh (13/2))/(13/2)^3 > 13/2 := by
    rw [gt_iff_lt,lt_div_iff₀ (by norm_num),cosh_eq,sinh_eq]
    linarith only [hexp,hneg]
  have hh : 69/200 < log 2/2 := by linarith [log_two_gt_d9]
  have hlow := mul_lt_mul_of_pos_left hD (by linarith : 0 < 4*(log 2/2))
  rw [div_lt_iff₀ (mul_pos (by linarith) (by linarith))]
  rw [show ((13/2:ℝ)^2/4) = 169/16 by norm_num]
  calc
    _ < (301/10:ℝ) := peakTerm_sum
    _ < (17/5:ℝ)*(4*(log 2/2)*(13/2)) := by linarith only [hh]
    _ < _ := mul_lt_mul_of_pos_left hlow (by norm_num)

end A263979ConstantMode

namespace A263979Uniform

open Finset
noncomputable section

def splitPrimes (Y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*Y⌋₊).filter (fun p => p.Prime ∧ p%4=1 ∧ Y < (p:ℝ) ∧ (p:ℝ) < 2*Y)

def latticePairs (Y : ℝ) : Finset (ℕ × ℕ) :=
  let cap := ⌊sqrt (2*Y)⌋₊
  ((Icc 1 cap) ×ˢ (Icc 1 cap)).filter
    (fun v => (vectorNorm v).Prime ∧ Y < (vectorNorm v : ℝ) ∧ (vectorNorm v : ℝ) < 2*Y)

private theorem mod_four {x y : ℕ} (h : (x^2+y^2).Prime) (hn : x^2+y^2 ≠ 2) :
    (x^2+y^2)%4 = 1 := by
  have odd := h.mod_two_eq_one_iff_ne_two.mpr hn
  have options (a : ℕ) : a^2%4 = 0 ∨ a^2%4 = 1 := by
    have small : ∀ t : Fin 4, t.val^2%4 = 0 ∨ t.val^2%4 = 1 := by decide
    have ha := small ⟨a%4, Nat.mod_lt _ (by decide)⟩
    simpa only [← Nat.pow_mod] using ha
  have hadd := Nat.add_mod (x^2) (y^2) 4
  rcases options x with hx | hx <;> rcases options y with hy | hy <;> omega

private theorem different_from_two {p : ℕ} {Y : ℝ} (hY : 2 ≤ Y) (hp : Y < p) : p ≠ 2 := by
  rintro rfl
  norm_num at hp
  linarith

theorem mem_splitPrimes_of_mem_lattice {Y : ℝ} (hY : 2 ≤ Y) {v : ℕ × ℕ}
    (hv : v ∈ latticePairs Y) : vectorNorm v ∈ splitPrimes Y := by
  obtain ⟨hp,hl,hu⟩ := (mem_filter.mp hv).2
  have hn := different_from_two hY hl
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,Nat.le_floor hu.le⟩,
    hp,mod_four hp hn,hl,hu⟩

theorem positive_representation_in_annulus {Y : ℝ} {p : ℕ} (hp : p ∈ splitPrimes Y) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a^2+b^2=p ∧ (a,b) ∈ latticePairs Y ∧ (b,a) ∈ latticePairs Y := by
  obtain ⟨prime,hm,hl,hu⟩ := (mem_filter.mp hp).2
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨a,b,hn⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have ha : 0<a := by
    by_contra! h
    have hh : a=0 := by omega
    have eq : b^2=p := by simpa [hh] using hn
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ prime)
  have hb : 0<b := by
    by_contra! h
    have hh : b=0 := by omega
    have eq : a^2=p := by simpa [hh] using hn
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ prime)
  have cap := coordinates_below_floor (a:=a) (b:=b) (Y:=Y) (hn ▸ hu)
  let I := Icc 1 ⌊sqrt (2*Y)⌋₊
  have hbox : (a,b) ∈ I ×ˢ I :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨ha,cap.1⟩,mem_Icc.mpr ⟨hb,cap.2⟩⟩
  have hbox' : (b,a) ∈ I ×ˢ I :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hb,cap.2⟩,mem_Icc.mpr ⟨ha,cap.1⟩⟩
  have hnorm : vectorNorm (a,b)=p := hn
  have hnorm' : vectorNorm (b,a)=p := by simpa [vectorNorm,add_comm] using hn
  exact ⟨a,b,ha,hb,hn,mem_filter.mpr ⟨hbox,hnorm ▸ prime,hnorm ▸ hl,hnorm ▸ hu⟩,
    mem_filter.mpr ⟨hbox',hnorm' ▸ prime,hnorm' ▸ hl,hnorm' ▸ hu⟩⟩

end
end A263979Uniform

namespace A263979HeckeBudget

/-- The rational prime powers contribute less than 0.0013 at every scale. -/
theorem prime_power_budget {Y : ℝ} (hY : 8000000000 ≤ Y) :
    (2 * (17 / 5) / Y) * sqrt (2 * Y) * log (sqrt (2 * Y)) <
      13 / 10000 := by
  have hroot : 126000 ≤ sqrt (2 * Y) := by
    apply le_sqrt_of_sq_le
    linarith
  have hlog : log 126000 < 12 := by
    apply (log_lt_iff_lt_exp (by norm_num)).2
    have hb : (8 / 3 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    rw [show (12 : ℝ) = (12 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (show (126000 : ℝ) < (8 / 3 : ℝ)^12 by norm_num).trans
      (pow_lt_pow_left₀ hb (by norm_num) (by norm_num))
  have hex : exp 1 ≤ 126000 := by linarith [exp_one_lt_d9]
  have hmono := log_div_self_antitoneOn (a := 126000) (b := sqrt (2 * Y))
    hex (hex.trans hroot) hroot
  have hYpos : 0 < Y := by linarith
  have hs : 0 < sqrt (2 * Y) := by linarith
  have heq : (2 * (17 / 5) / Y) * sqrt (2 * Y) * log (sqrt (2 * Y)) =
      (4 * (17 / 5)) * (log (sqrt (2 * Y)) / sqrt (2 * Y)) := by
    field_simp
    rw [sq_sqrt (by positivity : 0 ≤ 2 * Y)]
    ring
  rw [heq]
  calc
    _ ≤ (4 * (17 / 5)) * (log 126000 / 126000) :=
      mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ < (4 * (17 / 5)) * (12 / 126000) := by gcongr
    _ < _ := by norm_num

end A263979HeckeBudget

namespace A263979Hecke

open Finset
open scoped ComplexConjugate
noncomputable section

/-- Local logarithmic derivative coefficient divided by log p. The split
prime has two conjugate parameters, the inert prime has residue degree two,
and the ramified prime has the parameter (−1)^j. -/
def localTrace (j : ℕ) (θ : ℕ → ℝ) (p k : ℕ) : ℝ :=
  if p = 2 then (-1:ℝ)^(j*k)
  else if p % 4 = 1 then 2*cos ((4:ℝ)*j*k*θ p)
  else if Even k then 2 else 0

theorem localTrace_bound (j : ℕ) (θ : ℕ → ℝ) (p k : ℕ) : |localTrace j θ p k| ≤ 2 := by
  unfold localTrace
  split
  · simp [abs_pow]
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_cos_le_one (4*(j:ℝ)*k*θ p)]
  split <;> norm_num

/-- There is at most one exponent of any p≥2 in an open dyadic annulus. -/
theorem exponent_unique {Y : ℝ} {p k l : ℕ} (hp : 2 ≤ p)
    (hk : Y < (p:ℝ)^k ∧ (p:ℝ)^k < 2*Y)
    (hl : Y < (p:ℝ)^l ∧ (p:ℝ)^l < 2*Y) : k=l := by
  have asymmetric (a b : ℕ) (hab : a<b) (ha : Y < (p:ℝ)^a) (hb : (p:ℝ)^b < 2*Y) :
      False := by
    have hp' : (2:ℝ) ≤ p := mod_cast hp
    have h₁ : 2*(p:ℝ)^a ≤ (p:ℝ)^(a+1) := by
      rw [pow_succ,mul_comm]
      gcongr
    have h₂ : (p:ℝ)^(a+1) ≤ (p:ℝ)^b := pow_le_pow_right₀ (by linarith) hab
    linarith
  rcases lt_trichotomy k l with h | h | h
  · exact (asymmetric _ _ h hk.1 hl.2).elim
  · exact h
  · exact (asymmetric _ _ h hl.1 hk.2).elim

/-- The true finite sum of higher local Euler coefficients fits the 0.0013
budget, uniformly in the mode and the angles. The radial numerator W is
bounded above in absolute value by the previously certified peak 17/5. -/
theorem higher_power_discard (Y : ℝ) (hY : 8000000000 ≤ Y)
    (E : Finset (ℕ×ℕ)) (j : ℕ) (θ : ℕ → ℝ) (W : ℕ → ℝ)
    (hE : ∀ e ∈ E, e.1.Prime ∧ 2 ≤ e.2 ∧
      Y < (e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2 < 2*Y)
    (hW : ∀ e ∈ E, |W (e.1^e.2)| ≤ 17/5) :
    |∑ e ∈ E, (W (e.1^e.2) / (e.1:ℝ)^e.2) * log e.1 *
      localTrace j θ e.1 e.2| < 13/10000 := by
  let R := sqrt (2*Y)
  have hYpos : 0<Y := by linarith
  have root (e : ℕ×ℕ) (he : e∈E) : (e.1:ℝ) ≤ R := by
    obtain ⟨hp,hk,_,hu⟩ := hE e he
    apply le_sqrt_of_sq_le
    exact (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hk).trans hu.le
  have hcard : E.card ≤ ⌊R⌋₊ := by
    have bd : E.card ≤ (Icc 1 ⌊R⌋₊).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro e he
        exact mem_Icc.mpr ⟨(hE e he).1.one_le,Nat.le_floor (root e he)⟩
      · rintro ⟨p,k⟩ hk ⟨q,l⟩ hl heq
        change p=q at heq
        subst q
        have eq := exponent_unique (hE _ hk).1.two_le (hE _ hk).2.2 (hE _ hl).2.2
        exact Prod.ext rfl eq
    simpa using bd
  have hR : 1 ≤ R := le_sqrt_of_sq_le (by linarith)
  have hcard' : (E.card:ℝ) ≤ R :=
    (show (E.card:ℝ) ≤ (⌊R⌋₊:ℝ) by exact_mod_cast hcard).trans
      (Nat.floor_le (by linarith))
  have term (e : ℕ×ℕ) (he : e ∈ E) :
      |(W (e.1^e.2) / (e.1:ℝ)^e.2) * log e.1 * localTrace j θ e.1 e.2|
          ≤ (17/5/Y)*log R*2 := by
    obtain ⟨hp,_,hl,_⟩ := hE e he
    have h₁ : |W (e.1^e.2)| / (e.1:ℝ)^e.2 ≤ 17/5/Y :=
      div_le_div₀ (by norm_num) (hW _ he) hYpos hl.le
    have h₂ : |log e.1| ≤ log R := by
      rw [abs_of_nonneg (log_nonneg (by exact_mod_cast hp.one_le))]
      exact log_le_log (by exact_mod_cast hp.pos) (root _ he)
    rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (e.1:ℝ)^e.2)]
    exact mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
      (localTrace_bound _ _ _ _) (abs_nonneg _) (mul_nonneg (by positivity) (log_nonneg hR))
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans ?_)
    (A263979HeckeBudget.prime_power_budget hY)
  calc
    _ ≤ ∑ _e ∈ E, (17/5/Y)*log R*2 := sum_le_sum term
    _ = (E.card:ℝ)*((17/5/Y)*log R*2) := by simp
    _ ≤ R*((17/5/Y)*log R*2) :=
      mul_le_mul_of_nonneg_right hcard' (by positivity [log_nonneg hR])
    _ = _ := by dsimp [R]; ring

/-- Prime powers in the annulus, indexed by the rational prime and exponent. -/
def annularPowers (Y : ℝ) : Finset (ℕ×ℕ) :=
  ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e =>
    e.1.Prime ∧ Y < (e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2 < 2*Y

theorem mem_annularPowers {Y : ℝ} {p k : ℕ} :
    (p,k) ∈ annularPowers Y ↔ p.Prime ∧ 0<k ∧ Y < (p:ℝ)^k ∧ (p:ℝ)^k < 2*Y := by
  constructor
  · intro h
    obtain ⟨hb,hp,hl,hu⟩ := mem_filter.mp h
    exact ⟨hp,(mem_Icc.mp (mem_product.mp hb).2).1,hl,hu⟩
  · rintro ⟨hp,hk,hl,hu⟩
    have hpn : p ≤ p^k := by
      simpa using (Nat.pow_le_pow_right hp.pos (show 1≤k from hk))
    have hkn : k ≤ p^k :=
      (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left hp.two_le k)
    have lim : p^k ≤ ⌊2*Y⌋₊ := Nat.le_floor (by exact_mod_cast hu.le)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpn.trans lim⟩,
      mem_Icc.mpr ⟨hk,hkn.trans lim⟩⟩,hp,hl,hu⟩

/-- The full annular logarithmic-derivative sum differs from the first
split-prime Fourier moment by less than the uniform prime-power budget. -/
theorem annular_euler_comparison (Y : ℝ) (hY : 8000000000 ≤ Y)
    (j : ℕ) (θ : ℕ → ℝ) (W : ℕ → ℝ)
    (hW : ∀ m : ℕ, Y < (m:ℝ) → (m:ℝ) < 2*Y → |W m| ≤ 17/5) :
    |(∑ e ∈ annularPowers Y, (W (e.1^e.2)/(e.1:ℝ)^e.2)*log e.1*localTrace j θ e.1 e.2) -
      2 * ∑ p ∈ A263979Uniform.splitPrimes Y, (W p/p)*log p*cos (4*(j:ℝ)*θ p)| <
      13/10000 := by
  let F (e : ℕ×ℕ) := (W (e.1^e.2)/(e.1:ℝ)^e.2)*log e.1*localTrace j θ e.1 e.2
  let G (p : ℕ) := (W p/p)*log p*cos (4*(j:ℝ)*θ p)
  let S := A263979Uniform.splitPrimes Y
  let A := annularPowers Y
  have first : ∑ e ∈ A.filter (fun e => e.2=1), F e = 2 * ∑ p ∈ S, G p := by
    have he : A.filter (fun e => e.2=1) =
        ((Icc 2 ⌊2*Y⌋₊).filter (fun p : ℕ => p.Prime ∧ Y<(p:ℝ) ∧ (p:ℝ)<2*Y)) ×ˢ ({1} : Finset ℕ) := by
      ext ⟨p,k⟩
      simp only [A,mem_filter,mem_annularPowers,mem_product,mem_singleton]
      constructor
      · rintro ⟨⟨hp,_,hl,hu⟩,rfl⟩
        simp only [pow_one] at hl hu
        exact ⟨⟨mem_Icc.mpr ⟨hp.two_le,Nat.le_floor hu.le⟩,hp,hl,hu⟩,rfl⟩
      · rintro ⟨⟨_,hp,hl,hu⟩,rfl⟩
        exact ⟨⟨hp,by decide,by simpa using hl,by simpa using hu⟩,rfl⟩
    rw [he,sum_product,mul_sum]
    simp only [sum_singleton]
    let P := (Icc 2 ⌊2*Y⌋₊).filter (fun p : ℕ => p.Prime ∧ Y < (p:ℝ) ∧ (p:ℝ) < 2*Y)
    have sub : S ⊆ P := by
      intro p hp
      obtain ⟨hb,hq,_,hl,hu⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,(mem_Icc.mp hb).2⟩,hq,hl,hu⟩
    calc
      _ = ∑ p ∈ S, F (p,1) := by
        symm
        apply sum_subset sub
        intro p hp hs
        obtain ⟨hb,hq,hl,hu⟩ := mem_filter.mp hp
        have hne : p≠2 := by rintro rfl; norm_num at hl; linarith
        have hm : p%4≠1 := by
          intro hm
          exact hs (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_le,(mem_Icc.mp hb).2⟩,hq,hm,hl,hu⟩)
        simp [F,localTrace,hne,hm]
      _ = _ := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨_,hq,hm,hl,_⟩ := mem_filter.mp hp
        have hne : p≠2 := by rintro rfl; norm_num at hl; linarith
        simp [F,G,localTrace,hne,hm]
        ring
  have rest := higher_power_discard Y hY (A.filter (fun e => ¬e.2=1)) j θ W
    (by
      rintro ⟨p,k⟩ h
      obtain ⟨hpk,hne⟩ := mem_filter.mp h
      obtain ⟨hp,hk,hl,hu⟩ := mem_annularPowers.mp hpk
      exact ⟨hp,by change k ≠ 1 at hne; omega,hl,hu⟩)
    (by
      rintro ⟨p,k⟩ h
      obtain ⟨_,_,hl,hu⟩ := mem_annularPowers.mp (mem_filter.mp h).1
      exact hW _ (by exact_mod_cast hl) (by exact_mod_cast hu))
  change |(∑ e ∈ A, F e) - 2*∑ p ∈ S, G p| < _
  rw [← sum_filter_add_sum_filter_not A (fun e => e.2=1) F,first,add_sub_cancel_left]
  exact rest

open A263979Uniform

/-- One positive representative for each split prime. The Fourier moment
does not depend on choosing either of the two possible coordinate orders. -/
def primePoint (p : ℕ) : ℕ×ℕ := by
  classical
  exact if h : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ vectorNorm v=p then Classical.choose h else (0,0)

def primeAngle (p : ℕ) : ℝ := (point (primePoint p)).arg

theorem lattice_mode_reindex (Y : ℝ) (hY : 8000000000 ≤ Y) (j : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ latticePairs Y, f (vectorNorm v)*cos (4*(j:ℝ)*(point v).arg) =
      2 * ∑ p ∈ splitPrimes Y, f p*cos (4*(j:ℝ)*primeAngle p) := by
  have small : 2 ≤ Y := by linarith
  rw [← sum_fiberwise_of_maps_to (fun _ hv => mem_splitPrimes_of_mem_lattice small hv)
    (fun v => f (vectorNorm v)*cos (4*(j:ℝ)*(point v).arg)), mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨a,b,ha,hb,hab,h₁,h₂⟩ := positive_representation_in_annulus hp
  obtain ⟨hprime,_,hl,_⟩ := (mem_filter.mp hp).2
  have hn : p ≠ 2 := by rintro rfl; norm_num at hl; linarith
  have hex : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ vectorNorm v=p := ⟨(a,b),ha,hb,hab⟩
  have hs : vectorNorm (primePoint p)=p := by
    simp only [primePoint,dif_pos hex]
    exact (Classical.choose_spec hex).2.2
  have hangle : cos (4*(j:ℝ)*primeAngle p) = cos (4*(j:ℝ)*(point (a,b)).arg) := by
    rcases prime_representation_unique hprime hab hs with h | h
    · change cos (_*(point (primePoint p)).arg) = _
      rw [show primePoint p=(a,b) from h]
    · change cos (_*(point (primePoint p)).arg) = _
      rw [show primePoint p=(b,a) from h,cos_swap_positive ha hb j]
  have hn₁ : vectorNorm (a,b)=p := hab
  have hn₂ : vectorNorm (b,a)=p := by simpa [vectorNorm,add_comm] using hab
  rw [sum_prime_norm_fibre _ _ hprime hn hab h₁ h₂,hn₁,hn₂,cos_swap_positive ha hb j,hangle,
    two_mul]

/-- The Euler-prime-power error applies directly to the ordered lattice
Fourier moments of the Sondow reduction. -/
theorem annular_lattice_comparison (Y : ℝ) (hY : 8000000000 ≤ Y)
    (j : ℕ) (W : ℕ → ℝ) (hW : ∀ m : ℕ, Y < (m:ℝ) → (m:ℝ) < 2*Y → |W m| ≤ 17/5) :
    |(∑ e ∈ annularPowers Y, (W (e.1^e.2)/(e.1:ℝ)^e.2)*log e.1*
        localTrace j primeAngle e.1 e.2) -
      ∑ v ∈ latticePairs Y, (W (vectorNorm v)/vectorNorm v)*log (vectorNorm v)*
        cos (4*(j:ℝ)*(point v).arg)| < 13/10000 := by
  rw [lattice_mode_reindex Y hY j (fun p => (W p/p)*log p)]
  exact annular_euler_comparison Y hY j primeAngle W hW

end
end A263979Hecke

namespace A263979LogRadial

/-- Log coordinates measured from the geometric mean of the annulus radii. -/
theorem log_left (Y : ℝ) (hY : 0 < Y) :
    log (Y/(sqrt 2*Y)) = -(log 2/2) := by
  have hX : 0 < sqrt 2*Y := by positivity
  rw [log_div hY.ne' hX.ne', log_mul (by positivity) hY.ne', log_sqrt (by norm_num)]
  ring

theorem log_right (Y : ℝ) (hY : 0 < Y) :
    log ((2*Y)/(sqrt 2*Y)) = log 2/2 := by
  have hX : 0 < sqrt 2*Y := by positivity
  rw [log_div (by positivity) hX.ne', log_mul (by norm_num : (2:ℝ) ≠ 0) hY.ne',
    log_mul (by positivity) hY.ne', log_sqrt (by norm_num)]
  ring

theorem log_monotone (Y : ℝ) (hY : 0 < Y) :
    StrictMonoOn (fun t : ℝ => log (t/(sqrt 2*Y))) (Set.Ioi 0) := by
  intro a ha c _ hac
  have hX : 0 < sqrt 2*Y := by positivity
  exact log_lt_log (div_pos ha hX) (div_lt_div_of_pos_right hac hX)

end A263979LogRadial

namespace A263979RadialNormalizer

open MeasureTheory

/-- The integral of the radial series reduces to this expansion of the
normalizing factor from its hyperbolic form. -/
theorem hasSum_normalizer (b : ℝ) (hb : b ≠ 0) :
    HasSum (fun n : ℕ => 2 * ((n : ℝ) + 1) * b ^ (2*n) / ((2*n+3).factorial : ℝ))
      ((b * cosh b - sinh b) / b^3) := by
  let a (n : ℕ) : ℝ := b * (b ^ (2*n) / ((2*n).factorial : ℝ)) -
    b ^ (2*n+1) / ((2*n+1).factorial : ℝ)
  have hs : HasSum a (b * cosh b - sinh b) :=
    ((hasSum_cosh b).mul_left b).sub (hasSum_sinh b)
  have ha : a 0 = 0 := by norm_num [a]
  have hshift : HasSum (fun n : ℕ => a (n+1)) (b * cosh b - sinh b) := by
    simpa [ha] using (hasSum_nat_add_iff' 1).2 hs
  have hterm (n : ℕ) : a (n+1) / b^3 =
      2 * ((n : ℝ) + 1) * b ^ (2*n) / ((2*n+3).factorial : ℝ) := by
    have hf : ((2*n+3).factorial : ℝ) = ((2:ℝ)*n+3) * ((2*n+2).factorial : ℝ) := by
      rw [show 2*n+3 = (2*n+2)+1 by omega, Nat.factorial_succ]
      push_cast
      ring
    dsimp only [a]
    rw [show 2*(n+1) = 2*n+2 by omega, show 2*n+2+1 = 2*n+3 by omega, hf]
    rw [show 2*n+3 = (2*n+2)+1 by omega, pow_succ b (2*n+2), pow_add b (2*n) 2]
    have hfactorial : ((2*n+2).factorial : ℝ) ≠ 0 := by positivity
    have hlinear : (2:ℝ)*n+3 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [← hterm]
  exact hshift.div_const _

theorem normalizer_pos (b : ℝ) (hb : b ≠ 0) :
    0 < (b * cosh b - sinh b) / b^3 := by
  have hh := hasSum_normalizer b hb
  have h := hh.summable.sum_le_tsum {0} (fun n _ => by
    rw [pow_mul b 2 n]
    positivity)
  rw [hh.tsum_eq] at h
  norm_num at h
  linarith

end A263979RadialNormalizer

namespace A263979RadialShape

/-- The radial cross section with signed squared disk radius r, before normalization. -/
noncomputable def disk (b r : ℝ) : ℝ :=
  r * ∑' k : ℕ, ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))

noncomputable def profile (b x : ℝ) : ℝ := disk b (1-x^2)

private theorem coeff_summable (b r : ℝ) (hr : 0 ≤ r) :
    Summable (fun k : ℕ => ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    (summable_pow_div_factorial ((b^2/4)*r))
  intro n
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h : 1 ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  exact le_mul_of_one_le_right (by positivity) h

theorem disk_monotone (b : ℝ) : MonotoneOn (disk b) (Set.Ici 0) := by
  intro r hr s hs hrs
  change 0 ≤ r at hr
  change 0 ≤ s at hs
  unfold disk
  apply mul_le_mul hrs _ (tsum_nonneg fun k => by positivity) hs
  apply (coeff_summable b r hr).tsum_le_tsum _ (coeff_summable b s hs)
  intro k
  gcongr

private theorem sq_rad_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ 1-x^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ 1+x by linarith [hx.1]) (sub_nonneg.mpr hx.2)]

theorem profile_nonneg (b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ profile b x := by
  have hr := sq_rad_nonneg hx
  unfold profile disk
  exact mul_nonneg hr (tsum_nonneg fun k => by positivity)

theorem profile_of_clipped (b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    disk b (max 0 (1-x^2)) = profile b x := by rw [max_eq_right (sq_rad_nonneg hx)]; rfl

theorem profile_increasing (b : ℝ) : MonotoneOn (profile b) (Set.Icc (-1:ℝ) 0) := by
  intro x hx y hy hxy
  apply disk_monotone b (sq_rad_nonneg ⟨hx.1, by linarith [hx.2]⟩)
    (sq_rad_nonneg ⟨hy.1, by linarith [hy.2]⟩)
  have hs : 0 ≤ -(x+y) := by linarith [hx.2,hy.2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hs]

theorem profile_decreasing (b : ℝ) : AntitoneOn (profile b) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  apply disk_monotone b (sq_rad_nonneg ⟨by linarith [hy.1],hy.2⟩)
    (sq_rad_nonneg ⟨by linarith [hx.1],hx.2⟩)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)]

end A263979RadialShape

namespace A263979ConstantMode

open Set MeasureTheory

private noncomputable def halfWidth : ℝ := log 2 / 2
private noncomputable def tilt : ℝ := 13 / 2
private noncomputable def normalizer : ℝ := (tilt * cosh tilt - sinh tilt) / tilt^3
private noncomputable def center (Y : ℝ) : ℝ := sqrt 2 * Y
private noncomputable def logRadius (Y t : ℝ) : ℝ := log (t / center Y)

private noncomputable def scaledProfile (u : ℝ) : ℝ :=
  A263979RadialShape.profile tilt (u / halfWidth) / (4 * halfWidth * normalizer)

/-- The normalized signed profile, evaluated at the logarithmic norm. -/
noncomputable def radialWeight (Y t : ℝ) : ℝ := scaledProfile (logRadius Y t)

private noncomputable def abelWeight (Y t : ℝ) : ℝ := radialWeight Y t / t

/-- The expression from the reduction with the two positive parts. -/
noncomputable def clippedWeight (Y t : ℝ) : ℝ :=
  max 0 ((log t / t) *
    A263979RadialShape.disk tilt (max 0 (1 - (logRadius Y t / halfWidth)^2)) /
      (4 * halfWidth * normalizer))

private theorem halfWidth_pos : 0 < halfWidth := by
  unfold halfWidth
  have h := log_pos (show (1 : ℝ) < 2 by norm_num)
  positivity

private theorem tilt_ne_zero : tilt ≠ 0 := by norm_num [tilt]

private theorem normalizingFactor_pos : 0 < 4 * halfWidth * normalizer :=
  mul_pos (mul_pos (by norm_num) halfWidth_pos)
    (A263979RadialNormalizer.normalizer_pos tilt tilt_ne_zero)

private theorem scaledProfile_nonneg {u : ℝ} (hu : u ∈ Icc (-halfWidth) halfWidth) :
    0 ≤ scaledProfile u := by
  unfold scaledProfile
  refine div_nonneg (A263979RadialShape.profile_nonneg tilt ⟨?_, ?_⟩) normalizingFactor_pos.le
  · exact (le_div_iff₀ halfWidth_pos).2 (by simpa using hu.1)
  · exact (div_le_iff₀ halfWidth_pos).2 (by simpa using hu.2)

private theorem scaledProfile_rising : MonotoneOn scaledProfile (Icc (-halfWidth) 0) := by
  intro u hu v hv huv
  unfold scaledProfile
  apply div_le_div_of_nonneg_right _ normalizingFactor_pos.le
  apply A263979RadialShape.profile_increasing tilt
    ⟨(le_div_iff₀ halfWidth_pos).2 (by simpa using hu.1), div_nonpos_of_nonpos_of_nonneg hu.2 halfWidth_pos.le⟩
    ⟨(le_div_iff₀ halfWidth_pos).2 (by simpa using hv.1), div_nonpos_of_nonpos_of_nonneg hv.2 halfWidth_pos.le⟩
  exact div_le_div_of_nonneg_right huv halfWidth_pos.le

private theorem scaledProfile_falling : AntitoneOn scaledProfile (Icc 0 halfWidth) := by
  intro u hu v hv huv
  unfold scaledProfile
  apply div_le_div_of_nonneg_right _ normalizingFactor_pos.le
  apply A263979RadialShape.profile_decreasing tilt
    ⟨div_nonneg hu.1 halfWidth_pos.le, (div_le_iff₀ halfWidth_pos).2 (by simpa using hu.2)⟩
    ⟨div_nonneg hv.1 halfWidth_pos.le, (div_le_iff₀ halfWidth_pos).2 (by simpa using hv.2)⟩
  exact div_le_div_of_nonneg_right huv halfWidth_pos.le

private theorem scaledProfile_peak : scaledProfile 0 < 17 / 5 := by
  simpa [scaledProfile, A263979RadialShape.profile, A263979RadialShape.disk, normalizer,
    halfWidth, tilt] using radial_peak

private theorem logRadius_mem {Y t : ℝ} (hY : 0 < Y) (ht : t ∈ Icc Y (2*Y)) :
    logRadius Y t ∈ Icc (-halfWidth) halfWidth := by
  have htpos : 0 < t := hY.trans_le ht.1
  have mono : StrictMonoOn (logRadius Y) (Ioi 0) := A263979LogRadial.log_monotone Y hY
  have left : logRadius Y Y = -halfWidth := A263979LogRadial.log_left Y hY
  have right : logRadius Y (2*Y) = halfWidth := A263979LogRadial.log_right Y hY
  constructor
  · rw [← left]
    exact mono.monotoneOn hY htpos ht.1
  · rw [← right]
    exact mono.monotoneOn htpos (by linarith : 0 < 2*Y) ht.2

theorem radialWeight_in_annulus {Y t : ℝ} (hY : 0 < Y) (ht : t ∈ Icc Y (2*Y)) :
    |radialWeight Y t| ≤ 17 / 5 := by
  have hu := logRadius_mem hY ht
  unfold radialWeight
  rw [abs_of_nonneg (scaledProfile_nonneg hu)]
  apply le_trans _ scaledProfile_peak.le
  rcases le_total (logRadius Y t) 0 with h | h
  · exact scaledProfile_rising ⟨hu.1,h⟩ ⟨by linarith [halfWidth_pos],le_rfl⟩ h
  · exact scaledProfile_falling ⟨le_rfl,halfWidth_pos.le⟩ ⟨h,hu.2⟩ h

private theorem clippedWeight_eq {Y t : ℝ} (ht : 1 ≤ t)
    (hu : logRadius Y t ∈ Icc (-halfWidth) halfWidth) :
    clippedWeight Y t = abelWeight Y t * log t := by
  have hx : logRadius Y t / halfWidth ∈ Icc (-1:ℝ) 1 :=
    ⟨(le_div_iff₀ halfWidth_pos).2 (by simpa using hu.1),
      (div_le_iff₀ halfWidth_pos).2 (by simpa using hu.2)⟩
  unfold clippedWeight
  rw [A263979RadialShape.profile_of_clipped tilt hx]
  have heq : (log t / t) * A263979RadialShape.profile tilt (logRadius Y t / halfWidth) /
      (4 * halfWidth * normalizer) = abelWeight Y t * log t := by
    unfold abelWeight radialWeight scaledProfile
    ring
  rw [heq, max_eq_right]
  exact mul_nonneg (div_nonneg (scaledProfile_nonneg hu) (by linarith)) (log_nonneg ht)

theorem clippedWeight_eq_radialWeight {Y t : ℝ} (hY : 1 ≤ Y) (ht : t ∈ Icc Y (2*Y)) :
    clippedWeight Y t = radialWeight Y t * log t / t := by
  rw [clippedWeight_eq (hY.trans ht.1) (logRadius_mem (by linarith) ht)]
  unfold abelWeight
  ring

end A263979ConstantMode

namespace A263979Hecke

open Finset A263979Uniform A263979ConstantMode
noncomputable section

/-- Explicit weighted logarithmic-derivative moment in the open annulus,
indexed by rational primes and their powers. -/
def eulerMoment (Y : ℝ) (j : ℕ) : ℝ :=
  ∑ e ∈ annularPowers Y, (radialWeight Y (e.1^e.2:ℕ) / (e.1:ℝ)^e.2) *
    log e.1 * localTrace j primeAngle e.1 e.2

def latticeMoment (Y : ℝ) (j : ℕ) : ℝ :=
  ∑ v ∈ latticePairs Y, clippedWeight Y (vectorNorm v) *
    cos (4*(j:ℝ)*(point v).arg)

theorem exact_mode_error (Y : ℝ) (hY : 8000000000 ≤ Y) (j : ℕ) :
    |eulerMoment Y j - latticeMoment Y j| < 13/10000 := by
  have hw (m : ℕ) (hl : Y < (m:ℝ)) (hu : (m:ℝ) < 2*Y) :
      |radialWeight Y m| ≤ 17/5 :=
    radialWeight_in_annulus (by linarith) ⟨hl.le,hu.le⟩
  have h := annular_lattice_comparison Y hY j (fun m => radialWeight Y m) hw
  have eqn : latticeMoment Y j = ∑ v ∈ latticePairs Y,
      (radialWeight Y (vectorNorm v)/vectorNorm v)*log (vectorNorm v)*
        cos (4*(j:ℝ)*(point v).arg) := by
    apply sum_congr rfl
    intro v hv
    obtain ⟨_,hl,hu⟩ := (mem_filter.mp hv).2
    rw [clippedWeight_eq_radialWeight (by linarith : 1≤Y) ⟨hl.le,hu.le⟩]
    ring
  rw [eqn]
  exact h

end
end A263979Hecke

namespace A263979Hecke

open Finset A263979Uniform A263979ConstantMode

/-- Just the upper side of the higher-prime-power correction is needed
for the constant angular mode. -/
theorem zero_mode_comparison (Y : ℝ) (hY : 8000000000 ≤ Y) :
    (∑ e ∈ annularPowers Y, (radialWeight Y (e.1^e.2:ℕ) / (e.1:ℝ)^e.2) *
      log e.1 *
        (if e.1=2 then 1 else if e.1%4=1 then 2 else if Even e.2 then 2 else 0)) -
      (∑ v ∈ latticePairs Y, clippedWeight Y (vectorNorm v)) < 13/10000 := by
  have h := (abs_lt.mp (exact_mode_error Y hY 0)).2
  simpa only [eulerMoment, latticeMoment, localTrace, Nat.zero_mul, pow_zero,
    Nat.cast_zero, mul_zero, zero_mul, cos_zero, mul_one] using h

end A263979Hecke

end GaussianH3Comparison

theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H2_R1.H1 := by
  intro Y hBig
  have hY : (8000000000:ℝ) ≤ Y := by linarith
  dsimp only
  exact GaussianH3Comparison.A263979Hecke.zero_mode_comparison Y hY
