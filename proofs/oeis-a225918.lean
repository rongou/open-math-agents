import OMAStatements.S_oeis_a225918

/-! Disproof of OMA.S_oeis_a225918.main via its shift-6 conjunct linearlyRecurrent 6.
Credit: @Mapika for the shift-6 harmonic block spectral and PackedSchur disproof on main
(proofs/oeis-a225921.lean, PR #129492, research issue #123776), and @JinhyeokYun for noting
the exact endpoint identification OMA.S_oeis_a225918.a 6 n = A225921(n+1). -/

section ShiftSixModel
namespace OMA.ShiftSix

noncomputable def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, sInf {k : ℕ | (∑ i ∈ Finset.Ioc p.1 p.2, (1 : ℚ) / ((i : ℚ) + 6)) <
      ∑ i ∈ Finset.Ioc p.2 k, (1 : ℚ) / ((i : ℚ) + 6)})

noncomputable def pairSeq : ℕ → ℕ × ℕ
  | 0 => (1, 14)
  | n + 1 => step (pairSeq n)

noncomputable def a (n : ℕ) : ℕ := (pairSeq (n - 1)).1

end OMA.ShiftSix
end ShiftSixModel

section
namespace HarmonicSpectral

def Eventual (a : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
      (a (n+d) : ℚ) = ∑ i : Fin d, c i * a (n+i)



end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

def solves {d : ℕ} (c : Fin d → ℚ) (s : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (s (n+d) : ℚ) = ∑ j : Fin d, c j * s (n+j)

private def solutions {d : ℕ} (c : Fin d → ℚ) : Submodule ℤ (ℕ → ℤ) where
  carrier := {s | solves c s}
  zero_mem' := by simp [solves]
  add_mem' := by
    intro a b ha hb n
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [ha n,hb n]
  smul_mem' := by
    intro a b hb n
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    rw [hb n, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private def initial {d : ℕ} (c : Fin d → ℚ) : solutions c →ₗ[ℤ] (Fin d → ℤ) where
  toFun s j := s.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem initial_injective {d : ℕ} (c : Fin d → ℚ) :
    Function.Injective (initial c) := by
  intro a b hab
  apply Subtype.ext
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · exact congrFun hab ⟨n,hn⟩
    · let k := n-d
      have hkd : k+d=n := by omega
      have hh : (a.val (k+d) : ℚ) = (b.val (k+d) : ℚ) := by
        rw [a.property k,b.property k]
        apply Finset.sum_congr rfl
        intro j _
        rw [ih (k+j) (by have := j.isLt; omega)]
      rw [hkd] at hh
      exact_mod_cast hh

private def shift {d : ℕ} (c : Fin d → ℚ) : Module.End ℤ (solutions c) where
  toFun s := ⟨fun n => s.val (n+1),fun n => by simpa [Nat.add_right_comm] using s.property (n+1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_pow {d : ℕ} (c : Fin d → ℚ) (i : ℕ) (s : solutions c) (n : ℕ) :
    ((shift c ^ i) s).val n = s.val (n+i) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (ih (n+1)).trans (by rw [show n+1+i = n+(i+1) by omega])

private theorem apply_poly {d : ℕ} (c : Fin d → ℚ) (p : ℤ[X]) (s : solutions c) (n : ℕ) :
    ((aeval (shift c) p) s).val n = ∑ i ∈ p.support, p.coeff i * s.val (n+i) := by
  rw [aeval_def, eval₂_eq_sum]
  change ((p.sum fun i b => (algebraMap ℤ (Module.End ℤ (solutions c))) b * shift c ^ i) s).val n = _
  unfold Polynomial.sum
  simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (p.coeff i) * ((shift c ^ i) s).val n = _
  rw [shift_pow]

/-- The original cutoff is preserved even when the rational companion map itself
does not preserve the full integer lattice. -/
theorem integral_tail {d N : ℕ} (c : Fin d → ℚ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ N, (a (n+d) : ℚ) = ∑ j : Fin d, c j * a (n+j)) :
    ∃ p : ℤ[X], p.Monic ∧ ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0 := by
  let : Module.Finite ℤ (solutions c) := Module.Finite.of_injective (initial c) (initial_injective c)
  obtain ⟨p,hp,hz⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ (shift c)
  refine ⟨p,hp,?_⟩
  let s : solutions c := ⟨fun k => a (N+k),fun k => by simpa [Nat.add_assoc] using ha (N+k) (by omega)⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [s, Nat.add_assoc, hz] using (apply_poly c p s k).symm

end HarmonicSpectral

namespace HarmonicSpectral
open Filter Topology Polynomial
open scoped BigOperators

theorem root_of_tail {a : ℕ → ℤ} {L A : ℝ} (hL : L ≠ 0) (hA : A ≠ 0)
    (lim : Tendsto (fun n : ℕ => (a n : ℝ)/L^n) atTop (𝓝 A))
    {N : ℕ} {p : ℤ[X]} (hz : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0) :
    aeval L p = 0 := by
  have hi (i : ℕ) : Tendsto (fun n : ℕ => (a (n+i) : ℝ)/L^n) atTop (𝓝 (A*L^i)) := by
    have ht : Tendsto (fun n : ℕ => n+i) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n i) tendsto_id
    apply ((lim.comp ht).mul_const (L^i)).congr'
    filter_upwards with n
    change (a (n+i) : ℝ)/L^(n+i)*L^i = _
    rw [pow_add]
    field_simp
  have hs := tendsto_finsetSum p.support (fun i _ => (hi i).const_mul ((p.coeff i : ℤ) : ℝ))
  have he : (fun n : ℕ => ∑ i ∈ p.support, (p.coeff i : ℝ) * ((a (n+i) : ℝ)/L^n))
      =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : ∑ i ∈ p.support, (p.coeff i : ℝ) * a (n+i) = 0 := by exact_mod_cast hz n hn
    simp only [← mul_div_assoc, ← Finset.sum_div, hh, zero_div]
  have hh := tendsto_nhds_unique hs (tendsto_const_nhds.congr' he.symm)
  have h : aeval L p * A = 0 := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [eq_intCast]
    ring
  exact (mul_eq_zero.mp h).resolve_right hA

theorem integral_of_limit {d N : ℕ} (c : Fin d → ℚ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ N, (a (n+d) : ℚ) = ∑ j : Fin d, c j * a (n+j))
    {L A : ℝ} (hL : L ≠ 0) (hA : A ≠ 0)
    (lim : Tendsto (fun n : ℕ => (a n : ℝ)/L^n) atTop (𝓝 A)) :
    IsIntegral ℤ L := by
  obtain ⟨p,hp,hz⟩ := integral_tail c a ha
  exact ⟨p,hp,root_of_tail hL hA lim hz⟩

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

def forward : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def act (p : ℂ[X]) (s : ℕ → ℂ) := (aeval forward p) s

theorem act_apply (p : ℂ[X]) (s : ℕ → ℂ) (n : ℕ) :
    act p s n = ∑ i ∈ p.support, p.coeff i * s (n+i) := by
  have hp (i n : ℕ) : (forward^i) s n = s (n+i) := by
    induction i generalizing n with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact (ih (n+1)).trans (by rw [show n+1+i = n+(i+1) by omega])
  rw [act, aeval_def, eval₂_eq_sum]
  unfold Polynomial.sum
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (p.coeff i) * ((forward ^ i) s n) = _
  rw [hp]

theorem act_product (p q : ℂ[X]) (s : ℕ → ℂ) : act (p*q) s = act p (act q s) := by
  simp [act, map_mul, Module.End.mul_apply]

theorem act_linear (z : ℂ) (s : ℕ → ℂ) (n : ℕ) :
    act (X-C z) s n = s (n+1)-z*s n := by
  simp [act,forward,LinearMap.sub_apply]

theorem exp_act (p : ℂ[X]) (A L : ℂ) (n : ℕ) :
    act p (fun i => A*L^i) n = p.eval L*(A*L^n) := by
  simp only [act_apply, eval_eq_sum, Polynomial.sum, Finset.sum_mul, pow_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If q kills the leading exponential, its action on any sequence within
bounded distance of that exponential is uniformly bounded. -/
theorem act_bounded (p : ℂ[X]) {A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) :
    ∃ B : ℝ, ∀ n, ‖act p s n‖ ≤ B := by
  refine ⟨∑ i ∈ p.support, ‖p.coeff i‖*K,fun n => ?_⟩
  have he := exp_act p A L n
  rw [hp,zero_mul] at he
  have hh : act p s n = ∑ i ∈ p.support, p.coeff i * (s (n+i)-A*L^(n+i)) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [← act_apply p s n, ← act_apply p (fun i => A*L^i) n, he,sub_zero]
  rw [hh]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hs (n+i)) (norm_nonneg _))

/-- A factor (X-z) of an annihilator is removable if |z|>1, as soon as its
cofactor vanishes at the leading exponential. -/
theorem remove_factor {p : ℂ[X]} {z A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) (hz : 1 < ‖z‖)
    (ann : act ((X-C z)*p) s = 0) : act p s = 0 := by
  rw [act_product] at ann
  have hg (n : ℕ) : act p s n = z^n * act p s 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrFun ann n
      rw [act_linear] at h
      change act p s (n+1) - z*act p s n = 0 at h
      rw [sub_eq_zero.mp h, ih, pow_succ]
      ring
  obtain ⟨B,hB⟩ := act_bounded p hs hp
  have h0 : act p s 0 = 0 := by
    by_contra hne
    have ho := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hz)
      (B/‖act p s 0‖+1)).exists
    obtain ⟨n,hn⟩ := ho
    have hc := hB n
    rw [hg n,norm_mul,norm_pow] at hc
    have := (le_div_iff₀ (norm_pos_iff.mpr hne)).mpr hc
    linarith
  funext n
  simp [hg n,h0]

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem leading_root {s : ℕ → ℂ} {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) {p : ℂ[X]} (ha : act p s = 0) :
    p.eval L = 0 := by
  let r n := s n-A*L^n
  have hr (n : ℕ) : ‖act p r n‖ ≤ ∑ i ∈ p.support, ‖p.coeff i‖*K := by
    rw [act_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hs (n+i)) (norm_nonneg _))
  have he (n : ℕ) : act p r n = -(p.eval L*(A*L^n)) := by
    change ((aeval forward p) (s-fun j => A*L^j)) n = _
    rw [map_sub, Pi.sub_apply]
    change act p s n-act p (fun j => A*L^j) n = _
    rw [ha,exp_act,Pi.zero_apply,zero_sub]
  by_contra hp
  have hpos : 0 < ‖p.eval L‖*‖A‖ := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hA)
  obtain ⟨n,hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hL)
    ((∑ i ∈ p.support, ‖p.coeff i‖*K)/(‖p.eval L‖*‖A‖)+1)).exists
  have hh := hr n
  rw [he, norm_neg, norm_mul, norm_mul, norm_pow, ← mul_assoc] at hh
  have hdiv : ‖L‖^n ≤ (∑ i ∈ p.support, ‖p.coeff i‖*K)/(‖p.eval L‖*‖A‖) := (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hh)
  linarith

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem act_range (p : ℂ[X]) (s : ℕ → ℂ) (n d : ℕ) (hd : p.natDegree ≤ d) :
    act p s n = ∑ i ∈ Finset.range (d+1), p.coeff i * s (n+i) := by
  rw [act_apply]
  apply Finset.sum_subset
  · intro i hi
    have := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
    simp only [Finset.mem_range]
    omega
  · intro i _ hi
    simp [notMem_support_iff.mp hi]

theorem rational_annihilator (a : ℕ → ℤ) (p : ℂ[X]) (hp : p.Monic)
    (ha : act p (fun n => (a n : ℂ)) = 0) :
    ∃ q : ℚ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      act (q.map (algebraMap ℚ ℂ)) (fun n => (a n : ℂ)) = 0 := by
  classical
  let inc : ℚ →ₗ[ℚ] ℂ := Algebra.linearMap ℚ ℂ
  obtain ⟨f,hf⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  have h1 : f 1 = 1 := by simpa [inc] using LinearMap.congr_fun hf 1
  let q : ℚ[X] := ⟨⟨p.toFinsupp.coeff.mapRange f f.map_zero⟩⟩
  have hq (i) : q.coeff i = f (p.coeff i) := rfl
  have lead : q.coeff p.natDegree = 1 := by rw [hq,hp.coeff_natDegree,h1]
  have deg : q.natDegree = p.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [lead]; exact one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hq,coeff_eq_zero_of_natDegree_lt hi,map_zero]
  refine ⟨q,?_,deg,?_⟩
  · change q.coeff q.natDegree = 1
    rwa [deg]
  · funext n
    rw [act_range _ _ n p.natDegree (by simp [deg])]
    simp only [coeff_map, eq_ratCast, Pi.zero_apply]
    have e := congrFun ha n
    rw [act_range _ _ n p.natDegree le_rfl] at e
    have ef := congrArg f e
    simp only [map_sum, Pi.zero_apply, map_zero] at ef
    have ed : (∑ i ∈ Finset.range (p.natDegree+1), q.coeff i * (a (n+i) : ℚ)) = 0 := by
      convert ef using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hq, mul_comm (f _) _, ← smul_eq_mul, ← map_smul]
      congr 1
      simp [Algebra.smul_def, mul_comm]
    exact_mod_cast ed

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem conjugate_bound (a : ℕ → ℤ) {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖(a n : ℂ)-A*L^n‖ ≤ K)
    (hann : ∃ p : ℂ[X], p.Monic ∧ act p (fun n => (a n : ℂ)) = 0)
    {z : ℂ} (hconj : IsConjRoot ℚ L z) (hne : z ≠ L) : ‖z‖ ≤ 1 := by
  classical
  let admiss (n : ℕ) := ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ act p (fun j => (a j : ℂ)) = 0
  have hex : ∃ n, admiss n := by
    obtain ⟨p,hp,hh⟩ := hann
    exact ⟨_,p,hp,rfl,hh⟩
  obtain ⟨p,hp,hpd,hpa⟩ := Nat.find_spec hex
  obtain ⟨q,hq,hqd,hqa⟩ := rational_annihilator a p hp hpa
  let M := q.map (algebraMap ℚ ℂ)
  have hm : M.Monic := hq.map _
  have dM : M.natDegree = Nat.find hex := by simp [M,hqd,hpd]
  have hML : M.eval L = 0 := leading_root hA hL hs hqa
  have hqL : aeval L q = 0 := by simpa [M,eval_map,aeval_def] using hML
  obtain ⟨g,hg⟩ := minpoly.dvd ℚ L hqL
  have hqz : aeval z q = 0 := by rw [hg,map_mul,hconj.aeval_eq_zero,zero_mul]
  have hMz : M.eval z = 0 := by simpa [M,eval_map,aeval_def] using hqz
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hMz
  have hrMonic : r.Monic := by
    have hh : M.leadingCoeff = 1 := hm
    change r.leadingCoeff = 1
    simpa [hr, leadingCoeff_mul] using hh
  have hrL : r.eval L = 0 := by
    rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hML
    exact (mul_eq_zero.mp hML).resolve_left (sub_ne_zero.mpr hne.symm)
  by_contra! hz
  have hkill := remove_factor hs hrL hz (by rw [← hr]; exact hqa)
  have hmin := Nat.find_min' hex (show admiss r.natDegree from ⟨r,hrMonic,rfl,hkill⟩)
  rw [hr,natDegree_mul (X_sub_C_ne_zero _) hrMonic.ne_zero,natDegree_X_sub_C] at dM
  omega

theorem conjugate_of_recurrence {d N : ℕ} (c : Fin d → ℚ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ N, (a (n+d) : ℚ) = ∑ j : Fin d, c j * a (n+j))
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n ≥ N, ‖(a n : ℂ)-A*L^n‖ ≤ K)
    {z : ℂ} (hz : IsConjRoot ℚ L z) (hne : z ≠ L) : ‖z‖ ≤ 1 := by
  let b n := a (N+n)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hb (n) : ‖(b n : ℂ)-(A*L^N)*L^n‖ ≤ K := by
    simpa [b,pow_add,mul_assoc] using hs (N+n) (by omega)
  apply conjugate_bound b (mul_ne_zero hA (pow_ne_zero _ h0)) hL hb _ hz hne
  obtain ⟨p,hp,hann⟩ := integral_tail c a ha
  refine ⟨p.map (Int.castRingHom ℂ),hp.map _,?_⟩
  funext n
  rw [act_apply, support_map_of_injective _ Int.cast_injective]
  simp only [coeff_map,Int.coe_castRingHom,Pi.zero_apply]
  have hh := hann (N+n) (by omega)
  change (∑ i ∈ p.support, (p.coeff i : ℂ) * (a (N+(n+i)) : ℂ)) = 0
  simp only [← Nat.add_assoc]
  exact_mod_cast hh

end HarmonicSpectral

namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem spectrum {a : ℕ → ℕ} (hr : Eventual a)
    {A L : ℂ} {K : ℝ} {start : ℕ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (happrox : ∀ n ≥ start, ‖(a n : ℂ)-A*L^n‖ ≤ K) :
    IsIntegral ℤ L ∧ ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ ≤ 1 := by
  obtain ⟨d,c,M,hrec⟩ := hr
  let N := max start M
  let b n := (a n : ℤ)
  have hre (n : ℕ) (hn : N ≤ n) : (b (n+d) : ℚ) = ∑ j : Fin d, c j * b (n+j) := by
    simpa [b] using hrec n ((le_max_right start M).trans hn)
  have happ (n : ℕ) (hn : N ≤ n) : ‖(b n : ℂ)-A*L^n‖ ≤ K := by
    simpa [b] using happrox n ((le_max_left start M).trans hn)
  refine ⟨?_, fun z hz hne => conjugate_of_recurrence c b hre hA hL happ hz hne⟩
  obtain ⟨p,hp,hann⟩ := integral_tail c b hre
  have hkill : act (p.map (Int.castRingHom ℂ)) (fun j => (b (N+j) : ℂ)) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ Int.cast_injective]
    simp only [coeff_map, Int.coe_castRingHom, Pi.zero_apply, ← Nat.add_assoc]
    exact_mod_cast hann (N+n) (by omega)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have ha (n) : ‖(b (N+n) : ℂ)-(A*L^N)*L^n‖ ≤ K := by
    simpa [pow_add,mul_assoc] using happ (N+n) (by omega)
  refine ⟨p,hp,?_⟩
  simpa [aeval_def,eval_map] using leading_root (mul_ne_zero hA (pow_ne_zero _ h0)) hL ha hkill

end HarmonicSpectral
end

-- MinimalTail
section
namespace HarmonicSpectral
open Polynomial

def suffix (a : ℕ → ℤ) (N n : ℕ) : ℂ := a (N+n)

structure TailPolynomial (a : ℕ → ℤ) (N : ℕ) (q : ℚ[X]) : Prop where
  monic : q.Monic
  kills : act (q.map (algebraMap ℚ ℂ)) (suffix a N) = 0
  least : ∀ k ≥ N, ∀ p : ℂ[X], p.Monic → act p (suffix a k) = 0 → q.natDegree ≤ p.natDegree

theorem choose_tail {a : ℕ → ℤ} {M : ℕ} {p : ℤ[X]}
    (hp : p.Monic) (ha : ∀ n ≥ M, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0) :
    ∃ N ≥ M, ∃ q : ℚ[X], TailPolynomial a N q := by
  classical
  let good (d : ℕ) := ∃ N ≥ M, ∃ r : ℂ[X], r.Monic ∧ r.natDegree = d ∧ act r (suffix a N) = 0
  have hex : ∃ d, good d := by
    refine ⟨_,M,le_rfl,p.map (Int.castRingHom ℂ),hp.map _,rfl,?_⟩
    funext n
    rw [act_apply,support_map_of_injective _ Int.cast_injective]
    simp only [coeff_map,Int.coe_castRingHom,suffix,← Nat.add_assoc,Pi.zero_apply]
    exact_mod_cast ha (M+n) (by omega)
  obtain ⟨N,hN,r,hr,hd,hkills⟩ := Nat.find_spec hex
  obtain ⟨q,hq,hqd,hh⟩ := rational_annihilator (fun i => a (N+i)) r hr hkills
  refine ⟨N,hN,q,hq,hh,?_⟩
  intro k hk f hf hann
  rw [hqd,hd]
  exact Nat.find_min' hex ⟨k,hN.trans hk,f,hf,rfl,hann⟩

namespace TailPolynomial
variable {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}

theorem divides (h : TailPolynomial a N q) {f : ℂ[X]} (hf : act f (suffix a N) = 0) :
    q.map (algebraMap ℚ ℂ) ∣ f := by
  classical
  let p := q.map (algebraMap ℚ ℂ)
  have hm : p.Monic := h.monic.map _
  have hmod : act (f %ₘ p) (suffix a N) = 0 := by
    rw [modByMonic_eq_sub_mul_div, mul_comm p]
    simp only [act,map_sub,LinearMap.sub_apply,map_mul,Module.End.mul_apply]
    change act f (suffix a N) - (aeval forward (f /ₘ p)) (act p (suffix a N)) = _
    rw [hf,h.kills,map_zero,sub_zero]
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  by_contra hn
  let r := f %ₘ p
  have hr : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hmon : (C (r.leadingCoeff)⁻¹*r).Monic := by
    change _ = 1
    simp [leadingCoeff_mul,hr]
  have hdeg := h.least N le_rfl _ hmon (by rw [act_product,hmod]; exact map_zero _)
  have dh : (C (r.leadingCoeff)⁻¹*r).natDegree = r.natDegree := by rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero hr)) hn, natDegree_C, zero_add]
  rw [dh,← natDegree_map_eq_of_injective (f := algebraMap ℚ ℂ) Rat.cast_injective q] at hdeg
  exact (not_lt_of_ge hdeg) (natDegree_lt_natDegree hn (degree_modByMonic_lt _ hm))

theorem zero_not_root (h : TailPolynomial a N q) : (q.map (algebraMap ℚ ℂ)).eval 0 ≠ 0 := by
  let p := q.map (algebraMap ℚ ℂ)
  have hm : p.Monic := h.monic.map _
  intro hzero
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hzero
  have hmon : r.Monic := by
    have hl : p.leadingCoeff = 1 := hm
    change r.leadingCoeff=1
    simpa [p,hr,leadingCoeff_mul] using hl
  have hh : act r (suffix a (N+1)) = 0 := by
    funext n
    have hh := congrFun h.kills n
    rw [hr,act_product,act_linear] at hh
    simpa [act_apply,suffix,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
  have he := h.least (N+1) (by omega) r hmon hh
  have hd := congrArg natDegree hr
  rw [natDegree_map_eq_of_injective Rat.cast_injective,natDegree_mul (X_sub_C_ne_zero _) hmon.ne_zero,natDegree_X_sub_C] at hd
  omega

end TailPolynomial
end HarmonicSpectral
end

-- UnitRoots
section
namespace HarmonicSpectral
open Polynomial

private theorem prod_norm_small (T : Multiset ℂ) (hT : ∀ u ∈ T, ‖u‖ ≤ 1) : ‖T.prod‖ ≤ 1 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons,norm_mul]
    exact mul_le_one₀ (hT _ (Multiset.mem_cons_self ..)) (norm_nonneg _) (ih (fun u hu => hT u (Multiset.mem_cons_of_mem hu)))

/-- A nonzero algebraic integer cannot have all conjugates in the closed disk
and even one conjugate in the open disk. -/
theorem norm_one_of_integral (z : ℂ) (hz : IsIntegral ℤ z) (hne : z ≠ 0)
    (hb : ∀ u : ℂ, IsConjRoot ℚ z u → ‖u‖ ≤ 1) : ‖z‖ = 1 := by
  classical
  have hq : IsIntegral ℚ z := hz.tower_top
  let p := (minpoly ℚ z).map (algebraMap ℚ ℂ)
  have hp : p.Monic := (minpoly.monic hq).map _
  have mem (u : ℂ) : u ∈ p.roots ↔ IsConjRoot ℚ z u := (isConjRoot_iff_mem_minpoly_aroots hq).symm
  have hzmem := (mem z).mpr IsConjRoot.refl
  have hrest : ‖(p.roots.erase z).prod‖ ≤ 1 :=
    prod_norm_small _ fun u hu => hb u ((mem u).mp (Multiset.mem_of_mem_erase hu))
  have heq := (IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic hp
  have hnorm : ‖p.coeff 0‖ = ‖p.roots.prod‖ := by rw [heq,norm_mul]; simp
  have hprod : ‖p.roots.prod‖ ≤ ‖z‖ := by
    conv_lhs => rw [← Multiset.cons_erase hzmem,Multiset.prod_cons,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hrest
  have hval : p.coeff 0 = ((minpoly ℤ z).coeff 0 : ℤ) := by
    simp [p,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz]
  have hne' : (minpoly ℤ z).coeff 0 ≠ 0 := by
    intro hh
    have he := minpoly.coeff_zero_ne_zero hq hne
    apply he
    simp [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, hh]
  have hint : (1 : ℝ) ≤ ‖p.coeff 0‖ := by
    rw [hval,Complex.norm_intCast]
    have hpos : 0 < |(minpoly ℤ z).coeff 0| := abs_pos.mpr hne'
    have hi : (1:ℤ) ≤ |(minpoly ℤ z).coeff 0| := by omega
    exact_mod_cast hi
  exact (hb z IsConjRoot.refl).antisymm (hint.trans (hnorm.le.trans hprod))

end HarmonicSpectral
end

-- SimpleRoots
section
namespace HarmonicSpectral
open Polynomial
open scoped BigOperators

theorem remove_double_unit {p : ℂ[X]} {z A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) (hz : ‖z‖ = 1)
    (h : act ((X-C z)*((X-C z)*p)) s = 0) : act ((X-C z)*p) s = 0 := by
  let u := act p s
  let v := act (X-C z) u
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have h1 (n : ℕ) : v (n+1) = z*v n := by
    have eqn := congrFun ((act_product _ _ _).symm.trans h) n
    rw [act_product,act_linear] at eqn
    exact sub_eq_zero.mp eqn
  have hv (n : ℕ) : v n = z^n * v 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [h1,ih,pow_succ]; ring
  have hu (n : ℕ) : u n = z^n*(u 0+(n:ℂ)*(v 0/z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hv n
      change act (X-C z) u n = _ at hh
      rw [act_linear] at hh
      rw [sub_eq_iff_eq_add.mp hh, ih, pow_succ, Nat.cast_succ]
      field_simp
      ring
  obtain ⟨B,hB⟩ := act_bounded p hs hp
  have bound (n : ℕ) : (n:ℝ)*‖v 0/z‖ ≤ B+‖u 0‖ := by
    have hn := hB n
    change ‖u n‖ ≤ B at hn
    rw [hu n,norm_mul,norm_pow,hz,one_pow,one_mul] at hn
    have hd := norm_sub_le (u 0+(n:ℂ)*(v 0/z)) (u 0)
    simpa only [add_sub_cancel_left, norm_mul, Complex.norm_natCast] using hd.trans (add_le_add hn le_rfl)
  have hv0 : v 0 = 0 := by
    by_contra hn
    have hpos := norm_pos_iff.mpr (div_ne_zero hn hz0)
    obtain ⟨n,hn'⟩ := exists_nat_gt ((B+‖u 0‖)/‖v 0/z‖)
    exact (not_lt_of_ge (bound n)) ((div_lt_iff₀ hpos).mp hn')
  rw [act_product]
  funext n
  change v n = 0
  rw [hv,hv0,mul_zero]

end HarmonicSpectral
end

-- RootConstraints
section
namespace HarmonicSpectral
open Polynomial

namespace TailPolynomial
variable {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}


private theorem no_drop (h : TailPolynomial a N q) {z : ℂ} {r : ℂ[X]}
    (heq : (q.map (algebraMap ℚ ℂ)) = (X-C z)*r) : act r (suffix a N) ≠ 0 := by
  have hl : ((q.map (algebraMap ℚ ℂ))).leadingCoeff = 1 := h.monic.map _
  have hmon : r.Monic := by
    change r.leadingCoeff=1
    simpa [heq,leadingCoeff_mul] using hl
  intro hk
  have hmin := h.least N le_rfl r hmon hk
  have hd := congrArg natDegree heq
  rw [natDegree_map_eq_of_injective Rat.cast_injective,natDegree_mul (X_sub_C_ne_zero _) hmon.ne_zero,natDegree_X_sub_C] at hd
  omega

theorem disk (h : TailPolynomial a N q) {A L : ℂ} {K : ℝ}
    (hA : A ≠ 0) (hL : 1 < ‖L‖) (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    {z : ℂ} (hz : ((q.map (algebraMap ℚ ℂ))).eval z = 0) (hn : z ≠ L) : ‖z‖ ≤ 1 := by
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hz
  have hroot := leading_root hA hL hs h.kills
  rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hroot
  have hrL := (mul_eq_zero.mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm hn))
  by_contra! hgt
  exact h.no_drop hr (remove_factor hs hrL hgt (hr ▸ h.kills))

theorem simple_outside (h : TailPolynomial a N q) {A L : ℂ} {K : ℝ} (hA : A ≠ 0)
    (hL : 1 < ‖L‖) (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    {z : ℂ} (hz : 1 ≤ ‖z‖) : ¬ (X-C z)^2 ∣ (q.map (algebraMap ℚ ℂ)) := by
  rintro ⟨r,hr⟩
  rw [pow_two,mul_assoc] at hr
  have hk := hr ▸ h.kills
  apply h.no_drop hr
  by_cases he : z=L
  · subst z
    exact remove_factor hs (by simp) hL hk
  · have hroot := leading_root hA hL hs h.kills
    rw [hr,eval_mul,eval_mul,eval_sub,eval_X,eval_C] at hroot
    have hrL := (mul_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm he)))).resolve_left (sub_ne_zero.mpr (Ne.symm he))
    rcases hz.eq_or_lt with hz|hz
    · exact remove_double_unit hs hrL hz.symm hk
    · exact remove_factor hs (by simp [hrL]) hz hk

theorem root_integral (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {z : ℂ} (hz : ((q.map (algebraMap ℚ ℂ))).eval z = 0) : IsIntegral ℤ z := by
  have hkill : act (p.map (Int.castRingHom ℂ)) (suffix a N) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ Int.cast_injective]
    simp only [coeff_map,Int.coe_castRingHom,suffix,← Nat.add_assoc,Pi.zero_apply]
    exact_mod_cast hann (N+n) (by omega)
  obtain ⟨g,hg⟩ := h.divides hkill
  refine ⟨p,hm,?_⟩
  have hh := congrArg (eval z) hg
  simpa [eval_map,eval_mul,aeval_def,hz] using hh

private theorem conj_root {z y : ℂ} (hz : ((q.map (algebraMap ℚ ℂ))).eval z = 0) (hy : IsConjRoot ℚ z y) :
    ((q.map (algebraMap ℚ ℂ))).eval y = 0 := by
  have hqz : aeval z q = 0 := by simpa [eval_map,aeval_def] using hz
  obtain ⟨g,hg⟩ := minpoly.dvd ℚ z hqz
  have hh : aeval y q = 0 := by rw [hg,map_mul,hy.aeval_eq_zero,zero_mul]
  simpa [eval_map,aeval_def] using hh

/-- Every extra nonzero stable root is excluded in the reciprocal branch,
even for factors having no conjugate equal to the leading root. -/
theorem only_reciprocal_inside (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    (pair : ∀ w : ℂ, IsConjRoot ℚ L w → w ≠ L → w ≠ L⁻¹ → ‖w‖ = 1)
    {z : ℂ} (hz : ((q.map (algebraMap ℚ ℂ))).eval z = 0) (hne : z ≠ L) (hinv : z ≠ L⁻¹) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; exact h.zero_not_root hz
  by_cases hc : IsConjRoot ℚ L z
  · exact pair z hc hne hinv
  apply norm_one_of_integral z (h.root_integral hm hann hz) hz0
  intro w hw
  exact h.disk hA hL hs (conj_root hz hw) (by rintro rfl; exact hc hw.symm)

end TailPolynomial
end HarmonicSpectral
end

-- NoJordan
section
namespace HarmonicSpectral
open Polynomial

private theorem double_iff (f : ℂ[X]) (z : ℂ) :
    (X-C z)^2 ∣ f ↔ f.eval z = 0 ∧ f.derivative.eval z = 0 := by
  constructor
  · rintro ⟨p,hp⟩
    simp [hp,derivative_mul,derivative_pow]
  · rintro ⟨h,h'⟩
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr h
    have hp' : p.eval z = 0 := by simpa [hp,derivative_mul] using h'
    obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hp'
    exact ⟨r,by rw [hp,hr,pow_two,mul_assoc]⟩

private theorem pass_root (q : ℚ[X]) {z w : ℂ} (h : IsConjRoot ℚ z w)
    (hz : (q.map (algebraMap ℚ ℂ)).eval z = 0) :
    (q.map (algebraMap ℚ ℂ)).eval w = 0 := by
  have hr : aeval z q = 0 := by simpa [eval_map,aeval_def] using hz
  obtain ⟨g,hg⟩ := minpoly.dvd ℚ z hr
  have hq : aeval w q = 0 := by rw [hg,map_mul,h.aeval_eq_zero,zero_mul]
  simpa [eval_map,aeval_def] using hq

theorem TailPolynomial.nodup {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}
    (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K) (hrecip : IsConjRoot ℚ L L⁻¹)
    (pair : ∀ w : ℂ, IsConjRoot ℚ L w → w ≠ L → w ≠ L⁻¹ → ‖w‖ = 1) :
    (q.map (algebraMap ℚ ℂ)).roots.Nodup := by
  classical
  let M := q.map (algebraMap ℚ ℂ)
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  change M.roots.count z ≤ 1
  rw [count_roots]
  by_contra! hm'
  have hd : (X-C z)^2 ∣ M :=
    (pow_dvd_pow (X-C z) (by omega : 2 ≤ rootMultiplicity z M)).trans (M.pow_rootMultiplicity_dvd z)
  by_cases hz : z=L⁻¹
  · have hh := (double_iff M z).mp hd
    subst z
    apply h.simple_outside hA hL hs hL.le
    rw [double_iff]
    refine ⟨pass_root q hrecip.symm hh.1,?_⟩
    simpa [M, derivative_map] using pass_root q.derivative hrecip.symm (by simpa [M,derivative_map] using hh.2)
  · by_cases he : z=L
    · exact h.simple_outside hA hL hs (he ▸ hL.le) hd
    · have hn := h.only_reciprocal_inside hm hann hA hL hs pair ((double_iff M z).mp hd).1 he hz
      exact h.simple_outside hA hL hs hn.ge hd

end HarmonicSpectral
end

-- IntegerCharacteristic
section
namespace HarmonicSpectral
open Polynomial
namespace TailPolynomial

theorem integer_model {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]} (h : TailPolynomial a N q)
    {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0) :
    ∃ t : ℤ[X], t.Monic ∧ t.map (algebraMap ℤ ℚ) = q := by
  have hk : act (p.map (Int.castRingHom ℂ)) (suffix a N) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ Int.cast_injective]
    simp only [coeff_map,Int.coe_castRingHom,suffix,← Nat.add_assoc,Pi.zero_apply]
    exact_mod_cast hann (N+n) (by omega)
  have hd : q ∣ p.map (algebraMap ℤ ℚ) := by
    apply (map_dvd_map' (algebraMap ℚ ℂ)).mp
    rw [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
    exact h.divides hk
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hm hd
  rw [h.monic.leadingCoeff,C_1,mul_one] at ht
  refine ⟨t,?_,ht⟩
  have hmon : (t.map (algebraMap ℤ ℚ)).Monic := ht ▸ h.monic
  exact (Function.Injective.monic_map_iff (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ))).mpr hmon

end TailPolynomial

private theorem norm_prod_paired {T : Finset ℂ} {L : ℂ}
    (hL : L ∈ T) (hi : L⁻¹ ∈ T) (hne : L ≠ L⁻¹) (h0 : L ≠ 0)
    (h : ∀ z ∈ T, z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) : (∏ z ∈ T, ‖z‖) = 1 := by
  classical
  have hsub : ∏ z ∈ (T.erase L).erase L⁻¹, ‖z‖ = 1 := by
    apply Finset.prod_eq_one
    intro z hz
    obtain ⟨hz1,hz2,hz3⟩ := by simpa [Finset.mem_erase,and_assoc] using hz
    exact h z hz3 hz2 hz1
  have hi' : L⁻¹ ∈ T.erase L := Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
  rw [← Finset.prod_erase_mul _ _ hL, ← Finset.prod_erase_mul _ _ hi',hsub,one_mul,norm_inv]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)

theorem constant_pm_one (p : ℤ[X]) (hp : p.Monic)
    (hn : (p.map (Int.castRingHom ℂ)).roots.Nodup) {L : ℂ} (hL : 1 < ‖L‖)
    (hl : (p.map (Int.castRingHom ℂ)).eval L = 0)
    (hi : (p.map (Int.castRingHom ℂ)).eval L⁻¹ = 0)
    (hb : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).eval z = 0 → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) :
    p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
  classical
  let M := p.map (Int.castRingHom ℂ)
  have hm : M.Monic := hp.map _
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hneq : L ≠ L⁻¹ := by
    intro he
    have he' := congrArg norm he
    rw [norm_inv] at he'
    have ho : ‖L‖⁻¹ < 1 := (inv_lt_one₀ (norm_pos_iff.mpr h0)).mpr hL
    linarith
  have mem (z : ℂ) : z ∈ M.roots.toFinset ↔ M.eval z = 0 := by simp [mem_roots hm.ne_zero,IsRoot]
  have hr := norm_prod_paired ((mem L).mpr hl) ((mem _).mpr hi) hneq h0
    (fun z hz => hb z ((mem z).mp hz))
  have hprod : ‖M.roots.prod‖ = 1 := by
    have hd : (∏ z ∈ M.roots.toFinset, z) = M.roots.prod := by
      simp [Finset.prod_eq_multiset_prod]
      rw [Multiset.dedup_eq_self.mpr (show M.roots.Nodup from hn)]
    rw [← hd]
    simpa [norm_prod] using hr
  have hcoeff := (IsAlgClosed.splits M).coeff_zero_eq_prod_roots_of_monic hm
  have he := congrArg norm hcoeff
  rw [norm_mul,hprod] at he
  have hv : ‖((p.coeff 0 : ℤ):ℂ)‖ = 1 := by simpa [M] using he
  rw [Complex.norm_intCast] at hv
  have hh : |p.coeff 0| = 1 := by exact_mod_cast hv
  exact eq_or_eq_neg_of_abs_eq hh

end HarmonicSpectral
end

-- Expansion
section
namespace HarmonicSpectral
open Polynomial

private theorem expand_set (T : Finset ℂ) (s : ℕ → ℂ)
    (hh : act (∏ z ∈ T, (X-C z)) s = 0) :
    ∃ f : ℂ → ℂ, ∀ n, s n = ∑ z ∈ T, f z*z^n := by
  classical
  induction T using Finset.induction_on generalizing s with
  | empty =>
    have hz : s = 0 := by simpa [act] using hh
    exact ⟨fun _ => 0,by simp [hz]⟩
  | @insert z T hz ih =>
    let r := act (X-C z) s
    have hr : act (∏ w ∈ T, (X-C w)) r = 0 := by
      simpa [Finset.prod_insert hz, mul_comm (X-C z),act_product,r] using hh
    obtain ⟨g,hg⟩ := ih r hr
    let g' (w : ℂ) := g w/(w-z)
    let S (n : ℕ) := ∑ w ∈ T, g' w*w^n
    have hd (n : ℕ) : S (n+1) - z*S n = r n := by
      rw [hg]
      dsimp only [S]
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      have hne : w-z ≠ 0 := sub_ne_zero.mpr (fun he => hz (he ▸ hw))
      dsimp only [g']
      rw [pow_succ]
      field_simp
    have recn (n : ℕ) : s n-S n = z^n * (s 0-S 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hh := hd n
        change _ = act (X-C z) s n at hh
        rw [act_linear] at hh
        rw [pow_succ', mul_assoc, ← ih]
        linear_combination -hh
    refine ⟨fun w => if w=z then s 0-S 0 else g' w,?_⟩
    intro n
    rw [Finset.sum_insert hz]
    simp only [ite_true]
    have he : (∑ w ∈ T, (if w=z then s 0-S 0 else g' w)*w^n) = S n := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [if_neg (fun eq : w = z => hz (eq ▸ hw))]
    rw [he,mul_comm]
    exact sub_eq_iff_eq_add.mp (recn n)

/-- Exact full exponential expansion; no polynomial-in-n coefficient is present. -/
theorem expand_roots (p : ℂ[X]) (hp : p.Monic) (hn : p.roots.Nodup) (s : ℕ → ℂ)
    (hh : act p s = 0) : ∃ f : ℂ → ℂ, ∀ n, s n = ∑ z ∈ p.roots.toFinset, f z*z^n := by
  apply expand_set _ s
  convert hh using 2
  have he := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  simpa [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn] using he.symm

end HarmonicSpectral
end

-- BiExtension
section
namespace HarmonicSpectral
open Polynomial

theorem geometric_recurrence (p : ℤ[X]) (T : Finset ℂ) (f : ℂ → ℂ)
    (h : ∀ z ∈ T, z ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).eval z = 0) (k : ℤ) :
    ∑ i ∈ p.support, (p.coeff i:ℂ) * (∑ z ∈ T, f z * z^(k+(i:ℤ))) = 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z hz
  have he := (h z hz).2
  rw [eval_eq_sum, Polynomial.sum_def, support_map_of_injective _ Int.cast_injective] at he
  simp only [coeff_map,Int.coe_castRingHom] at he
  calc
    _ = (f z*z^k) * ∑ i ∈ p.support, (p.coeff i:ℂ)*z^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [zpow_add₀ (h z hz).1,zpow_natCast]
      ring
    _ = 0 := by rw [he,mul_zero]

theorem integer_past (p : ℤ[X]) (hp : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    (s : ℤ → ℂ) (hrec : ∀ k : ℤ, ∑ i ∈ p.support, (p.coeff i:ℂ)*s (k+(i:ℤ)) = 0)
    (h : ∀ n : ℕ, ∃ j : ℤ, s (n:ℤ) = j) :
    ∀ k : ℤ, ∃ j : ℤ, s k = j := by
  classical
  let R := (Int.castRingHom ℂ).range
  have h0 : 0 ∈ p.support := mem_support_iff.mpr (by rcases hp with h|h <;> rw [h] <;> norm_num)
  have hpast : ∀ n : ℕ, ∀ k : ℤ, -(n:ℤ) ≤ k → s k ∈ R := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain ⟨j,hj⟩ := h k.toNat
      have he : (k.toNat:ℤ)=k := Int.toNat_of_nonneg (by simpa using hk)
      exact ⟨j,by simpa [he] using hj.symm⟩
    | succ n ih =>
      intro k hk
      have hs : ∑ i ∈ p.support.erase 0, (p.coeff i:ℂ)*s (k+(i:ℤ)) ∈ R := by
        apply R.sum_mem
        intro i hi
        have hh : i ≠ 0 := (Finset.mem_erase.mp hi).1
        exact R.mul_mem ⟨p.coeff i,rfl⟩ (ih _ (by omega))
      have he := hrec k
      rw [← Finset.add_sum_erase _ _ h0] at he
      simp only [Nat.cast_zero,add_zero] at he
      rcases hp with h1|h1
      · rw [h1,Int.cast_one,one_mul] at he
        rw [eq_neg_of_add_eq_zero_left he]
        exact R.neg_mem hs
      · rw [h1,Int.cast_neg,Int.cast_one,neg_one_mul] at he
        have hval := eq_of_neg_add_eq_zero he
        rw [hval]
        exact hs
  intro k
  obtain ⟨j,hj⟩ := hpast (-k).toNat k (by omega)
  exact ⟨j,hj.symm⟩

end HarmonicSpectral
end

-- TailForm
section
namespace HarmonicSpectral
open Polynomial

/-- Under the reciprocal conjugacy alternative an integral recurrent tail has a
two-sided integer extension with simple geometric modes. The index of the
extension is the original sequence index. -/
theorem two_sided {a : ℕ → ℤ} {m M : ℕ} (c : Fin m → ℚ)
    (hr : ∀ n ≥ M, (a (n+m):ℚ) = ∑ j : Fin m, c j * a (n+j))
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (err : ∀ n : ℕ, ‖(a n:ℂ) - A*L^n‖ ≤ K)
    (hrc : IsConjRoot ℚ L L⁻¹)
    (pair : ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) :
    ∃ N ≥ M, ∃ t : ℤ → ℤ, ∃ b d : ℂ, ∃ U : Finset ℂ, ∃ f : ℂ → ℂ,
      (∀ z ∈ U, ‖z‖ = 1) ∧ (∀ n ≥ N, t (n:ℤ) = a n) ∧
      ∀ k : ℤ, (t k:ℂ)= b*L^k + d*(L⁻¹)^k + ∑ z ∈ U, f z * z^k := by
  classical
  obtain ⟨p,hm,hp⟩ := integral_tail c a hr
  obtain ⟨N,hN,q,hq⟩ := choose_tail hm hp
  have ann := fun n (hn : N ≤ n) => hp n (hN.trans hn)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hneq : L ≠ L⁻¹ := by
    intro he
    have h' := congrArg norm he
    rw [norm_inv] at h'
    have ho : ‖L‖⁻¹ < 1 := (inv_lt_one₀ (norm_pos_iff.mpr h0)).mpr hL
    linarith
  have hA' : A*L^N ≠ 0 := mul_ne_zero hA (pow_ne_zero _ h0)
  have err' (n : ℕ) : ‖suffix a N n - A*L^N*L^n‖ ≤ K := by
    simpa [suffix,pow_add,mul_assoc] using err (N+n)
  let Q := q.map (algebraMap ℚ ℂ)
  have hnod : Q.roots.Nodup := hq.nodup hm ann hA' hL err' hrc pair
  have hroot : Q.eval L = 0 := leading_root hA' hL err' hq.kills
  have hroot' : Q.eval L⁻¹ = 0 := by
    have he : aeval L q = 0 := by simpa [Q,eval_map,aeval_def] using hroot
    obtain ⟨g,hg⟩ := minpoly.dvd ℚ L he
    have he' : aeval L⁻¹ q = 0 := by rw [hg,map_mul,hrc.aeval_eq_zero,zero_mul]
    simpa [Q,eval_map,aeval_def] using he'
  have units (z : ℂ) (hz : Q.eval z = 0) := hq.only_reciprocal_inside hm ann hA' hL err' pair hz
  obtain ⟨l,hl,hlq⟩ := hq.integer_model hm ann
  have hQ : Q = l.map (Int.castRingHom ℂ) := by
    dsimp [Q]
    rw [← hlq, Polynomial.map_map, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
  have hc := constant_pm_one l hl (hQ ▸ hnod) hL (hQ ▸ hroot) (hQ ▸ hroot') (hQ ▸ units)
  let T := Q.roots.toFinset
  have hmem (z : ℂ) : z ∈ T ↔ Q.eval z = 0 := by
    simp [T,mem_roots (hq.monic.map (algebraMap ℚ ℂ)).ne_zero,IsRoot,Q]
  have hz0 (z : ℂ) (hz : z ∈ T) : z ≠ 0 := by
    rintro rfl
    exact hq.zero_not_root ((hmem _).mp hz)
  obtain ⟨g,hg⟩ := expand_roots Q (hq.monic.map _) hnod (suffix a N) hq.kills
  let S (k : ℤ) := ∑ z ∈ T, g z*z^k
  have hs (n : ℕ) : S (n:ℤ) = (a (N+n):ℂ) := by
    simpa [S,T,suffix] using (hg n).symm
  have hi := integer_past l hc S
    (geometric_recurrence l T g (fun z hz => ⟨hz0 z hz,hQ ▸ (hmem z).mp hz⟩))
    (fun n => ⟨a (N+n),hs n⟩)
  choose b hb using hi
  let f (z : ℂ) := g z*z^(-(N:ℤ))
  have hexp (k : ℤ) : S (k-(N:ℤ)) = ∑ z ∈ T, f z*z^k := by
    apply Finset.sum_congr rfl
    intro z hz
    dsimp [f]
    rw [show k-(N:ℤ) = -(N:ℤ)+k by omega,zpow_add₀ (hz0 z hz),mul_assoc]
  have hlmem := (hmem L).mpr hroot
  have himem : L⁻¹ ∈ T.erase L := Finset.mem_erase.mpr ⟨Ne.symm hneq, (hmem _).mpr hroot'⟩
  refine ⟨N,hN,fun k => b (k-(N:ℤ)),f L,f L⁻¹,(T.erase L).erase L⁻¹,f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hzi,hzl,hzt⟩ := by simpa [Finset.mem_erase,and_assoc] using hz
    exact units z ((hmem z).mp hzt) hzl hzi
  · intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := (hb (d:ℤ)).symm.trans (hs d)
    apply Int.cast_injective (α:=ℂ)
    simpa using h
  · intro k
    rw [← hb, hexp, ← Finset.add_sum_erase _ _ hlmem, ← Finset.add_sum_erase _ _ himem,add_assoc]

end HarmonicSpectral
end

-- HarmonicBounds
section
namespace HarmonicBlocks

open Filter Finset Real

/-- A strict harmonic block, in absolute (already shifted) endpoint coordinates. -/
noncomputable def mass (u v : ℕ) : ℝ := ∑ j ∈ Ioc u v, (j : ℝ)⁻¹

private theorem integral_eq_log (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
    (∫ x : ℝ in (u : ℝ)..v, x⁻¹) = log ((v : ℝ) / u) := by
  apply integral_inv
  rw [Set.uIcc_of_le (by exact_mod_cast huv)]
  simp only [Set.mem_Icc, not_and]
  intro h
  have : (0 : ℝ) < u := by exact_mod_cast hu
  linarith

theorem log_bounds (u v : ℕ) (hu : 0 < u) (h : u ≤ v) :
    log (((v : ℝ)+1)/(u+1)) ≤ mass u v ∧ mass u v ≤ log ((v : ℝ)/u) := by
  have huu : 0 < (u:ℝ) := by exact_mod_cast hu
  have hss := Nat.succ_le_succ h
  have lower := (inv_antitoneOn_Icc_right (show (0:ℝ) < ↑(u+1) by positivity)).integral_le_sum_Ico hss
  have upper := (inv_antitoneOn_Icc_right huu).sum_le_integral_Ico h
  rw [integral_eq_log (u+1) (v+1) (by omega) hss] at lower
  rw [integral_eq_log u v hu h] at upper
  constructor
  · simpa [mass, Ico_add_one_add_one_eq_Ioc, Nat.succ_eq_add_one] using lower
  · unfold mass
    rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add' (fun j : ℕ => (j : ℝ)⁻¹) u v 1]
    exact upper

/-- The least endpoint exceeding any prescribed earlier mass always exists. -/
theorem exists_larger (u : ℕ) (hu : 0 < u) (b : ℝ) : ∃ v, u ≤ v ∧ b < mass u v := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp b * ((u:ℝ)+1))
  let v := max u m
  have huv : u ≤ v := le_max_left _ _
  have hv : (m:ℝ) ≤ v := by exact_mod_cast (le_max_right u m)
  have hpos : (0:ℝ) < u+1 := by positivity
  have hb : Real.exp b < ((v:ℝ)+1)/(u+1) := (lt_div_iff₀ hpos).mpr (by linarith)
  exact ⟨v, huv, (Real.lt_log_iff_exp_lt (by positivity)).mpr hb |>.trans_le (log_bounds u v hu huv).1⟩

/-- Exact one-step overshoot for the least strict endpoint, uniformly in the threshold. -/
theorem overshoot (u : ℕ) (hu : 0 < u) (b : ℝ) (hb : 0 ≤ b) :
    let w := sInf {j : ℕ | b < mass u j}
    u < w ∧ b < mass u w ∧ mass u w ≤ b + (w : ℝ)⁻¹ := by
  let S : Set ℕ := {j | b < mass u j}
  obtain ⟨v, _, hv⟩ := exists_larger u hu b
  have hne : S.Nonempty := ⟨v,hv⟩
  let w := sInf S
  have hw : b < mass u w := Nat.sInf_mem hne
  have huw : u < w := by
    by_contra! h
    have hz : mass u w = 0 := by simp [mass, Finset.Ioc_eq_empty_of_le h]
    linarith
  change u < w ∧ b < mass u w ∧ mass u w ≤ b + (w:ℝ)⁻¹
  refine ⟨huw,hw,?_⟩
  have hprev : mass u (w-1) ≤ b := by
    by_contra! hprev
    have hs : w ≤ w-1 := Nat.sInf_le (show w-1 ∈ S from hprev)
    omega
  have hsplit : mass u w = mass u (w-1) + (w:ℝ)⁻¹ := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 by omega)
    have huj : u ≤ j := by omega
    have hset : Ioc u (j+1) = insert (j+1) (Ioc u j) := by
      ext i
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hj]
    simp [mass, hset, add_comm]
  rw [hsplit]
  linarith

/-- Each block of mass above one more than doubles its shifted left endpoint. -/
theorem grows (u v : ℕ) (hu : 0 < u) (h : u ≤ v) (hb : 1 < mass u v) : 2*u < v := by
  have hlog := hb.trans_le (log_bounds u v hu h).2
  have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
  have hv : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hr := he.trans ((Real.lt_log_iff_exp_lt (div_pos hv (by exact_mod_cast hu))).mp hlog)
  exact_mod_cast (lt_div_iff₀ (show (0:ℝ) < u by exact_mod_cast hu)).mp hr

end HarmonicBlocks
end

-- ChainGrowth
section
namespace HarmonicBlocks
open Filter Finset

noncomputable def block (u : ℕ → ℕ) (n : ℕ) : ℝ := mass (u n) (u (n+1))

structure Chain (u : ℕ → ℕ) : Prop where
  first_pos : 0 < u 0
  first_mass : 1 < block u 0
  next (n : ℕ) : u (n+2) = sInf {k : ℕ | block u n < mass (u (n+1)) k}

namespace Chain
variable {u : ℕ → ℕ} (h : Chain u)
include h

theorem positive_large (n : ℕ) : 0 < u n ∧ 1 < block u n := by
  induction n with
  | zero => exact ⟨h.first_pos,h.first_mass⟩
  | succ n ih =>
    have huv : u n < u (n+1) := by
      by_contra! hh
      have hz : block u n = 0 := by simp [block,mass,Ioc_eq_empty_of_le hh]
      linarith [ih.2]
    have hv := ih.1.trans huv
    have hs := overshoot (u (n+1)) hv (block u n) (by linarith [ih.2])
    change 0 < u (n+1) ∧ 1 < mass (u (n+1)) (u (n+2))
    rw [h.next n]
    exact ⟨hv,ih.2.trans hs.2.1⟩

theorem double_lt (n : ℕ) : 2*u n < u (n+1) := by
  have hb := h.positive_large n
  apply grows _ _ hb.1 _ hb.2
  by_contra! hh
  have hz : block u n = 0 := by simp [block,mass,Ioc_eq_empty_of_le hh.le]
  linarith [hb.2]

theorem increment (n : ℕ) : block u n < block u (n+1) ∧
    block u (n+1) ≤ block u n + (u (n+2) : ℝ)⁻¹ := by
  have hs := overshoot (u (n+1)) (h.positive_large _).1 (block u n)
    (by linarith [(h.positive_large n).2])
  change block u n < mass (u (n+1)) (u (n+2)) ∧
    mass (u (n+1)) (u (n+2)) ≤ block u n + (u (n+2) : ℝ)⁻¹
  rw [h.next n]
  exact hs.2

/-- A finite error bound, valid at every index, for the limiting block sum. -/
theorem mass_limit : ∃ B : ℝ, Tendsto (block u) atTop (nhds B) ∧
    ∀ n, block u n ≤ B ∧ B ≤ block u n + (u (n+1) : ℝ)⁻¹ := by
  let upper (n : ℕ) := block u n + (u (n+1) : ℝ)⁻¹
  have hm : Monotone (block u) := monotone_nat_of_le_succ fun n => (h.increment n).1.le
  have ha : Antitone upper := by
    apply antitone_nat_of_succ_le
    intro n
    have h2 : (2:ℝ)*(u (n+1):ℝ) < u (n+2) := by exact_mod_cast h.double_lt (n+1)
    have hp : (0:ℝ) < u (n+1) := by exact_mod_cast (h.positive_large (n+1)).1
    have hq : (0:ℝ) < u (n+2) := by exact_mod_cast (h.positive_large (n+2)).1
    have hi : (2:ℝ) / (u (n+2):ℝ) ≤ 1 / (u (n+1):ℝ) :=
      (div_le_div_iff₀ hq hp).mpr (by linarith)
    dsimp [upper]
    simp only [div_eq_mul_inv,one_mul] at hi
    linarith [(h.increment n).2]
  have hlu (i j : ℕ) : block u i ≤ upper j := by
    calc
      _ ≤ block u (max i j) := hm (le_max_left _ _)
      _ ≤ upper (max i j) := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := ha (le_max_right _ _)
  have hb : BddAbove (Set.range (block u)) := ⟨upper 0, by rintro _ ⟨i,rfl⟩; exact hlu i 0⟩
  exact ⟨_, tendsto_atTop_ciSup hm hb, fun n => ⟨le_ciSup hb n,ciSup_le fun i => hlu i n⟩⟩

end Chain
end HarmonicBlocks
end

-- ShiftedMass
section
namespace HarmonicBlocks
open Finset

def qmass (c lo hi : ℕ) : ℚ := ∑ j ∈ Ioc lo hi, 1 / ((j : ℚ) + c)

theorem cast_qmass (c lo hi : ℕ) : ((qmass c lo hi : ℚ) : ℝ) = mass (lo+c) (hi+c) := by
  unfold qmass mass
  rw [Rat.cast_sum]
  simp only [one_div]
  simp_rw [← Ico_add_one_add_one_eq_Ioc]
  convert sum_Ico_add' (fun j : ℕ => (j : ℝ)⁻¹) (lo+1) (hi+1) c using 1 <;>
    simp [Nat.cast_add, Nat.add_right_comm]

theorem shift_least (c lo : ℕ) (hpos : 0 < lo+c) (b : ℚ) (hb : 0 ≤ b) :
    sInf {k : ℕ | b < qmass c lo k} + c =
      sInf {j : ℕ | (b:ℝ) < mass (lo+c) j} := by
  let w := sInf {j : ℕ | (b:ℝ) < mass (lo+c) j}
  have hw := overshoot (lo+c) hpos (b:ℝ) (by exact_mod_cast hb)
  have hwc : c ≤ w := by have := hw.1; change lo+c < w at this; omega
  have hwlt : (b:ℝ) < mass (lo+c) w := hw.2.1
  have hm (k : ℕ) : b < qmass c lo k ↔ (b:ℝ) < mass (lo+c) (k+c) := by
    rw [← cast_qmass]
    exact_mod_cast Iff.rfl
  have hmem : w-c ∈ {k : ℕ | b < qmass c lo k} :=
    (hm _).mpr (by simpa [Nat.sub_add_cancel hwc] using hwlt)
  have hlow := Nat.sInf_le hmem
  have hab := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  have hup := Nat.sInf_le (s := {j : ℕ | (b:ℝ) < mass (lo+c) j}) ((hm _).mp hab)
  change _ = w
  change w ≤ _ at hup
  omega

end HarmonicBlocks
end

-- RegisteredChains
section
namespace HarmonicBlocks
open Finset
private theorem qnonneg (c lo hi : ℕ) : 0 ≤ qmass c lo hi := by
  unfold qmass
  positivity

private theorem next_eq (c lo hi : ℕ) (hc : 0 < c) :
    sInf {k : ℕ | qmass c lo hi < qmass c hi k} + c =
      sInf {j : ℕ | mass (lo+c) (hi+c) < mass (hi+c) j} := by
  rw [shift_least c hi (by omega) _ (qnonneg ..),cast_qmass]

private theorem first (c : ℕ) :
    1 < mass (1+c) (sInf {k : ℕ | 1 < qmass c 1 k} + c) := by
  rw [shift_least c 1 (by omega) 1 (by norm_num)]
  simp only [Rat.cast_one]
  exact (overshoot (1+c) (by omega) 1 (by norm_num)).2.1

open OMA.ShiftSix in
theorem registered_six : Chain (fun n => a (n+1)+6) := by
  have hpair (n : ℕ) : a (n+1) = (pairSeq n).1 := by simp [a]
  refine ⟨by decide, ?_, ?_⟩
  · change 1 < mass (1+6) (14+6)
    rw [← cast_qmass]
    exact_mod_cast (show (1:ℚ) < qmass 6 1 14 by decide +kernel)
  · intro n
    simp only [hpair,block]
    change (sInf {k : ℕ | qmass 6 (pairSeq n).1 (pairSeq n).2 <
        qmass 6 (pairSeq n).2 k}) + 6 = _
    exact next_eq 6 (pairSeq n).1 (pairSeq n).2 (by decide)

end HarmonicBlocks
end

-- ExponentialGrowth
section
namespace HarmonicBlocks.Chain
open Filter Real
variable {u : ℕ → ℕ} (h : HarmonicBlocks.Chain u)
include h

/-- Computable bounds on the single limiting growth factor from any consecutive endpoints. -/
theorem growth_interval : ∃ L : ℝ, 2 < L ∧ ∀ n,
    ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ) := by
  obtain ⟨B,_,hB⟩ := h.mass_limit
  refine ⟨exp B, ?_, ?_⟩
  · have h1 : 1 < B := (h.positive_large 0).2.trans_le (hB 0).1
    have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
    linarith [Real.exp_lt_exp.mpr h1]
  · intro n
    let a : ℝ := u n
    let v : ℝ := u (n+1)
    have ha : 0 < a := by dsimp [a]; exact_mod_cast (h.positive_large n).1
    have hv2 : 2 < v := by
      have hd := h.double_lt n
      have hp := (h.positive_large n).1
      dsimp [v]
      exact_mod_cast (show 2 < u (n+1) by omega)
    have hv : 0 < v := by linarith
    have hn : u n ≤ u (n+1) := by have := h.double_lt n; omega
    have hlog := log_bounds _ _ (h.positive_large n).1 hn
    have hbounds := hB n
    change log ((v+1)/(a+1)) ≤ block u n ∧ block u n ≤ log (v/a) at hlog
    change (v+1)/(a+1) ≤ exp B ∧ exp B ≤ (v+2)/a
    refine ⟨(Real.log_le_iff_le_exp (by positivity)).mp (hlog.1.trans hbounds.1),?_⟩
    have hb : B ≤ log (v/a) + v⁻¹ := hbounds.2.trans (add_le_add hlog.2 (le_refl _))
    have hinv : v⁻¹ < 1 := by rw [inv_lt_one₀ hv]; linarith
    have hx := Real.exp_bound_div_one_sub_of_interval (inv_nonneg.mpr hv.le) hinv
    have hs : 0 < 1-v⁻¹ := by linarith
    have hsq : 1/(1-v⁻¹) ≤ 1+2/v := by
      apply (div_le_iff₀ hs).mpr
      field_simp
      nlinarith
    calc
      exp B ≤ exp (log (v/a) + v⁻¹) := Real.exp_le_exp.mpr hb
      _ = (v/a)*exp v⁻¹ := by rw [Real.exp_add,Real.exp_log (div_pos hv ha)]
      _ ≤ (v/a)*(1+2/v) := mul_le_mul_of_nonneg_left (hx.trans hsq) (by positivity)
      _ = (v+2)/a := by field_simp

/-- All endpoint values stay within two units of one positive exponential. -/
private theorem amplitude {L : ℝ} (hL : 2 < L) (hbounds : ∀ n,
    ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ)) :
    ∃ C : ℝ, 0 < C ∧
    ∀ n, |(u n:ℝ) - C*L^n| ≤ 2 := by
  have hp : 0 < L := by linarith
  let lower (n : ℕ) := ((u n:ℝ)-2)/L^n
  let upper (n : ℕ) := ((u n:ℝ)+2)/L^n
  have hb (n : ℕ) : L*(u n:ℝ) ≤ (u (n+1):ℝ)+2 ∧
      (u (n+1):ℝ)+1 ≤ L*((u n:ℝ)+1) := by
    have hn : (0:ℝ) < u n := by exact_mod_cast (h.positive_large n).1
    exact ⟨(le_div_iff₀ hn).mp (hbounds n).2,
      (div_le_iff₀ (by positivity)).mp (hbounds n).1⟩
  have step (n : ℕ) : lower n ≤ lower (n+1) ∧ upper (n+1) ≤ upper n := by
    dsimp [lower,upper]
    rw [pow_succ]
    constructor
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [← mul_assoc, mul_right_comm _ (L^n) L]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(hb n).1]) (by positivity)
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [← mul_assoc, mul_right_comm _ (L^n) L]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(hb n).2]) (by positivity)
  have hm := monotone_nat_of_le_succ fun n => (step n).1
  have ha := antitone_nat_of_succ_le fun n => (step n).2
  have hlu (i j : ℕ) : lower i ≤ upper j := calc
    _ ≤ lower (max i j) := hm (le_max_left _ _)
    _ ≤ upper (max i j) := by
      dsimp [lower,upper]; apply div_le_div_of_nonneg_right <;> first | linarith | positivity
    _ ≤ _ := ha (le_max_right _ _)
  have hbd : BddAbove (Set.range lower) := ⟨upper 0,by rintro _ ⟨i,rfl⟩; exact hlu i 0⟩
  let C := ⨆ i, lower i
  have hlo (n : ℕ) : lower n ≤ C := le_ciSup hbd n
  have hhi (n : ℕ) : C ≤ upper n := ciSup_le fun i => hlu i n
  refine ⟨C,?_,?_⟩
  · have hu : 2 < u 1 := by have hd : 2*u 0 < u 1 := h.double_lt 0; have := h.first_pos; omega
    have hur : (2:ℝ) < u 1 := by exact_mod_cast hu
    exact (div_pos (sub_pos.mpr hur) (pow_pos hp 1)).trans_le (hlo 1)
  · intro n
    have hh := (div_le_iff₀ (pow_pos hp n)).mp (hlo n)
    have hl := (le_div_iff₀ (pow_pos hp n)).mp (hhi n)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Both the certified intervals and the bounded-error model use the same growth factor. -/
theorem bounded_exponential : ∃ L C : ℝ, 2 < L ∧ 0 < C ∧
    (∀ n, ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ)) ∧
    ∀ n, |(u n:ℝ) - C*L^n| ≤ 2 := by
  obtain ⟨L,hL,hb⟩ := h.growth_interval
  obtain ⟨C,hC,herr⟩ := h.amplitude hL hb
  exact ⟨L,C,hL,hC,hb,herr⟩

end HarmonicBlocks.Chain
end

-- RegisteredGrowth
section
namespace HarmonicBlocks
open Filter

def Growth (a : ℕ → ℕ) (c : ℕ) : Prop := ∃ L C : ℝ, 2 < L ∧ 0 < C ∧
    (∀ n : ℕ, |(a (n+1):ℝ) + c - C*L^n| ≤ 2) ∧
    (∀ n : ℕ, ((a (n+2):ℝ)+c+1)/((a (n+1):ℝ)+c+1) ≤ L ∧
      L ≤ ((a (n+2):ℝ)+c+2)/((a (n+1):ℝ)+c)) ∧
    Tendsto (fun n : ℕ => (a (n+1):ℝ)/L^n) atTop (nhds C) ∧
    Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L)

theorem Chain.source_growth {a : ℕ → ℕ} {c : ℕ}
    (h : Chain (fun n => a (n+1)+c)) : Growth a c := by
  obtain ⟨L,C,hL,hC,hbounds,herr⟩ := h.bounded_exponential
  simp only [Nat.cast_add] at hbounds herr
  have hp : 0 < L := by linarith
  have hlim : Tendsto (fun n : ℕ => (a (n+1):ℝ)/L^n) atTop (nhds C) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (g := fun n : ℕ => (2+(c:ℝ))/L^n)
    · intro n
      have he := abs_le.mp (herr n)
      have hc : (0:ℝ) ≤ c := by positivity
      have ha : |(a (n+1):ℝ) - C*L^n| ≤ 2 + c := abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
      have heq : (a (n+1):ℝ)/L^n - C = ((a (n+1):ℝ)-C*L^n)/L^n := by field_simp
      rw [Real.norm_eq_abs,heq,abs_div,abs_of_pos (pow_pos hp n)]
      exact div_le_div_of_nonneg_right ha (pow_pos hp n).le
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < L))
  refine ⟨L,C,hL,hC,herr,hbounds,hlim,?_⟩
  have hnext := (hlim.comp (tendsto_add_atTop_nat 1)).mul_const L
  have hr := hnext.div hlim hC.ne'
  have ht : C*L/C = L := by field_simp
  rw [ht] at hr
  apply hr.congr'
  filter_upwards with n
  change ((a (n+2):ℝ)/L^(n+1)*L)/((a (n+1):ℝ)/L^n) = _
  rw [pow_succ]
  by_cases hz : (a (n+1):ℝ) = 0
  · simp [hz]
  · field_simp

end HarmonicBlocks
end

-- SourceExtension
section
namespace HarmonicSpectral
open Filter

/-- The expansion uses the source's unshifted index. In particular, its
integer continuation agrees with the original raw entries on a tail. -/
theorem two_sided_source {a : ℕ → ℕ} {c : ℕ} (hr : Eventual a)
    (hg : HarmonicBlocks.Growth a c) {L : ℝ}
    (hlim : Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L))
    (hrc : IsConjRoot ℚ (L:ℂ) (L:ℂ)⁻¹)
    (pair : ∀ z : ℂ, IsConjRoot ℚ (L:ℂ) z → z ≠ (L:ℂ) → z ≠ (L:ℂ)⁻¹ → ‖z‖ = 1) :
    ∃ N : ℕ, ∃ t : ℤ → ℤ, ∃ b d : ℂ, ∃ U : Finset ℂ, ∃ f : ℂ → ℂ,
      (∀ z ∈ U, ‖z‖ = 1) ∧ (∀ n ≥ N, t (n:ℤ) = (a n:ℤ)) ∧
      ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + ∑ z ∈ U, f z*z^k := by
  obtain ⟨L',C,hL,hC,he,_,_,hq⟩ := hg
  have hLeq := tendsto_nhds_unique hq hlim
  subst L'
  have hpos : 0 < L := by linarith
  let A : ℂ := (C/L:ℝ)
  let K : ℝ := max (2+c:ℝ) ‖(a 0:ℂ)-A‖
  have err (n : ℕ) : ‖((a n:ℤ):ℂ)-A*(L:ℂ)^n‖ ≤ K := by
    cases n with
    | zero => simp [K]
    | succ j =>
      apply le_trans _ (le_max_left _ _)
      have hb := abs_le.mp (he j)
      have heq : (C/L)*L^(j+1)=C*L^j := by rw [pow_succ]; field_simp
      simp only [Int.cast_natCast, A, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,heq]
      exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2,Nat.cast_nonneg (α:=ℝ) c]⟩
  have hL' : 1 < ‖(L:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos hpos] using (show 1 < L by linarith)
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hC.ne' hpos.ne')
  obtain ⟨d,g,M,hM⟩ := hr
  have hM' (n : ℕ) (hn : M ≤ n) :
      (((a (n+d):ℕ):ℤ):ℚ) = ∑ j : Fin d, g j * (((a (n+j):ℕ):ℤ):ℚ) := by
    simpa only [Int.cast_natCast] using hM n hn
  obtain ⟨N,_,hw⟩ := two_sided (a:=fun n => (a n:ℤ)) g hM' hA hL' err hrc pair
  exact ⟨N,hw⟩

end HarmonicSpectral
end

-- Reciprocal
section
namespace HarmonicSpectral
open Polynomial
open scoped ComplexConjugate

private theorem reverse_at {p : ℚ[X]} {z : ℂ} (hz : z ≠ 0) :
    aeval z p.reverse = 0 ↔ aeval z⁻¹ p = 0 := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  simpa [aeval_def, invOf_eq_inv] using eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ p

private theorem unit_conj_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have hi : Complex.normSq z = 1 := by rw [← Complex.sq_norm,hz]; norm_num
  simp [Complex.inv_def,hi]

/-- A single unit-modulus conjugate makes the entire set of conjugates
invariant under inversion. -/
theorem paired {L w : ℂ} (hL : IsIntegral ℚ L) (hpos : L ≠ 0)
    (hw : IsConjRoot ℚ L w) (hn : ‖w‖ = 1) :
    ∀ z : ℂ, IsConjRoot ℚ L z → IsConjRoot ℚ L z⁻¹ := by
  let p := minpoly ℚ L
  have hw0 : w ≠ 0 := by intro h; simp [h] at hn
  have hcon : IsConjRoot ℚ w (conj w) :=
    isConjRoot_of_algEquiv w (Complex.conjAe.restrictScalars ℚ)
  have hw' : IsConjRoot ℚ L w⁻¹ := by simpa only [unit_conj_inv hn] using hw.trans hcon
  have hwR : aeval w p.reverse = 0 := (reverse_at hw0).mpr hw'.aeval_eq_zero
  obtain ⟨q,hq⟩ := minpoly.dvd ℚ w hwR
  have hwp : minpoly ℚ w = p := hw.symm
  rw [hwp] at hq
  intro z hz
  have hz0 : z ≠ 0 := by intro hh; subst z; exact hpos (by simpa using hz)
  apply isConjRoot_of_aeval_eq_zero hL
  apply (reverse_at hz0).mp
  rw [show (minpoly ℚ L).reverse = p*q from hq, map_mul]
  exact mul_eq_zero_of_left hz.aeval_eq_zero _

/-- The actual Pisot/Salem alternatives, expressed by the moduli of every
conjugate. In the Salem case there is a unit-modulus conjugate, the reciprocal
is conjugate, and all conjugates off the two real candidates have modulus one. -/
theorem dichotomy {L : ℂ} (hi : IsIntegral ℚ L) (hL : 1 < ‖L‖)
    (bound : ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ ≤ 1) :
    (∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ < 1) ∨
    ((∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1) ∧ IsConjRoot ℚ L L⁻¹ ∧
      ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) := by
  by_cases h : ∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1
  · obtain ⟨w,hw,hn⟩ := h
    have hL0 : L ≠ 0 := by intro hz; norm_num [hz] at hL
    have invs := paired hi hL0 hw hn
    refine Or.inr ⟨⟨w,hw,hn⟩,invs L IsConjRoot.refl,?_⟩
    intro z hz ha hb
    have hz0 : z ≠ 0 := by intro he; subst z; exact hL0 (by simpa using hz)
    have hneq : z⁻¹ ≠ L := by intro e; apply hb; rw [← e,inv_inv]
    have hbound := bound _ (invs z hz) hneq
    rw [norm_inv] at hbound
    exact (bound z hz ha).antisymm ((inv_le_one₀ (norm_pos_iff.mpr hz0)).mp hbound)
  · exact Or.inl fun z hz hn => lt_of_le_of_ne (bound z hz hn) (fun he => h ⟨z,hz,he⟩)

end HarmonicSpectral
end

-- CanonicalDichotomy
section
namespace HarmonicSpectral
open Filter

def Alternatives (L : ℂ) : Prop :=
  (∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → ‖z‖ < 1) ∨
    ((∃ w : ℂ, IsConjRoot ℚ L w ∧ ‖w‖ = 1) ∧ IsConjRoot ℚ L L⁻¹ ∧
      ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1)

/-- The ratio is the original consecutive-term limit. The same witness obeys all
finite shifted endpoint intervals, and the alternatives use actual Q-conjugacy. -/
def SourceAlternatives (a : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ L : ℝ, 2 < L ∧
    (∀ n : ℕ, ((a (n+2):ℝ)+c+1)/((a (n+1):ℝ)+c+1) ≤ L ∧
      L ≤ ((a (n+2):ℝ)+c+2)/((a (n+1):ℝ)+c)) ∧
    Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L) ∧
    IsIntegral ℤ (L:ℂ) ∧ Alternatives L

theorem of_growth {a : ℕ → ℕ} {c : ℕ} (hr : Eventual a) (hg : HarmonicBlocks.Growth a c) :
    SourceAlternatives a c := by
  obtain ⟨L,C,hL,hC,he,hi,_,hq⟩ := hg
  have hpos : 0 < L := by linarith
  have hh (n : ℕ) (hn : 1 ≤ n) :
      ‖(a n : ℂ)-((C/L:ℝ):ℂ)*(L:ℂ)^n‖ ≤ 2+c := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hbound := abs_le.mp (he j)
    have heq : (C/L)*L^(j+1)=C*L^j := by rw [pow_succ]; field_simp
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,heq]
    exact abs_le.mpr ⟨by linarith [hbound.1], by linarith [hbound.2, Nat.cast_nonneg (α:=ℝ) c]⟩
  have hL' : 1 < ‖(L:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos hpos] using (show 1 < L by linarith)
  have hc' : ((C/L:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hC.ne' hpos.ne')
  obtain ⟨hint,hb⟩ := spectrum hr hc' hL' hh
  exact ⟨L,hL,hi,hq,hint,dichotomy (hint.tower_top : IsIntegral ℚ (L:ℂ)) hL' hb⟩

end HarmonicSpectral
end

-- UnitReturns
section
namespace HarmonicSpectral
open Filter Topology

/-- The same unbounded times return all coordinates of a finite torus near one. -/
theorem torus_return {ι : Type*} [Fintype ι] (p : ι → Circle) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∀ i, Tendsto (fun k => (p i)^d k) atTop (𝓝 1) := by
  obtain ⟨y,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => fun i => (p i)^n)
  let d (k : ℕ) := φ (k+k)-φ k
  have hd (k : ℕ) : k ≤ d k := by have := hφ.add_le_nat k k; dsimp [d]; omega
  refine ⟨d,tendsto_atTop_mono hd tendsto_id,?_⟩
  intro i
  have hi := tendsto_pi_nhds.mp ht i
  have h2 : Tendsto (fun k : ℕ => k+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k k) tendsto_id
  have hz := (hi.comp h2).mul hi.inv
  simpa [d,pow_sub _ (hφ.monotone (Nat.le_add_right _ _)),Function.comp_def] using hz

noncomputable def unitSum (T : Finset ℂ) (f : ℂ → ℂ) (j : ℤ) : ℂ := ∑ z ∈ T, f z*z^j

/-- Every two-sided mode value is a subsequential limit at arbitrarily late times. -/
theorem unit_sum_return (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1) (j : ℤ) :
    ∃ m : ℕ → ℤ, Tendsto m atTop atTop ∧
      Tendsto (fun k => unitSum T f (m k)) atTop (𝓝 (unitSum T f j)) := by
  classical
  let p (i : T) : Circle := ⟨i.1,by change dist i.1 0 = 1; simpa using hu i.1 i.2⟩
  obtain ⟨d,hd,hp⟩ := torus_return p
  let m (k : ℕ) := j+(d k:ℤ)
  refine ⟨m,tendsto_atTop_add_const_left _ j (tendsto_natCast_atTop_atTop.comp hd),?_⟩
  apply tendsto_finsetSum
  intro z hz
  have hc := (continuous_subtype_val.tendsto (1:Circle)).comp (hp ⟨z,hz⟩)
  change Tendsto (fun k => ((p ⟨z,hz⟩ ^ d k : Circle) : ℂ)) atTop (𝓝 (1:ℂ)) at hc
  have hh : Tendsto (fun k => z^(d k)) atTop (𝓝 (1:ℂ)) := by
    exact hc.congr' (Filter.Eventually.of_forall fun k => Circle.coe_pow (p ⟨z,hz⟩) (d k))
  have hn : z ≠ 0 := by intro h; simpa [h] using hu z hz
  have hm := hh.const_mul (f z*z^j)
  simpa [m,zpow_add₀ hn,mul_assoc] using hm

/-- If an error decays at +infinity, asymptotic real bounds constrain every unit-mode value,
including negative integer times. -/
theorem unit_sum_bounds (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (bias : ℝ) (e : ℤ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      -ε ≤ bias+(unitSum T f k).re+e k ∧ bias+(unitSum T f k).re+e k ≤ 1+ε)
    (j : ℤ) : 0 ≤ bias+(unitSum T f j).re ∧ bias+(unitSum T f j).re ≤ 1 := by
  obtain ⟨m,hm,hr⟩ := unit_sum_return T f hu j
  have hh : Tendsto (fun n => bias+(unitSum T f (m n)).re+e (m n)) atTop
      (𝓝 (bias+(unitSum T f j).re)) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.continuousAt.tendsto.comp hr).const_add bias).add (he.comp hm)
  have hb (ε : ℝ) (hε : 0 < ε) : -ε ≤ bias+(unitSum T f j).re ∧ bias+(unitSum T f j).re ≤ 1+ε := by
    have ht := hm.eventually (h ε hε)
    exact ⟨ge_of_tendsto hh (ht.mono fun _ hv => hv.1),le_of_tendsto hh (ht.mono fun _ hv => hv.2)⟩
  constructor
  · by_contra! hn
    have h' := (hb (-(bias+(unitSum T f j).re)/2) (by linarith)).1
    linarith
  · by_contra! hn
    have h' := (hb ((bias+(unitSum T f j).re-1)/2) (by linarith)).2
    linarith

end HarmonicSpectral
end

-- CenteredBlocks
section
namespace HarmonicBlocks
open Finset Real

private theorem centered_step (s : ℝ) (hs : 1 ≤ s) :
    let j := s+1
    let d := log (2*j+1) - log (2*s+1) - 1/j
    0 ≤ d ∧ d ≤ 1/s^2 - 1/j^2 := by
  let j := s+1
  let x := 1/(2*j)
  have hj : 1 < j := by dsimp [j]; linarith
  have hjp : 0 < j := by linarith
  have hs' : 0 < s := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have hh0 := Real.sum_range_le_log_div hx.le hx1 1
  have hh1 := Real.log_div_le_sum_range_add hx.le hx1 1
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero,
    div_one, Nat.reduceAdd, Nat.reduceMul] at hh0 hh1
  have hex : (1+x)/(1-x) = (2*j+1)/(2*s+1) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hx1.ne') (by positivity)).mpr
    dsimp [x,j]
    field_simp
    ring
  rw [hex,Real.log_div (by positivity) (by positivity)] at hh0 hh1
  change 0 ≤ log (2*j+1)-log (2*s+1)-1/j ∧ _ ≤ _
  have hxj : 2*x = 1/j := by dsimp [x]; ring
  have hRem : 2*(x^3/(1-x^2)) ≤ 1/s^2-1/j^2 := by
    dsimp [x,j]
    have hD : 0 < 1-(1/(2*(s+1)))^2 := by change 0 < 1-x^2; nlinarith [mul_pos hx (sub_pos.mpr hx1)]
    field_simp
    apply (div_le_iff₀ (by nlinarith [sq_nonneg s] : 0 < 2^2*(s+1)^2-1)).mpr
    nlinarith [sq_nonneg s, pow_nonneg hs'.le 3, pow_nonneg hs'.le 4]
  constructor <;> linarith

theorem centered_block (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
    let d := log (2*(v:ℝ)+1)-log (2*(u:ℝ)+1)-mass u v
    0 ≤ d ∧ d ≤ 1/(u:ℝ)^2 - 1/(v:ℝ)^2 := by
  induction v, huv using Nat.le_induction with
  | base => simp [mass]
  | succ v huv ih =>
    have hv : 1 ≤ (v:ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    have hs := centered_step (v:ℝ) hv
    have hset : Ioc u (v+1) = insert (v+1) (Ioc u v) := by
      ext i
      simp only [mem_Ioc,mem_insert]; omega
    have hh : mass u (v+1) = mass u v + 1/((v:ℝ)+1) := by
      simp [mass,hset,one_div,add_comm]
    dsimp only at ih hs ⊢
    rw [hh,Nat.cast_add_one]
    constructor <;> linarith [hs.1,hs.2,ih.1,ih.2]

end HarmonicBlocks
end

-- EndpointSigns
section
namespace HarmonicBlocks
open Real Finset

private theorem log_separates {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hc : p < (p-q)*s) : 1/s < log (p/q) := by
  have hi : 1/s < 1-q/p := by
    apply (div_lt_iff₀ hs).mpr
    have he : (1-q/p)*s = ((p-q)*s)/p := by field_simp
    rw [he]
    apply (lt_div_iff₀ hp).mpr
    linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hh
  rw [Real.log_div hp.ne' hq.ne']
  linarith

def prodOuter (u w : ℕ) := (2*w+1)*(2*u+1)
def prodMiddle (v : ℕ) := (2*v+1)^2

/-- A true test implies strict increase; the opposite test implies strict decrease. -/
theorem compare_blocks (u v w : ℕ) (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) :
    let p := prodOuter u w
    let q := prodMiddle v
    ((q*u^2+p < p*u^2) → mass u v < mass v w) ∧
      ((p*u^2+q < q*u^2) → mass v w < mass u v) := by
  dsimp only
  let p : ℝ := prodOuter u w
  let q : ℝ := prodMiddle v
  let s : ℝ := (u:ℝ)^2
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hv' : (0:ℝ) < v := by exact_mod_cast hu.trans_le huv
  have hp : 0 < p := by dsimp [p,prodOuter]; positivity
  have hq : 0 < q := by dsimp [q,prodMiddle]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hlog : log (p/q) =
      (log (2*(w:ℝ)+1)-log (2*(v:ℝ)+1)) -
      (log (2*(v:ℝ)+1)-log (2*(u:ℝ)+1)) := by
    dsimp [p,q,prodOuter,prodMiddle]
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have ha := centered_block u v hu huv
  have hb := centered_block v w (hu.trans_le huv) hvw
  dsimp only at ha hb
  have hrec : 1/(v:ℝ)^2 ≤ 1/(u:ℝ)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hw0 : 0 ≤ 1/(w:ℝ)^2 := by positivity
  constructor
  · intro h
    have hc : q*s+p < p*s := by dsimp [p,q,s]; exact_mod_cast h
    have hh := log_separates hp hq hs (by linarith)
    rw [hlog] at hh
    dsimp [s] at hh
    linarith [ha.1,hb.2]
  · intro h
    have hc : p*s+q < q*s := by dsimp [p,q,s]; exact_mod_cast h
    have hh := log_separates hq hp hs (by linarith)
    rw [show q/p = (p/q)⁻¹ by simp, Real.log_inv, hlog] at hh
    dsimp [s] at hh
    linarith [hb.1,ha.2,show 0 ≤ 1/(v:ℝ)^2 by positivity]

end HarmonicBlocks
end

-- EndpointReplay
section
namespace HarmonicBlocks
open Finset
private theorem mass_mono (v : ℕ) {j k : ℕ} (hj : j ≤ k) : mass v j ≤ mass v k := by
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · exact Ioc_subset_Ioc_right hj
  · intros; positivity

theorem Chain.next_of_test {u : ℕ → ℕ} (h : Chain u) (n v w z : ℕ)
    (huv : u n = v) (huw : u (n+1) = w) (hz : 0 < z)
    (hs : mass v w < mass w z) (hp : mass w (z-1) ≤ mass v w) : u (n+2) = z := by
  rw [h.next,block,huv,huw]
  let S := {k : ℕ | mass v w < mass w k}
  have hm : z ∈ S := hs
  have hle := Nat.sInf_le hm
  have hmem := Nat.sInf_mem (Set.nonempty_of_mem hm)
  change mass v w < mass w (sInf S) at hmem
  change sInf S = z
  by_contra! hne
  have hl := mass_mono w (show sInf S ≤ z-1 by omega)
  linarith

def checkStep (v w z : ℕ) : Bool :=
  decide (0 < v ∧ v ≤ w ∧ w < z ∧
    prodMiddle w*v^2+prodOuter v z < prodOuter v z*v^2 ∧
    prodOuter v (z-1)*v^2+prodMiddle w < prodMiddle w*v^2)

theorem Chain.checked_step {u : ℕ → ℕ} (h : Chain u) {n v w z : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) (hc : checkStep v w z = true) : u (n+2) = z := by
  simp only [checkStep,decide_eq_true_eq] at hc
  obtain ⟨hp,hle,hlt,hs,hh⟩ := hc
  apply h.next_of_test n v w z hv hw (by omega)
  · exact (compare_blocks v w z hp hle hlt.le).1 hs
  · exact ((compare_blocks v w (z-1) hp hle (by omega)).2 hh).le

theorem Chain.rational_step {u : ℕ → ℕ} (h : Chain u) {n v w z : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) (hz : 0 < z)
    (hi : qmass 0 v w < qmass 0 w z) (lo : qmass 0 w (z-1) ≤ qmass 0 v w) : u (n+2) = z := by
  apply h.next_of_test n v w z hv hw hz
  · change mass (v+0) (w+0) < mass (w+0) (z+0)
    rw [←cast_qmass,←cast_qmass]; exact_mod_cast hi
  · change mass (w+0) ((z-1)+0) ≤ mass (v+0) (w+0)
    rw [←cast_qmass,←cast_qmass]; exact_mod_cast lo

/-- The centered quadratic estimate proposes the next endpoint. Each accepted step
carries both harmonic comparisons, independently of how the candidate was selected. -/
def predict (v w : ℕ) : ℕ := ((2*w+1)^2-(2*v+1))/(2*(2*v+1))+1

def advance (v w : ℕ) : Option ℕ :=
  let z := predict v w
  if checkStep v w z then some z else
  if checkStep v w (z+1) then some (z+1) else
  if checkStep v w (z-1) then some (z-1) else none

def replayN : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, v, w => some (v,w)
  | k+1, v, w => (advance v w).bind (fun z => replayN k w z)

private theorem advance_ok {v w z : ℕ} (ht : advance v w = some z) : checkStep v w z = true := by
  simp only [advance] at ht
  split at ht <;> rename_i h
  · simpa using Option.some.inj ht ▸ h
  · split at ht <;> rename_i h'
    · simpa using Option.some.inj ht ▸ h'
    · split at ht <;> rename_i h''
      · simpa using Option.some.inj ht ▸ h''
      · contradiction

theorem Chain.replayN_sound {u : ℕ → ℕ} (h : Chain u) (k : ℕ) {n v w : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) {final : ℕ × ℕ} (hc : replayN k v w = some final) :
    (u (n+k),u (n+k+1)) = final := by
  induction k generalizing n v w with
  | zero => simpa [replayN,hv,hw] using hc
  | succ k ih =>
    cases he : advance v w with
    | none => simp [replayN,he] at hc
    | some z =>
      have hn := h.checked_step hv hw (advance_ok he)
      have ht : replayN k w z = some final := by simpa [replayN,he] using hc
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih (n:=n+1) hw hn ht

theorem first_least_eq (c k : ℕ) (hk : 0 < k) (hi : 1 < qmass c 1 k)
    (lo : qmass c 1 (k-1) ≤ 1) : sInf {j : ℕ | 1 < qmass c 1 j} = k := by
  let S := {j : ℕ | 1 < qmass c 1 j}
  have hmem : k ∈ S := hi
  have hs := Nat.sInf_le hmem
  have hspec := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  change sInf S = k
  by_contra! hne
  have hx : sInf S + c ≤ k-1+c := by omega
  have hh := mass_mono (1+c) hx
  rw [←cast_qmass,←cast_qmass] at hh
  have hq : qmass c 1 (sInf S) ≤ qmass c 1 (k-1) := by exact_mod_cast hh
  exact (not_lt_of_ge (hq.trans lo)) hspec

end HarmonicBlocks
end

-- Backward
section
namespace HarmonicBlocks

/-- The second difference with a root of multiplicity two at the growth ratio. -/
def delta (L : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  s (n+2) - 2*L*s (n+1) + L^2*s n

/-- Any unit-spaced extension with Boyd's asymptotic error equation agrees with the
original sequence back to its first index, as soon as it agrees on an infinite tail. -/
theorem extend_backwards (L : ℝ) (hL : 27/10 ≤ L)
    (s t r v : ℕ → ℝ)
    (hs : ∀ n, -(1/4) ≤ delta L s n ∧ delta L s n ≤ 5/4)
    (ht : ∀ n, delta L t n = r n + v n)
    (hr : ∀ n, r n = L * r (n+1))
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (hgap : ∀ n, ∃ z : ℤ, t n - s n = z)
    (N : ℕ) (hN : ∀ n, N ≤ n → t n = s n) : ∀ n, t n = s n := by
  have hLp : 0 < L := by linarith
  have hsep : 5/4 * (1+L) < L^2 := by
    nlinarith [mul_nonneg (show 0 ≤ L-27/10 by linarith) (show 0 ≤ L+1 by linarith)]
  have byDistance : ∀ k n : ℕ, N ≤ n+k → t n = s n := by
    intro k
    induction k with
    | zero =>
      intro n hn
      exact hN n (by omega)
    | succ k ih =>
      intro n hn
      have h1 := ih (n+1) (by omega)
      have h2 := ih (n+2) (by omega)
      have h3 := ih (n+3) (by omega)
      have hNext : delta L t (n+1) = delta L s (n+1) := by
        unfold delta
        simpa only [Nat.add_assoc] using congrArg₂ (· + ·)
          (congrArg₂ (· - ·) h3 (congrArg (fun x => 2*L*x) h2))
          (congrArg (fun x => L^2*x) h1)
      have hRel : delta L t n - delta L s n = L^2*(t n - s n) := by
        unfold delta
        rw [h1, h2]
        ring
      have Rlo : -(5/4) ≤ r (n+1) := by linarith [(hs (n+1)).1,(hv (n+1)).2,ht (n+1)]
      have Rhi : r (n+1) ≤ 5/4 := by linarith [(hs (n+1)).2,(hv (n+1)).1,ht (n+1)]
      have slo := mul_le_mul_of_nonneg_left Rlo hLp.le
      have shi := mul_le_mul_of_nonneg_left Rhi hLp.le
      have hi : L^2*(t n-s n) < L^2 := by linarith [(hr n),(ht n),(hv n).2,(hs n).1]
      have lo : -(L^2) < L^2*(t n-s n) := by linarith [(hr n),(ht n),(hv n).1,(hs n).2]
      have Lpos : 0 < L^2 := sq_pos_of_pos hLp
      obtain ⟨z,hz⟩ := hgap n
      rw [hz] at hi lo
      have zu : (z : ℝ) < 1 := by
        apply (mul_lt_mul_iff_right₀ Lpos).mp
        simpa using hi
      have zl : (-1 : ℝ) < z := by
        apply (mul_lt_mul_iff_right₀ Lpos).mp
        simpa using lo
      have zi : z < 1 := by exact_mod_cast zu
      have zj : -1 < z := by exact_mod_cast zl
      have : z = 0 := by omega
      rw [this] at hz
      simpa using sub_eq_zero.mp (by simpa using hz : t n - s n = 0)
  intro n
  exact byDistance N n (by omega)

end HarmonicBlocks
end

-- Curvature
section
namespace HarmonicBlocks
open Finset

noncomputable def center (j : ℕ) : ℝ := j + 1/2

private theorem Chain.product_bounds {u : ℕ → ℕ} (h : Chain u) (n : ℕ) :
    let a := u n
    let b := u (n+1)
    let d := u (n+2)
    prodMiddle b*a^2 ≤ prodOuter a d*a^2+prodMiddle b ∧
    prodOuter a (d-1)*a^2 ≤ prodMiddle b*a^2+prodOuter a (d-1) := by
  dsimp only
  let a := u n
  let b := u (n+1)
  let d := u (n+2)
  have ha : 0 < a := (h.positive_large _).1
  have hab : a ≤ b := by have : 2*a < b := h.double_lt n; omega
  have hbd : b < d := by have : 2*b < d := h.double_lt (n+1); omega
  have hpos : mass a b < mass b d := (h.increment n).1
  have hlow : mass b (d-1) ≤ mass a b := by
    by_contra! hh
    have hx := Nat.sInf_le (s:={j : ℕ | block u n < mass b j}) hh
    have hd : d = sInf {j : ℕ | block u n < mass b j} := h.next n
    omega
  constructor
  · by_contra! hf
    exact (not_lt_of_ge hpos.le) ((compare_blocks a b d ha hab hbd.le).2 hf)
  · by_contra! hf
    exact (not_lt_of_ge hlow) ((compare_blocks a b (d-1) ha hab (by omega)).1 hf)

theorem Chain.curvature_bounds {u : ℕ → ℕ} (h : Chain u) (n : ℕ) (L : ℝ)
    (hL3 : L ≤ 3)
    (hband : ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    (hsize : 3 ≤ u n) :
    -(16/(u n:ℝ)) ≤ delta L (fun i => center (u i)) n ∧
      delta L (fun i => center (u i)) n ≤ 1 + 41/(u n:ℝ) := by
  let a : ℝ := u n
  let x := center (u n)
  let y := center (u (n+1))
  let z := center (u (n+2))
  have ha : 3 ≤ a := by dsimp [a]; exact_mod_cast hsize
  have hp : 0 < a := by linarith
  have hxx : x = a+1/2 := rfl
  have hx : 0 < x := by linarith
  have hy : 0 < y := by dsimp [y,center]; positivity
  have hd : 1 ≤ u (n+2) := (h.positive_large _).1
  have hp_bounds := h.product_bounds n
  dsimp only at hp_bounds
  have pp (k : ℕ) : (prodOuter (u n) k : ℝ) = 4*x*center k := by
    simp [prodOuter,x,center]; ring
  have pq : (prodMiddle (u (n+1)) : ℝ) = 4*y^2 := by
    simp [prodMiddle,y,center]; ring
  have pz : center (u (n+2)-1) = z-1 := by simp [z,center,Nat.cast_sub hd]; ring
  have hl0 : (prodMiddle (u (n+1)):ℝ)*a^2 ≤
      (prodOuter (u n) (u (n+2)):ℝ)*a^2 + (prodMiddle (u (n+1)):ℝ) := by
    dsimp [a]; exact_mod_cast hp_bounds.1
  have hu0 : (prodOuter (u n) (u (n+2)-1):ℝ)*a^2 ≤
      (prodMiddle (u (n+1)):ℝ)*a^2 + (prodOuter (u n) (u (n+2)-1):ℝ) := by
    dsimp [a]; exact_mod_cast hp_bounds.2
  rw [pq,pp] at hl0
  rw [pq,pp,pz] at hu0
  change _ ≤ 4*x*z*a^2 + _ at hl0
  have hab1 := (div_le_iff₀ (by positivity)).mp hband.1
  have hab2 := (le_div_iff₀ (show (0:ℝ)<u n from hp)).mp hband.2
  have he1 : -(3:ℝ) ≤ y - L*x := by
    dsimp [x,y,center]
    linarith
  have he2 : y - L*x ≤ 3 := by
    dsimp [x,y,center]
    linarith
  have hy4 : y ≤ 4*a := by
    have h1 : y ≤ L*(a+1)+(-1/2) := by dsimp [a,y,center]; linarith
    have hh := mul_le_mul_of_nonneg_right hL3 (show 0 ≤ a+1 by linarith)
    linarith
  have hysq := mul_le_mul hy4 hy4 hy.le (by linarith : 0 ≤ 4*a)
  let Q := y^2/x
  have hQ : Q*x = y^2 := div_mul_cancel₀ _ hx.ne'
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ16 : Q ≤ 16*a := by
    apply (div_le_iff₀ hx).mpr
    nlinarith
  have hpos : 0 < a^2 := by positivity
  have hl : Q*(a^2-1) ≤ z*a^2 := by
    apply (mul_le_mul_iff_right₀ hx).mp
    nlinarith only [hl0, congrArg (fun t => t*(a^2-1)) hQ,hQ]
  have hh : (z-1)*(a^2-1) ≤ Q*a^2 := by
    apply (mul_le_mul_iff_right₀ hx).mp
    nlinarith only [hu0,congrArg (fun t => t*a^2) hQ]
  have hlz : -(16/a) ≤ z-Q := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    have heq : a^2 * -(16/a) = -16*a := by field_simp
    rw [heq]
    nlinarith only [hl,hQ16]
  have huz : z-Q ≤ 1+32/a := by
    have hP : 0 < a^2-1 := by nlinarith
    apply (mul_le_mul_iff_right₀ hP).mp
    have heq : (a^2-1)*(1+32/a) = (a^2-1)+32*a-32/a := by field_simp; ring
    rw [heq]
    have hh32 : 32/a ≤ 16*a := by apply (div_le_iff₀ hp).mpr; nlinarith
    nlinarith only [hh,hQ16,hh32]
  have hdlt : delta L (fun i => center (u i)) n = z-Q + (y-L*x)^2/x := by
    change z-2*L*y+L^2*x = z-y^2/x+(y-L*x)^2/x
    field_simp; ring
  have herr0 : 0 ≤ (y-L*x)^2/x := by positivity
  have herr : (y-L*x)^2/x ≤ 9/a := by
    apply (div_le_div_iff₀ hx hp).mpr
    have hsq : (y-L*x)^2 ≤ 9 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ 3+(y-L*x)) (by linarith : 0 ≤ 3-(y-L*x))]
    nlinarith [mul_le_mul_of_nonneg_right hsq hp.le]
  rw [hdlt]
  change -(16/a) ≤ _ ∧ _ ≤ 1+41/a
  constructor
  · linarith
  · have hs : 41/a = 32/a+9/a := by ring
    linarith

theorem Chain.grows_with_index {u : ℕ → ℕ} (h : Chain u) (n : ℕ) : n < u n := by
  induction n with
  | zero => exact h.first_pos
  | succ n ih => have hd := h.double_lt n; omega

/-- The tail errors tend to zero on both sides of the permitted interval. -/
theorem Chain.curvature_eventually {u : ℕ → ℕ} (h : Chain u) {L : ℝ} (hL3 : L ≤ 3)
    (hband : ∀ n, ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, -ε ≤ delta L (fun i => center (u i)) n ∧
      delta L (fun i => center (u i)) n ≤ 1 + ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (41/ε)
  filter_upwards [Filter.eventually_ge_atTop (max 3 N)] with n hn
  have hu := h.grows_with_index n
  have hx : (N:ℝ) ≤ u n := by exact_mod_cast (show N ≤ u n by omega)
  have hp : (0:ℝ) < u n := by exact_mod_cast (h.positive_large n).1
  have hh : 41/(u n:ℝ) ≤ ε := (div_le_iff₀ hp).mpr (by
    have := (div_lt_iff₀ hε).mp (hN.trans_le hx); linarith)
  have hd := h.curvature_bounds n L hL3 (hband n) (by omega)
  have he : 16/(u n:ℝ) ≤ 41/(u n:ℝ) := by gcongr; norm_num
  constructor <;> linarith [hd.1,hd.2]

theorem Chain.curvature_late {u : ℕ → ℕ} (h : Chain u) {L : ℝ} (hL3 : L ≤ 3)
    (hband : ∀ n, ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    {n : ℕ} (hs : 164 ≤ u n) :
    -(1/4) ≤ delta L (fun i => center (u i)) n ∧ delta L (fun i => center (u i)) n ≤ 5/4 := by
  have hd := h.curvature_bounds n L hL3 (hband n) (by omega)
  have hp : (0:ℝ) < u n := by exact_mod_cast (h.positive_large n).1
  have hs' : (164:ℝ) ≤ u n := by exact_mod_cast hs
  have he : 41/(u n:ℝ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  have he' : 16/(u n:ℝ) ≤ 41/(u n:ℝ) := by gcongr; norm_num
  constructor <;> linarith [hd.1,hd.2]

theorem delta_window {x y z L lo hi : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ lo)
    (h1 : lo ≤ L) (h2 : L ≤ hi) (hl : -(1/4) ≤ z-2*hi*y+lo^2*x)
    (hh : z-2*lo*y+hi^2*x ≤ 5/4) :
    -(1/4) ≤ z-2*L*y+L^2*x ∧ z-2*L*y+L^2*x ≤ 5/4 := by
  have hp : 0 ≤ L := hlo.trans h1
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo h1 2) hx
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp h2 2) hx
  have c := mul_le_mul_of_nonneg_right h1 hy
  have d := mul_le_mul_of_nonneg_right h2 hy
  constructor <;> linarith

end HarmonicBlocks
end

-- BackwardTest
section
namespace HarmonicBlocks

def stencil (L a b c d : ℝ) : ℝ := (c-2*L*b+L^2*a) - L*(d-2*L*c+L^2*b)

theorem stencil_necessary {L a b c d r r' : ℝ} (hL : 0 ≤ L) (hr : r=L*r')
    (h0 : 0 ≤ c-2*L*b+L^2*a-r ∧ c-2*L*b+L^2*a-r ≤ 1)
    (h1 : 0 ≤ d-2*L*c+L^2*b-r' ∧ d-2*L*c+L^2*b-r' ≤ 1) :
    -L ≤ stencil L a b c d ∧ stencil L a b c d ≤ 1 := by
  have ha := mul_nonneg hL h1.1
  have hb := mul_le_mul_of_nonneg_left h1.2 hL
  unfold stencil
  constructor <;> nlinarith only [ha,hb,h0.1,h0.2,hr]

private theorem stencil_mono (L b c d : ℝ) : Monotone (fun a => stencil L a b c d) := by
  intro a a' haa
  unfold stencil
  linarith [mul_le_mul_of_nonneg_left haa (sq_nonneg L)]

theorem predecessor {L b c d : ℝ} {z low high : ℤ}
    (hg : -L ≤ stencil L ((z:ℝ)+1/2) b c d ∧ stencil L ((z:ℝ)+1/2) b c d ≤ 1)
    (hl : stencil L ((low:ℝ)-1+1/2) b c d < -L)
    (hh : 1 < stencil L ((high:ℝ)+1+1/2) b c d) : low ≤ z ∧ z ≤ high := by
  constructor
  · by_contra! he
    have hz : (z:ℝ) ≤ (low:ℝ)-1 := by exact_mod_cast (show z ≤ low-1 by omega)
    have h := stencil_mono L b c d (show (z:ℝ)+1/2 ≤ (low:ℝ)-1+1/2 by linarith)
    linarith [hg.1]
  · by_contra! he
    have hz : (high:ℝ)+1 ≤ (z:ℝ) := by exact_mod_cast (show high+1 ≤ z by omega)
    have h := stencil_mono L b c d (show (high:ℝ)+1+1/2 ≤ (z:ℝ)+1/2 by linarith)
    linarith [hg.2]

/-- A continuation matches the first three actual terms and obeys a necessary
inequality for the proposed backward model at every integer. -/
def Continuation (a : ℕ → ℕ) (c : ℕ) (L : ℝ) : Prop :=
  ∃ t : ℤ → ℝ, (∀ i, ∃ z : ℤ, t i = (z:ℝ)+1/2) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 → t (i:ℤ) = center (a i+c)) ∧
    ∀ i : ℤ, -L ≤ stencil L (t i) (t (i+1)) (t (i+2)) (t (i+3)) ∧
      stencil L (t i) (t (i+1)) (t (i+2)) (t (i+3)) ≤ 1

end HarmonicBlocks
end

-- ModeFilter
section
namespace HarmonicSpectral
open Filter Topology Finset
open HarmonicBlocks

def dz (L : ℝ) (t : ℤ → ℝ) (k : ℤ) := t (k+2) - 2*L*t (k+1) + L^2*t k

private theorem unit_filter (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (L : ℂ) (k : ℤ) : unitSum T f (k+2) - 2*L*unitSum T f (k+1)+L^2*unitSum T f k =
      unitSum T (fun z => f z*(z-L)^2) k := by
  unfold unitSum
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have h0 : z ≠ 0 := by intro h; simpa [h] using hu z hz
  rw [zpow_add₀ h0,zpow_add₀ h0]
  norm_num
  ring

theorem modes_filtered {t : ℤ → ℤ} {L : ℝ} (hL : 1 < L) (shift : ℝ)
    (b d : ℂ) (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (he : ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + unitSum T f k) :
    ∃ R B : ℝ, ∃ g : ℂ → ℂ, ∀ k : ℤ,
      dz L (fun i => (t i:ℝ)+shift) k = R*(L⁻¹)^k + B + (unitSum T g k).re := by
  let l : ℂ := L
  have hp : 0 < L := by linarith
  have h0 : l ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let d' := d*(l⁻¹-l)^2
  let g (z : ℂ) := f z*(z-l)^2
  refine ⟨d'.re,shift*(1-L)^2,g,?_⟩
  intro k
  have ht : (t (k+2):ℂ) - 2*l*(t (k+1):ℂ) + l^2*(t k:ℂ) =
      d'*(l⁻¹)^k + unitSum T g k := by
    rw [he,he,he]
    have hs := unit_filter T f hu l k
    dsimp only [g,d']
    change b*l^(k+2)+ d*(l⁻¹)^(k+2) + _ - 2*l*(b*l^(k+1)+d*(l⁻¹)^(k+1)+_) +
      l^2*(b*l^k+d*(l⁻¹)^k+_) = _
    rw [zpow_add₀ h0,zpow_add₀ (inv_ne_zero h0),zpow_add₀ h0,zpow_add₀ (inv_ne_zero h0)]
    norm_num only [zpow_ofNat,zpow_one] at *
    linear_combination hs
  have rr := congrArg Complex.re ht
  change ((t (k+2):ℝ)+shift) - 2*L*((t (k+1):ℝ)+shift) + L^2*((t k:ℝ)+shift) = _
  have hcast : (l⁻¹)^k = ((L⁻¹)^k : ℝ) := by simp [l]
  rw [hcast] at rr
  dsimp only [l] at rr
  simp only [Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im] at rr
  norm_num at rr
  simp only [inv_zpow]
  linear_combination rr

end HarmonicSpectral
end

-- FromTail
section
namespace HarmonicSpectral
open Filter Topology HarmonicBlocks

private lemma late_int {P : ℤ → Prop} (h : ∀ᶠ n : ℕ in atTop, P ((n:ℤ)+1)) :
    ∀ᶠ k : ℤ in atTop, P k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨(N:ℤ)+1,fun k hk => ?_⟩
  have he : ((k-1).toNat:ℤ)+1=k := by omega
  rw [← he]
  exact hN _ (by omega)

private lemma decay (R L : ℝ) (hL : 1 < L) :
    Tendsto (fun k : ℤ => R*(L⁻¹)^k) atTop (𝓝 0) := by
  have hp : 0 < L := by linarith
  have h0 : 0 < L⁻¹ := inv_pos.mpr hp
  have h1 : L⁻¹ < 1 := (inv_lt_one₀ hp).mpr hL
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun n : ℕ => R*(L⁻¹)^((n:ℤ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,←Nat.cast_add_one,zpow_natCast,mul_zero] using ht.const_mul R
  intro U hU
  exact late_int (hn hU)

theorem continuation_of_expansion {a : ℕ → ℕ} {c : ℕ} {L : ℝ} (hL : 27/10 ≤ L)
    (s : ℕ → ℝ) (hs : ∀ n, s n = center (a (n+1)+c))
    (hD : ∀ n, -(1/4) ≤ delta L s n ∧ delta L s n ≤ 5/4)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L s n ∧ delta L s n ≤ 1+ε)
    {N : ℕ} (t : ℤ → ℤ) (b d : ℂ) (T : Finset ℂ) (f : ℂ → ℂ)
    (hu : ∀ z ∈ T, ‖z‖=1) (hagree : ∀ n ≥ N, t (n:ℤ) = (a n:ℤ))
    (hex : ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + unitSum T f k) :
    Continuation a c L := by
  let t' (k : ℤ) : ℝ := (t k:ℝ)+((c:ℝ)+1/2)
  let tn (n : ℕ) := t' ((n:ℤ)+1)
  have hpos : 0 < L := by linarith
  obtain ⟨R,B,g,hfilter⟩ := modes_filtered (by linarith : 1<L) ((c:ℝ)+1/2) b d T f hu hex
  let e (k : ℤ) := R*(L⁻¹)^k
  let v (k : ℤ) := B+(unitSum T g k).re
  have hr (k : ℤ) : e k = L*e (k+1) := by
    dsimp [e]
    rw [zpow_add₀ (inv_ne_zero hpos.ne'),zpow_one]; field_simp
  have hde (k : ℤ) : dz L t' k = e k + v k := by
    dsimp [t',e,v]; rw [hfilter k]; ring
  have heq (n : ℕ) (hn : N ≤ n) : tn n = s n := by
    dsimp [tn,t']
    rw [←Nat.cast_add_one,hagree (n+1) (by omega),hs]
    simp [center]; ring
  have hdz (n : ℕ) : delta L tn n = dz L t' ((n:ℤ)+1) := by
    unfold delta dz tn
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    have e2 : (n:ℤ)+2+1 = n+1+2 := by omega
    rw [e2]
  have hvt : ∀ k, 0 ≤ v k ∧ v k ≤ 1 := by
    apply unit_sum_bounds T g hu B e (decay R L (by linarith))
    intro ε hε
    apply late_int
    filter_upwards [hE ε hε,eventually_ge_atTop N] with n hn hN
    have hds : delta L tn n = delta L s n := by
      unfold delta; rw [heq n hN,heq (n+1) (by omega),heq (n+2) (by omega)]
    rw [←hds,hdz,hde] at hn
    change -ε ≤ v _+e _ ∧ v _+e _ ≤ 1+ε
    simpa [add_comm] using hn
  have hgap (n : ℕ) : ∃ z : ℤ, tn n - s n = z := by
    refine ⟨t ((n:ℤ)+1) - (a (n+1):ℤ),?_⟩
    rw [hs]; dsimp [tn,t',center]; push_cast; ring
  have hfull := extend_backwards L hL s tn (fun n => e ((n:ℤ)+1)) (fun n => v ((n:ℤ)+1))
    hD (fun n => (hdz n).trans (hde _)) (fun n => by simpa using hr ((n:ℤ)+1))
    (fun n => hvt _) hgap N heq
  refine ⟨t',?_,?_,?_⟩
  · intro k
    refine ⟨t k + (c:ℤ),?_⟩
    dsimp [t']; push_cast; ring
  · intro i hi _
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    simpa [tn] using (hfull n).trans (hs n)
  · intro k
    have h0 := hvt k
    have h1 := hvt (k+1)
    have hnew (k : ℤ) : 0 ≤ dz L t' k - e k ∧ dz L t' k - e k ≤ 1 := by
      rw [hde]; simpa using hvt k
    have hj := hnew (k+1)
    simp only [dz,show k+1+2 = k+3 by omega,show k+1+1 = k+2 by omega] at hj
    exact stencil_necessary hpos.le (hr k) (hnew k) hj

end HarmonicSpectral
end

-- IntervalSix
section
namespace HarmonicBlocks
open OMA
private noncomputable abbrev u (n : ℕ) := ShiftSix.a (n+1)+6
private theorem h0 : u 0 = 7 := by decide
private theorem h1 : u 1 = 20 := by decide
private theorem h2 : u 2 = 56 :=
  registered_six.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h3 : u 3 = 156 :=
  registered_six.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h4 : u 4 = 433 :=
  registered_six.rational_step (n:=2) h2 h3 (by decide) (by decide +kernel) (by decide +kernel)
def digitSix : ℕ := 14581790705652576772765682038369594118303688163837869683767500796824989712780610044364131691138828659972126116519473173897318367277614501531891660876646368616166354284204227795968909715184388912924326738141111878
private def finalLeft : ℕ := 1873119545727316937050116245708920239245988978305705551317870910256031098747553526475584256991710748364938547684088227995810813638731206782920613316592081520569138222787173051888048670213471460015160742675650356764145260763
private def finalRight : ℕ := 5192534507411259853326464411034679182586340936197039661257456738667257483529720714216652400202334745995263344152440636966712407731123672693436287261459527303307798093473795653685298479676872522335465583004583460541476589353

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem interval_six : ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (ShiftSix.a (n+2):ℝ)/(ShiftSix.a (n+1):ℝ))
      Filter.atTop (nhds L) ∧ (digitSix:ℝ)/((2^175)^4) ≤ L ∧ L ≤ ((digitSix:ℝ)+1)/((2^175)^4) := by
  have ht : replayN 497 156 433 = some (finalLeft,finalRight) := by decide +kernel
  have he := registered_six.replayN_sound 497 (n:=3) h3 h4 ht
  obtain ⟨L,C,hL,hC,he0,hb,hl,hr⟩ := registered_six.source_growth
  have hb0 := hb 500
  have ha : u 500 = finalLeft := congrArg Prod.fst he
  have hv : u 501 = finalRight := congrArg Prod.snd he
  have ha' : (ShiftSix.a 501:ℝ)+6 = finalLeft := by exact_mod_cast ha
  have hv' : (ShiftSix.a 502:ℝ)+6 = finalRight := by exact_mod_cast hv
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hb0
  rw [ha',hv'] at hb0
  refine ⟨L,hr,?_,?_⟩
  · exact le_trans (by norm_num [digitSix,finalLeft,finalRight]) hb0.1
  · exact le_trans hb0.2 (by norm_num [digitSix,finalLeft,finalRight])
end HarmonicBlocks
end

-- CurveSix
section
namespace HarmonicBlocks.CurveSix
open OMA Filter HarmonicBlocks
noncomputable abbrev shiftedEndpoint (n : ℕ) := ShiftSix.a (n+1)+6

private theorem h0 : shiftedEndpoint 0 = 7 := by decide
private theorem h1 : shiftedEndpoint 1 = 20 := by decide
private theorem h2 : shiftedEndpoint 2 = 56 :=
  registered_six.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h3 : shiftedEndpoint 3 = 156 :=
  registered_six.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)
private theorem h4 : shiftedEndpoint 4 = 433 :=
  registered_six.rational_step (n:=2) h2 h3 (by decide) (by decide +kernel) (by decide +kernel)

private theorem h5 : shiftedEndpoint 5 = 1201 :=
  registered_six.checked_step (n:=3) h3 h4 (by decide +kernel)
theorem curvature : ∃ L : ℝ,
    Tendsto (fun n : ℕ => (ShiftSix.a (n+2):ℝ)/(ShiftSix.a (n+1):ℝ)) atTop (nhds L) ∧
    27/10 ≤ L ∧ (∀ n, -(1/4) ≤ delta L (fun i => center (shiftedEndpoint i)) n ∧
      delta L (fun i => center (shiftedEndpoint i)) n ≤ 5/4) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L (fun i => center (shiftedEndpoint i)) n ∧
      delta L (fun i => center (shiftedEndpoint i)) n ≤ 1+ε := by
  obtain ⟨L',C',_,_,_,hb',_,hr'⟩ := registered_six.source_growth
  obtain ⟨T,ht,hi,hj⟩ := interval_six
  have eq' := tendsto_nhds_unique hr' ht
  subst T
  have h1r : (277213193:ℝ)/100000000 ≤ L' := le_trans (by norm_num [digitSix]) hi
  have h2r : L' ≤ (277213194:ℝ)/100000000 := le_trans hj (by norm_num [digitSix])
  have h3r : L' ≤ 3 := by linarith
  have hb0 (n) : ((shiftedEndpoint (n+1):ℝ)+1)/((shiftedEndpoint n:ℝ)+1) ≤ L' ∧ L' ≤ ((shiftedEndpoint (n+1):ℝ)+2)/(shiftedEndpoint n:ℝ) := by
    simpa only [shiftedEndpoint,Nat.cast_add,Nat.cast_ofNat] using hb' n
  refine ⟨L',hr',by linarith,?_,fun ε hε => registered_six.curvature_eventually h3r hb0 ε hε⟩
  intro n
  by_cases hn : 4 ≤ n
  · have hm : Monotone shiftedEndpoint := monotone_nat_of_le_succ fun i => by have hh : 2*shiftedEndpoint i < shiftedEndpoint (i+1) := registered_six.double_lt i; omega
    have hg := hm hn
    rw [h4] at hg
    exact registered_six.curvature_late (n:=n) h3r hb0 (by change 164 ≤ shiftedEndpoint n; omega)
  · have hn' : n ≤ 3 := by omega
    interval_cases n <;> unfold delta <;> norm_num only [Nat.reduceAdd] <;>
      simp only [h0,h1,h2,h3,h4,h5,center,Nat.cast_ofNat] <;>
      exact delta_window (by norm_num) (by norm_num) (by norm_num) h1r h2r (by norm_num) (by norm_num)
end HarmonicBlocks.CurveSix
end

-- BackSix
section
namespace HarmonicBlocks.BackSix
open OMA Filter HarmonicBlocks
private noncomputable abbrev u (n : ℕ) := ShiftSix.a (n+1)+6
private theorem h0 : u 0 = 7 := by decide
private theorem h1 : u 1 = 20 := by decide
private theorem h2 : u 2 = 56 :=
  registered_six.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)

theorem obstruction (L : ℝ) (hr : Tendsto (fun n : ℕ => (ShiftSix.a (n+2):ℝ)/(ShiftSix.a (n+1):ℝ)) atTop (nhds L)) :
    ¬ Continuation ShiftSix.a 6 L := by
  obtain ⟨T,ht,hi,hj⟩ := interval_six
  have heq := tendsto_nhds_unique ht hr
  subst T
  have hl : (277213193:ℝ)/100000000 ≤ L := le_trans (by norm_num [digitSix]) hi
  have hh : L ≤ (277213194:ℝ)/100000000 := le_trans hj (by norm_num [digitSix])
  have hp : 0 ≤ L := by linarith
  have hl2 := pow_le_pow_left₀ (by norm_num) hl 2
  have hh2 := pow_le_pow_left₀ hp hh 2
  have hl3 := pow_le_pow_left₀ (by norm_num) hl 3
  have hh3 := pow_le_pow_left₀ hp hh 3
  rintro ⟨t,hgap,hinit,hst⟩
  have ht1 : t 1 = (15:ℝ)/2 := by
    have hx := hinit 1 (by decide) (by decide)
    change t 1 = center (u 0) at hx
    norm_num [h0,center] at hx ⊢
    exact hx
  have ht2 : t 2 = (41:ℝ)/2 := by
    have hx := hinit 2 (by decide) (by decide)
    change t 2 = center (u 1) at hx
    norm_num [h1,center] at hx ⊢
    exact hx
  have ht3 : t 3 = (113:ℝ)/2 := by
    have hx := hinit 3 (by decide) (by decide)
    change t 3 = center (u 2) at hx
    norm_num [h2,center] at hx ⊢
    exact hx
  obtain ⟨zg0,hzg0⟩ := hgap (0)
  have hg0 := hst (0)
  norm_num only [Int.reduceAdd] at hg0
  rw [hzg0,ht1,ht2,ht3] at hg0
  have cutg0 := predecessor (low:=(3:ℤ)) (high:=(2:ℤ)) hg0
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
  omega
end HarmonicBlocks.BackSix
end

-- RegisteredPisot
section
namespace HarmonicSpectral
open Filter HarmonicBlocks

def RawLimit (a : ℕ → ℕ) (L : ℝ) := Tendsto (fun n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L)

def ForwardCurvature (a : ℕ → ℕ) (c : ℕ) : Prop := ∃ L : ℝ, RawLimit a L ∧
    27/10 ≤ L ∧ (∀ n, -(1/4) ≤ delta L (fun i => center (a (i+1)+c)) n ∧
      delta L (fun i => center (a (i+1)+c)) n ≤ 5/4) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L (fun i => center (a (i+1)+c)) n ∧
      delta L (fun i => center (a (i+1)+c)) n ≤ 1+ε

def EnclosedPisot (a : ℕ → ℕ) (digit : ℕ) : Prop := ∃ L : ℝ,
    2 < L ∧ RawLimit a L ∧ (digit:ℝ)/((2^175)^4) ≤ L ∧ L ≤ ((digit:ℝ)+1)/((2^175)^4) ∧
    IsIntegral ℤ (L:ℂ) ∧ ∀ z : ℂ, IsConjRoot ℚ (L:ℂ) z → z ≠ (L:ℂ) → ‖z‖ < 1

private theorem only_pisot {a : ℕ → ℕ} {c digit : ℕ} (hr : Eventual a) (hg : Growth a c)
    (hc : ForwardCurvature a c)
    (hi : ∃ L : ℝ, RawLimit a L ∧ (digit:ℝ)/((2^175)^4) ≤ L ∧ L ≤ ((digit:ℝ)+1)/((2^175)^4))
    (hno : ∀ L : ℝ, RawLimit a L → ¬ Continuation a c L) : EnclosedPisot a digit := by
  obtain ⟨L,hL,_,hlim,halg,hconj⟩ := of_growth hr hg
  obtain ⟨L',hlim',h27,hD,hE⟩ := hc
  obtain ⟨T,ht,hlo,hhi⟩ := hi
  have heq := tendsto_nhds_unique hlim hlim'
  have heq' := tendsto_nhds_unique hlim ht
  subst L'
  subst T
  refine ⟨L,hL,hlim,hlo,hhi,halg,?_⟩
  rcases hconj with hstrict | ⟨_,hinv,hpair⟩
  · exact hstrict
  · obtain ⟨N,t,b,d,U,f,hu,ha,hex⟩ := two_sided_source hr hg hlim hinv hpair
    exact (hno L hlim (continuation_of_expansion h27 _ (fun _ => rfl) hD hE
      t b d U f hu ha hex)).elim

theorem selected_pisot (h : Eventual OMA.ShiftSix.a) : EnclosedPisot OMA.ShiftSix.a digitSix :=
  only_pisot h registered_six.source_growth CurveSix.curvature interval_six BackSix.obstruction

end HarmonicSpectral
end

-- Disk
section
namespace HarmonicSchur
open Polynomial Metric
open scoped ComplexConjugate

noncomputable def ev (p : ℝ[X]) (z : ℂ) : ℂ := aeval z p

theorem reverse_nonzero {q : ℝ[X]} (hm : q.Monic)
    (hroots : ∀ w : ℂ, ev q w = 0 → ‖w‖ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ev q.reverse z ≠ 0 := by
  by_cases h0 : z=0
  · subst z
    simp [ev, aeval_def,eval₂_at_zero,coeff_zero_reverse,hm.leadingCoeff]
  · let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero h0)
    intro h
    have ht : ev q z⁻¹ = 0 :=
      (eval₂_reverse_eq_zero_iff (algebraMap ℝ ℂ) z⁻¹ q).mp (by simpa [ev,aeval_def,invOf_eq_inv] using h)
    have hu := hroots _ ht
    rw [norm_inv,inv_lt_one₀ (norm_pos_iff.mpr h0)] at hu
    linarith

theorem boundary_norm (q : ℝ[X]) {z : ℂ} (hz : ‖z‖=1) :
    ‖ev q.reverse z‖ = ‖ev q z‖ := by
  have h0 : z ≠ 0 := by intro hh; simp [hh] at hz
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero h0)
  have h := congrArg norm (eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z⁻¹ q)
  have hc : conj z = z⁻¹ := by
    have hi : Complex.normSq z = 1 := by rw [← Complex.sq_norm,hz]; norm_num
    simp [Complex.inv_def,hi]
  have hn : ‖ev q z⁻¹‖ = ‖ev q z‖ := by rw [← hc]; simp [ev,aeval_conj]
  have he : ‖ev q.reverse z‖ = ‖ev q z⁻¹‖ := by
    simpa [ev,aeval_def,invOf_eq_inv,norm_mul,norm_pow,hz] using h
  exact he.trans hn

noncomputable def disk (q : ℝ[X]) (z : ℂ) : ℂ := -(ev q z / ev q.reverse z)

theorem disk_bounds {q : ℝ[X]} (hm : q.Monic)
    (hroots : ∀ w : ℂ, ev q w = 0 → ‖w‖ < 1) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → AnalyticAt ℂ (disk q) z) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖disk q z‖ ≤ 1 := by
  have ha (z : ℂ) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (disk q) z := by
    exact ((analyticAt_id.aeval_polynomial q).div (analyticAt_id.aeval_polynomial q.reverse)
      (reverse_nonzero hm hroots hz)).neg
  refine ⟨ha,fun z hz => ?_⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) 1) isBounded_ball
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (ha w (by simpa [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right] using hw)).differentiableAt.differentiableWithinAt
  · intro w hw
    have hn : ‖w‖=1 := by simpa [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] using hw
    simp only [disk,norm_neg,norm_div,boundary_norm q hn]
    exact div_self_le_one _
  · simpa [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right] using hz

end HarmonicSchur
end

-- PisotFactor
section
namespace HarmonicSchur
open Polynomial

theorem minpoly_factor {L : ℝ} (hi : IsIntegral ℤ (L:ℂ))
    (small : ∀ w : ℂ, IsConjRoot ℚ (L:ℂ) w → w ≠ (L:ℂ) → ‖w‖ < 1) :
    ∃ p : ℤ[X], ∃ q : ℝ[X], p.Monic ∧ q.Monic ∧
      p.map (algebraMap ℤ ℝ) = q*(X-C L) ∧
      (∀ w : ℂ, ev q w = 0 → ‖w‖ < 1) ∧ p = minpoly ℤ L := by
  have hir : IsIntegral ℤ L :=
    (isIntegral_algebraMap_iff (R:=ℤ) (Complex.ofReal_injective : Function.Injective (algebraMap ℝ ℂ))).mp hi
  have hqr : IsIntegral ℚ L := hir.tower_top
  have hqc : IsIntegral ℚ (L:ℂ) := hi.tower_top
  let q := minpolyDiv ℚ L
  have fac := minpolyDiv_spec ℚ L
  have heq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hir
  have hpq : (minpoly ℤ L).map (algebraMap ℤ ℝ) = q*(X-C L) := by
    rw [fac,heq,Polynomial.map_map]
    congr 1
  refine ⟨minpoly ℤ L,q,minpoly.monic hir,minpolyDiv_monic hqr,hpq,?_,rfl⟩
  intro w hw
  have hz : aeval w (minpoly ℚ L) = 0 := by
    rw [← aeval_map_algebraMap ℝ, ← fac, map_mul]
    exact mul_eq_zero_of_left hw _
  have hcx : minpoly ℚ (L:ℂ) = minpoly ℚ L := minpoly.algebraMap_eq Complex.ofReal_injective L
  apply small _ (isConjRoot_of_aeval_eq_zero hqc (hcx ▸ hz))
  rintro rfl
  have d := (PerfectField.separable_of_irreducible (minpoly.irreducible hqr)).aeval_derivative_ne_zero
    (minpoly.aeval ℚ L)
  have hqL : q.eval L = 0 := by
    have hx := hw
    rw [ev,aeval_def,show (L:ℂ)=(algebraMap ℝ ℂ L) from rfl,eval₂_hom] at hx
    exact Complex.ofReal_eq_zero.mp hx
  exact d (eval_minpolyDiv_self.symm.trans hqL)

theorem reverse_map_int (p : ℤ[X]) :
    (p.map (algebraMap ℤ ℝ)).reverse = p.reverse.map (algebraMap ℤ ℝ) := by
  ext i
  simp only [coeff_reverse,coeff_map,natDegree_map_eq_of_injective (f:=algebraMap ℤ ℝ) Int.cast_injective]

theorem reverse_linear (L : ℝ) : (X-C L).reverse = 1-C L*X := by
  rw [sub_eq_add_neg,← C_neg,reverse_add_C]
  have hX : (X:ℝ[X]).reverse = 1 := by
    calc X.reverse = (1:ℝ[X]).reverse := by simpa using (reverse_mul_X (1:ℝ[X]))
         _ = 1 := reverse_C (1:ℝ)
  simp [sub_eq_add_neg,hX]

/-- A polynomial identity at every complex argument, including the removable
pole, avoids applying division rules at a zero of the original denominator. -/
theorem disk_identity {p : ℤ[X]} {q : ℝ[X]} {L : ℝ} (fac : p.map (algebraMap ℤ ℝ)=q*(X-C L))
    (z : ℂ) (hn : ev q.reverse z ≠ 0) :
    (L-z) * aeval z p.reverse * disk q z = (1-(L:ℂ)*z)*aeval z p := by
  have pval : aeval z p = ev q z*(z-L) := by
    rw [← aeval_map_algebraMap ℝ,fac]
    simp [ev]
  have rval : aeval z p.reverse = ev q.reverse z*(1-L*z) := by
    rw [← aeval_map_algebraMap ℝ,← reverse_map_int,fac,reverse_mul_of_domain,reverse_linear]
    simp [ev]
  rw [pval,rval,disk]
  field_simp
  ring

end HarmonicSchur
end

-- Taylor
section
namespace HarmonicSchur
open Polynomial
open scoped Topology

noncomputable def jet (f : ℂ → ℂ) : PowerSeries ℂ :=
  .mk fun n => (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0

theorem jet_congr {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) : jet f = jet g := by
  ext n
  simp [jet,h.iteratedDeriv_eq n]

theorem jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun z => f z * g z) = jet f * jet g := by
  ext n
  simp only [jet,PowerSeries.coeff_mk,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.succ_eq_add_one]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

theorem jet_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun z => f z + g z) = jet f + jet g := by
  ext n
  simp [jet,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,mul_add]

theorem jet_const (c : ℂ) : jet (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases h : n=0 <;> simp [jet,h,iteratedDeriv_const,PowerSeries.coeff_C]

theorem jet_id : jet (fun z => z) = PowerSeries.X := by
  ext n
  by_cases h : n=1 <;> simp [jet,h,iteratedDeriv_fun_id_zero,PowerSeries.coeff_X]

theorem jet_eval (p : ℂ[X]) : jet (fun z => p.eval z) = (p : PowerSeries ℂ) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using jet_const a
  | add p q hp hq =>
    simp only [eval_add,Polynomial.coe_add]
    rw [jet_add, hp, hq] <;> exact analyticAt_id.aeval_polynomial _
  | monomial n a h =>
    simp only [pow_succ,← mul_assoc,eval_mul,eval_X]
    have h' := h
    simp only [eval_mul] at h'
    rw [jet_mul,jet_id,h'] <;> first | exact analyticAt_id | exact analyticAt_id.aeval_polynomial _ | simp
    exact analyticAt_const.mul (analyticAt_id.pow n)

end HarmonicSchur
end

-- IntegralJet
section
namespace HarmonicSchur
open Polynomial Filter
open scoped Topology

noncomputable def raw (p : ℤ[X]) (z : ℂ) : ℂ := aeval z p / aeval z p.reverse
noncomputable def integerSeries (p : ℤ[X]) : PowerSeries ℤ :=
  (p:PowerSeries ℤ)*PowerSeries.invOfUnit (p.reverse:PowerSeries ℤ) 1

private theorem constant_one {p : ℤ[X]} (hp : p.Monic) :
    PowerSeries.constantCoeff (p.reverse:PowerSeries ℤ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,coeff_zero_reverse,hp.leadingCoeff]

theorem integerSeries_mul {p : ℤ[X]} (hp : p.Monic) :
    integerSeries p*(p.reverse:PowerSeries ℤ) = p := by
  rw [integerSeries,mul_assoc,PowerSeries.invOfUnit_mul _ _ (constant_one hp),mul_one]

theorem mod_zero {p : ℤ[X]} (hp : p.Monic) : aeval (0:ℂ) p.reverse = 1 := by
  simp [aeval_def,eval₂_at_zero,coeff_zero_reverse,hp.leadingCoeff]

private theorem analytic_poly (p : ℤ[X]) : AnalyticAt ℂ (fun z : ℂ => aeval z p) 0 :=
  analyticAt_id.aeval_polynomial p

theorem jet_int_poly (p : ℤ[X]) : jet (fun z : ℂ => aeval z p) =
    PowerSeries.map (Int.castRingHom ℂ) (p:PowerSeries ℤ) := by
  simpa [eval_map,aeval_def,Polynomial.polynomial_map_coe] using jet_eval (p.map (Int.castRingHom ℂ))

theorem raw_analytic {p : ℤ[X]} (hp : p.Monic) : AnalyticAt ℂ (raw p) 0 :=
  (analytic_poly p).div (analytic_poly p.reverse) (by rw [mod_zero hp]; exact one_ne_zero)

theorem integer_jet {p : ℤ[X]} (hp : p.Monic) :
    jet (raw p) = PowerSeries.map (Int.castRingHom ℂ) (integerSeries p) := by
  let B : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) (p.reverse:PowerSeries ℤ)
  have hv : aeval (0:ℂ) p.reverse ≠ 0 := by rw [mod_zero hp]; exact one_ne_zero
  have hprev := (analytic_poly p.reverse).continuousAt.eventually_ne hv
  have he : (fun z : ℂ => raw p z * aeval z p.reverse) =ᶠ[𝓝 0] (fun z => aeval z p) := by
    filter_upwards [hprev] with z hz
    exact div_mul_cancel₀ _ hz
  have h1 := jet_congr he
  rw [jet_mul (raw_analytic hp) (analytic_poly _),jet_int_poly,jet_int_poly] at h1
  have h2 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (integerSeries_mul hp)
  rw [map_mul] at h2
  have hB : B ≠ 0 := by
    intro hz
    have h := congrArg (PowerSeries.coeff 0) hz
    simp [B,coeff_zero_reverse,hp.leadingCoeff] at h
  exact mul_right_cancel₀ hB (h1.trans h2.symm)

theorem reflected_jet {p : ℤ[X]} {q : ℝ[X]} {L : ℝ} (hp : p.Monic) (hq : q.Monic)
    (hroots : ∀ w : ℂ, ev q w = 0 → ‖w‖ < 1)
    (fac : p.map (algebraMap ℤ ℝ)=q*(X-C L)) :
    ((PowerSeries.C (L:ℂ))-PowerSeries.X) * jet (disk q) =
      (1-PowerSeries.C (L:ℂ)*PowerSeries.X) * PowerSeries.map (Int.castRingHom ℂ) (integerSeries p) := by
  let A : ℂ[X] := C (L:ℂ)-X
  let B : ℂ[X] := 1-C (L:ℂ)*X
  have hden := (analytic_poly p.reverse).continuousAt.eventually_ne
    (show aeval (0:ℂ) p.reverse ≠ 0 by rw [mod_zero hp]; exact one_ne_zero)
  have he : (fun z : ℂ => A.eval z*disk q z) =ᶠ[𝓝 0] (fun z => B.eval z*raw p z) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos,hden] with z hz h0
    have hn := reverse_nonzero hq hroots (show ‖z‖ ≤ 1 from le_of_lt (by simpa using hz))
    have hc := disk_identity fac z hn
    simp only [A,B,raw,eval_sub,eval_C,eval_X,eval_mul,eval_one]
    field_simp
    linear_combination hc
  have h := jet_congr he
  have ha (P : ℂ[X]) : AnalyticAt ℂ (fun z => P.eval z) 0 := analyticAt_id.aeval_polynomial P
  rw [jet_mul (ha A) ((disk_bounds hq hroots).1 0 (by simp)),
      jet_mul (ha B) (raw_analytic hp),
      jet_eval,jet_eval,integer_jet hp] at h
  simpa [A,B] using h

end HarmonicSchur
end

-- Nonreciprocal
section
namespace HarmonicSchur
open Polynomial

/-- In this numerical window a monic integer Pisot polynomial cannot have its
root set closed under reciprocals: reciprocal pairs would give a quadratic
with an integer trace strictly between three and four. -/
theorem no_reciprocal {p : ℤ[X]} {L : ℝ} (lo : 27/10 ≤ L) (hi : L < 3)
    (hp : p.Monic) (hsep : (p.map (Int.castRingHom ℂ)).Separable)
    (hl : aeval (L:ℂ) p = 0) (hn : p.coeff 0 ≠ 0)
    (small : ∀ z : ℂ, aeval z p = 0 → z ≠ (L:ℂ) → ‖z‖ < 1) :
    ¬ (∀ z : ℂ, aeval z p = 0 → aeval z⁻¹ p = 0) := by
  classical
  intro hinv
  let M := p.map (Int.castRingHom ℂ)
  let T := M.roots.toFinset
  have hm : M.Monic := hp.map _
  have hL : 1 < L := by linarith
  have h0 : L ≠ 0 := by linarith
  have hne : (L:ℂ) ≠ (L:ℂ)⁻¹ := by
    intro h
    have h' : L=L⁻¹ := by exact_mod_cast h
    have hb := (inv_lt_one₀ (by linarith : 0<L)).mpr hL
    linarith
  have mem (z : ℂ) : z ∈ T ↔ aeval z p = 0 := by simp [T,M,mem_roots hm.ne_zero,IsRoot,eval_map,aeval_def]
  have hT : T = {(L:ℂ),(L:ℂ)⁻¹} := by
    ext z
    simp only [mem,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hz
      by_cases he : z=(L:ℂ)
      · exact Or.inl he
      apply Or.inr
      by_contra hh
      have hz0 : z ≠ 0 := by rintro rfl; apply hn; simpa [aeval_def,eval₂_at_zero] using hz
      have hzsmall := small z hz he
      have hzbig := small z⁻¹ (hinv _ hz) (by intro hh'; apply hh; rw [← hh',inv_inv])
      rw [norm_inv,inv_lt_one₀ (norm_pos_iff.mpr hz0)] at hzbig
      linarith
    · rintro (rfl|rfl)
      · exact hl
      · exact hinv _ hl
  have hprod : M = (X-C (L:ℂ))*(X-C (L:ℂ)⁻¹) := by
    have h := (IsAlgClosed.splits M).eq_prod_roots_of_monic hm
    have hh : M = ∏ z ∈ T, (X-C z) := by
      simpa [T,Finset.prod_eq_multiset_prod,Multiset.dedup_eq_self.mpr (show M.roots.Nodup from nodup_roots hsep)] using h
    simpa [hT,hne] using hh
  have oneCoeff := congrArg (fun r : ℂ[X] => r.coeff 1) hprod
  have hco : ((p.coeff 1:ℤ):ℂ) = -((L:ℂ)+(L:ℂ)⁻¹) := by
    have h1 : ((p.coeff 1:ℤ):ℂ) = -(L:ℂ) - (L:ℂ)⁻¹ := by
      simpa [M,sub_mul,mul_sub,coeff_X,add_comm,add_left_comm,add_assoc] using oneCoeff
    rw [h1]; ring
  have htrace : ((-(p.coeff 1):ℤ):ℝ) = L+L⁻¹ := by
    have h' : ((p.coeff 1:ℤ):ℝ) = -(L+L⁻¹) := by exact_mod_cast hco
    push_cast
    linarith
  have hin : 1/3 < L⁻¹ := by rw [one_div]; exact inv_lt_inv₀ (by norm_num) (by linarith) |>.2 hi
  have hlarge : ((3:ℤ):ℝ) < (-(p.coeff 1):ℤ) := by rw [htrace]; linarith
  have hless : ((-(p.coeff 1):ℤ):ℝ) < (4:ℤ) := by
    rw [htrace]
    have h1 := (inv_lt_one₀ (by linarith : 0<L)).mpr hL
    linarith
  have ha : (3:ℤ) < -(p.coeff 1) := by exact_mod_cast hlarge
  have hb : -(p.coeff 1)<4 := by exact_mod_cast hless
  omega

end HarmonicSchur
end

-- SchurSeed
section
namespace HarmonicSchur
open Polynomial

/-- Integer Taylor coefficients before cancellation and the actual bounded
analytic jet after cancellation in the Dufresnoy–Pisot–Boyd test. -/
def Seed (L : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ∃ U : PowerSeries ℤ,
    (∀ z : ℂ, ‖z‖ ≤ 1 → AnalyticAt ℂ F z ∧ ‖F z‖ ≤ 1) ∧
    (PowerSeries.coeff 0 U = 1 ∨ PowerSeries.coeff 0 U = 2) ∧ U ≠ 1 ∧
    (PowerSeries.C (L:ℂ)-PowerSeries.X)*jet F =
      (1-PowerSeries.C (L:ℂ)*PowerSeries.X)*PowerSeries.map (Int.castRingHom ℂ) U

theorem of_pisot {L : ℝ} (lo : 27/10 ≤ L) (hi : L < 3) (hint : IsIntegral ℤ (L:ℂ))
    (small : ∀ w : ℂ, IsConjRoot ℚ (L:ℂ) w → w ≠ (L:ℂ) → ‖w‖ < 1) : Seed L := by
  classical
  obtain ⟨p,q,hp,hq,fac,hr,ep⟩ := minpoly_factor hint small
  have hir : IsIntegral ℤ L :=
    (isIntegral_algebraMap_iff (R:=ℤ) (Complex.ofReal_injective : Function.Injective (algebraMap ℝ ℂ))).mp hint
  have hqc : IsIntegral ℚ (L:ℂ) := hint.tower_top
  have mpoly : p.map (Int.castRingHom ℂ) = (minpoly ℚ (L:ℂ)).map (algebraMap ℚ ℂ) := by
    have h : minpoly ℤ (L:ℂ)=minpoly ℤ L := minpoly.algebraMap_eq Complex.ofReal_injective L
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,Polynomial.map_map,h,ep]
    congr 1
  have hse : (p.map (Int.castRingHom ℂ)).Separable := by
    rw [mpoly]
    exact (PerfectField.separable_of_irreducible (minpoly.irreducible hqc)).map
  have ha (z : ℂ) : aeval z p = aeval z (minpoly ℚ (L:ℂ)) := by
    simpa [aeval_def,eval_map] using congrArg (eval z) mpoly
  have h0 : p.coeff 0 ≠ 0 := by
    intro he
    have hh := (ha 0).symm
    have hz : (minpoly ℚ (L:ℂ)).coeff 0 = 0 := by
      simpa [aeval_def,eval₂_at_zero,he] using hh
    exact minpoly.coeff_zero_ne_zero hqc (Complex.ofReal_ne_zero.mpr (by linarith)) hz
  have hnr := no_reciprocal lo hi hp hse ((ha _).trans (minpoly.aeval _ _)) h0
    (fun z hz => small z (isConjRoot_of_aeval_eq_zero hqc ((ha _).symm.trans hz)))
  let sign : ℤ := if 0 < p.coeff 0 then 1 else -1
  have hsign : sign=1 ∨ sign= -1 := by dsimp [sign]; split <;> simp
  let U := PowerSeries.C sign * integerSeries p
  let F (z : ℂ) := (sign:ℂ)*disk q z
  have hd := disk_bounds hq hr
  have hF (z : ℂ) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ F z ∧ ‖F z‖ ≤ 1 := by
    refine ⟨analyticAt_const.mul (hd.1 z hz),?_⟩
    rcases hsign with h|h <;> simpa [F,h] using hd.2 z hz
  have hU : U*(p.reverse:PowerSeries ℤ) = PowerSeries.C sign*(p:PowerSeries ℤ) := by
    dsimp only [U]
    rw [mul_assoc,integerSeries_mul hp]
  have hu0 : PowerSeries.coeff 0 U = sign * p.coeff 0 := by
    have he := congrArg PowerSeries.constantCoeff hU
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_zero_reverse,hp.leadingCoeff] using he
  have hpos : 0 < PowerSeries.coeff 0 U := by
    rw [hu0]
    dsimp [sign]
    split <;> omega
  have hR : (PowerSeries.C (L:ℂ)-PowerSeries.X)*jet F =
      (1-PowerSeries.C (L:ℂ)*PowerSeries.X)*PowerSeries.map (Int.castRingHom ℂ) U := by
    dsimp only [F,U]
    rw [jet_mul analyticAt_const ((hd.1 0) (by simp)),jet_const,map_mul,PowerSeries.map_C]
    rw [← mul_assoc, mul_comm (_ - _) (PowerSeries.C _),mul_assoc,reflected_jet hp hq hr fac]
    simp only [Int.coe_castRingHom]
    ring
  have hh : (L:ℂ)*F 0 = ((PowerSeries.coeff 0 U:ℤ):ℂ) := by
    have h := congrArg (PowerSeries.coeff 0) hR
    have hmap : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℂ) U) = ((PowerSeries.coeff 0 U:ℤ):ℂ) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map]
      rfl
    exact (show (L:ℂ)*F 0 = PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℂ) U) by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply,jet] using h).trans hmap
  have hbd := congrArg norm hh
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<L),Complex.norm_intCast,abs_of_pos (by exact_mod_cast hpos)] at hbd
  have hlt : ((PowerSeries.coeff 0 U:ℤ):ℝ) < 3 := by
    have h := (hF 0 (by simp)).2
    calc _ = L*‖F 0‖ := hbd.symm
         _ ≤ L*1 := mul_le_mul_of_nonneg_left h (by linarith)
         _ < 3 := by linarith
  have hlt' : PowerSeries.coeff 0 U < 3 := by exact_mod_cast hlt
  refine ⟨F,U,hF,by omega,?_,hR⟩
  intro he
  rw [he,one_mul] at hU
  have hpol : p.reverse = C sign*p := by
    apply Polynomial.coe_injective ℤ
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    exact hU
  apply hnr
  intro z hz
  by_cases hne : z=0
  · simpa [hne] using hz
  · let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hne)
    apply (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z⁻¹ p).mp
    have heval : aeval z p.reverse = 0 := by rw [hpol,map_mul,hz,mul_zero]
    simpa [aeval_def,invOf_eq_inv] using heval

end HarmonicSchur
end

-- RegisteredSeed
section
namespace HarmonicSchur
open HarmonicBlocks HarmonicSpectral

def SourceSeed (a : ℕ → ℕ) (D : ℕ) : Prop :=
  ∃ L : ℝ, RawLimit a L ∧ (D:ℝ)/((2^175)^4) ≤ L ∧ L ≤ ((D:ℝ)+1)/((2^175)^4) ∧ Seed L

private theorem bridge {a D} (h : EnclosedPisot a D)
    (lo : 27/10 ≤ (D:ℝ)/((2^175)^4)) (hi : ((D:ℝ)+1)/((2^175)^4) < 3) : SourceSeed a D := by
  obtain ⟨L,_,lim,hl,hh,hi',sm⟩ := h
  exact ⟨L,lim,hl,hh,of_pisot (lo.trans hl) (hh.trans_lt hi) hi' sm⟩

theorem selected_seed (h : Eventual OMA.ShiftSix.a) : SourceSeed OMA.ShiftSix.a digitSix :=
  bridge (selected_pisot h) (by norm_num [digitSix]) (by norm_num [digitSix])

end HarmonicSchur
end

-- SchurStep
section
namespace HarmonicSchur
open Metric Set Filter PowerSeries
noncomputable section

def Disc (F:ℂ→ℂ) : Prop := ∀ z:ℂ, ‖z‖<1 → AnalyticAt ℂ F z ∧ ‖F z‖≤1

theorem terminal {F:ℂ→ℂ} (h:Disc F) (he:‖F 0‖=1) : jet F=C (F 0) := by
  have hd:DifferentiableOn ℂ F (ball 0 1):=fun z hz=>(h z (by simpa using hz)).1.differentiableAt.differentiableWithinAt
  have e:=Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hd
    (by simp : (0:ℂ)∈ball 0 1) (isMaxOn_iff.mpr (fun x hx=>by simpa [Function.comp_def,he] using (h x (by simpa using hx)).2))
  rw [←jet_const]
  apply jet_congr
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
  exact e hz

private theorem mobius {g:ℝ} (hg:|g|<1) {w:ℂ} (hw:‖w‖≤1) :
    (1-(g:ℂ)*w) ≠ 0 ∧ ‖(w-g)/(1-(g:ℂ)*w)‖≤1 := by
  have m:‖(g:ℂ)*w‖<1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg g) hw).trans_lt hg
  have ne:(1-(g:ℂ)*w)≠0:=sub_ne_zero.mpr (by intro eqn; rw [←eqn] at m; simp at m)
  refine ⟨ne,?_⟩
  rw [norm_div,div_le_one (norm_pos_iff.mpr ne)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h1:0 ≤ 1-g^2:=by nlinarith [sq_abs g,mul_self_le_mul_self (abs_nonneg g) hg.le]
  have h2:0 ≤ 1-(w.re*w.re+w.im*w.im):=by
    have hh:=mul_self_le_mul_self (norm_nonneg w) hw
    rwa [←sq,Complex.sq_norm,Complex.normSq_apply,one_mul,←sub_nonneg] at hh
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.one_re,Complex.one_im,zero_mul,sub_zero,add_zero]
  nlinarith [mul_nonneg h1 h2]

theorem schur_step {F:ℂ→ℂ} (h:Disc F) {g:ℝ} (val:F 0=g) (hg:|g|<1) :
    ∃ G:ℂ→ℂ, Disc G ∧ (1+C (g:ℂ)*X*jet G)*jet F=C (g:ℂ)+X*jet G := by
  let m (z:ℂ):=(F z-g)/(1-(g:ℂ)*F z)
  have mz:m 0=0:=by simp [m,val]
  have mb (z) (hz:‖z‖<1):‖m z‖≤1:=(mobius hg (h z hz).2).2
  have md:DifferentiableOn ℂ m (ball 0 1):=by
    intro z hz
    have hh:=h z (by simpa using hz)
    have den:AnalyticAt ℂ (fun y=>1-(g:ℂ)*F y) z:=analyticAt_const.sub (analyticAt_const.mul hh.1)
    exact ((hh.1.sub analyticAt_const).div den (mobius hg hh.2).1).differentiableAt.differentiableWithinAt
  let G:=dslope m 0
  have gd:DifferentiableOn ℂ G (ball 0 1):=(Complex.differentiableOn_dslope (ball_mem_nhds 0 (by norm_num))).mpr md
  have hh:Disc G:=by
    intro z hz
    have hz':z∈ball 0 1:=by simpa using hz
    refine ⟨gd.analyticAt (isOpen_ball.mem_nhds hz'),?_⟩
    have bound:=Complex.norm_dslope_le_div_of_mapsTo_ball md (R₂:=1)
      (fun x hx=>by simpa [mz] using mb x (by simpa using hx)) hz'
    simpa using bound
  refine ⟨G,hh,?_⟩
  have A:AnalyticAt ℂ G 0:=(hh 0 (by simp)).1
  have B:AnalyticAt ℂ F 0:=(h 0 (by simp)).1
  have eqn: (fun z:ℂ=>(1+(g:ℂ)*z*G z)*F z) =ᶠ[nhds 0] (fun z=> (g:ℂ)+z*G z):=by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
    have ne:1-(g:ℂ)*F z≠0:=(mobius hg (h z (by simpa using hz)).2).1
    have v:=sub_smul_dslope m (0:ℂ) z
    change (z-0)*G z=m z-m 0 at v
    rw [mz,sub_zero,sub_zero] at v
    have cross: (z*G z)*(1-(g:ℂ)*F z)=F z-g := (eq_div_iff ne).mp v
    linear_combination -cross
  have J:=jet_congr eqn
  have ca:AnalyticAt ℂ (fun z:ℂ=>(g:ℂ)*z) 0:=analyticAt_const.mul analyticAt_id
  have cb:AnalyticAt ℂ (fun z:ℂ=>(g:ℂ)*z*G z) 0:=ca.mul A
  have cd:AnalyticAt ℂ (fun z:ℂ=>1+(g:ℂ)*z*G z) 0:=analyticAt_const.add cb
  have ce:AnalyticAt ℂ (fun z:ℂ=>z*G z) 0:=analyticAt_id.mul A
  rw [jet_mul cd B, jet_add (f:=fun _:ℂ=>(1:ℂ)) analyticAt_const cb, jet_mul ca A,
      jet_mul (f:=fun _:ℂ=>(g:ℂ)) (g:=fun z:ℂ=>z) analyticAt_const analyticAt_id,
      jet_add (f:=fun _:ℂ=>(g:ℂ)) analyticAt_const ce, jet_mul (f:=fun z:ℂ=>z) analyticAt_id A] at J
  simp only [jet_const,jet_id,map_one] at J
  exact J
end
end HarmonicSchur
end

-- Dyad
section
namespace SchurCheck

structure Box where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

/-- Numerators are divided by one common positive scale. -/
def Covers (s : ℤ) (a : Box) (x : ℝ) : Prop :=
  (a.lo:ℝ) ≤ x*s ∧ x*s ≤ (a.hi:ℝ)

def ceilDiv (p q : ℤ) := -((-p)/q)

private theorem floor_le (p q : ℤ) (hq : 0 < q) : ((p/q : ℤ):ℝ) ≤ (p:ℝ)/q :=
  (le_div_iff₀ (by exact_mod_cast hq)).mpr (by exact_mod_cast Int.ediv_mul_le p hq.ne')

private theorem le_ceil (p q : ℤ) (hq : 0 < q) : (p:ℝ)/q ≤ (ceilDiv p q:ℝ) := by
  have h := floor_le (-p) q hq
  dsimp [ceilDiv]; push_cast at h ⊢; rw [neg_div] at h; linarith

def exactInt (s k : ℤ) : Box := ⟨k*s,k*s⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def timesInt (a : Box) (k : ℤ) : Box := ⟨min (k*a.lo) (k*a.hi),max (k*a.lo) (k*a.hi)⟩
def mul (s : ℤ) (a b : Box) : Box :=
  let ac := a.lo*b.lo
  let ad := a.lo*b.hi
  let bc := a.hi*b.lo
  let bd := a.hi*b.hi
  ⟨min (min ac ad) (min bc bd)/s,ceilDiv (max (max ac ad) (max bc bd)) s⟩
def positiveInv (s : ℤ) (a : Box) : Box := ⟨s^2/a.hi,ceilDiv (s^2) a.lo⟩

private theorem corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  simp only [min_le_iff,le_max_iff]
  constructor
  · rcases le_total 0 x with hp | hn
    · have hh := mul_le_mul_of_nonneg_left hy.1 hp
      rcases le_total 0 c with hc | hc
      · exact Or.inl (Or.inl ((mul_le_mul_of_nonneg_right hx.1 hc).trans hh))
      · exact Or.inr (Or.inl ((mul_le_mul_of_nonpos_right hx.2 hc).trans hh))
    · have hh := mul_le_mul_of_nonpos_left hy.2 hn
      rcases le_total 0 d with hd | hd
      · exact Or.inl (Or.inr ((mul_le_mul_of_nonneg_right hx.1 hd).trans hh))
      · exact Or.inr (Or.inr ((mul_le_mul_of_nonpos_right hx.2 hd).trans hh))
  · rcases le_total 0 x with hp | hn
    · have hh := mul_le_mul_of_nonneg_left hy.2 hp
      rcases le_total 0 d with hd | hd
      · exact Or.inr (Or.inr (hh.trans (mul_le_mul_of_nonneg_right hx.2 hd)))
      · exact Or.inl (Or.inr (hh.trans (mul_le_mul_of_nonpos_right hx.1 hd)))
    · have hh := mul_le_mul_of_nonpos_left hy.1 hn
      rcases le_total 0 c with hc | hc
      · exact Or.inr (Or.inl (hh.trans (mul_le_mul_of_nonneg_right hx.2 hc)))
      · exact Or.inl (Or.inl (hh.trans (mul_le_mul_of_nonpos_right hx.1 hc)))

namespace Covers
theorem integer (s k : ℤ) : Covers s (exactInt s k) k := by simp [Covers,exactInt]
theorem plus {s a b x y} (ha : Covers s a x) (hb : Covers s b y) :
    Covers s (add a b) (x+y) := by
  simp only [Covers,add,Int.cast_add,add_mul] at *
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩
theorem minus {s a b x y} (ha : Covers s a x) (hb : Covers s b y) :
    Covers s (sub a b) (x-y) := by
  simp only [Covers,sub,Int.cast_sub,sub_mul] at *
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

theorem scaled {s a x} (ha : Covers s a x) (k : ℤ) : Covers s (timesInt a k) (k*x) := by
  simp only [Covers,timesInt,Int.cast_min,Int.cast_max,Int.cast_mul,mul_assoc] at *
  rcases le_total (0:ℝ) (k:ℝ) with hk | hk
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha.1 hk),
      (mul_le_mul_of_nonneg_left ha.2 hk).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left ha.2 hk),
      (mul_le_mul_of_nonpos_left ha.1 hk).trans (le_max_left _ _)⟩

theorem times {s a b x y} (hs : 0 < s) (ha : Covers s a x) (hb : Covers s b y) :
    Covers s (mul s a b) (x*y) := by
  have hh := corners ha hb
  let low := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let high := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have h0 : (0:ℝ) < s := by exact_mod_cast hs
  have hl : (low:ℝ) ≤ (x*y*s)*s := by
    dsimp [low]; push_cast
    convert hh.1 using 1; ring
  have hu : (x*y*s)*s ≤ (high:ℝ) := by
    dsimp [high]; push_cast
    convert hh.2 using 1; ring
  exact ⟨(floor_le low s hs).trans ((div_le_iff₀ h0).mpr hl),
         ((le_div_iff₀ h0).mpr hu).trans (le_ceil high s hs)⟩

theorem inv {s a x} (hs : 0 < s) (ha : Covers s a x) (hp : 0 < a.lo) :
    Covers s (positiveInv s a) x⁻¹ := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hl : (0:ℝ) < a.lo := by exact_mod_cast hp
  have hx : 0 < x := pos_of_mul_pos_left (hl.trans_le ha.1) hs'.le
  have hh : (0:ℝ) < a.hi := (hl.trans_le ha.1).trans_le ha.2
  constructor
  · refine (floor_le _ _ (by exact_mod_cast hh)).trans ((div_le_iff₀ hh).mpr ?_)
    push_cast
    rw [inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ hx]
    nlinarith only [mul_le_mul_of_nonneg_left ha.2 hs'.le]
  · refine ((le_div_iff₀ hl).mpr ?_).trans (le_ceil _ _ hp)
    push_cast
    rw [inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ hx]
    nlinarith only [mul_le_mul_of_nonneg_left ha.1 hs'.le]
end Covers
end SchurCheck
end

-- SchurTree
section
namespace SchurCheck

structure State where
  previous : ℤ
  coeff : List Box
  numerator : List Box
  denominator : List Box
  radius : Box
deriving Repr

def zero : Box := ⟨0,0⟩
def initial (s : ℤ) : State := ⟨0,[],[],[],exactInt s 1⟩

/-- Coefficients are newest first. The denominator starts with its constant term. -/
def middle (s : ℤ) (st : State) : Box :=
  (List.zipWith (mul s) st.denominator.tail st.coeff).foldl sub zero

def updateRow (s : ℤ) (row opposite : List Box) (g : Box) : List Box :=
  List.zipWith add (row ++ [zero]) (zero :: opposite.reverse.map (mul s g))

def advance (s : ℤ) (st : State) (v : ℤ) (value g : Box) : State :=
  let (p,q) := if st.coeff.isEmpty then ([g],[exactInt s 1])
    else (updateRow s st.numerator st.denominator g,updateRow s st.denominator st.numerator g)
  ⟨v,value::st.coeff,p,q,mul s st.radius (sub (exactInt s 1) (mul s g g))⟩

def candidates (s : ℤ) (L : Box) (st : State) (m : Box) : ℤ × ℤ :=
  let center := sub (mul s L (add (exactInt s st.previous) m)) (st.coeff.headD zero)
  let width := mul s L st.radius
  (ceilDiv (center.lo-width.hi) s,(center.hi+width.hi)/s)

def seedException (st : State) (v : ℤ) : Bool :=
  (st.coeff.isEmpty && decide (v ≤ 0)) || (st.coeff.length == 1 && st.previous == 1 && v == 0)

def child (s : ℤ) (L invL : Box) (st : State) (m : Box) (v : ℤ) : Box × Box :=
  let value := mul s (add (sub (exactInt s v) (timesInt L st.previous)) (st.coeff.headD zero)) invL
  let g := mul s (sub value m) (positiveInv s st.radius)
  (value,g)

/-- True means the search has excluded every permitted coefficient path. -/
def excluded (s : ℤ) (L invL : Box) : ℕ → State → Bool
  | 0, _ => false
  | fuel+1, st =>
    if st.radius.lo ≤ 0 then false else
    let m := middle s st
    let (lo,hi) := candidates s L st m
    let count := (hi-lo+1).toNat
    if 12 < count then false else
      (List.range count).all fun off =>
        let v := lo+off
        if seedException st v then true else
        let (value,g) := child s L invL st m v
        if g.hi < -s ∨ s < g.lo then true else
        if -s < g.lo ∧ g.hi < s then excluded s L invL fuel (advance s st v value g)
        else false

def check (digit : ℕ) (depth : ℕ) : Bool :=
  let s : ℤ := ((2^192)^4)
  let lo : ℤ := (digit:ℤ)*2^68
  let L : Box := ⟨lo,lo+2^68⟩
  decide (0 < L.lo) && excluded s L (positiveInv s L) depth (initial s)

end SchurCheck
end

-- RealPath
section
namespace SchurCheck
structure Exact where
  previous : ℤ
  coeff : List ℝ
  numerator : List ℝ
  denominator : List ℝ
  radius : ℝ

namespace Exact
noncomputable def start : Exact := ⟨0,[],[],[],1⟩
noncomputable def middle (e : Exact) : ℝ :=
  (List.zipWith (· * ·) e.denominator.tail e.coeff).foldl (· - ·) 0
noncomputable def value (L : ℝ) (e : Exact) (v : ℤ) : ℝ :=
  (v-L*e.previous+e.coeff.headD 0)/L
noncomputable def parameter (L : ℝ) (e : Exact) (v : ℤ) : ℝ := (value L e v-e.middle)/e.radius
noncomputable def updateRow (p q : List ℝ) (g : ℝ) : List ℝ :=
  List.zipWith (· + ·) (p++[0]) (0::q.reverse.map (g*·))
noncomputable def advance (e : Exact) (v : ℤ) (value g : ℝ) : Exact :=
  let (p,q) := if e.coeff.isEmpty then ([g],[1])
    else (updateRow e.numerator e.denominator g,updateRow e.denominator e.numerator g)
  ⟨v,value::e.coeff,p,q,e.radius*(1-g*g)⟩
def permitted (e : Exact) (v : ℤ) : Prop :=
  (e.coeff=[] → 0<v) ∧ (e.coeff.length=1 → e.previous=1 → v≠0)
end Exact

/-- A candidate at a boundary parameter is allowed to terminate. The numerical
checker must reject an unresolved boundary before it can certify exclusion. -/
inductive Path (L : ℝ) : ℕ → Exact → Prop where
  | nil (e) : Path L 0 e
  | cons {k e} (v : ℤ) (allowed : e.permitted v) (hp : 0 < e.radius)
      (bound : |e.parameter L v| ≤ 1)
      (next : |e.parameter L v| < 1 →
        Path L k (e.advance v (e.value L v) (e.parameter L v))) : Path L (k+1) e

end SchurCheck
end

-- SchurRows
section
namespace HarmonicSchur
open PowerSeries SchurCheck
noncomputable section
abbrev PS := PowerSeries ℂ

def row : List ℝ → PS
  | [] => 0
  | a::t => C (a:ℂ)+X*row t

@[simp] theorem row_empty : row []=0:=rfl
@[simp] theorem row_cons (a) (t):row (a::t)=C (a:ℂ)+X*row t:=rfl

theorem row_append (u v:List ℝ) : row (u++v)=row u + X^u.length*row v:=by
  induction u with
  | nil=>simp
  | cons a u ih=>simp [ih,pow_succ];ring

theorem row_scale (g:ℝ) (u:List ℝ):row (u.map (g*·))=C (g:ℂ)*row u:=by
  induction u with
  | nil=>simp
  | cons a u ih=>simp only [List.map_cons,row_cons,ih,Complex.ofReal_mul,map_mul];ring

theorem row_plus {u v:List ℝ} (e:u.length=v.length) :
    row (List.zipWith (·+·) u v)=row u+row v:=by
  induction u generalizing v with
  | nil=>cases v <;> simp_all
  | cons a u ih=>
    cases v with
    | nil=>simp at e
    | cons b v=>simp only [List.length_cons,Nat.succ.injEq] at e
                simp [ih e];ring

theorem row_next {p q:List ℝ} (e:p.length=q.length) (g:ℝ) :
    row (Exact.updateRow p q g)=row p+C (g:ℂ)*X*row q.reverse ∧
    row (Exact.updateRow p q g).reverse=X*row p.reverse+C (g:ℂ)*row q ∧
    (Exact.updateRow p q g).length=p.length+1 :=by
  have eqsize:(p++[0]).length=(0::q.reverse.map (g*·)).length:=by simp [e]
  unfold Exact.updateRow
  constructor
  · rw [row_plus eqsize,row_append]
    simp [-List.map_reverse,row_scale];ring
  constructor
  · rw [List.reverse_zipWith (by omega : (p++[0]).length=(0::q.reverse.map (g*·)).length)]
    rw [row_plus (by simpa using eqsize)]
    simp [row_append,row_scale]
  · simp [e]
end
end HarmonicSchur
end

-- SchurHistory
section
namespace HarmonicSchur
open PowerSeries SchurCheck
noncomputable section
def history (F:PS) : ℕ→List ℝ
  | 0=>[]
  | n+1=>(coeff n F).re::history F n

@[simp] theorem history_len (F:PS) (n): (history F n).length=n:=by induction n <;> simp_all [history]

theorem row_vanish {p:List ℝ} {n:ℕ} (h:p.length≤n) : coeff n (row p)=0:=by
  induction p generalizing n with
  | nil=>simp
  | cons a p ih=>
    cases n with
    | zero=>simp at h
    | succ n=>simpa [coeff_C,coeff_succ_X_mul] using ih (n:=n) (by simpa using h)

theorem coeff_dot (F:PS) (realF:∀ n,(coeff n F).im=0) (q:List ℝ) (n:ℕ) :
    coeff n (row q*F)=(((List.zipWith (·*·) q (history F (n+1))).sum:ℝ):ℂ):=by
  have emb j : coeff j F=((coeff j F).re:ℂ):=Complex.ext rfl (by simpa using realF j)
  induction q generalizing n with
  | nil=>simp
  | cons a q ih=>
    cases n with
    | zero=>
      simp only [row_cons,add_mul,mul_assoc,map_add,coeff_C_mul,coeff_zero_X_mul,add_zero,history,List.zipWith_cons_cons,List.zipWith_nil_right,List.sum_cons,List.sum_nil,Complex.ofReal_mul]
      rw [←emb 0]
    | succ n=>
      simp only [row_cons,add_mul,mul_assoc,map_add,coeff_C_mul,coeff_succ_X_mul,history,List.zipWith_cons_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_mul]
      rw [ih,emb (n+1)];rfl

private theorem sub_sum (x:ℝ) (s:List ℝ) : s.foldl (·-·) x=x-s.sum:=by
  induction s generalizing x with
  | nil=>simp
  | cons a s h=>simp [h];ring

theorem historyMiddle {e:Exact} {F:PS} {n} (hist:e.coeff=history F n)
    (realF:∀ i,(coeff i F).im=0) (hp:e.numerator.length=n)
    (h0:constantCoeff (row e.denominator)=1):
    coeff n (row e.denominator*F-row e.numerator)=coeff n F-(e.middle:ℂ):=by
  rw [map_sub,row_vanish hp.le,sub_zero]
  unfold Exact.middle
  rw [sub_sum,zero_sub,Complex.ofReal_neg,sub_neg_eq_add,hist]
  generalize eqn:e.denominator=q at *
  cases q with
  | nil=>simp at h0
  | cons a q=>
    have ha:a=1:=by simpa using congrArg Complex.re h0
    subst a
    rw [coeff_dot F realF]
    simp [history]
    exact Complex.ext rfl (by simpa using (realF n).symm)
end
end HarmonicSchur
end

-- SchurMatrix
section
namespace HarmonicSchur
open PowerSeries SchurCheck
noncomputable section

/-- The matrix entries are coefficient lists. The list reversal retains terminal zeros. -/
structure MatrixAt (n:ℕ) (p q:List ℝ) (R:ℝ) (F G:PS) : Prop where
  plen : p.length=n
  qlen : q.length=n
  denom : constantCoeff (row q)=1
  det : X*(row q.reverse*row q - row p.reverse*row p)=X^n*C (R:ℂ)
  map_eq : (row q + X*row p.reverse*G)*F=row p + X*row q.reverse*G

theorem matrix_one (g:ℝ) (F G:PS) (rel:(1+C (g:ℂ)*X*G)*F=C (g:ℂ)+X*G) :
    MatrixAt 1 [g] [1] (1*(1-g*g)) F G :=by
  refine ⟨rfl,rfl,by simp,?_,?_⟩
  · simp [map_sub,map_mul]
  · simpa [mul_comm,mul_assoc,mul_left_comm] using rel

theorem MatrixAt.next {n p q R F G} (m:MatrixAt n p q R F G) {g:ℝ} {H:PS}
    (rel:(1+C (g:ℂ)*X*H)*G=C (g:ℂ)+X*H):
    MatrixAt (n+1) (Exact.updateRow p q g) (Exact.updateRow q p g) (R*(1-g*g)) F H:=by
  have len:=m.plen.trans m.qlen.symm
  obtain ⟨ap,ar,al⟩:=row_next len g
  obtain ⟨bp,br,bl⟩:=row_next len.symm g
  refine ⟨al.trans (by rw [m.plen]),bl.trans (by rw [m.qlen]),?_,?_,?_⟩
  · rw [bp];simp [m.denom]
  · rw [ar,br,ap,bp,pow_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,map_mul,map_sub,map_mul,map_one]
    linear_combination (norm:=ring_nf) X*(1-C (g:ℂ)*C (g:ℂ))*m.det
  · rw [ar,br,ap,bp]
    linear_combination (norm:=ring_nf) (1+C (g:ℂ)*X*H)*m.map_eq - X*(row p.reverse*F-row q.reverse)*rel

theorem MatrixAt.next_coeff {n p q R F G} (m:MatrixAt n p q R F G) :
    coeff n (row q * F - row p) = (R:ℂ)*constantCoeff G :=by
  let D:=row q+X*row p.reverse*G
  have hD:constantCoeff D=1:=by simp [D,m.denom]
  let E:=invOfUnit D 1
  have hE:D*E=1:=mul_invOfUnit D 1 hD
  have hE0:constantCoeff E=1:=by
    have h:=congrArg constantCoeff hE
    simpa [hD] using h
  have h:(row q*F-row p)*D=X^n*C (R:ℂ)*G:=by
    dsimp [D]
    linear_combination (norm:=ring_nf) row q*m.map_eq + G*m.det
  have rem:row q*F-row p=X^n*(C (R:ℂ)*G*E):=by
    calc _ = ((row q*F-row p)*D)*E :=by rw [mul_assoc,hE,mul_one]
         _ = _ := by rw [h];ring
  rw [rem,coeff_X_pow_mul'];simp only [le_refl,if_true,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
  simp [hE0]
end
end HarmonicSchur
end

-- CoefficientLaw
section
namespace HarmonicSchur
open PowerSeries

theorem coeff_law_complex {L : ℝ} {F : PowerSeries ℂ} {U : PowerSeries ℤ}
    (h : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (Int.castRingHom ℂ) U) :
    (L:ℂ)*coeff 0 F = ((coeff 0 U:ℤ):ℂ) ∧
    ∀ n : ℕ, (L:ℂ)*coeff (n+1) F =
        ((coeff (n+1) U:ℤ):ℂ) - (L:ℂ)*(coeff n U:ℤ) + coeff n F := by
  have hmap : constantCoeff (map (Int.castRingHom ℂ) U) = ((coeff 0 U:ℤ):ℂ) := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map]
    rfl
  constructor
  · have hh := congrArg constantCoeff h
    simpa [coeff_zero_eq_constantCoeff_apply,hmap] using hh
  · intro n
    have hh := congrArg (coeff (n+1)) h
    have hshift (P : PowerSeries ℂ) : coeff (n+1) (X * P) = coeff n P := by
      simpa only [pow_one,mul_comm X P] using coeff_mul_X_pow P 1 n
    simp only [sub_mul,mul_assoc,one_mul,map_sub,coeff_C_mul,hshift,coeff_map,Int.coe_castRingHom] at hh
    linear_combination hh

theorem coeff_law {L : ℝ} {F : PowerSeries ℂ} {U : PowerSeries ℤ}
    (h : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (Int.castRingHom ℂ) U) :
    L*(coeff 0 F).re = (coeff 0 U:ℤ) ∧
    ∀ n : ℕ, L*(coeff (n+1) F).re = (coeff (n+1) U:ℤ) - L*(coeff n U:ℤ) + (coeff n F).re := by
  have hh := coeff_law_complex h
  constructor
  · simpa using congrArg Complex.re hh.1
  · intro n
    simpa using congrArg Complex.re (hh.2 n)

theorem coeff_real {L : ℝ} (hL : L ≠ 0) {F : PowerSeries ℂ} {U : PowerSeries ℤ}
    (h : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (Int.castRingHom ℂ) U) :
    ∀ n, (coeff n F).im = 0 := by
  have hh := coeff_law_complex h
  intro n
  induction n with
  | zero =>
    have h0 := congrArg Complex.im hh.1
    simpa [hL] using h0
  | succ n ih =>
    have h1 := congrArg Complex.im (hh.2 n)
    simpa [ih,hL] using h1

end HarmonicSchur
end

-- SeedBranch
section
namespace HarmonicSchur
open PowerSeries

private theorem product_one (f g : PowerSeries ℂ) :
    coeff 1 (f*g) = coeff 1 f*coeff 0 g + coeff 0 f*coeff 1 g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ,add_comm]

private theorem maps_one (U : PowerSeries ℤ) (h : map (Int.castRingHom ℂ) U = 1) : U = 1 := by
  apply PowerSeries.map_injective (f:=Int.castRingHom ℂ) Int.cast_injective
  simpa using h

/-- The first two integer coefficients determine the first two Schur parameters
on the exceptional branch. This lemma exposes the actual complex coefficients. -/
theorem first_branch {L : ℝ} (hL : 1 < L) {F G : PowerSeries ℂ} {U : PowerSeries ℤ}
    (u0 : coeff 0 U = 1) (u1 : coeff 1 U = 0)
    (seed : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (Int.castRingHom ℂ) U)
    (step : (1+C ((1/L:ℝ):ℂ)*X*G)*F = C ((1/L:ℝ):ℂ)+X*G) :
    coeff 0 G = -1 := by
  have lne : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h0 : (L:ℂ)*coeff 0 F = 1 := by
    have hh := congrArg (coeff 0) seed
    simp only [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,coeff_map] at hh
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply,← PowerSeries.coeff_zero_eq_constantCoeff_apply
      (map (Int.castRingHom ℂ) U),coeff_map,u0] using hh
  have h1 : (L:ℂ)*coeff 1 F-coeff 0 F = -(L:ℂ) := by
    have hh := congrArg (coeff 1) seed
    simpa [product_one,coeff_C,coeff_X,coeff_map,u0,u1,sub_eq_add_neg,add_comm] using hh
  have h2 : (coeff 0 G)*(1/L:ℂ)*coeff 0 F+coeff 1 F = coeff 0 G := by
    have hh := congrArg (coeff 1) step
    simpa [product_one,coeff_C,coeff_X,add_comm,mul_comm,mul_left_comm,mul_assoc] using hh
  have h3 : ((L:ℂ)^2 - 1)*(coeff 0 G + 1) = 0 := by
    field_simp at h2
    linear_combination (norm := ring_nf) -((L:ℂ))*h2 + (L:ℂ)*h1 + (coeff 0 G + 1)*h0
  have hz : (L:ℂ)^2 - 1 ≠ 0 := by
    have hsq : L^2-1 ≠ 0 := by nlinarith [mul_pos (by linarith : 0<L-1) (by linarith : 0<L+1)]
    exact_mod_cast hsq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_left hz)

theorem branch_impossible {L : ℝ} (hL : 1 < L) {F G : PowerSeries ℂ} {U : PowerSeries ℤ}
    (hne : U ≠ 1)
    (seed : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (Int.castRingHom ℂ) U)
    (step : (1+C ((1/L:ℝ):ℂ)*X*G)*F = C ((1/L:ℝ):ℂ)+X*G)
    (terminal : G = C (-1)) : False := by
  have hL0 : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [terminal] at step
  have h := congrArg (fun q : PowerSeries ℂ => C (L:ℂ)*q) step
  have ha : C (L:ℂ) * C ((1/L:ℝ):ℂ) = (1:PowerSeries ℂ) := by
    rw [← map_mul]
    simp [hL0]
  have ht : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X) := by
    simp only [map_neg,map_one] at h
    linear_combination (norm := ring_nf) h + (X*F+1) * ha
  rw [ht] at seed
  have hz : 1-C (L:ℂ)*X ≠ (0:PowerSeries ℂ) := by
    intro h
    have hh := congrArg constantCoeff h
    simp at hh
  apply hne
  apply maps_one U
  apply mul_left_cancel₀ hz
  simpa using seed.symm

end HarmonicSchur
end

-- FirstException
section
namespace HarmonicSchur
open PowerSeries

/-- The only early analytically discarded branch of the exact integer tree. -/
theorem exception {L : ℝ} (hL : 1 < L) {F : ℂ → ℂ} (hF : Disc F)
    {U : PowerSeries ℤ} (hne : U ≠ 1)
    (seed : (C (L:ℂ)-X)*jet F = (1-C (L:ℂ)*X)*map (Int.castRingHom ℂ) U)
    (u0 : coeff 0 U = 1) : coeff 1 U ≠ 0 := by
  intro u1
  have lp : 0 < L := by linarith
  have hg : |1/L| < 1 := by rw [one_div,abs_of_pos (inv_pos.mpr lp)]; exact (inv_lt_one₀ lp).mpr hL
  have hu : constantCoeff (map (Int.castRingHom ℂ) U) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,u0,map_one]
  have hc := congrArg constantCoeff seed
  have he : (L:ℂ)*F 0=1 := by simpa [hu,jet,← coeff_zero_eq_constantCoeff_apply (jet F)] using hc
  have h0 : F 0 = ((1/L:ℝ):ℂ) := by
    push_cast
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr lp.ne')).mpr
    simpa [mul_comm] using he
  obtain ⟨G,hG,hs⟩ := schur_step hF h0 hg
  have hg0 := first_branch hL u0 u1 seed hs
  have hv : G 0 = -1 := by simpa [jet] using hg0
  have ht := terminal hG (by simp [hv])
  rw [hv] at ht
  exact branch_impossible hL hne seed hs ht

end HarmonicSchur
end

-- SchurPath
section
namespace HarmonicSchur
open PowerSeries SchurCheck
noncomputable section

private theorem path_pos {L:ℝ} (hl:1<L) {F:ℂ→ℂ} {U:PowerSeries ℤ}
    (realF:∀ n,(coeff n (jet F)).im=0)
    (law:∀ n,L*(coeff (n+1) (jet F)).re = (coeff (n+1) U:ℤ)-L*(coeff n U:ℤ)+(coeff n (jet F)).re)
    (ex:coeff 0 U=1 → coeff 1 U≠0) (depth:ℕ) {j:ℕ} {e:Exact} {G:ℂ→ℂ}
    (hist:e.coeff=history (jet F) (j+1)) (prev:e.previous=coeff j U)
    (pos:0<e.radius) (m:MatrixAt (j+1) e.numerator e.denominator e.radius (jet F) (jet G))
    (hg:Disc G) : Path L depth e :=by
  induction depth generalizing j e G with
  | zero=>exact Path.nil _
  | succ k ih=>
    let v:=coeff (j+1) U
    let g:=e.parameter L v
    have val:e.value L v=(coeff (j+1) (jet F)).re:=by
      dsimp only [Exact.value,v];rw [prev,hist]
      change (_- _+ (coeff j (jet F)).re)/L=_
      apply (div_eq_iff (by linarith : L≠0)).mpr
      linarith [law j]
    have hz:G 0=(g:ℂ):=by
      have hh:=m.next_coeff
      rw [historyMiddle hist realF m.plen m.denom] at hh
      have con:constantCoeff (jet G)=G 0:=by simp [jet]
      rw [con] at hh
      have re:coeff (j+1) (jet F)=((coeff (j+1) (jet F)).re:ℂ):=Complex.ext rfl (by simpa using realF (j+1))
      rw [re,←val] at hh
      change G 0=(((e.value L v-e.middle)/e.radius:ℝ):ℂ)
      push_cast
      apply (eq_div_iff (Complex.ofReal_ne_zero.mpr pos.ne')).mpr
      linear_combination -hh
    have bound:|g|≤1:=by simpa [hz,Complex.norm_real,Real.norm_eq_abs] using (hg 0 (by simp)).2
    apply Path.cons v _ pos bound
    · intro strict
      obtain ⟨H,hH,step⟩:=schur_step hg hz strict
      have nz:e.coeff.isEmpty=false:=by simp [hist,history]
      have rad:0<e.radius*(1-g*g):=by
        apply mul_pos pos
        have h':g*g<1:=by simpa using mul_self_lt_mul_self (abs_nonneg g) strict
        nlinarith
      apply ih (j:=j+1) (G:=H)
      · simp [Exact.advance,hist,history,←val]
      · simp [Exact.advance,nz,v]
      · simpa [Exact.advance,nz,g] using rad
      · simpa [Exact.advance,nz,g] using m.next step
      · exact hH
    · constructor
      · intro empty;rw [hist] at empty;contradiction
      · intro len p1
        rw [hist,history_len] at len
        have zj:j=0:=by omega
        subst j
        exact ex (prev.symm.trans p1)

theorem seed_path {L:ℝ} (hL:1<L) (h:Seed L) (depth:ℕ) : Path L depth Exact.start :=by
  obtain ⟨F,U,hF,hu,hne,seed⟩:=h
  let P:=jet F
  have disc:Disc F:=fun z hz=>hF z hz.le
  obtain ⟨first,law⟩:=coeff_law seed
  have realF:=coeff_real (by linarith : L≠0) seed
  have ex:=exception hL disc hne seed
  cases depth with
  | zero=>exact Path.nil _
  | succ k=>
    let v:=coeff 0 U
    let g:=Exact.start.parameter L v
    have val:Exact.start.value L v=(coeff 0 (jet F)).re:=by
      have z:((coeff 0 U:ℤ):ℝ)/L=(coeff 0 (jet F)).re:=(div_eq_iff (by linarith : L≠0)).mpr (first.symm.trans (mul_comm ..))
      simpa [Exact.start,Exact.value,v] using z
    have hg:g=(coeff 0 (jet F)).re:=by simpa [g,Exact.parameter,Exact.middle,Exact.start] using val
    have at0:F 0=(g:ℂ):=by
      have hc : coeff 0 (jet F)=F 0:=by simp [jet]
      rw [hg,←hc]
      exact Complex.ext rfl (by simpa using realF 0)
    have bound:|g|≤1:=by simpa [at0,Complex.norm_real,Real.norm_eq_abs] using (disc 0 (by simp)).2
    apply Path.cons v _ (by norm_num [Exact.start]) bound
    · intro strict
      obtain ⟨G,hG,step⟩:=schur_step disc at0 strict
      apply path_pos hL realF law ex (j:=0) (G:=G)
      · change [Exact.start.value L v]=[(coeff 0 (jet F)).re];rw [val]
      · rfl
      · change 0<1*(1-g*g)
        have h':g*g<1:=by simpa using mul_self_lt_mul_self (abs_nonneg g) strict
        nlinarith
      · exact matrix_one _ _ _ step
      · exact hG
    · constructor
      · intro _; rcases hu with h|h <;> simp [v,h]
      · simp [Exact.start]
end
end HarmonicSchur
end


section

namespace PackedSchur
open SchurCheck
def bits : ℕ := 256
def s : ℤ := Int.ofNat (1 <<< bits)
def width : ℕ := 2*bits+180
def base : ℕ := 1 <<< width
def bias : ℕ := 1 <<< (bits+60)
def mask : ℕ := (1 <<< (width-bits)) - 1
def l : Box := ⟨320990948186676542946972030568257596432242719436498165409300984385908193529124,320990948186676542946972030568257596432242719436498165409300984385908193529125⟩
def j : Box := positiveInv s l
def ce (v : ℤ) : ℤ := -((-v) >>> bits)
def center (a : Box) : ℤ := (a.lo+a.hi) >>> 1
structure S where
  depth : ℕ
  previous : ℤ
  value : Box
  ones : ℕ
  p : ℕ
  q : ℕ
  c : ℤ
  err : ℤ
  norm : ℤ
  cmax : ℤ
  cerr : ℤ
  rad : Box
deriving Repr

def st0 : S := ⟨0,0,zero,0,0,0,0,0,0,0,0,exactInt s 1⟩
def middle (st : S) : Box :=
  let k := width*(st.depth-2)
  let raw := ((st.q:ℤ) - (bias*st.ones:ℕ))*st.c
  let mod := (((raw + (Int.ofNat (1 <<< k) >>> 1)) >>> k) + (base >>> 1)) % base - (base >>> 1)
  let v := if st.depth<2 then 0 else -(mod >>> bits)
  let e := ce (st.err*st.cmax+(st.norm+st.err)*st.cerr)
  ⟨v-e-1,v+e⟩
def bounds (st : S) (m : Box) : ℤ × ℤ :=
  let center := sub (mul s l (add (exactInt s st.previous) m)) st.value
  let wd := mul s l st.rad
  (ce (center.lo-wd.hi),(center.hi+wd.hi) >>> bits)
def child (st : S) (m : Box) (v : ℤ) : Box × Box :=
  let val := mul s (add (sub (exactInt s v) (timesInt l st.previous)) st.value) j
  (val,mul s (sub val m) (positiveInv s st.rad))
def linear (p q r : ℕ) (g : ℤ) : ℕ :=
  let val := (Int.ofNat p <<< bits) + g * ((q:ℤ)-(bias*r:ℕ))
  (val.toNat >>> bits) &&& (mask*r)
def adv (st : S) (v : ℤ) (y g : Box) : S :=
  let ga := center g
  let va := center y
  let ge := g.hi-ga
  let r := (st.ones <<< width)+1
  let power := 1 <<< (width*st.depth)
  let p := st.p+bias*power
  let q := (st.q <<< width)+bias
  let pn := if st.depth=0 then (ga+bias).toNat else linear p q r ga
  let qn := if st.depth=0 then s.toNat + bias else linear q p r ga
  let e := if st.depth=0 then ge else ce ((s+|ga|)*st.err+ge*st.norm)+st.depth+1
  let norm := if st.depth=0 then s else ce ((s + max (-g.lo) g.hi)*st.norm)
  ⟨st.depth+1,v,y,r,pn,qn,(st.c <<< width)+va,e,norm,max st.cmax (max (-y.lo) y.hi),
   max st.cerr (y.hi-va),mul s st.rad (sub (exactInt s 1) (mul s g g))⟩
def skip (st : S) (v : ℤ) : Bool :=
  st.depth==0 && decide (v≤0) || st.depth==1 && st.previous==1 && v==0
def safe (st : S) : Bool :=
  let M := st.norm+st.err
  decide (0 < st.rad.lo ∧ 2*M ≤ bias ∧ ((bias:ℤ)+2*M)*s < base ∧
       4*M*(st.cmax+st.cerr) < base)

def check : ℕ → S → Bool
  | 0,_ => false
  | k+1,st =>
    if !safe st then false else
    let m := middle st
    let (a,b) := bounds st m
    let count := (b-a+1).toNat
    if 12<count then false else
    (List.range count).all fun i =>
      let v := a+i
      if skip st v then true else
      let (y,g) := child st m v
      if g.hi < -s ∨ s<g.lo then true else
      if -s<g.lo ∧ g.hi<s then check k (adv st v y g) else false

def stateWith (path : List ℕ) : S := path.foldl (fun st i =>
    let m := middle st
    let v := (bounds st m).1 + i
    let (y,g) := child st m v
    adv st v y g) st0
end PackedSchur
end

section

/-! STATUS: PARTIAL. Exact coefficientwise binary truncation for radix-packed natural numbers.
Kronecker substitution is classical. These identities support an ordinary-kernel Schur test. -/
namespace PackedDigits

def pack (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^w * pack w xs + x

def ones (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2^w * ones w n + 1

def repmask (w k n : ℕ) : ℕ := (2^(w-k)-1) * ones w n

theorem round_all {w k : ℕ} (hk : k ≤ w) (xs : List ℕ) (bound : ∀ x ∈ xs, x < 2^w) :
    ((pack w xs >>> k) &&& repmask w k xs.length) = pack w (xs.map (· >>> k)) := by
  induction xs with
  | nil => simp [pack,repmask,ones]
  | cons x xs ih =>
    have hx := bound x (by simp)
    have ih' := ih (by intro y hy; exact bound y (by simp [hy]))
    have hsm : 2^(w-k)-1 < 2^w := by
      have hp : 0<2^(w-k) := by positivity
      have hle : (2:ℕ)^(w-k) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hxx : x >>> k < 2^w := by
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
    have hm : repmask w k (xs.length+1) = 2^w * repmask w k xs.length + (2^(w-k)-1) := by
      simp [repmask,ones]; ring
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [List.length_cons, List.map_cons, pack, hm,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_mul_add _ hsm, Nat.testBit_two_pow_mul_add _ hx,
      Nat.testBit_two_pow_mul_add _ hxx, Nat.testBit_two_pow_sub_one]
    by_cases hl : i < w
    · simp only [if_pos hl]
      by_cases hs : i < w-k
      · simp [hs,show k+i<w by omega]
      · have hz : x.testBit (k+i) = false := Nat.testBit_lt_two_pow (hx.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hs,hz]
    · have hhi : ¬ k+i<w := by omega
      have eq := congrArg (fun t : ℕ => t.testBit (i-w)) ih'
      simpa [hl,hhi,Nat.testBit_shiftRight,show k+i-w=k+(i-w) by omega] using eq

end PackedDigits
end

section
namespace PackedDigits

def code (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + b * code b xs

theorem split_code (b : ℤ) (xs : List ℤ) (k : ℕ) :
    code b xs = code b (xs.take k) + b^k * code b (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp [code]
  | succ n ih =>
    cases xs with
    | nil => simp [code]
    | cons x xs =>
      simp only [code,List.take_succ_cons,List.drop_succ_cons]
      nth_rw 1 [ih xs]
      ring

theorem code_small {b : ℤ} (hb : 2≤b) {xs : List ℤ} (h : ∀ x ∈ xs, 4*|x|<b) :
    2*|code b xs| < b^xs.length := by
  induction xs with
  | nil => simp [code]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    have h₁ := abs_add_le x (b*code b xs)
    rw [abs_mul,abs_of_nonneg (by omega : 0≤b)] at h₁
    simp only [code,List.length_cons,pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (by omega : 2*|code b xs|+1 ≤ b^xs.length))
      (show 0≤b by omega)]

theorem centered_digit {b : ℤ} (hb : 2≤b) (xs : List ℤ) (k : ℕ)
    (h : ∀ x ∈ xs,4*|x|<b) :
    ((((code b xs + (b^k)/2)/(b^k)) + b/2) % b - b/2) = xs[k]?.getD 0 := by
  let p := b^k
  let lo := code b (xs.take k)
  have hp : 0 < p := pow_pos (by omega) _
  have he : code b xs = lo+p*code b (xs.drop k) := split_code b xs k
  have hsmall := code_small hb (xs:=xs.take k) (by intro x hx; exact h x (List.mem_of_mem_take hx))
  have hlen : (xs.take k).length ≤ k := by simp
  have hpow : b^(xs.take k).length ≤ p := pow_le_pow_right₀ (by omega : (1:ℤ) ≤ b) hlen
  have hLo : 2*|lo| < p := hsmall.trans_le hpow
  have hpos : 0 ≤ lo + p/2 := by have := neg_abs_le lo; omega
  have hlt : lo+p/2 < p := by have := le_abs_self lo; omega
  have hq : (code b xs + p/2)/p = code b (xs.drop k) := by
    rw [he,show lo+p*code b (xs.drop k)+p/2=(lo+p/2)+code b (xs.drop k)*p by ring,
      Int.add_mul_ediv_right _ _ hp.ne',Int.ediv_eq_zero_of_lt hpos hlt,zero_add]
  change (((code b xs+p/2)/p + b/2)%b - b/2) = _
  rw [hq]
  have hd : (xs.drop k).head? = xs[k]? := by simp
  rw [←hd]
  cases heq : xs.drop k with
  | nil => simp [code,Int.emod_eq_of_lt (show 0 ≤ b/2 by omega) (show b/2<b by omega)]
  | cons x xt =>
    have xm : x ∈ xs := List.mem_of_mem_drop (by rw [heq]; simp)
    have hx := h x xm
    have lo : 0≤x+b/2 := by have := neg_abs_le x; omega
    have hi : x+b/2<b := by have := le_abs_self x; omega
    simp only [code,List.head?_cons,Option.getD_some]
    rw [show x+b*code b xt+b/2 = (x+b/2)+b*(code b xt) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt lo hi]
    omega

end PackedDigits
end

section

namespace PackedDigits

def padadd : List ℤ → List ℤ → List ℤ
  | [], r => r
  | q, [] => q
  | x::xs, y::ys => (x+y)::padadd xs ys

def mult (xs ys : List ℤ) : List ℤ :=
  match xs with
  | [] => []
  | x :: xs => padadd (ys.map fun y => x*y) (0::mult xs ys)

def mag (xs : List ℤ) : ℤ := (xs.map abs).sum

def coord (xs : List ℤ) (k : ℕ) := xs[k]?.getD 0

@[simp] theorem coord_cons_zero (x : ℤ) (xs : List ℤ) : coord (x::xs) 0 = x := rfl
@[simp] theorem coord_cons_succ (x : ℤ) (xs : List ℤ) (k : ℕ) : coord (x::xs) (k+1) = coord xs k := rfl
@[simp] theorem coord_nil (k : ℕ) : coord [] k = 0 := by cases k <;> rfl
@[simp] theorem mag_cons (x : ℤ) (xs : List ℤ) : mag (x::xs) = |x|+mag xs := by simp [mag]
@[simp] theorem mag_nil : mag [] = 0 := rfl

theorem mag_nonneg (xs : List ℤ) : 0 ≤ mag xs := by
  induction xs <;> simp_all [add_nonneg,abs_nonneg]

theorem coord_padadd (xs ys : List ℤ) (k : ℕ) :
    coord (padadd xs ys) k = coord xs k + coord ys k := by
  induction xs generalizing ys k with
  | nil => simp [padadd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [padadd]
    | cons y ys => cases k <;> simp [padadd,ih]

theorem coord_scale (xs : List ℤ) (x : ℤ) (k : ℕ) :
    coord (xs.map (x*·)) k = x*(coord xs k) := by
  induction xs generalizing k with
  | nil => simp
  | cons y ys ih => cases k <;> simp [ih]

theorem code_padadd (base : ℤ) (xs ys : List ℤ) :
    code base (padadd xs ys) = code base xs + code base ys := by
  induction xs generalizing ys with
  | nil => simp [padadd,code]
  | cons x xs ih =>
    cases ys with
    | nil => simp [padadd,code]
    | cons y ys => simp only [padadd,code,ih]; ring

theorem code_scale (base a : ℤ) (xs : List ℤ) :
    code base (xs.map (a*·)) = a*code base xs := by
  induction xs <;> simp_all [code,mul_add,mul_left_comm]

theorem code_mult (base : ℤ) (xs ys : List ℤ) :
    code base (mult xs ys) = code base xs * code base ys := by
  induction xs with
  | nil => simp [code,mult]
  | cons x xs ih => simp only [mult,code_padadd,code_scale,code,ih]; ring

theorem coeff_bound (xs ys : List ℤ) {M : ℤ} (hM : 0≤M)
    (h : ∀ k, |coord ys k| ≤ M) (k : ℕ) : |coord (mult xs ys) k| ≤ mag xs*M := by
  induction xs generalizing k with
  | nil => simp [mult]
  | cons x xs ih =>
    rw [mult, coord_padadd, coord_scale, mag_cons, add_mul]
    apply (abs_add_le ..).trans
    apply add_le_add
    · simpa [abs_mul] using mul_le_mul_of_nonneg_left (h k) (abs_nonneg x)
    · cases k with
      | zero => simpa using mul_nonneg (mag_nonneg xs) hM
      | succ k => exact ih k

theorem extracted {base : ℤ} (hb : 2≤base) (xs ys : List ℤ) (k : ℕ)
    {M : ℤ} (hm : 0≤M) (h : ∀ i, |coord ys i|≤M) (bound : 4*(mag xs*M)<base) :
    (((code base xs * code base ys + (base^k)/2)/(base^k))+base/2)%base-base/2 =
        coord (mult xs ys) k := by
  rw [←code_mult]; apply centered_digit hb
  intro x hx
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hx
  have := coeff_bound xs ys hm h i
  simpa [coord,List.getElem?_eq_getElem hi,hei] using (show 4*|coord (mult xs ys) i| < base by omega)

end PackedDigits
end

section
namespace PackedDigits

theorem coord_mult_zero (xs ys : List ℤ) :
    coord (mult xs ys) 0 = coord xs 0 * coord ys 0 := by
  cases xs <;> simp [mult,coord_padadd,coord_scale]

theorem coord_mult_succ (x : ℤ) (xs ys : List ℤ) (k : ℕ) :
    coord (mult (x::xs) ys) (k+1) = x*coord ys (k+1)+coord (mult xs ys) k := by
  simp [mult,coord_padadd,coord_scale]

theorem coord_mult_cons_right (xs ys : List ℤ) (y : ℤ) (k : ℕ) :
    coord (mult xs (y::ys)) (k+1) = coord xs (k+1)*y + coord (mult xs ys) k := by
  induction xs generalizing k with
  | nil => simp [mult]
  | cons x xs ih =>
    cases k with
    | zero => simp [coord_mult_succ,coord_mult_zero,add_comm]
    | succ k => simp only [coord_mult_succ,coord_cons_succ,ih]; ring

theorem coord_mult_comm (xs ys : List ℤ) (k : ℕ) :
    coord (mult xs ys) k = coord (mult ys xs) k := by
  induction xs generalizing k with
  | nil =>
    have h (ys : List ℤ) (i : ℕ) : coord (mult ys []) i = 0 := by
      induction ys generalizing i with
      | nil => simp [mult]
      | cons y ys ih => cases i <;> simp [coord_mult_zero,coord_mult_succ,ih]
    simp [h,mult]
  | cons x xs ih =>
    cases k <;> simp [coord_mult_zero,coord_mult_succ,coord_mult_cons_right,ih,mul_comm]

def dot (xs ys : List ℤ) := (List.zipWith (·*·) xs ys).sum

theorem coord_append_last (xs : List ℤ) (v : ℤ) (tail : List ℤ) :
    coord (xs++v::tail) xs.length = v := by
  induction xs <;> simp_all

theorem prefix_dot (xs ys extra tail : List ℤ) (hlen : xs.length=ys.length) (hpos : xs≠[]) :
    coord (mult (xs++extra) (ys.reverse++tail)) (xs.length-1) = dot xs ys := by
  induction xs generalizing ys extra tail with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hl : xs.length=ys.length := by simpa using hlen
      have he : (y::ys).reverse++tail = ys.reverse++y::tail := by simp
      have hv : coord (ys.reverse++y::tail) xs.length = y := by
        rw [hl,←List.length_reverse (as:=ys)]; apply coord_append_last
      simp only [List.length_cons,Nat.add_sub_cancel,List.cons_append,he]
      cases xs with
      | nil =>
        have : ys=[] := (List.length_eq_zero_iff.mp (by simpa using hl.symm))
        subst ys; simp [dot,coord_mult_zero]
      | cons u us =>
        have h := ih ys extra (y::tail) hl (by simp)
        simp only [List.length_cons, Nat.add_sub_cancel] at h
        simp only [List.length_cons] at hv ⊢
        rw [coord_mult_succ,hv,h]
        simp [dot]

end PackedDigits
end

section
namespace PackedSchur
open PackedDigits

def Enc (p : ℕ) (xs : List ℤ) : Prop := (p:ℤ) = code base xs + (bias:ℤ)*ones width xs.length

def rounded (g : ℤ) (xs ys : List ℤ) :=
  List.zipWith (fun x y => x + (g*y)/s) xs ys

def raw (g : ℤ) (xs ys : List ℤ) :=
  List.zipWith (fun x y => ((bias:ℤ)+x)*s+g*y) xs ys

theorem base_two : base = 2^width := by simp [base,Nat.shiftLeft_eq]
theorem s_two : s = (2:ℤ)^bits := by simp [s,Nat.shiftLeft_eq]
theorem spos : 0 < s := by rw [s_two]; positivity

theorem code_raw {xs ys : List ℤ} (h : xs.length=ys.length) (g : ℤ) :
    code base (raw g xs ys) = (code base xs + (bias:ℤ)*ones width xs.length)*s + g*code base ys := by
  induction xs generalizing ys with
  | nil => cases ys  <;> simp_all [raw,code,ones]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at h
      change _+ (base:ℤ)*code base (raw g xs ys) = _
      rw [ih h]
      simp only [code,ones,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_one,←base_two]; simp only [base_two,Nat.cast_pow,Nat.cast_ofNat]; ring

theorem code_raw_div {xs ys : List ℤ} (h : xs.length=ys.length) (g : ℤ) :
    code base ((raw g xs ys).map (·/s)) = code base (rounded g xs ys) + (bias:ℤ)*ones width xs.length := by
  induction xs generalizing ys with
  | nil => cases ys  <;> simp_all [raw,rounded,code,ones]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length=ys.length := by simpa using h
      change (((bias:ℤ)+x)*s+g*y)/s+(base:ℤ)*code base ((raw g xs ys).map (·/s)) = _
      rw [ih hl]
      have hh : (((bias:ℤ)+x)*s+g*y)/s=bias+x+(g*y)/s := by
        rw [add_comm _ (g*y),Int.add_mul_ediv_right _ _ spos.ne',add_comm]
      rw [hh]
      simp only [rounded,List.zipWith_cons_cons,code,ones,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,base_two]; ring

theorem raw_bounds {xs ys : List ℤ} {g M : ℤ} (hg : |g| ≤ s) (hm : 2*M ≤ bias)
    (hu : ((bias:ℤ)+2*M)*s < base) (hx : ∀ x ∈ xs, |x| ≤ M) (hy : ∀ y ∈ ys, |y| ≤ M) :
    ∀ z ∈ raw g xs ys, 0 ≤ z ∧ z < base := by
  intro z hz
  obtain ⟨k,hk,hk'⟩ := List.mem_iff_getElem.mp hz
  simp only [raw,List.length_zipWith,lt_min_iff] at hk
  obtain ⟨hkx,hky⟩ := hk
  let x := xs[k]
  let y := ys[k]
  have he : (bias+x)*s+g*y=z := by simpa [raw,x,y] using hk'
  have hax := hx x (List.getElem_mem ..)
  have hay := hy y (List.getElem_mem ..)
  have hg0 := abs_nonneg g
  have hy0 := abs_nonneg y
  have hg' := mul_le_mul hg hay hy0 spos.le
  rw [←abs_mul] at hg'
  obtain ⟨h1,h2⟩ := abs_le.mp hg'
  obtain ⟨h3,h4⟩ := abs_le.mp hax
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ (bias:ℤ)+x-M) spos.le]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ M-x) spos.le]

theorem code_toNat (xs : List ℤ) (h : ∀ x ∈ xs, 0 ≤ x) :
    (pack width (xs.map Int.toNat) : ℤ)=code base xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hx := h x (by simp)
    simp only [List.map_cons,pack,code,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ht, Int.toNat_of_nonneg hx,base_two]; ring

theorem lane_round (xs : List ℤ) (h : ∀ x ∈ xs,0 ≤ x ∧ x < base) :
    (((((code base xs).toNat >>> bits) &&& (mask*ones width xs.length)) : ℕ):ℤ) =
        code base (xs.map (·/s)) := by
  have eq := code_toNat xs (fun x hx => (h x hx).1)
  have heq : (code base xs).toNat = pack width (xs.map Int.toNat) := by rw [←eq]; rfl
  rw [heq]
  have rr := round_all (w:=width) (k:=bits) (by decide) (xs.map Int.toNat) (by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have h' := h v hv
    rw [←base_two]; omega)
  simp only [List.length_map,repmask] at rr
  change ((pack width (xs.map Int.toNat) >>> bits &&& ((1  <<<  (width-bits))-1)*ones width xs.length : ℕ):ℤ)=_
  rw [show (1:ℕ)  <<<  (width-bits)=2^(width-bits) by simp [Nat.shiftLeft_eq],rr]
  have hk : (xs.map Int.toNat).map (· >>> bits) = (xs.map (·/s)).map Int.toNat := by
    simp only [List.map_map]; apply List.map_congr_left
    intro v hv
    have hp := (h v hv).1
    change v.toNat >>> bits = (v/s).toNat
    rw [Nat.shiftRight_eq_div_pow,s_two]
    lift v to ℕ using hp
    exact (congrArg Int.toNat (Int.natCast_ediv _ _)).symm
  rw [hk]; apply code_toNat
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact Int.ediv_nonneg (h x hx).1 spos.le

theorem linear_enc {p q : ℕ} {xs ys : List ℤ} {g M : ℤ} (hp : Enc p xs) (hq : Enc q ys)
    (he : xs.length=ys.length) (hg : |g| ≤ s) (hm : 2*M ≤ bias) (hu : ((bias:ℤ)+2*M)*s < base)
    (hx : ∀ x ∈ xs,|x| ≤ M) (hy : ∀ y ∈ ys,|y| ≤ M) :
    Enc (linear p q (ones width xs.length) g) (rounded g xs ys) := by
  have cd := code_raw he g
  have rr := lane_round (raw g xs ys) (raw_bounds hg hm hu hx hy)
  have shift : ((p:ℤ)  <<<  bits) = (p:ℤ)*s := by rw [Int.shiftLeft_eq,s_two]
  have eq : ((p:ℤ)  <<<  bits)+g*((q:ℤ)-(bias*ones width xs.length:ℕ))=code base (raw g xs ys) := by
    rw [shift,hp,hq,←he]; push_cast; rw [cd]; ring
  have hlen : (raw g xs ys).length = xs.length := by simp [raw,he]
  rw [hlen] at rr
  let t : ℤ := ((p:ℤ) <<< bits)+g*((q:ℤ)-(bias*ones width xs.length:ℕ))
  change t = _ at eq
  change Enc ((t.toNat >>> bits) &&& (mask*ones width xs.length)) _
  unfold Enc
  rw [eq]
  rw [rr,code_raw_div he]
  simp [rounded,he]
end PackedSchur
end

section
namespace PackedSchur
open PackedDigits

def norm1 (r : List ℝ) : ℝ := (r.map (fun y => |(s:ℝ)*y|)).sum
def dist1 (q : List ℤ) (r : List ℝ) : ℝ :=
  (List.zipWith (fun (u : ℤ) (y : ℝ) => |(u:ℝ)-(s:ℝ)*y|) q r).sum

@[simp] theorem norm1_cons (x : ℝ) (xs : List ℝ) : norm1 (x :: xs)=|(s:ℝ)*x|+norm1 xs := by simp [norm1]
@[simp] theorem dist1_cons (x : ℤ) (y : ℝ) (xs : List ℤ) (ys : List ℝ) :
    dist1 (x::xs) (y::ys)=|(x:ℝ)-(s:ℝ)*y|+dist1 xs ys := by simp [dist1]
@[simp] theorem norm1_nil : norm1 []=0 := rfl
@[simp] theorem dist1_nil (ys : List ℝ) : dist1 [] ys=0 := rfl

theorem srpos : 0<(s:ℝ) := by exact_mod_cast spos

theorem ce_bounds (t : ℤ) : t ≤ ce t*s ∧ ce t*s < t+s := by
  rw [ce,Int.shiftRight_eq_div_pow]; push_cast; rw [←s_two]
  have h := Int.ediv_mul_le (-t) spos.ne'
  have h' := Int.lt_ediv_add_one_mul_self (a:=-t) spos
  constructor <;> nlinarith

theorem floor_error (t : ℤ) : |s*(t/s)-t| ≤ s := by
  have h := Int.ediv_mul_le t spos.ne'
  have h' := Int.lt_ediv_add_one_mul_self (a:=t) spos
  apply abs_le.mpr; constructor <;> nlinarith

theorem point_error (a b g : ℤ) (x y z : ℝ) :
    (s:ℝ)*|(a+(g*b)/s:ℤ)-(s:ℝ)*(x+z*y)| ≤
    (s:ℝ)*|(a:ℝ)-(s:ℝ)*x|+|(g:ℝ)| *|(b:ℝ)-(s:ℝ)*y|+
    |(g:ℝ)-(s:ℝ)*z| *|(s:ℝ)*y|+s := by
  have hr : |(s:ℝ)*(((g*b)/s:ℤ):ℝ)-(g:ℝ)*b| ≤ s := by
    exact_mod_cast floor_error (g*b)
  rw [←abs_of_pos srpos, ←abs_mul,abs_of_pos srpos]
  push_cast
  calc
    _ = |(s:ℝ)*((a:ℝ)-(s:ℝ)*x)+(g:ℝ)*((b:ℝ)-(s:ℝ)*y)+
          ((g:ℝ)-(s:ℝ)*z)*((s:ℝ)*y)+((s:ℝ)*(((g*b)/s:ℤ):ℝ)-(g:ℝ)*b)| := by congr 1; ring
    _ ≤ _ := by
      apply (abs_add_le ..).trans; apply add_le_add _ hr
      apply (abs_add_le ..).trans; rw [abs_mul ((g:ℝ)-(s:ℝ)*z)]
      apply add_le_add_left
      apply (abs_add_le ..).trans; simp [abs_mul,abs_of_pos srpos]

def realStep (g : ℝ) (xs ys : List ℝ) := List.zipWith (fun x y => x+g*y) xs ys

theorem step_error (a b : List ℤ) (x y : List ℝ) (g : ℤ) (z : ℝ)
    (hb : a.length=b.length) (hx : a.length=x.length) (hy : a.length=y.length) :
    (s:ℝ)*dist1 (rounded g a b) (realStep z x y) ≤
       s*dist1 a x + |(g:ℝ)| *dist1 b y + |(g:ℝ)-(s:ℝ)*z| *norm1 y+a.length*s := by
  induction a generalizing b x y with
  | nil =>
    have hb0 := List.length_eq_zero_iff.mp hb.symm
    have hx0 := List.length_eq_zero_iff.mp hx.symm
    have hy0 := List.length_eq_zero_iff.mp hy.symm
    subst b; subst x; subst y; simp [rounded,realStep]
  | cons h t ih =>
    cases b with
    | nil => simp at hb
    | cons b bs =>
      cases x with
      | nil => simp at hx
      | cons k ks =>
        cases y with
        | nil => simp at hy
        | cons u us =>
          have ih' := ih bs ks us (by simpa using hb) (by simpa using hx) (by simpa using hy)
          have h' := point_error h b g k u z
          change (s:ℝ)*dist1 (_::_) (_::_ ) ≤ _
          simp only [dist1_cons,norm1_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
          unfold rounded realStep at ih'
          linarith only [ih',h']

theorem step_norm (x y : List ℝ) (z : ℝ) (h : x.length=y.length) :
    norm1 (realStep z x y) ≤ norm1 x+|z| *norm1 y := by
  induction x generalizing y with
  | nil =>
    have := List.length_eq_zero_iff.mp h.symm; subst y; simp [realStep]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hh := ih ys (by simpa using h)
      change norm1 ((a+z*b)::_) ≤ _
      simp only [norm1_cons]
      calc
        _ ≤ |(s:ℝ)*a|+|z| *|(s:ℝ)*b|+norm1 (realStep z xs ys) := by
          apply add_le_add_left
          rw [show (s:ℝ)*(a+z*b)=s*a+z*(s*b) by ring]
          simpa [abs_mul] using abs_add_le ((s:ℝ)*a) (z*(s*b))
        _ ≤ _ := by linarith only [hh]

end PackedSchur
end

section
namespace PackedSchur
open PackedDigits

def Coeffs (M E : ℤ) (q : List ℤ) (r : List ℝ) :=
  List.Forall₂ (fun (z : ℤ) (y : ℝ) => |(s:ℝ)*y| ≤ M ∧ |(z:ℝ)-(s:ℝ)*y| ≤ E) q r

def realDot (xs ys : List ℝ) := (List.zipWith (·*·) xs ys).sum

theorem mag_bound {q : List ℤ} {r : List ℝ} (h : q.length=r.length) :
    (mag q : ℝ) ≤ norm1 r + dist1 q r := by
  induction q generalizing r with
  | nil => cases r <;> simp_all
  | cons x xs ih =>
    cases r with
    | nil => simp at h
    | cons y ys =>
      have ht := ih (show xs.length=ys.length by simpa using h)
      have ha := abs_add_le ((s:ℝ)*y) ((x:ℝ)-s*y)
      rw [show (s:ℝ)*y+((x:ℝ)-s*y)=x by ring] at ha
      simp only [mag_cons,Int.cast_add,Int.cast_abs,norm1_cons,dist1_cons]
      linarith

theorem dot_error {M E : ℤ} {q : List ℤ} {x : List ℝ} (lq : q.length=x.length)
    (c : List ℤ) (y : List ℝ) (h : Coeffs M E c y) (hM : 0≤M) (hE : 0≤E) :
    |(dot q c : ℝ)-(s:ℝ)^2 * realDot x y| ≤ dist1 q x*M+mag q*E := by
  induction q generalizing x c y with
  | nil => cases x <;> simp_all [dot,realDot]
  | cons a q ih =>
    cases x with
    | nil => simp at lq
    | cons b x =>
      have lq' : q.length=x.length := by simpa using lq
      cases h with
      | nil =>
        simp only [dot,realDot,List.zipWith_nil,List.sum_nil,Int.cast_zero,mul_zero,sub_zero,abs_zero]
        have ha : 0 ≤ dist1 (a::q) (b::x) := by
          apply List.sum_nonneg; intro v hv
          obtain ⟨i,hi,hh⟩ := List.mem_iff_getElem.mp hv
          simp only [List.getElem_zipWith] at hh; rw [←hh]; exact abs_nonneg _
        exact add_nonneg (mul_nonneg ha (by exact_mod_cast hM)) (by exact_mod_cast mul_nonneg (mag_nonneg _) hE)
      | cons h0 ht =>
        rename_i z v c y
        have ih' := ih lq' c y ht
        have hA : |(a:ℝ)*z - (s:ℝ)^2*(b*v)| ≤ |(a:ℝ)-s*b| *(M:ℝ)+|(a:ℝ)| *(E:ℝ) := by
          rw [show (a:ℝ)*z-(s:ℝ)^2*(b*v)=((a:ℝ)-s*b)*(s*v)+a*(z-s*v) by ring]
          apply (abs_add_le ..).trans
          rw [abs_mul ((a:ℝ)-s*b),abs_mul (a:ℝ)]
          exact add_le_add (mul_le_mul_of_nonneg_left h0.1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h0.2 (abs_nonneg _))
        change |((a*z+dot q c:ℤ):ℝ)-(s:ℝ)^2*(b*v+realDot x y)| ≤ _
        push_cast
        rw [show (a:ℝ)*z+dot q c-(s:ℝ)^2*(b*v+realDot x y) =
          ((a:ℝ)*z-(s:ℝ)^2*(b*v))+(dot q c-(s:ℝ)^2*realDot x y) by ring]
        apply (abs_add_le ..).trans
        simp only [dist1_cons,mag_cons,Int.cast_add,Int.cast_abs]
        linarith only [hA,ih']

end PackedSchur
end

section
namespace PackedSchur
open PackedDigits SchurCheck

structure Data (st : S) (e : Exact) (p q c : List ℤ) : Prop where
  np : p.length = st.depth
  nq : q.length = st.depth
  nc : c.length = st.depth
  np' : p.length = e.numerator.length
  nq' : q.length = e.denominator.length
  nc' : c.length = e.coeff.length
  previous : st.previous=e.previous
  ones_eq : st.ones=ones width st.depth
  ep : Enc st.p p
  eqr : Enc st.q q.reverse
  ec : st.c=code base c
  enp : dist1 p e.numerator ≤ st.err
  enq : dist1 q e.denominator ≤ st.err
  bp : norm1 e.numerator ≤ st.norm
  bq : norm1 e.denominator ≤ st.norm
  coeffs : Coeffs st.cmax st.cerr c e.coeff
  val : Covers s st.value (e.coeff.headD 0)
  rad : Covers s st.rad e.radius
  cmax0 : 0 ≤ st.cmax
  cerr0 : 0 ≤ st.cerr
  err0 : 0 ≤ st.err
  norm0 : 0 ≤ st.norm

def Tracks (st : S) (e : Exact) : Prop := ∃ p q c, Data st e p q c

theorem initial_tracks : Tracks st0 Exact.start := by
  refine ⟨[],[],[],?_⟩
  constructor <;> first | rfl | exact .nil | decide | norm_num [st0,Exact.start,norm1,dist1,Enc,code,ones,Covers,
    SchurCheck.zero,exactInt]

theorem coeff_size {M E : ℤ} {c : List ℤ} {r : List ℝ} (h : Coeffs M E c r)
    (hM : 0≤M) (hE : 0≤E) (i : ℕ) : |coord c i| ≤ M+E := by
  induction h generalizing i with
  | nil => simp [add_nonneg hM hE]
  | cons hb ht ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      rename_i a b as bs
      rw [coord_cons_zero]
      have hx := abs_add_le ((s:ℝ)*b) ((a:ℝ)-(s:ℝ)*b)
      have he : (s:ℝ)*b+(a-(s:ℝ)*b)=a := by ring
      rw [he] at hx
      exact_mod_cast (show |(a:ℝ)| ≤ M+(E:ℝ) by linarith only [hb.1,hb.2,hx])

theorem int_row_bound {st e p q c} (h : Data st e p q c) :
    mag p ≤ st.norm+st.err ∧ mag q ≤ st.norm+st.err := by
  constructor
  · exact_mod_cast (mag_bound h.np').trans (add_le_add h.bp h.enp)
  · exact_mod_cast (mag_bound h.nq').trans (add_le_add h.bq h.enq)

theorem mem_le_mag {xs : List ℤ} {v : ℤ} (hv : v ∈ xs) : |v| ≤ mag xs := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [mag_cons,List.mem_cons] at *
    rcases hv with rfl|h
    · linarith [mag_nonneg xs]
    · exact (ih h).trans (le_add_of_nonneg_left (abs_nonneg _))

@[simp] theorem mag_reverse (xs : List ℤ) : mag xs.reverse = mag xs := by simp [mag,List.map_reverse]
@[simp] theorem norm_reverse (xs : List ℝ) : norm1 xs.reverse = norm1 xs := by simp [norm1,List.map_reverse]

theorem dist_reverse (xs : List ℤ) (rs : List ℝ) (h : xs.length=rs.length) :
    dist1 xs.reverse rs.reverse = dist1 xs rs := by
  dsimp [dist1]
  rw [←List.reverse_zipWith h,List.sum_reverse]

theorem dist_tail {x : List ℤ} {r : List ℝ} (h : x.length=r.length) :
    dist1 x.tail r.tail ≤ dist1 x r := by
  cases x <;> cases r <;> simp_all [dist1,abs_nonneg]

@[simp] theorem dist_pad (xs : List ℤ) (rs : List ℝ) (h : xs.length=rs.length) :
    dist1 (xs++[0]) (rs++[0]) = dist1 xs rs := by
  simp [dist1,List.zipWith_append h]
@[simp] theorem norm_pad (rs : List ℝ) : norm1 (rs++[0]) = norm1 rs := by simp [norm1]

theorem mag_tail (q : List ℤ) : mag q.tail ≤ mag q := by
  cases q <;> simp [abs_nonneg]

theorem take_dot (xs cs : List ℤ) : dot (cs.take xs.length) xs = dot xs cs := by
  induction xs generalizing cs with
  | nil => simp [dot]
  | cons x xs ih =>
    cases cs with
    | nil => simp [dot]
    | cons c cs => change c*x+dot (cs.take xs.length) xs=x*c+dot xs cs; rw [ih,mul_comm]

theorem mid_integer (q c : List ℤ) (hlen : q.length=c.length) (hl : 2≤q.length) :
    coord (mult q.reverse c) (q.length-2) = dot q.tail c := by
  have hq : q ≠ [] := by intro e; simp [e] at hl
  obtain ⟨a,qt,rfl⟩ := List.exists_cons_of_ne_nil hq
  have hq' : qt ≠ [] := by intro h; simp [h] at hl
  have hc : c = c.take qt.length ++ c.drop qt.length := (List.take_append_drop ..).symm
  have hlen' : (c.take qt.length).length=qt.length := by simp only [List.length_cons] at hlen; simp [List.length_take]; omega
  rw [coord_mult_comm]
  nth_rw 1 [hc]
  rw [List.reverse_cons]
  have hd := prefix_dot (c.take qt.length) qt (c.drop qt.length) [a] hlen' (by
    intro h; rw [h] at hlen'; exact hq' (List.length_eq_zero_iff.mp hlen'.symm))
  rw [hlen'] at hd
  rw [show (a::qt).length-2=qt.length-1 by simp,hd]
  exact take_dot qt c

end PackedSchur
end

section
namespace PackedSchur
open PackedDigits SchurCheck

theorem fold_sub_eq (l : List ℝ) (x : ℝ) : l.foldl (·-·) x = x-l.sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,List.sum_cons,ih]; ring

theorem mid_eq (e : Exact) : e.middle = -realDot e.denominator.tail e.coeff := by
  simp [Exact.middle,fold_sub_eq,realDot]

theorem placement (st : S) (e : Exact) (p q c : List ℤ) (h : Data st e p q c)
    (hs : safe st=true) (hn : 2 ≤ st.depth) :
    let k := width*(st.depth-2)
    let raw := ((st.q:ℤ)-(bias*st.ones:ℕ))*st.c
    (((raw+(Int.ofNat (1 <<< k) >>> 1)) >>> k)+(base >>> 1))%base-(base >>> 1) = dot q.tail c := by
  dsimp only
  have guards := of_decide_eq_true hs
  have full : 4*(mag q.reverse*(st.cmax+st.cerr)) < base := by
    rw [mag_reverse]
    calc
      _ ≤ 4*((st.norm+st.err)*(st.cmax+st.cerr)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (int_row_bound h).2 (by linarith [h.cmax0,h.cerr0])) (by decide)
      _ < _ := by simpa [mul_assoc] using guards.2.2.2
  have eq := extracted (base:=(base:ℤ)) (by decide) q.reverse c (st.depth-2)
    (show 0 ≤ st.cmax+st.cerr by linarith [h.cmax0,h.cerr0]) (coeff_size h.coeffs h.cmax0 h.cerr0) full
  have heq : (st.q:ℤ)-(bias*st.ones:ℕ)=code base q.reverse := by
    rw [h.eqr,h.ones_eq,←h.nq,List.length_reverse]; push_cast; ring
  have base_z : (base:ℤ) = (2:ℤ)^width := by rw [base_two]; push_cast; rfl
  have pow_z : (base:ℤ)^(st.depth-2) = (2:ℤ)^(width*(st.depth-2)) := by rw [base_z,pow_mul]
  have shift : ((Int.ofNat (1 <<< (width*(st.depth-2)))) >>> 1)=(base:ℤ)^(st.depth-2)/2 := by
    change ((↑(1 <<< (width*(st.depth-2)) : ℕ):ℤ) >>> (1:ℕ)) = _
    rw [Int.shiftRight_eq_div_pow,Nat.shiftLeft_eq,pow_z]; simp
  have hz : (↑(base >>> (1:ℕ)):ℤ)=(base:ℤ)/2 := by rw [Nat.shiftRight_eq_div_pow]; push_cast; rfl
  rw [heq,h.ec,shift,hz,Int.shiftRight_eq_div_pow]
  push_cast
  rw [←pow_z,eq,←h.nq,mid_integer q c (h.nq.trans h.nc.symm) (by simpa [h.nq] using hn)]

theorem scalar_mid {t E : ℤ} {D : ℝ} (h : |(t:ℝ)-(s:ℝ)^2*D| ≤ E) :
    Covers s ⟨-(t >>> bits)-ce E-1,-(t >>> bits)+ce E⟩ (-D) := by
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  rw [←s_two]
  have hh : (E:ℝ) ≤ (ce E:ℝ)*s := by exact_mod_cast (ce_bounds E).1
  have hf : (↑(t/s):ℝ)*s ≤ (t:ℝ) := by exact_mod_cast Int.ediv_mul_le t spos.ne'
  have hg : (t:ℝ)<((↑(t/s):ℝ)+1)*s := by exact_mod_cast Int.lt_ediv_add_one_mul_self (a:=t) spos
  rcases abs_le.mp h with ⟨hl,hu⟩
  constructor
  · push_cast; apply (le_of_mul_le_mul_right _ srpos); nlinarith
  · push_cast; apply (le_of_mul_le_mul_right _ srpos); nlinarith

theorem middle_sound {st e p q c} (h : Data st e p q c) (hs : safe st=true) :
    Covers s (middle st) e.middle := by
  let E := st.err*st.cmax+(st.norm+st.err)*st.cerr
  have ht : |(dot q.tail c:ℝ)-(s:ℝ)^2*realDot e.denominator.tail e.coeff| ≤ E := by
    have hl : q.tail.length=e.denominator.tail.length := by simp [h.nq']
    have h' := dot_error hl c e.coeff h.coeffs h.cmax0 h.cerr0
    have he : dist1 q.tail e.denominator.tail ≤ st.err := (dist_tail h.nq').trans h.enq
    have hm : (mag q.tail:ℝ) ≤ st.norm+st.err := by exact_mod_cast (mag_tail q).trans (int_row_bound h).2
    apply h'.trans
    dsimp [E]; push_cast
    exact add_le_add (mul_le_mul_of_nonneg_right he (by exact_mod_cast h.cmax0))
      (mul_le_mul_of_nonneg_right hm (by exact_mod_cast h.cerr0))
  have hh := scalar_mid ht
  rw [mid_eq]
  simp only [middle]
  by_cases hn : st.depth<2
  · have he : q.tail=[] := by
      apply List.length_eq_zero_iff.mp
      have := h.nq
      simp only [List.length_tail]; omega
    rw [if_pos hn]
    simpa [he,dot] using hh
  · rw [if_neg hn,placement st e p q c h hs (by omega)]
    exact hh
end PackedSchur
end

section
namespace PackedSchur
open SchurCheck
theorem center_eq (b : Box) : center b = (b.lo+b.hi)/2 := by
  have h (x : ℤ) : x >>> (1:ℤ) = x/2 := by cases x <;> rfl
  exact h _

theorem center_bounds (b : Box) {x : ℝ} (h : Covers s b x) :
    |(center b:ℝ)-s*x| ≤ (b.hi-center b:ℤ) ∧ |(s:ℝ)*x| ≤ (max (-b.lo) b.hi:ℤ) := by
  rcases h with ⟨lo,hi⟩
  have hh : 2*(center b) ≤ b.lo+b.hi := by
    rw [center_eq]; omega
  have hr : (2:ℝ)* (center b:ℝ) ≤ (b.lo:ℝ)+b.hi := by exact_mod_cast hh
  constructor <;> apply abs_le.mpr
  · push_cast; constructor <;> linarith
  · have ha : - (b.lo:ℝ) ≤ (max (-b.lo) b.hi:ℤ) := by exact_mod_cast le_max_left (-b.lo) b.hi
    have hb : (b.hi:ℝ) ≤ (max (-b.lo) b.hi:ℤ) := by exact_mod_cast le_max_right (-b.lo) b.hi
    constructor <;> linarith

theorem center_inside (b : Box) (h : b.lo ≤ b.hi) : b.lo ≤ center b ∧ center b ≤ b.hi := by
  rw [center_eq]; omega

theorem row_bounds {a b : List ℤ} {x y : List ℝ} {g : Box} {z : ℝ} {E M : ℤ}
    (hb : a.length=b.length) (hx : a.length=x.length) (hy : a.length=y.length)
    (da : dist1 a x ≤ E) (db : dist1 b y ≤ E) (nx : norm1 x ≤ M) (ny : norm1 y ≤ M)
    (h : Covers s g z) :
    dist1 (rounded (center g) a b) (realStep z x y) ≤
       (ce ((s+|center g|)*E+(g.hi-center g)*M):ℝ)+a.length ∧
    norm1 (realStep z x y) ≤ (ce ((s+max (-g.lo) g.hi)*M):ℝ) := by
  have hh := center_bounds g h
  have nn : 0 ≤ norm1 y := by simp only [norm1]; exact List.sum_nonneg (by intro v hv; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv; exact abs_nonneg _)
  have nnM := nn.trans ny
  constructor
  · have hh' := step_error a b x y (center g) z hb hx hy
    have H : (↑((s+|center g|)*E+(g.hi-center g)*M):ℝ) ≤
        (ce ((s+|center g|)*E+(g.hi-center g)*M):ℝ)*s := by exact_mod_cast (ce_bounds _).1
    push_cast at H hh
    have h1 := mul_le_mul_of_nonneg_left da srpos.le
    have h2 := mul_le_mul_of_nonneg_left db (abs_nonneg (center g:ℝ))
    have h3 := mul_le_mul hh.1 ny nn ((abs_nonneg _).trans hh.1)
    apply le_of_mul_le_mul_left _ srpos
    linarith only [hh',H,h1,h2,h3]
  · have hh' := step_norm x y z (hx.symm.trans hy)
    have H : (↑((s+max (-g.lo) g.hi)*M):ℝ) ≤
        (ce ((s+max (-g.lo) g.hi)*M):ℝ)*s := by exact_mod_cast (ce_bounds _).1
    rw [abs_mul,abs_of_pos srpos] at hh
    have h1 := mul_le_mul_of_nonneg_left hh' srpos.le
    have h2 := mul_le_mul_of_nonneg_left nx srpos.le
    have h3 := mul_le_mul hh.2 ny nn ((mul_nonneg srpos.le (abs_nonneg z)).trans hh.2)
    push_cast at H h3
    apply le_of_mul_le_mul_left _ srpos
    nlinarith only [H,h1,h2,h3]
end PackedSchur
end

section
namespace PackedSchur
open SchurCheck PackedDigits

theorem ones_add (w n : ℕ) : ones w (n+1)=ones w n+(2^w)^n := by
  induction n with
  | zero => simp [ones]
  | succ n ih => change 2^w*ones w (n+1)+1 = _; nth_rw 1 [ih]; rw [pow_succ]; change _ = (2^w * ones w n + 1) + _; ring
theorem code_zero_last (b : ℤ) (xs : List ℤ) : code b (xs++[0])=code b xs := by
  induction xs <;> simp [code, *]
theorem pack_pad {t : ℕ} {p : List ℤ} (h : Enc t p) :
    Enc (t+bias*(1 <<< (width*p.length))) (p++[0]) := by
  unfold Enc at *
  rw [code_zero_last,List.length_append,List.length_singleton,ones_add,Nat.shiftLeft_eq]
  push_cast; rw [h,pow_mul]; ring
theorem pack_zero {t : ℕ} {p : List ℤ} (h : Enc t p) :
    Enc ((t <<< width)+bias) (0::p) := by
  unfold Enc at *
  simp only [Nat.shiftLeft_eq,List.length_cons,ones,code,zero_add]
  push_cast; rw [base_two] at h ⊢; push_cast at *; rw [h]; ring
theorem ones_next (st : S) {e p q c} (h : Data st e p q c) :
    (st.ones <<< width)+1=ones width (st.depth+1) := by
  simp [Nat.shiftLeft_eq,ones,h.ones_eq,mul_comm]

theorem update_eq (x y : List ℝ) (g : ℝ) :
    Exact.updateRow x y g = realStep g (x++[0]) (0::y.reverse) := by
  have he : 0::y.reverse.map (g*·) = (0::y.reverse).map (g*·) := by simp
  simp only [Exact.updateRow,realStep,he,List.zipWith_map_right]
theorem update_rev (x y : List ℝ) (g : ℝ) (hl : x.length=y.length) :
    (Exact.updateRow x y g).reverse=realStep g (0::x.reverse) (y++[0]) := by
  rw [update_eq,realStep, List.reverse_zipWith (by simp [hl])]
  simp [realStep]
end PackedSchur
end

section
namespace PackedSchur
open SchurCheck PackedDigits

structure RowData (st : S) (e : Exact) (p q : List ℤ) : Prop where
  np : p.length = st.depth
  nq : q.length = st.depth
  np' : p.length = e.numerator.length
  nq' : q.length = e.denominator.length
  ep : Enc st.p p
  eqr : Enc st.q q.reverse
  enp : dist1 p e.numerator ≤ st.err
  enq : dist1 q e.denominator ≤ st.err
  bp : norm1 e.numerator ≤ st.norm
  bq : norm1 e.denominator ≤ st.norm

theorem rows_positive {st e p q c v y g t z} (h : Data st e p q c)
    (hs : safe st=true) (gC : Covers s g z) (gW : -s < g.lo ∧ g.hi < s)
    (hn : st.depth ≠ 0) :
    ∃ p' q', RowData (adv st v y g) (e.advance v t z) p' q' := by
  let A := p++[0]
  let B := 0::q.reverse
  let X := e.numerator++[0]
  let Y := 0::e.denominator.reverse
  have ab : A.length=B.length := by simp [A,B,h.np,h.nq]
  have ax : A.length=X.length := by simp [A,X,h.np']
  have by' : B.length=Y.length := by simp [B,Y,h.nq']
  have rn : A.length=st.depth+1 := by simp [A,h.np]
  have xl : e.numerator.length=e.denominator.length := h.np'.symm.trans ((h.np.trans h.nq.symm).trans h.nq')
  have he : e.coeff.isEmpty=false := by
    have hn' : e.coeff.length ≠ 0 := by rw [←h.nc',h.nc]; exact hn
    simpa using hn'
  have dx : dist1 A X ≤ st.err := by simpa [A,X,dist_pad _ _ h.np'] using h.enp
  have dy : dist1 B Y ≤ st.err := by simpa [B,Y,dist_reverse _ _ h.nq'] using h.enq
  have nx : norm1 X ≤ st.norm := by simpa [X] using h.bp
  have ny : norm1 Y ≤ st.norm := by simpa [Y] using h.bq
  have hh := center_inside g (by exact_mod_cast gC.1.trans gC.2)
  have gg : |center g| ≤ s := abs_le.mpr ⟨by omega,by omega⟩
  have hg := of_decide_eq_true hs
  have sa : ∀ u ∈ A, |u| ≤ st.norm+st.err := by
    intro u hu; simp only [A,List.mem_append,List.mem_singleton] at hu
    rcases hu with hu|rfl
    · exact (mem_le_mag hu).trans (int_row_bound h).1
    · simp [add_nonneg h.norm0 h.err0]
  have sb : ∀ u ∈ B, |u| ≤ st.norm+st.err := by
    intro u hu; simp only [B,List.mem_cons,List.mem_reverse] at hu
    rcases hu with rfl|hu
    · simp [add_nonneg h.norm0 h.err0]
    · exact (mem_le_mag hu).trans (int_row_bound h).2
  have pa := pack_pad h.ep
  have pb := pack_zero h.eqr
  have pa' := linear_enc pa pb ab gg hg.2.1 hg.2.2.1 sa sb
  have pb' := linear_enc pb pa ab.symm gg hg.2.1 hg.2.2.1 sb sa
  have ra := row_bounds ab ax (ab.trans by') dx dy nx ny gC
  have rb := row_bounds ab.symm by' (ab.symm.trans ax) dy dx ny nx gC
  let AA := rounded (center g) A B
  let BB := rounded (center g) B A
  let XX := realStep z X Y
  let YY := realStep z Y X
  have la : AA.length=st.depth+1 := by simp [AA,rounded,←ab,rn]
  have lb : BB.length=st.depth+1 := by simp [BB,rounded,←ab,rn]
  have lx : XX.length=st.depth+1 := by simp [XX,realStep,←ax,←by',←ab,rn]
  have ly : YY.length=st.depth+1 := by simp [YY,realStep,←ax,←by',←ab,rn]
  have dx' : (e.advance v t z).numerator=XX := by simp [Exact.advance,he,XX,update_eq,X,Y]
  have dy' : (e.advance v t z).denominator=YY.reverse := by
    rw [←List.reverse_inj]; simp [Exact.advance,he,update_rev _ _ _ xl.symm,YY,X,Y]
  have E : (adv st v y g).err = ce ((s+|center g|)*st.err+(g.hi-center g)*st.norm)+st.depth+1 := by simp [adv,hn]
  have M : (adv st v y g).norm = ce ((s+max (-g.lo) g.hi)*st.norm) := by simp [adv,hn]
  refine ⟨AA,BB.reverse,la,by simpa [adv] using lb,by rw [dx',la,lx],by simp [dy',lb,ly],?_,?_,?_,?_,?_,?_⟩
  · change Enc _ (rounded _ A B)
    change Enc _ (rounded _ A B) at pa'
    rw [rn] at pa'
    simpa only [adv,if_neg hn,ones_next st h,h.np] using pa'
  · simp only [List.reverse_reverse]
    change Enc _ (rounded _ B A) at pb'
    rw [←ab,rn] at pb'
    simpa only [adv,if_neg hn,ones_next st h,h.np] using pb'
  · rw [dx',E]; push_cast; simpa [rn,add_assoc] using ra.1
  · rw [dy',dist_reverse _ _ (lb.trans ly.symm),E]; push_cast; simpa [←ab,rn,add_assoc] using rb.1
  · rw [dx',M]; exact ra.2
  · rw [dy',norm_reverse,M]; exact rb.2
end PackedSchur
end

section
namespace PackedSchur
open PackedDigits SchurCheck

theorem rows_zero {st e p q c v y g t z} (h : Data st e p q c)
    (gC : Covers s g z) (gW : -s < g.lo ∧ g.hi < s) (hn : st.depth=0) :
    ∃ p' q', RowData (adv st v y g) (e.advance v t z) p' q' := by
  have hz : e.coeff=[] := List.length_eq_zero_iff.mp (h.nc'.symm.trans (h.nc.trans hn))
  have hc := center_bounds g gC
  have hh := center_inside g (by exact_mod_cast gC.1.trans gC.2)
  have sb : s ≤ bias := by decide
  have hg : 0 ≤ center g+(bias:ℤ) := by omega
  have h0 : 0 ≤ g.hi-center g := by omega
  have h1 : |(s:ℝ)*z| ≤ (s:ℝ) := hc.2.trans (by exact_mod_cast max_le (by omega : -g.lo ≤ s) gW.2.le)
  have su : (s.toNat:ℤ)=s := Int.toNat_of_nonneg spos.le
  refine ⟨[center g],[s],?_⟩
  constructor <;> simp only [adv,hn,Exact.advance,hz,List.isEmpty_nil,↓reduceIte,
    List.length_singleton,List.reverse_cons,List.reverse_nil,List.nil_append,zero_add]
  · simp [Enc,code,ones, Int.toNat_of_nonneg hg]
  · simp [Enc,code,ones,su]
  · simpa using hc.1
  · simpa using h0
  · simpa using h1
  · simp [abs_of_pos srpos]

theorem advance_sound {st e v y g t z} (h' : Tracks st e)
    (hs : safe st=true) (yC : Covers s y t) (gC : Covers s g z) (gW : -s<g.lo ∧ g.hi<s) :
    Tracks (adv st v y g) (e.advance v t z) := by
  obtain ⟨p,q,c,h⟩ := h'
  have rows : ∃ p' q', RowData (adv st v y g) (e.advance v t z) p' q' := by
    by_cases hz : st.depth=0
    · exact rows_zero h gC gW hz
    · exact rows_positive h hs gC gW hz
  obtain ⟨p',q',r⟩ := rows
  have hc := center_bounds y yC
  have hle := center_inside y (by exact_mod_cast yC.1.trans yC.2)
  have hge := center_inside g (by exact_mod_cast gC.1.trans gC.2)
  have sc : (s:ℝ) ≥ 0 := srpos.le
  have norm0 (a : List ℝ) : 0 ≤ norm1 a := List.sum_nonneg (fun v hv => by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv; exact abs_nonneg _)
  have err0 (a : List ℤ) (b : List ℝ) : 0 ≤ dist1 a b := List.sum_nonneg (fun v hv => by
    obtain ⟨i,hi,hh⟩ := List.mem_iff_getElem.mp hv
    simp only [List.getElem_zipWith] at hh; subst v; exact abs_nonneg _)
  have e' : (e.advance v t z).coeff=t::e.coeff := by simp [Exact.advance]
  have v' : (e.advance v t z).previous=v := by simp [Exact.advance]
  have r' : (e.advance v t z).radius=e.radius*(1-z*z) := by simp [Exact.advance]
  refine ⟨p',q',center y::c,r.np,r.nq,by simp [adv,h.nc],r.np',r.nq',by simp [e',h.nc'],?_,?_,r.ep,r.eqr,?_,r.enp,r.enq,r.bp,r.bq,?_,?_,?_,?_,?_,?_,?_⟩
  · exact v'.symm
  · exact ones_next st h
  · change (st.c <<< width)+center y=_
    rw [Int.shiftLeft_eq,h.ec,base_two]
    simp only [code,Nat.cast_pow,Nat.cast_ofNat]; ring
  · change Coeffs (max st.cmax (max (-y.lo) y.hi)) (max st.cerr (y.hi-center y)) _ _
    rw [e']
    refine .cons ⟨hc.2.trans ?_,hc.1.trans ?_⟩ (h.coeffs.imp ?_)
    · exact_mod_cast le_max_right st.cmax (max (-y.lo) y.hi)
    · exact_mod_cast le_max_right st.cerr (y.hi-center y)
    · intro u b hu; exact ⟨hu.1.trans (by exact_mod_cast le_max_left st.cmax _),hu.2.trans (by exact_mod_cast le_max_left st.cerr _)⟩
  · rw [e']; exact yC
  · rw [r']; exact h.rad.times spos ((by simpa using Covers.integer s 1 : Covers s (exactInt s 1) 1).minus (gC.times spos gC))
  · exact h.cmax0.trans (le_max_left ..)
  · exact h.cerr0.trans (le_max_left ..)
  · exact_mod_cast (err0 _ _).trans r.enp
  · exact_mod_cast (norm0 _).trans r.bp
end PackedSchur
end

section
namespace PackedSchur
open SchurCheck
private theorem range_of_bounds {s : ℤ} (hs : 0<s) {a b v : ℤ}
    (hl : (a:ℝ) ≤ v*s) (hh : (v:ℝ)*s ≤ b) :
    ceilDiv a s ≤ v ∧ v ≤ b/s := by
  have h1 : a ≤ v*s := by exact_mod_cast hl
  have h2 : v*s ≤ b := by exact_mod_cast hh
  have h3 : -v ≤ (-a)/s := (Int.le_ediv_iff_mul_le hs).mpr (by rw [neg_mul]; omega)
  exact ⟨by unfold ceilDiv; omega,(Int.le_ediv_iff_mul_le hs).mpr h2⟩

theorem child_sound {st e p q c L v} (h : Data st e p q c) (hs : safe st=true)
    (hL : Covers s l L) :
    let (b,g) := child st (middle st) v
    Covers s b (e.value L v) ∧ Covers s g (e.parameter L v) := by
  have hi := hL.inv spos (by decide)
  have hp := (of_decide_eq_true hs).1
  have hv := (((Covers.integer s v).minus (hL.scaled st.previous)).plus h.val).times spos hi
  rw [h.previous] at hv
  have hb : Covers s (child st (middle st) v).1 (e.value L v) := by
    simpa [child,j,Exact.value,div_eq_mul_inv,mul_comm,h.previous] using hv
  refine ⟨hb,?_⟩
  simpa [child,j,Exact.parameter,div_eq_mul_inv] using
    ((hb.minus (middle_sound h hs)).times spos (h.rad.inv spos hp))

theorem covering {L st e p q c v} (hL : 0<L) (hl : Covers s l L)
    (h : Data st e p q c) (hs : safe st=true) (hr : 0<e.radius) (hg : |e.parameter L v| ≤ 1) :
    let range := bounds st (middle st)
    range.1 ≤ v ∧ v ≤ range.2 := by
  have hc := (hl.times spos ((Covers.integer s st.previous).plus (middle_sound h hs))).minus h.val
  let center := L*(e.previous+e.middle)-e.coeff.headD 0
  let w := L*e.radius
  let g := e.parameter L v
  have hw := hl.times spos h.rad
  have hs' : (0:ℝ)<s := srpos
  have hw' : 0 ≤ w := mul_nonneg hL.le hr.le
  have eqv : (v:ℝ) = center+w*g := by
    dsimp [center,w,g,Exact.parameter,Exact.value]
    field_simp; ring
  have ha : center-w ≤ (v:ℝ) := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hw'
    dsimp [g] at eqv; linarith
  have hb : (v:ℝ) ≤ center+w := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hg).2 hw'
    dsimp [g] at eqv; linarith
  simp only [bounds,ce,Int.shiftRight_eq_div_pow]
  push_cast
  rw [←s_two]
  apply range_of_bounds spos
  · push_cast
    have t0 := hc.1
    rw [h.previous] at t0
    have hm := mul_le_mul_of_nonneg_right ha hs'.le
    dsimp [center,w] at hm
    rw [sub_mul] at hm
    simpa [h.previous] using (sub_le_sub t0 hw.2).trans hm
  · push_cast
    have t0 := hc.2
    rw [h.previous] at t0
    have hm := mul_le_mul_of_nonneg_right hb hs'.le
    dsimp [center,w] at hm
    rw [add_mul] at hm
    simpa [h.previous] using hm.trans (add_le_add t0 hw.2)

theorem permitted {st e p q c v} (h : Data st e p q c) (hv : e.permitted v) :
    skip st v = false := by
  have hlen := h.nc.symm.trans h.nc'
  rw [Bool.eq_false_iff]
  intro hx
  simp only [skip,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hx
  rcases hx with ⟨h0,hle⟩ | ⟨⟨h1,hp⟩,hz⟩
  · have he := List.length_eq_zero_iff.mp (hlen.symm.trans h0)
    exact (not_lt_of_ge hle) (hv.1 he)
  · exact hv.2 (hlen.symm.trans h1) (h.previous ▸ hp) hz

theorem no_path {L st e} (hL : 0<L) (hl : Covers s l L) (k : ℕ) (h : Tracks st e)
    (hc : check k st = true) : ¬ Path L k e := by
  induction k generalizing st e with
  | zero => simp [check] at hc
  | succ k ih =>
    obtain ⟨p,q,c,h⟩ := h
    intro path
    cases path
    rename_i v hallowed hr hg hpath
    rw [check] at hc
    split at hc <;> rename_i hs
    · contradiction
    have good : safe st=true := by simpa using hs
    dsimp only at hc
    split at hc
    · contradiction
    · let m := middle st
      let range := bounds st m
      have hh := covering hL hl h good hr hg
      change range.1 ≤ v ∧ v ≤ range.2 at hh
      let off := (v-range.1).toNat
      have hoff : range.1 + (off:ℤ) = v := by dsimp [off]; omega
      have hmem : off ∈ List.range ((range.2-range.1+1).toNat) := by
        rw [List.mem_range]; dsimp [off]; omega
      have hh' := List.all_eq_true.mp hc off hmem
      change (if skip st (range.1+off) then true else _) = true at hh'
      rw [hoff,permitted h hallowed] at hh'
      obtain ⟨hb,hg'⟩ := child_sound (v:=v) h good hl
      let g := (child st m v).2
      change Covers s g (e.parameter L v) at hg'
      have h0 : (0:ℝ) < s := srpos
      have g1 := hg'.1
      have g2 := hg'.2
      have hab := abs_le.mp hg
      have hx : ¬(g.hi < -s ∨ s < g.lo) := by
        rintro (ht|ht)
        · have hn : (g.hi:ℝ) < -(s:ℝ) := by exact_mod_cast ht
          linarith [mul_le_mul_of_nonneg_right hab.1 h0.le]
        · have hn : (s:ℝ) < g.lo := by exact_mod_cast ht
          linarith [mul_le_mul_of_nonneg_right hab.2 h0.le]
      change (if g.hi < -s ∨ s < g.lo then true else if -s < g.lo ∧ g.hi < s then _ else false) = true at hh'
      rw [if_neg hx] at hh'
      split at hh' <;> rename_i ht
      · have hstrict : |e.parameter L v| < 1 := by
          have hl' : -(s:ℝ) < g.lo := by exact_mod_cast ht.1
          have hh'' : (g.hi:ℝ) < s := by exact_mod_cast ht.2
          apply abs_lt.mpr
          constructor
          · apply (mul_lt_mul_iff_left₀ h0).mp; linarith
          · apply (mul_lt_mul_iff_left₀ h0).mp; linarith
        exact ih (advance_sound ⟨p,q,c,h⟩ good hb hg' ht) hh' (hpath hstrict)
      · contradiction
end PackedSchur
end

section
namespace PackedSchur

def move (st : S) (i : ℕ) : S :=
  let m := middle st
  let v := (bounds st m).1+i
  let (y,g) := child st m v
  adv st v y g

def active (st : S) (offsets : List ℕ) : Bool :=
  if !safe st then false else
  let m := middle st
  let (a,b) := bounds st m
  let count := (b-a+1).toNat
  if 12<count then false else
  (List.range count).all fun i =>
    let v := a+i
    if skip st v then true else
    let g := (child st m v).2
    if g.hi < -s ∨ s<g.lo then true else
    if -s<g.lo ∧ g.hi<s then decide (i∈offsets) else false

theorem join {st : S} {k : ℕ} {os : List ℕ} (h : active st os = true)
    (hc : ∀ i ∈ os, check k (move st i) = true) : check (k+1) st=true := by
  unfold active at h
  rw [check]
  split at h <;> rename_i ht
  · contradiction
  rw [if_neg ht]
  dsimp only at h ⊢
  split at h <;> rename_i ht
  · contradiction
  rw [if_neg ht]
  apply List.all_eq_true.mpr
  intro i hi
  have hh := List.all_eq_true.mp h i hi
  try dsimp only at hh ⊢
  split at hh <;> rename_i h1
  · rw [if_pos h1]
  rw [if_neg h1]
  try dsimp only at hh ⊢
  split at hh <;> rename_i h2
  · rw [if_pos h2]
  rw [if_neg h2]
  split at hh <;> rename_i h3
  · rw [if_pos h3]; exact hc _ (of_decide_eq_true hh)
  · contradiction

def branch (xs : List ℕ) : S := xs.foldl move st0

def P (fuel : ℕ) (rev : List ℕ) := check fuel (branch rev.reverse)

def Children (fuel : ℕ) (rev : List ℕ) : List ℕ → Prop
  | [] => True
  | o::os => P fuel (o::rev)=true ∧ Children fuel rev os

theorem merge {fuel : ℕ} {rev os : List ℕ}
    (h : active (branch rev.reverse) os = true) (hc : Children fuel rev os) :
    P (fuel+1) rev = true := by
  apply join h
  intro o ho
  suffices P fuel (o::rev) = true by
    simpa only [P,branch,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] using this
  clear h
  induction os with
  | nil => simp at ho
  | cons a os ih =>
    rcases List.mem_cons.mp ho with he|ht
    · exact he ▸ hc.1
    · exact ih hc.2 ht

end PackedSchur
end

namespace PackedSchur
open SchurCheck HarmonicBlocks HarmonicSchur
private theorem six_closed (h : check 53 st0=true) (src : SourceSeed OMA.ShiftSix.a digitSix) : False := by
  obtain ⟨L,_,lo,hi,seed⟩ := src
  have dlo : (l.lo:ℝ)/(s:ℝ) ≤ (digitSix:ℝ)/((2^175)^4) := by norm_num [l,s,Int.ofNat_eq_natCast,bits,Nat.shiftLeft_eq,digitSix]
  have dhi : ((digitSix:ℝ)+1)/((2^175)^4) ≤ (l.hi:ℝ)/(s:ℝ) := by norm_num [l,s,Int.ofNat_eq_natCast,bits,Nat.shiftLeft_eq,digitSix]
  have ll := dlo.trans lo
  have rr := hi.trans dhi
  have lb : (1:ℝ) < (l.lo:ℝ)/s := by norm_num [l,s,Int.ofNat_eq_natCast,bits,Nat.shiftLeft_eq]
  have h1 := lb.trans_le ll
  exact no_path (by linarith) ⟨(div_le_iff₀ srpos).mp ll,(le_div_iff₀ srpos).mp rr⟩ 53 initial_tracks h (seed_path h1 seed 53)
end PackedSchur

namespace PackedSchur
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem completed : P 53 []=true :=
 (merge (os:=[3, 4]) (by decide +kernel) ⟨(merge (os:=[1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3, 4]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (merge (os:=[0, 1, 2, 3]) (by decide +kernel) ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩), (by decide +kernel), trivial⟩)
end PackedSchur



section EndpointBridge
namespace HarmonicBlocks
open Finset

private lemma mass6_eq_qmass_of_le {lo hi : ℕ} (h : lo ≤ hi) :
    OMA.S_oeis_a225918.mass 6 lo hi = qmass 6 lo hi := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero =>
    simp [OMA.S_oeis_a225918.mass, qmass]
  | succ d ih =>
    have h1 : OMA.S_oeis_a225918.mass 6 lo (lo + (d + 1)) =
        OMA.S_oeis_a225918.mass 6 lo (lo + d) + 1 / (((lo + d + 1 : ℕ) : ℚ) + 6) := by
      unfold OMA.S_oeis_a225918.mass
      rw [show lo + (d + 1) + 6 = (lo + d + 6) + 1 by omega, harmonic_succ]
      push_cast
      ring
    have h2 : qmass 6 lo (lo + (d + 1)) =
        qmass 6 lo (lo + d) + 1 / (((lo + d + 1 : ℕ) : ℚ) + 6) := by
      unfold qmass
      rw [show lo + (d + 1) = (lo + d) + 1 by omega, Finset.sum_Ioc_succ_top (Nat.le_add_right lo d)]
      norm_num
    rw [h1, h2, ih]

private lemma mass6_nonpos_of_le {lo hi : ℕ} (h : hi ≤ lo) :
    OMA.S_oeis_a225918.mass 6 lo hi ≤ 0 := by
  have heq : OMA.S_oeis_a225918.mass 6 lo hi = - OMA.S_oeis_a225918.mass 6 hi lo := by
    unfold OMA.S_oeis_a225918.mass
    ring
  rw [heq, mass6_eq_qmass_of_le h]
  have hnn : 0 ≤ qmass 6 hi lo := by unfold qmass; positivity
  linarith

private lemma lt_mass6_iff {t : ℚ} (ht : 0 ≤ t) (lo k : ℕ) :
    t < OMA.S_oeis_a225918.mass 6 lo k ↔ t < qmass 6 lo k := by
  by_cases h : lo ≤ k
  · rw [mass6_eq_qmass_of_le h]
  · have hk : k ≤ lo := by omega
    have h1 : ¬ (t < OMA.S_oeis_a225918.mass 6 lo k) := by linarith [mass6_nonpos_of_le hk]
    have h2 : qmass 6 lo k = 0 := by
      unfold qmass
      rw [Finset.Ioc_eq_empty (by omega)]
      simp
    have h3 : ¬ (t < qmass 6 lo k) := by linarith
    exact iff_of_false h1 h3

private lemma sInf_first_six : sInf {k : ℕ | (1 : ℚ) < qmass 6 1 k} = 14 := by
  have h14 : (1 : ℚ) < qmass 6 1 14 := by decide +kernel
  have hlt : ∀ k < 14, ¬ ((1 : ℚ) < qmass 6 1 k) := by decide +kernel
  apply le_antisymm
  · exact Nat.sInf_le h14
  · by_contra h
    have hlt14 : sInf {k : ℕ | (1 : ℚ) < qmass 6 1 k} < 14 := by omega
    exact hlt _ hlt14 (Nat.sInf_mem (s := {k : ℕ | (1 : ℚ) < qmass 6 1 k}) ⟨14, h14⟩)

private lemma le_sInf_qmass (lo : ℕ) (b : ℚ) (hb : 0 ≤ b) :
    lo ≤ sInf {k : ℕ | b < qmass 6 lo k} := by
  have hsh := shift_least 6 lo (by omega) b hb
  have hov := (overshoot (lo + 6) (by omega) (b : ℝ) (by exact_mod_cast hb)).1
  change lo + 6 < sInf {j : ℕ | (b : ℝ) < mass (lo + 6) j} at hov
  omega

private lemma blocks_six_succ (n : ℕ) :
    OMA.S_oeis_a225918.blocks 6 (n + 1) =
      ((OMA.ShiftSix.pairSeq n).2, qmass 6 (OMA.ShiftSix.pairSeq n).1 (OMA.ShiftSix.pairSeq n).2) := by
  induction n with
  | zero =>
    simp only [OMA.S_oeis_a225918.blocks, OMA.ShiftSix.pairSeq]
    have hset : {k : ℕ | (1 : ℚ) < OMA.S_oeis_a225918.mass 6 1 k} = {k : ℕ | (1 : ℚ) < qmass 6 1 k} := by
      ext k
      exact lt_mass6_iff (by norm_num) 1 k
    rw [hset, sInf_first_six, mass6_eq_qmass_of_le (by decide)]
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, OMA.S_oeis_a225918.blocks, ih]
    dsimp only
    let p := OMA.ShiftSix.pairSeq n
    have hnn : 0 ≤ qmass 6 p.1 p.2 := by unfold qmass; positivity
    have hset : {k : ℕ | qmass 6 p.1 p.2 < OMA.S_oeis_a225918.mass 6 p.2 k} =
        {k : ℕ | qmass 6 p.1 p.2 < qmass 6 p.2 k} := by
      ext k
      exact lt_mass6_iff hnn p.2 k
    have hy : sInf {k : ℕ | qmass 6 p.1 p.2 < qmass 6 p.2 k} = (OMA.ShiftSix.pairSeq (n + 1)).2 := rfl
    have hle : p.2 ≤ (OMA.ShiftSix.pairSeq (n + 1)).2 := by
      rw [← hy]
      exact le_sInf_qmass p.2 (qmass 6 p.1 p.2) hnn
    rw [hset, hy, mass6_eq_qmass_of_le hle]
    rfl

private lemma a_six_eq (m : ℕ) :
    OMA.S_oeis_a225918.a 6 m = (OMA.ShiftSix.a (m + 1) : ℤ) := by
  cases m with
  | zero =>
    rfl
  | succ k =>
    unfold OMA.S_oeis_a225918.a OMA.ShiftSix.a
    rw [blocks_six_succ k]
    simp [OMA.ShiftSix.pairSeq, OMA.ShiftSix.step]

theorem eventual_six_of_main (h : type_of% @OMA.S_oeis_a225918.main) :
    HarmonicSpectral.Eventual OMA.ShiftSix.a := by
  have hrec : OMA.S_oeis_a225918.linearlyRecurrent 6 := h.2.2.2 6 (by decide) (by decide)
  obtain ⟨d, _, c, hc⟩ := hrec
  refine ⟨d, c, 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hcm := hc m
  have hl : (OMA.S_oeis_a225918.a 6 (m + d) : ℚ) = (OMA.ShiftSix.a (1 + m + d) : ℚ) := by
    rw [a_six_eq (m + d), show m + d + 1 = 1 + m + d by omega]
    norm_cast
  rw [hl] at hcm
  rw [hcm]
  apply Finset.sum_congr rfl
  intro i _
  have hr : (OMA.S_oeis_a225918.a 6 (m + i.val) : ℚ) = (OMA.ShiftSix.a (1 + m + i) : ℚ) := by
    rw [a_six_eq (m + i.val), show m + i.val + 1 = 1 + m + i by omega]
    norm_cast
  rw [hr]

end HarmonicBlocks
end EndpointBridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225918.main) := fun h =>
  PackedSchur.six_closed PackedSchur.completed
    (HarmonicSchur.selected_seed (HarmonicBlocks.eventual_six_of_main h))
