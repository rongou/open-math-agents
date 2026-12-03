import OMAStatements.S_oeis_a385812
import Mathlib

open scoped Topology

/-!
For two consecutive areas the minimum semiperimeter drops precisely when the shorter
optimal side increases and the larger area is not a square. Consequently the prefix
counts differ by at most the square-root bound proved below. An ascending run of
short sides can lose at most its final comparison, since there is no ascent just
after a square. The nonsquare conjecture for the enumerated sequence holds outright.

For a fixed divisor cutoff at least two, reflection pairs ascents and descents exactly
over each complete period. We also give an admissible linear prime-tuple family sufficient for unbounded runs.
The elementary minimization principle, the prime family, and the exclusion of square
predecessors are discussed in Lai and Reinfeld, An Introduction to LR Numbers,
Girls' Angle Bulletin, volume 18, issue 5 (2025), pages 11–15.
-/

namespace OMA.ShorterSide
open OMA.S_oeis_a385812

private abbrev side (n : ℕ) := Nat.findGreatest (fun d => d ∣ n) n.sqrt

private theorem one_sqrt {n : ℕ} (hn : 0 < n) : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)

private theorem sides {n : ℕ} (hn : 0 < n) :
    0 < side n ∧ side n ∣ n ∧ side n ≤ n / side n ∧ side n * (n / side n) = n := by
  have hp : 1 ≤ side n := Nat.le_findGreatest (one_sqrt hn) (one_dvd n)
  have hd : side n ∣ n := Nat.findGreatest_spec (P := fun d => d ∣ n) (one_sqrt hn) (one_dvd n)
  have sq := Nat.le_sqrt.mp (Nat.findGreatest_le (P := fun d => d ∣ n) n.sqrt)
  exact ⟨hp,hd,(Nat.le_div_iff_mul_le hp).mpr sq, Nat.mul_div_cancel' hd⟩

private theorem ordered_product {a b u v : ℕ} (hu : 0 < u) (h : u ≤ a) (hab : a ≤ b)
    (prod : u*v = a*b) : a+b ≤ u+v := by
  zify at *
  have e : (a-u : ℤ)*(b-u) = u*((u:ℤ)+v-a-b) := by nlinarith
  have nn : 0 ≤ (a-u : ℤ)*(b-u) := mul_nonneg (by omega) (by omega)
  by_contra! bad
  have : (u:ℤ)*((u:ℤ)+v-a-b) < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
  omega

theorem semi_formula {n : ℕ} (hn : 0 < n) :
    squarestSemiperimeter n = side n + n/side n := by
  obtain ⟨hp,hd,hab,prod⟩ := sides hn
  have mem : side n ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩
  apply le_antisymm
  · exact Nat.sInf_le (show side n + n/side n ∈ {s | ∃ a ∈ n.divisors, s = a+n/a} from ⟨_,mem,rfl⟩)
  apply le_csInf (s := {s : ℕ | ∃ a ∈ n.divisors, s = a+n/a}) ⟨_,_,mem,rfl⟩
  rintro z ⟨d,dm,rfl⟩
  obtain ⟨dv,_⟩ := Nat.mem_divisors.mp dm
  have dp := Nat.pos_of_dvd_of_pos dv hn
  have prod' : d*(n/d) = n := Nat.mul_div_cancel' dv
  let u := min d (n/d)
  let v := max d (n/d)
  have facts : u*v = n ∧ u+v = d+n/d ∧ u ≤ v := by
    dsimp [u,v]; rcases le_total d (n/d) with h | h
    · simp [min_eq_left h,max_eq_right h,prod',h]
    · simp [min_eq_right h,max_eq_left h,mul_comm,add_comm,prod',h]
  have up : 0 < u := Nat.pos_of_mul_pos_right (facts.1 ▸ hn)
  have usq : u ≤ n.sqrt := Nat.le_sqrt.mpr (facts.1 ▸ Nat.mul_le_mul_left u facts.2.2)
  have ud : u ∣ n := ⟨v,facts.1.symm⟩
  rw [← facts.2.1]
  exact ordered_product up (Nat.le_findGreatest usq ud) hab (facts.1.trans prod.symm)

private theorem semi_le_pair {m a b : ℕ} (hm : 0 < m) (h : a*b=m) :
    squarestSemiperimeter m ≤ a+b := by
  have dv : a ∣ m := ⟨b,h.symm⟩
  have ap := Nat.pos_of_dvd_of_pos dv hm
  apply Nat.sInf_le
  refine ⟨a,Nat.mem_divisors.mpr ⟨dv,hm.ne'⟩,?_⟩
  rw [← h,Nat.mul_div_cancel_left _ ap]

private theorem square_side {r : ℕ} (hr : 0 < r) : side (r*r) = r := by
  unfold side; rw [show (r*r).sqrt = r from (Nat.eq_sqrt.mpr ⟨le_rfl,by nlinarith⟩).symm, Nat.findGreatest_eq (P := fun d => d ∣ r*r) (dvd_mul_right r r)]

theorem square_not_term (r : ℕ) : ¬ isTerm (r*r) := by
  rintro ⟨pos,desc⟩
  have rp : 0 < r := Nat.pos_of_mul_pos_right pos
  obtain ⟨_,_,_,prod⟩ := sides (Nat.succ_pos (r*r))
  rw [semi_formula pos, square_side rp, Nat.mul_div_cancel_left _ rp,
      semi_formula (Nat.succ_pos (r*r))] at desc
  generalize side (r*r+1) = u at *
  generalize (r*r+1)/u = v at *
  nlinarith [sq_nonneg ((u:ℤ)-v),sq_nonneg ((r:ℤ)+(r:ℤ)-u-v),
    Nat.mul_self_le_mul_self desc.le]

private theorem before_square {n r : ℕ} (hn : 0 < n) (sq : n+1 = r*r) :
    ¬ isTerm n := by
  have rp : 0 < r := by nlinarith
  have cutter : (r-1)*(r+1) = n := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
    simp only [Nat.succ_sub_one]; nlinarith
  have ub := semi_le_pair hn cutter
  intro h
  have h' := h.2
  rw [sq, semi_formula (Nat.mul_pos rp rp),square_side rp,Nat.mul_div_cancel_left _ rp] at h'
  omega

/-- A descent is exactly an upward move of the short side, except at a square endpoint. -/
theorem descent_iff {n : ℕ} (hn : 0 < n) :
    isTerm n ↔ side n < side (n+1) ∧ ¬ IsSquare (n+1) := by
  obtain ⟨ap,_,ab,prod₀⟩ := sides hn
  obtain ⟨cp,_,cd,prod₁⟩ := sides (Nat.succ_pos n)
  generalize ea : side n = a at *
  generalize eb : n/a = b at *
  generalize ec : side (n+1) = c at *
  generalize ed : (n+1)/c = d at *
  have cmp : isTerm n ↔ c+d < a+b := by
    change (0<n ∧ _ < _) ↔ _
    rw [semi_formula hn,semi_formula (Nat.succ_pos n),ea,eb,ec,ed]
    simp [hn]
  constructor
  · intro h
    have lt := cmp.mp h
    refine ⟨?_,fun ⟨r,hr⟩ => before_square hn hr h⟩
    by_contra! lle
    zify at *
    have x : (0:ℤ) ≤ (a-c)*(b-c) := mul_nonneg (by omega) (by omega)
    have y : (0:ℤ) < c*(a+b-c-d) := mul_pos (by omega) (by omega)
    nlinarith
  · rintro ⟨ac,ns⟩
    apply cmp.mpr
    have cd' : c < d := lt_of_le_of_ne cd (by intro e; exact ns ⟨c,by simpa [e] using prod₁.symm⟩)
    zify at *
    have x : (2:ℤ) ≤ (c-a)*(d-a) := by
      have h := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ c-a by omega) (show 0 ≤ (d:ℤ)-a by omega)
      nlinarith
    by_contra! h
    have y : ((a:ℤ)*(a+b-c-d)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    nlinarith

end OMA.ShorterSide

namespace OMA.ShorterSide
open OMA.S_oeis_a385812 Filter

private abbrev rises (n : ℕ) := side n < side (n+1)
private abbrev asc (N : ℕ) := (Finset.Icc 1 N).filter rises
open Classical in
private noncomputable abbrev lr (N : ℕ) := (Finset.Icc 1 N).filter isTerm

private theorem mem_lr {k n : ℕ} : k ∈ lr n ↔ k ∈ Finset.Icc 1 n ∧ isTerm k := by
  classical
  unfold lr
  exact Finset.mem_filter

private theorem count_bounds (N : ℕ) : (lr N).card ≤ (asc N).card ∧
    (asc N).card ≤ (lr N).card + (N+1).sqrt + 1 := by
  classical
  have subset : lr N ⊆ asc N := by
    intro n hn
    obtain ⟨hn,term⟩ := mem_lr.mp hn
    exact Finset.mem_filter.mpr ⟨hn, ((descent_iff term.1).mp term).1⟩
  refine ⟨Finset.card_le_card subset, ?_⟩
  let exceptions := (Finset.range ((N+1).sqrt+1)).image (fun r => r*r-1)
  have cover : asc N ⊆ lr N ∪ exceptions := by
    intro n hn
    obtain ⟨I,rise⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp I
    by_cases sq : IsSquare (n+1)
    · obtain ⟨r,e⟩ := sq
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by omega))),by omega⟩
    · exact Finset.mem_union_left _ (mem_lr.mpr ⟨I,(descent_iff lo).mpr ⟨rise,sq⟩⟩)
  have ecard : exceptions.card ≤ (N+1).sqrt+1 :=
    (Finset.card_image_le).trans_eq (Finset.card_range _)
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

private theorem small_errors : Tendsto (fun n : ℕ => (((n+1).sqrt:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
  have upper : Tendsto (fun n : ℕ => (3:ℝ)/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall (fun i => by positivity)) _ upper
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have root : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have r1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt n1
  have ds : (((n+1).sqrt:ℝ))^2 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.sqrt_le' (n+1)
  have cmp : ((n+1).sqrt:ℝ) ≤ 2*Real.sqrt n := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<n) (by positivity : 0<Real.sqrt n)).mpr
  nlinarith [mul_nonneg (show 0 ≤ 2*Real.sqrt (n:ℝ)-((n+1).sqrt:ℝ) by linarith)
    (Real.sqrt_nonneg (n:ℝ)), mul_nonneg (sub_nonneg.mpr r1) (Real.sqrt_nonneg (n:ℝ))]

theorem density_of_short_ascents
    (h : Tendsto (fun n : ℕ => ((asc n).card:ℝ)/n) atTop (𝓝 (1/2))) :
    Tendsto (fun n : ℕ => (({k : ℕ | 1≤k ∧ k≤n ∧ isTerm k}.ncard:ℝ)/n)) atTop (𝓝 (1/2)) := by
  have rewriteCount (n : ℕ) : {k : ℕ | 1≤k ∧ k≤n ∧ isTerm k}.ncard = (lr n).card := by
    have e : {k : ℕ | 1≤k ∧ k≤n ∧ isTerm k} = (lr n : Set ℕ) := by
      ext k; simp only [Set.mem_setOf_eq,Finset.mem_coe,mem_lr,Finset.mem_Icc,and_assoc]
    rw [e, Set.ncard_coe_finset]
  simp_rw [rewriteCount]
  have low : Tendsto (fun n : ℕ => ((asc n).card:ℝ)/n - (((n+1).sqrt:ℝ)+1)/n) atTop (𝓝 (1/2)) := by
    simpa using h.sub small_errors
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low h
  · intro n
    have b : ((asc n).card:ℝ) ≤ (lr n).card+((n+1).sqrt:ℝ)+1 := by exact_mod_cast (count_bounds n).2
    change ((asc n).card:ℝ)/n - (((n+1).sqrt:ℝ)+1)/n ≤ ((lr n).card:ℝ)/n
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · intro n
    have b : ((lr n).card:ℝ) ≤ ((asc n).card:ℝ) := by exact_mod_cast (count_bounds n).1
    exact div_le_div_of_nonneg_right b (Nat.cast_nonneg n)

private theorem no_rise_after_square {n : ℕ} (hn : 0 < n) (square : IsSquare n) : ¬ rises n := by
  obtain ⟨r,rfl⟩ := square
  have rp := Nat.pos_of_mul_pos_right hn
  unfold rises
  rw [square_side rp]
  have ub := Nat.findGreatest_le (P := fun d => d ∣ r*r+1) (r*r+1).sqrt
  have bound : (r*r+1).sqrt < r+1 := Nat.sqrt_lt.mpr (by nlinarith)
  exact Nat.not_lt.mpr (ub.trans (by omega))

theorem runs_of_short_ascents
    (h : ∀ L : ℕ, 0<L → ∃ k : ℕ, 0<k ∧ ∀ j<L, rises (k+j)) :
    ∀ L : ℕ, 0<L → ∃ k : ℕ, ∀ j<L, isTerm (k+j) := by
  intro L _
  obtain ⟨k,hk,step⟩ := h (L+1) (by omega)
  refine ⟨k,fun j hj => (descent_iff (by omega : 0<k+j)).mpr ⟨step _ (by omega),?_⟩⟩
  intro square
  exact (no_rise_after_square (by omega) square) (by simpa [Nat.add_assoc] using step (j+1) (by omega))

end OMA.ShorterSide

namespace OMA.ShorterSide
open OMA.S_oeis_a385812

/-- A large prime cofactor makes its complementary factor the short side. -/
theorem short_of_prime_cofactor {b p : ℕ} (hb : 0 < b) (hp : p.Prime) (lt : b < p) :
    side (b*p) = b := by
  obtain ⟨_,_,ordered,prod⟩ := sides (Nat.mul_pos hb hp.pos)
  let s := side (b*p)
  let t := b*p/s
  change s ≤ t at ordered
  change s*t = b*p at prod
  have lo : b ≤ s := Nat.le_findGreatest (Nat.le_sqrt.mpr (Nat.mul_le_mul_left b lt.le))
    (dvd_mul_right b p)
  have div : p ∣ s*t := prod ▸ dvd_mul_left p b
  rcases hp.dvd_mul.mp div with ps | pt
  · have large := Nat.le_of_dvd (show 0<s from hb.trans_le lo) ps
    have bound := Nat.mul_le_mul large (large.trans ordered)
    have := Nat.mul_lt_mul_of_pos_right lt hp.pos
    omega
  · have large := Nat.le_of_dvd (hb.trans_le (lo.trans ordered)) pt
    have high : s*p ≤ b*p := (Nat.mul_le_mul_left s large).trans_eq prod
    exact le_antisymm (Nat.le_of_mul_le_mul_right high hp.pos) lo

/-- A special admissible family of linear forms suffices for the long-run conjecture.
Every form has value one at zero, so the family has no local prime obstruction. -/
theorem runs_from_prime_forms
    (forms : ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, m ≤ t ∧ ∀ d : ℕ, 1 ≤ d → d ≤ m →
      Nat.Prime (1+t*(m.factorial/d))) :
    ∀ L : ℕ, 0<L → ∃ k : ℕ, ∀ j<L, isTerm (k+j) := by
  apply runs_of_short_ascents
  intro L _
  let m := L+2
  obtain ⟨t,mt,primes⟩ := forms m (by dsimp [m]; omega)
  let k := 1+t*m.factorial
  have exactSide {j : ℕ} (hj : j≤L+1) : side (k+j) = j+1 := by
    let d := j+1
    have dm : d ≤ m := by dsimp [m,d]; omega
    have div := Nat.dvd_factorial (Nat.succ_pos j) dm
    have iden : d*(m.factorial/d)=m.factorial := Nat.mul_div_cancel' div
    have dF : d ≤ m.factorial := Nat.le_of_dvd (Nat.factorial_pos _) div
    have qpos : 1 ≤ m.factorial/d := Nat.div_pos dF (Nat.succ_pos j)
    let p := 1+t*(m.factorial/d)
    have dp : d < p := by
      dsimp [p]; have := Nat.mul_le_mul_left t qpos; omega
    have eq : k+j = d*p := by
      dsimp [k,p]; rw [Nat.mul_add, Nat.mul_comm d (t*_), Nat.mul_assoc, Nat.mul_comm _ d, iden]
      dsimp [d]; omega
    rw [eq]
    exact short_of_prime_cofactor (Nat.succ_pos j) (primes d (Nat.succ_pos j) dm) dp
  refine ⟨k,by dsimp [k]; omega,fun j hj => ?_⟩
  unfold rises
  rw [exactSide (by omega), Nat.add_assoc, exactSide (by omega)]
  omega

theorem every_large_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : isTerm p := by
  have short : side p = 1 := by simpa using
    (short_of_prime_cofactor (b := 1) (by decide) hp (by omega))
  obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
  have eq : 2*(r+1)=p+1 := by omega
  have ub : squarestSemiperimeter (p+1) ≤ 2+(r+1) := semi_le_pair (by omega) eq
  refine ⟨hp.pos,?_⟩
  rw [semi_formula hp.pos,short,Nat.div_one]
  omega

theorem enumerated_nonsquare (n : ℕ) : ¬ IsSquare (a n) := by
  have inf : (Set.ofPred isTerm).Infinite := by
    apply Set.infinite_iff_exists_gt.mpr
    intro M
    obtain ⟨p,hle,prime⟩ := Nat.exists_infinite_primes (M+5)
    exact ⟨p,every_large_prime prime (by omega),by omega⟩
  have term := Nat.nth_mem_of_infinite inf n
  change isTerm (a n) at term
  rintro ⟨r,eq⟩
  exact square_not_term r (eq ▸ term)

end OMA.ShorterSide

namespace OMA.ShorterSide
private abbrev cutoff (R n : ℕ) := Nat.findGreatest (fun d => d ∣ n) R

private theorem cutoff_reflect {R K : ℕ} (hR : 2≤R) (full : ∀ d, 1≤d → d≤R → d∣K)
    {n : ℕ} (hn : n≤K) : cutoff R (K-n) = cutoff R n := by
  have cmp (m : ℕ) : cutoff R m ≤ cutoff R (K-m) := by
    let d := cutoff R m
    have dp : 1 ≤ d := Nat.le_findGreatest (by omega : 1≤R) (one_dvd m)
    have hi : d ≤ R := Nat.findGreatest_le _
    have hd : d ∣ m := Nat.findGreatest_spec (P := fun a => a∣m) (by omega : 1≤R) (one_dvd m)
    exact Nat.le_findGreatest hi (Nat.dvd_sub (full d dp hi) hd)
  exact le_antisymm (by simpa [Nat.sub_sub_self hn] using cmp (K-n)) (cmp n)

private theorem cutoff_ne {R : ℕ} (hR : 2≤R) (n : ℕ) :
    cutoff R n ≠ cutoff R (n+1) := by
  intro eq
  let d := cutoff R n
  have hd (m : ℕ) : cutoff R m ∣ m :=
    Nat.findGreatest_spec (P := fun a => a∣m) (by omega : 1≤R) (one_dvd m)
  have a : d∣n := hd n
  have b : d∣n+1 := by change cutoff R n ∣ n+1; rw [eq]; exact hd (n+1)
  have unit : d∣1 := by simpa using Nat.dvd_sub b a
  have one : cutoff R n = 1 := Nat.dvd_one.mp unit
  by_cases even : 2∣n
  · have h : 2 ≤ cutoff R n := Nat.le_findGreatest hR even
    omega
  · have h : 2 ≤ cutoff R (n+1) := Nat.le_findGreatest hR (by omega : 2∣n+1)
    omega

/-- For every fixed cutoff, reflection pairs ascents and descents exactly on a complete period. -/
theorem half_per_period (R K : ℕ) (hR : 2≤R) (full : ∀ d, 1≤d → d≤R → d∣K) :
    2 * (Finset.univ.filter (fun i : Fin K => cutoff R i.val < cutoff R (i.val+1))).card = K := by
  classical
  let P := fun i : Fin K => cutoff R i.val < cutoff R (i.val+1)
  have flip (i : Fin K) : P i.rev ↔ ¬ P i := by
    have h := i.isLt
    change cutoff R (K-(i.val+1)) < cutoff R (K-(i.val+1)+1) ↔ ¬ cutoff R i.val < cutoff R (i.val+1)
    rw [show K-(i.val+1)+1=K-i.val by omega,cutoff_reflect hR full (by omega),cutoff_reflect hR full h.le]
    have := cutoff_ne hR i.val
    omega
  have equal : (Finset.univ.filter P).card = (Finset.univ.filter (fun i => ¬P i)).card := by
    apply Finset.card_bij (fun i _ => i.rev)
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hp
      exact (flip i).mp hp (Finset.mem_filter.mp hi).2
    · intro i _ j _ eq
      simpa using congrArg Fin.rev eq
    · intro j hj
      exact ⟨j.rev,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(flip j).mpr (Finset.mem_filter.mp hj).2⟩,Fin.rev_rev _⟩
  have all := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ, Fintype.card_fin] at all
  change 2*(Finset.univ.filter P).card=K
  omega

end OMA.ShorterSide

namespace OMA.R_oeis_a385812_R1
open OMA.S_oeis_a385812 OMA.ShorterSide Filter

/-- The short side of the most nearly square rectangle increases half the time. -/
def H1 : Prop :=
  let s := fun n : ℕ => Nat.findGreatest (fun d => d ∣ n) n.sqrt
  Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
    (fun n => s n < s (n+1))).card : ℝ) / N) atTop (𝓝 (1/2))

/-- Arbitrarily long consecutive runs of strictly increasing short sides. -/
def H2 : Prop :=
  let s := fun n : ℕ => Nat.findGreatest (fun d => d ∣ n) n.sqrt
  ∀ L : ℕ, 0<L → ∃ k : ℕ, 0<k ∧ ∀ j<L, s (k+j) < s (k+j+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385812.main := by
  intro h₁ h₂
  exact ⟨density_of_short_ascents h₁,runs_of_short_ascents h₂,enumerated_nonsquare⟩

end OMA.R_oeis_a385812_R1
