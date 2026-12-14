import OMAStatements.S_oeis_a088519
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OMA.S_oeis_a088519 Set Filter
open scoped BigOperators

namespace TwoGolombProof

abbrev ps := A
abbrev runEnd := B
def IsTwoGolomb (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ (∀ i, 1 ≤ i → 0 < a i) ∧
  ∀ n m, 1 ≤ n → runEnd a (n-1) < m → m ≤ runEnd a n → a m = n
lemma icc_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega
lemma ps_succ (a : ℕ → ℕ) (n : ℕ) : ps a (n+1) = ps a n + a (n+1) := by
  unfold ps A
  rw [icc_succ, Finset.sum_insert]
  · omega
  · simp
lemma e_succ (a : ℕ → ℕ) (n : ℕ) : runEnd a (n+1) = runEnd a n + ps a (n+1) := by
  unfold runEnd B
  rw [icc_succ, Finset.sum_insert]
  · exact Nat.add_comm (ps a (n+1)) (runEnd a n)
  · simp
@[simp] lemma ps_zero (a : ℕ → ℕ) : ps a 0 = 0 := by simp [ps, A]
@[simp] lemma ps_one (a : ℕ → ℕ) : ps a 1 = a 1 := by simp [ps, A]
@[simp] lemma e_zero (a : ℕ → ℕ) : runEnd a 0 = 0 := by simp [runEnd, B]
@[simp] lemma e_one (a : ℕ → ℕ) : runEnd a 1 = a 1 := by simp [runEnd, B, A]
lemma e_mono (a : ℕ → ℕ) : Monotone (runEnd a) :=
  monotone_nat_of_le_succ fun n => by rw [e_succ]; omega
lemma ps_mono (a : ℕ → ℕ) : Monotone (ps a) :=
  monotone_nat_of_le_succ fun n => by rw [ps_succ]; omega
lemma e_upper (a : ℕ → ℕ) (n : ℕ) : runEnd a n ≤ n * ps a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [e_succ, Nat.succ_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (ps_mono a (by omega)))) le_rfl
lemma e_lower (a : ℕ → ℕ) (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ n → 0 < a i) : n ≤ ps a n ∧ 2*n ≤ runEnd a n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hp, he⟩ := ih (fun i hi hil => h i hi (by omega))
    have ht := h (n+1) (by omega) (by omega)
    constructor
    · rw [ps_succ]; omega
    · rw [e_succ, ps_succ]
      by_cases hn : n = 0
      · subst n
        simp only [e_zero, ps_zero, Nat.zero_add]
        have hh := h 1 le_rfl le_rfl
        omega
      · omega
lemma e_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) : runEnd a n = runEnd b n := by
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  exact h i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans (Finset.mem_Icc.mp hk).2)

def choices (m : ℕ) (f : ℕ → ℕ) := (Finset.Icc 1 m).filter (fun n => m ≤ runEnd f n)
lemma mem_choices {m n : ℕ} {f : ℕ → ℕ} : n ∈ choices m f ↔ (1 ≤ n ∧ n ≤ m) ∧ m ≤ runEnd f n := by simp [choices]
def pick (m : ℕ) (f : ℕ → ℕ) : ℕ := if h : (choices m f).Nonempty then (choices m f).min' h else m
def tg (m : ℕ) : ℕ := if m ≤ 2 then max m 1 else pick m (fun i => if i < m then tg i else 1)
termination_by m
lemma tg_pos (m : ℕ) : 0 < tg m := by
  rw [tg]
  split
  · omega
  · unfold pick
    split
    · exact (mem_choices.mp (Finset.min'_mem _ _)).1.1
    · omega
lemma tg_small (m : ℕ) (hm : m ≤ 2) : tg m = max m 1 := by rw [tg, if_pos hm]
lemma tg_valid : IsTwoGolomb tg := by
  have h1 : tg 1 = 1 := by rw [tg_small 1 (by decide)]; decide
  have h2 : tg 2 = 2 := by rw [tg_small 2 (by decide)]; decide
  have he1 : runEnd tg 1 = 1 := by simpa using h1
  have he2 : runEnd tg 2 = 4 := by
    change runEnd tg (1+1) = 4
    rw [e_succ, ps_succ, ps_one, he1, h1, h2]
  refine ⟨h1, h2, fun i _ => tg_pos i, ?_⟩
  intro n m hn hlo hhi
  rcases le_or_gt m 2 with hm | hm
  · by_cases hh : n ≤ 2
    · interval_cases m <;> interval_cases n <;> simp_all
    · have hg := e_mono tg (show 2 ≤ n-1 by omega)
      omega
  let f := fun i => if i < m then tg i else 1
  have hcmp : ∀ j, j < m → runEnd f j = runEnd tg j := by
    intro j hj
    exact e_congr fun i _ hi => if_pos (hi.trans_lt hj)
  have hn' : n < m := by
    have hp := (e_lower tg (n-1) (fun i _ _ => tg_pos i)).2
    omega
  have ht : n ∈ choices m f := mem_choices.mpr ⟨⟨hn, hn'.le⟩, (hcmp n hn').symm ▸ hhi⟩
  have he : (choices m f).Nonempty := ⟨n, ht⟩
  have hh : (choices m f).min' he = n := by
    apply le_antisymm (Finset.min'_le _ _ ht)
    by_contra! hl
    have hb := e_mono f (show (choices m f).min' he ≤ n-1 by omega)
    have hs := (mem_choices.mp (Finset.min'_mem _ he)).2.trans hb
    rw [hcmp (n-1) (by omega)] at hs
    omega
  rw [tg, if_neg (not_le.mpr hm)]
  change pick m f = n
  rwa [pick, dif_pos he]
lemma e_ge {a : ℕ → ℕ} (ha : IsTwoGolomb a) (n : ℕ) : n ≤ runEnd a n := by
  have h := (e_lower a n (fun i hi _ => ha.2.2.1 i hi)).2
  omega
lemma e_eq {a : ℕ → ℕ} (ha : IsTwoGolomb a) {n : ℕ} (hn : 1 ≤ n) : a (runEnd a n) = n := by
  apply ha.2.2.2 n _ hn _ le_rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := (e_lower a (j+1) (fun i hi _ => ha.2.2.1 i hi)).1
  change runEnd a j < runEnd a (j+1)
  rw [e_succ]
  omega
lemma ps_run_step {a : ℕ → ℕ} (ha : IsTwoGolomb a) (n j : ℕ) (hj : j ≤ ps a (n+1)) :
    ps a (runEnd a n + j) = ps a (runEnd a n) + (n+1)*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, ps_succ, ih (by omega), Nat.mul_succ]
    have h := ha.2.2.2 (n+1) (runEnd a n+j+1) (by omega) (by simp) (by rw [e_succ]; omega)
    rw [h]
    omega
lemma ps_run_id {a : ℕ → ℕ} (ha : IsTwoGolomb a) (n : ℕ) :
    (ps a (runEnd a n) : ℝ) = n * (runEnd a n : ℝ) - ∑ i ∈ Finset.range n, (runEnd a i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ps_run_step ha n (ps a (n+1)) le_rfl
    rw [← e_succ] at h
    rw [h, Finset.sum_range_succ, e_succ]
    push_cast
    rw [ih]
    ring
lemma e_quad {a : ℕ → ℕ} (ha : IsTwoGolomb a) (n j : ℕ) (hj : j ≤ ps a (n+1)) :
    (runEnd a (runEnd a n+j):ℝ) = runEnd a (runEnd a n) + (j:ℝ)*ps a (runEnd a n) + (n+1:ℕ)*(j:ℝ)*(j+1)/2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : runEnd a n + (j+1) = runEnd a n+j+1 := by omega
    have he := e_succ a (runEnd a n+j)
    rw [← hs] at he
    rw [he, ps_run_step ha n (j+1) hj]
    push_cast
    rw [ih (by omega)]
    push_cast
    ring

noncomputable def s : ℝ := Real.sqrt 2 - 1
noncomputable def p : ℝ := s + 2
noncomputable def c : ℝ := (p + 1) ^ (1 / (p + 1))
noncomputable def b : ℝ := c ^ (-p)
noncomputable def q₀ : ℝ := (p - 1) / 2
noncomputable def q : ℝ := p * q₀
lemma sqrt_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
lemma p_gt : 2 < p := by unfold p s; nlinarith [sqrt_sq, Real.sqrt_nonneg 2]
lemma p_lt : p < 5/2 := by unfold p s; nlinarith [sqrt_sq, Real.sqrt_nonneg 2]
lemma s_pos : 0 < s := by linarith [p_gt, show p = s+2 from rfl]
lemma s_lt : s < 1 := by linarith [p_lt, show p = s+2 from rfl]
lemma ps_id : p*s = 1 := by unfold p s; nlinarith [sqrt_sq]
lemma p_id : p*(p-1) = p+1 := by unfold p s; nlinarith [sqrt_sq]
lemma p_pos : 0 < p := by linarith [p_gt]
lemma pp : 0 < p-1 := by linarith [p_gt]
lemma p_plus : 0 < p+1 := by linarith [p_gt]
lemma q₀_pos : 0 < q₀ := by unfold q₀; linarith [p_gt]
lemma q₀_lt : q₀ < 1 := by unfold q₀; linarith [p_lt]
lemma sq₀ : s ≤ q₀ := by unfold q₀ p; linarith [s_lt]
lemma qq : p-1 ≤ q := by unfold q q₀; nlinarith [mul_nonneg pp.le (show 0 ≤ p-2 by linarith [p_gt])]
lemma q_pos : 0 < q := mul_pos p_pos q₀_pos
lemma c_pos : 0 < c := Real.rpow_pos_of_pos p_plus _
lemma b_pos : 0 < b := Real.rpow_pos_of_pos c_pos _
lemma b_id : b * (p+1) = c := by
  have hc : c ^ (p+1) = p+1 := by
    unfold c
    rw [← Real.rpow_mul p_plus.le, one_div_mul_cancel p_plus.ne', Real.rpow_one]
  unfold b
  rw [← hc, ← Real.rpow_add c_pos, show -p + (p+1) = 1 by ring, Real.rpow_one]
noncomputable def G (x : ℝ) := b * x ^ p
noncomputable def D (x : ℝ) := b * p * x ^ (p-1)
noncomputable def H (x : ℝ) := c * x ^ s
noncomputable def J (x : ℝ) := c*s * x ^ (s-1)
noncomputable def I (x : ℝ) := (b / (p+1)) * x ^ (p+1)
lemma G_H {x : ℝ} (hx : 0 ≤ x) : G (H x) = x := by
  unfold G H b
  rw [Real.mul_rpow c_pos.le (Real.rpow_nonneg hx _), ← Real.rpow_mul hx, mul_comm s p,
    ps_id, Real.rpow_one, ← mul_assoc, ← Real.rpow_add c_pos, neg_add_cancel, Real.rpow_zero, one_mul]
lemma H_G {x : ℝ} (hx : 0 ≤ x) : H (G x) = x := by
  unfold G H b
  rw [Real.mul_rpow (Real.rpow_nonneg c_pos.le _) (Real.rpow_nonneg hx _),
    ← Real.rpow_mul hx, ps_id, Real.rpow_one, ← Real.rpow_mul c_pos.le, neg_mul, ps_id,
    Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ c_pos.ne', one_mul]
lemma dG {x : ℝ} (hx : 0 < x) : HasDerivAt G (D x) x := by
  unfold G D
  rw [mul_assoc]
  exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul b
lemma dD {x : ℝ} (hx : 0 < x) : HasDerivAt D (H x) x := by
  have h : p - 1 - 1 = s := by unfold p; ring
  have hh : b*p*((p-1)*x^(p-1-1)) = H x := by rw [h, H, ← b_id, ← p_id]; ring
  rw [← hh]
  exact (Real.hasDerivAt_rpow_const (p := p-1) (Or.inl hx.ne')).const_mul (b*p)
lemma dH {x : ℝ} (hx : 0 < x) : HasDerivAt H (J x) x := by
  unfold H J
  rw [mul_assoc]
  exact (Real.hasDerivAt_rpow_const (p := s) (Or.inl hx.ne')).const_mul c
lemma dI {x : ℝ} (hx : 0 < x) : HasDerivAt I (G x) x := by
  have hh : b / (p+1) * (p+1) = b := div_mul_cancel₀ _ p_plus.ne'
  unfold I G
  simpa only [show p+1-1 = p by ring, ← mul_assoc, hh] using
    (Real.hasDerivAt_rpow_const (p := p+1) (Or.inl hx.ne')).const_mul (b/(p+1))
lemma D_G {x : ℝ} (hx : 0 < x) : D (G x) = x * G x - I x := by
  have hG : 0 < G x := mul_pos b_pos (Real.rpow_pos_of_pos hx _)
  have he : p-1 = s+1 := by unfold p; ring
  have hD : (p-1) * D (G x) = H (G x) * G x := by
    unfold D H
    rw [he, Real.rpow_add hG, Real.rpow_one]
    calc
      _ = b * (p*(p-1)) * ((G x)^s * G x) := by rw [he]; ring
      _ = _ := by rw [p_id, b_id]; ring
  rw [H_G hx.le] at hD
  have hi : (p+1) * I x = x * G x := by
    unfold I G
    rw [Real.rpow_add hx, Real.rpow_one]
    field_simp [p_plus.ne']
  have hr : 1/(p-1) = p/(p+1) := (div_eq_div_iff pp.ne' p_plus.ne').2 (by nlinarith [p_id])
  calc
    D (G x) = (x * G x)*(1/(p-1)) := by
      rw [one_div, ← div_eq_mul_inv]
      exact (eq_div_iff pp.ne').2 (by linarith)
    _ = x * G x - I x := by
      rw [hr, (eq_div_iff p_plus.ne').2 (by linarith : I x * (p+1) = x*G x)]
      field_simp [p_plus.ne']
      ring
lemma mv {f d : ℝ → ℝ} {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hd : ∀ z > 0, HasDerivAt f (d z) z) : ∃ z ∈ Ioo x y, f y - f x = (y-x) * d z := by
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f d hxy
    (fun w hw => (hd w (hx.trans_le hw.1)).continuousAt.continuousWithinAt)
    (fun w hw => hd w (hx.trans hw.1))
  exact ⟨z, hz, by rw [eq_comm, mul_comm]; exact (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he⟩
lemma mv_abs {f d : ℝ → ℝ} {x y K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : ∀ z > 0, HasDerivAt f (d z) z)
    (hK : ∀ z ∈ uIcc x y, |d z| ≤ K) : |f y - f x| ≤ K * |y-x| := by
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z, hz, he⟩ := mv hx h hd
    rw [he, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK z (by rw [uIcc_of_le h.le]; exact ⟨hz.1.le, hz.2.le⟩)) (abs_nonneg _)
  · simp
  · obtain ⟨z, hz, he⟩ := mv hy h hd
    rw [abs_sub_comm (f y), abs_sub_comm y, he, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK z (by rw [uIcc_comm, uIcc_of_le h.le]; exact ⟨hz.1.le, hz.2.le⟩)) (abs_nonneg _)
lemma mono_D : MonotoneOn D (Ici 0) := by
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy pp.le) (mul_nonneg b_pos.le p_pos.le)
lemma mono_H : MonotoneOn H (Ici 0) := by
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy s_pos.le) c_pos.le
lemma anti_J : AntitoneOn J (Ioi 0) := by
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith [s_lt])) (mul_pos c_pos s_pos).le
lemma D_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ D x := mul_nonneg (mul_nonneg b_pos.le p_pos.le) (Real.rpow_nonneg hx _)
lemma H_pos {x : ℝ} (hx : 0 < x) : 0 < H x := mul_pos c_pos (Real.rpow_pos_of_pos hx _)
lemma G_pos {x : ℝ} (hx : 0 < x) : 0 < G x := mul_pos b_pos (Real.rpow_pos_of_pos hx _)
lemma sub_linear {f d : ℝ → ℝ} {K x : ℝ} (h : HasDerivAt f (d x) x) :
    HasDerivAt (fun t => f t - K*t) (d x-K) x := by
  simpa only [id, mul_one, Pi.sub_def] using h.sub ((hasDerivAt_id x).const_mul K)
lemma osc {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) {a b x y : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x-f y| ≤ f b-f a := by
  have h1 := hf ha (ha.trans hx.1) hx.1
  have h2 := hf ha (ha.trans hy.1) hy.1
  have h3 := hf (ha.trans hx.1) (ha.trans (hx.1.trans hx.2)) hx.2
  have h4 := hf (ha.trans hy.1) (ha.trans (hy.1.trans hy.2)) hy.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
lemma uinside {a b x y t : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : t ∈ uIcc x y) : t ∈ Icc a b :=
  ⟨(le_min hx.1 hy.1).trans ht.1, ht.2.trans (max_le hx.2 hy.2)⟩
lemma osc_u {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ uIcc x y) : |f t-f x| ≤ |f y-f x| := by
  rcases le_total x y with h|h
  · rw [uIcc_of_le h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr (hf hx hy h))]
    exact osc hf hx ht ⟨le_rfl,h⟩
  · rw [uIcc_of_ge h] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr (hf hy hx h)), neg_sub]
    exact osc hf hy ht ⟨h,le_rfl⟩
lemma midpoint {x : ℝ} (hx : 0 < x) : |I (x+1)-I x-G (x+1/2)| ≤ D (x+1)-D x := by
  let z := x+1/2
  let f := fun y => I y - G z*(y-z) - D z*(y-z)^2/2
  have hz : z ∈ Icc x (x+1) := by constructor <;> dsimp [z] <;> linarith
  have hd : ∀ y > 0, HasDerivAt f (G y-G z-D z*(y-z)) y := by
    intro y hy
    have h := ((dI hy).sub (((hasDerivAt_id y).sub_const z).const_mul (G z))).sub
      (((((hasDerivAt_id y).sub_const z).pow 2).const_mul (D z)).div_const 2)
    have hh : D z*(2*(y-z))/2 = D z*(y-z) := by ring
    dsimp only [f]
    simpa only [Pi.sub_def, Pi.pow_apply, id, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, hh] using h
  have hm := mv_abs hx (show 0 < x+1 by linarith) hd (K := D (x+1)-D x) (by
    intro y hy
    rw [uIcc_of_le (show x≤x+1 by linarith)] at hy
    let g := fun t => G t - D z*t
    have hh := mv_abs (f := g) (d := fun t => D t-D z) (hx.trans_le hz.1)
      (hx.trans_le hy.1) (fun _ ht => sub_linear (dG ht))
      (K := D (x+1)-D x) (fun _ ht => osc mono_D hx.le (uinside hz hy ht) hz)
    have hdiff : |y-z| ≤ 1 := abs_le.mpr ⟨by dsimp [z]; linarith [hy.1], by dsimp [z]; linarith [hy.2]⟩
    calc
      _ = |g y-g z| := by dsimp [g]; congr 1; ring
      _ ≤ (D (x+1)-D x)*|y-z| := hh
      _ ≤ _ := by
        have hnon := sub_nonneg.mpr (mono_D hx.le (show 0 ≤ x+1 by linarith) (by linarith))
        simpa using mul_le_mul_of_nonneg_left hdiff hnon)
  have he : f (x+1)-f x = I (x+1)-I x-G z := by dsimp [f,z]; ring
  rw [he, show x+1-x = 1 by ring, abs_one, mul_one] at hm
  exact hm
noncomputable def del (L : ℝ) (f : ℝ → ℝ) (z : ℝ) := f (z+L)-f z
lemma d_del {L : ℝ} (hL : 0 ≤ L) {f d : ℝ → ℝ} (hf : ∀ {t : ℝ}, 0 < t → HasDerivAt f (d t) t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (del L f) (del L d t) t := by
  have hh := ((hf (add_pos_of_pos_of_nonneg ht hL)).comp t ((hasDerivAt_id t).add_const L)).sub (hf ht)
  unfold del
  simpa only [Function.comp_def, id, Pi.sub_def, mul_one] using hh
lemma mv_del {f d : ℝ → ℝ} {x L : ℝ} (hx : 0 < x) (hL : 0 < L)
    (hd : ∀ z > 0, HasDerivAt f (d z) z) : ∃ z ∈ Ioo x (x+L), del L f x = L * d z := by
  simpa only [del, add_sub_cancel_left] using mv hx (lt_add_of_pos_right x hL) hd
lemma third_lower {x L y : ℝ} (hx : 0 < x) (hL : 0 < L) (hy : x+3*L ≤ y) :
    L^3 * J y ≤ G (x+3*L) - 3*G (x+2*L) + 3*G (x+L) - G x := by
  obtain ⟨u, hu, he⟩ := mv_del hx hL (fun z hz => d_del hL.le (d_del hL.le dG) hz)
  have hu0 : 0 < u := hx.trans hu.1
  obtain ⟨v, hv, hv'⟩ := mv_del hu0 hL (fun z hz => d_del hL.le dD hz)
  have hv0 : 0 < v := hu0.trans hv.1
  obtain ⟨w, hw, hw'⟩ := mv_del hv0 hL (fun z hz => dH hz)
  have he' : del L (del L (del L G)) x = L^3 * J w := by rw [he, hv', hw']; ring
  have hw0 := hv0.trans hw.1
  have hle : J y ≤ J w := anti_J hw0 (by change 0<y; linarith) (by linarith [hu.2,hv.2,hw.2])
  calc
    _ ≤ L^3 * J w := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by rw [← he']; simp only [del]; ring_nf
lemma twice_mv {x : ℝ} (hx : 0 < x) : ∃ z ∈ Ioo x (x+2), del 1 (del 1 G) x = H z := by
  obtain ⟨u, hu, he⟩ := mv_del hx (by norm_num : 0<(1:ℝ)) (fun _ hz => d_del (by norm_num : 0≤(1:ℝ)) dG hz)
  obtain ⟨z, hz, hz'⟩ := mv_del (hx.trans hu.1) (by norm_num : 0<(1:ℝ)) (fun _ ht => dD ht)
  exact ⟨z, ⟨hu.1.trans hz.1, by linarith [hu.2,hz.2]⟩, by rw [he, hz']; ring⟩

lemma abs_diff (x y : ℝ) : |x-y| ≤ |x|+|y| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
def Big (w : ℕ → ℝ) (r : ℝ) : Prop := ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, |w n| ≤ K*(n:ℝ)^r
lemma big_mono {f : ℕ → ℝ} {r t : ℝ} (h : Big f r) (hrt : r ≤ t) : Big f t := by
  obtain ⟨K, hK, hf⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [hf, eventually_ge_atTop (1:ℕ)] with n hn hx
  exact hn.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) hrt) hK.le)
lemma big_add {f g : ℕ → ℝ} {r : ℝ} (h : Big f r) (hg : Big g r) : Big (fun n => f n + g n) r := by
  obtain ⟨K, hK, hf⟩ := h
  obtain ⟨L, hL, hg⟩ := hg
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [hf,hg] with n hn hm
  exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add hn hm)
lemma big_neg {f : ℕ → ℝ} {r : ℝ} (h : Big f r) : Big (fun n => -f n) r := by
  obtain ⟨K, hK, hf⟩ := h
  exact ⟨K,hK,hf.mono fun n hn => by simpa only [abs_neg] using hn⟩
lemma big_sub {f g : ℕ → ℝ} {r : ℝ} (h : Big f r) (hg : Big g r) : Big (fun n => f n - g n) r := by
  simpa only [sub_eq_add_neg] using big_add h (big_neg hg)
lemma big_scale {f : ℕ → ℝ} {r K : ℝ} (h : Big f r) (hK : 0 < K) : Big (fun n => K * f n) r := by
  obtain ⟨L,hL,hh⟩ := h
  refine ⟨K*L,by positivity,hh.mono fun n hn => ?_⟩
  rw [abs_mul, abs_of_pos hK, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn hK.le
lemma pow_unbounded {r : ℝ} (hr : 0 < r) (K : ℝ) : ∀ᶠ n : ℕ in atTop, K ≤ (n:ℝ)^r :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop (eventually_ge_atTop K)
lemma floor_scale {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : ∀ᶠ n : ℕ in atTop,
    ((n:ℝ)^r)/2 ≤ (⌊(n:ℝ)^r⌋₊ : ℝ) ∧ ⌊(n:ℝ)^r⌋₊ ≤ n ∧ (⌊(n:ℝ)^r⌋₊ : ℝ) ≤ (n:ℝ)^r := by
  filter_upwards [pow_unbounded hr 2, eventually_ge_atTop (1:ℕ)] with n hn h1
  have hf := Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^r)
  have hl := Nat.lt_floor_add_one ((n:ℝ)^r)
  have he : (n:ℝ)^r ≤ n := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) hr').trans_eq (Real.rpow_one _)
  exact ⟨by linarith, by exact_mod_cast hf.trans he, hf⟩
lemma diff_rec {F W : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (hF : ∀ j ≥ n, F (j+1)-F j = W (j+1)) (hW : ∀ j ≥ n, |W (j+1)-W j| ≤ M) (k : ℕ) :
    |W (n+k)-W n| ≤ M*k ∧ |F (n+k)-F n-(k:ℝ)*W n| ≤ M*((k:ℝ)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : |W (n+k+1)-W n| ≤ M*(k+1:ℕ) := by
      have he : W (n+k+1)-W n = (W (n+k+1)-W (n+k))+(W (n+k)-W n) := by ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith [hW (n+k) (by omega),ih.1]
    refine ⟨h1, ?_⟩
    have he : F (n+(k+1))-F n-((k+1:ℕ):ℝ)*W n = (F (n+k)-F n-(k:ℝ)*W n)+(W (n+k+1)-W n) := by
      rw [show n+(k+1) = n+k+1 by omega, Nat.cast_succ]
      linarith [hF (n+k) (by omega)]
    rw [he]
    refine (abs_add_le _ _).trans ?_
    push_cast at h1 ⊢
    nlinarith [ih.2, mul_nonneg hM (Nat.cast_nonneg (α:=ℝ) k)]
lemma big_slope {F W : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hf : Big F (r+r))
    (hF : ∀ᶠ j in atTop, F (j+1)-F j = W (j+1))
    (hW : ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, |W (j+1)-W j| ≤ M) : Big W r := by
  obtain ⟨M, hM, hm⟩ := hW
  obtain ⟨K, hK, hk⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hF.and hm).and hk)
  let L := K*(2^(r+r)+1)+M
  refine ⟨2*L, by dsimp [L]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1:ℕ), floor_scale hr hr'] with n hn hn1 hfloor
  let k := ⌊(n:ℝ)^r⌋₊
  have hd := (diff_rec hM.le n (fun j hj => (hN j (hn.trans hj)).1.1)
    (fun j hj => (hN j (hn.trans hj)).1.2) k).2
  have hf0 := (hN n hn).2
  have hf1 := (hN (n+k) (by omega)).2
  have hk0 : k ≤ n := hfloor.2.1
  have hkn : n+k ≤ 2*n := by omega
  have hz : 0 < (n:ℝ)^r := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  have hprod : (n:ℝ)^(r+r) = ((n:ℝ)^r)^2 := by rw [Real.rpow_add (by exact_mod_cast hn1 : 0 < (n:ℝ)), pow_two]
  have h1 : |F (n+k)| ≤ K * 2^(r+r) * (n:ℝ)^(r+r) := by
    refine hf1.trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkn) (by positivity)) hK.le
  have h2 : M*((k:ℝ)^2) ≤ M * (n:ℝ)^(r+r) := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfloor.2.2 _) hM.le
  have he : (k:ℝ)*|W n| ≤ L * (n:ℝ)^(r+r) := by
    have ht := abs_diff (F (n+k)-F n) (F (n+k)-F n-(k:ℝ)*W n)
    rw [show F (n+k)-F n - (F (n+k)-F n-(k:ℝ)*W n) = (k:ℝ)*W n by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at ht
    have ht' := abs_diff (F (n+k)) (F n)
    dsimp [L]
    linarith [mul_assoc K (2^(r+r)) ((n:ℝ)^(r+r))]
  have hk' := mul_le_mul_of_nonneg_right hfloor.1 (abs_nonneg (W n))
  rw [hprod] at he
  apply le_of_mul_le_mul_left _ hz
  nlinarith only [he, hk']

noncomputable def F (a : ℕ → ℕ) (n : ℕ) := (runEnd a n : ℝ) - G ((n:ℝ)+1/2)
noncomputable def W (a : ℕ → ℕ) (n : ℕ) := (ps a n : ℝ) - (G ((n:ℝ)+1/2)-G ((n:ℝ)-1/2))
noncomputable def S (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, F a i
def Close (a : ℕ → ℕ) : Prop := ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, |(a n:ℝ)-H n| ≤ K
lemma end_close {a : ℕ → ℕ} (ha : IsTwoGolomb a) (hc : Close a) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, |H (runEnd a n) - ((n:ℝ)+1/2)| ≤ K := by
  obtain ⟨K,hK,hc⟩ := hc
  obtain ⟨N,hn⟩ := eventually_atTop.mp hc
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1:ℕ)] with n hN h1
  have h := hn (runEnd a n) (hN.trans (e_ge ha n))
  rw [e_eq ha h1, abs_sub_comm] at h
  have hh := abs_sub_le (H (runEnd a n)) (n:ℝ) ((n:ℝ)+1/2)
  rw [show (n:ℝ)-((n:ℝ)+1/2) = -(1/2) by ring, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hh
  linarith
lemma big_F {a : ℕ → ℕ} (ha : IsTwoGolomb a) (hc : Close a) : Big (F a) (p-1) := by
  obtain ⟨K,hK,hc⟩ := end_close ha hc
  let L := K+2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨b*p*L^(p-1)*K, mul_pos (mul_pos (mul_pos b_pos p_pos) (Real.rpow_pos_of_pos hL _)) hK, ?_⟩
  filter_upwards [hc,eventually_ge_atTop (1:ℕ)] with n hn h1
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  let x := (n:ℝ)+1/2
  let y := H (runEnd a n)
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := H_pos (by have hh := e_ge ha n; exact_mod_cast (show 0 < runEnd a n by omega))
  have h1x : x ≤ L*n := by dsimp [x,L]; nlinarith [mul_nonneg hK.le (show 0 ≤ (n:ℝ)-1 by linarith)]
  have h1y : y ≤ L*n := by have hh := (abs_le.mp hn).2; dsimp [x,L,y] at *; nlinarith [mul_nonneg hK.le (show 0 ≤ (n:ℝ)-1 by linarith)]
  have hm := mv_abs hx hy (fun _ ht => dG ht) (K := b*p*(L*n)^(p-1)) (by
    intro t ht
    have hh := uinside (show x∈Icc 0 (L*n) from ⟨hx.le,h1x⟩) ⟨hy.le,h1y⟩ ht
    rw [abs_of_nonneg (D_nonneg hh.1)]
    exact mono_D hh.1 (hh.1.trans hh.2) hh.2)
  change |(runEnd a n:ℝ)-G x| ≤ _
  change |G (H (runEnd a n))-G x| ≤ _ at hm
  rw [G_H (by positivity : 0 ≤ (runEnd a n:ℝ))] at hm
  have hkn : 0 ≤ b*p*(L*n)^(p-1) := mul_nonneg (mul_pos b_pos p_pos).le (Real.rpow_nonneg (by positivity) _)
  have hh := hm.trans (mul_le_mul_of_nonneg_left hn hkn)
  rw [Real.mul_rpow hL.le (Nat.cast_nonneg n)] at hh
  linarith only [hh]
lemma scale_B {a : ℕ → ℕ} (hf : Big (F a) (p-1)) : ∃ L > 0, ∀ᶠ n : ℕ in atTop,
    (b/2)*(n:ℝ)^p ≤ (runEnd a n:ℝ) ∧ (runEnd a n:ℝ) + 1 ≤ L*(n:ℝ)^p := by
  obtain ⟨K,hK,hf⟩ := hf
  let L := b*2^p+(K+1)
  refine ⟨L,by dsimp [L]; have := b_pos; positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (2*K/b)
  filter_upwards [hf,eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n hn hnN hn1
  have hn1' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hnr : 0 < (n:ℝ) := by linarith
  have hK' : K ≤ (b/2)*n := by
    have h1 := hN.le.trans (show (N:ℝ) ≤ n by exact_mod_cast hnN)
    rw [div_le_iff₀ b_pos] at h1
    linarith
  have hmul : (n:ℝ)*(n:ℝ)^(p-1) = (n:ℝ)^p := by
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hnr, show 1+(p-1)=p by ring]
  have hgne : b*(n:ℝ)^p ≤ G ((n:ℝ)+1/2) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnr.le (by linarith) p_pos.le) b_pos.le
  have hgle : G ((n:ℝ)+1/2) ≤ b*2^p*(n:ℝ)^p := by
    rw [G,mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ)≤2) hnr.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) p_pos.le) b_pos.le
  unfold F at hn
  have herr := mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hnr.le (p-1))
  rw [mul_assoc,hmul] at herr
  have hpow := Real.rpow_le_rpow_of_exponent_le hn1' (show p-1 ≤ p by linarith)
  have hone : 1 ≤ (n:ℝ)^p := by simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hn1' p_pos.le
  have hh := abs_le.mp hn
  constructor
  · linarith
  · dsimp [L]
    rw [add_mul,add_mul,one_mul]
    linarith [mul_le_mul_of_nonneg_left hpow hK.le]
lemma W_jump {a : ℕ → ℕ} (hc : Close a) : ∃ M : ℝ, 0<M ∧ ∀ᶠ n : ℕ in atTop, |W a (n+1)-W a n|≤M := by
  obtain ⟨K,hK,hc⟩ := hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  refine ⟨K+2*(c*s),by linarith [mul_pos c_pos s_pos],?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with n hn hn2
  have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨z,hz,he⟩ := twice_mv (show 0<(n:ℝ)-1/2 by linarith)
  have he' : G ((n:ℝ)+1+1/2) - G ((n:ℝ)+1-1/2) - (G ((n:ℝ)+1/2) - G ((n:ℝ)-1/2)) = H z := by
    simp only [del] at he
    ring_nf at he ⊢
    exact he
  have ht := mv_abs (f := H) (d := J) (x := (n:ℝ)+1) (y := z) (by linarith)
    (by linarith [hz.1]) (fun _ ht => dH ht) (K := c*s) (by
     intro t ht
     have hl : 1 ≤ t := (le_min (by linarith) (by linarith [hz.1])).trans ht.1
     have hh := anti_J (by norm_num : (1:ℝ) ∈ Ioi 0) (by change 0<t; linarith) hl
     unfold J at *
     rw [Real.one_rpow, mul_one] at hh
     rw [abs_of_nonneg (mul_nonneg (mul_pos c_pos s_pos).le (Real.rpow_nonneg (by linarith) _))]
     exact hh)
  have hes : |z-((n:ℝ)+1)| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hud := ht.trans (mul_le_mul_of_nonneg_left hes (mul_pos c_pos s_pos).le)
  have heq : W a (n+1)-W a n = ((a (n+1):ℝ)-H ((n:ℝ)+1)) - (H z-H ((n:ℝ)+1)) := by
    simp only [W,ps_succ,Nat.cast_add,Nat.cast_one]
    linarith
  have h := hN (n+1) (by omega)
  push_cast at h
  rw [heq]
  exact (abs_diff _ _).trans (add_le_add h (by linarith))
lemma big_A {a : ℕ → ℕ} (hf : Big (F a) (p-1)) (hc : Close a) : Big (fun n => (ps a n:ℝ)-D n) q₀ := by
  have hw : Big (W a) q₀ := by
    apply big_slope q₀_pos q₀_lt.le (by convert hf using 1; unfold q₀; ring) _ (W_jump hc)
    apply Eventually.of_forall
    intro n
    simp only [F, W, e_succ, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hb : Big (fun n : ℕ => G ((n:ℝ)+1/2)-G ((n:ℝ)-1/2)-D n) s := by
    refine ⟨c*2^s,mul_pos c_pos (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    obtain ⟨z,hz,he⟩ := mv (show 0<(n:ℝ)-1/2 by linarith) (show (n:ℝ)-1/2 < n+1/2 by linarith) (fun _ ht => dG ht)
    rw [show (n:ℝ)+1/2-((n:ℝ)-1/2)=1 by ring,one_mul] at he
    rw [he]
    rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg n)]
    have ht := mv_abs (f := D) (d := H) (x := (n:ℝ)) (y := z) (by linarith) (by linarith [hz.1])
      (fun _ ht => dD ht) (K := H (2*(n:ℝ))) (by
        intro t ht
        have hh := uinside (show (n:ℝ)∈Icc 0 (2*(n:ℝ)) from ⟨by linarith,by linarith⟩)
          (show z∈Icc 0 (2*(n:ℝ)) from ⟨by linarith [hz.1],by linarith [hz.2]⟩) ht
        have ht0 : 0 ≤ H t := mul_nonneg c_pos.le (Real.rpow_nonneg hh.1 _)
        rw [abs_of_nonneg ht0]
        exact mono_H hh.1 (hh.1.trans hh.2) hh.2)
    exact ht.trans (by
      apply mul_le_of_le_one_right (mul_nonneg c_pos.le (Real.rpow_nonneg (by positivity) _))
      exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  convert big_add hw (big_mono hb sq₀) using 1
  funext n
  unfold W
  ring
lemma compose_A {a : ℕ → ℕ} (ha : IsTwoGolomb a) (hA : Big (fun n => (ps a n:ℝ)-D n) q₀)
    {L : ℝ} (hL : 0<L) (hB : ∀ᶠ n : ℕ in atTop, (runEnd a n:ℝ)+1 ≤ L*(n:ℝ)^p) :
    Big (fun n => (ps a (runEnd a n):ℝ)-D (runEnd a n)) q := by
  obtain ⟨K,hK,hA⟩ := hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  refine ⟨K*L^q₀, mul_pos hK (Real.rpow_pos_of_pos hL _), ?_⟩
  filter_upwards [hB,eventually_ge_atTop N] with n hn hnN
  apply (hN _ (hnN.trans (e_ge ha n))).trans
  rw [q,Real.rpow_mul (Nat.cast_nonneg n),mul_assoc,← Real.mul_rpow hL.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) q₀_pos.le) hK.le
noncomputable def R (n : ℕ) := I n - ∑ k ∈ Finset.range n, G ((k:ℝ)+1/2)
lemma R_bound (n : ℕ) : |R (n+1)| ≤ |R 1| + D ((n+1:ℕ):ℝ)-D 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have he : R (n+1+1)-R (n+1) = I ((n+1:ℕ)+1)-I (n+1:ℕ)-G ((n+1:ℕ)+1/2) := by
      simp only [R,Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      ring
    have hh := midpoint (x := (n+1:ℕ)) (by positivity)
    have ht := abs_add_le (R (n+1+1)-R (n+1)) (R (n+1))
    rw [sub_add_cancel,he] at ht
    push_cast at hh ht ih ⊢
    linarith only [hh,ht,ih]
lemma big_R : Big R (p-1) := by
  refine ⟨|R 1|+b*p+1,by have := b_pos; have := p_pos; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : 1 ≤ (((j+1:ℕ):ℝ)) ^ (p-1) := by
    simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j) : (1:ℝ) ≤ ((j+1:ℕ):ℝ)) pp.le
  rw [add_mul,add_mul,one_mul]
  have h2 := R_bound j
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (R 1))
  unfold D at h2
  have hd := D_nonneg (by norm_num : (0:ℝ) ≤ 1)
  unfold D at hd
  linarith
lemma big_edge : Big (fun n : ℕ => I ((n:ℝ)+1/2)-I n-(1/2)*G ((n:ℝ)+1/2)) (p-1) := by
  refine ⟨b*p*2^(p-1),mul_pos (mul_pos b_pos p_pos) (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨u,hu,he⟩ := mv (show 0 < (n:ℝ) by linarith) (show (n:ℝ)<n+1/2 by linarith) (fun _ ht => dI ht)
  have hz : 0 < u := by linarith [hu.1]
  have ht := mv_abs hz (show 0<(n:ℝ)+1/2 by linarith) (fun _ ht => dG ht) (K := D (2*n)) (by
    intro t ht
    rw [uIcc_of_le hu.2.le] at ht
    have ht0 : 0 ≤ t := hz.le.trans ht.1
    rw [abs_of_nonneg (D_nonneg ht0)]
    exact mono_D ht0 (show 0 ≤ 2*(n:ℝ) by positivity) (by linarith [ht.2]))
  have h' : |((n:ℝ)+1/2)-u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hDn := D_nonneg (show 0 ≤ 2*(n:ℝ) by positivity)
  have hz' : |G ((n:ℝ)+1/2)-G u| ≤ D (2*n) := ht.trans (mul_le_of_le_one_right hDn h')
  rw [show (n:ℝ)+1/2-n=1/2 by ring] at he
  rw [he,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_sub_comm]
  have hh := mul_le_mul_of_nonneg_left hz' (by norm_num : (0:ℝ)≤1/2)
  have hhh : D (2*n) = b*p*2^(p-1)*(n:ℝ)^(p-1) := by
    unfold D
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg n)]
    ring
  rw [← hhh]
  linarith
lemma big_T {a : ℕ → ℕ} (ha : IsTwoGolomb a) (hc : Close a) (hf : Big (F a) (p-1)) :
    Big (fun n => D (runEnd a n)-D (G ((n:ℝ)+1/2))-((n:ℝ)+1/2)*F a n) (p-1) := by
  obtain ⟨K,hK,ht⟩ := end_close ha hc
  obtain ⟨L,hL,hf⟩ := hf
  refine ⟨K*L,by positivity,?_⟩
  filter_upwards [ht,hf,eventually_ge_atTop (1:ℕ)] with n hn hfn hn1
  let x := (n:ℝ)+1/2
  have hx : 0 < x := by positivity
  have hy : 0 < (runEnd a n:ℝ) := by have hh := e_ge ha n; exact_mod_cast (show 0 < runEnd a n by omega)
  have hm := mv_abs (f := fun t => D t-x*t) (d := fun t => H t-x)
    (G_pos hx) hy (fun _ ht => sub_linear (dD ht)) (K := K) (by
      intro t ht
      have he := osc_u mono_H (G_pos hx).le hy.le ht
      rw [H_G hx.le] at he
      exact he.trans hn)
  change |(D (runEnd a n)-x*(runEnd a n))-(D (G x)-x*G x)| ≤ K*|F a n| at hm
  have he : (D (runEnd a n)-x*(runEnd a n))-(D (G x)-x*G x) = D (runEnd a n)-D (G x)-x*F a n := by unfold F; change _ = _ - x*((runEnd a n:ℝ)-G x); ring
  rw [he] at hm
  exact hm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfn hK.le)
lemma big_S {a : ℕ → ℕ} (ha : IsTwoGolomb a) (hc : Close a) (hf : Big (F a) (p-1))
    {L : ℝ} (hL : 0<L) (hB : ∀ᶠ n : ℕ in atTop, (runEnd a n:ℝ)+1 ≤ L*(n:ℝ)^p) : Big (S a) q := by
  have hA := compose_A ha (big_A hf hc) hL hB
  have ht := big_T ha hc hf
  have hmod := big_sub (big_sub (big_sub (big_add (big_mono big_R qq) (big_mono big_edge qq))
    (big_mono (big_scale hf (by norm_num : (0:ℝ)<1/2)) qq)) (big_mono ht qq)) hA
  convert hmod using 1
  funext n
  rw [ps_run_id ha, D_G (by positivity : 0 < (n:ℝ)+1/2)]
  unfold S R F
  rw [Finset.sum_sub_distrib]
  ring

lemma S_add (a : ℕ → ℕ) (n h : ℕ) : S a (n+h)-S a n = ∑ i ∈ Finset.range h, F a (n+i) := by
  rw [S, Finset.sum_range_add, S, add_sub_cancel_left]
lemma finite_lower {a : ℕ → ℕ} (ha : IsTwoGolomb a) (k h : ℕ) (hh : 0<h) (hl : 4*h ≤ ps a (k+1)) :
    (h:ℝ)^4 * J ((runEnd a (k+1):ℝ)+1) ≤
      -S a (runEnd a k) + 4*S a (runEnd a k+h) - 6*S a (runEnd a k+2*h) +
        4*S a (runEnd a k+3*h) - S a (runEnd a k+4*h) := by
  let x := runEnd a k
  let y := (runEnd a (k+1):ℝ)+1
  have hs : ∀ i ∈ Finset.range h,
      (h:ℝ)^3 * J y ≤ -(F a (x+3*h+i)-3*F a (x+2*h+i)+3*F a (x+h+i)-F a (x+i)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hxy : (x:ℝ)+i+1/2+3*h ≤ y := by
      dsimp [x,y]
      rw [e_succ]
      push_cast
      have hh : (4:ℝ)*h ≤ ps a (k+1) := by exact_mod_cast hl
      have hiii : (i:ℝ) < h := by exact_mod_cast hi'
      linarith
    have ht := third_lower (x := (x:ℝ)+i+1/2) (show 0 < (x:ℝ)+i+1/2 by positivity) (by exact_mod_cast hh : 0<(h:ℝ)) hxy
    unfold F
    rw [show x+3*h+i=x+(3*h+i) by omega,show x+2*h+i=x+(2*h+i) by omega,
      show x+h+i=x+(h+i) by omega]
    dsimp [x] at ht ⊢
    rw [e_quad ha k (3*h+i) (by omega),e_quad ha k (2*h+i) (by omega),
      e_quad ha k (h+i) (by omega),e_quad ha k i (by omega)]
    push_cast
    ring_nf at ht ⊢
    exact ht
  have ht := Finset.sum_le_sum hs
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at ht
  simp only [← S_add] at ht
  have h2 : x+h+h=x+2*h := by omega
  have h3 : x+2*h+h=x+3*h := by omega
  have h4 : x+3*h+h=x+4*h := by omega
  rw [h2,h3,h4] at ht
  change (h:ℝ)^4 * J y ≤ _
  dsimp [x] at ht
  nlinarith only [ht]
lemma power_gap : 0 < 3*(p-1)-p*q := by
  have hp : 0 < 6-p*p := by nlinarith [p_id,p_lt]
  unfold q q₀
  nlinarith [mul_pos pp hp]
lemma contradiction {a : ℕ → ℕ} (ha : IsTwoGolomb a) (hc : Close a) : False := by
  have hf := big_F ha hc
  obtain ⟨L,hL,hscale⟩ := scale_B hf
  obtain ⟨K,hK,hKS⟩ := big_S ha hc hf hL (hscale.mono fun _ hn => hn.2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hKS
  let M := b/32
  have hM : 0<M := by dsimp [M]; have := b_pos; positivity
  let P := M^4*(c*s)*L^(s-1)
  have hP : 0<P := mul_pos (mul_pos (pow_pos hM _) (mul_pos c_pos s_pos)) (Real.rpow_pos_of_pos hL _)
  let Q := 16*K*L^q
  have hev : ∀ᶠ r : ℕ in atTop, False := by
    filter_upwards [hscale, eventually_ge_atTop (N+1), eventually_ge_atTop (16:ℕ),
      pow_unbounded power_gap (Q/P+1)] with r hr hrN hr16 hrpow
    let k := r-1
    let h := ps a r / 8
    let x := runEnd a k
    let y := (runEnd a r:ℝ)+1
    have hk : k+1=r := by dsimp [k]; omega
    have hr0 : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
    have hp16 : 16 ≤ ps a r := hr16.trans (e_lower a r (fun i hi _ => ha.2.2.1 i hi)).1
    have hh : 0<h := by dsimp [h]; omega
    have hl : 4*h ≤ ps a r := by dsimp [h]; omega
    have hxN : N ≤ x := (show N ≤ k by dsimp [k]; omega).trans (e_ge ha k)
    have hcast : (ps a r:ℝ)/16 ≤ h := by
      have hh1 : ps a r ≤ 8*h+7 := by dsimp [h]; omega
      have hh2 : (ps a r:ℝ) ≤ 8*(h:ℝ)+7 := by exact_mod_cast hh1
      have hh3 : (16:ℝ) ≤ ps a r := by exact_mod_cast hp16
      linarith
    have hps : (b/2)*(r:ℝ)^(p-1) ≤ ps a r := by
      apply le_of_mul_le_mul_left _ hr0
      have hE : (runEnd a r:ℝ) ≤ (r:ℝ)*ps a r := by exact_mod_cast e_upper a r
      have ht : (r:ℝ)*(r:ℝ)^(p-1)=(r:ℝ)^p := by
        nth_rw 1 [← Real.rpow_one (r:ℝ)]
        rw [← Real.rpow_add hr0,show 1+(p-1)=p by ring]
      rw [← mul_assoc, mul_comm (r:ℝ) (b/2), mul_assoc, ht]
      exact hr.1.trans hE
    have hlo : M*(r:ℝ)^(p-1) ≤ h := by dsimp [M]; linarith
    have hS (j : ℕ) (hj : j ≤ 4) : |S a (x+j*h)| ≤ K*y^q := by
      have hj' : j*h ≤ ps a r := (Nat.mul_le_mul_right h hj).trans hl
      have hh' : x+j*h ≤ runEnd a r := by rw [← hk,e_succ]; dsimp [x]; simpa only [hk] using Nat.add_le_add_left hj' x
      apply (hN _ (by omega)).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by dsimp [y]; exact_mod_cast (show x+j*h≤runEnd a r+1 by omega)) q_pos.le) hK.le
    have ht := finite_lower ha k h hh (by rwa [hk])
    rw [hk] at ht
    change (h:ℝ)^4 * J y ≤ -S a x + 4*S a (x+h) - 6*S a (x+2*h) + 4*S a (x+3*h) - S a (x+4*h) at ht
    have h0 := abs_le.mp (by simpa using hS 0 (by decide) : |S a x|≤K*y^q)
    have h1 := abs_le.mp (by simpa using hS 1 (by decide) : |S a (x+h)|≤K*y^q)
    have h2 := abs_le.mp (hS 2 (by decide))
    have h3 := abs_le.mp (hS 3 (by decide))
    have h4 := abs_le.mp (hS 4 (by decide))
    have hup : (h:ℝ)^4 * J y ≤ Q*(r:ℝ)^(p*q) := by
      have hi : (h:ℝ)^4 * J y ≤ 16*K*y^q := by linarith only [ht,h0.1,h1.2,h2.1,h3.2,h4.1]
      apply hi.trans
      dsimp [Q]
      rw [mul_assoc (16*K), Real.rpow_mul hr0.le, ← Real.mul_rpow hL.le (Real.rpow_nonneg hr0.le _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by dsimp [y]; positivity) hr.2 q_pos.le) (by positivity)
    have hlow : P*(r:ℝ)^(3*(p-1)) ≤ (h:ℝ)^4 * J y := by
      have hy0 : 0<y := by dsimp [y]; positivity
      have hJ := anti_J (show y∈Ioi 0 from hy0) (show L*(r:ℝ)^p∈Ioi 0 from mul_pos hL (Real.rpow_pos_of_pos hr0 _)) hr.2
      have hm := mul_le_mul (pow_le_pow_left₀ (mul_pos hM (Real.rpow_pos_of_pos hr0 _)).le hlo 4) hJ
        (by unfold J; exact mul_nonneg (mul_pos c_pos s_pos).le (Real.rpow_nonneg (mul_pos hL (Real.rpow_pos_of_pos hr0 _)).le _)) (by positivity)
      apply hm.trans' _
      unfold J P
      rw [mul_pow, Real.mul_rpow hL.le (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le]
      have he : (((r:ℝ)^(p-1))^4) = (r:ℝ)^((p-1)*4) := by rw [Real.rpow_mul hr0.le]; norm_num
      rw [he]
      have he' : (p-1)*4+p*(s-1) = 3*(p-1) := by nlinarith [ps_id]
      rw [← he',Real.rpow_add hr0]
      ring_nf
      exact le_rfl
    have hcomb := hlow.trans hup
    have hpow : (r:ℝ)^(3*(p-1)) = (r:ℝ)^(3*(p-1)-p*q)*(r:ℝ)^(p*q) := by
      rw [← Real.rpow_add hr0,sub_add_cancel]
    rw [hpow, ← mul_assoc] at hcomb
    have hfin := le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hr0 _)
    have hbad := mul_le_mul_of_nonneg_left hrpow hP.le
    have heQ : P*(Q/P+1)=Q+P := by field_simp [hP.ne']
    rw [heQ] at hbad
    linarith
  exact hev.exists.choose_spec

end TwoGolombProof

open TwoGolombProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088519.main) := by
  intro h
  have hv : IsGolomb2 tg := ⟨tg_valid.1, tg_valid.2.1, tg_valid.2.2.2⟩
  obtain ⟨K, hK⟩ := (h tg hv).exists_pos
  apply TwoGolombProof.contradiction tg_valid
  refine ⟨K, hK.1, ?_⟩
  filter_upwards [hK.2.bound] with n hn
  have he : p+1=2+Real.sqrt 2 := by unfold p s; ring
  simpa [H, TwoGolombProof.c, he, s, OMA.S_oeis_a088519.c, Real.norm_eq_abs] using hn
