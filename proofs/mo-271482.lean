import OMAStatements.S_mo_271482
import Mathlib

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace OMA.Aux271482

noncomputable def V (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then g (2 * x) / 2 else (1 + g (2 * x - 1)) / 2

noncomputable def zz (x : ℝ) : ℝ := min (min |5 * x| |5 * x - 2|) |5 * x - 4|

noncomputable def Z (g : ℝ → ℝ) (x : ℝ) : ℝ := g (zz x)

noncomputable def G : ℕ → ℕ → ℝ → ℝ
  | _, 0 => fun x => max 0 (min x 1)
  | k, K + 1 => V^[k] (Z (G (k + 1) K))

def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + n

structure Good (g : ℝ → ℝ) (L : ℝ≥0) : Prop where
  bdd : ∀ x, 0 ≤ g x ∧ g x ≤ 1
  zero : g 0 = 0
  one : g 1 = 1
  lip : LipschitzWith L g

lemma zz_zero : zz 0 = 0 := by norm_num [zz]
lemma zz_one : zz 1 = 1 := by norm_num [zz, abs_of_pos]

lemma zz_lip : LipschitzWith 5 zz := by
  have h : ∀ c : ℝ, LipschitzWith 5 (fun x : ℝ => |5 * x - c|) := by
    intro c
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    calc abs (abs (5 * x - c) - abs (5 * y - c)) ≤ abs ((5 * x - c) - (5 * y - c)) :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = 5 * |x - y| := by
          rw [show (5 * x - c) - (5 * y - c) = 5 * (x - y) by ring, abs_mul]; norm_num
  have h0 : LipschitzWith 5 (fun x : ℝ => |5 * x|) := by simpa using h 0
  have := (h0.min (h 2)).min (h 4)
  unfold zz; simpa using this

lemma V_good {g : ℝ → ℝ} {L : ℝ≥0} (hg : Good g L) : Good (V g) L := by
  obtain ⟨hb, h0, h1, hl⟩ := hg
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · unfold V; split_ifs
    · have := hb (2 * x); constructor <;> linarith
    · have := hb (2 * x - 1); constructor <;> linarith
  · simp [V, h0]
  · norm_num [V, h1]
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have key : ∀ a b, dist (g a) (g b) ≤ L * dist a b := hl.dist_le_mul
    simp only [Real.dist_eq] at key ⊢
    have kx := key
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (le_of_not_ge hxy)
    unfold V
    rw [abs_sub_comm x y, abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
    have hL : (0:ℝ) ≤ L := L.2
    split_ifs with h1x h1y h1y
    · have := key (2 * x) (2 * y)
      have e : |2 * x - 2 * y| = 2 * (y - x) := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [e] at this
      rw [show g (2 * x) / 2 - g (2 * y) / 2 = (g (2 * x) - g (2 * y)) / 2 by ring, abs_div,
        abs_two]
      nlinarith
    · -- x ≤ 1/2 < y
      have a1 := key (2 * x) 1
      have a2 := key (2 * y - 1) 0
      rw [h1] at a1; rw [h0] at a2
      have e1 : |2 * x - 1| = 1 - 2 * x := by
        rw [abs_of_nonpos (by linarith)]; ring
      have e2 : |2 * y - 1 - 0| = 2 * y - 1 := by
        rw [sub_zero]; exact abs_of_nonneg (by linarith)
      rw [e1] at a1; rw [e2] at a2
      rw [show g (2 * x) / 2 - (1 + g (2 * y - 1)) / 2
          = ((g (2 * x) - 1) - (g (2 * y - 1) - 0)) / 2 by ring, abs_div, abs_two]
      have := abs_sub (g (2 * x) - 1) (g (2 * y - 1) - 0)
      nlinarith
    · exact absurd (h1y.trans' hxy) h1x
    · have := key (2 * x - 1) (2 * y - 1)
      have e : |2 * x - 1 - (2 * y - 1)| = 2 * (y - x) := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [e] at this
      rw [show (1 + g (2 * x - 1)) / 2 - (1 + g (2 * y - 1)) / 2
          = (g (2 * x - 1) - g (2 * y - 1)) / 2 by ring, abs_div, abs_two]
      nlinarith

lemma Z_good {g : ℝ → ℝ} {L : ℝ≥0} (hg : Good g L) : Good (Z g) (L * 5) := by
  obtain ⟨hb, h0, h1, hl⟩ := hg
  exact ⟨fun x => hb _, by simp [Z, zz_zero, h0], by simp [Z, zz_one, h1], hl.comp zz_lip⟩

lemma Viter_good {g : ℝ → ℝ} {L : ℝ≥0} (hg : Good g L) (k : ℕ) : Good (V^[k] g) L := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [Function.iterate_succ_apply']; exact V_good ih

lemma G_good (K : ℕ) : ∀ k, Good (G k K) (5 ^ K) := by
  induction K with
  | zero =>
    intro k
    refine ⟨fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, by simp [G],
      by simp [G], ?_⟩
    simpa [G] using (LipschitzWith.id.min_const (1:ℝ)).const_max (0:ℝ)
  | succ K ih =>
    intro k
    simp only [G]
    have := Viter_good (Z_good (ih (k + 1))) k
    rwa [pow_succ]


lemma V_close {g h : ℝ → ℝ} {ε : ℝ} (H : ∀ u, |g u - h u| ≤ ε) (x : ℝ) :
    |V g x - V h x| ≤ ε / 2 := by
  unfold V; split_ifs
  · rw [show g (2 * x) / 2 - h (2 * x) / 2 = (g (2 * x) - h (2 * x)) / 2 by ring, abs_div, abs_two]
    linarith [H (2 * x)]
  · rw [show (1 + g (2 * x - 1)) / 2 - (1 + h (2 * x - 1)) / 2 = (g (2 * x - 1) - h (2 * x - 1)) / 2
      by ring, abs_div, abs_two]
    linarith [H (2 * x - 1)]

lemma Viter_close {g h : ℝ → ℝ} {ε : ℝ} (H : ∀ u, |g u - h u| ≤ ε) (k : ℕ) (x : ℝ) :
    |V^[k] g x - V^[k] h x| ≤ (1 / 2) ^ k * ε := by
  induction k generalizing x with
  | zero => simpa using H x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := V_close ih x
    rw [pow_succ]; linarith

lemma G_step (K : ℕ) : ∀ k x, |G k (K + 1) x - G k K x| ≤ (1 / 2) ^ (k * K) * (1 / 2) ^ (tri K) := by
  induction K with
  | zero =>
    intro k x
    have a := (G_good 1 k).bdd x
    have b := (G_good 0 k).bdd x
    simp only [mul_zero, pow_zero, tri, one_mul]
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  | succ K ih =>
    intro k x
    have h1 : ∀ u, |Z (G (k + 1) (K + 1)) u - Z (G (k + 1) K) u|
        ≤ (1 / 2) ^ ((k + 1) * K) * (1 / 2) ^ (tri K) := fun u => ih (k + 1) (zz u)
    have := Viter_close h1 k x
    calc |G k (K + 1 + 1) x - G k (K + 1) x|
        ≤ (1 / 2) ^ k * ((1 / 2) ^ ((k + 1) * K) * (1 / 2) ^ (tri K)) := this
      _ = (1 / 2) ^ (k * (K + 1)) * (1 / 2) ^ (tri (K + 1)) := by
        simp only [tri, ← pow_add]; ring_nf

lemma G_step' (K k : ℕ) (x : ℝ) : |G k (K + 1) x - G k K x| ≤ (1 / 2) ^ (tri K) := by
  have := G_step K k x
  have h : (1 / 2 : ℝ) ^ (k * K) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0:ℝ) ≤ (1 / 2) ^ (tri K) := by positivity
  nlinarith

lemma tri_ge (K n : ℕ) : tri K + n ≤ tri (K + n) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : tri (K + (n + 1)) = tri (K + n) + (K + n) := rfl
    rw [e]
    rcases Nat.eq_zero_or_pos (K + n) with h | h
    · have hK : K = 0 := by omega
      have hn : n = 0 := by omega
      subst hK; subst hn; simp [tri]
    · omega

lemma step_geom (K n k : ℕ) (x : ℝ) :
    dist (G k (K + n) x) (G k (K + (n + 1)) x) ≤ (2 * (1 / 2) ^ (tri K)) * (1 / 2) ^ n := by
  rw [Real.dist_eq, abs_sub_comm, ← add_assoc]
  refine (G_step' (K + n) k x).trans ?_
  have := tri_ge K n
  calc (1 / 2 : ℝ) ^ tri (K + n) = 2 * (1 / 2) ^ (tri (K + n) + 1) := by rw [pow_succ]; ring
    _ ≤ 2 * (1 / 2) ^ (tri K + n) := by
        gcongr 2 * ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this
    _ = 2 * (1 / 2) ^ tri K * (1 / 2) ^ n := by rw [pow_add]; ring

lemma G_cauchy (k : ℕ) (x : ℝ) : CauchySeq (fun K => G k K x) := by
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (2 * (1 / 2) ^ (tri 0)) (by norm_num) fun n => ?_
  simpa using step_geom 0 n k x

noncomputable def F (k : ℕ) (x : ℝ) : ℝ := limUnder atTop (fun K => G k K x)

lemma F_tend (k : ℕ) (x : ℝ) : Tendsto (fun K => G k K x) atTop (𝓝 (F k x)) :=
  (G_cauchy k x).tendsto_limUnder

lemma F_err (k K : ℕ) (x : ℝ) : |G k K x - F k x| ≤ 4 * (1 / 2) ^ (tri K) := by
  have ht : Tendsto (fun n => G k (K + n) x) atTop (𝓝 (F k x)) :=
    (F_tend k x).comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
      (fun b => ⟨b, by omega⟩))
  have := dist_le_of_le_geometric_of_tendsto₀ (1 / 2 : ℝ) (2 * (1 / 2) ^ (tri K)) (by norm_num)
    (fun n => step_geom K n k x) ht
  rw [Real.dist_eq] at this
  simp only [add_zero] at this
  have e : (2 : ℝ) * (1 / 2) ^ tri K / (1 - 1 / 2) = 4 * (1 / 2) ^ tri K := by ring
  linarith


lemma F_bdd (k : ℕ) (x : ℝ) : 0 ≤ F k x ∧ F k x ≤ 1 :=
  ⟨ge_of_tendsto' (F_tend k x) (fun K => ((G_good K k).bdd x).1),
   le_of_tendsto' (F_tend k x) (fun K => ((G_good K k).bdd x).2)⟩

lemma F_zero (k : ℕ) : F k 0 = 0 := by
  have h : (fun K => G k K 0) = fun _ => (0:ℝ) := funext fun K => (G_good K k).zero
  have := F_tend k 0
  rw [h] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

lemma F_one (k : ℕ) : F k 1 = 1 := by
  have h : (fun K => G k K 1) = fun _ => (1:ℝ) := funext fun K => (G_good K k).one
  have := F_tend k 1
  rw [h] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

lemma F_mod (k K : ℕ) (x y : ℝ) :
    |F k x - F k y| ≤ 8 * (1 / 2) ^ (tri K) + 5 ^ K * |x - y| := by
  have a := F_err k K x
  have b := F_err k K y
  have c : |G k K x - G k K y| ≤ 5 ^ K * |x - y| := by
    have := (G_good K k).lip.dist_le_mul x y
    simpa [Real.dist_eq] using this
  calc |F k x - F k y| = |(G k K x - G k K y) - (G k K x - F k x) + (G k K y - F k y)| := by
        ring_nf
    _ ≤ |(G k K x - G k K y) - (G k K x - F k x)| + |G k K y - F k y| := abs_add_le _ _
    _ ≤ |G k K x - G k K y| + |G k K x - F k x| + |G k K y - F k y| := by
        gcongr; exact abs_sub _ _
    _ ≤ 8 * (1 / 2) ^ (tri K) + 5 ^ K * |x - y| := by linarith

lemma tri_pow (K : ℕ) : (1 / 2 : ℝ) ^ (tri K) ≤ 2 * (1 / 2) ^ K := by
  have := tri_ge 0 K
  simp only [zero_add, tri] at this
  calc (1 / 2 : ℝ) ^ tri K = 2 * (1 / 2) ^ (tri K + 1) := by rw [pow_succ]; ring
    _ ≤ 2 * (1 / 2) ^ K := by
        gcongr 2 * ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this

lemma F_cont (k : ℕ) : Continuous (F k) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 32 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h5 : (0:ℝ) < 5 ^ K := by positivity
  refine ⟨ε / 2 / 5 ^ K, by positivity, fun a ha => ?_⟩
  rw [Real.dist_eq] at ha ⊢
  have := F_mod k K a b
  have := tri_pow K
  have : 5 ^ K * |a - b| < ε / 2 := by
    rw [lt_div_iff₀ h5] at ha; linarith
  linarith

lemma V_tend {g : ℕ → ℝ → ℝ} {h : ℝ → ℝ} (H : ∀ u, Tendsto (fun n => g n u) atTop (𝓝 (h u)))
    (x : ℝ) : Tendsto (fun n => V (g n) x) atTop (𝓝 (V h x)) := by
  unfold V; split_ifs
  · exact (H _).div_const 2
  · exact ((H _).const_add 1).div_const 2

lemma Viter_tend {g : ℕ → ℝ → ℝ} {h : ℝ → ℝ} (H : ∀ u, Tendsto (fun n => g n u) atTop (𝓝 (h u)))
    (k : ℕ) (x : ℝ) : Tendsto (fun n => V^[k] (g n) x) atTop (𝓝 (V^[k] h x)) := by
  induction k generalizing x with
  | zero => simpa using H x
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact V_tend ih x

lemma F_rec (k : ℕ) (x : ℝ) : F k x = V^[k] (Z (F (k + 1))) x := by
  have h1 : Tendsto (fun K => G k (K + 1) x) atTop (𝓝 (F k x)) :=
    (F_tend k x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun K => G k (K + 1) x) atTop (𝓝 (V^[k] (Z (F (k + 1))) x)) := by
    have := Viter_tend (g := fun K => Z (G (k + 1) K)) (h := Z (F (k + 1)))
      (fun u => F_tend (k + 1) (zz u)) k x
    simpa [G] using this
  exact tendsto_nhds_unique h1 h2


open Set

def TV (S : Set ℝ) : Set ℝ := {x | (x ≤ 1 / 2 ∧ 2 * x ∈ S) ∨ (1 / 2 ≤ x ∧ 2 * x - 1 ∈ S)}

def TZ (b : Bool) (S : Set ℝ) : Set ℝ :=
  if b then {x | 3 / 5 ≤ x ∧ x ≤ 4 / 5 ∧ 4 - 5 * x ∈ S}
  else {x | 1 / 5 ≤ x ∧ x ≤ 2 / 5 ∧ 2 - 5 * x ∈ S}

def Sset (s : ℕ → Bool) : ℕ → ℕ → Set ℝ
  | _, 0 => Icc 0 1
  | k, K + 1 => TV^[k] (TZ (s k) (Sset s (k + 1) K))

lemma TV_sub {S : Set ℝ} (h : S ⊆ Icc 0 1) : TV S ⊆ Icc 0 1 := by
  intro x hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := h h2; exact ⟨by linarith [this.1], by linarith⟩
  · have := h h2; exact ⟨by linarith, by linarith [this.2]⟩

lemma TV_sub' {S : Set ℝ} (h : S ⊆ Ioo 0 1) : TV S ⊆ Ioo 0 1 := by
  intro x hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := h h2; exact ⟨by linarith [this.1], by linarith⟩
  · have := h h2; exact ⟨by linarith, by linarith [this.2]⟩

lemma TViter_sub {S : Set ℝ} (h : S ⊆ Icc 0 1) (k : ℕ) : TV^[k] S ⊆ Icc 0 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact TV_sub ih

lemma TViter_sub' {S : Set ℝ} (h : S ⊆ Ioo 0 1) (k : ℕ) : TV^[k] S ⊆ Ioo 0 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact TV_sub' ih

lemma TZ_sub (b : Bool) {S : Set ℝ} (h : S ⊆ Icc 0 1) : TZ b S ⊆ Ioo 0 1 := by
  intro x hx
  cases b <;> simp only [TZ, Bool.false_eq_true, if_false, if_true, mem_ofPred_eq] at hx <;>
    exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩

lemma TV_mono {S S' : Set ℝ} (h : S ⊆ S') : TV S ⊆ TV S' := by
  intro x hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h h2⟩
  · exact Or.inr ⟨h1, h h2⟩

lemma TViter_mono {S S' : Set ℝ} (h : S ⊆ S') (k : ℕ) : TV^[k] S ⊆ TV^[k] S' := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact TV_mono ih

lemma TZ_mono (b : Bool) {S S' : Set ℝ} (h : S ⊆ S') : TZ b S ⊆ TZ b S' := by
  intro x hx
  cases b <;> simp only [TZ, Bool.false_eq_true, if_false, if_true, mem_ofPred_eq] at hx ⊢ <;>
    exact ⟨hx.1, hx.2.1, h hx.2.2⟩

lemma TV_closed {S : Set ℝ} (h : IsClosed S) : IsClosed (TV S) := by
  have e : TV S = ({x : ℝ | x ≤ 1 / 2} ∩ (fun x : ℝ => 2 * x) ⁻¹' S) ∪
      ({x : ℝ | 1 / 2 ≤ x} ∩ (fun x : ℝ => 2 * x - 1) ⁻¹' S) := by
    ext x; simp [TV]
  rw [e]
  refine IsClosed.union (IsClosed.inter (isClosed_le continuous_id continuous_const)
    (h.preimage (by fun_prop))) (IsClosed.inter (isClosed_le continuous_const continuous_id)
    (h.preimage (by fun_prop)))

lemma TViter_closed {S : Set ℝ} (h : IsClosed S) (k : ℕ) : IsClosed (TV^[k] S) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact TV_closed ih

lemma TZ_closed (b : Bool) {S : Set ℝ} (h : IsClosed S) : IsClosed (TZ b S) := by
  cases b
  · have e : TZ false S = {x : ℝ | 1 / 5 ≤ x} ∩ ({x : ℝ | x ≤ 2 / 5} ∩
        (fun x : ℝ => 2 - 5 * x) ⁻¹' S) := by ext x; simp [TZ]
    rw [e]
    exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter (h.preimage (by fun_prop)))
  · have e : TZ true S = {x : ℝ | 3 / 5 ≤ x} ∩ ({x : ℝ | x ≤ 4 / 5} ∩
        (fun x : ℝ => 4 - 5 * x) ⁻¹' S) := by ext x; simp [TZ]
    rw [e]
    exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter (h.preimage (by fun_prop)))

lemma Sset_sub (s : ℕ → Bool) (K : ℕ) : ∀ k, Sset s k K ⊆ Icc 0 1 := by
  induction K with
  | zero => intro k; simp [Sset]
  | succ K ih =>
    intro k
    exact TViter_sub ((TZ_sub _ (ih (k + 1))).trans Ioo_subset_Icc_self) k

lemma Sset_closed (s : ℕ → Bool) (K : ℕ) : ∀ k, IsClosed (Sset s k K) := by
  induction K with
  | zero => intro k; simpa [Sset] using isClosed_Icc
  | succ K ih => intro k; exact TViter_closed (TZ_closed _ (ih (k + 1))) k

lemma Sset_anti (s : ℕ → Bool) (K : ℕ) : ∀ k, Sset s k (K + 1) ⊆ Sset s k K := by
  induction K with
  | zero => intro k; exact Sset_sub s 1 k
  | succ K ih => intro k; exact TViter_mono (TZ_mono _ (ih (k + 1))) k

lemma TV_disj {S S' : Set ℝ} (h : S ⊆ Ioo 0 1) (h' : S' ⊆ Ioo 0 1) (hd : Disjoint S S') :
    Disjoint (TV S) (TV S') := by
  rw [Set.disjoint_left] at hd ⊢
  intro x hx hx'
  rcases hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hx' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact hd a2 b2
  · have hx : x = 1 / 2 := by linarith
    subst hx; have := (h a2).2; norm_num at this
  · have hx : x = 1 / 2 := by linarith
    subst hx; have := (h' b2).2; norm_num at this
  · exact hd a2 b2

lemma TViter_disj {S S' : Set ℝ} (h : S ⊆ Ioo 0 1) (h' : S' ⊆ Ioo 0 1) (hd : Disjoint S S')
    (k : ℕ) : Disjoint (TV^[k] S) (TV^[k] S') := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact TV_disj (TViter_sub' h k) (TViter_sub' h' k) ih

lemma TZ_disj_same (b : Bool) {S S' : Set ℝ} (hd : Disjoint S S') : Disjoint (TZ b S) (TZ b S') := by
  rw [Set.disjoint_left] at hd ⊢
  intro x hx hx'
  cases b <;> simp only [TZ, Bool.false_eq_true, if_false, if_true, mem_ofPred_eq] at hx hx' <;>
    exact hd hx.2.2 hx'.2.2

lemma TZ_disj_diff {b b' : Bool} (hb : b ≠ b') (S S' : Set ℝ) : Disjoint (TZ b S) (TZ b' S') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  cases b <;> cases b' <;> simp_all [TZ] <;> linarith

lemma Sset_disj (s s' : ℕ → Bool) (K : ℕ) : ∀ k, (∃ j, k ≤ j ∧ j < k + K ∧ s j ≠ s' j) →
    Disjoint (Sset s k K) (Sset s' k K) := by
  induction K with
  | zero => intro k ⟨j, h1, h2, _⟩; omega
  | succ K ih =>
    intro k ⟨j, h1, h2, h3⟩
    simp only [Sset]
    refine TViter_disj (TZ_sub _ (Sset_sub s K (k + 1))) (TZ_sub _ (Sset_sub s' K (k + 1))) ?_ k
    by_cases hk : s k = s' k
    · rw [← hk]
      refine TZ_disj_same _ (ih (k + 1) ⟨j, ?_, by omega, h3⟩)
      rcases Nat.lt_or_ge k j with h | h
      · omega
      · have : j = k := by omega
        subst this; exact absurd hk h3
    · exact TZ_disj_diff hk _ _

def Hits (g : ℝ → ℝ) (S : Set ℝ) : Prop := ∀ y ∈ Icc (0:ℝ) 1, ∃ x ∈ S, g x = y

lemma TV_hits {g : ℝ → ℝ} {S : Set ℝ} (h0 : g 0 = 0) (hS : S ⊆ Icc 0 1) (h : Hits g S) :
    Hits (V g) (TV S) := by
  intro y hy
  by_cases hy2 : y ≤ 1 / 2
  · obtain ⟨x, hx, hgx⟩ := h (2 * y) ⟨by linarith [hy.1], by linarith⟩
    have := hS hx
    refine ⟨x / 2, Or.inl ⟨by linarith [this.2], by rwa [show 2 * (x / 2) = x by ring]⟩, ?_⟩
    simp only [V, show x / 2 ≤ 1 / 2 by linarith [this.2], if_true]
    rw [show 2 * (x / 2) = x by ring, hgx]; ring
  · obtain ⟨x, hx, hgx⟩ := h (2 * y - 1) ⟨by linarith, by linarith [hy.2]⟩
    have := hS hx
    have hxpos : 0 < x := by
      rcases this.1.lt_or_eq with h' | h'
      · exact h'
      · rw [← h', h0] at hgx; linarith
    refine ⟨(x + 1) / 2, Or.inr ⟨by linarith, by rwa [show 2 * ((x + 1) / 2) - 1 = x by ring]⟩, ?_⟩
    simp only [V, show ¬ (x + 1) / 2 ≤ 1 / 2 by intro h; linarith, if_false]
    rw [show 2 * ((x + 1) / 2) - 1 = x by ring, hgx]; ring

lemma TViter_hits {g : ℝ → ℝ} {S : Set ℝ} (h0 : g 0 = 0) (hS : S ⊆ Icc 0 1) (h : Hits g S)
    (k : ℕ) : Hits (V^[k] g) (TV^[k] S) ∧ V^[k] g 0 = 0 := by
  induction k with
  | zero => simpa using ⟨h, h0⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨TV_hits ih.2 (TViter_sub hS k) ih.1, by simp [V, ih.2]⟩

lemma TZ_hits (b : Bool) {g : ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Icc 0 1) (h : Hits g S) :
    Hits (Z g) (TZ b S) := by
  intro y hy
  obtain ⟨x, hx, hgx⟩ := h y hy
  have := hS hx
  cases b
  · refine ⟨(2 - x) / 5, ?_, ?_⟩
    · simp only [TZ, Bool.false_eq_true, if_false, mem_ofPred_eq]
      refine ⟨by linarith [this.2], by linarith [this.1], ?_⟩
      rwa [show 2 - 5 * ((2 - x) / 5) = x by ring]
    · have e : zz ((2 - x) / 5) = x := by
        simp only [zz]
        rw [show 5 * ((2 - x) / 5) = 2 - x by ring, show 2 - x - 2 = -x by ring,
          show 2 - x - 4 = -(2 + x) by ring, abs_neg, abs_neg,
          abs_of_nonneg (by linarith [this.2] : (0:ℝ) ≤ 2 - x), abs_of_nonneg this.1,
          abs_of_nonneg (by linarith [this.1] : (0:ℝ) ≤ 2 + x)]
        rw [min_eq_right (show x ≤ 2 - x by linarith [this.2]),
          min_eq_left (show x ≤ 2 + x by linarith [this.1])]
      simp only [Z, e, hgx]
  · refine ⟨(4 - x) / 5, ?_, ?_⟩
    · simp only [TZ, if_true, mem_ofPred_eq]
      refine ⟨by linarith [this.2], by linarith [this.1], ?_⟩
      rwa [show 4 - 5 * ((4 - x) / 5) = x by ring]
    · have e : zz ((4 - x) / 5) = x := by
        simp only [zz]
        rw [show 5 * ((4 - x) / 5) = 4 - x by ring, show 4 - x - 2 = 2 - x by ring,
          show 4 - x - 4 = -x by ring, abs_neg,
          abs_of_nonneg (by linarith [this.2] : (0:ℝ) ≤ 4 - x),
          abs_of_nonneg (by linarith [this.2] : (0:ℝ) ≤ 2 - x), abs_of_nonneg this.1]
        rw [min_eq_right (show 2 - x ≤ 4 - x by linarith),
          min_eq_right (show x ≤ 2 - x by linarith [this.2])]
      simp only [Z, e, hgx]

lemma Sset_hits (s : ℕ → Bool) (K : ℕ) : ∀ k, Hits (F k) (Sset s k K) := by
  induction K with
  | zero =>
    intro k y hy
    have := intermediate_value_Icc (zero_le_one' ℝ) (F_cont k).continuousOn
    rw [F_zero, F_one] at this
    obtain ⟨x, hx, hfx⟩ := this hy
    exact ⟨x, by simpa [Sset] using hx, hfx⟩
  | succ K ih =>
    intro k
    have e : F k = V^[k] (Z (F (k + 1))) := funext (F_rec k)
    rw [e]
    have hz : Z (F (k + 1)) 0 = 0 := by simp [Z, zz_zero, F_zero]
    exact (TViter_hits hz (TZ_sub _ (Sset_sub s K (k + 1)) |>.trans Ioo_subset_Icc_self)
      (TZ_hits _ (Sset_sub s K (k + 1)) (ih (k + 1))) k).1

def A (s : ℕ → Bool) : Set ℝ := ⋂ K, Sset s 0 K

lemma A_hits (s : ℕ → Bool) : Hits (F 0) (A s) := by
  intro y hy
  have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun K => Sset s 0 K ∩ F 0 ⁻¹' {y}) (fun K => inter_subset_inter_left _ (Sset_anti s K 0))
    (fun K => by obtain ⟨x, hx, h⟩ := Sset_hits s K 0 y hy; exact ⟨x, hx, h⟩)
    ((isCompact_Icc.of_isClosed_subset (Sset_closed s 0 0) (Sset_sub s 0 0)).inter_right
      ((isClosed_singleton).preimage (F_cont 0)))
    (fun K => (Sset_closed s K 0).inter ((isClosed_singleton).preimage (F_cont 0)))
  obtain ⟨x, hx⟩ := this
  simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_singleton_iff] at hx
  exact ⟨x, mem_iInter.2 fun K => (hx K).1, (hx 0).2⟩

lemma A_disj {s s' : ℕ → Bool} (h : s ≠ s') : Disjoint (A s) (A s') := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have := Sset_disj s s' (j + 1) 0 ⟨j, by omega, by omega, hj⟩
  exact this.mono (iInter_subset _ _) (iInter_subset _ _)

lemma A_closed (s : ℕ → Bool) : IsClosed (A s) := isClosed_iInter fun K => Sset_closed s K 0

lemma A_sub (s : ℕ → Bool) : A s ⊆ Icc 0 1 := (iInter_subset _ 0).trans (Sset_sub s 0 0)


lemma tri_real (K : ℕ) : (tri K : ℝ) = K * (K - 1) / 2 := by
  induction K with
  | zero => simp [tri]
  | succ K ih => simp only [tri, Nat.cast_add, ih, Nat.cast_succ]; ring

lemma bound_M {a : ℝ} (ha : 0 < a) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ K : ℕ, (5:ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (a * tri K) ≤ M := by
  set K0 : ℕ := ⌈12 / a⌉₊ + 2 with hK0
  refine ⟨5 ^ K0, by positivity, fun K => ?_⟩
  have hp : (1 / 2 : ℝ) ^ (a * tri K) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  rcases Nat.lt_or_ge K K0 with h | h
  · calc (5:ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (a * tri K) ≤ 5 ^ (K + 1) * 1 := by gcongr
      _ ≤ 5 ^ K0 := by rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) h
  · have hc : (12 / a : ℝ) ≤ ⌈12 / a⌉₊ := Nat.le_ceil _
    have hK : (K0 : ℝ) ≤ K := by exact_mod_cast h
    have hK0r : (K0 : ℝ) = ⌈12 / a⌉₊ + 2 := by rw [hK0]; push_cast; ring
    have h1 : 12 ≤ a * (K - 1) := by
      have : 12 / a ≤ K - 1 := by linarith
      rw [div_le_iff₀ ha] at this; linarith
    have hKpos : (1:ℝ) ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) ⌈12 / a⌉₊]
    have h2 : ((3 * (K + 1) : ℕ) : ℝ) ≤ a * tri K := by
      rw [tri_real]; push_cast; nlinarith
    have h3 : (1 / 2 : ℝ) ^ (a * tri K) ≤ (1 / 2 : ℝ) ^ ((3 * (K + 1) : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2
    rw [Real.rpow_natCast, pow_mul] at h3
    calc (5:ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (a * tri K)
        ≤ 5 ^ (K + 1) * ((1 / 2) ^ 3) ^ (K + 1) := by gcongr
      _ = (5 / 8) ^ (K + 1) := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      _ ≤ 5 ^ K0 := one_le_pow₀ (by norm_num)

lemma holder_of (f : ℝ → ℝ) (C r : ℝ≥0) (h : ∀ x y, |f x - f y| ≤ C * |x - y| ^ (r : ℝ)) :
    HolderWith C r f := by
  intro x y
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) r.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  exact ENNReal.ofReal_le_ofReal (h x y)

lemma F0_holder (r : ℝ≥0) (hr0 : 0 < r) (hr1 : r < 1) : ∃ C : ℝ≥0, HolderWith C r (F 0) := by
  have ha : (0:ℝ) < 1 - r := by
    have : (r:ℝ) < 1 := by exact_mod_cast hr1
    linarith
  obtain ⟨M, hM0, hM⟩ := bound_M ha
  refine ⟨⟨8 + M, by positivity⟩, holder_of _ _ _ fun x y => ?_⟩
  show |F 0 x - F 0 y| ≤ (8 + M) * |x - y| ^ (r:ℝ)
  set δ := |x - y| with hδ
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hbx := F_bdd 0 x
  have hby := F_bdd 0 y
  have hr' : (0:ℝ) ≤ r := r.2
  rcases le_or_gt 1 δ with h1 | h1
  · have : 1 ≤ δ ^ (r : ℝ) := Real.one_le_rpow h1 hr'
    have : |F 0 x - F 0 y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  rcases hδ0.lt_or_eq with h0 | h0
  swap
  · have : x = y := by
      have : |x - y| = 0 := h0.symm
      rw [abs_eq_zero, sub_eq_zero] at this; exact this
    subst this; simp; positivity
  have hex : ∃ K, (1 / 2 : ℝ) ^ (tri K) ≤ δ := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨K, (tri_pow K).trans (by linarith)⟩
  classical
  set K := Nat.find hex with hKdef
  have hK : (1 / 2 : ℝ) ^ (tri K) ≤ δ := Nat.find_spec hex
  have hK1 : K ≠ 0 := by
    intro h; rw [h] at hK; simp [tri] at hK; linarith
  obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero hK1
  have hmin : δ < (1 / 2 : ℝ) ^ (tri K') := by
    have := Nat.find_min hex (show K' < K by omega)
    exact not_le.1 this
  have hmod := F_mod 0 K x y
  rw [← hδ] at hmod
  -- δ = δ^r * δ^(1-r)
  have hsplit : δ = δ ^ (r : ℝ) * δ ^ (1 - (r : ℝ)) := by
    rw [← Real.rpow_add h0]; simp
  have hda : δ ^ (1 - (r : ℝ)) ≤ 1 := Real.rpow_le_one hδ0 h1.le ha.le
  have hda2 : δ ^ (1 - (r : ℝ)) ≤ (1 / 2 : ℝ) ^ ((1 - (r : ℝ)) * tri K') := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow hδ0 hmin.le ha.le
  have hMK := hM K'
  have hdr : 0 ≤ δ ^ (r : ℝ) := Real.rpow_nonneg hδ0 _
  have hda0 : 0 ≤ δ ^ (1 - (r : ℝ)) := Real.rpow_nonneg hδ0 _
  have e1 : 8 * (1 / 2 : ℝ) ^ tri K ≤ 8 * δ ^ (r : ℝ) := by
    have : δ ≤ δ ^ (r : ℝ) := by
      calc δ = δ ^ (r : ℝ) * δ ^ (1 - (r : ℝ)) := hsplit
        _ ≤ δ ^ (r : ℝ) * 1 := by gcongr
        _ = δ ^ (r : ℝ) := mul_one _
    linarith
  have e2 : (5:ℝ) ^ K * δ ≤ M * δ ^ (r : ℝ) := by
    have ee : (5:ℝ) ^ K * δ = δ ^ (r : ℝ) * ((5:ℝ) ^ (K' + 1) * δ ^ (1 - (r : ℝ))) := by
      rw [hK', Nat.succ_eq_add_one]; nth_rw 1 [hsplit]; ring
    rw [ee]
    calc δ ^ (r : ℝ) * ((5:ℝ) ^ (K' + 1) * δ ^ (1 - (r : ℝ)))
        = δ ^ (r : ℝ) * ((5:ℝ) ^ (K' + 1) * δ ^ (1 - (r : ℝ))) := rfl
      _ ≤ δ ^ (r : ℝ) * ((5:ℝ) ^ (K' + 1) * (1 / 2 : ℝ) ^ ((1 - (r : ℝ)) * tri K')) := by gcongr
      _ ≤ δ ^ (r : ℝ) * M := by gcongr
      _ = M * δ ^ (r : ℝ) := mul_comm _ _
  nlinarith

lemma not_countable_bool : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro hc
  have : Countable (ℕ → Bool) := Set.countable_univ_iff.1 hc
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun n => !(g n n))
  have := congrFun hn n
  simp at this

end OMA.Aux271482

open OMA.Aux271482 in
theorem OMA.solution : type_of% @OMA.S_mo_271482.main := by
  refine ⟨F 0, fun r h0 h1 => F0_holder r h0 h1, ?_⟩
  intro hσ
  set R := Set.range (fun x : ℝ ↦ (x, F 0 x)) with hR
  set μ := (μH[1] : Measure (ℝ × ℝ)).restrict R with hμ
  let P : (ℕ → Bool) → Set (ℝ × ℝ) := fun s => (fun x : ℝ ↦ (x, F 0 x)) '' A s
  have hgc : Continuous (fun x : ℝ ↦ (x, F 0 x)) := continuous_id.prodMk (F_cont 0)
  have hinj : Function.Injective (fun x : ℝ ↦ (x, F 0 x)) := fun a b h => congrArg Prod.fst h
  have hmeas : ∀ s, MeasurableSet (P s) := fun s =>
    (((isCompact_Icc.of_isClosed_subset (A_closed s) (A_sub s)).image hgc).isClosed).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint P) := fun s s' h =>
    (Set.disjoint_image_iff hinj).2 (A_disj h)
  have hpos : ∀ s, 0 < μ (P s) := by
    intro s
    rw [hμ, Measure.restrict_apply (hmeas s),
      Set.inter_eq_left.2 (Set.image_subset_range _ _)]
    have hsub : Set.Icc (0:ℝ) 1 ⊆ Prod.snd '' P s := by
      intro y hy
      obtain ⟨x, hx, hfx⟩ := A_hits s y hy
      exact ⟨(x, F 0 x), ⟨x, hx, rfl⟩, hfx⟩
    have h1 := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).hausdorffMeasure_image_le
      (zero_le_one' ℝ) (P s)
    have h2 : (μH[1] : Measure ℝ) (Set.Icc 0 1) ≤ μH[1] (Prod.snd '' P s) := measure_mono hsub
    rw [hausdorffMeasure_real, Real.volume_Icc] at h2
    rw [hausdorffMeasure_real] at h1
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
    have := h2.trans h1
    norm_num at this
    exact lt_of_lt_of_le (by norm_num) this
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hmeas hdisj
  have : {s | 0 < μ (P s)} = Set.univ := Set.eq_univ_of_forall hpos
  rw [this] at hc
  exact not_countable_bool hc
