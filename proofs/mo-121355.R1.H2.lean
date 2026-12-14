import OMAReductions.R_mo_121355_R1
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence transfer for pairs of continued-fraction digits

Credit: @gearashi

The determinant bounds the distance between two evaluations of the same
prefix by the width of its endpoint interval. The affine matrix relation
makes both lower entries grow at least linearly in the number of full blocks.
Consequently the endpoint estimates also control prefixes terminating anywhere
inside a later block.
-/

namespace HurwitzGeometry

open OMA.S_mo_121355
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def digit (d : ℕ) : Mat := !![0,1;1,(d:ℤ)]
def mat (x : List ℕ) : Mat := (x.map digit).prod
def blocksBefore (w : ℕ → List ℕ) (n : ℕ) := (List.range n).flatMap w
def shift (p q : ℕ) : Mat := !![1,(p:ℤ);0,(q:ℤ)]

theorem mat_append (x y : List ℕ) : mat (x++y) = mat x * mat y := by
  simp [mat]

theorem prefix_succ (w : ℕ → List ℕ) (n : ℕ) : blocksBefore w (n+1) = blocksBefore w n ++ w n := by
  simp [blocksBefore,List.range_succ]

theorem prefix_initial (w : ℕ → List ℕ) {n k : ℕ} (hkn : k ≤ n) :
    blocksBefore w k <+: blocksBefore w n := by
  induction n,hkn using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => rw [prefix_succ]; exact ih.trans (List.prefix_append ..)

theorem block_intertwines {p q : ℕ} (a c : ℕ → ℕ) (w : ℕ → List ℕ)
    (agree : ∀ j, mat (w j) * shift p q = shift p q * mat [q*a j,q*c j]) (k : ℕ) :
    mat (blocksBefore w k) * shift p q =
      shift p q * mat (blocksBefore (fun j => [q*a j,q*c j]) k) := by
  induction k with
  | zero => simp [blocksBefore,mat]
  | succ k ih =>
    rw [prefix_succ,prefix_succ,mat_append,mat_append,Matrix.mul_assoc,agree,
        ← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem count_base (q : ℕ) (hq : 1 ≤ q) (a c : ℕ → ℕ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (k : ℕ) :
    let m := mat (blocksBefore (fun j => [q*a j,q*c j]) k)
    (k : ℤ) ≤ m 1 0 ∧ 1 ≤ m 1 1 ∧ (q : ℤ)*m 1 0 ≤ m 1 1 := by
  induction k with
  | zero => simp [mat,blocksBefore]
  | succ k ih =>
    let m := mat (blocksBefore (fun j => [q*a j,q*c j]) k)
    change (k:ℤ) ≤ m 1 0 ∧ 1 ≤ m 1 1 ∧ (q:ℤ)*m 1 0 ≤ m 1 1 at ih
    rw [prefix_succ,mat_append]
    change (↑(k+1) : ℤ) ≤ (m * mat [q*a k,q*c k]) 1 0 ∧
      1 ≤ (m * mat [q*a k,q*c k]) 1 1 ∧
      (q:ℤ)*(m * mat [q*a k,q*c k]) 1 0 ≤ (m * mat [q*a k,q*c k]) 1 1
    have hf (d : ℕ) (hd : 1 ≤ d) : (q:ℤ) ≤ (q:ℤ)*d := by exact_mod_cast Nat.le_mul_of_pos_right q hd
    have hqa := hf (a k) (ha k)
    have hqc := hf (c k) (hc k)
    have hqi : (1:ℤ) ≤ q := by exact_mod_cast hq
    have h0 : 0 ≤ m 1 0 := le_trans (Int.natCast_nonneg _) ih.1
    have h01 : 1 ≤ m 1 0 + m 1 1*((q:ℤ)*a k) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ih.2.1) (sub_nonneg.mpr (hqi.trans hqa))]
    simp only [mat,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Matrix.mul_apply,Fin.sum_univ_two]
    simp [digit]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ih.2.1) (sub_nonneg.mpr (hqi.trans hqa))]
    · constructor
      · nlinarith [mul_nonneg (by linarith : 0 ≤ m 1 0 + m 1 1*((q:ℤ)*a k)) (by linarith : 0 ≤ (q:ℤ)*c k)]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ m 1 0 + m 1 1*((q:ℤ)*a k)) (sub_nonneg.mpr hqc)]

/-- Every value of a nonnegative tail lies between the two endpoint ratios.
Their distance is the inverse product of the lower entries when det = ±1. -/
theorem ray_bound (a b c d u v : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u+v)
    (det : |a*d-b*c| = 1) :
    |(a*u+b*v)/(c*u+d*v)-b/d| ≤ 1/(c*d) := by
  have den : 0 < c*u+d*v := by
    rcases lt_or_eq_of_le hu with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hc h) (mul_nonneg hd.le hv)
    · have hp : 0 < v := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le hu) (mul_pos hd hp)
  have eq : (a*u+b*v)/(c*u+d*v)-b/d =
      (a*d-b*c)*u/((c*u+d*v)*d) := by
    rw [div_sub_div _ _ den.ne' hd.ne']
    congr 1
    ring
  rw [eq,abs_div,abs_mul,det,one_mul,abs_of_nonneg hu,abs_of_pos (mul_pos den hd)]
  apply (div_le_div_iff₀ (mul_pos den hd) (mul_pos hc hd)).2
  nlinarith [mul_nonneg (mul_nonneg hv hd.le) hd.le]

theorem word_column (w : List ℕ) :
    (mat w 0 1,mat w 1 1) = (((continuant w).1 : ℤ),((continuant w).2 : ℤ)) := by
  induction w with
  | nil => simp [mat,continuant]
  | cons a w ih =>
    have h0 := congrArg Prod.fst ih
    have h1 := congrArg Prod.snd ih
    simp [mat,continuant,Matrix.mul_apply,digit,Fin.sum_univ_two] at h0 h1 ⊢
    exact ⟨h1,by rw [h1,h0];ring⟩

theorem tail_nonzero (w : List ℕ) : 0 < (continuant w).1 + (continuant w).2 := by
  induction w with
  | nil => decide
  | cons d w ih =>
    change 0 < (continuant w).2 + (d * (continuant w).2 + (continuant w).1)
    omega

theorem blocks_length {w : ℕ → List ℕ} (hn : ∀ j, w j ≠ []) (n : ℕ) :
    n ≤ (blocksBefore w n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefix_succ,List.length_append]
    have := List.length_pos_iff.mpr (hn n)
    omega

theorem pair_length (a c : ℕ → ℕ) (n : ℕ) :
    (blocksBefore (fun j => [a j,c j]) n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefix_succ,List.length_append,ih]; simp; omega

theorem full_prefix {w : ℕ → List ℕ} {k n : ℕ} (hk : k ≤ n)
    (hl : (blocksBefore w k).length ≤ n) :
    blocksBefore w k <+: (blocksBefore w n).take n :=
  List.prefix_take_iff.mpr ⟨prefix_initial w hk,hl⟩

theorem word_det (w : List ℕ) : (mat w).det = (-1 : ℤ)^w.length := by
  induction w with
  | nil => simp [mat]
  | cons d w ih =>
    change (digit d * mat w).det = (-1 : ℤ)^(w.length+1)
    rw [Matrix.det_mul,ih,pow_succ]
    simp [digit,Matrix.det_fin_two_of]

noncomputable def value (w : List ℕ) : ℝ := (mat w 0 1 : ℝ) / (mat w 1 1 : ℝ)

theorem real_column (w : List ℕ) :
    (mat w 0 1 : ℝ) = (continuant w).1 ∧ (mat w 1 1 : ℝ) = (continuant w).2 := by
  have h := word_column w
  constructor
  · exact_mod_cast congrArg Prod.fst h
  · exact_mod_cast congrArg Prod.snd h

theorem value_convergent (b : ℕ) (w : ℕ → List ℕ) (n : ℕ) :
    convergent b w n = b + value ((blocksBefore w n).take n) := by
  have h := real_column ((blocksBefore w n).take n)
  change (b:ℝ) + _ / _ = b + (mat _ 0 1 : ℝ) / (mat _ 1 1 : ℝ)
  rw [h.1,h.2]
  rfl

theorem ray_det (w : List ℕ) :
    |(mat w 0 0 : ℝ)*(mat w 1 1) - (mat w 0 1)*(mat w 1 0)| = 1 := by
  have h : |(mat w).det| = 1 := by simp [word_det,abs_pow]
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem append_distance (w r : List ℕ) (hp : 0 < (mat w 1 0 : ℝ))
    (hq : 0 < (mat w 1 1 : ℝ)) :
    |value (w++r) - value w| ≤ 1/((mat w 1 0 : ℝ)*(mat w 1 1)) := by
  have h := real_column r
  have hu : 0 ≤ (mat r 0 1 : ℝ) := by rw [h.1]; positivity
  have hv : 0 ≤ (mat r 1 1 : ℝ) := by rw [h.2]; positivity
  have huv : 0 < (mat r 0 1 : ℝ) + (mat r 1 1 : ℝ) := by
    rw [h.1,h.2]
    exact_mod_cast tail_nonzero r
  simpa only [value,mat_append,Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul] using
    ray_bound _ _ _ _ _ _ hp hq hu hv huv (ray_det w)

theorem affine_endpoint (w c : List ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (sem : mat w * shift p q = shift p q * mat c)
    (hd : 0 < (mat c 1 1 : ℝ)) (hw0 : 0 < (mat w 1 0 : ℝ)) (hw1 : 0 < (mat w 1 1 : ℝ)) :
    |((p : ℝ) + value c)/q - value w| ≤ 1/((mat w 1 0 : ℝ)*(mat w 1 1)) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast lt_trans hp hpq
  have hpr : 0 ≤ (p : ℝ) := by positivity
  have hsum : 0 < (p : ℝ) + q := by positivity
  have h0 := congrArg (fun x : Mat => x 0 1) sem
  have h1 := congrArg (fun x : Mat => x 1 1) sem
  simp [shift, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  have ra : (mat w 0 0 : ℝ)*p + (mat w 0 1 : ℝ)*q = (mat c 0 1 : ℝ) + p*(mat c 1 1 : ℝ) := by exact_mod_cast h0
  have rb : (mat w 1 0 : ℝ)*p + (mat w 1 1 : ℝ)*q = (q : ℝ)*(mat c 1 1 : ℝ) := by exact_mod_cast h1
  have h := ray_bound _ _ _ _ _ _ hw0 hw1 hpr hq.le hsum (ray_det w)
  rw [ra,rb] at h
  convert h using 2
  dsimp [value]
  field_simp [ne_of_gt hd,ne_of_gt hq]
  ring

theorem denominator_bounds {p q k : ℕ} (hpq : p < q) (w c : List ℕ)
    (sem : mat w * shift p q = shift p q * mat c)
    (h1 : (k : ℤ) ≤ mat c 1 0) (h2 : (q : ℤ)*mat c 1 0 ≤ mat c 1 1) :
    (k : ℤ) ≤ mat w 1 0 ∧ (k : ℤ) ≤ mat w 1 1 := by
  have hq : 0 < (q : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt hpq
  have h0 := congrArg (fun x : Mat => x 1 0) sem
  have h := congrArg (fun x : Mat => x 1 1) sem
  simp [shift,Matrix.mul_apply,Fin.sum_univ_two] at h0 h
  rw [h0] at h
  have hcol : mat w 1 1 = mat c 1 1 - (p : ℤ)*mat c 1 0 := by
    nlinarith [mul_left_cancel₀ (ne_of_gt hq)
      (show (q : ℤ)*((p:ℤ)*mat c 1 0 + mat w 1 1) = (q : ℤ)*mat c 1 1 by nlinarith [h])]
  have hn : 0 ≤ mat c 1 0 := le_trans (Int.natCast_nonneg _) h1
  constructor
  · rw [h0]
    nlinarith [mul_nonneg (show 0 ≤ (q:ℤ)-1 by omega) hn]
  · rw [hcol]
    have hqp : (p : ℤ) < q := by exact_mod_cast hpq
    nlinarith [mul_nonneg (show 0 ≤ (q:ℤ)-p-1 by omega) hn]

theorem base_value (a c : ℕ → ℕ) (k : ℕ) :
    convergent 0 (fun j => [a j,c j]) (2*k) =
      value (blocksBefore (fun j => [a j,c j]) k) := by
  let w := fun j => [a j,c j]
  have eq : blocksBefore w k = (blocksBefore w (2*k)).take (2*k) := by
    apply (full_prefix (w := w) (by omega) (by rw [pair_length])).eq_of_length_le
    rw [pair_length]
    exact List.length_take_le ..
  rw [value_convergent,Nat.cast_zero,zero_add]
  exact congrArg value eq.symm

theorem transfer {p q b : ℕ} (hp : 0 < p) (hpq : p < q)
    (a c : ℕ → ℕ) (w : ℕ → List ℕ) (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j)
    (hw : ∀ j, w j ≠ [])
    (sem : ∀ j, mat (w j) * shift p q = shift p q * mat [q*a j,q*c j])
    (L : ℝ) (lim : Filter.Tendsto (convergent 0 (fun j => [q*a j,q*c j])) Filter.atTop (nhds L)) :
    Filter.Tendsto (convergent b w) Filter.atTop (nhds ((b : ℝ) + p/q + L/q)) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast lt_trans hp hpq
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp lim (ε / 2 * q) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (max (max 1 (4/ε)) (J : ℝ))
  have hkr : (1 : ℝ) < K := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hK
  have hk : 0 < K := by exact_mod_cast (lt_trans zero_lt_one hkr)
  have hj : J ≤ K := by exact_mod_cast (le_max_right _ _).trans hK.le
  have hsmall : 2/(K:ℝ) < ε / 2 := by
    have hl := (div_lt_iff₀ he).mp (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hK)
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < K)).mpr
    linarith
  refine ⟨(blocksBefore w K).length, ?_⟩
  intro n hn
  let W := blocksBefore w K
  let C := blocksBefore (fun j => [q*a j,q*c j]) K
  have sub := full_prefix (w := w) (k := K) (n := n) ((blocks_length hw K).trans hn) hn
  obtain ⟨r,hr⟩ := sub
  have agree : mat W * shift p q = shift p q * mat C := block_intertwines a c w sem K
  have bd := count_base q (by omega) a c ha hc K
  have ⟨hu,hv⟩ := denominator_bounds hpq W C agree bd.1 bd.2.2
  have hur : (K:ℝ) ≤ mat W 1 0 := by exact_mod_cast hu
  have hvr : (K:ℝ) ≤ mat W 1 1 := by exact_mod_cast hv
  have u0 : 0 < (mat W 1 0 : ℝ) := by linarith
  have v0 : 0 < (mat W 1 1 : ℝ) := by linarith
  have d0 : 0 < (mat C 1 1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one bd.2.1)
  have prod : (K:ℝ) ≤ (mat W 1 0 : ℝ)*(mat W 1 1 : ℝ) := by
    nlinarith [mul_nonneg u0.le (show 0 ≤ (mat W 1 1 : ℝ)-1 by linarith)]
  have inv := one_div_le_one_div_of_le (by positivity : 0 < (K:ℝ)) prod
  have dx := (append_distance W r u0 v0).trans inv
  have dy := (affine_endpoint W C hp hpq agree d0 u0 v0).trans inv
  have de := hJ (2*K) (by omega)
  rw [Real.dist_eq,base_value] at de
  change |value C - L| < ε/2*q at de
  have near : |((p:ℝ)+value C)/q - ((p:ℝ)+L)/q| < ε/2 := by
    rw [← sub_div,show (p:ℝ)+value C-(p+L)=value C-L by ring,abs_div,abs_of_pos hq]
    exact (div_lt_iff₀ hq).mpr de
  rw [Real.dist_eq,value_convergent,← hr]
  change |(b:ℝ)+value (W++r)-(b+p/q+L/q)| < ε
  rw [show (b:ℝ)+value (W++r)-(b+p/q+L/q) = value (W++r)-((p:ℝ)+L)/q by ring]
  have tri1 := abs_sub_le (value (W++r)) (value W) (((p:ℝ)+value C)/q)
  have tri2 := abs_sub_le (value (W++r)) (((p:ℝ)+value C)/q) (((p:ℝ)+L)/q)
  rw [abs_sub_comm (value W)] at tri1
  have twice : 1/(K:ℝ) + 1/K = 2/K := by ring
  linarith only [dx,dy,near,hsmall,tri1,tri2,twice]

end HurwitzGeometry

theorem OMA.solution : OMA.R_mo_121355_R1.H2 := by
  intro p q b hp hpq a c w ha hc hw sem L lim
  exact HurwitzGeometry.transfer hp hpq a c w ha hc hw sem L lim
