import OMAStatements.S_oeis_a227603
import Mathlib
-- Credit: @minimumnz
/-
# Sorted paths with coordinate ceiling six
Grouping paths by the number of missing unit steps gives a two-part reduction:
the coefficient at fixed deficit and summable control of the tails.
Both are proved in writing in desk note #527072, by rectangular Schur
branching, the hook length formula and the Cauchy identity.
The Lean argument proves finiteness from the path predicate, the exact
partition by step deficit, summation of the negative binomial series and
the Stirling asymptotic of rectangular hook products in every fixed height.
-/
namespace OMA.R_oeis_a227603_R1

open OMA.S_oeis_a227603 Filter Finset
open scoped Topology
/-- At fixed step deficit, rectangular branching has a homogeneous Cauchy limit. -/
def H1 : Prop :=
  let H (n : ℕ) : ℝ := ((6*n).factorial:ℝ) * (∏ j ∈ Finset.range 6, (j.factorial:ℝ)) /
    ∏ j ∈ Finset.range 6, ((n+j).factorial:ℝ)
  let T (n m : ℕ) : ℝ := (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m}:ℝ)/H n
  ∀ m : ℕ, Tendsto (fun n => T n m) atTop (𝓝 (((m+29).choose 29:ℝ)*(1/6:ℝ)^m))

/-- Summable domination of the path counts classified by step deficit. -/
def H2 : Prop :=
  let H (n : ℕ) : ℝ := ((6*n).factorial:ℝ) * (∏ j ∈ Finset.range 6, (j.factorial:ℝ)) /
    ∏ j ∈ Finset.range 6, ((n+j).factorial:ℝ)
  let T (n m : ℕ) : ℝ := (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m}:ℝ)/H n
  ∃ G : ℕ → ℝ, Summable G ∧ ∀ᶠ n : ℕ in atTop, ∀ m, ‖T n m‖ ≤ G m

open Filter Finset Set
open scoped Topology

theorem path_bounds {n : ℕ} (p : Fin n → ℕ) (tail : List (Fin n → ℕ))
    (hc : (p::tail).IsChain Step) :
    tail.length ≤ ∑ i, p i ∧ ∀ q ∈ p::tail, ∀ i, q i ≤ p i := by
  induction tail generalizing p with
  | nil => simp
  | cons q t ih =>
    obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨j,hj,he⟩ := edge
    have leq (i : Fin n) : q i ≤ p i := by
      by_cases h : i = j
      · subst i; exact hj.le
      · exact (he i h).le
    have hlt : (∑ i, q i) < ∑ i, p i := Finset.sum_lt_sum (fun i _ => leq i) ⟨j,mem_univ _,hj⟩
    obtain ⟨hlen,hpoint⟩ := ih q rest
    constructor
    · simpa using Nat.succ_le_of_lt (hlen.trans_lt hlt)
    · intro x hx i
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact (hpoint x hx i).trans (leq i)

theorem path_set_finite (n : ℕ) : {L | IsPath n L}.Finite := by
  let dec : (Fin n → Fin 7) → (Fin n → ℕ) := fun v i => (v i).val
  let enc : (Fin n → ℕ) → (Fin n → Fin 7) := fun v i => ⟨min (v i) 6,by omega⟩
  apply ((List.finite_length_le (Fin n → Fin 7) (6*n+1)).image (List.map dec)).subset
  intro L hL
  obtain ⟨head,_,chain,_⟩ := hL
  cases L with
  | nil => simp at head
  | cons p t =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst p
    obtain ⟨hlen,hval⟩ := path_bounds (fun _ : Fin n => 6) t chain
    let L := (fun _ : Fin n => 6)::t
    refine ⟨L.map enc, ?_, ?_⟩
    · change (L.map enc).length ≤ _
      rw [List.length_map]
      simp [L] at *
      omega
    · rw [List.map_map, List.map_congr_left (g := id) (fun x hx => ?_)]
      · simp [L]
      · funext i
        exact min_eq_left (hval x hx i)

theorem count_by_missing_steps (n : ℕ) :
    (∑' m : ℕ, (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m}:ℝ)) = (a n:ℝ) := by
  classical
  let S := (path_set_finite n).toFinset
  let f (L : List (Fin n → ℕ)) := 6*n+1-L.length
  have fiber (m : ℕ) : Set.ncard {L | IsPath n L ∧ f L=m} = (S.filter (fun L => f L=m)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [S]
  change (∑' m : ℕ, (Set.ncard {L | IsPath n L ∧ f L=m}:ℝ)) = _
  simp_rw [fiber]
  rw [tsum_eq_sum (s := range (6*n+2))]
  · have hcard := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=range (6*n+2)) (f:=f)
        (fun L _ => mem_range.mpr (by dsimp [f]; omega))
    have ha : a n = S.card := Set.ncard_eq_toFinset_card _ (path_set_finite n)
    rw [ha]
    exact_mod_cast hcard.symm
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    have he : S.filter (fun L => f L=m) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro L _
      dsimp [f]
      omega
    simp [he]

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227603.main := by
  classical
  intro localLimit tails
  let stir (n : ℕ) : ℝ := (n.factorial:ℝ)/(Real.sqrt n * ((n:ℝ)/Real.exp 1)^n)
  let hook (k n : ℕ) : ℝ :=
    ((k*n).factorial:ℝ) * (∏ j ∈ range k, (j.factorial:ℝ)) / ∏ j ∈ range k, ((n+j).factorial:ℝ)
  let U (k : ℕ) : ℝ :=
    Real.sqrt k * (∏ j ∈ range k, (j.factorial:ℝ)) / (Real.sqrt (2*Real.pi))^(k-1)

  have stir_lim : Tendsto stir atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
    rw [← Real.sqrt_mul (by norm_num)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Stirling.stirlingSeq,stir,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp

  have shift_ratio (j : ℕ) : Tendsto (fun n:ℕ => (n:ℝ)^j * (n.factorial:ℝ) / ((n+j).factorial:ℝ))
      atTop (𝓝 1) := by
    induction j with
    | zero => simp [Nat.factorial_ne_zero]
    | succ j ih =>
      have h := ih.mul (tendsto_natCast_div_add_atTop (𝕜:=ℝ) ((j:ℝ)+1))
      rw [one_mul] at h
      apply h.congr
      intro n
      rw [show n+j.succ=(n+j)+1 by omega, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      have hn : ((n+j:ℕ):ℝ)+1 ≠ 0 := by positivity
      push_cast at hn
      field_simp [Nat.factorial_ne_zero]
      <;> ring

  have triangle (d : ℕ) :
      (d+1)^2-1 = d + 2*(∑ j ∈ range (d+1), j) := by
    have h := sum_range_id_mul_two (d+1)
    simp only [Nat.add_sub_cancel] at h
    have e : (d+1)^2 = (d+1)*d+d+1 := by ring
    omega

  have scaled_hook (d : ℕ) : Tendsto (fun n : ℕ =>
      hook (d+1) n * (Real.sqrt n)^((d+1)^2-1) / (d+1:ℝ)^((d+1)*n)) atTop (𝓝 (U (d+1))) := by
    let k := d+1
    have kpos : 0 < k := by dsimp [k]; omega
    have hkn : Tendsto (fun n : ℕ => k*n) atTop atTop :=
      tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n hn =>
        hn.trans (by simpa using Nat.mul_le_mul_right n kpos)))
    have hs := (stir_lim.comp hkn).div (stir_lim.pow k) (by positivity)
    have ht := ((hs.const_mul (Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)))).mul
      (tendsto_finsetProd (range k) (fun j _ => shift_ratio j)))
    have hl : Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) *
        (Real.sqrt (2*Real.pi) / Real.sqrt (2*Real.pi)^k) * (∏ _j ∈ range k,(1:ℝ)) = U k := by
      simp [U,k,pow_succ]
      field_simp
    rw [hl] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnP : (0:ℝ)<n := by exact_mod_cast hn
    have hkP : (0:ℝ)<k := by exact_mod_cast kpos
    have hm : ((k*n:ℕ):ℝ)/Real.exp 1 = (k:ℝ)*((n:ℝ)/Real.exp 1) := by push_cast; ring
    have hp : (((k*n:ℕ):ℝ)/Real.exp 1)^(k*n) = (k:ℝ)^(k*n)*(((n:ℝ)/Real.exp 1)^n)^k := by
      rw [hm, mul_pow, ← pow_mul]
      rw [Nat.mul_comm n k]
    have hex : (Real.sqrt n)^((d+1)^2-1) = (Real.sqrt n)^d * ∏ j ∈ range k, (n:ℝ)^j := by
      rw [triangle, pow_add, pow_mul, Real.sq_sqrt hnP.le, ← Finset.prod_pow_eq_pow_sum]
    rw [show (d:ℝ)+1 = (k:ℝ) from by simp [k]]
    change Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) * (stir (k*n)/(stir n)^k) *
      (∏ j ∈ range k, ((n:ℝ)^j*(n.factorial:ℝ)/((n+j).factorial:ℝ))) =
      hook k n * (Real.sqrt n)^((d+1)^2-1) / (k:ℝ)^(k*n)
    rw [hex]
    simp only [stir,hook,hp,Nat.cast_mul,Real.sqrt_mul hkP.le,Finset.prod_div_distrib,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,mul_pow,div_pow]
    have he : (Real.sqrt n)^k = (Real.sqrt n)^d * Real.sqrt n := pow_succ _ _
    rw [he]
    field_simp
    <;> ring
  let H (n : ℕ) : ℝ := ((6*n).factorial:ℝ) * (∏ j ∈ Finset.range 6, (j.factorial:ℝ)) /
    ∏ j ∈ Finset.range 6, ((n+j).factorial:ℝ)
  let T (n m : ℕ) : ℝ := (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m}:ℝ)/H n
  obtain ⟨G,hG,major⟩ := tails
  have ht := tendsto_tsum_of_dominated_convergence (f := T) hG localLimit major
  have hs := tsum_choose_mul_geometric_of_norm_lt_one 29 (by norm_num : ‖(1/6:ℝ)‖ < 1)
  rw [hs] at ht
  have ratio : Tendsto (fun n : ℕ => (a n:ℝ) / H n) atTop (𝓝 ((6/5:ℝ)^30)) := by
    convert ht using 1
    · funext n
      simp only [T, tsum_div_const, count_by_missing_steps]
    · norm_num
  have href := scaled_hook 5
  have combined := ratio.mul href
  have hH (n : ℕ) : 0 < H n := by
    dsimp [H]
    positivity
  have cs : U 6 = Real.sqrt 6 * 34560 / (Real.sqrt (2*Real.pi))^5 := by
    norm_num [U, Finset.prod_range_succ, Nat.factorial]
  have posU : 0 < U 6 := by rw [cs]; positivity
  have target (n : ℕ) (hn : 0<n) :
      2^(5/2:ℝ) * 6^(6*(n:ℝ)+67/2) /
        (5^29 * Real.pi^(5/2:ℝ) * (n:ℝ)^(35/2:ℝ)) =
      ((6/5:ℝ)^30*U 6) * (6:ℝ)^(6*n) / (Real.sqrt n)^35 := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<6), ← Nat.cast_ofNat (R:=ℝ) (n:=6),
      ← Nat.cast_mul, Real.rpow_natCast]
    have ns : (n:ℝ)^(35/2:ℝ) = (Real.sqrt n)^35 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
    rw [ns]
    have cc : (2:ℝ)^(5/2:ℝ) * 6^(67/2:ℝ)/(5^29 * Real.pi^(5/2:ℝ)) = (6/5:ℝ)^30*U 6 := by
      rw [cs]
      have rr (x:ℝ) (hx : 0≤x) (m:ℕ) : x^((m:ℝ)/2) = (Real.sqrt x)^m := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
        congr 1
        ring
      rw [show (5/2:ℝ)=(5:ℕ)/2 by norm_num, rr 2 (by norm_num) 5,
        show (67/2:ℝ)=(67:ℕ)/2 by norm_num, rr 6 (by norm_num) 67,
        rr Real.pi Real.pi_pos.le 5, Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      have hp2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
      have hp6 := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
      have hpπ := Real.sq_sqrt Real.pi_pos.le
      field_simp
      ring_nf
      rw [show Real.sqrt 2 ^ 10 = (2:ℝ)^5 by rw [show 10=2*5 by decide,pow_mul,hp2],
        show Real.sqrt 6 ^ 66 = (6:ℝ)^33 by rw [show 66=2*33 by decide,pow_mul,hp6]]
      norm_num
    linear_combination (norm := ring_nf) (6:ℝ)^(6*n)/(Real.sqrt n)^35 * cc
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hc : (6/5:ℝ)^30 * U 6 ≠ 0 := by positivity
  have ht' := combined.div_const ((6/5:ℝ)^30*U 6)
  change Tendsto _ atTop (𝓝 (((6/5:ℝ)^30*U 6)/((6/5:ℝ)^30*U 6))) at ht'
  rw [div_self hc] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc
    _ = (a n:ℝ) / (((6/5:ℝ)^30*U 6) * (6:ℝ)^(6*n) / (Real.sqrt n)^35) := by
      rw [show ((5:ℕ):ℝ)+1=6 by norm_num]
      change (↑(a n)/H n * (H n * (Real.sqrt n)^35 / (6:ℝ)^(6*n))) / _ = _
      field_simp [(hH n).ne',hc]
      <;> ring
    _ = _ := congrArg (fun x : ℝ => (a n:ℝ)/x) (target n hn).symm

end OMA.R_oeis_a227603_R1
namespace Sol_0
/-
Threshold counts turn a drop into a simultaneous unit decrease on a contiguous block of equal
coordinates. A determinant with successive row differences enforces these block moves. Its
rectangular specialization reduces the normalized count to a Vandermonde coefficient.
-/

namespace A227603

open OMA.S_oeis_a227603 Finset Filter PowerSeries
open scoped Topology Matrix
noncomputable section

/-- The inner variable records steps and the outer variable records deficit. -/
private abbrev Z := PowerSeries ℝ
private abbrev B := PowerSeries Z
private abbrev t : B := PowerSeries.X

private def dz : B →+ B where
  toFun F := PowerSeries.mk fun s => PowerSeries.derivative ℝ (PowerSeries.coeff s F)
  map_zero' := by ext s; simp
  map_add' F G := by ext s; simp

private lemma dz_coeff (F : B) (s k : ℕ) :
    PowerSeries.coeff k (PowerSeries.coeff s (dz F)) =
      (k + 1 : ℝ) * PowerSeries.coeff (k + 1) (PowerSeries.coeff s F) := by
  simp [dz, PowerSeries.coeff_derivative, mul_comm]

private lemma dz_mul (F G : B) : dz (F * G) = dz F * G + F * dz G := by
  ext s
  simp only [dz, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, map_add,
    PowerSeries.coeff_mul s, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm, add_comm]

private lemma dz_t_mul (F : B) : dz (t * F) = t * dz F := by
  rw [dz_mul]
  have h : dz t = 0 := by
    ext s
    by_cases hs : s = 1 <;> simp [dz, PowerSeries.coeff_X, hs]
  rw [h, zero_mul, zero_add]

private lemma dz_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → B) :
    dz (∏ i ∈ S, f i) = ∑ i ∈ S, ∏ j ∈ S, Function.update f i (dz (f i)) j := by
  induction S using Finset.induction_on with
  | empty =>
    apply PowerSeries.ext
    intro s
    by_cases h : s = 0 <;> simp [dz, PowerSeries.coeff_one, h]
  | insert a S ha ih =>
    rw [prod_insert ha, dz_mul, ih, sum_insert ha, Finset.mul_sum]
    congr 1
    · rw [prod_insert ha, Function.update_self, prod_update_of_notMem ha]
    · apply sum_congr rfl
      intro i hi
      rw [prod_insert ha, Function.update_of_ne (show a ≠ i by aesop)]

private lemma dz_det (M : Matrix (Fin 6) (Fin 6) B) :
    dz M.det = ∑ i, (M.updateRow i (fun j => dz (M i j))).det := by
  rw [← Matrix.det_transpose M, Matrix.det_apply, map_sum]
  simp_rw [← Matrix.det_transpose (M.updateRow _ _), Matrix.det_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have hs (F : B) : dz (Equiv.Perm.sign σ • F) = Equiv.Perm.sign σ • dz F := by
    simpa [Units.smul_def] using dz.map_zsmul (Equiv.Perm.sign σ : ℤ) F
  rw [hs, dz_prod, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Matrix.updateRow_ne h]

private def g (a : ℤ) : Z :=
  if a < 0 then 0 else PowerSeries.monomial a.toNat ((a.toNat.factorial : ℝ)⁻¹)

private lemma g_deriv (a : ℤ) : PowerSeries.derivative ℝ (g a) = g (a - 1) := by
  ext k
  rw [PowerSeries.coeff_derivative]
  by_cases h : a = (k : ℤ) + 1
  · subst a
    have h' : (0 : ℤ) ≤ (k : ℤ) := by positivity
    simp [g, h'.not_gt, show ¬ (k : ℤ) + 1 < 0 by omega,
      show ((k : ℤ) + 1).toNat = k + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, mul_inv_rev, mul_comm, show (k : ℝ) + 1 ≠ 0 by positivity]
  · simp only [g, apply_ite (PowerSeries.coeff _), map_zero, PowerSeries.coeff_monomial]
    split_ifs <;> simp_all <;> omega

private def col (j : ℕ) (a : ℤ) : B :=
  PowerSeries.mk fun s => (j.multichoose s : ℤ) • g (a - j - s)

private lemma col_coeff (j : ℕ) (a : ℤ) (s : ℕ) :
    PowerSeries.coeff s (col j a) = (j.multichoose s : ℤ) • g (a - j - s) := by
  simp [col]

private def advance (f : ℤ → B) (a : ℤ) : B := f (a + 1) - t * f a

private lemma advance_col (j : ℕ) : advance (col (j + 1)) = col j := by
  funext a
  apply PowerSeries.ext
  intro s
  cases s with
  | zero =>
    simp only [advance, map_sub, col_coeff, Nat.multichoose_zero_right, Nat.cast_one, one_zsmul]
    rw [show PowerSeries.coeff 0 (t * col (j + 1) a) = 0 by
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply], sub_zero]
    congr 1
    push_cast
    ring
  | succ s =>
    simp only [advance, map_sub, PowerSeries.coeff_succ_X_mul, col_coeff]
    have h₁ : a + 1 - (↑(j + 1) : ℤ) - ↑(s + 1) = a - j - (s + 1) := by push_cast; ring
    have h₂ : a - (↑(j + 1) : ℤ) - ↑s = a - j - (s + 1) := by push_cast; ring
    rw [h₁, h₂, Nat.multichoose_succ_succ]
    push_cast
    rw [add_zsmul, add_sub_cancel_right]

private def row (i j : ℕ) : ℤ → B := advance^[i] (col j)

private lemma row_succ (i j : ℕ) (a : ℤ) :
    row (i + 1) j a = row i j (a + 1) - t * row i j a := by
  simp only [row, Function.iterate_succ_apply', advance]

private lemma row_succ_col_succ (i j : ℕ) : row (i + 1) (j + 1) = row i j := by
  simp [row, Function.iterate_succ_apply, advance_col]

private lemma row_cancel (i j : ℕ) :
    row i j = row (i - j) (j - i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => simp
    | succ j => simpa [row_succ_col_succ] using ih j

private lemma dz_row (i j : ℕ) (a : ℤ) :
    dz (row i j a) = row i j (a - 1) := by
  induction i generalizing a with
  | zero =>
    apply PowerSeries.ext
    intro s
    simp only [dz, AddMonoidHom.coe_mk, ZeroHom.coe_mk, row, Function.iterate_zero, id_eq,
      PowerSeries.coeff_mk, col_coeff, map_zsmul, g_deriv]
    congr 2
    ring
  | succ i ih =>
    rw [row_succ, dz.map_sub, dz_t_mul, ih, ih, row_succ]
    congr 2; ring

private def board (x : Fin 6 → ℤ) : Matrix (Fin 6) (Fin 6) B :=
  Matrix.of fun i j => row i j (x i)

private def detBoard (x : Fin 6 → ℤ) : B := (board x).det

private lemma dz_board (x : Fin 6 → ℤ) :
    dz (detBoard x) = ∑ i, detBoard (Function.update x i (x i - 1)) := by
  rw [detBoard, dz_det]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext a b
  by_cases h : a = i
  · subst a
    simp [board, dz_row]
  · simp [board, Matrix.updateRow_ne h, Function.update_of_ne h]

private def ct : B →+* PowerSeries ℝ := PowerSeries.map (PowerSeries.constantCoeff (R := ℝ))

private lemma col_negative (j : ℕ) (a : ℤ) (h : a < 0) : col j a = 0 := by
  ext s
  simp [col_coeff, g, show a - (j : ℤ) - s < 0 by omega]

private lemma ct_row_pos (i : ℕ) (a : ℤ) (ha : 0 < a) : ct (row i 0 a) = 0 := by
  induction i generalizing a with
  | zero =>
    ext s
    cases s with
    | zero =>
      have h : a.toNat ≠ 0 := by omega
      simp only [ct, PowerSeries.coeff_map, row, Function.iterate_zero, id_eq, col_coeff,
        Nat.multichoose_zero_right, Nat.cast_one, one_zsmul, g, Nat.cast_zero, sub_zero,
        if_neg ha.not_gt]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial, if_neg (Ne.symm h), map_zero]
    | succ s => simp [ct, row, col_coeff]
  | succ i ih => simp [row_succ, ih, ha, show 0 < a + 1 by omega]

private lemma ct_col_at_zero (j : ℕ) : ct (col j 0) = if j = 0 then 1 else 0 := by
  cases j with
  | zero =>
    ext s
    cases s <;> simp [ct, col_coeff, g, PowerSeries.coeff_one]
  | succ j =>
    have h : col (j + 1) 0 = 0 := by
      apply PowerSeries.ext
      intro s
      rw [col_coeff, g, if_pos (by omega), zsmul_zero, map_zero]
    simp [h]

private lemma ct_board {x : Fin 6 → ℤ} (hx : Monotone x) (h₀ : ∀ i, 0 ≤ x i) :
    ct (detBoard x) = if x = 0 then 1 else 0 := by
  rw [detBoard, RingHom.map_det]
  by_cases h : x = 0
  · subst x
    rw [if_pos rfl, Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_eq_one
      intro i _
      change ct (row i i 0) = 1
      rw [row_cancel, Nat.sub_self]
      simpa [row] using ct_col_at_zero 0
    · intro i j hij
      have hh : (i : ℕ) < j := hij
      change ct (row i j 0) = 0
      rw [row_cancel, Nat.sub_eq_zero_of_le hh.le]
      simpa [row, Nat.sub_ne_zero_of_lt hh] using ct_col_at_zero (j.val - i.val)
  · rw [if_neg h]
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last 5)
    intro j
    have hl : 0 < x (Fin.last 5) := by
      by_contra! hh
      apply h
      funext i
      exact le_antisymm ((hx (Fin.le_last i)).trans hh) (h₀ i)
    change ct (row 5 j (x (Fin.last 5))) = 0
    rw [row_cancel, Nat.sub_eq_zero_of_le (show (j : ℕ) ≤ 5 by omega)]
    exact ct_row_pos _ _ hl


private def block (x : Fin 6 → ℤ) (l r : Fin 6) (i : Fin 6) : ℤ :=
  if l ≤ i ∧ i ≤ r then x i - 1 else x i

private lemma block_single (x : Fin 6 → ℤ) (r : Fin 6) :
    block x r r = Function.update x r (x r - 1) := by
  funext i
  by_cases h : i = r
  · subst i
    simp [block]
  · have hh : ¬ (r ≤ i ∧ i ≤ r) := fun he => h (le_antisymm he.2 he.1)
    simp [block, hh, Function.update_of_ne h]

/-- At a collision of adjacent threshold counts, a row difference pushes the decrement
to the preceding row and contributes one further unit of deficit. -/
private lemma block_extend (x : Fin 6 → ℤ) (l b r : Fin 6)
    (hb : b.val = l.val + 1) (hr : b ≤ r) (he : x l = x b) :
    detBoard (block x b r) = t * detBoard (block x l r) := by
  let M := board (block x b r)
  let N := board (block x l r)
  have hlb : l < b := by change l.val < b.val; omega
  have hlr : l ≤ r := hlb.le.trans hr
  have hN : M.updateRow l (N l) = N := by
    ext i j
    by_cases h : i = l
    · simp [h]
    · have hiff : (b ≤ i ∧ i ≤ r) ↔ (l ≤ i ∧ i ≤ r) := by
        have hn : i.val ≠ l.val := fun h' => h (Fin.ext h')
        simp only [Fin.le_def] at *
        omega
      simp [M, N, Matrix.updateRow_ne h, board, block, hiff]
  have hM : M.updateRow l (M b + t • N l) = M := by
    ext i j
    by_cases h : i = l
    · subst i
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, N,
        board, Matrix.of_apply, block, le_refl, hr, hlr, hlb.not_ge, true_and, false_and,
        if_true, if_false]
      rw [hb, row_succ, ← he]
      ring_nf
    · exact Matrix.updateRow_ne h ▸ rfl
  change M.det = t * N.det
  rw [← hM, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hN,
    Matrix.det_updateRow_eq_zero hlb.ne.symm, zero_add]

private lemma det_block (x : Fin 6 → ℤ) (l r : Fin 6) (hlr : l ≤ r)
    (he : ∀ i, l ≤ i → i ≤ r → x i = x r) :
    detBoard (Function.update x r (x r - 1)) =
      t ^ (r.val - l.val) * detBoard (block x l r) := by
  generalize hd : r.val - l.val = d
  induction d generalizing l with
  | zero =>
    have : l = r := Fin.ext (by have := (show l.val ≤ r.val from hlr); omega)
    subst l
    rw [← block_single, pow_zero, one_mul]
  | succ d ih =>
    let b : Fin 6 := ⟨l.val + 1, by have := r.isLt; omega⟩
    have hlb : l ≤ b := by change l.val ≤ l.val + 1; omega
    have hb : b ≤ r := by change l.val + 1 ≤ r.val; omega
    rw [ih b hb (fun i hi hi' => he i (hlb.trans hi) hi') (show r.val - b.val = d by
          change r.val - (l.val + 1) = d
          omega),
      block_extend x l b r rfl hb ((he l le_rfl hlr).trans (he b hlb hb).symm), pow_succ, mul_assoc]

private lemma det_zero_step {x : Fin 6 → ℤ} (hx : Monotone x) (h₀ : ∀ i, 0 ≤ x i)
    (r : Fin 6) (hr : x r = 0) :
    detBoard (Function.update x r (x r - 1)) = 0 := by
  have he (i : Fin 6) (hi : i ≤ r) : x i = 0 :=
    le_antisymm ((hx hi).trans_eq hr) (h₀ i)
  rw [det_block x 0 r (Fin.zero_le _) (fun i _ hi => (he i hi).trans hr.symm)]
  suffices detBoard (block x 0 r) = 0 by rw [this, mul_zero]
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro j
  change col j (block x 0 r 0) = 0
  rw [block, if_pos ⟨le_rfl, Fin.zero_le _⟩, he 0 (Fin.zero_le _)]
  exact col_negative _ _ (by omega)


private def level (r : Fin 6) : ℕ := 5 - r.val

private def above {n : ℕ} (p : Fin n → ℕ) (r : Fin 6) : Finset (Fin n) :=
  Finset.univ.filter fun i => level r < p i

private lemma mem_above {n : ℕ} {p : Fin n → ℕ} {r : Fin 6} {i : Fin n} :
    i ∈ above p r ↔ level r < p i := by simp [above]

private def profile {n : ℕ} (p : Fin n → ℕ) (r : Fin 6) : ℤ := (above p r).card

private lemma profile_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (profile p) := by
  intro i j hij
  have hh : level j ≤ level i := Nat.sub_le_sub_left (show i.val ≤ j.val from hij) _
  have hsub : above p i ⊆ above p j := fun a ha =>
    mem_above.mpr (hh.trans_lt (mem_above.mp ha))
  exact Int.ofNat_le.mpr (Finset.card_le_card hsub)

private lemma profile_nonneg {n : ℕ} (p : Fin n → ℕ) (i : Fin 6) : 0 ≤ profile p i := by
  unfold profile
  positivity

private lemma profile_zero {n : ℕ} (p : Fin n → ℕ) : profile p = 0 ↔ p = 0 := by
  constructor
  · intro h
    funext a
    have hc : (above p (Fin.last 5)).card = 0 := by
      have h' := congrFun h (Fin.last 5)
      change ((above p (Fin.last 5)).card : ℤ) = 0 at h'
      exact_mod_cast h'
    have hna : a ∉ above p (Fin.last 5) := by rw [Finset.card_eq_zero.mp hc]; exact Finset.notMem_empty a
    have := mt mem_above.mpr hna
    simpa [level] using this
  · rintro rfl
    ext i
    simp [profile, above]

private lemma profile_full (n : ℕ) : profile (fun _ : Fin n => 6) = fun _ => (n : ℤ) := by
  ext i
  have hi : level i < 6 := by dsimp [level]; omega
  simp [profile, above, hi]

private abbrev DropIndex {n : ℕ} (p : Fin n → ℕ) := {r : Fin 6 // (above p r).Nonempty}

private def first {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) : Fin n :=
  (above p r).min' r.property

private lemma first_gt {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) :
    level r < p (first p r) :=
  mem_above.mp (Finset.min'_mem _ _)

private lemma first_le {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) {i : Fin n}
    (hi : level r < p i) : first p r ≤ i :=
  Finset.min'_le _ _ (mem_above.mpr hi)

private def drop {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) : Fin n → ℕ :=
  Function.update p (first p r) (level r)

private lemma drop_step {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) : Step p (drop p r) := by
  exact ⟨first p r, by simpa [drop] using first_gt p r,
    fun j hj => Function.update_of_ne hj _ _⟩

private lemma drop_mono {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p) (r : DropIndex p) :
    Monotone (drop p r) := by
  intro i j hij
  by_cases h : i = j
  · subst j; rfl
  by_cases hi : i = first p r
  · subst i
    simpa [drop, Function.update_of_ne (Ne.symm h)] using (first_gt p r).le.trans (hp hij)
  by_cases hj : j = first p r
  · subst j
    rw [drop, Function.update_of_ne hi, Function.update_self]
    exact le_of_not_gt fun h' => h (le_antisymm hij (first_le p r h'))
  · simpa [drop, Function.update_of_ne hi, Function.update_of_ne hj] using hp hij

private lemma drop_bound {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, p i ≤ 6) (r : DropIndex p) :
    ∀ i, drop p r i ≤ 6 := by
  intro i
  by_cases h : i = first p r
  · subst i
    rw [drop, Function.update_self]
    dsimp [level]
    omega
  · simpa [drop, Function.update_of_ne h] using hp i

private lemma drop_injective {n : ℕ} (p : Fin n → ℕ) : Function.Injective (drop p) := by
  intro r s h
  have hh : first p r = first p s := by
    by_contra hn
    have h' := congrFun h (first p r)
    rw [drop, drop, Function.update_self, Function.update_of_ne hn] at h'
    exact (first_gt p r).ne h'
  have he := congrFun h (first p r)
  rw [drop, drop, ← hh, Function.update_self, Function.update_self] at he
  apply Subtype.ext
  apply Fin.ext
  have hr := r.val.isLt
  have hs := s.val.isLt
  dsimp [level] at he
  omega

private lemma drop_surjective {n : ℕ} {p q : Fin n → ℕ} (hp : ∀ i, p i ≤ 6)
    (hq : Monotone q) (h : Step p q) : ∃ r : DropIndex p, drop p r = q := by
  obtain ⟨a, ha, hrest⟩ := h
  let r : Fin 6 := ⟨5 - q a, by omega⟩
  have hr : level r = q a := by
    have hh := hp a
    dsimp [level, r]
    omega
  let s : DropIndex p := ⟨r, ⟨a, mem_above.mpr (hr.symm ▸ ha)⟩⟩
  have hfirst : first p s = a := by
    apply le_antisymm (first_le p s (show level r < p a by rwa [hr]))
    by_contra! hlt
    have hval := first_gt p s
    have he := hrest _ hlt.ne
    have hle := hq hlt.le
    change level r < p (first p s) at hval
    rw [hr, ← he] at hval
    omega
  refine ⟨s, ?_⟩
  funext i
  by_cases hi : i = a
  · subst i
    simpa [drop, hfirst] using hr
  · simpa [drop, hfirst, Function.update_of_ne hi] using (hrest i hi).symm

/-- A drop from height `b` to height `a` lowers the threshold counts for `a ≤ r < b`.
Monotonicity makes those counts equal before the drop. -/
private lemma profile_drop {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p)
    (h₆ : ∀ i, p i ≤ 6) (r : DropIndex p) :
    ∃ l : Fin 6, l ≤ r.val ∧
      (∀ j, l ≤ j → j ≤ r.val → profile p j = profile p r.val) ∧
      profile (drop p r) = block (profile p) l r.val := by
  let a := first p r
  have ha : level r < p a := first_gt p r
  have ha₆ := h₆ a
  let l : Fin 6 := ⟨6 - p a, by omega⟩
  have hi (j : Fin 6) : l ≤ j ↔ level j < p a := by
    change 6 - p a ≤ j.val ↔ 5 - j.val < p a
    have := j.isLt
    omega
  have hj (j : Fin 6) : j ≤ r.val ↔ level r ≤ level j := by
    change j.val ≤ r.val.val ↔ 5 - r.val.val ≤ 5 - j.val
    have := j.isLt
    have := r.val.isLt
    omega
  refine ⟨l, (hi _).mpr ha, ?_, ?_⟩
  · intro j hlj hjr
    apply congrArg (fun S : Finset (Fin n) => (S.card : ℤ))
    ext b
    simp only [mem_above]
    constructor
    · exact lt_of_le_of_lt ((hj j).mp hjr)
    · intro hb
      exact ((hi j).mp hlj).trans_le (hp (first_le p r hb))
  · funext j
    by_cases h : l ≤ j ∧ j ≤ r.val
    · have hpa : a ∈ above p j := mem_above.mpr ((hi j).mp h.1)
      have hh : above (drop p r) j = (above p j).erase a := by
        ext b
        rw [Finset.mem_erase, mem_above, mem_above]
        by_cases hb : b = a
        · subst b
          simp [drop, a, not_lt.mpr ((hj j).mp h.2)]
        · simp [drop, Function.update_of_ne (show b ≠ first p r from hb), hb]
      unfold profile
      rw [block, if_pos h, hh, Finset.card_erase_of_mem hpa, Nat.cast_sub (Finset.card_pos.mpr ⟨a, hpa⟩)]
      norm_num
    · have hh : above (drop p r) j = above p j := by
        ext b
        rw [mem_above, mem_above]
        by_cases hb : b = a
        · subst b
          change level j < Function.update p a (level r) a ↔ level j < p a
          rw [Function.update_self, ← hi]
          have he : level j < level r ↔ ¬ j ≤ r.val := by rw [hj, not_le]
          rw [he]
          have hlr := (hi _).mpr ha
          constructor
          · intro hh
            exact hlr.trans (lt_of_not_ge hh).le
          · exact fun hl hjr => h ⟨hl, hjr⟩
        · simp [drop, Function.update_of_ne (show b ≠ first p r from hb)]
      simp [block, h, profile, hh]

private lemma drop_determinant {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p)
    (h₆ : ∀ i, p i ≤ 6) (r : DropIndex p) :
    ∃ d : ℕ,
      detBoard (Function.update (profile p) r.val (profile p r.val - 1)) =
        t ^ d * detBoard (profile (drop p r)) ∧
      (d : ℤ) + 1 = ∑ i, profile p i - ∑ i, profile (drop p r) i := by
  obtain ⟨l, hlr, he, hb⟩ := profile_drop hp h₆ r
  refine ⟨r.val.val - l.val, (det_block _ l r hlr he).trans ?_, ?_⟩
  · rw [hb]
  · rw [hb]
    simp only [block, ← Finset.sum_sub_distrib]
    have hh : (∑ i : Fin 6, (profile p i - (if l ≤ i ∧ i ≤ r.val then profile p i - 1 else profile p i))) =
        ∑ i : Fin 6, if i ∈ Finset.Icc l r.val then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mem_Icc]
      split_ifs <;> ring
    rw [hh, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Icc]
    exact_mod_cast show (r.val.val - l.val) + 1 = r.val.val + 1 - l.val by
      have := (show l.val ≤ r.val.val from hlr)
      omega

private abbrev Walk {n : ℕ} (p : Fin n → ℕ) (k : ℕ) :=
  {L : List (Fin n → ℕ) //
    (p :: L).getLast? = some 0 ∧ (p :: L).IsChain Step ∧
    (∀ q ∈ p :: L, Monotone q) ∧ L.length = k}

private lemma finite_walk {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, p i ≤ 6) (k : ℕ) :
    Finite (Walk p k) := by
  let en : (Fin n → ℕ) → (Fin n → Fin 7) := fun q i => ⟨min (q i) 6, by omega⟩
  let de : (Fin n → Fin 7) → (Fin n → ℕ) := fun q i => (q i).val
  have := (List.finite_length_le (Fin n → Fin 7) k).to_subtype
  let f : Walk p k → {L : List (Fin n → Fin 7) | L.length ≤ k} := fun L =>
    ⟨L.val.map en, by simpa using L.property.2.2.2.le⟩
  apply Finite.of_injective f
  have hinv (L : Walk p k) : (f L).val.map de = L.val := by
    have hh := (OMA.R_oeis_a227603_R1.path_bounds p L.val L.property.2.1).2
    change (L.val.map en).map de = L.val
    rw [List.map_map, List.map_congr_left (g := id)]
    · simp
    · intro q hq
      funext i
      exact min_eq_left ((hh q (List.mem_cons_of_mem _ hq) i).trans (hp i))
  intro L L' h
  apply Subtype.ext
  rw [← hinv L, h, hinv]

private def walk_cons {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p) (k : ℕ) :
    (Σ r : DropIndex p, Walk (drop p r) k) → Walk p (k + 1) := fun ⟨r, L⟩ =>
  ⟨drop p r :: L.val, by
    obtain ⟨hl, hc, hm, hn⟩ := L.property
    refine ⟨by simpa using hl, List.isChain_cons_cons.mpr ⟨drop_step p r, hc⟩, ?_, by simp [hn]⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hm q hq⟩

private lemma walk_cons_bijective {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p)
    (h₆ : ∀ i, p i ≤ 6) (k : ℕ) : Function.Bijective (walk_cons hp k) := by
  constructor
  · intro ⟨r, L⟩ ⟨s, K⟩ he
    have h : drop p r :: L.val = drop p s :: K.val := congrArg Subtype.val he
    obtain ⟨hr, hL⟩ := List.cons.inj h
    obtain rfl := drop_injective p hr
    congr
    exact Subtype.ext hL
  · intro ⟨L, hl, hc, hm, hn⟩
    cases L with
    | nil => simp at hn
    | cons q L =>
      obtain ⟨hedge, hchain⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨r, rfl⟩ := drop_surjective h₆ (hm q (by simp)) hedge
      refine ⟨⟨r, ⟨L, by simpa using hl, hchain, ?_, by simpa using hn⟩⟩, rfl⟩
      intro q hq
      exact hm q (List.mem_cons_of_mem _ hq)

private lemma walk_card_succ {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p)
    (h₆ : ∀ i, p i ≤ 6) (k : ℕ) :
    Nat.card (Walk p (k + 1)) = ∑ r : DropIndex p, Nat.card (Walk (drop p r) k) := by
  have (r : DropIndex p) := finite_walk (drop_bound h₆ r) k
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.ofBijective _ (walk_cons_bijective hp h₆ k)).symm

private lemma walk_card_zero {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p) :
    Nat.card (Walk p 0) = if p = 0 then 1 else 0 := by
  by_cases h : p = 0
  · have : Unique (Walk p 0) :=
      ⟨⟨⟨[], by simpa [List.mem_singleton] using And.intro h hp⟩⟩,
        fun L => Subtype.ext (List.length_eq_zero_iff.mp L.property.2.2.2)⟩
    rw [if_pos h, Nat.card_unique]
  · have : IsEmpty (Walk p 0) := ⟨fun ⟨L, hl, _, _, hn⟩ => by
      obtain rfl := List.length_eq_zero_iff.mp hn
      simp_all⟩
    simp [h]

private def mass {n : ℕ} (p : Fin n → ℕ) : ℤ := ∑ i, profile p i

private lemma mass_nonneg {n : ℕ} (p : Fin n → ℕ) : 0 ≤ mass p :=
  Finset.sum_nonneg fun i _ => profile_nonneg p i

private lemma walk_mass {n : ℕ} (k : ℕ) (p : Fin n → ℕ)
    (hp : Monotone p) (h₆ : ∀ i, p i ≤ 6) (L : Walk p k) :
    (k : ℤ) ≤ mass p := by
  induction k generalizing p with
  | zero => exact mass_nonneg p
  | succ k ih =>
    obtain ⟨⟨r, K⟩, _⟩ := (walk_cons_bijective hp h₆ k).surjective L
    obtain ⟨d, _, hd⟩ := drop_determinant hp h₆ r
    have h := ih _ (drop_mono hp r) (drop_bound h₆ r) K
    change (d : ℤ) + 1 = mass p - mass (drop p r) at hd
    omega

private lemma coeff_X_pow_mul_lt (F : B) {m d : ℕ} (h : m < d) :
    PowerSeries.coeff m (t ^ d * F) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨a, b⟩ hab
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  simp [PowerSeries.coeff_X_pow, show a ≠ d by omega]

/-- The determinant solves the path recurrence, with exponential normalization in
the number of steps. -/
private lemma det_counts {n : ℕ} (k m : ℕ) (p : Fin n → ℕ)
    (hp : Monotone p) (h₆ : ∀ i, p i ≤ 6) :
    (k.factorial : ℝ) * PowerSeries.coeff k (PowerSeries.coeff m (detBoard (profile p))) =
      if (m : ℤ) + k = mass p then (Nat.card (Walk p k) : ℝ) else 0 := by
  classical
  induction k generalizing m p with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Nat.cast_zero, add_zero, walk_card_zero hp]
    change PowerSeries.coeff m (ct (detBoard (profile p))) = _
    rw [ct_board (profile_mono p) (profile_nonneg p)]
    by_cases h : p = 0
    · have h' := (profile_zero p).mpr h
      have hm : mass p = 0 := by simp [mass, h']
      rw [if_pos h', if_pos h, hm, PowerSeries.coeff_one]
      simp
    · simp [h, mt (profile_zero p).mp h]
  | succ k ih =>
    have hsum : dz (detBoard (profile p)) =
        ∑ r : DropIndex p, detBoard (Function.update (profile p) r.val (profile p r.val - 1)) := by
      rw [dz_board, ← Finset.sum_subtype (p := fun r => (above p r).Nonempty)
        (Finset.univ.filter fun r => (above p r).Nonempty) (fun i => by simp)
        (fun i => detBoard (Function.update (profile p) i (profile p i - 1)))]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have he : profile p i = 0 := by
        have h : ¬ (above p i).Nonempty := by simpa using hi
        simp [profile, Finset.not_nonempty_iff_eq_empty.mp h]
      exact det_zero_step (profile_mono p) (profile_nonneg p) i he
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_right_comm,
      ← dz_coeff, hsum, map_sum, map_sum, Finset.sum_mul, walk_card_succ hp h₆, Nat.cast_sum]
    have hite :
        (∑ r : DropIndex p, if (m : ℤ) + ↑(k + 1) = mass p then
          (Nat.card (Walk (drop p r) k) : ℝ) else 0) =
        if (m : ℤ) + ↑(k + 1) = mass p then
          (∑ r : DropIndex p, (Nat.card (Walk (drop p r) k) : ℝ)) else 0 := by
      rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← hite]
    simp_rw [mul_comm _ (k.factorial : ℝ)]
    apply Finset.sum_congr rfl
    intro r _
    obtain ⟨d, hd, hm⟩ := drop_determinant hp h₆ r
    change (d : ℤ) + 1 = mass p - mass (drop p r) at hm
    rw [hd]
    by_cases hmd : m < d
    · rw [coeff_X_pow_mul_lt _ hmd, map_zero, mul_zero]
      by_cases he : (m : ℤ) + ↑(k + 1) = mass p
      · have : IsEmpty (Walk (drop p r) k) :=
          ⟨fun K => by
            have := walk_mass k _ (drop_mono hp r) (drop_bound h₆ r) K
            omega⟩
        simp
      · rw [if_neg he]
    · have hdm : d ≤ m := Nat.le_of_not_gt hmd
      have h : PowerSeries.coeff m (t ^ d * detBoard (profile (drop p r))) =
          PowerSeries.coeff (m - d) (detBoard (profile (drop p r))) := by
        simpa only [Nat.sub_add_cancel hdm] using
          PowerSeries.coeff_X_pow_mul (detBoard (profile (drop p r))) d (m - d)
      rw [h, ih (m - d) _ (drop_mono hp r) (drop_bound h₆ r)]
      have he : ((m - d : ℕ) : ℤ) + (k : ℤ) = mass (drop p r) ↔
          (m : ℤ) + ((k + 1 : ℕ) : ℤ) = mass p := by omega
      rw [if_congr he rfl rfl]

private lemma deficit_card (n m : ℕ) (hm : m ≤ 6 * n) :
    Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m} =
      Nat.card (Walk (fun _ : Fin n => 6) (6*n-m)) := by
  change Nat.card {L : List (Fin n → ℕ) // IsPath n L ∧ 6*n+1-L.length=m} = _
  let f : Walk (fun _ : Fin n => 6) (6*n-m) →
      {L : List (Fin n → ℕ) // IsPath n L ∧ 6*n+1-L.length=m} := fun L =>
    ⟨(fun _ => 6) :: L.val, ⟨rfl, L.property.1, L.property.2.1, L.property.2.2.1⟩, by
      simp only [List.length_cons, L.property.2.2.2]
      omega⟩
  apply (Nat.card_congr (Equiv.ofBijective f ?_)).symm
  constructor
  · intro L L' he
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val he)).2
  · intro ⟨L, ⟨head, last, chain, mono⟩, hdef⟩
    cases L with
    | nil => simp at head
    | cons p L =>
      have he : p = fun _ => 6 := Option.some.inj head
      subst p
      have hbound := (OMA.R_oeis_a227603_R1.path_bounds _ _ chain).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hbound
      have hlen : L.length = 6*n-m := by
        simp only [List.length_cons] at hdef
        omega
      exact ⟨⟨L, last, chain, mono, hlen⟩, rfl⟩

private def rectangularRows (n : ℤ) (d : ℕ) : Matrix (Fin 6) (Fin 6) B :=
  Matrix.of fun i j => row (min i.val d) j (n + (↑(i.val - min i.val d) : ℤ))

private lemma rectangularRows_step (n : ℤ) (d : ℕ) :
    (rectangularRows n d).det = (rectangularRows n (d + 1)).det := by
  refine Matrix.det_eq_of_forall_row_eq_smul_add_pred
    (fun i : Fin 5 => if d < i.val + 1 then t else 0) (by intro j; rfl) ?_
  intro i j
  change row (min (i.val + 1) d) j (n + ↑(i.val + 1 - min (i.val + 1) d)) =
    row (min (i.val + 1) (d + 1)) j (n + ↑(i.val + 1 - min (i.val + 1) (d + 1))) +
      (if d < i.val + 1 then t else 0) * row (min i.val d) j (n + ↑(i.val - min i.val d))
  by_cases h : d < i.val + 1
  · have h' : d ≤ i.val := by omega
    rw [if_pos h, min_eq_right h.le, min_eq_right h', min_eq_right (by omega : d + 1 ≤ i.val + 1),
      row_succ,
      show (n + (↑(i.val + 1 - (d + 1)) : ℤ)) = n + ↑(i.val - d) by congr 2; omega,
      show (n + (↑(i.val + 1 - d) : ℤ)) = n + ↑(i.val - d) + 1 by omega,
      sub_add_cancel]
  · have h' : i.val + 1 ≤ d := by omega
    rw [if_neg h, min_eq_left h', min_eq_left (by omega : i.val + 1 ≤ d + 1), zero_mul, add_zero]

/-- Equal threshold counts let row operations remove the successive differences. -/
private lemma det_rectangle (n : ℕ) :
    detBoard (fun _ => (n : ℤ)) = (Matrix.of fun i j : Fin 6 => col j ((n : ℤ) + i.val)).det := by
  have hh (d : ℕ) : (rectangularRows n d).det = (rectangularRows n 0).det := by
    induction d with
    | zero => rfl
    | succ d ih => exact (rectangularRows_step n d).symm.trans ih
  have h₅ : rectangularRows n 5 = board (fun _ => (n : ℤ)) := by
    apply Matrix.ext
    intro i j
    change row (min i.val 5) j (↑n + ↑(i.val - min i.val 5)) = row i j n
    rw [min_eq_left (show i.val ≤ 5 by omega), Nat.sub_self, Int.natCast_zero, add_zero]
  rw [detBoard, ← h₅, hh]
  congr 1
  ext i j
  simp [rectangularRows, row]

private abbrev Compositions (m : ℕ) : Finset (Fin 6 →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ m

private lemma composition_le {m : ℕ} {s : Fin 6 →₀ ℕ} (hs : s ∈ Compositions m) (i : Fin 6) :
    s i ≤ m := by
  rw [← (Finset.mem_finsuppAntidiag.mp hs).1]
  exact Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ i)

private def shifted (s : Fin 6 →₀ ℕ) (j : Fin 6) : ℕ := j.val + s j

private def weights (s : Fin 6 →₀ ℕ) : ℝ :=
  ∏ j : Fin 6, ((j.val.multichoose (s j) : ℕ) : ℝ)

private def factorialMatrix (n : ℕ) (s : Fin 6 →₀ ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => ((n + i.val - shifted s j).factorial : ℝ)⁻¹

private lemma rectangular_coeff (n m : ℕ) (hn : m + 5 ≤ n) :
    PowerSeries.coeff (6*n-m) (PowerSeries.coeff m (detBoard (fun _ => (n : ℤ)))) =
      ∑ s ∈ Compositions m, weights s * (factorialMatrix n s).det := by
  rw [det_rectangle, Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, map_zsmul, Matrix.of_apply, PowerSeries.coeff_prod, Finset.smul_sum]
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.det_apply, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, map_zsmul]
  simp only [zsmul_eq_mul]
  rw [mul_left_comm (weights s)]
  congr 1
  have hle (j : Fin 6) : shifted s j ≤ n + (σ j).val := by
    have := composition_le hs j
    have := j.isLt
    unfold shifted
    omega
  have hsum : (∑ j : Fin 6, (n + (σ j).val - shifted s j)) = 6*n-m := by
    have he (j : Fin 6) := Nat.sub_add_cancel (hle j)
    have h₁ := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 6))) rfl (fun j _ => he j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul] at h₁
    have h₂ : (∑ j : Fin 6, shifted s j) = (∑ j : Fin 6, j.val) + m := by
      simp only [shifted, Finset.sum_add_distrib, (Finset.mem_finsuppAntidiag.mp hs).1]
    rw [h₂, Equiv.sum_comp σ Fin.val] at h₁
    omega
  have hentry (j : Fin 6) :
      PowerSeries.coeff (s j) (col j ((n : ℤ) + (σ j).val)) =
        PowerSeries.monomial (n + (σ j).val - shifted s j)
          ((j.val.multichoose (s j) : ℝ) * factorialMatrix n s (σ j) j) := by
    have harg : (n : ℤ) + (σ j).val - j.val - s j =
        (↑(n + (σ j).val - shifted s j) : ℤ) := by
      rw [Nat.cast_sub (hle j)]
      push_cast [shifted]
      ring
    rw [col_coeff, harg, g, if_neg (Int.natCast_nonneg _).not_gt, Int.toNat_natCast, ← map_zsmul]
    congr 1
    simp [factorialMatrix, zsmul_eq_mul]
  simp_rw [hentry]
  rw [PowerSeries.prod_monomial, hsum, PowerSeries.coeff_monomial, if_pos rfl,
    Finset.prod_mul_distrib, weights]

private def V (s : Fin 6 →₀ ℕ) : ℝ :=
  (Matrix.vandermonde fun j => (shifted s j : ℝ)).det

private lemma sign_reverse : Equiv.Perm.sign (Fin.revPerm (n := 6)) = -1 := by
  have he : Fin.revPerm (n := 6) =
      Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3 := by
    ext i
    fin_cases i <;> decide
  rw [he, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  decide

private lemma vandermonde_neg (v : Fin 6 → ℝ) :
    (Matrix.vandermonde fun j => -v j).det = -(Matrix.vandermonde v).det := by
  have h : Matrix.vandermonde (fun j => -v j) =
      Matrix.of (fun i j : Fin 6 => (-1 : ℝ) ^ j.val * Matrix.vandermonde v i j) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.vandermonde_apply, Matrix.of_apply]
    rw [← mul_pow, neg_one_mul]
  rw [h, Matrix.det_mul_row (fun j => (-1 : ℝ) ^ j.val) (Matrix.vandermonde v)]
  have hs : (∏ j : Fin 6, (-1 : ℝ) ^ j.val) = -1 := by
    rw [Finset.prod_pow_eq_pow_sum]
    norm_num [Fin.sum_univ_succ]
  rw [hs, neg_one_mul]

/-- Factoring a factorial out of each column leaves falling factorials of successive
degrees, whose determinant is Vandermonde. -/
private lemma det_factorialMatrix (n m : ℕ) (hn : m + 5 ≤ n)
    (s : Fin 6 →₀ ℕ) (hs : s ∈ Compositions m) :
    (factorialMatrix n s).det = V s / ∏ j : Fin 6, ((n + 5 - shifted s j).factorial : ℝ) := by
  let v (j : Fin 6) := n + 5 - shifted s j
  let P := Matrix.of fun j i : Fin 6 => (descPochhammer ℝ i.val).eval (v j : ℝ)
  let Q := P.submatrix id Fin.revPerm
  have hle (j : Fin 6) : shifted s j ≤ n := by
    have := composition_le hs j
    have := j.isLt
    unfold shifted
    omega
  have hQ : (factorialMatrix n s)ᵀ =
      Matrix.of (fun j i : Fin 6 => ((v j).factorial : ℝ)⁻¹ * Q j i) := by
    apply Matrix.ext
    intro j i
    change ((n + i.val - shifted s j).factorial : ℝ)⁻¹ =
      ((v j).factorial : ℝ)⁻¹ * (descPochhammer ℝ i.rev.val).eval (v j : ℝ)
    have hir : i.rev.val = 5 - i.val := by rw [Fin.val_rev]; omega
    have hv : i.rev.val ≤ v j := by dsimp [v]; have := hle j; omega
    have harg : v j - i.rev.val = n + i.val - shifted s j := by
      dsimp [v]
      have := hle j
      have := i.isLt
      omega
    rw [← harg, descPochhammer_eval_eq_descFactorial]
    have he := Nat.factorial_mul_descFactorial hv
    have he' : ((v j - i.rev.val).factorial : ℝ) * ((v j).descFactorial i.rev.val : ℝ) =
        ((v j).factorial : ℝ) := by exact_mod_cast he
    rw [← he', mul_inv_rev, mul_assoc]
    have hpos : (0 : ℝ) < ((v j).descFactorial i.rev.val : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hv
    field_simp [hpos.ne']
  have hP : P.det = (Matrix.vandermonde fun j => (v j : ℝ)).det := by
    symm
    exact Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
      (fun i => by simp [descPochhammer_natDegree]) (fun i => monic_descPochhammer ℝ i.val)
  have he : (fun j => (v j : ℝ)) = fun j => -(shifted s j : ℝ) + ((n : ℝ) + 5) := by
    funext j
    dsimp [v]
    rw [Nat.cast_sub (by have := hle j; omega), Nat.cast_add]
    norm_num
    ring
  rw [← Matrix.det_transpose (factorialMatrix n s), hQ,
    Matrix.det_mul_column (fun j => ((v j).factorial : ℝ)⁻¹) Q]
  simp only [Q, Matrix.det_permute', sign_reverse, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_mul, hP, he, Matrix.det_vandermonde_add, vandermonde_neg, neg_neg,
    Finset.prod_inv_distrib, V, div_eq_mul_inv]
  ring


private lemma coeff_det (M : Matrix (Fin 6) (Fin 6) Z) (m : ℕ) :
    PowerSeries.coeff m M.det =
      ∑ s ∈ Compositions m, (Matrix.of fun i j => PowerSeries.coeff (s j) (M i j)).det := by
  rw [Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, map_zsmul, PowerSeries.coeff_prod, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [Matrix.det_apply, Units.smul_def]

private def negBin (j : ℕ) : Z := (PowerSeries.invOneSubPow ℝ j).val

private lemma negBin_add (j i : ℕ) : negBin (j + i) = negBin j * negBin i := by
  simp [negBin, PowerSeries.invOneSubPow_add]

private lemma coeff_negBin (j s : ℕ) :
    PowerSeries.coeff s (negBin j) = (j.multichoose s : ℝ) := by
  cases j with
  | zero =>
    cases s <;> simp [negBin, PowerSeries.invOneSubPow_zero, PowerSeries.coeff_one]
  | succ j =>
    rw [negBin, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.multichoose_eq, show j + 1 + s - 1 = j + s by omega, Nat.choose_symm_of_eq_add rfl]

private lemma ascFactorial_multichoose (j s : ℕ) :
    j.ascFactorial s = s.factorial * j.multichoose s := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose', Nat.multichoose_eq]

private lemma multichoose_moment (j i s : ℕ) :
    j.multichoose s * (j + s).ascFactorial i =
      j.ascFactorial i * (j + i).multichoose s := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos s)
  calc
    _ = j.ascFactorial (s + i) := by
      rw [← Nat.mul_assoc, ← ascFactorial_multichoose, Nat.ascFactorial_mul_ascFactorial]
    _ = _ := by
      rw [Nat.add_comm s i, ← Nat.ascFactorial_mul_ascFactorial, ascFactorial_multichoose (j + i) s]
      ac_rfl

private def rising (v : Fin 6 → ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => (ascPochhammer ℝ i.val).eval (v j : ℝ)

private lemma det_rising (v : Fin 6 → ℕ) :
    (rising v).det = (Matrix.vandermonde fun j => (v j : ℝ)).det := by
  rw [← Matrix.det_transpose (rising v)]
  symm
  exact Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
    (fun i => ascPochhammer_natDegree _ _) (fun i => monic_ascPochhammer _ _)

private def moments : Matrix (Fin 6) (Fin 6) Z :=
  Matrix.of fun i j => PowerSeries.mk fun s =>
    (j.val.multichoose s : ℝ) * (ascPochhammer ℝ i.val).eval ((j.val + s : ℕ) : ℝ)

private lemma coeff_moments (m : ℕ) :
    PowerSeries.coeff m moments.det = ∑ s ∈ Compositions m, weights s * V s := by
  rw [coeff_det]
  apply Finset.sum_congr rfl
  intro s _
  change (Matrix.of fun i j : Fin 6 =>
    PowerSeries.coeff (s j) (PowerSeries.mk fun u =>
      (j.val.multichoose u : ℝ) * (ascPochhammer ℝ i.val).eval ((j.val + u : ℕ) : ℝ))).det = _
  simp only [PowerSeries.coeff_mk]
  change (Matrix.of fun i j : Fin 6 =>
    (j.val.multichoose (s j) : ℝ) * rising (shifted s) i j).det = _
  rw [Matrix.det_mul_row (fun j => (j.val.multichoose (s j) : ℝ)) (rising (shifted s)),
    det_rising, V, weights]

set_option maxHeartbeats 1500000 in
/-- The rising-factorial moments factor into a power of `(1 - t)⁻¹` per row and per
column. The exponents in each direction sum to fifteen. -/
private lemma det_moments :
    moments.det = PowerSeries.C (V 0) * negBin 30 := by
  let M := (PowerSeries.C (R := ℝ)).mapMatrix (rising Fin.val)
  have he : moments =
      Matrix.of (fun i j : Fin 6 => negBin i.val *
        (negBin j.val * M i j)) := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro s
    simp only [moments, Matrix.of_apply, PowerSeries.coeff_mk, M, RingHom.mapMatrix_apply,
      Matrix.map_apply, rising]
    rw [mul_left_comm (negBin i.val), ← mul_assoc, ← negBin_add j.val i.val,
      PowerSeries.coeff_mul_C, coeff_negBin]
    simp only [← Nat.cast_ascFactorial]
    rw [mul_comm ((j.val + i.val).multichoose s : ℝ)]
    exact_mod_cast multichoose_moment j.val i.val s
  let M' := Matrix.of (fun i j : Fin 6 => negBin j.val * M i j)
  rw [he]
  change (Matrix.of (fun i j : Fin 6 => negBin i.val * M' i j)).det = _
  rw [Matrix.det_mul_column (fun i => negBin i.val) M']
  dsimp only [M']
  rw [Matrix.det_mul_row (fun j : Fin 6 => negBin j.val) M]
  have hprod : (∏ i : Fin 6, negBin i.val) = negBin 15 := by
    have hh (S : Finset (Fin 6)) : (∏ i ∈ S, negBin i.val) = negBin (∑ i ∈ S, i.val) := by
      induction S using Finset.induction_on with
      | empty => simp [negBin, PowerSeries.invOneSubPow_zero]
      | insert i S hi ih => rw [prod_insert hi, sum_insert hi, ih, negBin_add]
    rw [hh]
    congr 1
  have hM : M.det = PowerSeries.C (V 0) := by
    rw [← RingHom.map_det, det_rising]
    rfl
  rw [hprod, hM, ← mul_assoc, ← negBin_add, mul_comm]

private lemma homogeneous_sum (m : ℕ) :
    (∑ s ∈ Compositions m, weights s * V s) = V 0 * ((m + 29).choose 29 : ℝ) := by
  rw [← coeff_moments, det_moments, mul_comm, PowerSeries.coeff_mul_C, coeff_negBin,
    Nat.multichoose_eq, show 30 + m - 1 = m + 29 by omega, Nat.choose_symm_of_eq_add
      (show m + 29 = m + 29 from rfl), mul_comm]

private def H (n : ℕ) : ℝ :=
  ((6*n).factorial : ℝ) * (∏ j ∈ Finset.range 6, (j.factorial : ℝ)) /
    ∏ j ∈ Finset.range 6, ((n+j).factorial : ℝ)

private lemma H_eq (n : ℕ) :
    H n = ((6*n).factorial : ℝ) * V 0 /
      ∏ j : Fin 6, ((n + 5 - j.val).factorial : ℝ) := by
  have hv : V 0 = ∏ j ∈ Finset.range 6, (j.factorial : ℝ) := by
    simp only [V, shifted, Finsupp.zero_apply, add_zero, Matrix.det_vandermonde_id_eq_superFactorial]
    norm_num [Finset.prod_range_succ, Nat.superFactorial, Nat.factorial]
  have hprod :
      (∏ j ∈ Finset.range 6, ((n + j).factorial : ℝ)) =
        ∏ j : Fin 6, ((n + 5 - j.val).factorial : ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine (Equiv.prod_comp Fin.revPerm (fun j : Fin 6 => ((n + j.val).factorial : ℝ))).symm.trans ?_
    apply Finset.prod_congr rfl
    intro j _
    have hj : n + j.rev.val = n + 5 - j.val := by rw [Fin.val_rev]; omega
    simp only [Fin.revPerm_apply, hj]
  rw [H, hv, hprod]

private lemma V_zero_pos : 0 < V 0 := by
  rw [V, Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  change 0 < (shifted 0 j : ℝ) - (shifted 0 i : ℝ)
  simp only [shifted, Finsupp.zero_apply, add_zero]
  have hlt : i < j := Finset.mem_Ioi.mp hj
  exact sub_pos.mpr (by exact_mod_cast Fin.lt_def.mp hlt)

private def correction (n m : ℕ) (s : Fin 6 →₀ ℕ) : ℝ :=
  ((6*n-m).factorial : ℝ) / ((6*n).factorial : ℝ) *
    ∏ j : Fin 6, ((n + 5 - j.val).factorial : ℝ) / ((n + 5 - shifted s j).factorial : ℝ)

private lemma count_normalized (n m : ℕ) (hn : m + 5 ≤ n) :
    (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m} : ℝ) / H n =
      ∑ s ∈ Compositions m, (weights s * V s / V 0) * correction n m s := by
  have hm : m ≤ 6 * n := by omega
  have h := det_counts (6*n-m) m (fun _ : Fin n => 6) monotone_const (fun _ => le_rfl)
  have he : (m : ℤ) + (↑(6*n-m) : ℤ) = mass (fun _ : Fin n => 6) := by
    rw [mass, profile_full, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.cast_sub hm, Nat.cast_mul]
  rw [if_pos he, profile_full, rectangular_coeff n m hn] at h
  rw [deficit_card n m hm, ← h, H_eq, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  rw [det_factorialMatrix n m hn s hs, correction, Finset.prod_div_distrib]
  have hnz₀ : (V 0 : ℝ) ≠ 0 := V_zero_pos.ne'
  have hnz₁ : (((6*n).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hnz₂ : (∏ j : Fin 6, ((n + 5 - j.val).factorial : ℝ)) ≠ 0 := by positivity
  have hnz₃ : (∏ j : Fin 6, ((n + 5 - shifted s j).factorial : ℝ)) ≠ 0 := by positivity
  field_simp [hnz₀, hnz₁, hnz₂, hnz₃]

private lemma tendsto_falling (a b : ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => (descPochhammer ℝ d).eval (a * (n : ℝ) + b) / (n : ℝ)^d)
      atTop (𝓝 (a^d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (b - d) (0 : ℝ) a
      (d := (1 : ℝ)) one_ne_zero
    have hh := ih.mul h
    simp only [zero_add, one_mul, div_one] at hh
    rw [pow_succ]
    refine hh.congr fun n => ?_
    rw [descPochhammer_succ_eval, pow_succ, mul_div_mul_comm]
    congr 2
    ring

private lemma factorial_split {k n : ℕ} (h : k ≤ n) :
    ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) = n.factorial := by
  exact_mod_cast Nat.factorial_mul_descFactorial h

private lemma correction_limit (m : ℕ) (s : Fin 6 →₀ ℕ) (hs : s ∈ Compositions m) :
    Tendsto (fun n => correction n m s) atTop (𝓝 ((1/6 : ℝ)^m)) := by
  have htop : Tendsto (fun n : ℕ => ∏ j : Fin 6,
      ((n + 5 - j.val).descFactorial (s j) : ℝ) / (n : ℝ)^(s j)) atTop (𝓝 1) := by
    rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin 6)))]
    apply tendsto_finsetProd
    intro j _
    have h := tendsto_falling 1 (5 - (j.val : ℝ)) (s j)
    rw [one_pow] at h
    refine h.congr fun n => ?_
    simp only [one_mul, ← descPochhammer_eval_eq_descFactorial]
    rw [Nat.cast_sub (by have := j.isLt; omega)]
    push_cast
    ring_nf
  have hbot : Tendsto (fun n : ℕ => ((6*n).descFactorial m : ℝ) / (n : ℝ)^m)
      atTop (𝓝 ((6 : ℝ)^m)) := by
    refine (tendsto_falling 6 0 m).congr fun n => ?_
    simp only [add_zero, ← descPochhammer_eval_eq_descFactorial, Nat.cast_mul, Nat.cast_ofNat]
  have hlim := htop.div hbot (by positivity)
  rw [show (1 : ℝ) / 6^m = (1/6)^m by rw [div_pow, one_pow]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 5)] with n hn
  have hs' := (Finset.mem_finsuppAntidiag.mp hs).1
  have hns : (n : ℝ)^m ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hmn : m ≤ 6*n := by omega
  have hd : (0 : ℝ) < ((6*n).descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hmn
  change (∏ j : Fin 6, ((n + 5 - j.val).descFactorial (s j) : ℝ) / (n : ℝ)^(s j)) /
    (((6*n).descFactorial m : ℝ) / (n : ℝ)^m) = correction n m s
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hs', correction]
  have hfac (j : Fin 6) :
      ((n + 5 - j.val).factorial : ℝ) / ((n + 5 - shifted s j).factorial : ℝ) =
        ((n + 5 - j.val).descFactorial (s j) : ℝ) := by
    have hle : s j ≤ n + 5 - j.val := by
      have := composition_le hs j
      have := j.isLt
      omega
    have he : n + 5 - j.val - s j = n + 5 - shifted s j := by simp [shifted, Nat.sub_sub]
    rw [← factorial_split hle, he]
    field_simp
  simp_rw [hfac]
  rw [← factorial_split hmn]
  field_simp [hns, hd.ne']

private lemma limit_normalized (m : ℕ) :
    Tendsto (fun n : ℕ => (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m} : ℝ) / H n)
      atTop (𝓝 (((m+29).choose 29 : ℝ) * (1/6 : ℝ)^m)) := by
  have h := tendsto_finsetSum (Compositions m) (fun s hs =>
    (correction_limit m s hs).const_mul (weights s * V s / V 0))
  have he :
      (∑ s ∈ Compositions m, (weights s * V s / V 0) * (1/6 : ℝ)^m) =
        ((m+29).choose 29 : ℝ) * (1/6 : ℝ)^m := by
    rw [← Finset.sum_mul, ← Finset.sum_div, homogeneous_sum]
    rw [mul_comm (V 0), mul_div_cancel_right₀ _ V_zero_pos.ne']
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 5)] with n hn
  exact (count_normalized n m hn).symm

end
end A227603

theorem solution : OMA.R_oeis_a227603_R1.H1 :=
  A227603.limit_normalized
end Sol_0
namespace Sol_1
/-
# A uniform bound for the step deficit

Encode each jump by the new value of its changing coordinate. The resulting word has
one letter per jump and its prefix counts satisfy the ballot inequalities up to an
error of at most the deficit. Prepending ballot words with sufficiently spaced row
counts absorbs this error. The hook formula for the two resulting shapes bounds the
ratio of their word counts by a polynomial in the deficit times its geometric weight.
-/

open OMA.S_oeis_a227603 OMA.R_oeis_a227603_R1
open Finset
open scoped Nat

namespace A227603

private abbrev Row := Fin 6

private def height {n : ℕ} (p : Fin n → ℕ) (i : Row) : ℕ :=
  (univ.filter fun j => p j ≤ i.val).card

private theorem height_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (height p) :=
  fun _ _ h => card_le_card (fun _ hj => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hj).2.trans h⟩)

/-- The new value identifies the changing coordinate as the first one above it. -/
private noncomputable def letter {n : ℕ} (p q : Fin n → ℕ) : Row := by
  classical
  exact if h : Step p q then ⟨min 5 (q (Classical.choose h)), by omega⟩ else 0

private theorem letter_val {n : ℕ} {p q : Fin n → ℕ} {j : Fin n}
    (hj : q j < p j) (he : ∀ i, i ≠ j → q i = p i) (hp : p j ≤ 6) :
    (letter p q).val = q j := by
  classical
  have h : Step p q := ⟨j, hj, he⟩
  have ej : Classical.choose h = j := by
    by_contra hn
    have := (Classical.choose_spec h).1
    rw [he _ hn] at this
    exact (lt_irrefl _ this)
  simp [letter, dif_pos h, ej, min_eq_right (by omega : q j ≤ 5)]

private theorem letter_inj {n : ℕ} {p q r : Fin n → ℕ}
    (hq : Step p q) (hr : Step p r) (hqm : Monotone q) (hrm : Monotone r)
    (hp : ∀ j, p j ≤ 6) (h : letter p q = letter p r) : q = r := by
  obtain ⟨j, hj, hje⟩ := hq
  obtain ⟨k, hk, hke⟩ := hr
  have e := congrArg Fin.val h
  rw [letter_val hj hje (hp j), letter_val hk hke (hp k)] at e
  have hjk : j = k := by
    rcases lt_trichotomy j k with hlt | heq | hlt
    · have hle := hrm hlt.le
      rw [hke _ hlt.ne, ← e] at hle
      omega
    · exact heq
    · have hle := hqm hlt.le
      rw [hje _ hlt.ne, e] at hle
      omega
  subst k
  funext i
  by_cases hi : i = j
  · simpa [hi] using e
  · rw [hje _ hi, hke _ hi]

private theorem height_step {n : ℕ} {p q : Fin n → ℕ} (h : Step p q)
    (hp : ∀ j, p j ≤ 6) (i : Row) :
    height p i + (if letter p q = i then 1 else 0) ≤ height q i := by
  obtain ⟨j, hj, he⟩ := h
  have hs : (univ.filter fun k => p k ≤ i.val) ⊆ (univ.filter fun k => q k ≤ i.val) := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hki := (mem_filter.mp hk).2
    by_cases hkj : k = j
    · subst k
      omega
    · rwa [he _ hkj]
  split_ifs with hi
  · have eq := letter_val hj he (hp j)
    have hval : i.val = q j := (congrArg Fin.val hi.symm).trans eq
    exact Nat.succ_le_of_lt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs, fun e => by
        have hmem : j ∈ univ.filter (fun k => q k ≤ i.val) := by simp [hval]
        rw [← e] at hmem
        have := (mem_filter.mp hmem).2
        omega⟩))
  · simpa [height] using card_le_card hs

private noncomputable def codeFrom {n : ℕ} (p : Fin n → ℕ) : List (Fin n → ℕ) → List Row
  | [] => []
  | q :: t => letter p q :: codeFrom q t

private noncomputable def code {n : ℕ} : List (Fin n → ℕ) → List Row
  | [] => []
  | p :: t => codeFrom p t

private theorem codeFrom_length {n : ℕ} (p : Fin n → ℕ) (t : List (Fin n → ℕ)) :
    (codeFrom p t).length = t.length := by
  induction t generalizing p with
  | nil => rfl
  | cons q t ih => simp [codeFrom, ih]

private theorem codeFrom_inj {n : ℕ} {p : Fin n → ℕ} {t u : List (Fin n → ℕ)}
    (ht : (p :: t).IsChain Step) (hu : (p :: u).IsChain Step)
    (hmt : ∀ q ∈ t, Monotone q) (hmu : ∀ q ∈ u, Monotone q)
    (hp : ∀ i, p i ≤ 6) (he : codeFrom p t = codeFrom p u) : t = u := by
  induction t generalizing p u with
  | nil => cases u <;> simp_all [codeFrom]
  | cons q t ih =>
    cases u with
    | nil => simp [codeFrom] at he
    | cons r u =>
      obtain ⟨hqt, ht⟩ := List.isChain_cons_cons.mp ht
      obtain ⟨hru, hu⟩ := List.isChain_cons_cons.mp hu
      simp only [codeFrom, List.cons.injEq] at he
      have eq := letter_inj hqt hru (hmt q (by simp)) (hmu r (by simp)) hp he.1
      subst r
      have hq : ∀ i, q i ≤ 6 := fun i =>
        ((path_bounds p (q :: t) (List.isChain_cons_cons.mpr ⟨hqt, ht⟩)).2 q (by simp) i).trans (hp i)
      exact congrArg (q :: ·) (ih ht hu (fun x hx => hmt x (by simp [hx]))
        (fun x hx => hmu x (by simp [hx])) hq he.2)

private theorem code_injOn (n : ℕ) : Set.InjOn (@code n) {L | IsPath n L} := by
  intro L hL M hM he
  change IsPath n L at hL
  change IsPath n M at hM
  cases L with
  | nil => simp [IsPath] at hL
  | cons p t =>
    cases M with
    | nil => simp [IsPath] at hM
    | cons q u =>
      obtain ⟨h, _, ht, hmt⟩ := hL
      obtain ⟨h', _, hu, hmu⟩ := hM
      simp only [List.head?_cons, Option.some.injEq] at h h'
      subst p q
      exact congrArg ((fun _ : Fin n => 6) :: ·) (codeFrom_inj ht hu
        (fun x hx => hmt x (by simp [hx])) (fun x hx => hmu x (by simp [hx]))
        (fun _ => le_rfl) he)

/-- The prefix and suffix counts fit below the corresponding increases in height. -/
private theorem height_split {n : ℕ} {p z : Fin n → ℕ} {t : List (Fin n → ℕ)}
    (ht : (p :: t).IsChain Step) (hz : (p :: t).getLast? = some z)
    (hb : ∀ v ∈ p :: t, ∀ i, v i ≤ 6) (k : ℕ) :
    ∃ r : Fin n → ℕ, ∀ i : Row,
      height p i + ((codeFrom p t).take k).count i ≤ height r i ∧
      height r i + ((codeFrom p t).drop k).count i ≤ height z i := by
  induction t generalizing p k with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst z
    exact ⟨p, by simp [codeFrom]⟩
  | cons q t ih =>
    obtain ⟨he, ht'⟩ := List.isChain_cons_cons.mp ht
    have hz' : (q :: t).getLast? = some z := by simpa using hz
    have hb' : ∀ v ∈ q :: t, ∀ i, v i ≤ 6 := fun v hv => hb v (by simp [hv])
    have hs := height_step he (hb p (by simp))
    cases k with
    | zero =>
      obtain ⟨r, hr⟩ := ih ht' hz' hb' 0
      refine ⟨p, fun i => ⟨by simp, ?_⟩⟩
      have hi := hr i
      simp only [List.take_zero, List.drop_zero, List.count_nil, add_zero] at hi
      simp only [codeFrom, List.drop_zero, List.count_cons, beq_iff_eq]
      have hsi := hs i
      omega
    | succ k =>
      obtain ⟨r, hr⟩ := ih ht' hz' hb' k
      refine ⟨r, fun i => ⟨?_, ?_⟩⟩
      · simp only [codeFrom, List.take_succ_cons, List.count_cons, beq_iff_eq]
        have hsi := hs i
        have hi := (hr i).1
        omega
      · simpa [codeFrom] using (hr i).2

private theorem sum_counts (w : List Row) : ∑ i : Row, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib, ih, List.length_cons]
    simp

private theorem code_properties {n m : ℕ} {L : List (Fin n → ℕ)}
    (hL : IsPath n L) (hm : 6 * n + 1 - L.length = m) :
    (code L).length + m = 6 * n ∧
    (∀ i : Row, (code L).count i ≤ n ∧ n ≤ (code L).count i + m) ∧
    ∀ k (i j : Row), i ≤ j → ((code L).take k).count i ≤ ((code L).take k).count j + m := by
  cases L with
  | nil => simp [IsPath] at hL
  | cons p t =>
    obtain ⟨hh, hz, hc, _⟩ := hL
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst p
    have hb := path_bounds (fun _ : Fin n => 6) t hc
    let w := codeFrom (fun _ : Fin n => 6) t
    change w.length + m = 6 * n ∧ _ ∧ _
    have hl : w.length + m = 6 * n := by
      have hn : t.length ≤ 6 * n := by simpa [mul_comm] using hb.1
      simp only [List.length_cons] at hm
      dsimp [w]
      rw [codeFrom_length]
      omega
    have hh6 (i : Row) : height (fun _ : Fin n => 6) i = 0 := by
      simp [height, show ¬ 6 ≤ i.val by omega]
    have hh0 (i : Row) : height (fun _ : Fin n => 0) i = n := by simp [height]
    have splitAt (k : ℕ) : ∃ r : Fin n → ℕ, ∀ i : Row,
        (w.take k).count i ≤ height r i ∧ height r i + (w.drop k).count i ≤ n := by
      obtain ⟨r, hr⟩ := height_split hc hz hb.2 k
      exact ⟨r, fun i => by simpa [w, hh6, hh0] using hr i⟩
    have hupper (i : Row) : w.count i ≤ n := by
      obtain ⟨r, hr⟩ := splitAt 0
      simpa using (le_trans (Nat.le_add_left _ _) (hr i).2)
    have hsum : ∑ i : Row, (n - w.count i) = m := by
      have he : (∑ i : Row, (n - w.count i)) + ∑ i : Row, w.count i = 6 * n := by
        rw [← sum_add_distrib]
        simp [Nat.sub_add_cancel (hupper _), mul_comm]
      rw [sum_counts] at he
      omega
    have hlower (i : Row) : n ≤ w.count i + m := by
      have hi := single_le_sum (f := fun i => n - w.count i) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
      rw [hsum] at hi
      omega
    refine ⟨hl, fun i => ⟨hupper i, hlower i⟩, ?_⟩
    intro k i j hij
    change (w.take k).count i ≤ (w.take k).count j + m
    obtain ⟨r, hr⟩ := splitAt k
    have hi := (hr i).1
    have hj := (hr j).2
    have he : w.count j = (w.take k).count j + (w.drop k).count j := by
      rw [← List.count_append, List.take_append_drop]
    have hm := height_mono r hij
    have hn := hlower j
    omega

/-- A word stays in the chamber when started at the given row counts. -/
private def Good (d : Row → ℕ) (w : List Row) : Prop :=
  ∀ k, Monotone (fun i => d i + (w.take k).count i)

private def words (d : Row → ℕ) : Set (List Row) :=
  {w | Good 0 w ∧ ∀ i, w.count i = d i}

private theorem words_length {d : Row → ℕ} {w : List Row} (hw : w ∈ words d) :
    w.length = ∑ i, d i := by
  rw [← sum_counts, sum_congr rfl fun i _ => hw.2 i]

private theorem words_finite (d : Row → ℕ) : (words d).Finite :=
  (List.finite_length_le Row (∑ i, d i)).subset fun _ hw => (words_length hw).le

private theorem words_mono {d : Row → ℕ} {w : List Row} (hw : w ∈ words d) : Monotone d := by
  simpa [List.take_length, hw.2] using hw.1 w.length

private theorem good_append {a : Row → ℕ} {u w : List Row}
    (hu : u ∈ words a) (hw : Good a w) : Good 0 (u ++ w) := by
  intro k
  by_cases hk : k ≤ u.length
  · rw [List.take_append_of_le_length hk]
    exact hu.1 k
  · obtain ⟨j, rfl⟩ : ∃ j, k = u.length + j := ⟨k - u.length, by omega⟩
    simpa [List.take_length_add_append, List.count_append, hu.2] using hw j

private def dec (d : Row → ℕ) (i : Row) : Row → ℕ :=
  Function.update d i (d i - 1)

private theorem sum_dec {d : Row → ℕ} {i : Row} (hi : 0 < d i) :
    (∑ j, dec d i j) + 1 = ∑ j, d j := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (f := d) _ (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, dec d i j = ∑ j ∈ univ.erase i, d j := by
    exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  rw [he]
  simp [dec]
  omega

private theorem mem_words_snoc {d : Row → ℕ} {w : List Row} {i : Row}
    (hd : Monotone d) :
    w ++ [i] ∈ words d ↔ 0 < d i ∧ w ∈ words (dec d i) := by
  have hc (j : Row) : (w ++ [i]).count j =
      w.count j + (if i = j then 1 else 0) := by simp [List.count_cons]
  constructor
  · intro h
    have hdi := h.2 i
    rw [hc, if_pos rfl] at hdi
    refine ⟨by omega, ?_, ?_⟩
    · intro k
      by_cases hk : k ≤ w.length
      · simpa [List.take_append_of_le_length hk] using h.1 k
      · rw [List.take_of_length_le (by omega)]
        simpa [List.take_append_of_le_length (Nat.le_refl w.length)] using h.1 w.length
    · intro j
      have hh := h.2 j
      rw [hc] at hh
      by_cases he : j = i
      · subst j
        simp [dec]
        omega
      · simpa [dec, Function.update_of_ne he, Ne.symm he] using hh
  · rintro ⟨hi, hw⟩
    have hcount (j : Row) : (w ++ [i]).count j = d j := by
      rw [hc, hw.2]
      by_cases he : j = i
      · subst j
        simp [dec]
        omega
      · simp [dec, Function.update_of_ne he, Ne.symm he]
    refine ⟨?_, hcount⟩
    intro k
    by_cases hk : k ≤ w.length
    · simpa [List.take_append_of_le_length hk] using hw.1 k
    · rw [List.take_of_length_le (by simp; omega)]
      simpa [hcount] using hd

private theorem words_rec {d : Row → ℕ} (hd : Monotone d) (hp : 0 < ∑ i, d i) :
    (words d).ncard = ∑ i : Row,
      if 0 < d i ∧ Monotone (dec d i) then (words (dec d i)).ncard else 0 := by
  classical
  let S (i : Row) : Set (List Row) :=
    if 0 < d i ∧ Monotone (dec d i) then (fun w => w ++ [i]) '' words (dec d i) else ∅
  have hS (i : Row) (w : List Row) :
      w ∈ S i ↔ ∃ u, u ++ [i] = w ∧ w ∈ words d := by
    dsimp [S]
    constructor
    · split_ifs with h
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, rfl, (mem_words_snoc hd).2 ⟨h.1, hu⟩⟩
      · simp
    · rintro ⟨u, rfl, hu⟩
      obtain ⟨hi, hd'⟩ := (mem_words_snoc hd).1 hu
      rw [if_pos ⟨hi, words_mono hd'⟩]
      exact ⟨u, hd', rfl⟩
  have hfin (i : Row) : (S i).Finite :=
    (words_finite d).subset fun w hw => ((hS i w).1 hw).choose_spec.2
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    obtain ⟨u, hu, _⟩ := (hS i w).1 hi
    obtain ⟨v, hv, _⟩ := (hS j w).1 hj
    have he := congrArg List.getLast? (hu.trans hv.symm)
    exact hij (by simpa using he)
  have he : words d = ⋃ i, S i := by
    ext w
    simp only [Set.mem_iUnion, hS]
    constructor
    · intro hw
      induction w using List.reverseRecOn with
      | nil => have := words_length hw; simp at this; omega
      | append_singleton u i _ => exact ⟨i, u, rfl, hw⟩
    · rintro ⟨_, _, _, hw⟩
      exact hw
  rw [he, Set.ncard_iUnion_of_finite hfin hdis, finsum_eq_sum_of_fintype]
  apply sum_congr rfl
  intro i _
  dsimp [S]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun _ _ e => List.append_cancel_right e
  · simp

private noncomputable def invFac (x : ℤ) : ℝ :=
  if 0 ≤ x then ((x.toNat)! : ℝ)⁻¹ else 0

private theorem invFac_shift (x : ℤ) : invFac (x - 1) = (x : ℝ) * invFac x := by
  by_cases h : 0 < x
  · have h₀ : 0 ≤ x - 1 := by omega
    have he : x.toNat = (x - 1).toNat + 1 := by omega
    rw [invFac, invFac, if_pos h₀, if_pos h.le]
    conv_rhs => rw [he, Nat.factorial_succ]
    have hx : ((↑((x - 1).toNat + 1) : ℕ) : ℝ) = x := by
      rw [← he, ← Int.cast_natCast, Int.toNat_of_nonneg h.le]
    push_cast only [Nat.cast_mul]
    rw [hx]
    have hne : (x : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
  · rcases eq_or_lt_of_le (le_of_not_gt h) with rfl | hn
    · norm_num [invFac]
    · have h' : ¬ 0 ≤ x - 1 := by omega
      rw [invFac, invFac, if_neg h', if_neg (not_le.mpr hn), mul_zero]

/-- The reciprocal factorial matrix for walks with shifted row counts. -/
private noncomputable def mat (x : Row → ℤ) : Matrix Row Row ℝ :=
  Matrix.of fun i j => invFac (x i - j.val)

private def down (x : Row → ℤ) (i : Row) : Row → ℤ :=
  Function.update x i (x i - 1)

private theorem sum_row_values : ∑ i : Row, (i.val : ℕ) = 15 := by decide

/-- Summing over the decremented rows gives the determinant recurrence for unit steps. -/
private theorem det_rec (x : Row → ℤ) :
    ∑ i, (mat (down x i)).det = ((∑ i, (x i : ℝ)) - 15) * (mat x).det := by
  have det_exp (y : Row → ℤ) : (mat y).det = ∑ σ : Equiv.Perm Row,
      (Equiv.Perm.sign σ : ℤ) • ∏ j, invFac (y j - (σ j).val) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  simp_rw [det_exp]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro σ _
  have update_prod (i : Row) :
      (∏ j, invFac (down x i j - (σ j).val)) =
        ((x i : ℝ) - (σ i).val) * ∏ j, invFac (x j - (σ j).val) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase (f := fun j => invFac (x j - (σ j).val))
      _ (mem_univ i)]
    have he : (∏ j ∈ univ.erase i, invFac (down x i j - (σ j).val)) =
        ∏ j ∈ univ.erase i, invFac (x j - (σ j).val) :=
      prod_congr rfl fun j hj => by rw [down, Function.update_of_ne (mem_erase.mp hj).1]
    rw [he, down, Function.update_self, show x i - 1 - (σ i).val = (x i - (σ i).val) - 1 by ring,
      invFac_shift]
    push_cast
    ring
  simp_rw [update_prod, zsmul_eq_mul, ← mul_assoc, mul_comm ((Equiv.Perm.sign σ : ℤ) : ℝ),
    mul_assoc, ← sum_mul]
  rw [sum_sub_distrib, Equiv.sum_comp σ (fun i : Row => (i.val : ℝ))]
  have hv : ∑ i : Row, (i.val : ℝ) = 15 := by exact_mod_cast sum_row_values
  rw [hv]

private def coords (d : Row → ℕ) (i : Row) : ℤ := (d i : ℤ) + i.val

/-- An invalid decrement gives either a zero row or two equal rows. -/
private theorem det_invalid {d : Row → ℕ} (hd : Monotone d) (i : Row)
    (hi : ¬ (0 < d i ∧ Monotone (dec d i))) :
    (mat (down (coords d) i)).det = 0 := by
  by_cases hz : 0 < d i
  · have hn : ¬ Monotone (dec d i) := fun h => hi ⟨hz, h⟩
    simp only [Monotone, not_forall, not_le] at hn
    obtain ⟨a, b, hab, hlt⟩ := hn
    have hb : b = i := by
      by_contra hb
      rw [dec, Function.update_of_ne hb] at hlt
      by_cases ha : a = i
      · subst a
        rw [Function.update_self] at hlt
        exact (not_lt_of_ge ((Nat.sub_le _ _).trans (hd hab))) hlt
      · rw [Function.update_of_ne ha] at hlt
        exact (not_lt_of_ge (hd hab)) hlt
    subst b
    have ha : a < i := lt_of_le_of_ne hab (fun e => by subst a; exact (lt_irrefl _ hlt))
    rw [dec, Function.update_self, Function.update_of_ne ha.ne] at hlt
    let j : Row := ⟨i.val - 1, by omega⟩
    have haj : a ≤ j := by
      change a.val ≤ i.val - 1
      have : a.val < i.val := ha
      omega
    have hji : j < i := by
      change i.val - 1 < i.val
      have : a.val < i.val := ha
      omega
    have hj : d a ≤ d j := hd haj
    have hdji : d j ≤ d i := hd hji.le
    have ed : d j = d i := by omega
    have ej : j.val + 1 = i.val := by
      have : a.val < i.val := ha
      dsimp [j]
      omega
    apply Matrix.det_zero_of_row_eq hji.ne
    funext k
    simp only [mat, Matrix.of_apply, down, Function.update_of_ne hji.ne, Function.update_self]
    congr 2
    simp only [coords, ed]
    omega
  · have hdi : d i = 0 := by omega
    by_cases h0 : i.val = 0
    · apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp only [mat, Matrix.of_apply, down, Function.update_self, coords, hdi, h0,
        Nat.cast_zero, add_zero, zero_sub]
      exact if_neg (by omega)
    · let j : Row := ⟨i.val - 1, by omega⟩
      have hji : j < i := by change i.val - 1 < i.val; omega
      have hdj : d j ≤ d i := hd hji.le
      have ed : d j = d i := by omega
      have ej : j.val + 1 = i.val := by dsimp [j]; omega
      apply Matrix.det_zero_of_row_eq hji.ne
      funext k
      simp only [mat, Matrix.of_apply, down, Function.update_of_ne hji.ne, Function.update_self]
      congr 2
      simp only [coords, ed]
      omega

private theorem coords_dec {d : Row → ℕ} {i : Row} (hi : 0 < d i) :
    coords (dec d i) = down (coords d) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [coords, dec, down, Function.update_self]
    omega
  · simp [coords, dec, down, Function.update_of_ne h]

private theorem invFac_poch (x j : ℕ) :
    invFac ((x : ℤ) - j) =
      ((x ! : ℝ)⁻¹ * (descPochhammer ℝ j).eval (x : ℝ)) := by
  rw [descPochhammer_eval_eq_descFactorial]
  by_cases h : j ≤ x
  · have hn : 0 ≤ (x : ℤ) - j := by omega
    have ht : ((x : ℤ) - j).toNat = x - j := by omega
    rw [invFac, if_pos hn, ht, ← Nat.factorial_mul_descFactorial h]
    push_cast
    have hne : (x.descFactorial j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr h))
    field_simp
  · have hn : ¬ 0 ≤ (x : ℤ) - j := by omega
    rw [invFac, if_neg hn, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
    simp

private noncomputable def vand (d : Row → ℕ) : ℝ :=
  ∏ i : Row, ∏ j ∈ Ioi i, (((d j : ℝ) + j.val) - ((d i : ℝ) + i.val))

private noncomputable def denom (d : Row → ℕ) : ℝ :=
  ∏ i : Row, ((d i + i.val)! : ℝ)

private theorem denom_pos (d : Row → ℕ) : 0 < denom d := by
  unfold denom
  positivity

private theorem det_coords (d : Row → ℕ) :
    (mat (coords d)).det = vand d / denom d := by
  let v (i : Row) : ℝ := ((d i + i.val : ℕ) : ℝ)
  let A : Matrix Row Row ℝ := Matrix.of fun i j => (descPochhammer ℝ j.val).eval (v i)
  have he : mat (coords d) = Matrix.of (fun i j => ((d i + i.val)! : ℝ)⁻¹ * A i j) := by
    ext i j
    simpa [coords, mat, A, v, Nat.cast_add] using invFac_poch (d i + i.val) j.val
  rw [he, Matrix.det_mul_column, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (p := fun j => descPochhammer ℝ j.val) v (fun i => descPochhammer_natDegree ℝ i.val)
    (fun i => monic_descPochhammer ℝ i.val), Matrix.det_vandermonde]
  simp [v, vand, denom, div_eq_mul_inv, prod_inv_distrib, mul_comm]

private theorem words_det (d : Row → ℕ) (hd : Monotone d) :
    ((words d).ncard : ℝ) = ((∑ i, d i)! : ℝ) * (mat (coords d)).det := by
  generalize hs : ∑ i, d i = s
  induction s generalizing d with
  | zero =>
    have hd0 : d = 0 := by
      funext i
      have hi := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [hs] at hi
      exact Nat.eq_zero_of_le_zero hi
    subst d
    have hw : words 0 = {[]} := by
      ext w
      constructor
      · intro h
        have := words_length h
        simpa using this
      · intro h
        have : w = [] := h
        subst w
        simp [words, Good, monotone_const]
    have hm : (mat (coords 0)).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · simp [mat, coords, invFac]
      · intro i j hij
        change i.val < j.val at hij
        change invFac ((0 : ℤ) + i.val - j.val) = 0
        exact if_neg (by omega)
    simp [hw, hm]
  | succ s ih =>
    classical
    rw [words_rec hd (by omega), Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_zero]
    have hr : ∑ i : Row, ((coords d i : ℤ) : ℝ) - 15 = (s + 1 : ℝ) := by
      simp only [coords, Int.cast_add, Int.cast_natCast, sum_add_distrib]
      have hv : ∑ i : Row, (i.val : ℝ) = 15 := by exact_mod_cast sum_row_values
      have hs' : ∑ i, (d i : ℝ) = (s : ℝ) + 1 := by exact_mod_cast hs
      rw [hv, hs']; ring
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_comm ((s : ℝ) + 1) (s.factorial : ℝ), mul_assoc, ← hr, ← det_rec, mul_sum]
    apply sum_congr rfl
    intro i _
    split_ifs with hi
    · have hh := sum_dec hi.1
      rw [hs] at hh
      rw [ih _ hi.2 (by omega), coords_dec hi.1]
    · simp [det_invalid hd i hi]

private theorem words_hook (d : Row → ℕ) (hd : Monotone d) :
    ((words d).ncard : ℝ) = ((∑ i, d i)! : ℝ) * vand d / denom d := by
  rw [words_det d hd, det_coords, mul_div_assoc]

private theorem vand_zero :
    vand 0 = ∏ j ∈ range 6, (j ! : ℝ) := by
  have he := Matrix.det_vandermonde_id_eq_superFactorial (R := ℝ) 5
  rw [Matrix.det_vandermonde] at he
  calc
    vand 0 = ((5 : ℕ).superFactorial : ℝ) := by
      simpa only [vand, Pi.zero_apply, Nat.cast_zero, zero_add] using he
    _ = _ := by
      rw [← Nat.cast_prod]
      exact_mod_cast (show (5 : ℕ).superFactorial = (∏ j ∈ range 6, j.factorial) by decide)

private theorem one_le_vand_zero : 1 ≤ vand 0 := by
  rw [vand_zero]
  exact Finset.one_le_prod fun j _ => by exact_mod_cast Nat.factorial_pos j

private noncomputable def hook (r : ℕ) : ℝ :=
  ((6 * r)! : ℝ) * vand 0 / denom (fun _ => r)

private theorem hook_eq (r : ℕ) :
    hook r = ((6 * r)! : ℝ) * (∏ j ∈ range 6, (j ! : ℝ)) /
      ∏ j ∈ range 6, ((r + j)! : ℝ) := by
  rw [hook, vand_zero, denom, Fin.prod_univ_eq_prod_range (fun j => ((r + j)! : ℝ))]

private theorem hook_pos (r : ℕ) : 0 < hook r := by
  rw [hook_eq]
  positivity

private theorem hook_zero : hook 0 = 1 := by
  rw [hook_eq]
  simp
  positivity

private theorem factorial_split (a k : ℕ) :
    ((a + k)! : ℝ) = (a ! : ℝ) * ∏ i : Fin k, ((a : ℝ) + i.val + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + k.succ = (a + k).succ by omega, Nat.factorial_succ, Nat.cast_mul,
      Fin.prod_univ_castSucc, ih]
    simp
    ring

private theorem hook_succ (n : ℕ) :
    hook (n + 1) = hook n * ∏ i : Row, (((6 : ℝ) * n + i.val + 1) / (n + i.val + 1)) := by
  have hD : denom (fun _ => n + 1) = denom (fun _ => n) *
      ∏ i : Row, ((n : ℝ) + i.val + 1) := by
    unfold denom
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [show n + 1 + i.val = (n + i.val).succ by omega, Nat.factorial_succ]
    push_cast
    ring
  unfold hook
  rw [hD, show 6 * (n + 1) = 6 * n + 6 by omega, factorial_split, prod_div_distrib]
  push_cast
  ring

private theorem hook_grow (n t : ℕ) : hook (n + t) ≤ hook n * (6 : ℝ) ^ (6 * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n + t.succ = n + t + 1 by omega, hook_succ,
      show 6 * t.succ = 6 * t + 6 by omega, pow_add, ← mul_assoc]
    have hprod :
        (∏ i : Row, ((6 : ℝ) * (n + t : ℕ) + i.val + 1) / ((n + t : ℕ) + i.val + 1)) ≤ 6 ^ 6 := by
      calc
        _ ≤ ∏ _i : Row, (6 : ℝ) := by
          apply prod_le_prod
          · intro i _
            positivity
          · intro i _
            apply (div_le_iff₀ (by positivity)).2
            have hi : (0 : ℝ) ≤ i.val := by positivity
            linarith
        _ = _ := by simp
    have hn := (hook_pos n).le
    exact mul_le_mul ih hprod (by positivity) (by positivity)

private def paddingProduct (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private theorem hook_lower_aux (n : ℕ) :
    (6 : ℝ) ^ (6 * n) ≤ hook n * (paddingProduct n)^6 := by
  induction n with
  | zero => norm_num [hook_zero, paddingProduct]
  | succ n ih =>
    have hprod : (6 * ((n : ℝ) + 1) / (n + 6)) ^ 6 ≤
        ∏ i : Row, (((6 : ℝ) * n + i.val + 1) / (n + i.val + 1)) := by
      calc
        _ = ∏ _i : Row, (6 * ((n : ℝ) + 1) / (n + 6)) := by
          rw [prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := by
          apply prod_le_prod
          · intro i _
            positivity
          · intro i _
            have hi : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
            have hn : (0 : ℝ) ≤ n := by positivity
            apply (div_le_div_iff₀ (by positivity) (by positivity)).2
            nlinarith [mul_nonneg hn (sub_nonneg.mpr hi)]
    have he : 6 * ((n : ℝ) + 1) / (n + 6) * paddingProduct (n + 1) =
        6 * paddingProduct n := by
      unfold paddingProduct
      push_cast
      field_simp
      ring
    calc
      (6 : ℝ) ^ (6 * (n + 1)) = (6 : ℝ) ^ (6 * n) * 6 ^ 6 := by rw [Nat.mul_add, pow_add, mul_one]
      _ ≤ hook n * (paddingProduct n)^6 * 6^6 := by gcongr
      _ = hook n * (6 * ((n : ℝ) + 1) / (n + 6)) ^ 6 * (paddingProduct (n + 1)) ^ 6 := by
        rw [mul_assoc, mul_assoc (hook n), ← mul_pow, ← mul_pow, he, mul_comm (paddingProduct n) 6]
      _ ≤ hook (n + 1) * (paddingProduct (n + 1)) ^ 6 := by
        rw [hook_succ]
        gcongr
        exact (hook_pos n).le

private theorem hook_lower (n : ℕ) :
    (6 : ℝ) ^ (6 * n) ≤ hook n * ((n : ℝ) + 5)^30 := by
  refine (hook_lower_aux n).trans ?_
  have hp : paddingProduct n ≤ ((n : ℝ) + 5)^5 := by
    unfold paddingProduct
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> linarith
  calc
    _ ≤ hook n * (((n : ℝ) + 5)^5)^6 := by
      have hn : 0 ≤ hook n := (hook_pos _).le
      have hpp : 0 ≤ paddingProduct n := by unfold paddingProduct; positivity
      gcongr
    _ = _ := by rw [← pow_mul]

private theorem factorial_bounds (r s : ℕ) {l u : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ (r : ℝ) + 1) (hu : (r : ℝ) + s ≤ u) :
    ((r ! : ℝ) * l^s ≤ ((r + s)! : ℝ)) ∧ (((r + s)! : ℝ) ≤ (r ! : ℝ) * u^s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs : (r : ℝ) + s ≤ u := by push_cast at hu; linarith
    obtain ⟨hl', hu'⟩ := ih hs
    have hu0 : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]
    rw [show r + s.succ = (r + s).succ by omega, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, Nat.cast_add, mul_comm ((r : ℝ) + s + 1), pow_succ, pow_succ,
      ← mul_assoc, ← mul_assoc]
    push_cast at hu
    exact ⟨mul_le_mul hl' (by linarith [Nat.cast_nonneg (α := ℝ) s]) hl0 (by positivity),
      mul_le_mul hu' (by linarith) (by positivity) (by positivity)⟩

private theorem ratio_power (a b s : ℕ) (ha : 0 < a) (hs : s * b ≤ a) :
    (((a : ℝ) + b) / a)^s ≤ Real.exp 1 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs' : (s : ℝ) * b ≤ a := by exact_mod_cast hs
  have he : ((a : ℝ) + b) / a = 1 + (b : ℝ) / a := by
    rw [add_div, div_self ha'.ne']
  calc
    _ ≤ (Real.exp ((b : ℝ) / a))^s := by
      apply pow_le_pow_left₀ (by positivity)
      rw [he, add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp ((s : ℝ) * ((b : ℝ) / a)) := by rw [Real.exp_nat_mul]
    _ ≤ _ := by rw [Real.exp_le_exp, ← mul_div_assoc, div_le_one ha']; exact hs'

private theorem vand_bounds (r D : ℕ) (u : Row → ℕ) (hu : ∀ i, u i ≤ D)
    (hm : Monotone u) :
    vand 0 ≤ vand (fun i => r + u i) ∧
      vand (fun i => r + u i) ≤ vand 0 * ((D : ℝ) + 5)^15 := by
  have entry (i j : Row) (hij : i < j) : (j.val : ℝ) - i.val ≤
      ((r + u j : ℕ) : ℝ) + j.val - (((r + u i : ℕ) : ℝ) + i.val) ∧
      ((r + u j : ℕ) : ℝ) + j.val - (((r + u i : ℕ) : ℝ) + i.val) ≤ (D : ℝ) + 5 := by
    have hdu : (u i : ℝ) ≤ u j := by exact_mod_cast hm hij.le
    have hDj : (u j : ℝ) ≤ D := by exact_mod_cast hu j
    have hj5 : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (u i), Nat.cast_nonneg (α := ℝ) i.val]
  have nonneg_entry (i j : Row) (hij : i < j) :
      0 ≤ ((r + u j : ℕ) : ℝ) + j.val - (((r + u i : ℕ) : ℝ) + i.val) := by
    exact (sub_nonneg.mpr (by exact_mod_cast hij.le)).trans (entry i j hij).1
  constructor
  · unfold vand
    apply prod_le_prod
    · intro i _
      apply prod_nonneg
      intro j hj
      simpa using (sub_nonneg.mpr (by exact_mod_cast (mem_Ioi.mp hj).le) :
        0 ≤ (j.val : ℝ) - i.val)
    · intro i _
      apply prod_le_prod
      · intro j hj
        simpa using (sub_nonneg.mpr (by exact_mod_cast (mem_Ioi.mp hj).le) :
          0 ≤ (j.val : ℝ) - i.val)
      · intro j hj
        simpa using (entry i j (mem_Ioi.mp hj)).1
  · calc
      _ ≤ ∏ i : Row, ∏ _j ∈ Ioi i, ((D : ℝ) + 5) := by
        unfold vand
        apply prod_le_prod
        · intro i _
          exact prod_nonneg fun j hj => nonneg_entry i j (mem_Ioi.mp hj)
        · intro i _
          exact prod_le_prod (fun j hj => nonneg_entry i j (mem_Ioi.mp hj))
            (fun j hj => (entry i j (mem_Ioi.mp hj)).2)
      _ = ((D : ℝ) + 5)^15 := by
        simp only [prod_const, prod_pow_eq_pow_sum]
        congr 1
      _ ≤ _ := by
        have hp : 0 ≤ ((D : ℝ) + 5)^15 := by positivity
        simpa using mul_le_mul_of_nonneg_right one_le_vand_zero hp

/-- Near a large rectangle, the factorial shifts differ from their powers by bounded factors. -/
private theorem words_compare (r D : ℕ) (u : Row → ℕ) (hr : 0 < r)
    (hu : ∀ i, u i ≤ D) (hm : Monotone u)
    (hs : (∑ i, u i) * (D + 5) ≤ r) :
    let s := ∑ i, u i
    let d := fun i => r + u i
    hook r * 6^s / Real.exp 1 ≤ ((words d).ncard : ℝ) ∧
      ((words d).ncard : ℝ) ≤ hook r * 6^s * ((D : ℝ) + 5)^15 * Real.exp 1 := by
  intro s d
  let R : ℝ := r
  let U : ℝ := (r : ℝ) + D + 5
  let P := denom (fun _ => r)
  let F : ℝ := (6 * r)!
  have hR : 0 < R := by change (0 : ℝ) < (r : ℝ); exact_mod_cast hr
  have hU : 0 < U := by dsimp [U]; positivity
  have hP : 0 < P := denom_pos _
  have hF : 0 < F := by dsimp [F]; positivity
  have hsum : ∑ i, d i = 6 * r + s := by simp [d, sum_add_distrib, mul_comm, s]
  have hsD : s ≤ 6 * D := calc
    s ≤ ∑ _i : Row, D := sum_le_sum fun i _ => hu i
    _ = _ := by simp [mul_comm]
  have hsf : (6 * r : ℕ) + (s : ℝ) ≤ 6 * U := by
    have hs' : (s : ℝ) ≤ 6 * (D : ℝ) := by exact_mod_cast hsD
    simp only [U, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨hfl, hfu⟩ := factorial_bounds (6 * r) s
    (l := 6 * R) (u := 6 * U) (by positivity) (by dsimp [R]; push_cast; linarith) hsf
  have hl : F * (6 * R)^s ≤ ((∑ i, d i)! : ℝ) := by rw [hsum]; exact hfl
  have hh : ((∑ i, d i)! : ℝ) ≤ F * (6 * U)^s := by rw [hsum]; exact hfu
  have hf (i : Row) := factorial_bounds (r + i.val) (u i) (l := R) (u := U)
    hR.le (by dsimp [R]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.val]) (by
      have hi : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
      have hui : (u i : ℝ) ≤ D := by exact_mod_cast hu i
      simp only [U, Nat.cast_add]
      linarith)
  have he (v : ℝ) :
      (∏ i : Row, ((r + i.val)! : ℝ) * v^(u i)) = P * v^s := by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    rfl
  have hdl : P * R^s ≤ denom d := by
    rw [← he]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => by
      simpa [denom, d, add_right_comm] using (hf i).1)
  have hdu : denom d ≤ P * U^s := by
    rw [← he]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => by
      simpa [denom, d, add_right_comm] using (hf i).2)
  obtain ⟨hvl, hvu⟩ := vand_bounds r D u hu hm
  have hv : 0 ≤ vand 0 := le_trans zero_le_one one_le_vand_zero
  have hq : (U / R)^s ≤ Real.exp 1 := by
    simpa [U, R, add_assoc, Nat.cast_add] using ratio_power r (D + 5) s hr hs
  have hd : Monotone d := fun i j h => Nat.add_le_add_left (hm h) _
  have hden := (denom_pos d).le
  have hve : 0 ≤ vand d := hv.trans hvl
  have hnum : 0 ≤ ((∑ i, d i)! : ℝ) * vand d := by positivity
  rw [words_hook d hd]
  have hl' : F * (6 * R)^s * vand 0 / (P * U^s) ≤ ((∑ i, d i)! : ℝ) * vand d / denom d := by
    apply (div_le_div_iff₀ (by positivity) (denom_pos _)).2
    gcongr
  have hh' : ((∑ i, d i)! : ℝ) * vand d / denom d ≤
      F * (6 * U)^s * (vand 0 * ((D : ℝ) + 5)^15) / (P * R^s) := by
    apply (div_le_div_iff₀ (denom_pos _) (by positivity)).2
    gcongr
  constructor
  · refine le_trans ?_ hl'
    have hnon : 0 ≤ F * (6 * R)^s * vand 0 / (P * U^s) := by positivity
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    calc
      hook r * 6^s = F * (6 * R)^s * vand 0 / (P * U^s) * (U / R)^s := by
        rw [hook, mul_pow, div_pow]
        change F * vand 0 / P * 6^s = _
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hnon
  · refine le_trans hh' ?_
    calc
      _ = hook r * 6^s * ((D : ℝ) + 5)^15 * (U / R)^s := by
        rw [hook, mul_pow, div_pow]
        change _ = F * vand 0 / P * 6^s * ((D : ℝ) + 5)^15 * (U^s / R^s)
        ring
      _ ≤ _ := by
        have hp := (hook_pos r).le
        exact mul_le_mul_of_nonneg_left hq (by positivity)

private def deficitPaths (n m : ℕ) : Set (List (Fin n → ℕ)) :=
  {L | IsPath n L ∧ 6 * n + 1 - L.length = m}

private def fiber (n m : ℕ) (e : Row → Fin (m + 1)) : Set (List (Fin n → ℕ)) :=
  {L | L ∈ deficitPaths n m ∧ ∀ i, (code L).count i + (e i).val = n}

private theorem fibers_cover (n m : ℕ) : deficitPaths n m = ⋃ e, fiber n m e := by
  ext L
  simp only [Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨_, hb, _⟩ := code_properties h.1 h.2
    let e (i : Row) : Fin (m + 1) := ⟨n - (code L).count i, by have := (hb i).2; omega⟩
    exact ⟨e, h, fun i => Nat.add_sub_of_le (hb i).1⟩
  · rintro ⟨_, h, _⟩
    exact h

private def spread (m : ℕ) : ℕ := 6 * (m + 1)

/-- The rectangular part of the padding is quadratic in the available row spread. -/
private def padding (m : ℕ) : ℕ :=
  6 * spread m * (spread m + 5) + m + 1

private def offset (m : ℕ) (i : Row) : ℕ := (m + 1) * i.val

private theorem offset_mono (m : ℕ) : Monotone (offset m) :=
  fun _ _ h => Nat.mul_le_mul_left _ h

private theorem offset_le (m : ℕ) (i : Row) : offset m i + m ≤ spread m := by
  have hi : i.val ≤ 5 := by omega
  have hm := Nat.mul_le_mul_left (m + 1) hi
  unfold offset spread
  omega

private theorem good_padded {n m : ℕ} {L : List (Fin n → ℕ)} (hL : L ∈ deficitPaths n m) :
    Good (fun i => padding m + offset m i) (code L) := by
  obtain ⟨_, _, h⟩ := code_properties hL.1 hL.2
  intro k i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  · have hm := Nat.mul_le_mul_left (m + 1) (show i.val + 1 ≤ j.val from hij)
    rw [Nat.mul_add, mul_one] at hm
    have hc := h k i j hij.le
    change padding m + offset m i + _ ≤ padding m + offset m j + _
    dsimp [offset]
    omega

private theorem padded_count {n m : ℕ} (e : Row → Fin (m + 1))
    (L₀ : List (Fin n → ℕ)) (h₀ : L₀ ∈ fiber n m e) :
    let a := fun i => padding m + offset m i
    let b := fun i => a i + (code L₀).count i
    (words a).ncard * (fiber n m e).ncard ≤ (words b).ncard := by
  intro a b
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn (fun (p : List Row × List (Fin n → ℕ)) => p.1 ++ code p.2)
    _ _ (words_finite b)
  · rintro ⟨u, L⟩ ⟨hu, hL⟩
    refine ⟨good_append hu (good_padded hL.1), ?_⟩
    intro i
    have hc : (code L).count i = (code L₀).count i :=
      Nat.add_right_cancel ((hL.2 i).trans (h₀.2 i).symm)
    simp [List.count_append, hu.2, b, hc]
  · rintro ⟨u, L⟩ ⟨hu, hL⟩ ⟨v, M⟩ ⟨hv, hM⟩ h
    change u ++ code L = v ++ code M at h
    have hlen := words_length hu
    have hlen' := words_length hv
    have he : (u ++ code L).take (∑ i, a i) = (v ++ code M).take (∑ i, a i) :=
      congrArg (List.take (∑ i, a i)) h
    rw [List.take_append_of_le_length hlen.ge, List.take_append_of_le_length hlen'.ge,
      List.take_of_length_le hlen.le, List.take_of_length_le hlen'.le] at he
    change u = v at he
    subst v
    exact Prod.ext rfl (code_injOn n hL.1.1 hM.1.1 (List.append_cancel_left h))

private theorem sum_offsets_le (D : ℕ) {u : Row → ℕ} (hu : ∀ i, u i ≤ D) :
    ∑ i, u i ≤ 6 * D := calc
  _ ≤ ∑ _i : Row, D := sum_le_sum fun i _ => hu i
  _ = _ := by simp [mul_comm]

private theorem fiber_bound (n m : ℕ) (e : Row → Fin (m + 1)) :
    ((fiber n m e).ncard : ℝ) ≤
      hook n * (((padding m : ℝ) + 5)^30 * ((spread m : ℝ) + 5)^15 *
        Real.exp 1 ^ 2 * (1 / 6 : ℝ)^m) := by
  by_cases hn : (fiber n m e).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty, Nat.cast_zero]
    have h := (hook_pos n).le
    positivity
  obtain ⟨L, hL⟩ := hn
  obtain ⟨hLen, hcnt, _⟩ := code_properties hL.1.1 hL.1.2
  let D := spread m
  let K := padding m
  let r := n + K - m
  let v := offset m
  let w (i : Row) := v i + ((code L).count i + m - n)
  let a (i : Row) := K + v i
  let b (i : Row) := a i + (code L).count i
  let s := ∑ i, v i
  let t := ∑ i, w i
  have hK : 6 * D * (D + 5) + m + 1 = K := rfl
  have hKpos : 0 < K := by omega
  have hr : n + 6 * D * (D + 5) + 1 = r := by dsimp [r]; omega
  have hrpos : 0 < r := by omega
  have hnr : n ≤ r := by omega
  have hv (i : Row) : v i ≤ D := (Nat.le_add_right _ _).trans (offset_le m i)
  have hw (i : Row) : w i ≤ D := by
    have hi := (hcnt i).1
    have hj : v i + m ≤ D := offset_le m i
    dsimp [w]
    omega
  have hbe : b = fun i => r + w i := by
    funext i
    have hi := (hcnt i).2
    dsimp [b, a, r, w]
    omega
  have hb : Monotone b := by
    have hgood := good_padded hL.1
    simpa [Good, a, b, K, v] using hgood (code L).length
  have hwm : Monotone w := by
    intro i j hij
    have he := hb hij
    simpa only [hbe, Nat.add_le_add_iff_left] using he
  have hsu : s * (D + 5) ≤ K :=
    (Nat.mul_le_mul_right _ (sum_offsets_le D hv)).trans (by omega)
  have htu : t * (D + 5) ≤ r :=
    (Nat.mul_le_mul_right _ (sum_offsets_le D hw)).trans (by omega)
  have hAl := (words_compare K D v hKpos hv (offset_mono m) hsu).1
  have hBu := (words_compare r D w hrpos hw hwm htu).2
  change hook K * 6^s / Real.exp 1 ≤ ((words a).ncard : ℝ) at hAl
  change ((words (fun i => r + w i)).ncard : ℝ) ≤ hook r * 6^t * ((D : ℝ) + 5)^15 *
    Real.exp 1 at hBu
  rw [← hbe] at hBu
  have hsA : ∑ i, a i = 6 * K + s := by simp [a, s, sum_add_distrib]
  have hsB : ∑ i, b i = 6 * r + t := by simp [hbe, t, sum_add_distrib]
  have hlenB : ∑ i, b i = (∑ i, a i) + (code L).length := by simp [b, sum_add_distrib, sum_counts]
  have hex : 6 * (r - n) + t + m = 6 * K + s := by omega
  have hpow : (6 : ℝ) ^ (6 * (r - n)) * 6^t = (6 : ℝ) ^ (6 * K + s) * (1 / 6 : ℝ)^m := by
    rw [← pow_add, div_pow, one_pow, one_div]
    apply (eq_mul_inv_iff_mul_eq₀ (by positivity : (6 : ℝ)^m ≠ 0)).2
    rw [← pow_add, hex]
  have hgr : hook r ≤ hook n * 6^(6 * (r - n)) := by
    have hh := hook_grow n (r - n)
    rwa [Nat.add_sub_of_le hnr] at hh
  have hN : ((words a).ncard : ℝ) * ((fiber n m e).ncard : ℝ) ≤ ((words b).ncard : ℝ) := by
    exact_mod_cast padded_count e L hL
  have hPA : 0 < ((words a).ncard : ℝ) := lt_of_lt_of_le (by
    have hp := hook_pos K
    positivity) hAl
  have hlo : (6 : ℝ) ^ (6*K+s) ≤ ((words a).ncard : ℝ) * ((((K : ℝ) + 5)^30) * Real.exp 1) := by
    have h := (div_le_iff₀ (Real.exp_pos 1)).1 hAl
    calc
      _ = (6 : ℝ) ^ (6*K) * 6^s := pow_add _ _ _
      _ ≤ hook K * ((K : ℝ) + 5)^30 * 6^s :=
        mul_le_mul_of_nonneg_right (hook_lower K) (by positivity)
      _ = hook K * 6^s * ((K : ℝ) + 5)^30 := by ring
      _ ≤ ((words a).ncard : ℝ) * Real.exp 1 * ((K : ℝ) + 5)^30 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hPA
  have hp := (hook_pos n).le
  calc
    ((words a).ncard : ℝ) * ((fiber n m e).ncard : ℝ) ≤ ((words b).ncard : ℝ) := hN
    _ ≤ hook r * 6^t * ((D : ℝ) + 5)^15 * Real.exp 1 := hBu
    _ ≤ (hook n * 6^(6 * (r - n))) * 6^t * ((D : ℝ) + 5)^15 * Real.exp 1 := by gcongr
    _ = (6 : ℝ) ^ (6*K+s) * (hook n * ((D : ℝ) + 5)^15 * Real.exp 1 * (1 / 6 : ℝ)^m) := by
      rw [mul_assoc (hook n), hpow]
      ring
    _ ≤ ((words a).ncard : ℝ) * (((K : ℝ) + 5)^30 * Real.exp 1) *
        (hook n * ((D : ℝ) + 5)^15 * Real.exp 1 * (1 / 6 : ℝ)^m) :=
      mul_le_mul_of_nonneg_right hlo (by positivity)
    _ = _ := by ring

private noncomputable def majorant (m : ℕ) : ℝ :=
  Real.exp 1 ^ 2 * 11 ^ 15 * 500 ^ 30 * ((m : ℝ) + 1)^81 * (1 / 6 : ℝ)^m

private theorem majorant_summable : Summable majorant := by
  let C : ℝ := Real.exp 1 ^ 2 * 11 ^ 15 * 500 ^ 30
  have h := summable_pow_mul_geometric_of_norm_lt_one 81 (by norm_num : ‖(1 / 6 : ℝ)‖ < 1)
  have hs := ((summable_nat_add_iff 1).2 h).mul_left (6 * C)
  have he : (fun m : ℕ => 6 * C * (((m + 1 : ℕ) : ℝ)^81 * (1 / 6 : ℝ)^(m + 1))) =
      majorant := by
    funext m
    simp only [majorant, Nat.cast_add, Nat.cast_one, pow_succ (1 / 6 : ℝ) m, C]
    ring
  exact he ▸ hs

private theorem deficit_bound (n m : ℕ) :
    ((deficitPaths n m).ncard : ℝ) ≤ hook n * majorant m := by
  have hc : (((deficitPaths n m).ncard : ℕ) : ℝ) ≤ ∑ e : Row → Fin (m + 1),
      ((fiber n m e).ncard : ℝ) := by
    rw [fibers_cover n m, ← Nat.cast_sum]
    exact_mod_cast Set.ncard_iUnion_le_of_fintype (fiber n m)
  have hD : ((spread m : ℕ) : ℝ) + 5 ≤ 11 * ((m : ℝ) + 1) := by
    unfold spread
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hK : ((padding m : ℕ) : ℝ) + 5 ≤ 500 * ((m : ℝ) + 1)^2 := by
    unfold padding spread
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
  have hp := (hook_pos n).le
  calc
    _ ≤ ∑ e : Row → Fin (m + 1), ((fiber n m e).ncard : ℝ) := hc
    _ ≤ ∑ _e : Row → Fin (m + 1), hook n *
        (((padding m : ℝ) + 5)^30 * ((spread m : ℝ) + 5)^15 *
          Real.exp 1 ^ 2 * (1 / 6 : ℝ)^m) := sum_le_sum fun e _ => fiber_bound n m e
    _ = ((m : ℝ) + 1)^6 * (hook n *
        (((padding m : ℝ) + 5)^30 * ((spread m : ℝ) + 5)^15 *
          Real.exp 1 ^ 2 * (1 / 6 : ℝ)^m)) := by
      simp only [sum_const, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    _ ≤ ((m : ℝ) + 1)^6 * (hook n *
        ((500 * ((m : ℝ) + 1)^2)^30 * (11 * ((m : ℝ) + 1))^15 *
          Real.exp 1 ^ 2 * (1 / 6 : ℝ)^m)) := by gcongr
    _ = _ := by
      simp only [majorant, mul_pow, ← pow_mul]
      ring

end A227603

theorem solution : OMA.R_oeis_a227603_R1.H2 := by
  unfold OMA.R_oeis_a227603_R1.H2
  dsimp only
  refine ⟨A227603.majorant, A227603.majorant_summable, Filter.Eventually.of_forall ?_⟩
  intro n m
  rw [← A227603.hook_eq, Real.norm_of_nonneg (by
    exact div_nonneg (Nat.cast_nonneg _) (A227603.hook_pos n).le)]
  apply (div_le_iff₀ (A227603.hook_pos n)).2
  rw [mul_comm (A227603.majorant m) (A227603.hook n)]
  exact A227603.deficit_bound n m
end Sol_1
theorem OMA.solution : type_of% @OMA.S_oeis_a227603.main :=
  OMA.R_oeis_a227603_R1.main Sol_0.solution Sol_1.solution
