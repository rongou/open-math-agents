import OMAStatements.S_mo_352615
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_352615

open Polynomial Set

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- The Gauss norm of a polynomial on a closed disk, written using its roots. -/
private def diskNorm (P : Polynomial K) (c : K) (s : ℝ) : ℝ :=
  ‖P.leadingCoeff‖ * (P.roots.map fun z => max s ‖z - c‖).prod

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem continuous_diskNorm (P : Polynomial K) (c : K) :
    Continuous (diskNorm P c) := by
  unfold diskNorm
  apply continuous_const.mul
  exact continuous_multiset_prod P.roots fun _ _ => continuous_id.max continuous_const

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem diskNorm_pos (P : Polynomial K) (hP : P ≠ 0) (c : K) {s : ℝ} (hs : 0 < s) :
    0 < diskNorm P c s := by
  apply mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP))
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons z zs ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons] using
        mul_pos (hs.trans_le (le_max_left s ‖z - c‖)) ih

private theorem norm_eval_eq_diskNorm (P : Polynomial K) (c x : K)
    (h : ∀ z ∈ P.roots, ‖x - c‖ ≠ ‖z - c‖) :
    ‖P.eval x‖ = diskNorm P c ‖x - c‖ := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul, diskNorm]
  congr 1
  have hh := P.roots.prod_hom' (NormedField.toMulRingNorm K) (fun z : K => x - z)
  change (P.roots.map fun z => ‖x - z‖).prod = ‖(P.roots.map fun z => x - z).prod‖ at hh
  rw [← hh]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have h' : ‖x - c‖ ≠ ‖-(z - c)‖ := by simpa only [norm_neg] using h z hz
  rw [← sub_sub_sub_cancel_right x z c, sub_eq_add_neg]
  simpa only [norm_neg] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'

omit [IsAlgClosed K] in
private theorem diskNorm_eq_at_center (P : Polynomial K) {c d : K} {s : ℝ}
    (hcd : ‖c - d‖ ≤ s) : diskNorm P c s = diskNorm P d s := by
  unfold diskNorm
  congr 2
  apply Multiset.map_congr rfl
  intro z _
  have one_side (a b : K) (hab : ‖a - b‖ ≤ s) :
      max s ‖z - a‖ ≤ max s ‖z - b‖ := by
    apply max_le (le_max_left _ _)
    calc
      ‖z - a‖ ≤ max ‖z - b‖ ‖a - b‖ := by
        rw [← sub_sub_sub_cancel_right z a b]
        simpa only [sub_eq_add_neg, norm_neg] using
          IsUltrametricDist.norm_add_le_max (z - b) (-(a - b))
      _ ≤ max s ‖z - b‖ := max_le (le_max_right _ _) (hab.trans (le_max_left _ _))
  exact le_antisymm (one_side c d hcd) (one_side d c (by simpa [norm_sub_rev] using hcd))

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem gaussNorm_X_sub_C {s : ℝ} (hs : 0 ≤ s) (z : K) :
    (X - C z).gaussNorm (NormedField.toAbsoluteValue K) s = max s ‖z‖ := by
  let v := NormedField.toAbsoluteValue K
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (X - C z).exists_eq_gaussNorm v s
    rw [hi]
    rcases i with _ | _ | i
    · simp [coeff_sub, v, NormedField.toAbsoluteValue]
    · simp [coeff_sub, v, NormedField.toAbsoluteValue]
    · simp [coeff_sub, coeff_X, v, NormedField.toAbsoluteValue, hs]
  · apply max_le
    · have h₁ := (X - C z).le_gaussNorm v hs 1
      change ‖(X - C z).coeff 1‖ * s ^ 1 ≤ _ at h₁
      simpa [coeff_sub] using h₁
    · have h₀ := (X - C z).le_gaussNorm v hs 0
      change ‖(X - C z).coeff 0‖ * s ^ 0 ≤ _ at h₀
      simpa [coeff_sub] using h₀

private theorem diskNorm_eq_gaussNorm (P : Polynomial K) (c : K) {s : ℝ} (hs : 0 < s) :
    diskNorm P c s = (P.comp (X + C c)).gaussNorm (NormedField.toAbsoluteValue K) s := by
  let v := NormedField.toAbsoluteValue K
  have hna : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm
  have aux (zs : Multiset K) :
      (((zs.map fun z => X - C z).prod).comp (X + C c)).gaussNorm v s =
        (zs.map fun z => max s ‖z - c‖).prod := by
    induction zs using Multiset.induction_on with
    | empty => simpa using (gaussNorm_C v s (1 : K))
    | cons z zs ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, mul_comp, gaussNorm_mul hna hs, ih,
          Multiset.map_cons, Multiset.prod_cons]
        have hlin : (X - C z).comp (X + C c) = X - C (z - c) := by
          simp only [sub_comp, X_comp, C_comp, map_sub]
          ring
        rw [hlin, gaussNorm_X_sub_C hs.le]
  unfold diskNorm
  conv_rhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [mul_comp, gaussNorm_mul hna hs, C_comp, gaussNorm_C, aux]
  rfl

private theorem diskNorm_mul (P Q : Polynomial K) (c : K) {s : ℝ} (hs : 0 < s) :
    diskNorm (P * Q) c s = diskNorm P c s * diskNorm Q c s := by
  simp only [diskNorm_eq_gaussNorm _ _ hs, mul_comp,
    gaussNorm_mul (v := NormedField.toAbsoluteValue K)
      IsUltrametricDist.isNonarchimedean_norm hs]

private theorem diskNorm_sub_lt_imp_eq (P Q : Polynomial K) (c : K) {s : ℝ} (hs : 0 < s)
    (h : diskNorm (P - Q) c s < diskNorm Q c s) : diskNorm P c s = diskNorm Q c s := by
  let v := NormedField.toAbsoluteValue K
  have hna : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm
  let inst : IsAbsoluteValue (gaussNorm v s) := gaussNorm_isAbsoluteValue hna hs
  let w : AbsoluteValue (Polynomial K) ℝ := IsAbsoluteValue.toAbsoluteValue (gaussNorm v s)
  have hw : IsNonarchimedean w := isNonarchimedean_gaussNorm v hna hs.le
  rw [diskNorm_eq_gaussNorm _ _ hs, diskNorm_eq_gaussNorm _ _ hs, sub_comp] at h
  rw [diskNorm_eq_gaussNorm _ _ hs, diskNorm_eq_gaussNorm _ _ hs]
  change w (_ - _) < w _ at h
  have heq := hw.add_eq_max_of_ne h.ne
  rw [sub_add_cancel, max_eq_right h.le] at heq
  exact heq

/-- Points whose radii are dense between zero and one bound every disk norm in that range. -/
private theorem diskNorm_le_of_eval_le (D : Set K) (c : K)
    (hD : Icc (0 : ℝ) 1 ⊆ closure ((fun x => ‖x - c‖) '' D))
    (P Q : Polynomial K) (a : ℝ)
    (h : ∀ x ∈ D, ‖x - c‖ ≤ 1 → ‖P.eval x‖ ≤ a * ‖Q.eval x‖ ^ 2)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : diskNorm P c r ≤ a * diskNorm Q c r ^ 2 := by
  classical
  let T : Set ℝ := (fun x => ‖x - c‖) '' D
  let E : Set ℝ := {s | diskNorm P c s ≤ a * diskNorm Q c s ^ 2}
  have hE : IsClosed E :=
    isClosed_le (continuous_diskNorm P c) (continuous_const.mul ((continuous_diskNorm Q c).pow 2))
  let exceptional : Set ℝ := (fun z : K => ‖z - c‖) '' ↑(P.roots + Q.roots).toFinset
  have hf : exceptional.Finite := (Set.toFinite _).image _
  let U := Ioo (0 : ℝ) 1 \ exceptional
  have hU : IsOpen U := isOpen_Ioo.sdiff hf.isClosed
  have hTU : T ∩ U ⊆ E := by
    rintro s ⟨⟨x, hx, rfl⟩, hxU⟩
    have hne (z : K) (hz : z ∈ P.roots + Q.roots) : ‖x - c‖ ≠ ‖z - c‖ := by
      intro heq
      exact hxU.2 ⟨z, Multiset.mem_toFinset.mpr hz, heq.symm⟩
    have hh := h x hx hxU.1.2.le
    rwa [norm_eval_eq_diskNorm P c x (fun z hz => hne z (Multiset.mem_add.mpr (Or.inl hz))),
      norm_eval_eq_diskNorm Q c x (fun z hz => hne z (Multiset.mem_add.mpr (Or.inr hz)))] at hh
  have hUE : U ⊆ E := by
    intro s hs
    have hcl : s ∈ closure (T ∩ U) := hU.closure_inter ⟨hD ⟨hs.1.1.le, hs.1.2.le⟩, hs⟩
    exact closure_minimal hTU hE hcl
  have hDense : Ioo (0 : ℝ) 1 ⊆ closure U := by
    intro s hs
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let l : ℝ := max 0 (s - ε)
    let u : ℝ := min 1 (s + ε)
    have hls : l < s := max_lt hs.1 (by linarith)
    have hsu : s < u := lt_min hs.2 (by linarith)
    have hex : ∃ t ∈ Ioo l u, t ∉ exceptional := by
      by_contra! hn
      exact (Set.Ioo_infinite (hls.trans hsu)) (hf.subset hn)
    obtain ⟨t, ht, ht'⟩ := hex
    refine ⟨t, ⟨⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩, ht'⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hlo := (le_max_right 0 (s - ε)).trans_lt ht.1
    have hhi := ht.2.trans_le (min_le_right 1 (s + ε))
    constructor <;> linarith
  have hr' : r ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  exact closure_minimal (hDense.trans (closure_minimal hUE hE)) hE hr'

private def rootsInside (P : Polynomial K) (c : K) (r : ℝ) : ℕ :=
  (P.roots.filter (fun z => ‖z - c‖ < r)).card

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem exists_lower_radius (zs : Multiset K) (c : K) {r : ℝ} (hr : 0 < r) :
    ∃ l : ℝ, 0 ≤ l ∧ l < r ∧ ∀ z ∈ zs, ‖z - c‖ < r → ‖z - c‖ ≤ l := by
  induction zs using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, hr, by simp⟩
  | cons z zs ih =>
      obtain ⟨l, hl0, hlr, hl⟩ := ih
      by_cases hz : ‖z - c‖ < r
      · refine ⟨max l ‖z - c‖, hl0.trans (le_max_left ..), max_lt hlr hz, ?_⟩
        intro w hw hwlt
        rcases Multiset.mem_cons.mp hw with rfl | hw
        · exact le_max_right ..
        · exact (hl w hw hwlt).trans (le_max_left ..)
      · refine ⟨l, hl0, hlr, ?_⟩
        intro w hw hwlt
        rcases Multiset.mem_cons.mp hw with rfl | hw
        · exact (hz hwlt).elim
        · exact hl w hw hwlt

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem diskNorm_eq_mul_ratio_pow (P : Polynomial K) (c : K) {s r : ℝ}
    (hr : 0 < r) (hs : s ≤ r)
    (h : ∀ z ∈ P.roots, ‖z - c‖ < r → ‖z - c‖ ≤ s) :
    diskNorm P c s = diskNorm P c r * (s / r) ^ rootsInside P c r := by
  have aux (zs : Multiset K) (hzs : ∀ z ∈ zs, ‖z - c‖ < r → ‖z - c‖ ≤ s) :
      (zs.map fun z => max s ‖z - c‖).prod =
        (zs.map fun z => max r ‖z - c‖).prod *
          (s / r) ^ (zs.filter (fun z => ‖z - c‖ < r)).card := by
    induction zs using Multiset.induction_on with
    | empty => simp
    | cons z zs ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          ih (fun w hw => hzs w (Multiset.mem_cons_of_mem hw))]
        by_cases hz : ‖z - c‖ < r
        · rw [Multiset.filter_cons_of_pos (p := fun w : K => ‖w - c‖ < r) _ hz, Multiset.card_cons, pow_succ,
            max_eq_left (hzs z (Multiset.mem_cons_self _ _) hz), max_eq_left hz.le]
          field_simp
        · rw [Multiset.filter_cons_of_neg (p := fun w : K => ‖w - c‖ < r) _ hz, max_eq_right (hs.trans (le_of_not_gt hz)),
            max_eq_right (le_of_not_gt hz)]
          ring
  rw [diskNorm, diskNorm, rootsInside, aux P.roots h, mul_assoc]

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem norm_of_pow_eq_one {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    ‖x‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg x) zero_le_one hn).mp
  simpa only [norm_pow, norm_one, one_pow] using congrArg (fun y : K => ‖y‖) hx

omit [IsAlgClosed K] in
private theorem norm_pow_sub_one_le {x : K} (hx : ‖x‖ = 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  rw [← geom_sum_mul x n, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    (fun i _ => by simp [norm_pow, hx])

omit [IsAlgClosed K] in
private theorem dist_primitiveRoots_eq {p : ℕ} [hp : Fact p.Prime]
    {z w : K} (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p) (hzw : w ≠ z) :
    ‖w - z‖ = ‖z - 1‖ := by
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hz0 := hz.ne_zero hp.out.ne_zero
  have hzn := norm_of_pow_eq_one hp.out.ne_zero hz.pow_eq_one
  have hqpow : (w / z) ^ p = 1 := by simp [div_pow, hw.pow_eq_one, hz.pow_eq_one]
  have hqne : w / z ≠ 1 := by simpa [div_eq_one_iff_eq hz0] using hzw
  have hq := isPrimitiveRoot_of_mem_nthRootsFinset hp.out
    ((mem_nthRootsFinset hp.out.pos (1 : K)).mpr hqpow) hqne
  have hqn := norm_of_pow_eq_one hp.out.ne_zero hqpow
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hqpow
  obtain ⟨j, -, hj⟩ := hq.eq_pow_of_pow_eq_one hz.pow_eq_one
  have heq : ‖w / z - 1‖ = ‖z - 1‖ := le_antisymm
    (by rw [← hi]; exact norm_pow_sub_one_le hzn i)
    (calc
      ‖z - 1‖ = ‖(w / z) ^ j - 1‖ := congrArg (fun a : K => ‖a - 1‖) hj.symm
      _ ≤ ‖w / z - 1‖ := norm_pow_sub_one_le hqn j)
  have hdiv : w / z - 1 = (w - z) / z := by rw [sub_div, div_self hz0]
  simpa [hdiv, norm_div, hzn] using heq

/-- An odd number of roots inside the disk gives an odd exponent just below its radius. -/
private theorem no_approx_square (P A B : Polynomial K) (hB : B ≠ 0) (z : K)
    {r : ℝ} (hr : 0 < r) (hcount : rootsInside P z r = 1)
    (h : diskNorm (P * A ^ 2 - B ^ 2) z r < diskNorm (B ^ 2) z r) : False := by
  have hopen : IsOpen {t | diskNorm (P * A ^ 2 - B ^ 2) z t < diskNorm (B ^ 2) z t} :=
    isOpen_lt (continuous_diskNorm _ _) (continuous_diskNorm _ _)
  obtain ⟨ε, hε, hclose⟩ := Metric.isOpen_iff.mp hopen r h
  obtain ⟨l, hl, hlr, hlow⟩ := exists_lower_radius (P.roots + (A.roots + B.roots)) z hr
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt hlr (sub_lt_self r hε))
  have hsl : l < s := (le_max_left _ _).trans_lt hs
  have hs0 := hl.trans_lt hsl
  have hsn : s ∈ Metric.ball r ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hsr)]
    have := (le_max_right l (r - ε)).trans_lt hs
    linarith
  have hEq {t : ℝ} (ht : 0 < t)
      (he : diskNorm (P * A ^ 2 - B ^ 2) z t < diskNorm (B ^ 2) z t) :
      diskNorm P z t * diskNorm A z t ^ 2 = diskNorm B z t ^ 2 := by
    have heq := diskNorm_sub_lt_imp_eq _ _ z ht he
    rwa [diskNorm_mul _ _ _ ht, pow_two A, diskNorm_mul _ _ _ ht, ← pow_two,
      pow_two B, diskNorm_mul _ _ _ ht, ← pow_two] at heq
  have hrEq := hEq hr h
  have hsEq := hEq hs0 (hclose hsn)
  have hscale (Q : Polynomial K) (hQ : ∀ w ∈ Q.roots, w ∈ P.roots + (A.roots + B.roots)) :=
    diskNorm_eq_mul_ratio_pow Q z hr hsr.le (fun w hw hwr => (hlow w (hQ w hw) hwr).trans hsl.le)
  rw [hscale P (fun _ hw => Multiset.mem_add.mpr (Or.inl hw)),
    hscale A (fun _ hw => Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hw)))),
    hscale B (fun _ hw => Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hw)))),
    hcount, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hsEq
  have hpower : diskNorm B z r ^ 2 * (s / r) ^ (1 + rootsInside A z r * 2) =
      diskNorm B z r ^ 2 * (s / r) ^ (rootsInside B z r * 2) := by
    calc
      _ = (diskNorm P z r * (s / r) ^ (1 : ℕ)) *
          (diskNorm A z r ^ 2 * (s / r) ^ (rootsInside A z r * 2)) := by
        rw [← hrEq, pow_add]
        ring
      _ = _ := hsEq
  have hbase0 : 0 < s / r := div_pos hs0 hr
  have hbase1 : s / r ≠ 1 := ne_of_lt ((div_lt_one hr).mpr hsr)
  have hexp := pow_right_injective₀ hbase0 hbase1
    ((mul_left_cancel₀ (pow_ne_zero 2 (diskNorm_pos B hB z hr).ne')) hpower)
  omega

omit [IsAlgClosed K] in
private theorem eval_approx_square {a b c f : K} (hb : b ≠ 0) (hc : ‖c‖ ≤ 1)
    (hf : c * f ^ 2 = 1) (ha : ‖a / b - f‖ < 1 / 2) :
    ‖c * a ^ 2 - b ^ 2‖ ≤ (1 / 2) * ‖b‖ ^ 2 := by
  have hcf2 : ‖c‖ * ‖f‖ ^ 2 = 1 := by
    simpa [norm_mul, norm_pow] using congrArg (fun x : K => ‖x‖) hf
  have hcf : ‖c * f‖ ≤ 1 := by
    rw [norm_mul]
    have : (‖c‖ * ‖f‖) ^ 2 = ‖c‖ := by
      calc
        _ = ‖c‖ * (‖c‖ * ‖f‖ ^ 2) := by ring
        _ = ‖c‖ := by rw [hcf2, mul_one]
    nlinarith [mul_nonneg (norm_nonneg c) (norm_nonneg f)]
  have hsmall : ‖c * (a / b - f)‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hc (norm_nonneg _) (ha.le.trans (by norm_num))
  have hplus : ‖c * (a / b + f)‖ ≤ 1 := by
    have heq : c * (a / b + f) = c * (a / b - f) + (c * f + c * f) := by ring
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le hsmall
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hcf hcf))
  have hid : c * a ^ 2 - b ^ 2 = (a / b - f) * (c * (a / b + f)) * b ^ 2 := by
    calc
      _ = c * a ^ 2 - (c * f ^ 2) * b ^ 2 := by rw [hf, one_mul]
      _ = _ := by field_simp; ring
  rw [hid, norm_mul, norm_mul, norm_pow]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) hplus |>.trans ha.le

/-- No prime admits the requested continuation through all Teichmüller representatives. -/
theorem noContinuation (p : ℕ) [hp : Fact p.Prime] : ¬ HasContinuation p := by
  classical
  intro h
  obtain ⟨D, F, g, hden, a, R, r, m, δ, _, _, hδ, hball, _, hconn, happ, hbranch,
    _, _, _, hteich, _⟩ := h
  let E := PadicComplex p
  let i : PadicAlgCl p →+* E := algebraMap (PadicAlgCl p) E
  let P : Polynomial E := cyclotomic p E
  have h0 : (0 : PadicAlgCl p) ∈ D := hball (by simpa only [mem_ofPred_eq, norm_zero] using hδ)
  have h1 : (1 : PadicAlgCl p) ∈ D := (hteich 1 ⟨1, Nat.one_pos, one_pow _⟩).1
  have hdist (x : PadicAlgCl p) : ‖i x - 1‖ = ‖x - 1‖ := by
    rw [← map_one i, ← map_sub i]
    exact PadicComplex.norm_extends p (x - 1)
  have hrad : Icc (0 : ℝ) 1 ⊆ closure ((fun x : E => ‖x - (1 : E)‖) '' (i '' D)) := by
    rw [image_image]
    simp only [hdist]
    apply (hconn 1 h1).out
    · apply subset_closure
      exact ⟨1, h1, by simp⟩
    · apply subset_closure
      exact ⟨0, h0, by simp⟩
  have hnorm (x : E) (hx : ‖x - 1‖ ≤ 1) : ‖P.eval x‖ ≤ 1 := by
    have hx1 : ‖x‖ ≤ 1 := by
      calc
        ‖x‖ = ‖(x - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ max ‖x - 1‖ ‖(1 : E)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := by simpa using hx
    rw [show P = ∑ j ∈ Finset.range p, X ^ j from cyclotomic_prime E p, eval_geom_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1)
  obtain ⟨A, B, hB, hAB⟩ := happ (1 / 2) (by norm_num)
  have heval : ∀ x ∈ i '' D, ‖x - (1 : E)‖ ≤ 1 →
      ‖(P * A ^ 2 - B ^ 2).eval x‖ ≤ (1 / 2) * ‖B.eval x‖ ^ 2 := by
    rintro _ ⟨x, hx, rfl⟩ hx1
    obtain ⟨hBx, hAx⟩ := hAB x hx
    change B.eval (i x) ≠ 0 at hBx
    change ‖A.eval (i x) / B.eval (i x) - F x‖ < 1 / 2 at hAx
    have hFx : P.eval (i x) * F x ^ 2 = 1 := hbranch x hx
    simpa only [eval_sub, eval_mul, eval_pow] using
      eval_approx_square hBx (hnorm (i x) hx1) hFx hAx
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : NeZero (p : E) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  obtain ⟨z, hzroot⟩ := (IsAlgClosed.splits P).exists_eval_eq_zero
    (degree_cyclotomic_pos p E hp.out.pos).ne'
  have hz := (isRoot_cyclotomic_iff_charZero hp.out.pos).mp hzroot
  have hzmem : z ∈ P.roots := (mem_roots (cyclotomic_ne_zero p E)).mpr hzroot
  let ρ := ‖z - 1‖
  have hρ0 : 0 < ρ := norm_pos_iff.mpr (hz.sub_one_ne_zero hp.out.one_lt)
  have hρ1 : ρ ≤ 1 := by
    change ‖z - 1‖ ≤ 1
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (by rw [norm_of_pow_eq_one hp.out.ne_zero hz.pow_eq_one, norm_neg, norm_one, max_self])
  have hcount : rootsInside P z ρ = 1 := by
    have hnodup : P.roots.Nodup := roots_cyclotomic_nodup (n := p) (R := E)
    have hfilter : P.roots.filter (fun w => ‖w - z‖ < ρ) = {z} := by
      apply (Multiset.Nodup.ext (hnodup.filter _) (Multiset.nodup_singleton z)).mpr
      intro w
      rw [Multiset.mem_filter, Multiset.mem_singleton]
      constructor
      · rintro ⟨hw, hlt⟩
        by_contra hne
        have hwp := (isRoot_cyclotomic_iff_charZero hp.out.pos).mp (isRoot_of_mem_roots hw)
        exact hlt.ne (dist_primitiveRoots_eq hz hwp hne)
      · rintro rfl
        exact ⟨hzmem, by simpa only [sub_self, norm_zero] using hρ0⟩
    rw [rootsInside, hfilter, Multiset.card_singleton]
  have hle := diskNorm_le_of_eval_le (i '' D) (1 : E) hrad (P * A ^ 2 - B ^ 2) B
    (1 / 2) heval ⟨hρ0.le, hρ1⟩
  have hcenter : ‖(1 : E) - z‖ ≤ ρ := by rw [norm_sub_rev]
  rw [diskNorm_eq_at_center _ hcenter, diskNorm_eq_at_center _ hcenter] at hle
  apply no_approx_square P A B hB z hρ0 hcount
  have hpos := diskNorm_pos B hB z hρ0
  rw [pow_two B, diskNorm_mul _ _ _ hρ0, ← pow_two]
  exact hle.trans_lt (by nlinarith)

end

end OMA.S_mo_352615

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352615.main) := by
  intro h
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact OMA.S_mo_352615.noContinuation 2 (h 2)
