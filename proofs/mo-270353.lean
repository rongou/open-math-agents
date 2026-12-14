import OMAStatements.S_mo_270353
import Mathlib

-- Credit: @dynamicwebpaige

namespace MO270353

open Filter Topology
open scoped ENNReal

private abbrev E (q : ℝ≥0∞) (n : ℕ) : Type :=
  PiLp q (fun _ : Fin (n + 1) => ℝ)

private lemma hp_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le Fact.out).ne'

private lemma hp_toReal_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos hp_ne_zero hp_top

private instance instFiniteDimensionalE (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    FiniteDimensional ℝ (E q n) :=
  Module.Finite.equiv (WithLp.linearEquiv q ℝ (Fin (n + 1) → ℝ)).symm

private instance instCompleteSpaceE (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    CompleteSpace (E q n) :=
  FiniteDimensional.complete ℝ (E q n)

private noncomputable def coordProj {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (S : ℕ → Prop) [DecidablePred S] :
    OMA.S_mo_270353.Sum p q →L[ℝ] OMA.S_mo_270353.Sum p q :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun n => if S n then x n else 0,
          Memℓp.mono' (lp.memℓp x) fun n => by split_ifs <;> simp⟩
      map_add' := fun x y => by
        refine lp.ext (funext fun n => ?_)
        simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        refine lp.ext (funext fun n => ?_)
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun x => by
      rw [one_mul]
      exact lp.norm_mono hp_ne_zero fun n => by
        change ‖if S n then x n else 0‖ ≤ ‖x n‖
        split_ifs <;> simp)

private lemma coordProj_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (S : ℕ → Prop) [DecidablePred S] (x : OMA.S_mo_270353.Sum p q) (n : ℕ) :
    coordProj S x n = if S n then x n else 0 :=
  rfl

private lemma norm_coordProj_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (S : ℕ → Prop) [DecidablePred S] (x : OMA.S_mo_270353.Sum p q) :
    ‖coordProj S x‖ ≤ ‖x‖ :=
  lp.norm_mono hp_ne_zero fun n => by
    rw [coordProj_apply]
    split_ifs <;> simp

private lemma exists_tail_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ⊤)
    (x : OMA.S_mo_270353.Sum p q) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N < M ∧ ‖coordProj (fun n => M ≤ n) x‖ ≤ ε := by
  have hp_pos : 0 < p.toReal := hp_toReal_pos hp_top
  have hsub : ∀ M : ℕ,
      coordProj (fun n => M ≤ n) x = x - ∑ i ∈ Finset.range M, lp.single p i (x i) := by
    intro M
    refine lp.ext (funext fun n => ?_)
    simp only [coordProj_apply, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_single, Pi.sub_apply,
      Finset.sum_apply, Finset.sum_pi_single, Finset.mem_range]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · omega
  have hnorm_eq : ∀ M : ℕ,
      ‖coordProj (fun n => M ≤ n) x‖ ^ p.toReal =
        ‖x‖ ^ p.toReal - ∑ i ∈ Finset.range M, ‖x i‖ ^ p.toReal := by
    intro M
    rw [hsub M, lp.norm_compl_sum_single hp_pos x (Finset.range M)]
  have htend : Tendsto (fun M => ∑ i ∈ Finset.range M, ‖x i‖ ^ p.toReal)
      atTop (𝓝 (‖x‖ ^ p.toReal)) :=
    (lp.hasSum_norm hp_pos x).tendsto_sum_nat
  have htend_sub : Tendsto (fun M => ‖x‖ ^ p.toReal - ∑ i ∈ Finset.range M, ‖x i‖ ^ p.toReal)
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ‖x‖ ^ p.toReal)).sub htend
  have hev : ∀ᶠ M in atTop,
      ‖x‖ ^ p.toReal - ∑ i ∈ Finset.range M, ‖x i‖ ^ p.toReal < ε ^ p.toReal :=
    htend_sub.eventually (Iio_mem_nhds (Real.rpow_pos_of_pos hε p.toReal))
  obtain ⟨M, hNM, hM⟩ := ((eventually_gt_atTop N).and hev).exists
  refine ⟨M, hNM, ?_⟩
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) hε.le hp_pos, hnorm_eq M]
  exact hM.le

private lemma exists_unit_vanishing {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (Y : Submodule ℝ (OMA.S_mo_270353.Sum p q)) (hY_inf : ¬ FiniteDimensional ℝ Y) (N : ℕ) :
    ∃ y : OMA.S_mo_270353.Sum p q, y ∈ Y ∧ ‖y‖ = 1 ∧ ∀ n < N, y n = 0 := by
  let trunc : Y →ₗ[ℝ] (∀ i : Fin N, E q i.val) :=
    { toFun := fun y i => y.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin : FiniteDimensional ℝ (∀ i : Fin N, E q i.val) := Module.Finite.pi
  have hnot_inj : ¬ Function.Injective trunc := fun hinj =>
    hY_inf (FiniteDimensional.of_injective trunc hinj)
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨y₀, hy₀_zero, hy₀_ne⟩ := hnot_inj
  have hv_ne : (y₀ : OMA.S_mo_270353.Sum p q) ≠ 0 := fun h => hy₀_ne (Subtype.ext h)
  have hv_norm : ‖(y₀ : OMA.S_mo_270353.Sum p q)‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  refine ⟨‖(y₀ : OMA.S_mo_270353.Sum p q)‖⁻¹ • (y₀ : OMA.S_mo_270353.Sum p q),
    Y.smul_mem _ y₀.2, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm]
  · intro n hn
    have h0 : (y₀ : OMA.S_mo_270353.Sum p q) n = 0 := congr_fun hy₀_zero ⟨n, hn⟩
    simp [lp.coeFn_smul, h0]

private lemma exists_hump_step {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ⊤)
    (Y : Submodule ℝ (OMA.S_mo_270353.Sum p q)) (hY_inf : ¬ FiniteDimensional ℝ Y)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∃ y : OMA.S_mo_270353.Sum p q,
      N < M ∧ y ∈ Y ∧ ‖y‖ = 1 ∧ (∀ n < N, y n = 0) ∧
      ‖coordProj (fun n => M ≤ n) y‖ ≤ ε := by
  obtain ⟨y, hyY, hy1, hy0⟩ := exists_unit_vanishing Y hY_inf N
  obtain ⟨M, hNM, htail⟩ := exists_tail_le hp_top y N hε
  exact ⟨M, y, hNM, hyY, hy1, hy0, htail⟩

private lemma exists_hump_seq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ⊤)
    (Y : Submodule ℝ (OMA.S_mo_270353.Sum p q)) (hY_inf : ¬ FiniteDimensional ℝ Y) :
    ∃ (N : ℕ → ℕ) (y : ℕ → OMA.S_mo_270353.Sum p q),
      N 0 = 0 ∧ (∀ k, N k < N (k + 1)) ∧
      (∀ k, y k ∈ Y) ∧ (∀ k, ‖y k‖ = 1) ∧
      (∀ k n, n < N k → y k n = 0) ∧
      (∀ k, ‖coordProj (fun n => N (k + 1) ≤ n) (y k)‖ ≤ (2 : ℝ)⁻¹ ^ (k + 4)) := by
  have hε : ∀ k : ℕ, 0 < (2 : ℝ)⁻¹ ^ (k + 4) := fun k => by positivity
  let step (m k : ℕ) : ℕ × OMA.S_mo_270353.Sum p q :=
    let h := exists_hump_step hp_top Y hY_inf m (hε k)
    (h.choose, h.choose_spec.choose)
  have hstep : ∀ m k,
      m < (step m k).1 ∧ (step m k).2 ∈ Y ∧ ‖(step m k).2‖ = 1 ∧
      (∀ n < m, (step m k).2 n = 0) ∧
      ‖coordProj (fun n => (step m k).1 ≤ n) (step m k).2‖ ≤ (2 : ℝ)⁻¹ ^ (k + 4) := by
    intro m k
    exact (exists_hump_step hp_top Y hY_inf m (hε k)).choose_spec.choose_spec
  let seq : ℕ → ℕ × OMA.S_mo_270353.Sum p q :=
    Nat.rec (step 0 0) (fun k prev => step prev.1 (k + 1))
  let N : ℕ → ℕ := fun k => match k with | 0 => 0 | k + 1 => (seq k).1
  let y : ℕ → OMA.S_mo_270353.Sum p q := fun k => (seq k).2
  have hseq_eq : ∀ k, seq k = step (N k) k := by
    intro k
    cases k with
    | zero => rfl
    | succ k => rfl
  have hall : ∀ k,
      N k < N (k + 1) ∧ y k ∈ Y ∧ ‖y k‖ = 1 ∧
      (∀ n < N k, y k n = 0) ∧
      ‖coordProj (fun n => N (k + 1) ≤ n) (y k)‖ ≤ (2 : ℝ)⁻¹ ^ (k + 4) := by
    intro k
    have hk := hstep (N k) k
    have heq := hseq_eq k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [N, heq] using hk.1
    · simpa only [y, heq] using hk.2.1
    · simpa only [y, heq] using hk.2.2.1
    · simpa only [y, heq] using hk.2.2.2.1
    · simpa only [N, y, heq] using hk.2.2.2.2
  exact ⟨N, y, rfl, fun k => (hall k).1, fun k => (hall k).2.1, fun k => (hall k).2.2.1,
    fun k => (hall k).2.2.2.1, fun k => (hall k).2.2.2.2⟩

private lemma exists_lt_succ {N : ℕ → ℕ} (hNstep : ∀ k, N k < N (k + 1)) (n : ℕ) :
    ∃ k, n < N (k + 1) := by
  have hmono : StrictMono N := strictMono_nat_of_lt_succ hNstep
  exact ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le (n + 1))⟩

private lemma norm_blockProj_rpow {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ⊤)
    (a b : ℕ) (x : OMA.S_mo_270353.Sum p q) :
    ‖coordProj (fun n => a ≤ n ∧ n < b) x‖ ^ p.toReal =
      ∑ n ∈ Finset.Ico a b, ‖x n‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := hp_toReal_pos hp_top
  rw [lp.norm_rpow_eq_tsum hp_pos]
  rw [tsum_eq_sum (s := Finset.Ico a b)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ico] at hn
    simp [coordProj_apply, hn]
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    simp [coordProj_apply, hn, Real.zero_rpow hp_pos.ne']

private theorem main_proof :
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], p ≠ ⊤ →
      ∀ Y : Submodule ℝ (OMA.S_mo_270353.Sum p q),
        IsClosed (Y : Set (OMA.S_mo_270353.Sum p q)) → ¬ FiniteDimensional ℝ Y →
        ∃ Z : Submodule ℝ (OMA.S_mo_270353.Sum p q), Z ≤ Y ∧
          Nonempty (lp (fun _ : ℕ => ℝ) p ≃L[ℝ] Z) ∧
          ∃ P : OMA.S_mo_270353.Sum p q →L[ℝ] OMA.S_mo_270353.Sum p q,
            (∀ x, P x ∈ Z) ∧ ∀ z ∈ Z, P z = z := by
  intro p q _ _ hp_top Y hY_closed hY_inf
  have hp_pos : 0 < p.toReal := hp_toReal_pos hp_top
  obtain ⟨N, y, hN0, hNstep, hyY, hy1, hy0, htail⟩ := exists_hump_seq hp_top Y hY_inf
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ hNstep
  let inBlock (k n : ℕ) : Prop := N k ≤ n ∧ n < N (k + 1)
  have hblock_disj_pt : ∀ {j k n : ℕ}, j ≠ k → inBlock j n → inBlock k n → False := by
    intro j k n hjk hj hk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have : N (j + 1) ≤ N k := hNmono.monotone hlt
      omega
    · have : N (k + 1) ≤ N j := hNmono.monotone hgt
      omega
  have hblock_disj : ∀ {j k : ℕ}, j ≠ k →
      Disjoint (Finset.Ico (N j) (N (j + 1))) (Finset.Ico (N k) (N (k + 1))) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro n hnj hnk
    rw [Finset.mem_Ico] at hnj hnk
    exact hblock_disj_pt hjk hnj hnk
  let bIdx (n : ℕ) : ℕ := Nat.find (exists_lt_succ hNstep n)
  have hbIdx_mem : ∀ n, inBlock (bIdx n) n := by
    intro n
    have hlt : n < N (bIdx n + 1) := Nat.find_spec (exists_lt_succ hNstep n)
    refine ⟨?_, hlt⟩
    cases hk : bIdx n with
    | zero => rw [hN0]; exact Nat.zero_le n
    | succ m =>
      have hmin := Nat.find_min (exists_lt_succ hNstep n) (show m < bIdx n by omega)
      exact Nat.le_of_not_lt hmin
  have hbIdx_eq_iff : ∀ k n, bIdx n = k ↔ inBlock k n := by
    intro k n
    constructor
    · rintro rfl; exact hbIdx_mem n
    · intro hkn
      by_contra hne
      exact hblock_disj_pt hne (hbIdx_mem n) hkn
  let B (k : ℕ) : OMA.S_mo_270353.Sum p q →L[ℝ] OMA.S_mo_270353.Sum p q :=
    coordProj (inBlock k)
  let u (k : ℕ) : OMA.S_mo_270353.Sum p q := B k (y k)
  have hy_sub_u : ∀ k, y k - u k = coordProj (fun n => N (k + 1) ≤ n) (y k) := by
    intro k
    refine lp.ext (funext fun n => ?_)
    simp only [u, B, lp.coeFn_sub, Pi.sub_apply, coordProj_apply, inBlock]
    by_cases h1 : n < N k
    · have h2 : ¬ (N k ≤ n ∧ n < N (k + 1)) := by omega
      have h3 : ¬ (N (k + 1) ≤ n) := by have := hNstep k; omega
      simp [h2, h3, hy0 k n h1]
    · by_cases h2 : n < N (k + 1)
      · have h3 : N k ≤ n ∧ n < N (k + 1) := ⟨Nat.le_of_not_lt h1, h2⟩
        have h4 : ¬ (N (k + 1) ≤ n) := by omega
        simp [h3, h4]
      · have h3 : ¬ (N k ≤ n ∧ n < N (k + 1)) := by omega
        have h4 : N (k + 1) ≤ n := Nat.le_of_not_lt h2
        simp [h3, h4]
  have hdiff_le : ∀ k, ‖y k - u k‖ ≤ (2 : ℝ)⁻¹ ^ (k + 4) := fun k => by
    rw [hy_sub_u k]; exact htail k
  have hu_ge_half : ∀ k, (1 / 2 : ℝ) ≤ ‖u k‖ := by
    intro k
    have htri : ‖y k‖ ≤ ‖y k - u k‖ + ‖u k‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y k - u k) (u k)
    have hpow : (2 : ℝ)⁻¹ ^ (k + 4) ≤ (2 : ℝ)⁻¹ ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 4 k)
    have hdiff : ‖y k - u k‖ ≤ 1 / 2 := by
      have : (2 : ℝ)⁻¹ ^ 4 ≤ (1 / 2 : ℝ) := by norm_num
      exact (hdiff_le k).trans (hpow.trans this)
    rw [hy1 k] at htri
    linarith
  have hu_pos : ∀ k, 0 < ‖u k‖ := fun k => lt_of_lt_of_le (by norm_num) (hu_ge_half k)
  let e (k : ℕ) : OMA.S_mo_270353.Sum p q := ‖u k‖⁻¹ • u k
  have he_norm : ∀ k, ‖e k‖ = 1 := fun k => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hu_pos k).ne']
  have he_support : ∀ k n, ¬ inBlock k n → e k n = 0 := by
    intro k n hn
    simp only [e, u, B, lp.coeFn_smul, Pi.smul_apply, coordProj_apply, if_neg hn, smul_zero]
  have hB_e_self : ∀ k, B k (e k) = e k := by
    intro k
    refine lp.ext (funext fun n => ?_)
    simp only [B, coordProj_apply]
    split_ifs with h
    · rfl
    · exact (he_support k n h).symm
  have hB_e_ne : ∀ {j k : ℕ}, j ≠ k → B j (e k) = 0 := by
    intro j k hjk
    refine lp.ext (funext fun n => ?_)
    simp only [B, coordProj_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with h
    · exact he_support k n fun hk => hblock_disj_pt hjk h hk
    · rfl
  have hdual : ∀ k, ∃ ψ : StrongDual ℝ (OMA.S_mo_270353.Sum p q), ‖ψ‖ = 1 ∧ ψ (e k) = 1 := by
    intro k
    obtain ⟨ψ, hψ1, hψ2⟩ := exists_dual_vector ℝ (e k) (by rw [he_norm k]; exact one_ne_zero)
    exact ⟨ψ, hψ1, by simpa [he_norm k] using hψ2⟩
  let ψ (k : ℕ) : StrongDual ℝ (OMA.S_mo_270353.Sum p q) := (hdual k).choose
  have hψ_norm : ∀ k, ‖ψ k‖ = 1 := fun k => (hdual k).choose_spec.1
  have hψ_apply : ∀ k, ψ k (e k) = 1 := fun k => (hdual k).choose_spec.2
  let φ (k : ℕ) : StrongDual ℝ (OMA.S_mo_270353.Sum p q) := (ψ k).comp (B k)
  have hφ_le_B : ∀ k x, ‖φ k x‖ ≤ ‖B k x‖ := by
    intro k x
    calc ‖φ k x‖ = ‖ψ k (B k x)‖ := rfl
      _ ≤ ‖ψ k‖ * ‖B k x‖ := (ψ k).le_opNorm (B k x)
      _ = ‖B k x‖ := by rw [hψ_norm k, one_mul]
  have hφ_norm_le : ∀ k, ‖φ k‖ ≤ 1 := fun k =>
    (φ k).opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      exact (hφ_le_B k x).trans (norm_coordProj_le _ x)
  have hφ_e_self : ∀ k, φ k (e k) = 1 := fun k => by
    change ψ k (B k (e k)) = 1
    rw [hB_e_self k, hψ_apply k]
  have hφ_e_ne : ∀ {j k : ℕ}, j ≠ k → φ j (e k) = 0 := fun hjk => by
    change ψ _ (B _ (e _)) = 0
    rw [hB_e_ne hjk, map_zero]
  have hΦ_sum : ∀ (x : OMA.S_mo_270353.Sum p q) (s : Finset ℕ),
      ∑ k ∈ s, ‖φ k x‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
    intro x s
    calc ∑ k ∈ s, ‖φ k x‖ ^ p.toReal
        ≤ ∑ k ∈ s, ‖B k x‖ ^ p.toReal :=
          Finset.sum_le_sum fun k _ => Real.rpow_le_rpow (norm_nonneg _) (hφ_le_B k x) hp_pos.le
      _ = ∑ k ∈ s, ∑ n ∈ Finset.Ico (N k) (N (k + 1)), ‖x n‖ ^ p.toReal :=
          Finset.sum_congr rfl fun k _ => norm_blockProj_rpow hp_top (N k) (N (k + 1)) x
      _ = ∑ n ∈ s.biUnion (fun k => Finset.Ico (N k) (N (k + 1))), ‖x n‖ ^ p.toReal :=
          (Finset.sum_biUnion fun a _ b _ hab => hblock_disj hab).symm
      _ ≤ ‖x‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp_pos x _
  let Φ : OMA.S_mo_270353.Sum p q →L[ℝ] lp (fun _ : ℕ => ℝ) p :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun k => φ k x, memℓp_gen' (hΦ_sum x)⟩
        map_add' := fun x₁ x₂ => by ext k; exact map_add (φ k) x₁ x₂
        map_smul' := fun a x => by ext k; exact map_smul (φ k) a x }
      1
      (fun x => by
        rw [one_mul]
        exact lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg x) (hΦ_sum x))
  have hΦ_apply : ∀ x k, Φ x k = φ k x := fun _ _ => rfl
  let rawT (c : lp (fun _ : ℕ => ℝ) p) (n : ℕ) : E q n := c (bIdx n) • e (bIdx n) n
  have hT_sum : ∀ (c : lp (fun _ : ℕ => ℝ) p) (s : Finset ℕ),
      ∑ n ∈ s, ‖rawT c n‖ ^ p.toReal ≤ ‖c‖ ^ p.toReal := by
    intro c s
    let K := s.image bIdx
    have hsub : s ⊆ K.biUnion (fun k => Finset.Ico (N k) (N (k + 1))) := by
      intro n hn
      rw [Finset.mem_biUnion]
      refine ⟨bIdx n, Finset.mem_image_of_mem bIdx hn, ?_⟩
      rw [Finset.mem_Ico]
      exact hbIdx_mem n
    calc ∑ n ∈ s, ‖rawT c n‖ ^ p.toReal
        ≤ ∑ n ∈ K.biUnion (fun k => Finset.Ico (N k) (N (k + 1))), ‖rawT c n‖ ^ p.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ K, ∑ n ∈ Finset.Ico (N k) (N (k + 1)), ‖rawT c n‖ ^ p.toReal :=
          Finset.sum_biUnion fun a _ b _ hab => hblock_disj hab
      _ = ∑ k ∈ K, ‖c k‖ ^ p.toReal := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hblock : ∑ n ∈ Finset.Ico (N k) (N (k + 1)), ‖rawT c n‖ ^ p.toReal =
              ‖c k‖ ^ p.toReal * ∑ n ∈ Finset.Ico (N k) (N (k + 1)), ‖e k n‖ ^ p.toReal := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [Finset.mem_Ico] at hn
            have hb : bIdx n = k := (hbIdx_eq_iff k n).mpr hn
            simp only [rawT, hb, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          rw [hblock, ← norm_blockProj_rpow hp_top (N k) (N (k + 1)) (e k)]
          change ‖c k‖ ^ p.toReal * ‖B k (e k)‖ ^ p.toReal = ‖c k‖ ^ p.toReal
          rw [hB_e_self k, he_norm k, Real.one_rpow, mul_one]
      _ ≤ ‖c‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp_pos c K
  let T : lp (fun _ : ℕ => ℝ) p →L[ℝ] OMA.S_mo_270353.Sum p q :=
    LinearMap.mkContinuous
      { toFun := fun c => ⟨rawT c, memℓp_gen' (hT_sum c)⟩
        map_add' := fun c₁ c₂ => by
          refine lp.ext (funext fun n => ?_)
          simp only [rawT, lp.coeFn_add, Pi.add_apply, add_smul]
        map_smul' := fun a c => by
          refine lp.ext (funext fun n => ?_)
          simp only [rawT, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul] }
      1
      (fun c => by
        rw [one_mul]
        exact lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg c) (hT_sum c))
  have hB_T : ∀ (c : lp (fun _ : ℕ => ℝ) p) (k : ℕ), B k (T c) = c k • e k := by
    intro c k
    refine lp.ext (funext fun n => ?_)
    simp only [B, coordProj_apply, lp.coeFn_smul, Pi.smul_apply]
    split_ifs with h
    · have hb : bIdx n = k := (hbIdx_eq_iff k n).mpr h
      change c (bIdx n) • e (bIdx n) n = c k • e k n
      rw [hb]
    · rw [he_support k n h, smul_zero]
  have hΦ_T : ∀ c : lp (fun _ : ℕ => ℝ) p, Φ (T c) = c := by
    intro c
    ext k
    rw [hΦ_apply]
    change ψ k (B k (T c)) = c k
    rw [hB_T c k, map_smul, hψ_apply k, smul_eq_mul, mul_one]
  have hT_single : ∀ k : ℕ, T (lp.single (E := fun _ : ℕ => ℝ) p k (1 : ℝ)) = e k := by
    intro k
    refine lp.ext (funext fun n => ?_)
    have hval : T (lp.single (E := fun _ : ℕ => ℝ) p k (1 : ℝ)) n =
        (lp.single (E := fun _ : ℕ => ℝ) p k (1 : ℝ)) (bIdx n) • e (bIdx n) n := rfl
    rw [hval]
    by_cases h : bIdx n = k
    · rw [h, lp.single_apply_self, one_smul]
    · rw [lp.single_apply_ne (E := fun _ : ℕ => ℝ) p k (1 : ℝ) h, zero_smul]
      exact (he_support k n fun hk => h ((hbIdx_eq_iff k n).mpr hk)).symm
  have hT_hasSum : ∀ c : lp (fun _ : ℕ => ℝ) p, HasSum (fun k => c k • e k) (T c) := by
    intro c
    have h1 := (lp.hasSum_single hp_top c).map T T.continuous
    refine h1.congr_fun fun k => ?_
    dsimp only [Function.comp_apply]
    have hsing : lp.single (E := fun _ : ℕ => ℝ) p k (c k) =
        c k • lp.single (E := fun _ : ℕ => ℝ) p k (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsing, map_smul, hT_single k]
  let Rterm (k : ℕ) : OMA.S_mo_270353.Sum p q →L[ℝ] OMA.S_mo_270353.Sum p q :=
    (φ k).smulRight (‖u k‖⁻¹ • (y k - u k))
  have hRterm_le : ∀ k, ‖Rterm k‖ ≤ (2 : ℝ)⁻¹ ^ 3 * (2 : ℝ)⁻¹ ^ k := by
    intro k
    have hinv : ‖u k‖⁻¹ ≤ 2 := by
      have := hu_ge_half k
      rw [inv_le_comm₀ (hu_pos k) (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc ‖Rterm k‖ = ‖φ k‖ * ‖‖u k‖⁻¹ • (y k - u k)‖ :=
          ContinuousLinearMap.norm_smulRight_apply (φ k) _
      _ = ‖φ k‖ * (‖u k‖⁻¹ * ‖y k - u k‖) := by
          rw [norm_smul, norm_inv, norm_norm]
      _ ≤ 1 * (2 * (2 : ℝ)⁻¹ ^ (k + 4)) := by
          gcongr
          · exact hφ_norm_le k
          · exact hdiff_le k
      _ = (2 : ℝ)⁻¹ ^ 3 * (2 : ℝ)⁻¹ ^ k := by ring
  have hgeom : HasSum (fun k : ℕ => (2 : ℝ)⁻¹ ^ 3 * (2 : ℝ)⁻¹ ^ k) (1 / 4 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).mul_left
      ((2 : ℝ)⁻¹ ^ 3)
    have heq : (2 : ℝ)⁻¹ ^ 3 * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 / 4 := by norm_num
    rwa [heq] at h
  have hRnorm_summable : Summable (fun k => ‖Rterm k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hRterm_le hgeom.summable
  have hR_summable : Summable Rterm := hRnorm_summable.of_norm
  let R : OMA.S_mo_270353.Sum p q →L[ℝ] OMA.S_mo_270353.Sum p q := ∑' k, Rterm k
  have hR_norm_lt : ‖R‖ < 1 := by
    have hR_le : ‖R‖ ≤ 1 / 4 := by
      calc ‖R‖ ≤ ∑' k, ‖Rterm k‖ := norm_tsum_le_tsum_norm hRnorm_summable
        _ ≤ ∑' k, (2 : ℝ)⁻¹ ^ 3 * (2 : ℝ)⁻¹ ^ k :=
            hRnorm_summable.tsum_le_tsum hRterm_le hgeom.summable
        _ = 1 / 4 := hgeom.tsum_eq
    linarith
  have hR_apply : ∀ x, R x = ∑' k, Rterm k x := fun x =>
    ((hR_summable.hasSum.map (ContinuousLinearMap.apply ℝ (OMA.S_mo_270353.Sum p q) x)
      (ContinuousLinearMap.apply ℝ (OMA.S_mo_270353.Sum p q) x).continuous).tsum_eq).symm
  have hR_e : ∀ j, R (e j) = ‖u j‖⁻¹ • (y j - u j) := by
    intro j
    rw [hR_apply (e j), tsum_eq_single j]
    · simp only [Rterm, ContinuousLinearMap.smulRight_apply, hφ_e_self j, one_smul]
    · intro k hkj
      simp only [Rterm, ContinuousLinearMap.smulRight_apply, hφ_e_ne hkj, zero_smul]
  let uK : (OMA.S_mo_270353.Sum p q →L[ℝ] OMA.S_mo_270353.Sum p q)ˣ :=
    Units.oneSub (-R) (by rw [norm_neg]; exact hR_norm_lt)
  let K : OMA.S_mo_270353.Sum p q ≃L[ℝ] OMA.S_mo_270353.Sum p q :=
    ContinuousLinearEquiv.ofUnit uK
  have hK_apply : ∀ x, K x = x + R x := by
    intro x
    change (1 - (-R)) x = x + R x
    simp [sub_neg_eq_add]
  have hK_e_mem : ∀ k, K (e k) ∈ Y := by
    intro k
    have heq : K (e k) = ‖u k‖⁻¹ • y k := by
      rw [hK_apply, hR_e k]
      simp only [e, ← smul_add, add_sub_cancel]
    rw [heq]
    exact Y.smul_mem _ (hyY k)
  let L : lp (fun _ : ℕ => ℝ) p →L[ℝ] OMA.S_mo_270353.Sum p q :=
    K.toContinuousLinearMap.comp T
  let Z : Submodule ℝ (OMA.S_mo_270353.Sum p q) := LinearMap.range L.toLinearMap
  have hZY : Z ≤ Y := by
    rintro z ⟨c, rfl⟩
    have hsum : HasSum (fun k => c k • K (e k)) (L c) := by
      have h := (hT_hasSum c).map K.toContinuousLinearMap K.continuous
      exact h.congr_fun fun k => by simp
    refine hY_closed.mem_of_tendsto hsum (Eventually.of_forall fun s => ?_)
    exact Y.sum_mem fun k _ => Y.smul_mem _ (hK_e_mem k)
  let eZ : lp (fun _ : ℕ => ℝ) p ≃L[ℝ] Z :=
    { toFun := fun c => ⟨L c, ⟨c, rfl⟩⟩
      invFun := fun z => Φ (K.symm z.1)
      map_add' := fun c₁ c₂ => Subtype.ext (map_add L c₁ c₂)
      map_smul' := fun a c => Subtype.ext (map_smul L a c)
      left_inv := fun c => by
        change Φ (K.symm (K (T c))) = c
        rw [K.symm_apply_apply, hΦ_T c]
      right_inv := fun z => by
        rcases z with ⟨_, c, rfl⟩
        apply Subtype.ext
        change K (T (Φ (K.symm (K (T c))))) = K (T c)
        rw [K.symm_apply_apply, hΦ_T c]
      continuous_toFun := L.continuous.subtype_mk _
      continuous_invFun := (Φ.continuous.comp K.symm.continuous).comp continuous_subtype_val }
  let P : OMA.S_mo_270353.Sum p q →L[ℝ] OMA.S_mo_270353.Sum p q :=
    L.comp (Φ.comp K.symm.toContinuousLinearMap)
  refine ⟨Z, hZY, ⟨eZ⟩, P, ?_, ?_⟩
  · intro x
    exact ⟨Φ (K.symm x), rfl⟩
  · rintro z ⟨c, rfl⟩
    change K (T (Φ (K.symm (K (T c))))) = K (T c)
    rw [K.symm_apply_apply, hΦ_T c]

end MO270353

theorem OMA.solution : type_of% @OMA.S_mo_270353.main := MO270353.main_proof
