import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1_H1_R1

/-! The affine shell argument is adapted from the merged proof of
`Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H2`.
The edge family is now an explicit parameter. -/

namespace PrescribedProgressionExtraction

def midpointStepEquiv {ι F : Type*} [Field F] (x h : F) (hh : h ≠ 0) :
    ((ι → F) × (ι → F)) ≃ ((ι → F) × (ι → F)) where
  toFun ab := (fun i => ab.1 i * x + ab.2 i, fun i => ab.1 i * h)
  invFun yv := (fun i => yv.2 i / h, fun i => yv.1 i - yv.2 i / h * x)
  left_inv ab := by aesop
  right_inv yv := by aesop

theorem card_affine_midpoint_step {ι F : Type*} [Field F] [Fintype F] [Fintype ι]
    [DecidableEq ι] [DecidableEq F] (x h : F) (hh : h ≠ 0) (S U : Finset (ι → F)) :
    (Finset.univ.filter (fun ab : (ι → F) × (ι → F) =>
      (fun i => ab.1 i * x + ab.2 i) ∈ S ∧ (fun i => ab.1 i * h) ∈ U)).card =
        S.card * U.card := by
  classical
  let e := midpointStepEquiv (ι := ι) x h hh
  let Good := Finset.univ.filter (fun ab : (ι → F) × (ι → F) =>
    (fun i => ab.1 i * x + ab.2 i) ∈ S ∧ (fun i => ab.1 i * h) ∈ U)
  have hmap : Good.map e.toEmbedding = S ×ˢ U := by
    ext z
    rw [Finset.mem_map_equiv, Finset.mem_product]
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    change (e (e.symm z)).1 ∈ S ∧ (e (e.symm z)).2 ∈ U ↔ _
    simp
  change Good.card = _
  rw [← Finset.card_product, ← hmap, Finset.card_map]

end PrescribedProgressionExtraction


namespace PrescribedProgressionExtraction

theorem half_box_midpoint {p : ℕ} [NeZero p] {a b c : ZMod p}
    (ha : 2 * a.val < p) (hb : 2 * b.val < p) (hc : 2 * c.val < p)
    (h : a + c = 2 * b) : a.val + c.val = 2 * b.val := by
  have hcast : ((a.val + c.val : ℕ) : ZMod p) = ((2 * b.val : ℕ) : ZMod p) := by aesop
  have hl : a.val + c.val < p := by omega
  simpa only [ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hb] using
    congrArg ZMod.val hcast

theorem shell_step_squared {p d : ℕ} [NeZero p]
    (a b c : Fin d → ZMod p) {lo w : ℝ}
    (ha : ∀ i, 2 * (a i).val < p) (hb : ∀ i, 2 * (b i).val < p)
    (hc : ∀ i, 2 * (c i).val < p) (h : ∀ i, a i + c i = 2 * b i)
    (ha_hi : ∑ i, ((a i).val : ℝ)^2 ≤ lo + w)
    (hb_lo : lo ≤ ∑ i, ((b i).val : ℝ)^2)
    (hc_hi : ∑ i, ((c i).val : ℝ)^2 ≤ lo + w) :
    ∑ i, (((c i).val : ℝ) - ((b i).val : ℝ))^2 ≤ w := by
  have hid : 2 * (∑ i, (((c i).val : ℝ) - ((b i).val : ℝ))^2) =
      (∑ i, ((a i).val : ℝ)^2) + (∑ i, ((c i).val : ℝ)^2) -
        2 * (∑ i, ((b i).val : ℝ)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ((a i).val : ℝ) + ((c i).val : ℝ) = 2 * ((b i).val : ℝ) := by
      exact_mod_cast half_box_midpoint (ha i) (hb i) (hc i) (h i)
    linear_combination
      -(((a i).val : ℝ) - ((c i).val : ℝ) + 2 * ((b i).val : ℝ)) * hi
  linarith only [hid, ha_hi, hb_lo, hc_hi]

end PrescribedProgressionExtraction


namespace PrescribedProgressionExtraction

open Finset

theorem delete_one_per_edge {α ι : Type*} [DecidableEq α]
    (S : Finset α) (G : Finset ι) (edge : ι → Finset α)
    (hne : ∀ e ∈ G, (edge e).Nonempty) :
    ∃ B ⊆ S, (∀ e ∈ G, ¬ edge e ⊆ B) ∧
      S.card ≤ B.card + (G.filter fun e => edge e ⊆ S).card := by
  classical
  let bad := G.filter fun e => edge e ⊆ S
  have hsel (e : ↥bad) : ∃ x, x ∈ edge e.val :=
    hne e.val (Finset.mem_filter.mp e.property).1
  let hit : ↥bad → α := fun e => Classical.choose (hsel e)
  let removed := bad.attach.image hit
  refine ⟨S \ removed, Finset.sdiff_subset, ?_, ?_⟩
  · intro e he h
    let witness : ↥bad := ⟨e, Finset.mem_filter.mpr ⟨he, h.trans Finset.sdiff_subset⟩⟩
    have hw : hit witness ∈ edge e := Classical.choose_spec (hsel witness)
    have hw' : hit witness ∈ removed :=
      Finset.mem_image.mpr ⟨witness, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (h hw)).2 hw'
  · grind

theorem exists_large_after_deletion {α ι ϕ : Type*} [DecidableEq α]
    (maps : Finset ϕ) (hmaps : maps.Nonempty) (kept : ϕ → Finset α)
    (G : Finset ι) (edge : ι → Finset α) (hne : ∀ e ∈ G, (edge e).Nonempty)
    {K : ℝ} (hmass : K * maps.card ≤
      ∑ f ∈ maps, (((kept f).card : ℝ) - (G.filter fun e => edge e ⊆ kept f).card)) :
    ∃ f ∈ maps, ∃ B ⊆ kept f, (∀ e ∈ G, ¬ edge e ⊆ B) ∧ K ≤ B.card := by
  classical
  by_contra! h
  have hless (f : ϕ) (hf : f ∈ maps) :
      ((kept f).card : ℝ) - (G.filter fun e => edge e ⊆ kept f).card < K := by
    obtain ⟨B, hB, hfree, hcard⟩ := delete_one_per_edge (kept f) G edge hne
    have hcard' : ((kept f).card : ℝ) ≤
        (B.card : ℝ) + (G.filter fun e => edge e ⊆ kept f).card := by exact_mod_cast hcard
    linarith only [hcard', h f hf B hB hfree]
  have hsum := Finset.sum_lt_sum_of_nonempty hmaps hless
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm (maps.card : ℝ)] at hsum
  exact (not_lt_of_ge hmass) hsum

end PrescribedProgressionExtraction



namespace PrescribedProgressionExtraction

open Finset

def absPack {d : ℕ} (R : ℕ) (v : Fin d → ℤ) : Multiset (Fin (d + 1)) :=
  (univ.val.bind fun i => Multiset.replicate (v i).natAbs i.castSucc) +
    Multiset.replicate (R - ∑ i, (v i).natAbs) (Fin.last d)

theorem absPack_card {d R : ℕ} {v : Fin d → ℤ} (hv : (∑ i, (v i).natAbs) ≤ R) :
    (absPack R v).card = R := by
  simp only [absPack, Multiset.card_add, Multiset.card_bind, Function.comp_def,
    Multiset.card_replicate]
  change (∑ i, (v i).natAbs) + (R - ∑ i, (v i).natAbs) = R
  omega

theorem absPack_count {d R : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    (absPack R v).count i.castSucc = (v i).natAbs := by
  simp only [absPack, Multiset.count_add, Multiset.count_bind, Multiset.count_replicate,
    (Fin.castSucc_ne_last i).symm, if_false, add_zero]
  change (∑ j : Fin d, if j.castSucc = i.castSucc then (v j).natAbs else 0) = _
  simp [Fin.castSucc_inj]

theorem card_l1_le {d R : ℕ} (A : Finset (Fin d → ℤ))
    (hA : ∀ v ∈ A, (∑ i, (v i).natAbs) ≤ R) :
    A.card ≤ 2 ^ d * (R + d).choose d := by
  classical
  let f : (↑A : Type) → (Fin d → Bool) × Sym (Fin (d + 1)) R :=
    fun v => (fun i => decide (v.val i < 0), ⟨absPack R v.val, absPack_card (hA v.val v.property)⟩)
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    funext i
    have hs := congrArg (fun z => z.1 i) huv
    have hc := congrArg (fun z => z.2.val.count i.castSucc) huv
    change decide (u.val i < 0) = decide (v.val i < 0) at hs
    change (absPack R u.val).count i.castSucc = (absPack R v.val).count i.castSucc at hc
    rw [absPack_count, absPack_count] at hc
    grind
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Sym.card_sym_eq_choose, Fintype.card_fin] at h
  have hd : d + 1 + R - 1 = R + d := by omega
  rw [hd, Nat.choose_symm_add] at h
  exact h

theorem choose_exp_bound {d n : ℕ} (hd : 0 < d) :
    (n.choose d : ℝ) ≤ (Real.exp 1 * (n : ℝ) / d) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 1 ≤ Real.sqrt (2 * Real.pi * d) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    have hp := Real.pi_gt_three
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hf : ((d : ℝ) / Real.exp 1) ^ d ≤ d.factorial := by
    have h := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ ((d : ℝ) / Real.exp 1) ^ d)
    rw [one_mul] at h
    exact h.trans (Stirling.le_factorial_stirling d)
  calc
    _ ≤ (n : ℝ) ^ d / d.factorial := Nat.choose_le_pow_div d n
    _ ≤ (n : ℝ) ^ d / (((d : ℝ) / Real.exp 1) ^ d) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = _ := by
      rw [← div_pow]
      grind

theorem card_l2_le {d : ℕ} (hd : 0 < d) {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hgrid : 1 ≤ p * Real.sqrt (δ / d)) (A : Finset (Fin d → ℤ))
    (hA : ∀ v ∈ A, ∑ i, ((v i : ℤ) : ℝ) ^ 2 ≤ δ * p ^ 2) :
    (A.card : ℝ) ≤ (4 * Real.exp 1 * p * Real.sqrt (δ / d)) ^ d := by
  let R := ⌊p * Real.sqrt ((d : ℝ) * δ)⌋₊
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 (v : Fin d → ℤ) (hv : v ∈ A) : (∑ i, (v i).natAbs) ≤ R := by
    have hsq : (∑ i : Fin d, ((v i).natAbs : ℝ)) ^ 2 ≤
        (d : ℝ) * ∑ i : Fin d, ((v i : ℤ) : ℝ) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun i => |((v i : ℤ) : ℝ)|) (fun _ => (1 : ℝ))
      simpa [Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm] using h
    have hl : (∑ i : Fin d, ((v i).natAbs : ℝ)) ≤ p * Real.sqrt ((d : ℝ) * δ) := by
      have hp2 : (p * Real.sqrt ((d : ℝ) * δ)) ^ 2 = (d : ℝ) * (δ * p ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hsq' := hsq.trans (mul_le_mul_of_nonneg_left (hA v hv) (by positivity : 0 ≤ (d : ℝ)))
      nlinarith only [hp2, hsq', show 0 ≤ ∑ i : Fin d, ((v i).natAbs : ℝ) by positivity,
        show 0 ≤ p * Real.sqrt ((d : ℝ) * δ) by positivity]
    apply (Nat.le_floor_iff (by positivity)).2
    simpa only [Nat.cast_sum] using hl
  have hc : (A.card : ℝ) ≤ (2 : ℝ)^d * ((R+d).choose d : ℝ) := by
    exact_mod_cast card_l1_le A h1
  have hmul : (d : ℝ) * δ = (d : ℝ)^2 * (δ / d) := by grind
  have hsqrt : Real.sqrt ((d : ℝ) * δ) = (d : ℝ) * Real.sqrt (δ / d) := by aesop
  have hR : (R : ℝ) + d ≤ 2 * (d : ℝ) * (p * Real.sqrt (δ / d)) := by
    have hr : (R : ℝ) ≤ p * Real.sqrt ((d : ℝ) * δ) := Nat.floor_le (by positivity)
    nlinarith
  calc
    _ ≤ (2 : ℝ)^d * ((R+d).choose d : ℝ) := hc
    _ ≤ (2 : ℝ)^d * (Real.exp 1 * ((R+d : ℕ) : ℝ) / d)^d :=
      mul_le_mul_of_nonneg_left (choose_exp_bound hd) (by positivity)
    _ = (2 * (Real.exp 1 * ((R+d : ℕ) : ℝ) / d))^d := by rw [mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hd').2
      have h := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 * Real.exp 1 by positivity)
      grind

end PrescribedProgressionExtraction


namespace PrescribedProgressionExtraction

open Finset

theorem exists_weight_shell {α : Type*} (S : Finset α) (weight : α → ℝ)
    {U w : ℝ} (hU : 0 ≤ U) (hw : 0 < w)
    (hweight : ∀ a ∈ S, 0 ≤ weight a ∧ weight a ≤ U) :
    ∃ B ⊆ S, ∃ lo : ℝ, (S.card : ℝ) ≤ (U / w + 1) * B.card ∧
      ∀ a ∈ B, lo ≤ weight a ∧ weight a < lo + w := by
  classical
  let level (a : α) := ⌊weight a / w⌋₊
  let bins := Finset.range (⌊U / w⌋₊ + 1)
  have hmaps (a : α) (ha : a ∈ S) : level a ∈ bins := by
    have hm := Nat.floor_mono (div_le_div_of_nonneg_right (hweight a ha).2 hw.le)
    grind
  let fiber (k : ℕ) := S.filter fun a => level a = k
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image bins (fun k => (fiber k).card)
    ⟨0, by simp [bins]⟩
  refine ⟨fiber k, Finset.filter_subset _ _, (k : ℝ) * w, ?_, ?_⟩
  · have hsum : S.card = ∑ j ∈ bins, (fiber j).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hcard : S.card ≤ bins.card * (fiber k).card := by
      rw [hsum]
      calc
        _ ≤ ∑ _j ∈ bins, (fiber k).card := Finset.sum_le_sum hk
        _ = _ := Finset.sum_const_nat (fun _ _ => rfl)
    have hbins : (bins.card : ℝ) ≤ U / w + 1 := by
      dsimp [bins]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      linarith only [Nat.floor_le (div_nonneg hU hw.le)]
    have hcast : (S.card : ℝ) ≤ (bins.card : ℝ) * (fiber k).card := by exact_mod_cast hcard
    exact hcast.trans (mul_le_mul_of_nonneg_right hbins (by positivity))
  · intro a ha
    obtain ⟨haS, hak⟩ := Finset.mem_filter.mp ha
    have h0 : 0 ≤ weight a / w := div_nonneg (hweight a haS).1 hw.le
    change ⌊weight a / w⌋₊ = k at hak
    have hlo := Nat.floor_le h0
    have hhi := Nat.lt_floor_add_one (weight a / w)
    rw [hak] at hlo hhi
    refine ⟨(le_div_iff₀ hw).mp hlo, ?_⟩
    have := (div_lt_iff₀ hw).mp hhi
    linarith

theorem exists_half_box {p d : ℕ} [NeZero p] :
    ∃ S : Finset (Fin d → ZMod p),
      (∀ a ∈ S, ∀ i, 2 * (a i).val < p) ∧
      ((p : ℝ) / 2)^d ≤ S.card := by
  classical
  let q := (p + 1) / 2
  have hp := NeZero.pos p
  have hq : q ≤ p := by dsimp [q]; omega
  have hval (a : Fin d → Fin q) (i : Fin d) :
      (((a i).val : ZMod p)).val = (a i).val :=
    ZMod.val_natCast_of_lt ((a i).isLt.trans_le hq)
  let e : (Fin d → Fin q) ↪ (Fin d → ZMod p) :=
    ⟨fun a i => (a i).val, by
      intro a b hab
      funext i
      apply Fin.ext
      have hi := congrArg (fun f : Fin d → ZMod p => (f i).val) hab
      change (((a i).val : ZMod p)).val = (((b i).val : ZMod p)).val at hi
      simpa only [hval] using hi⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · intro a ha i
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ha
    change 2 * (((v i).val : ZMod p)).val < p
    rw [hval]
    have hi := (v i).isLt
    dsimp [q] at hi
    omega
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
    have hpq : (p : ℝ) ≤ 2 * (q : ℝ) := by
      exact_mod_cast (show p ≤ 2 * q by dsimp [q]; omega)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

end PrescribedProgressionExtraction


namespace PrescribedProgressionExtraction

open Real

theorem extraction_parameters (L : ℝ) (hL : 1 ≤ L) :
    ∃ d : ℕ, 0 < d ∧ ∃ δ : ℝ, 0 < δ ∧ δ / d ≤ 1 / 4 ∧
      (4 * exp 1 * sqrt (δ / d)) ^ d = (2 : ℝ) ^ (-(L + 1)) ∧
      (1 / (128 * (exp 1)^2)) * (2 : ℝ) ^ (-2 * sqrt (2 * L)) ≤
        (δ / d) * (2 : ℝ) ^ (-(d : ℝ)) := by
  let R := sqrt (2 * L)
  let d := ⌈R⌉₊
  have hR : 0 < R := by positivity
  have hd : 0 < d := Nat.one_le_ceil_iff.mpr hR
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hRd : R ≤ (d : ℝ) := Nat.le_ceil R
  have hdR : (d : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR.le).le
  let q := (2 : ℝ) ^ (-(L + 1) / d)
  let J := 4 * exp 1
  let δ := (d : ℝ) * (q / J)^2
  have hJ : 0 < J := by positivity
  have hq : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    exact rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le)
  have hδd : δ / d = (q / J)^2 := by grind
  have hqe : 0 ≤ q / J := by positivity
  have hqJ : q / J ≤ 1 / 2 := by
    apply (div_le_iff₀ hJ).2
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    grind
  refine ⟨d, hd, δ, by dsimp [δ]; positivity, ?_, ?_, ?_⟩
  · nlinarith
  · change (J * sqrt (δ / d)) ^ d = _
    rw [hδd, Real.sqrt_sq hqe, mul_div_cancel₀ _ hJ.ne']
    change ((2 : ℝ) ^ (-(L + 1) / d)) ^ d = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_mul_cancel₀ _ hd'.ne']
  · have hsq : R^2 = 2 * L := Real.sq_sqrt (by positivity)
    have hlo : 2 * L / (d : ℝ) ≤ R := by
      apply (div_le_iff₀ hd').2
      nlinarith
    have htwo : 2 / (d : ℝ) ≤ 2 := by
      apply (div_le_iff₀ hd').2
      grind
    have hbudget : (d : ℝ) + 2 * (L+1) / d ≤ 2 * R + 3 := by grind
    have hbase : (2 : ℝ) ^ (-(2 * R + 3)) ≤
        (2 : ℝ) ^ (-((d : ℝ) + 2 * (L+1) / d)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hbudget])
    change (1 / (128 * (exp 1)^2)) * (2 : ℝ) ^ (-2 * R) ≤
      (δ / d) * (2 : ℝ) ^ (-(d : ℝ))
    rw [hδd, div_pow]
    conv_rhs => rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < J ^ (2 : ℕ))).2
    have hleft : 1 / (128 * (exp 1)^2) * (2 : ℝ) ^ (-2 * R) * J^2 =
        (2 : ℝ) ^ (-(2 * R + 3)) := by
      rw [show -(2 * R + 3) = (-2 * R) + (-3) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      dsimp [J]
      field_simp
      rw [show Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 by
        rw [← Real.exp_add]
        norm_num]
      ring
    have hright : q ^ (2 : ℕ) * (2 : ℝ) ^ (-(d : ℝ)) =
        (2 : ℝ) ^ (-((d : ℝ) + 2 * (L+1) / d)) := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rwa [hleft, hright]

end PrescribedProgressionExtraction

namespace PrescribedProgressionExtraction

open Finset Real

def progressionEdges (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun (u, v) => u < v ∧ ∃ w ∈ A, u + v = 2 * w

def edgeTerms (e : ℕ × ℕ) : Finset ℕ := {e.1, (e.1 + e.2) / 2, e.2}

lemma half_boxes_no_wrap {p d : ℕ} [NeZero p] (S : Finset (Fin d → ZMod p))
    {lo w : ℝ} (hhalf : ∀ a ∈ S, ∀ i, 2 * (a i).val < p)
    (hnorm : ∀ a ∈ S, lo ≤ ∑ i, ((a i).val : ℝ)^2 ∧
      ∑ i, ((a i).val : ℝ)^2 < lo + w) :
    ∃ U : Finset (Fin d → ZMod p),
      (∀ a b c, a ∈ S → b ∈ S → c ∈ S → (∀ i, a i + c i = 2*b i) →
        (fun i => c i - b i) ∈ U) ∧
      ∃ V : Finset (Fin d → ℤ), U.card ≤ V.card ∧
        ∀ v ∈ V, ∑ i, ((v i : ℤ) : ℝ)^2 ≤ w := by
  classical
  let V : Finset (Fin d → ℤ) :=
    (Fintype.piFinset (fun _ : Fin d => Icc (-(p : ℤ)) (p : ℤ))).filter
      (fun v => ∑ i, ((v i : ℤ) : ℝ)^2 ≤ w)
  let U := V.image (fun v i => (v i : ZMod p))
  refine ⟨U, ?_, V, Finset.card_image_le, fun v hv => (Finset.mem_filter.mp hv).2⟩
  intro a b c ha hb hc hmid
  let step : Fin d → ℤ := fun i => ((c i).val : ℤ) - ((b i).val : ℤ)
  apply Finset.mem_image.mpr
  refine ⟨step, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · grind
  · have hs := shell_step_squared a b c (hhalf a ha) (hhalf b hb) (hhalf c hc) hmid
      (hnorm a ha).2.le (hnorm b hb).1 (hnorm c hc).2.le
    simpa [step] using hs
  · aesop

lemma extract_from_shell {p d : ℕ} [Fact p.Prime] (A : Finset ℕ)
    (G : Finset (ℕ × ℕ)) (hG : G ⊆ progressionEdges A)
    (hA : ∀ a ∈ A, a < p) (S U : Finset (Fin d → ZMod p))
    (hshort : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → (∀ i, a i + c i = 2*b i) →
      (fun i => c i - b i) ∈ U)
    (hsmall : (G.card : ℝ) * U.card ≤ (A.card : ℝ) * (p : ℝ)^d / 2) :
    ∃ B ⊆ A, (∀ e ∈ G, ¬ edgeTerms e ⊆ B) ∧
      (A.card : ℝ) * S.card / (2 * (p : ℝ)^d) ≤ B.card := by
  classical
  let F := (Fin d → ZMod p) × (Fin d → ZMod p)
  let image (f : F) (x : ℕ) : Fin d → ZMod p := fun i => f.1 i * (x : ZMod p) + f.2 i
  let kept (f : F) := A.filter (fun x => image f x ∈ S)
  let q : ℝ := (p : ℝ)^d
  have hq : 0 < q := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hcount : Fintype.card (Fin d → ZMod p) = p^d := by simp
  have hF : (Fintype.card F : ℝ) = q^2 := by
    change (Fintype.card ((Fin d → ZMod p) × (Fin d → ZMod p)) : ℝ) = q^2
    rw [Fintype.card_prod, hcount, pow_two]
    grind
  have hkeep_single (x : ℕ) :
      ((univ : Finset F).filter (fun f => image f x ∈ S)).card = S.card * p^d := by
    simpa [image, hcount] using
      (card_affine_midpoint_step (ι := Fin d) (F := ZMod p) (x : ZMod p) 1 one_ne_zero S univ)
  have hkeep : ∑ f : F, (kept f).card = A.card * (S.card * p^d) := by
    change (∑ f : F, (A.filter (fun x => image f x ∈ S)).card) = _
    calc
      _ = ∑ x ∈ A, ((univ : Finset F).filter (fun f => image f x ∈ S)).card := by
        simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
          (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := (univ : Finset F)) (t := A) (r := fun f x => image f x ∈ S))
      _ = _ := Finset.sum_const_nat (fun x _ => hkeep_single x)
  have hedge (e : ℕ × ℕ) (he : e ∈ G) :
      ((univ : Finset F).filter (fun f => edgeTerms e ⊆ kept f)).card ≤ S.card * U.card := by
    obtain ⟨⟨hu, hv⟩, huv, ⟨b, hb, hmid⟩⟩ := Finset.mem_filter.mp (hG he) |>.imp Finset.mem_product.mp id
    have hb' : (e.1 + e.2) / 2 = b := by omega
    have hlb : b < e.2 := by omega
    have hvp := hA e.2 hv
    have hstep : e.2 - b < p := by omega
    have hne : ((e.2 - b : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hstep, ZMod.val_zero] at hval
      omega
    have hsubset : ((univ : Finset F).filter (fun f => edgeTerms e ⊆ kept f)) ⊆
        ((univ : Finset F).filter (fun f => image f b ∈ S ∧
          (fun i => f.1 i * ((e.2-b : ℕ) : ZMod p)) ∈ U)) := by
      intro f hf
      have hk := (Finset.mem_filter.mp hf).2
      have hu' : image f e.1 ∈ S := (Finset.mem_filter.mp (hk (by simp [edgeTerms]))).2
      have hb'' : image f b ∈ S := (Finset.mem_filter.mp (hk (by simp [edgeTerms, hb']))).2
      have hv' : image f e.2 ∈ S := (Finset.mem_filter.mp (hk (by simp [edgeTerms]))).2
      have hr : ∀ i, image f e.1 i + image f e.2 i = 2 * image f b i := by
        intro i
        have hm : (e.1 : ZMod p) + (e.2 : ZMod p) = 2 * (b : ZMod p) := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
            congrArg (fun n : ℕ => (n : ZMod p)) hmid
        grind
      have hvb := hshort _ _ _ hu' hb'' hv' hr
      have heq : (fun i => image f e.2 i - image f b i) =
          (fun i => f.1 i * ((e.2-b : ℕ) : ZMod p)) := by
        funext i
        dsimp [image]
        rw [Nat.cast_sub hlb.le]
        ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'', heq ▸ hvb⟩
    exact (Finset.card_le_card hsubset).trans_eq
      (card_affine_midpoint_step (ι := Fin d) (F := ZMod p) (b : ZMod p)
        ((e.2-b : ℕ) : ZMod p) hne S U)
  have hbad : ∑ f : F, (G.filter (fun e => edgeTerms e ⊆ kept f)).card ≤
      G.card * (S.card * U.card) := by
    have hsum :
        ∑ f : F, (G.filter (fun e => edgeTerms e ⊆ kept f)).card =
          ∑ e ∈ G, ((univ : Finset F).filter (fun f => edgeTerms e ⊆ kept f)).card := by
      simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, and_comm] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := (univ : Finset F)) (t := G) (r := fun f e => edgeTerms e ⊆ kept f))
    rw [hsum]
    exact (Finset.sum_le_sum hedge).trans_eq (Finset.sum_const_nat (fun _ _ => rfl))
  have hkeep' : ∑ f : F, ((kept f).card : ℝ) = (A.card : ℝ) * (S.card * q) := by
    dsimp [q]
    exact_mod_cast hkeep
  have hbad' : ∑ f : F, ((G.filter (fun e => edgeTerms e ⊆ kept f)).card : ℝ) ≤
      (G.card : ℝ) * (S.card * U.card) := by exact_mod_cast hbad
  have hbound : (G.card : ℝ) * (S.card * U.card) ≤
      (A.card : ℝ) * (S.card * q) / 2 := by
    dsimp [q] at *
    have h := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (S.card : ℝ) by positivity)
    linarith only [h]
  have hmass : ((A.card : ℝ) * S.card / (2*q)) * (univ : Finset F).card ≤
      ∑ f : F, (((kept f).card : ℝ) - (G.filter (fun e => edgeTerms e ⊆ kept f)).card) := by
    rw [Finset.card_univ, hF, Finset.sum_sub_distrib, hkeep']
    have hcalc : ((A.card : ℝ) * S.card / (2*q)) * q^2 = (A.card : ℝ) * (S.card * q) / 2 := by grind
    rw [hcalc]
    linarith only [hbad'.trans hbound]
  obtain ⟨f, _, B, hB, hfree, hsize⟩ :=
    exists_large_after_deletion (Finset.univ : Finset F) Finset.univ_nonempty kept G edgeTerms
      (fun e _ => ⟨e.1, by simp [edgeTerms]⟩) hmass
  exact ⟨B, hB.trans (Finset.filter_subset _ _), hfree, hsize⟩

end PrescribedProgressionExtraction

namespace PrescribedProgressionExtraction

open Finset Real

theorem finite_extraction (A : Finset ℕ) (hA : A.Nonempty)
    (G : Finset (ℕ × ℕ)) (hG : G ⊆ progressionEdges A) :
    ∃ B ⊆ A, (∀ e ∈ G, ¬ edgeTerms e ⊆ B) ∧
      (1 / (128 * (exp 1)^2)) * (A.card : ℝ) /
        (2 : ℝ) ^ (2 * sqrt (2 * logb 2 (max 2 ((G.card : ℝ) / A.card)))) ≤ B.card := by
  classical
  let M : ℝ := A.card
  let D := max 2 ((G.card : ℝ) / M)
  let L := logb 2 D
  have hM : 0 < M := Nat.cast_pos.mpr hA.card_pos
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  have h1L : (1 : ℝ) ≤ L := by
    exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hD).mpr
      (by simpa only [Real.rpow_one] using (le_max_left 2 ((G.card : ℝ) / M)))
  obtain ⟨d, hd, δ, hδ, hδsmall, hpowers, hgain⟩ := extraction_parameters L h1L
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let α := sqrt (δ / d)
  have hα : 0 < α := by positivity
  obtain ⟨p, hplarge, hprime⟩ :=
    Nat.exists_infinite_primes (max (A.sup id + 1) (⌈α⁻¹⌉₊ + 1))
  let _ : Fact p.Prime := ⟨hprime⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hall (a : ℕ) (ha : a ∈ A) : a < p := by aesop
  have hgrid : 1 ≤ (p : ℝ) * sqrt (δ / d) := by
    have hnat : ⌈α⁻¹⌉₊ ≤ p :=
      (Nat.le_succ _).trans ((le_max_right (A.sup id + 1) (⌈α⁻¹⌉₊ + 1)).trans hplarge)
    have hreal : α⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil α⁻¹).trans (by exact_mod_cast hnat)
    change 1 ≤ (p : ℝ) * α
    rw [← div_le_iff₀ hα, one_div]
    omega
  obtain ⟨Box, hhalf, hbox⟩ := exists_half_box (p := p) (d := d)
  let weight (a : Fin d → ZMod p) : ℝ := ∑ i, ((a i).val : ℝ)^2
  let W := δ * (p : ℝ)^2
  let H := (d : ℝ) * ((p : ℝ)/2)^2
  have hW : 0 < W := by positivity
  have hH : 0 ≤ H := by positivity
  have hweight (a : Fin d → ZMod p) (ha : a ∈ Box) : 0 ≤ weight a ∧ weight a ≤ H := by
    constructor
    · dsimp [weight]; positivity
    · have hsum : (∑ i : Fin d, ((a i).val : ℝ)^2) ≤
          ∑ _i : Fin d, ((p : ℝ)/2)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (by positivity)
        have hi : 2 * ((a i).val : ℝ) ≤ p := by exact_mod_cast (hhalf a ha i).le
        linarith
      simpa [weight, H, nsmul_eq_mul] using hsum
  obtain ⟨S, hSB, lo, hdensity, hnorm⟩ := exists_weight_shell Box weight hH hW hweight
  have hfactor : H/W + 1 ≤ (d : ℝ) / (2*δ) := by
    have hratio : H / W = (d : ℝ) / (4*δ) := by grind
    rw [hratio]
    have hs : 4*δ ≤ (d : ℝ) := by
      have h := (div_le_iff₀ hd').mp hδsmall
      grind
    apply (le_div_iff₀ (by positivity : 0 < 2*δ)).2
    have hr : ((d : ℝ) / (4*δ)+1) * (2*δ) = (d : ℝ)/2 + 2*δ := by grind
    grind
  have hdensity' : ((p : ℝ)/2)^d ≤ (d : ℝ) / (2*δ) * S.card :=
    (hbox.trans hdensity).trans (mul_le_mul_of_nonneg_right hfactor (by positivity))
  obtain ⟨U, hshort, V, hUV, hV⟩ :=
    half_boxes_no_wrap S (fun a ha => hhalf a (hSB ha)) hnorm
  have hU : (U.card : ℝ) ≤ (p : ℝ)^d * (2 : ℝ)^(-(L+1)) := by
    have hcast : (U.card : ℝ) ≤ V.card := by exact_mod_cast hUV
    refine hcast.trans ((card_l2_le hd hp hδ hgrid V hV).trans_eq ?_)
    rw [← hpowers, ← mul_pow]
    ring
  have hT : (G.card : ℝ) ≤ M * D := by
    have h := (div_le_iff₀ hM).mp (le_max_right 2 ((G.card : ℝ)/M))
    grind
  have hDexp : (2 : ℝ)^L = D := Real.rpow_logb (by norm_num) (by norm_num) hD
  have hDinv : D * (2 : ℝ)^(-(L+1)) = 1 / 2 := by
    rw [← hDexp, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsmall : (G.card : ℝ) * U.card ≤ M * (p : ℝ)^d / 2 := by
    calc
      _ ≤ (M*D) * ((p : ℝ)^d * (2 : ℝ)^(-(L+1))) :=
        mul_le_mul hT hU (by positivity) (by positivity)
      _ = M * (p : ℝ)^d * (D * (2 : ℝ)^(-(L+1))) := by ring
      _ = _ := by rw [hDinv]; ring
  obtain ⟨B, hB, havoid, hsize⟩ := extract_from_shell A G hG hall S U hshort hsmall
  refine ⟨B, hB, havoid, ?_⟩
  have hpow : ((p : ℝ)/2)^d = (p : ℝ)^d * (2 : ℝ)^(-(d : ℝ)) := by
    rw [div_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rfl
  have hS : (δ/d) * (2 : ℝ)^(-(d : ℝ)) ≤ (S.card : ℝ) / (2*(p : ℝ)^d) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [hpow] at hdensity'
    have h := mul_le_mul_of_nonneg_left hdensity' (show 0 ≤ 2*δ/d by positivity)
    have he : (2*δ/d) * ((d : ℝ)/(2*δ) * S.card) = S.card := by grind
    grind
  have hres := (mul_le_mul_of_nonneg_left (hgain.trans hS) hM.le).trans
    (show M * ((S.card : ℝ)/(2*(p : ℝ)^d)) ≤ B.card by simpa [mul_div_assoc, M] using hsize)
  change 1 / (128 * (exp 1)^2) * M / (2 : ℝ) ^ (2 * sqrt (2*L)) ≤ B.card
  rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    show -(2 * sqrt (2*L)) = -2 * sqrt (2*L) by ring]
  simpa only [mul_left_comm, mul_comm, mul_assoc] using hres

end PrescribedProgressionExtraction
namespace PrescribedProgressionExtraction

open Finset Real

theorem select_color (U : Finset ℕ) (hU : U.Nonempty) (c : ℕ → ℕ)
    (E : Finset (ℕ × ℕ)) (hEU : ∀ p ∈ E, p.1 ∈ U) {L : ℝ} (hL : 1 ≤ L)
    (hE : (E.card : ℝ) ≤ L ^ 2 * U.card) :
    ∃ z : ℕ,
      (U.card : ℝ) ≤ 2 * (U.image c).card * (U.filter fun x => c x = z).card ∧
      ((E.filter fun p => c p.1 = z).card : ℝ) ≤
        2 * L ^ 2 * (U.filter fun x => c x = z).card := by
  classical
  let Q := U.image c
  let m (z : ℕ) : ℝ := (U.filter fun x => c x = z).card
  let e (z : ℕ) : ℝ := (E.filter fun p => c p.1 = z).card
  have hQ : Q.Nonempty := hU.image _
  have hq : 0 < (Q.card : ℝ) := by positivity
  have hLp : 0 < L := by linarith
  have hL' : 0 < 2 * L ^ 2 := by positivity
  have hm : ∑ z ∈ Q, m z = U.card := by
    dsimp only [m, Q]
    exact_mod_cast (Finset.card_eq_sum_card_image c U).symm
  have he : ∑ z ∈ Q, e z = E.card := by
    dsimp only [e]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (f := fun p : ℕ × ℕ => c p.1) (s := E) (t := Q)
      (fun p hp => Finset.mem_image_of_mem _ (hEU p hp))).symm
  have hav : ∃ z ∈ Q, (U.card : ℝ) / (2 * Q.card) ≤ m z - e z / (2 * L ^ 2) := by
    by_contra! h
    have ht := Finset.sum_lt_sum_of_nonempty hQ h
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hm, he] at ht
    simp only [Finset.sum_const, nsmul_eq_mul] at ht
    have hcancel : (Q.card : ℝ) * (U.card / (2 * Q.card)) = U.card / 2 := by grind
    rw [hcancel] at ht
    have hhalf : (E.card : ℝ) / (2 * L ^ 2) ≤ U.card / 2 := by
      apply (div_le_iff₀ hL').2
      calc
        _ ≤ L ^ 2 * U.card := hE
        _ = _ := by ring
    grind
  obtain ⟨z, _, hz⟩ := hav
  have hu : 0 ≤ (U.card : ℝ) / (2 * Q.card) := by positivity
  have hez : 0 ≤ e z / (2 * L ^ 2) := by positivity
  refine ⟨z, ?_, ?_⟩
  · have hh : (U.card : ℝ) / (2 * Q.card) ≤ m z := by linarith
    have hh' := (div_le_iff₀ (by positivity : 0 < 2 * (Q.card : ℝ))).1 hh
    simpa only [mul_comm (m z), m, Q] using hh'
  · have hh : e z / (2 * L ^ 2) ≤ m z := by linarith
    simpa [e, m, mul_comm] using (div_le_iff₀ hL').1 hh

theorem extraction_loss {D L : ℝ} (hL : 1 ≤ L) (hD : 2 ≤ D)
    (hDL : D ≤ 2 * L ^ 2) :
    (128 * exp 1 ^ 2) * (2 : ℝ) ^ (2 * sqrt (2 * logb 2 D)) ≤ 2 ^ (21 : ℕ) * sqrt L := by
  have hLp : 0 < L := by linarith
  have hDp : 0 < D := by linarith
  let t := logb 2 L
  have hh : logb 2 D ≤ 1 + 2 * t := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hDp hDL
    simpa only [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hLp.ne'),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Real.logb_pow, Nat.cast_ofNat, t] using h
  have hs : 2 * sqrt (2 * logb 2 D) ≤ 10 + t / 2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * logb 2 D by
      exact mul_nonneg (by norm_num) (logb_nonneg (by norm_num) (by linarith)))
    have hpoly : 8 + 16 * t ≤ (10 + t / 2) ^ 2 := by
      nlinarith only [sq_nonneg (t - 12)]
    nlinarith
  have hp : (2 : ℝ) ^ (2 * sqrt (2 * logb 2 D)) ≤ 2 ^ (10 : ℕ) * sqrt L := by
    calc
      _ ≤ (2 : ℝ) ^ (10 + t / 2) := rpow_le_rpow_of_exponent_le (by norm_num) hs
      _ = _ := by
        rw [Real.rpow_add (by norm_num), show t / 2 = t * (1 / 2) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hLp,
          ← Real.sqrt_eq_rpow, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hc : 128 * exp 1 ^ 2 ≤ (2 : ℝ) ^ (11 : ℕ) := by
    have hz := Real.exp_pos 1
    have ht' := Real.exp_one_lt_three
    nlinarith
  calc
    _ ≤ ((2 : ℝ) ^ (11 : ℕ)) * (2 ^ (10 : ℕ) * sqrt L) :=
      mul_le_mul hc hp (by positivity) (by positivity)
    _ = _ := by ring

end PrescribedProgressionExtraction

open Finset Real PrescribedProgressionExtraction in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  intro A U N c F hUA hUne q budget T E hqBudget hE
  let b := budget / q ^ 2
  have hb : U.card ≤ b := (Nat.le_div_iff_mul_le (by positivity : 0 < q ^ 2)).2 (by
    simpa [mul_comm] using hqBudget)
  let L : ℝ := (b : ℝ) / U.card
  have hu : 0 < (U.card : ℝ) := by positivity
  have hL : 1 ≤ L := (le_div_iff₀ hu).2 (by simpa using (show (U.card : ℝ) ≤ b by exact_mod_cast hb))
  have hEc : (E.card : ℝ) ≤ L^2 * U.card := by
    calc
      _ ≤ (b : ℝ)^2 / U.card := (le_div_iff₀ hu).2 (by exact_mod_cast hE)
      _ = _ := by grind
  have hTmem (p : ℕ × ℕ) (hp : p ∈ T) :
      p.1 ∈ U ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ p.1 + p.2 ∈ U ∧ p.1 + 2 * p.2 ∈ U ∧ p ∈ F := by
    have h := Finset.mem_filter.mp hp
    have hp' := Finset.mem_product.mp h.1
    exact ⟨hp'.1, (Finset.mem_Icc.mp hp'.2).1, (Finset.mem_Icc.mp hp'.2).2, h.2⟩
  obtain ⟨z, hzsize, hzedge⟩ := select_color U hUne c E
    (fun p hp => (hTmem p (Finset.mem_filter.mp hp).1).1) hL hEc
  let W := U.filter fun x => c x = z
  let G₀ := E.filter fun p => c p.1 = z
  let G := G₀.image fun p => (p.1, p.1 + 2 * p.2)
  change (U.card : ℝ) ≤ 2 * q * W.card at hzsize
  change (G₀.card : ℝ) ≤ 2 * L^2 * W.card at hzedge
  have hw0 : 0 < W.card := by
    by_contra! hn
    have hz : W.card = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at hzsize
    grind
  have hw : 0 < (W.card : ℝ) := by exact_mod_cast hw0
  have hG : G ⊆ progressionEdges W := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpE, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpT, hmid, hlast⟩ := Finset.mem_filter.mp hpE
    obtain ⟨h0, hd, _, h1, h2, _⟩ := hTmem p hpT
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega,
      p.1 + p.2, ?_, by omega⟩
    · grind
    · grind
    · grind
  obtain ⟨V, hVW, hfree, hsize⟩ := finite_extraction W (Finset.card_pos.mp hw0) G hG
  have hC : 0 < 128 * exp 1 ^ 2 * (2 : ℝ) ^
      (2 * sqrt (2 * logb 2 (max 2 ((G.card : ℝ) / W.card)))) := by positivity
  have hsize' : (W.card : ℝ) ≤
      128 * exp 1 ^ 2 * (2 : ℝ) ^
        (2 * sqrt (2 * logb 2 (max 2 ((G.card : ℝ) / W.card)))) * V.card := by
    rw [one_div, inv_mul_eq_div, div_div] at hsize
    simpa [mul_comm] using (div_le_iff₀ hC).1 hsize
  have hV0 : 0 < (V.card : ℝ) := by nlinarith
  have hV : V.Nonempty := Finset.card_pos.mp (by exact_mod_cast hV0)
  have hD : max 2 ((G.card : ℝ) / W.card) ≤ 2 * L^2 := by
    apply max_le
    · nlinarith only [hL, sq_nonneg (L - 1)]
    · apply (div_le_iff₀ hw).2
      exact (show (G.card : ℝ) ≤ G₀.card by exact_mod_cast Finset.card_image_le).trans hzedge
  have hWt := hsize'.trans (mul_le_mul_of_nonneg_right
    (extraction_loss hL (le_max_left _ _) hD) hV0.le)
  have hqWt := hzsize.trans (mul_le_mul_of_nonneg_left hWt (by positivity : 0 ≤ 2 * (q : ℝ)))
  have hsquare : (U.card : ℝ)^2 ≤ (2 : ℝ) ^ (44 : ℕ) * (q : ℝ)^2 * L * (V.card : ℝ)^2 := by
    have h := pow_le_pow_left₀ hu.le hqWt 2
    calc
      _ ≤ (2 * (q : ℝ) * ((2 : ℝ)^ (21 : ℕ) * sqrt L * V.card)) ^ 2 := h
      _ = _ := by grind
  have hbudget : b * q^2 * A.card^3 ≤ N * U.card^3 :=
    (Nat.mul_le_mul_right _ (Nat.div_mul_le_self budget (q^2))).trans (Nat.div_mul_le_self _ _)
  have hbudget' : (A.card : ℝ)^3 * (q : ℝ)^2 * L ≤ (N : ℝ) * (U.card : ℝ)^2 := by
    have hcast : (b : ℝ) * (q : ℝ)^2 * (A.card : ℝ)^3 ≤ (N : ℝ) * (U.card : ℝ)^3 := by
      exact_mod_cast hbudget
    dsimp [L]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hu).2
    calc
      _ = (b : ℝ) * (q : ℝ)^2 * (A.card : ℝ)^3 := by ring
      _ ≤ (N : ℝ) * (U.card : ℝ)^3 := hcast
      _ = _ := by ring
  have hscale : (A.card : ℝ)^3 ≤ (2 : ℝ)^ (44 : ℕ) * N * (V.card : ℝ)^2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q : ℝ)^2 * L)).mp
    calc
      _ = (A.card : ℝ)^3 * (q : ℝ)^2 * L := by ring
      _ ≤ N * (U.card : ℝ)^2 := hbudget'
      _ ≤ N * ((2 : ℝ)^ (44 : ℕ) * (q : ℝ)^2 * L * (V.card : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ = _ := by ring
  have hscale' : A.card^3 ≤ 2^44 * N * V.card^2 := by exact_mod_cast hscale
  refine ⟨V, hVW.trans (Finset.filter_subset _ _), hV, ?_, ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.2
    intro p hp
    obtain ⟨hp', hp1, hp2, hpF⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp0, hd⟩ := Finset.mem_product.mp hp'
    have hW0 := Finset.mem_filter.mp (hVW hp0)
    have hW1 := Finset.mem_filter.mp (hVW hp1)
    have hW2 := Finset.mem_filter.mp (hVW hp2)
    have hpT : p ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hW0.1, hd⟩, hW1.1, hW2.1, hpF⟩
    have hpE : p ∈ E := Finset.mem_filter.mpr ⟨hpT, hW0.2.trans hW1.2.symm, hW0.2.trans hW2.2.symm⟩
    apply hfree (p.1, p.1 + 2 * p.2) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpE, hW0.2⟩))
    have hmid : (p.1 + (p.1 + 2 * p.2)) / 2 = p.1 + p.2 := by omega
    intro x hx
    simp only [edgeTerms, hmid, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2
  · grind
