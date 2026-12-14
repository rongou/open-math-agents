import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1
import Mathlib.NumberTheory.Bertrand

/-! Embed the union into a prime cyclic group and lift its progressions.
Rectification adapted from lower.R11.H2.R1.H2 by @futurum-dev. -/
namespace OMA142Rect

lemma rect_seq (x : ℕ → ℕ) (k N M D : ℕ) (_hk : 2 ≤ k) (hM : 2 * N ≤ M) (hD : 0 < D) (hDM : D < M)
    (hx : ∀ i < k, 1 ≤ x i ∧ x i ≤ N)
    (hstep : ∀ i, i + 1 < k → x (i + 1) = x i + D ∨ x (i + 1) + M = x i + D) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, ∃ j < k, b + i * e = x j := by
  rcases Nat.lt_or_ge D N with hdN | hdN
  · refine ⟨x 0, D, hD, ?_⟩
    have key : ∀ i, i < k → x i = x 0 + i * D := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h0 := ih (by omega)
        have h1 := hx i (by omega)
        have h2 := hx (i + 1) hi
        rw [Nat.succ_mul]
        rcases hstep i hi with e | e
        · omega
        · exfalso; omega
    intro i hi
    exact ⟨i, hi, (key i hi).symm⟩
  · refine ⟨x (k - 1), M - D, by omega, ?_⟩
    have key : ∀ j, j < k → x (k - 1 - j) = x (k - 1) + j * (M - D) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h0 := ih (by omega)
        have h1 := hx (k - 1 - (j + 1)) (by omega)
        have h2 := hx (k - 1 - j) (by omega)
        have e := hstep (k - 1 - (j + 1)) (by omega)
        have e3 : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
        rw [e3] at e
        rw [Nat.succ_mul]
        rcases e with e | e
        · exfalso; omega
        · omega
    intro i hi
    exact ⟨k - 1 - i, by omega, (key i hi).symm⟩

end OMA142Rect

private lemma lift_seq : ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + i * d ∈ S.image (fun x : ℕ => (x : ZMod p))) →
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S := by
  intro k N p hk hpN S hS hex
  classical
  have : NeZero p := ⟨by omega⟩
  obtain ⟨a, d, hd, hmem⟩ := hex
  let x : ℕ → ℕ := fun i => if hi : i < k then (Finset.mem_image.mp (hmem i hi)).choose else 0
  have hx_spec (i : ℕ) (hi : i < k) : x i ∈ S ∧ (x i : ZMod p) = a + (i : ZMod p) * d := by
    simpa only [x, dif_pos hi] using (Finset.mem_image.mp (hmem i hi)).choose_spec
  have hx : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hx_spec i hi).1)
  have hD : 0 < d.val := (ZMod.val_pos).2 hd
  have hDp : d.val < p := ZMod.val_lt d
  have hstep : ∀ i, i + 1 < k → x (i + 1) = x i + d.val ∨ x (i + 1) + p = x i + d.val := by
    intro i hi
    have h0 := (hx_spec i (by omega)).2
    have h1 := (hx_spec (i + 1) hi).2
    have hc : ((x (i + 1) : ℕ) : ZMod p) = ((x i + d.val : ℕ) : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, h1, h0]
      push_cast
      ring
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hc
    have b1 := hx (i + 1) hi
    have b0 := hx i (by omega)
    rw [Nat.mod_eq_of_lt (by omega : x (i + 1) < p)] at hm
    rcases Nat.lt_or_ge (x i + d.val) p with h2 | h2
    · left; rw [hm]; exact Nat.mod_eq_of_lt h2
    · right
      rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hm
      omega
  obtain ⟨b, e, he, hbe⟩ := OMA142Rect.rect_seq x k N p d.val (by omega) (by omega) hD hDp hx hstep
  refine ⟨b, e, he, fun i hi => ?_⟩
  obtain ⟨j, hj, hje⟩ := hbe i hi
  rw [hje]; exact (hx_spec j hj).1

open Real Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1.H2 := by
  classical
  intro e he k Q hk
  have hlim := (tendsto_rpow_atTop (by linarith : 0 < e / 2)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually_ge_atTop 16, eventually_ge_atTop (max Q 2)] with N hg hN
  change 16 ≤ log (N : ℝ) ^ (e / 2) at hg
  intro F hsub htrip hdisj hcard
  let S := F.biUnion id
  obtain ⟨p, hp, hshort, hbound⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  let B := S.image (fun x : ℕ => (x : ZMod p))
  have hsize : B.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hsub hx)).2
    have hyN := (Finset.mem_Icc.mp (hsub hy)).2
    simpa only [ZMod.val_natCast_of_lt (show x < p by omega),
      ZMod.val_natCast_of_lt (show y < p by omega)] using congrArg ZMod.val hxy
  have hFS : F.card ≤ S.card := by
    change F.card ≤ (F.biUnion (fun t => t)).card
    rw [Finset.card_biUnion hdisj]
    calc
      F.card = ∑ _t ∈ F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun t ht => by
        obtain ⟨a,d,htc,_⟩ := htrip t ht
        change (t : Set ℕ).encard = 3 at htc
        rw [Set.encard_coe_eq_coe_finsetCard] at htc
        change (t.card : ℕ∞) = (3 : ℕ∞) at htc
        have : t.card = 3 := by exact_mod_cast htc
        simp [this]
  refine ⟨p, by omega, hp, B, ?_, ?_⟩
  · have hNr : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hlog := Real.log_pos hNr
    have hmono := Real.rpow_le_rpow hlog.le
      (Real.log_le_log (by positivity : 0 < (N : ℝ)) (show (N : ℝ) ≤ (p : ℝ) by exact_mod_cast (by omega : N ≤ p)))
      (by linarith : 0 ≤ 1 + e)
    have hpR : (p : ℝ) ≤ 4 * N := by exact_mod_cast (by omega : p ≤ 4 * N)
    rw [hsize]
    apply lt_of_lt_of_le _ (Nat.cast_le.mpr hFS)
    apply (div_lt_iff₀ (lt_of_lt_of_le (Real.rpow_pos_of_pos hlog _) hmono)).2
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hmono (by positivity))
    rw [show 1 + e = (1 + e / 2) + e / 2 by ring, Real.rpow_add hlog]
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hlog _)] at hcard
    have hh := mul_le_mul_of_nonneg_left hg
      (mul_nonneg (Nat.cast_nonneg F.card) (Real.rpow_nonneg hlog.le (1 + e / 2)))
    nlinarith
  · intro a d hd hm
    obtain ⟨b, v, hv, hall⟩ := lift_seq k N p (by omega) hshort S hsub ⟨a,d,hd,hm⟩
    let P := (Finset.range k).image (fun i => b + i * v)
    refine ⟨(P : Set ℕ), ?_, b, v, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hall i (Finset.mem_range.mp hi)
    · have hinj : Function.Injective (fun i : ℕ => b + i * v) := by
        intro i j hij
        exact Nat.eq_of_mul_eq_mul_right hv (Nat.add_left_cancel hij)
      simp [P, Finset.card_image_of_injective _ hinj]
    · ext x
      simp [P, smul_eq_mul]
