import OMAReductions.R_oeis_a244331_R1

-- Step oeis-a244331.R1.H3: hypothesis H3 of reduction oeis-a244331.R1 = conjunct 3 of the root statement OMA.S_oeis_a244331.main.
-- The body below is the ACCEPTED root proof proofs/oeis-a244331.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a244331); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
/- References:
John K. Sikora, OEIS A244331, 2014, https://oeis.org/A244331
John K. Sikora, Analysis of the High Water Mark Convergents of Champernowne's Constant in Various Bases, 2014, https://arxiv.org/abs/1408.0261
-/

-- Problem: A244331: Number of binary digits in the high-water marks of the terms of the continued fraction of the base-2 Champernowne constant.
-- Upstream: formal-conjectures statements/oeis-a244331.lean:0 (declaration OMA.S_oeis_a244331.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)

namespace OMA.A244331Proof

open OMA.S_oeis_a244331

theorem sum_b_closed (n : ℕ) (hn : 3 ≤ n) :
    ((∑ k ∈ Finset.range n, b k : ℕ) : ℤ) = 2 ^ n - 2 * n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have hpow : 2 ≤ 2 ^ n := by
        calc
          2 = 2 ^ (1 : ℕ) := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Finset.sum_range_succ, Nat.cast_add, ih h, b, if_neg h0, if_neg h1,
        Nat.cast_sub hpow, Nat.cast_pow, pow_succ, Nat.cast_succ]
      push_cast
      ring
    · have : n = 2 := by omega
      subst n
      norm_num [Finset.sum_range_succ, b]

theorem ncd_closed (n : ℕ) :
    NCD n = ((n : ℤ) - 1) * 2 ^ n + 1 - n := by
  induction n with
  | zero => norm_num [NCD]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : n + 1 ∉ Finset.Icc 1 n := by
      simp [Finset.mem_Icc]
    unfold NCD at *
    rw [hIcc, Finset.sum_insert hmem, Nat.add_sub_cancel, pow_succ, Nat.cast_succ]
    linarith only [ih]

theorem ncd_difference (n : ℕ) (hn : 1 ≤ n) :
    NCD n - 2 * NCD (n - 1) - 3 * n + 4 = (2 : ℤ) ^ n - 2 * n + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, ncd_closed, ncd_closed, Nat.cast_succ, pow_succ]
  ring

private noncomputable def term (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) / 2 ^ L (j + 1)

private noncomputable def invRadix (j : ℕ) : ℝ := 1 / 2 ^ L j

private theorem L_succ_aux (j : ℕ) : L (j + 1) = L j + (Nat.digits 2 (j + 1)).length := by
  have hIcc : Finset.Icc 1 (j + 1) = insert (j+1) (Finset.Icc 1 j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold L
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]

private theorem term_nonneg (j : ℕ) : 0 ≤ term j := by unfold term; positivity

private theorem term_le (j : ℕ) : term j ≤ invRadix j - invRadix (j + 1) := by
  have hd : (j + 1 : ℕ) < 2 ^ (Nat.digits 2 (j + 1)).length :=
    Nat.lt_base_pow_length_digits (by decide)
  have hd' : ((j + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.digits 2 (j + 1)).length := by
    exact_mod_cast hd
  calc
    term j ≤ ((2 : ℝ) ^ (Nat.digits 2 (j + 1)).length - 1) / 2 ^ L (j + 1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = invRadix j - invRadix (j + 1) := by
      unfold invRadix
      rw [L_succ_aux, pow_add]
      field_simp

private theorem shifted_range_le (m n : ℕ) :
    ∑ j ∈ Finset.range n, term (j + m) ≤ invRadix m := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, (invRadix (j + m) - invRadix (j + 1 + m)) :=
      Finset.sum_le_sum fun j _ => by simpa [Nat.add_right_comm] using term_le (j + m)
    _ = invRadix m - invRadix (n + m) := by
      simpa only [Nat.zero_add] using Finset.sum_range_sub' (fun j => invRadix (j + m)) n
    _ ≤ _ := by have : 0 ≤ invRadix (n + m) := by unfold invRadix; positivity
                linarith

private theorem term_summable : Summable term := by
  apply summable_of_sum_range_le term_nonneg (c := invRadix 0)
  intro n
  simpa using shifted_range_le 0 n

private theorem tail_le (m : ℕ) : (∑' j, term (j + m)) ≤ invRadix m := by
  apply ((summable_nat_add_iff m).mpr term_summable).tsum_le_of_sum_le
  intro s
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
  exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun j _ _ => term_nonneg (j + m))).trans
    (shifted_range_le m n)

theorem C_bounds_initial : (220 : ℝ) / 256 ≤ C ∧ C ≤ (221 : ℝ) / 256 := by
  have h1 : L 1 = 1 := by decide
  have h2 : L 2 = 3 := by decide
  have h3 : L 3 = 5 := by decide
  have h4 : L 4 = 8 := by decide
  have hs : (∑ j ∈ Finset.range 4, term j) = (220 : ℝ) / 256 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [term, h1, h2, h3, h4]
  change (220 : ℝ) / 256 ≤ ∑' j, term j ∧ (∑' j, term j) ≤ 221 / 256
  constructor
  · rw [← hs]
    exact term_summable.sum_le_tsum _ (fun _ _ => term_nonneg _) 
  · rw [← term_summable.sum_add_tsum_nat_add 4, hs]
    have h := tail_le 4
    norm_num [invRadix, h4] at h
    linarith

private theorem initial_terms : t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 6 := by
  obtain ⟨hcl, hcu⟩ := C_bounds_initial
  have hc0 : 0 < C := by linarith
  have hc1 : C < 1 := by linarith
  have hf : Int.fract C = C := Int.fract_eq_self.mpr ⟨hc0.le, hc1⟩
  have hCfloor : ⌊C⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro hc0.le hc1)
  have h6 : 6 / 7 < C := by linarith
  have h7 : C < 7 / 8 := by linarith
  have hlo : (8 : ℝ) / 7 < C⁻¹ := by
    rw [← one_div, lt_div_iff₀ hc0]
    linarith
  have hup : C⁻¹ < (7 : ℝ) / 6 := by
    rw [← one_div, div_lt_iff₀ hc0]
    linarith
  have hi : ⌊C⁻¹⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have hfi : Int.fract (C⁻¹) = C⁻¹ - 1 := by simp [Int.fract, hi]
  have hp : 0 < C⁻¹ - 1 := by linarith
  have hvlo : (6 : ℝ) < (C⁻¹ - 1)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hp]
    linarith
  have hvup : (C⁻¹ - 1)⁻¹ < (7 : ℝ) := by
    rw [← one_div, div_lt_iff₀ hp]
    linarith
  have hv : ⌊(C⁻¹ - 1)⁻¹⌋ = 6 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have hfs : (GenContFract.of C).s.get? 0 = some ⟨1, (1 : ℝ)⟩ := by
    change (GenContFract.of C).s.head = _
    rw [GenContFract.of_s_head (by simpa [hf] using hc0.ne'), hf, hi]
    norm_num
  have hss : (GenContFract.of C).s.get? 1 = some ⟨1, (6 : ℝ)⟩ := by
    rw [GenContFract.of_s_succ C 0, hf]
    change (GenContFract.of C⁻¹).s.head = _
    rw [GenContFract.of_s_head (by simpa [hfi] using hp.ne'), hfi, hv]
    norm_num
  constructor
  · change ⌊(↑⌊C⌋ : ℝ)⌋₊ = 0
    norm_num [hCfloor]
  · simp [t, GenContFract.partDens, Stream'.Seq.map_get?, hfs, hss]

theorem initial_records : a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 := by
  classical
  obtain ⟨h0, h1, h2⟩ := initial_terms
  have r0 : IsRecord 0 := by intro j hj; omega
  have r1 : IsRecord 1 := by
    intro j hj
    have : j = 0 := by omega
    simp [this, h0, h1]
  have r2 : IsRecord 2 := by
    intro j hj
    interval_cases j <;> norm_num [h0, h1, h2]
  have c0 : Nat.count IsRecord 0 = 0 := by simp
  have c1 : Nat.count IsRecord 1 = 1 := by rw [show (1 : ℕ) = 0+1 by rfl, Nat.count_succ]; simp [r0]
  have c2 : Nat.count IsRecord 2 = 2 := by rw [show (2 : ℕ) = 1+1 by rfl, Nat.count_succ]; simp [r1, c1]
  have n0 := Nat.nth_count r0
  have n1 := Nat.nth_count r1
  have n2 := Nat.nth_count r2
  rw [c0] at n0
  rw [c1] at n1
  rw [c2] at n2
  unfold a
  change (Nat.digits 2 (t (Nat.nth IsRecord 0))).length = 0 ∧
    (Nat.digits 2 (t (Nat.nth IsRecord 1))).length = 1 ∧
    (Nat.digits 2 (t (Nat.nth IsRecord 2))).length = 3
  rw [n0, n1, n2, h0, h1, h2]
  decide

theorem exact_claim_iff :
    (type_of% @OMA.S_oeis_a244331.main) ↔
      (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 2 ^ n - 2 * n + 1) := by
  constructor
  · exact fun h => h.2.1
  · intro h
    refine ⟨?_, h, ?_⟩
    · intro n hn
      by_cases h4 : 4 ≤ n
      · exact_mod_cast (h n h4).trans (sum_b_closed n (by omega)).symm
      · obtain ⟨h1, h2, h3⟩ := initial_records
        interval_cases n <;> norm_num [h1, h2, h3, Finset.sum_range_succ, b]
    · intro n hn
      rw [ncd_difference n (by omega)]
      exact h n hn

private def radix (w : ℕ) : ℕ := 2 ^ w

private lemma radix_pos (w : ℕ) : 0 < radix w := by unfold radix; positivity

private lemma radix_succ (w : ℕ) : radix (w + 1) = 2 * radix w := by
  simp [radix, pow_succ, mul_comm]

private lemma radix_mono {u v : ℕ} (h : u ≤ v) : radix u ≤ radix v :=
  Nat.pow_le_pow_right (by decide) h

private lemma binary_length {n w : ℕ} (hl : radix w ≤ n) (hu : n < radix (w + 1)) :
    (Nat.digits 2 n).length = w + 1 := by
  have hn : n ≠ 0 := by have := radix_pos w; omega
  rw [Nat.digits_len _ _ (by decide) hn, Nat.log_eq_of_pow_le_of_lt_pow hl hu]

private lemma L_radix (w : ℕ) (hw : 1 ≤ w) :
    L (radix w - 1) = (w - 1) * radix w + 1 := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases h : 1 ≤ w
    · have hp := radix_pos w
      have hs := radix_pos (w + 1)
      have hUnion : Finset.Icc 1 (radix (w+1) - 1) =
          Finset.Icc 1 (radix w-1) ∪ Finset.Icc (radix w) (radix (w+1)-1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_Icc]
        rw [radix_succ]
        omega
      have hd : Disjoint (Finset.Icc 1 (radix w-1)) (Finset.Icc (radix w) (radix (w+1)-1)) := by
        rw [Finset.disjoint_left]
        intro j hj hk
        simp only [Finset.mem_Icc] at hj hk
        omega
      have hc : (Finset.Icc (radix w) (radix (w+1)-1)).card = radix w := by
        rw [Nat.card_Icc, radix_succ]
        omega
      calc
        L (radix (w+1)-1) = L (radix w-1) +
            ∑ j ∈ Finset.Icc (radix w) (radix (w+1)-1), (Nat.digits 2 j).length := by
          conv_lhs => rw [L, hUnion, Finset.sum_union hd]
          rfl
        _ = (w-1) * radix w + 1 + radix w * (w+1) := by
          rw [ih h]
          have hconst : (∑ j ∈ Finset.Icc (radix w) (radix (w+1)-1), (Nat.digits 2 j).length) =
              ∑ _j ∈ Finset.Icc (radix w) (radix (w+1)-1), (w+1) := by
            apply Finset.sum_congr rfl
            intro j hj
            simp only [Finset.mem_Icc] at hj
            exact binary_length hj.1 (by omega)
          simp [hconst, Finset.sum_const, hc, nsmul_eq_mul]
        _ = (w+1-1) * radix (w+1) + 1 := by
          rw [Nat.add_sub_cancel, radix_succ]
          have he : w-1+1=w := by omega
          calc
            (w-1)*radix w+1+radix w*(w+1) = ((w-1+1)+w)*radix w+1 := by ring
            _ = w * (2 * radix w) + 1 := by rw [he]; ring
    · have : w = 0 := by omega
      subst w
      decide

private noncomputable def prefixSum (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, term j

private lemma C_between (k : ℕ) : prefixSum k ≤ C ∧ C ≤ prefixSum k + invRadix k := by
  change prefixSum k ≤ ∑' j, term j ∧ (∑' j, term j) ≤ prefixSum k + invRadix k
  rw [← term_summable.sum_add_tsum_nat_add k]
  change prefixSum k ≤ prefixSum k + (∑' j, term (j+k)) ∧
    prefixSum k + (∑' j, term (j+k)) ≤ prefixSum k + invRadix k
  exact ⟨le_add_of_nonneg_right (tsum_nonneg fun _ => term_nonneg _),
    add_le_add_right (tail_le k) _⟩

private noncomputable def extrapolate (B x : ℝ) : ℝ := x / (B - 1) + 1 / (B - 1)^2

private lemma extrapolate_step (B x : ℝ) (hB : 1 < B) :
    extrapolate B x = (x + extrapolate B (x + 1)) / B := by
  unfold extrapolate
  have hB' : 0 < B - 1 := by linarith
  have hb : 0 < B := by linarith
  field_simp <;> ring

private noncomputable def R (w : ℕ) : ℝ :=
  prefixSum (radix (w-1)-1) + invRadix (radix (w-1)-1) *
    extrapolate (radix w) (radix (w-1))

private lemma prefix_extrapolate_step (w k : ℕ) (hw : 1 ≤ w)
    (hd : (Nat.digits 2 (k+1)).length = w) :
    prefixSum k + invRadix k * extrapolate (radix w) (↑k + 1) =
      prefixSum (k+1) + invRadix (k+1) * extrapolate (radix w) (↑k + 2) := by
  have hB : (1 : ℝ) < (radix w : ℝ) := by
    have hf := radix_mono hw
    norm_num [radix] at hf
    exact_mod_cast (show 1 < 2 ^ w by omega)
  have he : L (k+1) = L k + w := by rw [L_succ_aux, hd]
  rw [extrapolate_step _ _ hB]
  unfold prefixSum invRadix term
  rw [Finset.sum_range_succ, he, pow_add]
  push_cast
  have hcast : (↑(radix w) : ℝ) = 2 ^ w := by simp [radix]
  rw [hcast, show (k : ℝ) + 1 + 1 = k + 2 by ring]
  field_simp
  ring

private lemma R_at_end (w : ℕ) (hw : 1 ≤ w) :
    R w = prefixSum (radix w-1) + invRadix (radix w-1) * extrapolate (radix w) (radix w) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  let F (k : ℕ) := prefixSum k + invRadix k * extrapolate (radix (u+1)) (↑k+1)
  have hD : (1 : ℕ) ≤ radix u := radix_pos u
  have hD' : (1 : ℕ) ≤ radix (u+1) := radix_pos (u+1)
  have hF : ∀ j : ℕ, radix u - 1 + j ≤ radix (u+1) - 1 →
      F (radix u - 1 + j) = F (radix u - 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      let k := radix u - 1 + j
      have hd : (Nat.digits 2 (k+1)).length = u+1 := by
        apply binary_length
        · dsimp [k]; omega
        · dsimp [k] at *
          omega
      change F (k+1) = _
      have hstep : F k = F (k+1) := by
        change prefixSum k + invRadix k * extrapolate (radix (u+1)) ((k:ℝ)+1) =
          prefixSum (k+1) + invRadix (k+1) * extrapolate (radix (u+1)) (((k+1:ℕ):ℝ)+1)
        have hcast : ((k+1:ℕ):ℝ) = (k:ℝ)+1 := Nat.cast_succ k
        rw [hcast, show (k:ℝ)+1+1=(k:ℝ)+2 by ring]
        exact prefix_extrapolate_step (u+1) k (by omega) hd
      rw [← hstep]
      exact ih (by omega)
  have hh : radix u - 1 + radix u = radix (u+1) - 1 := by rw [radix_succ]; omega
  have h := hF (radix u) (by omega)
  rw [hh] at h
  have ha : ((radix u-1 : ℕ) : ℝ) + 1 = radix u := by exact_mod_cast Nat.sub_add_cancel hD
  have hb : ((radix (u+1)-1 : ℕ) : ℝ) + 1 = radix (u+1) := by exact_mod_cast Nat.sub_add_cancel hD'
  simpa [F, R, ha, hb] using h.symm

private lemma R_diff (w : ℕ) (hw : 1 ≤ w) :
    R w - R (w+1) = invRadix (radix w-1) *
      (extrapolate (radix w) (radix w) - extrapolate (2 * (radix w : ℝ)) (radix w)) := by
  rw [R_at_end w hw, R, Nat.add_sub_cancel, radix_succ, Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  ring

private def prefixInteger : ℕ → ℕ
  | 0 => 0
  | k+1 => prefixInteger k * 2 ^ (Nat.digits 2 (k+1)).length + (k+1)

private lemma prefix_eq (k : ℕ) :
    prefixSum k = (prefixInteger k : ℝ) * invRadix k := by
  induction k with
  | zero => simp [prefixSum, prefixInteger, invRadix]
  | succ k ih =>
    unfold prefixSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    simp only [term, invRadix, L_succ_aux, pow_add, prefixInteger, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    field_simp <;> ring

private lemma radix_large (w : ℕ) (hw : 4 ≤ w) : 3*w+2 ≤ radix w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4 + (k + 1) = (4 + k) + 1 by omega, radix_succ]
    omega

private lemma radix_margin (w : ℕ) (hw : 8 ≤ w) : 10*w+10 ≤ radix (w-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 8 + (k+1) - 1 = (8+k-1) + 1 by omega, radix_succ]
    omega

private lemma L_two_radices (w : ℕ) (hw : 2 ≤ w) :
    L (radix w-1) + 1 = 2 * L (radix (w-1)-1) + radix w := by
  have hw' : 1 ≤ w-1 := by omega
  have hr : radix w = 2 * radix (w-1) := by
    conv_lhs => rw [show w = (w-1)+1 by omega, radix_succ]
  rw [L_radix w (by omega), L_radix (w-1) hw', hr]
  have he : w - 1 = (w - 1 - 1) + 1 := by omega
  calc
    (w-1)*(2*radix (w-1))+1+1 =
        ((w-1-1)+1)*(2*radix (w-1))+1+1 := by rw [← he]
    _ = 2*((w-1-1)*radix (w-1)+1)+2*radix (w-1) := by ring

private lemma L_radix_diff (w : ℕ) (hw : 1 ≤ w) :
    L (radix (w+1)-1) = L (radix w-1) + (w+1) * radix w := by
  rw [L_radix _ (by omega), L_radix _ hw, radix_succ, Nat.add_sub_cancel]
  have he : w = w-1+1 := by omega
  calc
    w * (2*radix w) + 1 = (w-1+1)*(2*radix w)+1 := by rw [← he]
    _ = (w-1)*radix w+1 + ((w-1+1)+1)*radix w := by ring
    _ = (w-1)*radix w+1 + (w+1)*radix w := by rw [← he]

private lemma radix_end_tail (M : ℝ) (hM : 16 ≤ M) : 1 < extrapolate M M ∧ extrapolate M M ≤ 2 := by
  have hb : 0 < M-1 := by linarith
  have hx : M/(M-1) = 1 + 1/(M-1) := by field_simp; ring
  have h1 : 0 < 1/(M-1) := by positivity
  have hs : 0 < 1/(M-1)^2 := by positivity
  have hb' : 0 < (M-1)^2 := by positivity
  have h2 : 1/(M-1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 1/(M-1)^2 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [sq_nonneg (M-3)])
  unfold extrapolate
  rw [hx]
  constructor <;> linarith

private noncomputable def gap (M : ℝ) : ℝ := extrapolate M M - extrapolate (2*M) M

private lemma gap_eq (M : ℝ) (hM : 16 ≤ M) :
    gap M = M^2/((M-1)*(2*M-1)) + 1/(M-1)^2 - 1/(2*M-1)^2 := by
  have hb : 0 < M-1 := by linarith
  have hh : 0 < 2*M-1 := by linarith
  have hdiv : M/(M-1) - M/(2*M-1) = M^2/((M-1)*(2*M-1)) := by
    rw [div_sub_div _ _ hb.ne' hh.ne']
    congr 1
    ring
  unfold gap extrapolate
  linarith only [hdiv]

private lemma gap_lower (M : ℝ) (hM : 16 ≤ M) : 1/2 < gap M := by
  have hb : 0 < M-1 := by linarith
  have hh : 0 < 2*M-1 := by linarith
  have h1 : (1:ℝ)/2 < M^2/((M-1)*(2*M-1)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2 : 1/(2*M-1)^2 ≤ 1/(M-1)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr <;> linarith
  rw [gap_eq M hM]
  linarith

private lemma gap_upper (M : ℝ) (hM : 16 ≤ M) : gap M ≤ 1/2 + 1/M := by
  have hm : 0 < M := by linarith
  have hb : 0 < M-1 := by linarith
  have hh : 0 < 2*M-1 := by linarith
  have hnon : 0 ≤ M-16 := sub_nonneg.mpr hM
  have hp : 0 ≤ (M-16)^3 + 38*(M-16)^2 + 457*(M-16) + 1678 := by positivity
  have hpow : 0 < (M-1)^2 := by positivity
  have hscaled :
      2*M^3*(M-1) + 2*M*(2*M-1) ≤ (M+2)*(M-1)^2*(2*M-1) := by
    linarith only [show (M+2)*(M-1)^2*(2*M-1) - (2*M^3*(M-1)+2*M*(2*M-1)) =
      (M-16)^3 + 38*(M-16)^2 + 457*(M-16) + 1678 by ring, hp]
  have h1 : M^2/((M-1)*(2*M-1)) + 1/(M-1)^2 ≤ (M+2)/(2*M) := by
    have he : M^2/((M-1)*(2*M-1)) + 1/(M-1)^2 =
        (M^2*(M-1)+(2*M-1))/((M-1)^2*(2*M-1)) := by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hb.ne') hh.ne'), add_mul]
      have h1 : M^2/((M-1)*(2*M-1)) * ((M-1)^2*(2*M-1)) = M^2*(M-1) := by
        rw [show (M-1)^2*(2*M-1) = ((M-1)*(2*M-1))*(M-1) by ring,
          ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hb.ne' hh.ne')]
      rw [h1, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne'), one_mul]
    rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hscaled, show (M^2*(M-1)+(2*M-1))*(2*M) =
      2*M^3*(M-1)+2*M*(2*M-1) by ring]
  have he : (M+2)/(2*M) = (1:ℝ)/2 + 1/M := by field_simp
  have hnon : 0 ≤ 1/(2*M-1)^2 := by positivity
  rw [gap_eq M hM]
  linarith

private lemma R_above (w : ℕ) (hw : 4 ≤ w) :
    0 < R w - C ∧ R w - C ≤ 2 * invRadix (radix w-1) := by
  have hn : 16 ≤ radix w := (show 16 ≤ radix 4 by decide).trans (radix_mono hw)
  have hM : (16:ℝ) ≤ (radix w : ℝ) := by exact_mod_cast hn
  have hu := C_between (radix w-1)
  obtain ⟨he1, he2⟩ := radix_end_tail _ hM
  have hp : 0 < invRadix (radix w-1) := by unfold invRadix; positivity
  rw [R_at_end w (by omega)]
  constructor
  · linarith [mul_pos hp (sub_pos.mpr he1)]
  · linarith [mul_le_mul_of_nonneg_left he2 hp.le]

private lemma invRadix_next_le (w : ℕ) (hw : 4 ≤ w) :
    2 * invRadix (radix (w+1)-1) ≤ invRadix (radix w-1) / (2* (radix w : ℝ)) := by
  have hr : 2 ≤ radix w := (show 2 ≤ radix 1 by decide).trans (radix_mono (by omega))
  have hwMul : w+2 ≤ (w+1)*radix w := by
    have h := Nat.mul_le_mul_left (w+1) hr
    omega
  have hpow := radix_mono hwMul
  have hrw : ((radix w : ℕ) : ℝ) = 2^w := by simp [radix]
  have hp : (4:ℝ)* (radix w : ℝ) ≤ (2:ℝ)^((w+1)*radix w) := by
    have hpow' : (2:ℕ)^(w+2) ≤ (2:ℕ)^((w+1)*radix w) := hpow
    have h : (2:ℝ)^(w+2) ≤ (2:ℝ)^((w+1)*radix w) := by exact_mod_cast hpow'
    rw [pow_add] at h
    norm_num at h
    rw [hrw, mul_comm]
    exact h
  unfold invRadix
  rw [L_radix_diff w (by omega), pow_add]
  have hpowR : (0:ℝ) < (radix w : ℝ) := by exact_mod_cast radix_pos w
  have he1 : (2:ℝ) * (1/(2^L (radix w-1)*2^((w+1)*radix w))) =
      2/(2^L (radix w-1)*2^((w+1)*radix w)) := by ring
  have he2 : (1:ℝ)/2^L (radix w-1)/(2*(radix w:ℝ)) =
      1/(2^L (radix w-1)*(2*(radix w:ℝ))) := by field_simp
  rw [he1, he2, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination (norm := ring_nf) (2:ℝ)^L (radix w-1) * hp <;> norm_num

private lemma R_error (w : ℕ) (hw : 4 ≤ w) :
    ∃ s : ℝ, 1/2 < s ∧ s ≤ 1/2 + 3/(2*(radix w : ℝ)) ∧
      R w - C = invRadix (radix w-1) * s := by
  have hn : 16 ≤ radix w := (show 16 ≤ radix 4 by decide).trans (radix_mono hw)
  have hM : (16:ℝ) ≤ (radix w : ℝ) := by exact_mod_cast hn
  have hp : 0 < invRadix (radix w-1) := by unfold invRadix; positivity
  obtain ⟨hrl, hru⟩ := R_above (w+1) (by omega)
  have hru' := hru.trans (invRadix_next_le w hw)
  have hgap := R_diff w (by omega)
  change R w - R (w+1) = invRadix (radix w-1) * gap (radix w) at hgap
  let e := (R (w+1)-C)/invRadix (radix w-1)
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have heup : e ≤ 1/(2*(radix w : ℝ)) := by
    dsimp [e]
    rw [div_le_iff₀ hp]
    simpa [div_eq_mul_inv, mul_comm] using hru'
  have hsum : 1/(radix w : ℝ) + 1/(2*(radix w : ℝ)) = 3/(2*(radix w : ℝ)) := by ring
  refine ⟨gap (radix w) + e, by linarith [gap_lower _ hM], by linarith [gap_upper _ hM], ?_⟩
  rw [mul_add, ← hgap]
  have heq : invRadix (radix w-1) * e = R (w+1)-C := by
    dsimp [e]
    field_simp
  rw [heq]
  ring

private lemma correction_bounds (M : ℝ) (hM : 16 ≤ M) :
    1/2 + 2/M ≤ M^4/(2*(M-1)^4) ∧ M^4/(2*(M-1)^4) < 1 := by
  have hm : 0 < M := by linarith
  have hb : 0 < M-1 := by linarith
  have hv : 0 < 1/(M-1) := by positivity
  have hMdiv : M/(M-1) = 1+1/(M-1) := by field_simp; ring
  have he : M^4/(2*(M-1)^4) = (M/(M-1))^4/2 := by
    rw [div_pow, div_div, mul_comm 2]
  rw [he]
  constructor
  · rw [hMdiv]
    have hh : 1/M ≤ 1/(M-1) := one_div_le_one_div_of_le hb (by linarith)
    have haux (x y : ℝ) (hx : 0 ≤ x) (hxy : y ≤ x) :
        1/2+2*y ≤ (1+x)^4/2 := by
      nlinarith [sq_nonneg x, pow_nonneg hx 3, pow_nonneg hx 4]
    simpa only [div_eq_mul_inv,one_mul] using haux (1/(M-1)) (1/M) hv.le hh
  · have hdiv : M/(M-1) ≤ 16/15 := by rw [div_le_div_iff₀ hb (by norm_num)]; linarith
    have hle : (M/(M-1))^4 ≤ ((16:ℝ)/15)^4 := by gcongr
    norm_num at hle
    linarith

private def gapE (M : ℕ) : ℕ := M * (M-1) * (2*M-1) + (M-1) + (2*M-1)

private def differenceDen (w : ℕ) : ℕ := (radix w-1)^2 * gapE (radix w)

private def D (w : ℕ) : ℕ := radix w - 2*w

private def peak (w : ℕ) : ℕ := radix (D w)

private def Q (w : ℕ) : ℕ := radix (L (radix (w-1)-1)-w) * (radix w-1)^2

private lemma radix_pred_size (w : ℕ) (hw : 4 ≤ w) :
    w ≤ L (radix (w-1)-1) := by
  rw [L_radix _ (by omega)]
  have h : 2 ≤ radix (w-1) := (show 2 ≤ radix 1 by decide).trans (radix_mono (by omega))
  have hmul := Nat.mul_le_mul_left (w-1-1) h
  omega

private lemma R_reduced_fraction (w : ℕ) (hw : 4 ≤ w) :
    ∃ p : ℕ, Nat.Coprime p (Q w) ∧ R w = (p : ℝ)/(Q w : ℝ) := by
  let m := radix (w-1)
  let B := radix w-1
  let e := L (m-1)-w
  have hm4 : 4 ∣ m := by
    refine ⟨radix (w-3), ?_⟩
    have he : w-1=2+(w-3) := by omega
    dsimp [m,radix]
    rw [he,pow_add]
    norm_num
  have hm8 : 8 ≤ m := (show 8 ≤ radix 3 by decide).trans (radix_mono (by omega))
  have hM : radix w = 2*m := by
    conv_lhs => rw [show w = (w-1)+1 by omega,radix_succ]
  have hB : 0 < B := by dsimp [B]; omega
  have hBr : (0:ℝ)<(B:ℝ) := by exact_mod_cast hB
  have hM' : radix (w-2)*2 = m := by
    change radix (w-2)*2=radix (w-1)
    rw [show w-1=w-2+1 by omega,radix_succ]
    omega
  have hd2 : (Nat.digits 2 (m-2)).length = w-1 := by
    have h := binary_length (n:=m-2) (w:=w-2) (by omega)
      (by rw [show w-2+1=w-1 by omega]; change m - 2 < m; omega)
    simpa only [show w-2+1=w-1 by omega] using h
  have hd1 : (Nat.digits 2 (m-1)).length = w-1 := by
    have h := binary_length (n:=m-1) (w:=w-2) (by omega)
      (by rw [show w-2+1=w-1 by omega]; change m - 1 < m; omega)
    simpa only [show w-2+1=w-1 by omega] using h
  have hP : prefixInteger (m-1) =
      (prefixInteger (m-3)*m+(m-2))*m+(m-1) := by
    conv_lhs => rw [show m-1=(m-2)+1 by omega, prefixInteger,
      show m-2+1=m-1 by omega, hd1, show m-2=(m-3)+1 by omega,
      prefixInteger, show m-3+1=m-2 by omega, hd2]
    rfl
  let p0 := prefixInteger (m-1)*B^2+m*B+1
  have hf : ∃ p : ℕ, p0 = radix w * p ∧ Odd p := by
    obtain ⟨v,hv⟩ := hm4
    let j := prefixInteger (m-3) * v * B^2 + m^2*(m-2)+3*v
    refine ⟨2*j+1, ?_, ⟨j, by ring⟩⟩
    dsimp [p0,j]
    rw [hP,hM]
    have hB' : (B:ℤ) = 2*(m:ℤ)-1 := by dsimp [B]; omega
    have h1 : ((m-1 : ℕ):ℤ) = (m:ℤ)-1 := by omega
    have h2 : ((m-2 : ℕ):ℤ) = (m:ℤ)-2 := by omega
    apply Int.ofNat_inj.mp
    push_cast
    rw [hB',h1,h2]
    have hv' : (m:ℤ)=4*(v:ℤ) := by exact_mod_cast hv
    rw [hv']
    ring
  obtain ⟨p,hp, hodd⟩ := hf
  have hpB : Nat.Coprime p B := by
    have hraw : Nat.Coprime p0 B := by
      have he : p0 = B*(prefixInteger (m-1)*B+m)+1 := by dsimp [p0]; ring
      rw [Nat.coprime_iff_gcd_eq_one]
      have hv := Nat.gcd_dvd_left p0 B
      have hh : Nat.gcd p0 B ∣ B*(prefixInteger (m-1)*B+m) :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_right p0 B) _
      have hone := Nat.dvd_sub hv hh
      have he' : p0 - B*(prefixInteger (m-1)*B+m) = 1 := by omega
      rwa [he', Nat.dvd_one] at hone
    rw [hp] at hraw
    exact (Nat.coprime_mul_iff_left.mp hraw).2
  have hp2 : Nat.Coprime p 2 := by
    apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    obtain ⟨j,hj⟩ := hodd
    rintro ⟨k,hk⟩
    omega
  have hpow : Nat.Coprime p (radix e) := by unfold radix; exact hp2.pow_right _
  refine ⟨p, hpow.mul_right (hpB.pow_right _), ?_⟩
  have hel : L (m-1) = e+w := by dsimp [e,m]; have := radix_pred_size w hw; omega
  have hsep : radix w = 2 * m := hM
  have hrecast : ((radix w:ℕ):ℝ)-1 = B := by
    dsimp [B]
    rw [Nat.cast_sub (show 1 ≤ radix w from radix_pos w), Nat.cast_one]
  have hpow1 : (radix e : ℝ) = 2^e := by simp [radix]
  have hpow2 : (radix w : ℝ) = 2^w := by simp [radix]
  have hpc : (p0:ℝ)= (radix w:ℝ)*(p:ℝ) := by exact_mod_cast hp
  change prefixSum (m-1) + invRadix (m-1)*extrapolate (radix w) m = _
  rw [prefix_eq]
  unfold extrapolate invRadix Q
  change
    (prefixInteger (m-1):ℝ) * (1/2^L (m-1)) +
      (1/2^L (m-1))*((m:ℝ)/((radix w:ℝ)-1)+1/((radix w:ℝ)-1)^2) =
        (p:ℝ)/((radix e * B^2 : ℕ):ℝ)
  rw [hrecast, hel,pow_add]
  push_cast
  rw [hpow1]
  have hh : (prefixInteger (m-1):ℝ) * (B:ℝ)^2 + (m:ℝ)*(B:ℝ)+1 =
      (2:ℝ)^w*(p:ℝ) := by simpa [p0,hpow2] using hpc
  calc
    _ = ((prefixInteger (m-1):ℝ) * (B:ℝ)^2 + (m:ℝ)*(B:ℝ)+1) /
        (2^e * 2^w * (B:ℝ)^2) := by field_simp [hBr.ne'] <;> ring
    _ = _ := by rw [hh]; field_simp [hBr.ne'] <;> ring

private lemma Q_pos (w : ℕ) (hw : 4 ≤ w) : 0 < Q w := by
  have hm : 16 ≤ radix w := (show 16 ≤ radix 4 by decide).trans (radix_mono hw)
  have hb : 0 < radix w-1 := by omega
  unfold Q
  exact mul_pos (radix_pos _) (pow_pos hb _)

private lemma Q_scale (w : ℕ) (hw : 4 ≤ w) :
    ((Q w : ℕ) : ℝ)^2 * invRadix (radix w-1) =
      ((radix w : ℝ)-1)^4 / 2^(radix w-1+2*w) := by
  have hp := radix_pred_size w hw
  have hm := radix_pos w
  have he : L (radix w-1) = 2*(L (radix (w-1)-1)-w) + (radix w-1+2*w) := by
    have h := L_two_radices w (by omega)
    omega
  have hb : ((radix w-1 : ℕ):ℝ) = (radix w : ℝ)-1 := by exact_mod_cast Nat.cast_sub (show 1≤radix w from hm)
  unfold Q invRadix
  push_cast
  rw [hb, he, pow_add]
  rw [show (2:ℝ)^(2*(L (radix (w-1)-1)-w)) =
    ((2:ℝ)^(L (radix (w-1)-1)-w))^2 by rw [mul_comm 2, pow_mul]]
  have hcast : ∀ n : ℕ, (radix n : ℝ) = (2 : ℝ)^n := by intro n; simp [radix]
  rw [hcast]
  field_simp <;> ring

private lemma gap_rational (w : ℕ) (hw : 4 ≤ w) :
    gap (radix w) =
      ((radix w : ℝ) * (gapE (radix w) : ℝ)) /
        (((radix w : ℝ)-1)^2 * (2*(radix w : ℝ)-1)^2) := by
  have hN : 16 ≤ radix w := (show 16 ≤ radix 4 by decide).trans (radix_mono hw)
  have hM : (16:ℝ) ≤ (radix w : ℝ) := by exact_mod_cast hN
  have hb : 0 < (radix w : ℝ)-1 := by linarith
  have hh : 0 < 2*(radix w : ℝ)-1 := by linarith
  rw [gap_eq _ hM]
  let M : ℝ := (radix w : ℝ)
  let B : ℝ := M-1
  let H : ℝ := 2*M-1
  have hb' : B ≠ 0 := hb.ne'
  have hh' : H ≠ 0 := hh.ne'
  change M^2/(B*H)+1/B^2-1/H^2 = (M*(gapE (radix w):ℝ))/(B^2*H^2)
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hb') (pow_ne_zero _ hh')), sub_mul, add_mul]
  have h1 : M^2/(B*H)*(B^2*H^2) = M^2*(B*H) := by
    rw [show B^2*H^2=(B*H)*(B*H) by ring, ← mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero hb' hh')]
  have h2 : 1/B^2*(B^2*H^2) = H^2 := by
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hb'), one_mul]
  have h3 : 1/H^2*(B^2*H^2) = B^2 := by
    rw [mul_comm (B^2), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hh'), one_mul]
  rw [h1,h2,h3]
  unfold gapE
  push_cast [Nat.cast_sub (by omega : 1 ≤ radix w), Nat.cast_sub (by omega : 1 ≤ 2*radix w)]
  dsimp [B,H,M]
  ring

private lemma differenceDen_pos (w : ℕ) (hw : 4 ≤ w) : 0 < differenceDen w := by
  have hm : 16 ≤ radix w := (show 16 ≤ radix 4 by decide).trans (radix_mono hw)
  have hb : 0 < radix w-1 := by omega
  unfold differenceDen gapE
  positivity

private lemma R_inverse_rat (w : ℕ) (hw : 4 ≤ w) :
    ∃ u : ℤ, 1 / (((Q w : ℕ) : ℝ)^2 * (R w - R (w+1))) =
      (u : ℝ)/(differenceDen w : ℝ) := by
  have hm := radix_large w hw
  let M := radix w
  have hM : 16 ≤ M := (show 16 ≤ radix 4 by decide).trans (radix_mono hw)
  refine ⟨(radix (M-1+w) * (2*M-1)^2 : ℕ), ?_⟩
  have hg := R_diff w (by omega)
  change R w - R (w+1) = invRadix (M-1) * gap (M : ℝ) at hg
  rw [hg, ← mul_assoc, Q_scale w hw]
  change 1 / (((M : ℝ)-1)^4 / 2^(M-1+2*w) * gap (M : ℝ)) = _
  have hr := gap_rational w hw
  change gap (M : ℝ) = ((M : ℝ)*(gapE M:ℝ))/(((M:ℝ)-1)^2*(2*(M:ℝ)-1)^2) at hr
  rw [hr]
  have hpow : (M : ℝ) = 2^w := by simp [M,radix]
  have he : M-1+2*w = (M-1+w)+w := by omega
  have hden : (0:ℝ) < (gapE M : ℝ) := by
    unfold gapE
    have hb : 0 < M-1 := by omega
    positivity
  have hB : 0 < (M : ℝ)-1 := by exact_mod_cast (show 0 < (M:ℤ)-1 by omega)
  have hH : 0 < 2*(M : ℝ)-1 := by exact_mod_cast (show 0 < 2*(M:ℤ)-1 by omega)
  have hden' : (0:ℝ) < (differenceDen w : ℝ) := by exact_mod_cast differenceDen_pos w hw
  have hcast : ((differenceDen w : ℕ) : ℝ) = ((M : ℝ)-1)^2 * (gapE M : ℝ) := by
    unfold differenceDen
    change (((M-1)^2*gapE M : ℕ) : ℝ) = _
    push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
    rfl
  rw [hcast, he, pow_add]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*M)]
  have hcast1 : (radix (M-1+w) : ℝ) = 2^(M-1+w) := by simp [radix]
  rw [hcast1, ← hpow]
  have hMp : (0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  field_simp [hB.ne', hH.ne', hden.ne', hMp.ne'] <;> ring

private lemma gap_for_R (w : ℕ) (hw : 4 ≤ w) :
    ∃ s : ℝ, 1/2 < s ∧ s ≤ 1/2+3/(2*(radix w:ℝ)) ∧
      R w - R (w+1) = invRadix (radix w-1)*s := by
  have hm : (16:ℝ) ≤ (radix w : ℝ) := by
    exact_mod_cast (show 16 ≤ radix 4 by decide).trans (radix_mono hw)
  have hM : (0:ℝ) < (radix w:ℝ) := by linarith
  refine ⟨gap (radix w), gap_lower _ hm, ?_, R_diff w (by omega)⟩
  apply (gap_upper _ hm).trans
  have he : 1/(radix w:ℝ) + 1/(2*(radix w:ℝ)) = 3/(2*(radix w:ℝ)) := by ring
  linarith [show 0 < 1/(2*(radix w:ℝ)) by positivity]

private lemma inverse_scaled_bounds (w : ℕ) (hw : 4 ≤ w)
    (s : ℝ) (hs1 : 1/2 < s) (hs2 : s ≤ 1/2 + 3/(2*(radix w : ℝ))) :
    (peak w : ℝ)+2 ≤ 1 / (((Q w : ℕ) : ℝ)^2 * (invRadix (radix w-1) * s)) ∧
      1 / (((Q w : ℕ) : ℝ)^2 * (invRadix (radix w-1) * s)) < 2 * (peak w : ℝ) := by
  let M := radix w
  let K := peak w
  have hN : 16 ≤ M := (show 16 ≤ radix 4 by decide).trans (radix_mono hw)
  have hM : (16:ℝ) ≤ (M : ℝ) := by exact_mod_cast hN
  have hm : (0:ℝ) < (M : ℝ) := by linarith
  have hb : (0:ℝ) < (M : ℝ)-1 := by linarith
  have hs : 0 < s := by linarith
  have hlarge := radix_large w hw
  have hD : M-1+2*w = D w + 4*w - 1 := by
    change 3*w+2≤M at hlarge
    unfold D
    change M-1+2*w = M-2*w+4*w-1
    omega
  have hpow2 : M-1+2*w+1 = D w+4*w := by
    change 3*w+2≤M at hlarge
    unfold D
    change M-1+2*w+1 = M-2*w+4*w
    omega
  have hpowval : (2 : ℝ)^(M-1+2*w) * 2 = (K : ℝ)*(M : ℝ)^4 := by
    rw [← pow_succ, hpow2, pow_add, mul_comm 4 w, pow_mul]
    simp [K,peak,M,radix]
  have hcalc : 1 / (((Q w : ℕ) : ℝ)^2 * (invRadix (radix w-1) * s)) =
      (K : ℝ) * ((M : ℝ)^4/(2*((M : ℝ)-1)^4)) / s := by
    rw [← mul_assoc, Q_scale w hw]
    change 1 / (((M : ℝ)-1)^4 / 2^(M-1+2*w)*s) = _
    have hP := hpowval
    field_simp
    linear_combination hP
  have hK : (4:ℝ)*(M:ℝ) ≤ (K : ℝ) := by
    have hle : w+2 ≤ D w := by unfold D; omega
    have h := radix_mono hle
    rw [show w+2=(w+1)+1 by omega, radix_succ,radix_succ] at h
    exact_mod_cast (show 4 * M ≤ K from by dsimp [M,K,peak]; omega)
  have hsmall : 3 / (2*(M : ℝ)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hs' : s ≤ 1 := by change s ≤ 1/2 + 3/(2*(M : ℝ)) at hs2; linarith
  have hlip : (2:ℝ) ≤ (K : ℝ)/(2*(M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨hf, hf'⟩ := correction_bounds (M : ℝ) hM
  have hdiff : s + 1/(2*(M : ℝ)) ≤ (M : ℝ)^4/(2*((M : ℝ)-1)^4) := by
    have he : (1:ℝ)/2 + 3/(2*(M : ℝ)) + 1/(2*(M : ℝ)) =
        1/2 + 2/(M : ℝ) := by ring
    change s ≤ 1/2 + 3/(2*(M : ℝ)) at hs2
    linarith
  rw [hcalc]
  constructor
  · rw [le_div_iff₀ hs]
    calc
      ((K : ℝ)+2)*s ≤ (K : ℝ)*s + (K : ℝ)/(2*(M : ℝ)) := by nlinarith
      _ = (K : ℝ)*(s + 1/(2*(M : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by positivity)
  · rw [div_lt_iff₀ hs]
    have hk : (0:ℝ) < (K : ℝ) := by exact_mod_cast radix_pos (D w)
    have hf'' : (M:ℝ)^4/(2*((M:ℝ)-1)^4) < 2*s := by linarith
    simpa [mul_assoc, mul_comm, mul_left_comm] using mul_lt_mul_of_pos_left hf'' hk

private lemma extension_bound (w : ℕ) (hw : 8 ≤ w) :
    (4:ℝ)*((2*(peak (w-1):ℝ))+1)*(differenceDen w : ℝ)^2 < (peak w:ℝ) := by
  let M := radix w
  have hM : 16 ≤ M := (show 16 ≤ radix 4 by decide).trans (radix_mono (by omega))
  have hm : (16:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have hd : (differenceDen w : ℝ) < 4*(M : ℝ)^5 := by
    have hE : (gapE M : ℝ) < 4*(M : ℝ)^3 := by
      unfold gapE
      push_cast [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 1 ≤ 2*M)]
      have h1 : (M:ℝ)*((M:ℝ)-1)*(2*(M:ℝ)-1) ≤ 2*(M:ℝ)^3 := by
        calc
          _ ≤ (M:ℝ)*(M:ℝ)*(2*(M:ℝ)) := by gcongr <;> linarith
          _ = _ := by ring
      have h2 : 3*(M:ℝ) < 2*(M:ℝ)^3 := by
        have hsq : 0 < 2*(M:ℝ)^2-3 := by nlinarith [sq_nonneg ((M:ℝ)-16)]
        nlinarith [mul_pos (show 0 < (M:ℝ) by linarith) hsq]
      linarith
    have hb : (0:ℝ) ≤ (M : ℝ)-1 := by linarith
    have hsq : ((M : ℝ)-1)^2 ≤ (M : ℝ)^2 := by nlinarith
    unfold differenceDen
    change (((M-1)^2*gapE M : ℕ):ℝ) < _
    push_cast [Nat.cast_sub (by omega : 1≤M)]
    calc
      ((M : ℝ)-1)^2 * (gapE M : ℝ) ≤ (M : ℝ)^2 * (gapE M : ℝ) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ < (M : ℝ)^2 * (4*(M : ℝ)^3) := mul_lt_mul_of_pos_left hE (by positivity)
      _ = _ := by ring
  have hA : (1:ℝ) ≤ (peak (w-1):ℝ) := by exact_mod_cast radix_pos (D (w-1))
  have hdpos : (0:ℝ) < (differenceDen w:ℝ) := by exact_mod_cast differenceDen_pos w (by omega)
  have hd' : (differenceDen w : ℝ)^2 < (4*(M : ℝ)^5)^2 := by gcongr
  have hApos : (0:ℝ) < (peak (w-1):ℝ) := by linarith
  have hfactor : (4:ℝ)*(2*(peak (w-1):ℝ)+1) ≤ 16*(peak (w-1):ℝ) := by linarith
  calc
    _ ≤ (16*(peak (w-1):ℝ))*(differenceDen w:ℝ)^2 :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ < 16*(peak (w-1):ℝ)*(4*(M : ℝ)^5)^2 :=
      mul_lt_mul_of_pos_left hd' (by positivity)
    _ = (2:ℝ)^(D (w-1)+10*w+8) := by
      simp only [peak, M, radix, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_add, pow_add, mul_comm 10 w, pow_mul]
      rw [show (2:ℝ)^8=256 by norm_num]
      ring
    _ ≤ _ := by
      have hrad : radix w = 2*radix (w-1) := by
        conv_lhs => rw [show w=(w-1)+1 by omega,radix_succ]
      have hmargin := radix_margin w hw
      have hlarge := radix_large (w-1) (by omega)
      have hle : D (w-1)+10*w+8 ≤ D w := by unfold D; omega
      have he := radix_mono hle
      have he' : (2:ℕ)^(D (w-1)+10*w+8) ≤ peak w := he
      exact_mod_cast he'

private structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

private def Mat2.step (x : ℕ) : Mat2 := ⟨(x : ℤ), 1, 1, 0⟩

private def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

private def Mat2.transpose (M : Mat2) : Mat2 := ⟨M.a, M.c, M.b, M.d⟩

private def Mat2.det (M : Mat2) : ℤ := M.a * M.d - M.b * M.c

private lemma Mat2.one_mul (M : Mat2) : Mat2.mul Mat2.one M = M := by
  cases M; simp [Mat2.mul, Mat2.one]

private lemma Mat2.mul_one (M : Mat2) : Mat2.mul M Mat2.one = M := by
  cases M; simp [Mat2.mul, Mat2.one]

private lemma Mat2.mul_assoc (A B C : Mat2) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  cases A; cases B; cases C
  simp only [Mat2.mul, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma Mat2.transpose_mul (A B : Mat2) :
    (Mat2.mul A B).transpose = Mat2.mul B.transpose A.transpose := by
  cases A; cases B
  simp only [Mat2.mul, Mat2.transpose, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma Mat2.transpose_one : Mat2.one.transpose = Mat2.one := rfl

private lemma Mat2.transpose_step (x : ℕ) : (Mat2.step x).transpose = Mat2.step x := rfl

private lemma Mat2.det_mul (A B : Mat2) : (Mat2.mul A B).det = A.det * B.det := by
  cases A; cases B; simp only [Mat2.mul, Mat2.det]; ring

private lemma Mat2.det_one : Mat2.one.det = 1 := by simp [Mat2.one, Mat2.det]

private lemma Mat2.det_step (x : ℕ) : (Mat2.step x).det = -1 := by
  simp [Mat2.step, Mat2.det]

private def matProd : List ℕ → Mat2
  | [] => Mat2.one
  | x :: xs => Mat2.mul (Mat2.step x) (matProd xs)

private lemma matProd_append (xs ys : List ℕ) :
    matProd (xs ++ ys) = Mat2.mul (matProd xs) (matProd ys) := by
  induction xs with
  | nil => simp [matProd, Mat2.one_mul]
  | cons x xs ih => simp [matProd, ih, Mat2.mul_assoc]

private lemma matProd_reverse (xs : List ℕ) :
    matProd xs.reverse = (matProd xs).transpose := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, matProd_append, matProd, ih, Mat2.mul_one,
      Mat2.transpose_mul, Mat2.transpose_step]

private lemma det_matProd (xs : List ℕ) : (matProd xs).det = (-1 : ℤ) ^ xs.length := by
  induction xs with
  | nil => simp [matProd, Mat2.det_one]
  | cons x xs ih =>
    simp [matProd, Mat2.det_mul, Mat2.det_step, ih, pow_succ']

private lemma matProd_nonneg (xs : List ℕ) :
    0 ≤ (matProd xs).a ∧ 0 ≤ (matProd xs).b ∧ 0 ≤ (matProd xs).c ∧ 0 ≤ (matProd xs).d := by
  induction xs with
  | nil => simp [matProd, Mat2.one]
  | cons x xs ih =>
    rcases ih with ⟨ha, hb, hc, hd⟩
    simp only [matProd, Mat2.mul, Mat2.step, one_mul, zero_mul, add_zero]
    exact ⟨by positivity, by positivity, ha, hb⟩

private lemma matProd_pos_a (xs : List ℕ) (h : ∀ d ∈ xs, 1 ≤ d) : 0 < (matProd xs).a := by
  induction xs with
  | nil => simp [matProd, Mat2.one]
  | cons x xs ih =>
    have hx : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast h x (by simp)
    have ha : 0 < (matProd xs).a := ih fun d hd => h d (by simp [hd])
    have hc : 0 ≤ (matProd xs).c := (matProd_nonneg xs).2.2.1
    simp only [matProd, Mat2.mul, Mat2.step, one_mul]
    nlinarith

private noncomputable def cfEval : List ℕ → ℝ → ℝ
  | [], t => t
  | a :: ds, t => 1 / ((a : ℝ) + cfEval ds t)

private lemma cfEval_bounds (ds : List ℕ) (t : ℝ)
    (hds : ∀ d ∈ ds, 1 ≤ d) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < cfEval ds t ∧ cfEval ds t < 1 := by
  induction ds with
  | nil => exact ⟨ht0, ht1⟩
  | cons a ds ih =>
    have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hds a (by simp)
    rcases ih (fun d hd => hds d (by simp [hd])) with ⟨h0, _⟩
    have hden : (1 : ℝ) < (a : ℝ) + cfEval ds t := by linarith
    simp only [cfEval]
    refine ⟨by positivity, ?_⟩
    exact (div_lt_one (by linarith)).mpr hden

private lemma of_s_get?_int_add (a : ℤ) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) (k : ℕ) :
    (GenContFract.of ((a : ℝ) + y)).s.get? k = (GenContFract.of y).s.get? k := by
  have hf1 : Int.fract ((a : ℝ) + y) = y := by
    rw [Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨le_of_lt hy0, hy1⟩]
  have hf2 : Int.fract y = y := Int.fract_eq_self.mpr ⟨le_of_lt hy0, hy1⟩
  have hy_ne : y ≠ 0 := ne_of_gt hy0
  cases k with
  | zero =>
    change (GenContFract.of ((a : ℝ) + y)).s.head = (GenContFract.of y).s.head
    rw [GenContFract.of_s_head (by rw [hf1]; exact hy_ne),
      GenContFract.of_s_head (by rw [hf2]; exact hy_ne), hf1, hf2]
  | succ k =>
    rw [GenContFract.of_s_succ, GenContFract.of_s_succ, hf1, hf2]

private lemma of_s_get?_cfEval (ds : List ℕ) (t : ℝ)
    (hds : ∀ d ∈ ds, 1 ≤ d) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ i (hi : i < ds.length),
      (GenContFract.of (cfEval ds t)).s.get? i = some ⟨1, (ds[i] : ℝ)⟩ := by
  induction ds with
  | nil => intro i hi; simp at hi
  | cons a ds ih =>
    intro i hi
    have hds' : ∀ d ∈ ds, 1 ≤ d := fun d hd => hds d (by simp [hd])
    rcases cfEval_bounds ds t hds' ht0 ht1 with ⟨hy0, hy1⟩
    rcases cfEval_bounds (a :: ds) t hds ht0 ht1 with ⟨hv0, hv1⟩
    have hfv : Int.fract (cfEval (a :: ds) t) = cfEval (a :: ds) t :=
      Int.fract_eq_self.mpr ⟨le_of_lt hv0, hv1⟩
    have hfv_ne : Int.fract (cfEval (a :: ds) t) ≠ 0 := by rw [hfv]; exact ne_of_gt hv0
    have hinv : (Int.fract (cfEval (a :: ds) t))⁻¹ = ((a : ℤ) : ℝ) + cfEval ds t := by
      rw [hfv]
      simp only [cfEval, one_div, inv_inv, Int.cast_natCast]
    cases i with
    | zero =>
      change (GenContFract.of (cfEval (a :: ds) t)).s.head = some ⟨1, (a : ℝ)⟩
      rw [GenContFract.of_s_head hfv_ne, hinv]
      have hfl : ⌊((a : ℤ) : ℝ) + cfEval ds t⌋ = (a : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [hfl]
      simp
    | succ k =>
      rw [GenContFract.of_s_succ, hinv, of_s_get?_int_add (a : ℤ) (cfEval ds t) hy0 hy1 k]
      have hk : k < ds.length := by simpa using hi
      simpa using ih hds' k hk

private def PositiveWord (xs : List ℕ) : Prop := ∀ d ∈ xs, 1 ≤ d

private lemma PositiveWord.append {xs ys : List ℕ} (hx : PositiveWord xs)
    (hy : PositiveWord ys) : PositiveWord (xs ++ ys) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact hx _ h
  · exact hy _ h

private lemma PositiveWord.left {xs ys : List ℕ} (h : PositiveWord (xs ++ ys)) :
    PositiveWord xs := fun d hd => h _ (List.mem_append_left _ hd)

private lemma PositiveWord.right {xs ys : List ℕ} (h : PositiveWord (xs ++ ys)) :
    PositiveWord ys := fun d hd => h _ (List.mem_append_right _ hd)

private lemma cfEval_append (xs ys : List ℕ) (z : ℝ) :
    cfEval (xs ++ ys) z = cfEval xs (cfEval ys z) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, cfEval, ih]

private lemma cfEval_bounds_zero (xs : List ℕ) (h : PositiveWord xs) :
    0 ≤ cfEval xs 0 ∧ cfEval xs 0 ≤ 1 := by
  induction xs with
  | nil => simp [cfEval]
  | cons a as ih =>
    have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h a (by simp)
    obtain ⟨hy, _⟩ := ih (fun d hd => h d (by simp [hd]))
    have hs : 1 ≤ (a : ℝ) + cfEval as 0 := by linarith
    rw [cfEval]
    exact ⟨by positivity, (div_le_one (by linarith)).mpr hs⟩

private lemma cfEval_cons_pos (a : ℕ) (as : List ℕ) (h : PositiveWord (a :: as)) :
    0 < cfEval (a :: as) 0 := by
  have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h a (by simp)
  have hy := (cfEval_bounds_zero as fun d hd => h d (by simp [hd])).1
  rw [cfEval]
  positivity

private lemma cfEval_eq_matProd_nonneg (ds : List ℕ) (z : ℝ)
    (hds : PositiveWord ds) (hz : 0 ≤ z) :
    cfEval ds z =
      (((matProd ds).c : ℝ) + ((matProd ds).d : ℝ) * z) /
        (((matProd ds).a : ℝ) + ((matProd ds).b : ℝ) * z) := by
  induction ds with
  | nil => simp [cfEval, matProd, Mat2.one]
  | cons a ds ih =>
    have hds' : PositiveWord ds := fun d hd => hds d (by simp [hd])
    have ih' := ih hds'
    have hNa : (0 : ℝ) < ((matProd ds).a : ℝ) := by exact_mod_cast matProd_pos_a ds hds'
    have hNb : (0 : ℝ) ≤ ((matProd ds).b : ℝ) := by exact_mod_cast (matProd_nonneg ds).2.1
    have hNc : (0 : ℝ) ≤ ((matProd ds).c : ℝ) := by exact_mod_cast (matProd_nonneg ds).2.2.1
    have hNd : (0 : ℝ) ≤ ((matProd ds).d : ℝ) := by exact_mod_cast (matProd_nonneg ds).2.2.2
    have hden_pos : (0 : ℝ) < ((matProd ds).a : ℝ) + ((matProd ds).b : ℝ) * z := by positivity
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hds a (by simp)
    have hden2_pos : (0 : ℝ) <
        ((a : ℝ) * ((matProd ds).a : ℝ) + ((matProd ds).c : ℝ)) +
          ((a : ℝ) * ((matProd ds).b : ℝ) + ((matProd ds).d : ℝ)) * z := by positivity
    simp only [cfEval, matProd, Mat2.mul, Mat2.step, one_mul, zero_mul, add_zero, ih']
    push_cast
    field_simp [ne_of_gt hden_pos, ne_of_gt hden2_pos]
    ring

private lemma cfEval_zero_eq (ds : List ℕ) (h : PositiveWord ds) :
    cfEval ds 0 = ((matProd ds).c : ℝ) / ((matProd ds).a : ℝ) := by
  simpa using cfEval_eq_matProd_nonneg ds 0 h le_rfl

private lemma cfEval_adjust (ds : List ℕ) (h : PositiveWord ds) (z : ℝ) (hz : 0 ≤ z) :
    cfEval ds z - cfEval ds 0 =
      ((matProd ds).det : ℝ) * z /
        (((matProd ds).a : ℝ) * (((matProd ds).a : ℝ) + ((matProd ds).b : ℝ) * z)) := by
  have ha : (0 : ℝ) < ((matProd ds).a : ℝ) := by exact_mod_cast matProd_pos_a ds h
  have hb : (0 : ℝ) ≤ ((matProd ds).b : ℝ) := by exact_mod_cast (matProd_nonneg ds).2.1
  have hs : (0 : ℝ) < ((matProd ds).a : ℝ) + ((matProd ds).b : ℝ) * z := by positivity
  rw [cfEval_eq_matProd_nonneg ds z h hz, cfEval_zero_eq ds h]
  unfold Mat2.det
  push_cast
  field_simp [ha.ne', hs.ne']
  ring

private lemma cfEval_reverse (ds : List ℕ) (h : PositiveWord ds) :
    cfEval ds.reverse 0 = ((matProd ds).b : ℝ) / ((matProd ds).a : ℝ) := by
  rw [cfEval_zero_eq _ (fun d hd => h d (List.mem_reverse.mp hd)), matProd_reverse]
  rfl

private lemma matProd_snoc_a (xs : List ℕ) (a : ℕ) :
    (matProd (xs ++ [a])).a = (matProd xs).a * a + (matProd xs).b := by
  simp [matProd_append, matProd, Mat2.mul, Mat2.step, Mat2.one]

private lemma matProd_snoc_b (xs : List ℕ) (a : ℕ) :
    (matProd (xs ++ [a])).b = (matProd xs).a := by
  simp [matProd_append, matProd, Mat2.mul, Mat2.step, Mat2.one]

private lemma matProd_b_le_a (xs : List ℕ) (h : PositiveWord xs) :
    (matProd xs).b ≤ (matProd xs).a := by
  induction xs using List.reverseRecOn with
  | nil => simp [matProd, Mat2.one]
  | append_singleton xs a ih =>
    rw [matProd_snoc_a, matProd_snoc_b]
    have ha : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast h a (by simp)
    have hq := (matProd_nonneg xs).1
    have hb := (matProd_nonneg xs).2.1
    nlinarith

private lemma prefix_error (xs ys : List ℕ) (a : ℕ)
    (hx : PositiveWord xs) (hy : PositiveWord (a :: ys)) :
    |cfEval (xs ++ a :: ys) 0 - cfEval xs 0| ≤
      1 / (((matProd xs).a : ℝ) * ((matProd (xs ++ [a])).a : ℝ)) := by
  have ha : (0 : ℝ) < ((matProd xs).a : ℝ) := by exact_mod_cast matProd_pos_a xs hx
  have hb : (0 : ℝ) ≤ ((matProd xs).b : ℝ) := by exact_mod_cast (matProd_nonneg xs).2.1
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hy a (by simp)
  have hy' := (cfEval_bounds_zero ys fun d hd => hy d (by simp [hd])).1
  have hz := cfEval_cons_pos a ys hy
  have hq : (0 : ℝ) < ((matProd (xs ++ [a])).a : ℝ) := by
    exact_mod_cast matProd_pos_a _ (hx.append fun d hd => hy d (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hd))))
  rw [cfEval_append, cfEval_adjust xs hx _ hz.le, abs_div, abs_mul]
  have hdet : |((matProd xs).det : ℝ)| = 1 := by
    rw [det_matProd, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
  rw [hdet, one_mul, abs_of_pos hz, abs_of_pos (by positivity)]
  have he : cfEval (a :: ys) 0 /
      (((matProd xs).a : ℝ) * (((matProd xs).a : ℝ) +
        ((matProd xs).b : ℝ) * cfEval (a :: ys) 0)) =
      1 / (((matProd xs).a : ℝ) * (((matProd xs).a : ℝ) *
        ((a : ℝ) + cfEval ys 0) + ((matProd xs).b : ℝ))) := by
    rw [cfEval, div_div]
    congr 1
    have hp : 0 < (a : ℝ) + cfEval ys 0 := by positivity
    field_simp [hp.ne'] <;> ring
  rw [he, matProd_snoc_a, Int.cast_add, Int.cast_mul]
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg (sq_nonneg (((matProd xs).a : ℤ) : ℝ)) hy']


private def Separated (x K : ℝ) : Prop :=
  ∀ p q : ℤ, 0 < q → x ≠ (p : ℝ) / q → 1 / (K * (q : ℝ)^2) ≤ |x - (p : ℝ) / q|

private lemma int_fraction_dist (p q r s : ℤ) (hq : 0 < q) (hs : 0 < s)
    (hne : (p : ℝ) / q ≠ (r : ℝ) / s) :
    1 / ((q : ℝ) * (s : ℝ)) ≤ |(p : ℝ) / q - (r : ℝ) / s| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have he : (p : ℝ) / q - (r : ℝ) / s = ((p * s - r * q : ℤ) : ℝ) / (q * s) := by
    push_cast
    field_simp
  have hn : (p * s - r * q : ℤ) ≠ 0 := by
    intro heq
    apply hne
    apply sub_eq_zero.mp
    simp [he, heq]
  have hpos : 0 < |p * s - r * q| := abs_pos.mpr hn
  have hm : (1 : ℝ) ≤ |((p * s - r * q : ℤ) : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |p * s - r * q| by omega)
  rw [he, abs_div, abs_of_pos (mul_pos hq' hs')]
  exact div_le_div_of_nonneg_right hm (mul_pos hq' hs').le

private lemma cfEval_ne_of_den_lt (xs : List ℕ) (hx : PositiveWord xs)
    (p q : ℤ) (hq : 0 < q) (hlt : q < (matProd xs).a) :
    cfEval xs 0 ≠ (p : ℝ) / q := by
  let M := matProd xs
  have ha : (0 : ℝ) < (M.a : ℝ) := by exact_mod_cast matProd_pos_a xs hx
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [cfEval_zero_eq xs hx]
  intro h
  have hcross : M.c * q = p * M.a := by
    exact_mod_cast (div_eq_div_iff ha.ne' hq'.ne').mp h
  have hv : M.a ∣ q * M.det := by
    refine ⟨q * M.d - M.b * p, ?_⟩
    unfold Mat2.det
    linear_combination -M.b * hcross
  have hsign (n : ℕ) : (-1 : ℤ)^n = 1 ∨ (-1 : ℤ)^n = -1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with hh | hh <;> simp [pow_succ, hh]
  have hd : M.a ∣ q := by
    change (matProd xs).a ∣ _ at hv
    change (matProd xs).a ∣ q
    change (matProd xs).a ∣ q * (matProd xs).det at hv
    rw [det_matProd] at hv
    rcases hsign xs.length with hh | hh <;> simpa [hh] using hv
  exact (not_le_of_gt hlt) (Int.le_of_dvd hq hd)

private lemma exists_prefix_with_den (xs : List ℕ) (hx : PositiveWord xs)
    (A B : ℤ) (hB : 1 ≤ B) (hmax : ∀ d ∈ xs, (d : ℤ) ≤ A)
    (hlarge : B < (matProd xs).a) :
    ∃ ys zs : List ℕ, xs = ys ++ zs ∧
      B < (matProd ys).a ∧ (matProd ys).a ≤ (A + 1) * B := by
  induction xs using List.reverseRecOn with
  | nil => simp [matProd, Mat2.one] at hlarge; omega
  | append_singleton xs a ih =>
    by_cases h : B < (matProd xs).a
    · obtain ⟨ys, zs, hs, hys, hbound⟩ := ih hx.left (fun d hd => hmax d (by simp [hd])) h
      exact ⟨ys, zs ++ [a], by simp [hs, List.append_assoc], hys, hbound⟩
    · refine ⟨xs ++ [a], [], by simp, hlarge, ?_⟩
      rw [matProd_snoc_a]
      have hb := matProd_b_le_a xs hx.left
      have hqa := (matProd_nonneg xs).1
      have ha := hmax a (by simp)
      have hA : 0 ≤ A := (Int.natCast_nonneg _).trans ha
      push_neg at h
      nlinarith [mul_nonneg hqa (sub_nonneg.mpr ha), mul_nonneg hA (sub_nonneg.mpr h)]

private lemma cfEval_separated (xs : List ℕ) (hx : PositiveWord xs)
    (A : ℕ) (hmax : ∀ d ∈ xs, d ≤ A) :
    Separated (cfEval xs 0) (4 * ((A : ℝ) + 1)) := by
  intro p q hq hp
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQ : (0 : ℝ) < ((matProd xs).a : ℝ) := by exact_mod_cast matProd_pos_a xs hx
  by_cases hsmall : (matProd xs).a ≤ 2 * q
  · rw [cfEval_zero_eq xs hx] at hp ⊢
    have hsmall' : ((matProd xs).a : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hsmall
    apply le_trans ?_ (int_fraction_dist _ _ _ _ (matProd_pos_a xs hx) hq hp)
    apply one_div_le_one_div_of_le (by positivity)
    have hA : (0 : ℝ) ≤ (A : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsmall' hqr.le, mul_nonneg hA (sq_nonneg (q : ℝ))]
  · push_neg at hsmall
    obtain ⟨ys, zs, hsplit, hyBig, hyUpper⟩ :=
      exists_prefix_with_den xs hx A (2*q) (by omega)
        (fun d hd => by exact_mod_cast hmax d hd) hsmall
    have hxy : PositiveWord (ys ++ zs) := by simpa only [← hsplit] using hx
    let Q : ℝ := (matProd ys).a
    have hQpos : 0 < Q := by dsimp [Q]; exact_mod_cast matProd_pos_a ys hxy.left
    have hQlow : 2 * (q : ℝ) < Q := by dsimp [Q]; exact_mod_cast hyBig
    have hQup : Q ≤ ((A : ℝ) + 1) * (2 * q) := by dsimp [Q]; exact_mod_cast hyUpper
    have hsep :
        1 / (Q * (q : ℝ)) ≤ |cfEval ys 0 - (p : ℝ) / q| := by
      have hn := cfEval_ne_of_den_lt ys hxy.left p q hq (by omega)
      rw [cfEval_zero_eq ys hxy.left] at hn ⊢
      exact int_fraction_dist _ _ _ _ (matProd_pos_a ys hxy.left) hq hn
    have herr : |cfEval xs 0 - cfEval ys 0| ≤ 1 / Q^2 := by
      cases zs with
      | nil => rw [hsplit, List.append_nil, sub_self, abs_zero]; positivity
      | cons a as =>
        rw [hsplit]
        apply (prefix_error ys as a hxy.left hxy.right).trans
        apply one_div_le_one_div_of_le (by positivity)
        rw [matProd_snoc_a]
        push_cast
        have hb : (0 : ℝ) ≤ ((matProd ys).b : ℝ) := by
          exact_mod_cast (matProd_nonneg ys).2.1
        have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hxy.right a (by simp)
        change Q ^ 2 ≤ Q * (Q * (a : ℝ) + ((matProd ys).b : ℝ))
        nlinarith [mul_nonneg (sq_nonneg Q) (sub_nonneg.mpr ha), mul_nonneg hQpos.le hb]
    have htri := abs_sub_le (cfEval ys 0) (cfEval xs 0) ((p : ℝ) / q)
    rw [abs_sub_comm (cfEval ys 0) (cfEval xs 0)] at htri
    have he1 : 1 / Q^2 ≤ 1 / (2 * Q * q) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_pos hQpos (sub_pos.mpr hQlow)]
    have he2 : 2 * (1 / (2 * Q * q)) = 1 / (Q * q) := by field_simp
    apply le_trans ?_ (show 1 / (2 * Q * q) ≤ _ by linarith)
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hQup hqr.le]

private lemma separated_translate_sub (x K : ℝ) (hx : Separated x K)
    (u d : ℤ) (hd : 0 < d) : Separated ((u : ℝ) / d - x) (K * (d : ℝ)^2) := by
  intro p q hq hp
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiff : ((u * q - p * d : ℤ) : ℝ) / ((d*q : ℤ) : ℝ) = (u : ℝ) / d - (p : ℝ) / q := by
    push_cast
    field_simp
  have hne : x ≠ ((u*q-p*d : ℤ) : ℝ) / ((d*q : ℤ) : ℝ) := by
    rw [hdiff]
    intro he
    apply hp
    linarith
  have hl := hx (u*q-p*d) (d*q) (mul_pos hd hq) hne
  rw [hdiff, Int.cast_mul] at hl
  rw [show ((u : ℝ) / d - x - (p : ℝ) / q) =
    -(x - ((u : ℝ) / d - (p : ℝ) / q)) by ring, abs_neg]
  convert hl using 1 <;> ring

private lemma separated_bounds_word (xs : List ℕ) (hx : PositiveWord xs)
    (K : ℝ) (hK : 0 < K) (hsep : Separated (cfEval xs 0) K) :
    ∀ a ∈ xs, (a : ℝ) ≤ K := by
  intro a ha
  obtain ⟨ys, zs, rfl⟩ := List.append_of_mem ha
  have hpos : 0 < cfEval (a :: zs) 0 := cfEval_cons_pos _ _ hx.right
  have hQ : (0 : ℝ) < ((matProd ys).a : ℝ) := by exact_mod_cast matProd_pos_a ys hx.left
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hx.right a (by simp)
  have hneq : cfEval (ys ++ a :: zs) 0 ≠ cfEval ys 0 := by
    rw [← sub_ne_zero, cfEval_append, cfEval_adjust ys hx.left _ hpos.le]
    have hd : ((matProd ys).det : ℝ) ≠ 0 := by
      simp [det_matProd]
    have hb : (0 : ℝ) ≤ ((matProd ys).b : ℝ) := by
      exact_mod_cast (matProd_nonneg ys).2.1
    exact div_ne_zero (mul_ne_zero hd hpos.ne') (by positivity)
  rw [cfEval_zero_eq ys hx.left] at hneq
  have hl := hsep (matProd ys).c (matProd ys).a (matProd_pos_a _ hx.left) hneq
  rw [← cfEval_zero_eq ys hx.left] at hl
  have hu := hl.trans (prefix_error ys zs a hx.left hx.right)
  rw [matProd_snoc_a, Int.cast_add, Int.cast_mul] at hu
  push_cast at hu
  have hb : (0 : ℝ) ≤ ((matProd ys).b : ℝ) := by exact_mod_cast (matProd_nonneg ys).2.1
  have hden := (div_le_div_iff₀ (by positivity) (by positivity)).mp hu
  have hsq : (0 : ℝ) < ((matProd ys).a : ℝ)^2 := by positivity
  by_contra! hc
  nlinarith [mul_pos hsq (sub_pos.mpr hc), mul_nonneg hQ.le hb]


private lemma odd_word_adjust (xs : List ℕ) (hx : PositiveWord xs)
    (ho : xs.length % 2 = 1) (y : ℝ)
    (hpos : 0 < cfEval xs 0 - y)
    (hbig : 1 < (1 / (((matProd xs).a : ℝ)^2 * (cfEval xs 0 - y))) - cfEval xs.reverse 0) :
    cfEval xs ((1 / (((matProd xs).a : ℝ)^2 * (cfEval xs 0 - y)) -
      cfEval xs.reverse 0)⁻¹) = y := by
  have ha : (0 : ℝ) < ((matProd xs).a : ℝ) := by exact_mod_cast matProd_pos_a xs hx
  have hb : (0 : ℝ) ≤ ((matProd xs).b : ℝ) := by exact_mod_cast (matProd_nonneg xs).2.1
  rw [cfEval_reverse _ hx] at hbig ⊢
  let x := 1 / (((matProd xs).a : ℝ)^2 * (cfEval xs 0-y)) -
    ((matProd xs).b : ℝ) / ((matProd xs).a : ℝ)
  change 1 < x at hbig
  have hxpos : 0 < x := by linarith
  have hdet : ((matProd xs).det : ℝ) = -1 := by
    have ho' : Odd xs.length := by
      use xs.length / 2
      omega
    rw [det_matProd, ho'.neg_one_pow]
    norm_num
  rw [← sub_eq_zero]
  have h := cfEval_adjust xs hx x⁻¹ (by positivity)
  rw [hdet] at h
  have he : (-1 : ℝ) * x⁻¹ /
      (((matProd xs).a : ℝ)*(((matProd xs).a : ℝ)+((matProd xs).b : ℝ)*x⁻¹)) =
        -(cfEval xs 0-y) := by
    have hden : 0 < ((matProd xs).a : ℝ)+((matProd xs).b : ℝ)*x⁻¹ := by positivity
    rw [div_eq_iff (mul_ne_zero ha.ne' hden.ne')]
    have hi : x⁻¹ * x = 1 := inv_mul_cancel₀ hxpos.ne'
    have hrec :
        (((matProd xs).a : ℝ)+((matProd xs).b : ℝ)*x⁻¹)*x =
          ((matProd xs).a : ℝ)*x + ((matProd xs).b : ℝ) := by
      calc
        _ = ((matProd xs).a : ℝ)*x + ((matProd xs).b : ℝ)*(x⁻¹*x) := by ring
        _ = _ := by rw [hi,mul_one]
    apply mul_right_cancel₀ hxpos.ne'
    calc
      _ = -1 := by rw [mul_assoc,hi,mul_one]
      _ = -(cfEval xs 0-y) * (((matProd xs).a : ℝ) *
          (((matProd xs).a : ℝ)*x + ((matProd xs).b : ℝ))) := by
        dsimp only [x]
        field_simp [ha.ne', hpos.ne']
        ring
      _ = _ := by rw [← hrec]; ring
  change cfEval xs x⁻¹ - y = 0
  linarith

private lemma word_for_fraction (q : ℕ) :
    ∀ p : ℕ, 0 < p → p < q → ∀ e : ℕ, e < 2 →
    ∃ xs : List ℕ, xs ≠ [] ∧ PositiveWord xs ∧ xs.length % 2 = e ∧
      cfEval xs 0 = (p : ℝ) / q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hp hpq e he
    let a := q / p
    let r := q % p
    have ha : 1 ≤ a := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hrp : r < p := Nat.mod_lt _ hp
    have hdecomp : p * a + r = q := Nat.div_add_mod q p
    have hpr : (0 : ℝ) < (p : ℝ) := by positivity
    have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hp.trans hpq
    have hdecR : (p : ℝ) * (a : ℝ) + (r : ℝ) = q := by exact_mod_cast hdecomp
    have hformula : 1/((a : ℝ)+(r : ℝ)/p) = (p : ℝ)/q := by
      have hpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hrnon : (0 : ℝ) ≤ (r : ℝ) := by positivity
      field_simp
      linarith
    by_cases hr : r = 0
    · have ha2 : 2 ≤ a := by
        by_contra! h
        have heq : a=1 := by omega
        simp [hr,heq] at hdecomp
        omega
      by_cases he0 : e=0
      · refine ⟨[a-1,1], by simp, ?_, by simp [he0], ?_⟩
        · intro d hd
          simp at hd
          omega
        · have hcast : ((a-1 : ℕ) : ℝ) + 1 = a := by exact_mod_cast Nat.sub_add_cancel ha
          simpa [cfEval, hr, hcast] using hformula
      · have he1 : e=1 := by omega
        refine ⟨[a], by simp, ?_, by simp [he1], by simpa [cfEval, hr] using hformula⟩
        intro d hd
        have hda : d = a := List.mem_singleton.mp hd
        simpa [hda] using ha
    · have hrpos : 0 < r := by omega
      obtain ⟨xs, _, hxs, hpar, hx⟩ := ih p hpq r hrpos hrp (1-e) (by omega)
      refine ⟨a :: xs, by simp, ?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ha
        · exact hxs d hd
      · simp only [List.length_cons]
        omega
      · rw [cfEval, hx]
        exact hformula

private lemma even_word_for_div (p q : ℤ) (hp : 0 < p) (hpq : p < q) :
    ∃ a : ℕ, ∃ xs : List ℕ, PositiveWord (a :: xs) ∧
      (a :: xs).length % 2 = 0 ∧ cfEval (a :: xs) 0 = (p : ℝ)/q := by
  have hp' : 0 < p.toNat := by omega
  have hpq' : p.toNat < q.toNat := by omega
  obtain ⟨l, hl, hpos, hpar, hval⟩ := word_for_fraction q.toNat p.toNat hp' hpq' 0 (by decide)
  cases l with
  | nil => cases hl rfl
  | cons a xs =>
    refine ⟨a, xs, hpos, hpar, ?_⟩
    rw [hval]
    have hpc := Int.toNat_of_nonneg hp.le
    have hqc := Int.toNat_of_nonneg (by omega : 0 ≤ q)
    have hpr : (p.toNat : ℝ) = (p : ℝ) := by exact_mod_cast hpc
    have hqr : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast hqc
    rw [hpr,hqr]

private lemma even_extension (ds : List ℕ) (hds : PositiveWord ds)
    (ho : ds.length % 2 = 1) (A : ℕ)
    (hmax : ∀ a ∈ ds, a ≤ A) (y : ℝ) (hpos : 0 < cfEval ds 0-y)
    (u d : ℤ) (hd : 0 < d)
    (hrat : 1 / (((matProd ds).a : ℝ)^2 * (cfEval ds 0-y)) = (u : ℝ)/d)
    (hbig : 1 < (u : ℝ)/d - cfEval ds.reverse 0) :
    ∃ a : ℕ, ∃ tail : List ℕ, PositiveWord (a :: tail) ∧
      (a :: tail).length % 2 = 0 ∧ cfEval (ds ++ a :: tail) 0 = y ∧
      (a : ℝ) + cfEval tail 0 = (u : ℝ)/d - cfEval ds.reverse 0 ∧
      ∀ v ∈ tail, (v : ℝ) ≤ 4*((A : ℝ)+1)*(d : ℝ)^2 := by
  let M := matProd ds
  have hM : 0 < M.a := matProd_pos_a ds hds
  have hMr : (0 : ℝ) < (M.a : ℝ) := by exact_mod_cast hM
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let p : ℤ := d * M.a
  let q : ℤ := u * M.a - M.b * d
  have hp : 0 < p := mul_pos hd hM
  have hrep : (u : ℝ)/d - cfEval ds.reverse 0 = (q : ℝ)/p := by
    rw [cfEval_reverse _ hds]
    change (u:ℝ)/d-(M.b:ℝ)/(M.a:ℝ) = (q:ℝ)/p
    dsimp only [p,q]
    push_cast
    field_simp [hMr.ne',hdr.ne'] <;> ring
  have hpq : p < q := by
    rw [hrep] at hbig
    have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    exact_mod_cast (one_lt_div hpr).mp hbig
  have hx : ((u : ℝ)/d - cfEval ds.reverse 0)⁻¹ = (p : ℝ)/q := by
    rw [hrep, inv_div]
  obtain ⟨a, tail, htail, hpar, hval⟩ := even_word_for_div p q hp hpq
  have hwhole : cfEval (ds ++ a :: tail) 0 = y := by
    rw [cfEval_append, hval, ← hx]
    have hbig' : 1 < 1 / (((matProd ds).a : ℝ)^2 * (cfEval ds 0-y)) -
        cfEval ds.reverse 0 := by rwa [hrat]
    simpa only [hrat] using odd_word_adjust ds hds ho y hpos hbig'
  have hZ : cfEval tail 0 = ((u-(a:ℤ)*d : ℤ) : ℝ)/d - cfEval ds.reverse 0 := by
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast htail a (by simp)
    have hz := (cfEval_bounds_zero tail fun v hv => htail v (by simp [hv])).1
    have hi := hval.trans hx.symm
    rw [cfEval, one_div, inv_inj] at hi
    push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hdr.ne']
    linarith
  refine ⟨a, tail, htail, hpar, hwhole, ?_, ?_⟩
  · push_cast at hZ
    rw [sub_div, mul_div_cancel_right₀ _ hdr.ne'] at hZ
    linarith
  have hrsep := cfEval_separated ds.reverse
    (fun v hv => hds v (List.mem_reverse.mp hv)) A (fun v hv => hmax v (List.mem_reverse.mp hv))
  have hsep := separated_translate_sub _ _ hrsep (u-(a:ℤ)*d) d hd
  rw [← hZ] at hsep
  exact separated_bounds_word tail (fun v hv => htail v (by simp [hv])) _ (by positivity) hsep

private lemma cf_den_is_Q (xs : List ℕ) (hx : PositiveWord xs)
    (w : ℕ) (hw : 4 ≤ w) (hR : cfEval xs 0 = R w) :
    (matProd xs).a = (Q w : ℤ) := by
  obtain ⟨p,hcop,hp⟩ := R_reduced_fraction w hw
  let A := (matProd xs).a
  let P := (matProd xs).c
  have hQ := Q_pos w hw
  have hQa : 0 < A := matProd_pos_a xs hx
  have hQar : (0:ℝ) < (A:ℝ) := by exact_mod_cast hQa
  have hQr : (0:ℝ) < (Q w:ℝ) := by exact_mod_cast hQ
  have hposP : 0 ≤ P := (matProd_nonneg xs).2.2.1
  have ha : A ≤ (Q w : ℤ) := by
    by_contra! hh
    apply cfEval_ne_of_den_lt xs hx (p:ℤ) (Q w:ℤ) (by exact_mod_cast hQ) hh
    simpa [hR] using hp
  have hP : (P:ℝ)/(A:ℝ) = (p:ℝ)/(Q w:ℝ) := by
    rw [← cfEval_zero_eq xs hx, hR, hp]
  have hp' : P * (Q w : ℤ) = (p:ℤ)*A := by
    exact_mod_cast (div_eq_div_iff hQar.ne' hQr.ne').mp hP
  have hPn : P.toNat * Q w = p * A.toNat := by
    have hcast1 := Int.toNat_of_nonneg hposP
    have hcast2 := Int.toNat_of_nonneg hQa.le
    apply Int.ofNat_inj.mp
    push_cast
    rwa [hcast1,hcast2]
  have hdiv : Q w ∣ p * A.toNat := ⟨P.toNat, by rw [← hPn, mul_comm]⟩
  have hle : Q w ≤ A.toNat := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hdiv)
  have hle' : (Q w:ℤ) ≤ A := by omega
  exact le_antisymm ha hle'

private lemma words_fit_C (xs : List ℕ) (hx : PositiveWord xs)
    (ho : xs.length % 2 = 1) (w : ℕ) (hw : 4 ≤ w) (hR : cfEval xs 0 = R w) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ cfEval xs z = C := by
  obtain ⟨s, hs1, hs2, hsc⟩ := R_error w hw
  have hpos := (R_above w hw).1
  have hQ := cf_den_is_Q xs hx w hw hR
  let v := 1 / (((Q w : ℕ):ℝ)^2*(R w-C)) - cfEval xs.reverse 0
  have hbd := cfEval_bounds_zero xs.reverse (fun a ha => hx a (List.mem_reverse.mp ha))
  have hi := (inverse_scaled_bounds w hw s hs1 hs2).1
  rw [← hsc] at hi
  have hlarge := radix_large w hw
  have hK : (2:ℝ) ≤ (peak w : ℝ) := by
    exact_mod_cast (show 2 ≤ radix 1 by decide).trans
      (radix_mono (show 1 ≤ D w from by unfold D; omega))
  have hv : 1 < v := by dsimp [v]; linarith [hbd.2]
  have hv' : 0 < v := by linarith
  refine ⟨v⁻¹, by positivity, ?_, ?_⟩
  · rw [← one_div, div_lt_one hv']
    exact hv
  · have h := odd_word_adjust xs hx ho C (by simpa [hR] using hpos)
    simp only [hR, hQ, Int.cast_natCast] at h
    exact h hv

private lemma word_terms (xs : List ℕ) (hx : PositiveWord xs)
    (hz : ∃ z : ℝ, 0 < z ∧ z < 1 ∧ cfEval xs z = C)
    (i : ℕ) (hi : i < xs.length) : t (i+1) = xs[i] := by
  obtain ⟨z,hz0,hz1,hze⟩ := hz
  have hg := of_s_get?_cfEval xs z hx hz0 hz1 i hi
  rw [hze] at hg
  have hd := GenContFract.partDen_eq_s_b hg
  simp [t, hd]

private noncomputable def recordCount (i : ℕ) : ℕ := by
  classical
  exact Nat.count IsRecord i

private lemma recordCount_succ_pos (i : ℕ) (hi : IsRecord i) :
    recordCount (i+1) = recordCount i + 1 := by
  classical
  unfold recordCount
  rw [Nat.count_succ, if_pos hi]

private lemma recordCount_succ_neg (i : ℕ) (hi : ¬IsRecord i) :
    recordCount (i+1) = recordCount i := by
  classical
  unfold recordCount
  rw [Nat.count_succ, if_neg hi, add_zero]

private lemma recordCount_stable {i j : ℕ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → ¬IsRecord k) : recordCount j = recordCount i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show i+(d+1)=i+d+1 by omega, recordCount_succ_neg _ (h (i+d) (by omega) (by omega))]
    exact ih (by omega) (fun k hk hlt => h k hk (by omega))

private lemma rank_of_record (i : ℕ) (hi : IsRecord i) :
    Nat.nth IsRecord (recordCount i) = i := by
  classical
  exact Nat.nth_count hi

private lemma peak_growth (w : ℕ) (hw : 8 ≤ w) : 2*peak (w-1) ≤ peak w := by
  have h1 := radix_large (w-1) (by omega)
  have hr : radix w = 2*radix (w-1) := by
    conv_lhs => rw [show w=(w-1)+1 by omega,radix_succ]
  have he : D (w-1)+1 ≤ D w := by unfold D; omega
  simpa [peak,radix_succ] using radix_mono he

private def PrefixInvariant (w : ℕ) : Prop :=
  ∃ xs : List ℕ, PositiveWord xs ∧ xs.length%2=1 ∧ cfEval xs 0=R w ∧
    (∀ d∈xs, d < 2*peak (w-1)) ∧ recordCount (xs.length+1)=w-1

private lemma step_invariant (w : ℕ) (hw : 8 ≤ w) (h : PrefixInvariant w) :
    PrefixInvariant (w+1) ∧ (a w : ℤ) = 2^w - 2*w + 1 := by
  obtain ⟨xs,hxs,hodd,hr,hmax,hc⟩ := h
  have hQ := cf_den_is_Q xs hxs w (by omega) hr
  have hprev := words_fit_C xs hxs hodd w (by omega) hr
  obtain ⟨s,hs1,hs2,hs⟩ := gap_for_R w (by omega)
  have hb := inverse_scaled_bounds w (by omega) s hs1 hs2
  rw [← hs] at hb
  obtain ⟨u,hu⟩ := R_inverse_rat w (by omega)
  have hpos : 0 < cfEval xs 0 - R (w+1) := by
    rw [hr,hs]
    have hi : 0 < invRadix (radix w-1) := by unfold invRadix; positivity
    exact mul_pos hi (by linarith)
  have hK : (2:ℝ) ≤ (peak w : ℝ) := by
    have hv := radix_large w (by omega)
    exact_mod_cast (show 2 ≤ radix 1 by decide).trans
      (radix_mono (show 1 ≤ D w from by unfold D; omega))
  have hbig : 1 < (u:ℝ)/(differenceDen w:ℝ) - cfEval xs.reverse 0 := by
    rw [hu] at hb
    have hx := (cfEval_bounds_zero xs.reverse fun a ha => hxs a (List.mem_reverse.mp ha)).2
    linarith [hb.1]
  obtain ⟨x,ys,hys,hypar,hr',hyval,hybound⟩ :=
    even_extension xs hxs hodd (2*peak (w-1)) (fun d hd => (hmax d hd).le)
      (R (w+1)) hpos u (differenceDen w : ℤ)
      (by exact_mod_cast differenceDen_pos w (by omega))
      (by simpa [hr,hQ] using hu) (by simpa using hbig)
  let zs := xs ++ x :: ys
  have hpz : PositiveWord zs := hxs.append hys
  have hpar : zs.length%2=1 := by
    change (xs++x::ys).length%2=1
    rw [List.length_append]
    omega
  have hz := words_fit_C zs hpz hpar (w+1) (by omega) hr'
  have hx : t (xs.length+1) = x := by
    simpa [zs] using word_terms zs hpz hz xs.length (by simp [zs])
  have hyf := (cfEval_bounds_zero ys (fun d hd => hys d (by simp [hd])))
  have hxf := (cfEval_bounds_zero xs.reverse (fun d hd => hxs d (List.mem_reverse.mp hd)))
  rw [hu] at hb
  push_cast at hyval
  have hxlo : peak w ≤ x := by
    have hh : (peak w : ℝ) ≤ (x : ℝ) := by
      linarith [hb.1, hyf.2, hxf.2]
    exact_mod_cast hh
  have hxup : x < 2*peak w := by
    have hh : (x : ℝ) < 2*(peak w : ℝ) := by
      linarith [hb.2, hyf.1, hxf.1]
    exact_mod_cast hh
  have hnb := extension_bound w hw
  have hySmall : ∀ d∈ys, d < peak w := by
    intro d hd
    have hh : (d:ℝ) < (peak w:ℝ) := by
      have hy := hybound d hd
      push_cast at hy
      exact hy.trans_lt hnb
    exact_mod_cast hh
  have hrec : IsRecord (xs.length+1) := by
    intro i hi
    rw [hx]
    cases i with
    | zero =>
      rw [initial_terms.1]
      exact (radix_pos _).trans_le hxlo
    | succ i =>
      have hii : i < xs.length := by omega
      rw [word_terms xs hxs hprev i hii]
      exact (hmax _ (List.getElem_mem _)).trans_le ((peak_growth w hw).trans hxlo)
  have hnorec : ∀ i, xs.length+2 ≤ i → i < zs.length+1 → ¬IsRecord i := by
    intro i hil hir hi
    have hlt := hi _ (by omega : xs.length+1 < i)
    rw [hx] at hlt
    have helem : zs[i-1] ∈ x :: ys := by
      have hi' : i-1 < (xs ++ (x :: ys)).length := by simpa [zs] using (show i-1 < zs.length by omega)
      have hp' : xs.length ≤ i-1 := by omega
      change (xs ++ (x :: ys))[i-1]'hi' ∈ x :: ys
      rw [List.getElem_append_right hp']
      exact List.getElem_mem _
    have hterm : t i = zs[i-1] := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using
        word_terms zs hpz hz (i-1) (by omega)
    rw [hterm] at hlt
    rcases List.mem_cons.mp helem with h | h
    · omega
    · exact (not_lt_of_ge ((hySmall _ h).le.trans hxlo)) hlt
  have hcount : recordCount (zs.length+1) = w := by
    have hle : xs.length+2 ≤ zs.length+1 := by simp [zs] <;> omega
    rw [recordCount_stable hle hnorec, show xs.length+2=xs.length+1+1 by omega,
      recordCount_succ_pos _ hrec, hc] <;> omega
  refine ⟨⟨zs,hpz,hpar,hr',?_,by simpa using hcount⟩,?_⟩
  · intro d hd
    have hcases : d∈xs ∨ d=x ∨ d∈ys := by simpa [zs] using hd
    rw [Nat.add_sub_cancel]
    rcases hcases with hh | rfl | hh
    · have hz1 := (hmax _ hh).trans_le (peak_growth w hw)
      have hz2 := radix_pos (D w)
      omega
    · exact hxup
    · have hz1 := hySmall _ hh
      omega
  · have hN := rank_of_record _ hrec
    rw [hc] at hN
    unfold a
    rw [hN,hx]
    have hup : x < radix (D w+1) := by simpa [radix_succ,peak] using hxup
    have hlen := binary_length (w:=D w) hxlo hup
    rw [hlen]
    have hlarge := radix_large w (by omega)
    unfold D
    push_cast [Nat.cast_sub (by omega : 2*w≤radix w)]
    simp [radix]

private def scanRecords (i high : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x::xs =>
    if high < x then (i,x) :: scanRecords (i+1) x xs else scanRecords (i+1) high xs

private lemma scanRecords_append (xs ys : List ℕ) (i high : ℕ) :
    scanRecords i high (xs ++ ys) =
      scanRecords i high xs ++ scanRecords (i+xs.length) (xs.foldl max high) ys := by
  induction xs generalizing i high with
  | nil => simp [scanRecords]
  | cons x xs ih =>
    simp only [List.cons_append, scanRecords, List.length_cons, List.foldl_cons]
    have hi : i+1+xs.length = i+(xs.length+1) := by omega
    by_cases h : high < x
    · simp only [if_pos h, max_eq_right h.le, List.cons_append, ih, hi]
    · simp only [if_neg h, max_eq_left (not_lt.mp h), ih, hi]

private lemma scanRecords_correct (xs : List ℕ) (start high : ℕ)
    (hupper : ∀ i < start, t i ≤ high)
    (hsome : ∃ i < start, t i = high)
    (hterms : ∀ i (hi : i < xs.length), t (start+i) = xs[i]) :
    let rs := scanRecords start high xs
    recordCount (start+xs.length) = recordCount start + rs.length ∧
    ∀ j (hj : j < rs.length), IsRecord rs[j].1 ∧
      recordCount rs[j].1 = recordCount start + j ∧ t rs[j].1 = rs[j].2 := by
  induction xs generalizing start high with
  | nil => simp [scanRecords]
  | cons x xs ih =>
    have ht : t start = x := by
      have hh := hterms 0 (by simp)
      change t (start+0) = x at hh
      simpa only [Nat.add_zero] using hh
    have htail : ∀ i (hi : i < xs.length), t (start+1+i) = xs[i] := by
      intro i hi
      have hh := hterms (i+1) (by simp [hi])
      change t (start+(i+1)) = xs[i] at hh
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hh
    have hrec : IsRecord start ↔ high < x := by
      constructor
      · intro h
        obtain ⟨i,hi,he⟩ := hsome
        simpa [he,ht] using h i hi
      · intro h i hi
        rw [ht]
        exact (hupper i hi).trans_lt h
    classical
    by_cases hx : high < x
    · have hR := hrec.mpr hx
      have hcount : recordCount (start+1) = recordCount start+1 := by
        exact recordCount_succ_pos _ hR
      have hupper' (i : ℕ) (hi : i < start+1) : t i ≤ x := by
        by_cases h : i = start
        · simp [h,ht]
        · exact (hupper i (by omega)).trans hx.le
      obtain ⟨hc,hi⟩ := ih (start+1) x hupper' ⟨start,by omega,ht⟩ htail
      simp only [scanRecords, if_pos hx, List.length_cons]
      constructor
      · rw [show start+(xs.length+1)=start+1+xs.length by omega,hc,hcount]
        omega
      · intro j hj
        cases j with
        | zero => simpa [ht] using hR
        | succ j =>
          have hj' : j < (scanRecords (start+1) x xs).length := by omega
          simpa [hcount, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hi j hj'
    · have hR : ¬IsRecord start := fun h => hx (hrec.mp h)
      have hcount : recordCount (start+1) = recordCount start := by
        exact recordCount_succ_neg _ hR
      have hupper' (i : ℕ) (hi : i < start+1) : t i ≤ high := by
        by_cases h : i = start
        · simpa [h,ht] using (not_lt.mp hx)
        · exact hupper i (by omega)
      obtain ⟨i,hi,he⟩ := hsome
      obtain ⟨hc,hs⟩ := ih (start+1) high hupper' ⟨i,by omega,he⟩ htail
      simp only [scanRecords, if_neg hx, List.length_cons]
      rw [show start+(xs.length+1)=start+1+xs.length by omega,hc,hcount]
      exact ⟨rfl,fun j hj => by simpa only [hcount] using hs j hj⟩

private def seedBlock0 : List ℕ :=
  [1, 6, 3, 1, 6, 5, 3, 3, 1, 6, 4, 1, 3, 298, 1, 6, 1, 1, 3, 285, 7, 2, 4, 1, 2]

private def seedBlock1 : List ℕ :=
  [1, 2, 1, 1, 4534532, 1, 4, 5, 1, 2, 1, 7, 1, 16, 1, 4, 1, 5, 5, 1, 5, 1, 4, 1, 2]

private def seedBlock2 : List ℕ :=
  [1, 5, 3, 2, 38, 2, 12, 1, 15, 2, 6, 3, 30, 4682854730443938, 1, 1, 68, 1, 6, 5, 4, 4, 1, 2, 1]

private def seedBlock3 : List ℕ :=
  [1, 1, 1, 2, 22, 1, 2, 7, 1, 2, 1, 4, 1, 1, 2, 3, 1, 1, 1, 1, 5, 13, 1, 3, 5]

private def seedBlock4 : List ℕ :=
  [4, 1, 2, 5, 2, 3, 2, 1, 2, 1, 12, 2, 2, 5, 132, 3, 3, 2, 2, 1, 1, 13, 4, 3, 2]

private def seedBlock5 : List ℕ :=
  [1, 1, 1, 9, 1, 11, 1, 18, 15, 1, 9, 14, 1, 3, 6, 1, 1, 7, 2, 4, 14, 1, 1, 1, 2]

private def seedBlock6 : List ℕ :=
  [1, 21178658483534445867705807931242133, 2, 1, 1, 3, 7, 1, 2, 1, 8, 1, 3, 1, 2, 1, 6, 1, 2, 2, 2, 1, 8, 8, 1]

private def seedBlock7 : List ℕ :=
  [4, 1, 55, 1, 1, 2, 3, 78, 56, 3, 1, 2, 1, 1, 12, 2, 4, 919, 1, 1, 6, 1, 3, 1, 3]

private def seedBlock8 : List ℕ :=
  [2, 2, 3, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 4, 1, 5, 4, 10, 1, 1]

private def seedBlock9 : List ℕ :=
  [6, 1, 8, 4, 28, 2, 2, 9, 1, 2, 1, 4, 1, 3, 10, 8, 2, 12, 4, 3, 1, 3, 2, 1, 3]

private def seedBlock10 : List ℕ :=
  [102, 1, 1, 4, 1, 3, 3, 10, 2, 31, 1, 14, 6, 23, 2, 10, 1, 2, 1, 1, 1, 1, 7, 1, 1]

private def seedBlock11 : List ℕ :=
  [1, 422, 1, 1, 4, 10, 9, 16, 1, 3, 2, 1, 1, 7, 2, 1, 8, 2, 55, 2, 1, 1, 2, 4, 1]

private def seedBlock12 : List ℕ :=
  [34, 5, 9, 1, 1, 1, 55, 2, 1, 21, 2, 1, 4, 2, 1, 4, 1, 11, 1, 1, 42, 1, 3, 2, 2]

private def seedBlock13 : List ℕ :=
  [26, 1, 9, 1, 7, 2, 1, 1, 4, 2, 1, 3, 7, 1, 43, 15]

private def seed : List ℕ :=
  seedBlock0 ++ (seedBlock1 ++ (seedBlock2 ++ (seedBlock3 ++ (seedBlock4 ++ (seedBlock5 ++ (seedBlock6 ++ (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13)))))))))))))

private lemma seed_scan_0 :
    seedBlock0.length = 25 ∧ seedBlock0.foldl max 0 = 298 ∧
      scanRecords 1 0 seedBlock0 = [(1,1), (2,6), (14,298)] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_1 :
    seedBlock1.length = 25 ∧ seedBlock1.foldl max 298 = 4534532 ∧
      scanRecords 26 298 seedBlock1 = [(30,4534532)] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_2 :
    seedBlock2.length = 25 ∧ seedBlock2.foldl max 4534532 = 4682854730443938 ∧
      scanRecords 51 4534532 seedBlock2 = [(64,4682854730443938)] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_3 :
    seedBlock3.length = 25 ∧ seedBlock3.foldl max 4682854730443938 = 4682854730443938 ∧
      scanRecords 76 4682854730443938 seedBlock3 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_4 :
    seedBlock4.length = 25 ∧ seedBlock4.foldl max 4682854730443938 = 4682854730443938 ∧
      scanRecords 101 4682854730443938 seedBlock4 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_5 :
    seedBlock5.length = 25 ∧ seedBlock5.foldl max 4682854730443938 = 4682854730443938 ∧
      scanRecords 126 4682854730443938 seedBlock5 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_6 :
    seedBlock6.length = 25 ∧ seedBlock6.foldl max 4682854730443938 = 21178658483534445867705807931242133 ∧
      scanRecords 151 4682854730443938 seedBlock6 = [(152,21178658483534445867705807931242133)] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_7 :
    seedBlock7.length = 25 ∧ seedBlock7.foldl max 21178658483534445867705807931242133 = 21178658483534445867705807931242133 ∧
      scanRecords 176 21178658483534445867705807931242133 seedBlock7 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_8 :
    seedBlock8.length = 25 ∧ seedBlock8.foldl max 21178658483534445867705807931242133 = 21178658483534445867705807931242133 ∧
      scanRecords 201 21178658483534445867705807931242133 seedBlock8 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_9 :
    seedBlock9.length = 25 ∧ seedBlock9.foldl max 21178658483534445867705807931242133 = 21178658483534445867705807931242133 ∧
      scanRecords 226 21178658483534445867705807931242133 seedBlock9 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_10 :
    seedBlock10.length = 25 ∧ seedBlock10.foldl max 21178658483534445867705807931242133 = 21178658483534445867705807931242133 ∧
      scanRecords 251 21178658483534445867705807931242133 seedBlock10 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_11 :
    seedBlock11.length = 25 ∧ seedBlock11.foldl max 21178658483534445867705807931242133 = 21178658483534445867705807931242133 ∧
      scanRecords 276 21178658483534445867705807931242133 seedBlock11 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_12 :
    seedBlock12.length = 25 ∧ seedBlock12.foldl max 21178658483534445867705807931242133 = 21178658483534445867705807931242133 ∧
      scanRecords 301 21178658483534445867705807931242133 seedBlock12 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_scan_13 :
    seedBlock13.length = 16 ∧ seedBlock13.foldl max 21178658483534445867705807931242133 = 21178658483534445867705807931242133 ∧
      scanRecords 326 21178658483534445867705807931242133 seedBlock13 = [] :=
  ⟨rfl,rfl,rfl⟩

private lemma seed_length : seed.length = 341 := by
  simp only [seed, List.length_append, seed_scan_0.1, seed_scan_1.1, seed_scan_2.1, seed_scan_3.1, seed_scan_4.1, seed_scan_5.1, seed_scan_6.1, seed_scan_7.1, seed_scan_8.1, seed_scan_9.1, seed_scan_10.1, seed_scan_11.1, seed_scan_12.1, seed_scan_13.1] <;> rfl

private lemma seed_records : scanRecords 1 0 seed = [(1,1), (2,6), (14,298), (30,4534532), (64,4682854730443938), (152,21178658483534445867705807931242133)] := by
  unfold seed
  rw [scanRecords_append, seed_scan_0.1, seed_scan_0.2.1, seed_scan_0.2.2]
  rw [scanRecords_append, seed_scan_1.1, seed_scan_1.2.1, seed_scan_1.2.2]
  rw [scanRecords_append, seed_scan_2.1, seed_scan_2.2.1, seed_scan_2.2.2]
  rw [scanRecords_append, seed_scan_3.1, seed_scan_3.2.1, seed_scan_3.2.2]
  rw [scanRecords_append, seed_scan_4.1, seed_scan_4.2.1, seed_scan_4.2.2]
  rw [scanRecords_append, seed_scan_5.1, seed_scan_5.2.1, seed_scan_5.2.2]
  rw [scanRecords_append, seed_scan_6.1, seed_scan_6.2.1, seed_scan_6.2.2]
  rw [scanRecords_append, seed_scan_7.1, seed_scan_7.2.1, seed_scan_7.2.2]
  rw [scanRecords_append, seed_scan_8.1, seed_scan_8.2.1, seed_scan_8.2.2]
  rw [scanRecords_append, seed_scan_9.1, seed_scan_9.2.1, seed_scan_9.2.2]
  rw [scanRecords_append, seed_scan_10.1, seed_scan_10.2.1, seed_scan_10.2.2]
  rw [scanRecords_append, seed_scan_11.1, seed_scan_11.2.1, seed_scan_11.2.2]
  rw [scanRecords_append, seed_scan_12.1, seed_scan_12.2.1, seed_scan_12.2.2]
  rw [seed_scan_13.2.2] <;> rfl

private lemma seed_matrix_0 : matProd seedBlock0 = ⟨1926643866944123, 683916744014983, 1661229650336816, 589700459442749⟩ := by
  have hsplit : seedBlock0 = [1, 6, 3, 1, 6] ++ ([5, 3, 3, 1, 6] ++ ([4, 1, 3, 298, 1] ++ ([6, 1, 1, 3, 285] ++ ([7, 2, 4, 1, 2])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [1, 6, 3, 1, 6] = ⟨196, 29, 169, 25⟩ by rfl,
    show matProd [5, 3, 3, 1, 6] = ⟨467, 69, 88, 13⟩ by rfl,
    show matProd [4, 1, 3, 298, 1] = ⟨5686, 5667, 1197, 1193⟩ by rfl,
    show matProd [6, 1, 1, 3, 285] = ⟨13123, 46, 1997, 7⟩ by rfl,
    show matProd [7, 2, 4, 1, 2] = ⟨231, 82, 31, 11⟩ by rfl] <;> rfl

private lemma seed_matrix_1 : matProd seedBlock1 = ⟨14304141225409100, 5055950492697587, 10217243796812423, 3611393231824563⟩ := by
  have hsplit : seedBlock1 = [1, 2, 1, 1, 4534532] ++ ([1, 4, 5, 1, 2] ++ ([1, 7, 1, 16, 1] ++ ([4, 1, 5, 5, 1] ++ ([5, 1, 4, 1, 2])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [1, 2, 1, 1, 4534532] = ⟨31741728, 7, 22672663, 5⟩ by rfl,
    show matProd [1, 4, 5, 1, 2] = ⟨88, 31, 71, 25⟩ by rfl,
    show matProd [1, 7, 1, 16, 1] = ⟨161, 152, 143, 135⟩ by rfl,
    show matProd [4, 1, 5, 5, 1] = ⟨179, 150, 37, 31⟩ by rfl,
    show matProd [5, 1, 4, 1, 2] = ⟨99, 35, 17, 6⟩ by rfl] <;> rfl

private lemma seed_matrix_2 : matProd seedBlock2 = ⟨1843318624018547531001786918415, 1359393956651036538489674590198, 1550087856348913980120028925097, 1143144780691843761695718378827⟩ := by
  have hsplit : seedBlock2 = [1, 5, 3, 2, 38] ++ ([2, 12, 1, 15, 2] ++ ([6, 3, 30, 4682854730443938, 1] ++ ([1, 68, 1, 6, 5] ++ ([4, 4, 1, 2, 1])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [1, 5, 3, 2, 38] = ⟨1691, 44, 1422, 37⟩ by rfl,
    show matProd [2, 12, 1, 15, 2] = ⟨887, 430, 427, 207⟩ by rfl,
    show matProd [6, 3, 30, 4682854730443938, 1] = ⟨2697324324735708883, 2697324324735708307, 426139780470398452, 426139780470398361⟩ by rfl,
    show matProd [1, 68, 1, 6, 5] = ⟨2515, 489, 2479, 482⟩ by rfl,
    show matProd [4, 4, 1, 2, 1] = ⟨80, 59, 19, 14⟩ by rfl] <;> rfl

private lemma seed_matrix_3 : matProd seedBlock3 = ⟨15667447394, 2981727151, 9802772677, 1865600229⟩ := by
  have hsplit : seedBlock3 = [1, 1, 1, 2, 22] ++ ([1, 2, 7, 1, 2] ++ ([1, 4, 1, 1, 2] ++ ([3, 1, 1, 1, 1] ++ ([5, 13, 1, 3, 5])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [1, 1, 1, 2, 22] = ⟨179, 8, 112, 5⟩ by rfl,
    show matProd [1, 2, 7, 1, 2] = ⟨72, 25, 49, 17⟩ by rfl,
    show matProd [1, 4, 1, 1, 2] = ⟨28, 11, 23, 9⟩ by rfl,
    show matProd [3, 1, 1, 1, 1] = ⟨18, 11, 5, 3⟩ by rfl,
    show matProd [5, 13, 1, 3, 5] = ⟨1466, 279, 289, 55⟩ by rfl] <;> rfl

private lemma seed_matrix_4 : matProd seedBlock4 = ⟨18128367273737, 7854168163830, 3868682498167, 1676118011857⟩ := by
  have hsplit : seedBlock4 = [4, 1, 2, 5, 2] ++ ([3, 2, 1, 2, 1] ++ ([12, 2, 2, 5, 132] ++ ([3, 3, 2, 2, 1] ++ ([1, 13, 4, 3, 2])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [4, 1, 2, 5, 2] = ⟨164, 75, 35, 16⟩ by rfl,
    show matProd [3, 2, 1, 2, 1] = ⟨37, 27, 11, 8⟩ by rfl,
    show matProd [12, 2, 2, 5, 132] = ⟨44282, 335, 3569, 27⟩ by rfl,
    show matProd [3, 3, 2, 2, 1] = ⟨79, 56, 24, 17⟩ by rfl,
    show matProd [1, 13, 4, 3, 2] = ⟨427, 185, 397, 172⟩ by rfl] <;> rfl

private lemma seed_matrix_5 : matProd seedBlock5 = ⟨8536535052836, 3210183433895, 5601452568063, 2106438985894⟩ := by
  have hsplit : seedBlock5 = [1, 1, 1, 9, 1] ++ ([11, 1, 18, 15, 1] ++ ([9, 14, 1, 3, 6] ++ ([1, 1, 7, 2, 4] ++ ([14, 1, 1, 1, 2])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [1, 1, 1, 9, 1] = ⟨32, 29, 21, 19⟩ by rfl,
    show matProd [11, 1, 18, 15, 1] = ⟨3644, 3417, 305, 286⟩ by rfl,
    show matProd [9, 14, 1, 3, 6] = ⟨3346, 535, 369, 59⟩ by rfl,
    show matProd [1, 1, 7, 2, 4] = ⟨143, 32, 76, 17⟩ by rfl,
    show matProd [14, 1, 1, 1, 2] = ⟨117, 44, 8, 3⟩ by rfl] <;> rfl

private lemma seed_matrix_6 : matProd seedBlock6 = ⟨31440626723218634298251416702090463957325779, 27991236293699337454472227202407498000135130, 31440626723218634298251416702090462472782896, 27991236293699337454472227202407496678463301⟩ := by
  have hsplit : seedBlock6 = [1, 21178658483534445867705807931242133, 2, 1, 1] ++ ([3, 7, 1, 2, 1] ++ ([8, 1, 3, 1, 2] ++ ([1, 6, 1, 2, 2] ++ ([2, 1, 8, 8, 1])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [1, 21178658483534445867705807931242133, 2, 1, 1] = ⟨105893292417672229338529039656210672, 63535975450603337603117423793726403, 105893292417672229338529039656210667, 63535975450603337603117423793726400⟩ by rfl,
    show matProd [3, 7, 1, 2, 1] = ⟨97, 72, 31, 23⟩ by rfl,
    show matProd [8, 1, 3, 1, 2] = ⟨123, 44, 14, 5⟩ by rfl,
    show matProd [1, 6, 1, 2, 2] = ⟨54, 23, 47, 20⟩ by rfl,
    show matProd [2, 1, 8, 8, 1] = ⟨237, 211, 82, 73⟩ by rfl] <;> rfl

private lemma seed_matrix_7 : matProd seedBlock7 = ⟨16395743595540033, 4320899704404530, 3290779323018611, 867245045717813⟩ := by
  have hsplit : seedBlock7 = [4, 1, 55, 1, 1] ++ ([2, 3, 78, 56, 3] ++ ([1, 2, 1, 1, 12] ++ ([2, 4, 919, 1, 1] ++ ([6, 1, 3, 1, 3])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [4, 1, 55, 1, 1] = ⟨563, 284, 113, 57⟩ by rfl,
    show matProd [2, 3, 78, 56, 3] = ⟨92633, 30695, 39724, 13163⟩ by rfl,
    show matProd [1, 2, 1, 1, 12] = ⟨88, 7, 63, 5⟩ by rfl,
    show matProd [2, 4, 919, 1, 1] = ⟨16555, 8282, 7358, 3681⟩ by rfl,
    show matProd [6, 1, 3, 1, 3] = ⟨129, 34, 19, 5⟩ by rfl] <;> rfl

private lemma seed_matrix_8 : matProd seedBlock8 = ⟨1752974769, 917293367, 719811374, 376661553⟩ := by
  have hsplit : seedBlock8 = [2, 2, 3, 2, 1] ++ ([2, 1, 3, 1, 2] ++ ([1, 1, 1, 3, 1] ++ ([3, 1, 2, 4, 1] ++ ([5, 4, 10, 1, 1])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [2, 2, 3, 2, 1] = ⟨56, 39, 23, 16⟩ by rfl,
    show matProd [2, 1, 3, 1, 2] = ⟨39, 14, 14, 5⟩ by rfl,
    show matProd [1, 1, 1, 3, 1] = ⟨14, 11, 9, 7⟩ by rfl,
    show matProd [3, 1, 2, 4, 1] = ⟨59, 48, 16, 13⟩ by rfl,
    show matProd [5, 4, 10, 1, 1] = ⟨451, 236, 86, 45⟩ by rfl] <;> rfl

private lemma seed_matrix_9 : matProd seedBlock9 = ⟨56397920804521, 15268341578073, 8183258000845, 2215414621604⟩ := by
  have hsplit : seedBlock9 = [6, 1, 8, 4, 28] ++ ([2, 2, 9, 1, 2] ++ ([1, 4, 1, 3, 10] ++ ([8, 2, 12, 4, 3] ++ ([1, 3, 2, 1, 3])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [6, 1, 8, 4, 28] = ⟨7202, 255, 1045, 37⟩ by rfl,
    show matProd [2, 2, 9, 1, 2] = ⟨151, 52, 61, 21⟩ by rfl,
    show matProd [1, 4, 1, 3, 10] = ⟨236, 23, 195, 19⟩ by rfl,
    show matProd [8, 2, 12, 4, 3] = ⟨2807, 865, 331, 102⟩ by rfl,
    show matProd [1, 3, 2, 1, 3] = ⟨48, 13, 37, 10⟩ by rfl] <;> rfl

private lemma seed_matrix_10 : matProd seedBlock10 = ⟨138770460081613, 73662256595723, 1353231697380, 718323629303⟩ := by
  have hsplit : seedBlock10 = [102, 1, 1, 4, 1] ++ ([3, 3, 10, 2, 31] ++ ([1, 14, 6, 23, 2] ++ ([10, 1, 2, 1, 1] ++ ([1, 1, 7, 1, 1])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [102, 1, 1, 4, 1] = ⟨1128, 923, 11, 9⟩ by rfl,
    show matProd [3, 3, 10, 2, 31] = ⟨6799, 216, 2046, 65⟩ by rfl,
    show matProd [1, 14, 6, 23, 2] = ⟨4307, 2108, 4023, 1969⟩ by rfl,
    show matProd [10, 1, 2, 1, 1] = ⟨75, 43, 7, 4⟩ by rfl,
    show matProd [1, 1, 7, 1, 1] = ⟨32, 17, 17, 9⟩ by rfl] <;> rfl

private lemma seed_matrix_11 : matProd seedBlock11 = ⟨224730738725757, 182995851169732, 224200155736741, 182563803083023⟩ := by
  have hsplit : seedBlock11 = [1, 422, 1, 1, 4] ++ ([10, 9, 16, 1, 3] ++ ([2, 1, 1, 7, 2] ++ ([1, 8, 2, 55, 2] ++ ([1, 1, 2, 4, 1])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [1, 422, 1, 1, 4] = ⟨3812, 847, 3803, 845⟩ by rfl,
    show matProd [10, 9, 16, 1, 3] = ⟨6137, 1557, 607, 154⟩ by rfl,
    show matProd [2, 1, 1, 7, 2] = ⟨81, 38, 32, 15⟩ by rfl,
    show matProd [1, 8, 2, 55, 2] = ⟨2127, 1054, 1903, 943⟩ by rfl,
    show matProd [1, 1, 2, 4, 1] = ⟨27, 22, 16, 13⟩ by rfl] <;> rfl

private lemma seed_matrix_12 : matProd seedBlock12 = ⟨112519204286541, 46035953438200, 3290425337179, 1346240124739⟩ := by
  have hsplit : seedBlock12 = [34, 5, 9, 1, 1] ++ ([1, 55, 2, 1, 21] ++ ([2, 1, 4, 2, 1] ++ ([4, 1, 11, 1, 1] ++ ([42, 1, 3, 2, 2])))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [34, 5, 9, 1, 1] = ⟨3317, 1744, 97, 51⟩ by rfl,
    show matProd [1, 55, 2, 1, 21] = ⟨3662, 169, 3597, 166⟩ by rfl,
    show matProd [2, 1, 4, 2, 1] = ⟨45, 31, 16, 11⟩ by rfl,
    show matProd [4, 1, 11, 1, 1] = ⟨123, 64, 25, 13⟩ by rfl,
    show matProd [42, 1, 3, 2, 2] = ⟨941, 385, 22, 9⟩ by rfl] <;> rfl

private lemma seed_matrix_13 : matProd seedBlock13 = ⟨3657125543, 243438507, 135911721, 9047036⟩ := by
  have hsplit : seedBlock13 = [26, 1, 9, 1, 7] ++ ([2, 1, 1, 4, 2] ++ ([1, 3, 7, 1, 43] ++ ([15]))) := by rfl
  simp only [hsplit, matProd_append,
    show matProd [26, 1, 9, 1, 7] = ⟨2341, 296, 87, 11⟩ by rfl,
    show matProd [2, 1, 1, 4, 2] = ⟨51, 23, 20, 9⟩ by rfl,
    show matProd [1, 3, 7, 1, 43] = ⟨1448, 33, 1097, 25⟩ by rfl,
    show matProd [15] = ⟨15, 1, 1, 0⟩ by rfl] <;> rfl

private lemma seed_matrix : matProd seed = ⟨788691319936356238344237431541204911371711041117290602650912959161280962487747320575510691672521384599456755379538656525244585877879420357841131094215256277943513162623091914909421876548396006834083800957589167035365682552104602828800, 52499657217582671804266837430988113756777780014983256375218815196669212613722403357652750689930389034318642129282661419485859527174769151626518948551980495257157313736587081164612157340790412236993098308433811689132839779283534602241, 680041302972965900813166892524487266919252488746189635436826404954064834791813043373470368538564199919175112129352238171504292221587312332743412646966831460037210631207142875201328336383398702322684424628346228898059618481404555304961, 45267311047318202587284591939828076583065681364593615765324129398295042971374420877789511564638165166515174983304004489352720528978135656573563067438850911553084647437477165765649528240049459505208157785903358188384483082510616170952⟩ := by
  have h12 : matProd (seedBlock12 ++ (seedBlock13)) = ⟨417753681734005811358963, 27807996028393260409487, 12216468360164240629016, 813195714350985575357⟩ := by
    rw [matProd_append, seed_matrix_12, seed_matrix_13] <;> rfl
  have h11 : matProd (seedBlock11 ++ (seedBlock12 ++ (seedBlock13))) = ⟨96117656527344259798598348642201053703, 6398122931858970992668203533897550983, 95890725428436042238479629563269554951, 6383017142555175737944706815924726078⟩ := by
    rw [matProd_append, seed_matrix_11, h12] <;> rfl
  have h10 : matProd (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13)))) = ⟨20401818639925491860179051185370153178712226515937512, 1358057909522586037164898294852445465386980569739973, 198950033396937556530815032026673549777023136727293, 13243214794868915758195989653284827676155266588174⟩ := by
    rw [matProd_append, seed_matrix_10, h11] <;> rfl
  have h9 : matProd (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13))))) = ⟨1153657788989591703527213096304868518928370181715156744851872538141, 76793844356288001506374070701112227080171073840800663625692326635, 167394102429915116999016274610084175336074135941395852956597435612, 11142677465405132316349762013121374539003852128003181799775588281⟩ := by
    rw [matProd_append, seed_matrix_9, h10] <;> rfl
  have h8 : matProd (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13)))))) = ⟨2175882495992959979091159436933682370891277647557913635243897368341260350033, 144838775700722412979652720961536678139489348991025639714123977966745904442, 893466920802692977441950074708910506441985129047835932099585429845574041170, 59474100819539412816463978240383438814133798831918216190166223469806206883⟩ := by
    rw [matProd_append, seed_matrix_8, h9] <;> rfl
  have h7 : matProd (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13))))))) = ⟨39535792452315816796337891560774866633680346427560031543560323165954941719935420519798871189, 2631721053731851922301595480450257444558205702088743708157069510772824234579077407505906576, 7935203887710643480057596216973770999696685686731383155702618016853027460109587505897825373, 528211067531535024929538062770862709341635388924749809385254941480858492683665208309876941⟩ := by
    rw [matProd_append, seed_matrix_7, h8] <;> rfl
  have h6 : matProd (seedBlock6 ++ (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13)))))))) = ⟨1465146259759496498790060778967000293143093087277516463979669575529677743701224086916033385569675210610373572308859399720928518472734721, 97528240094241141805570511875707879935624188241015873149005735883781933764989573474038076728351125782261853366852206415779679641460034, 1465146259759496498790060778967000223962778342668516979589743978324382755200620684086925295224422038989443315908688588085826555553519617, 97528240094241141805570511875707875330599740159688099910120018288903683964883588856874946435133273289879593597157426106214236401366337⟩ := by
    rw [matProd_append, seed_matrix_6, h7] <;> rfl
  have h5 : matProd (seedBlock5 ++ (seedBlock6 ++ (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13))))))))) = ⟨17210660655281657352273675525970756534774767481043397202480066463435324771808831904277166740275439119757033510417516356275149651181803280111451936971, 1145636780893361946098132824286732316973834406280282326815999274445780501473323368873680910624261019670517929787398865835077502141719680058890149039, 11293188480911911845146822347898429645013478273795084526607623382737608469164334272559870987665769575641494139251542375364150855640884753467911098021, 751737098094691746638420889540585923816185276990291396232457389793634432964615072676008510227465553394098516544637378674492008510867433402348744420⟩ := by
    rw [matProd_append, seed_matrix_5, h6] <;> rfl
  have h4 : matProd (seedBlock4 ++ (seedBlock5 ++ (seedBlock6 ++ (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13)))))))))) = ⟨400699778817511006305872157990007641807018178164955510413733817171710017357879152150715468037962179437550364951121134685027630027692444851239191637708951944411057, 26672793909761906381272330665414680592160955949156488680363746451562208258097017861144050979332301201070608422862286598152269067108798977004332542314639398817343, 85511298283131987064842566119304406757511769145481205083987876374797154280274980277929178546992354537832659619226383508606276907903622524140625481368303674267154, 5692105053796156820759114077222523114681209921248301929844818708401735784126862832847059263235557587248086715796269972014607692868356230376488246113036096899453⟩ := by
    rw [matProd_append, seed_matrix_4, h5] <;> rfl
  have h3 : matProd (seedBlock3 ++ (seedBlock4 ++ (seedBlock5 ++ (seedBlock6 ++ (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13))))))))))) = ⟨6532914065218863548461076185536144160532273121664285291916719641998144689012430260171347512675554674214282548978380388322409130920686700689521446634808026968309680968733712, 434866899617446567705648438362918231212764596445877258750219471474119274405266743624905666610438528479258445478060340943183859137099610487589981772264501722218673194502545, 4087498741131338603667373624200596092694563807745748746924222574919797636376842816760434535226853275236819744303536493484123546295750661838023186303944139567033076325867855, 272086527849720186933896462719339722590224657855669732479309155853587481581121780570414945384762601433101961452201864375246617599766781048307575584588181938095241780911948⟩ := by
    rw [matProd_append, seed_matrix_3, h4] <;> rfl
  have h2 : matProd (seedBlock2 ++ (seedBlock3 ++ (seedBlock4 ++ (seedBlock5 ++ (seedBlock6 ++ (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13)))))))))))) = ⟨17598763252043312572671641247746053672886969136966482450228233072069749613495297240258737481292277523848058371507438611584511583657662958052564083380149864660326449745325485392937262709677464713030391770, 1171471036679117010549089563201062709401313437504080440966732981218768961556953344713067110202603159037375375360711597167405288979520793610405036047012961218168126223151056695965026777272328310046751879, 14799193611075548941053879295637765119693918522960747939176912626959102341611853198279629292650124890554043495516934352518168914228072911248933950651121734488803947696272662115565261651711857761018676149, 985116194433079734185772994208910958880671565782460168794740948839546612462777197369335982576933488664252275090541855096468070750398530390564635337316666342507259444701958839631774319891852462175396861⟩ := by
    rw [matProd_append, seed_matrix_2, h3] <;> rfl
  have h1 : matProd (seedBlock1 ++ (seedBlock2 ++ (seedBlock3 ++ (seedBlock4 ++ (seedBlock5 ++ (seedBlock6 ++ (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13))))))))))))) = ⟨326559185179211870293984950116206057614761038457086220513927784059451162568262952740946315686375685390242688158867326291759577096287459628520016178381095733950191246635893889294003582491695387698558986225919402069859463, 21737585858742794922157195658219503944711212106345586359579005987684903787990099411158715384167222984226835389472168457083108605620135199343643701544775434342210055950814287107808051809881684281473941574589992150773307, 233256562312009511300793395369938161325084475653078256926987798886758504831624920367193445416747937923497685875206800781767305468829036516632984445443904984203498272243757776331907637216793416806501132866114838973406597, 15526847139791521131974813584773817632649276439538413937398401934037121722380876881438934967658542874097634258453818059203648366528658251684510291045449590878799387806517135543672564605225924540256154188619984638689560⟩ := by
    rw [matProd_append, seed_matrix_1, h2] <;> rfl
  have h0 : matProd (seedBlock0 ++ (seedBlock1 ++ (seedBlock2 ++ (seedBlock3 ++ (seedBlock4 ++ (seedBlock5 ++ (seedBlock6 ++ (seedBlock7 ++ (seedBlock8 ++ (seedBlock9 ++ (seedBlock10 ++ (seedBlock11 ++ (seedBlock12 ++ (seedBlock13)))))))))))))) = ⟨788691319936356238344237431541204911371711041117290602650912959161280962487747320575510691672521384599456755379538656525244585877879420357841131094215256277943513162623091914909421876548396006834083800957589167035365682552104602828800, 52499657217582671804266837430988113756777780014983256375218815196669212613722403357652750689930389034318642129282661419485859527174769151626518948551980495257157313736587081164612157340790412236993098308433811689132839779283534602241, 680041302972965900813166892524487266919252488746189635436826404954064834791813043373470368538564199919175112129352238171504292221587312332743412646966831460037210631207142875201328336383398702322684424628346228898059618481404555304961, 45267311047318202587284591939828076583065681364593615765324129398295042971374420877789511564638165166515174983304004489352720528978135656573563067438850911553084647437477165765649528240049459505208157785903358188384483082510616170952⟩ := by
    rw [matProd_append, seed_matrix_0, h1] <;> rfl
  exact h0

private def extendPrefix (v m : ℕ) : ℕ → ℕ
  | 0 => v
  | j+1 => extendPrefix v m j * 2 ^ (Nat.digits 2 (m+j+1)).length + (m+j+1)

private lemma prefixInteger_add (m j : ℕ) :
    prefixInteger (m+j) = extendPrefix (prefixInteger m) m j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show m+(j+1)=m+j+1 by omega, prefixInteger, extendPrefix, ih]

private lemma seed_prefix_15 : prefixInteger 15 = 485398038695407 := by
  rfl

private lemma seed_prefix_31 : prefixInteger 31 = 586810221769179020160388162164994504671 := by
  change prefixInteger (15+16) = _
  rw [prefixInteger_add,seed_prefix_15] <;> rfl

private lemma seed_prefix_47 : prefixInteger 47 = 46491895615360012007515972258404845621223965171758897908680798428079 := by
  change prefixInteger (31+16) = _
  rw [prefixInteger_add,seed_prefix_31] <;> rfl

private lemma seed_prefix_63 : prefixInteger 63 = 3683467461409956621754727641183384586591707458765966814001608512447123103396859932143223439613887 := by
  change prefixInteger (47+16) = _
  rw [prefixInteger_add,seed_prefix_47] <;> rfl

private lemma seed_prefix_79 : prefixInteger 79 = 19125656528394174184208501380637860979162506623128640824210513767072201359611661625389941251774225599356612773404871797040489916239 := by
  change prefixInteger (63+16) = _
  rw [prefixInteger_add,seed_prefix_63] <;> rfl

private lemma seed_prefix_95 : prefixInteger 95 = 99306086309797187927340376345771169617770182839421643972871887782288890539086861923052046111938143947972892498407273256407786353408762943044608370146189727292157791 := by
  change prefixInteger (79+16) = _
  rw [prefixInteger_add,seed_prefix_79] <;> rfl

private lemma seed_prefix_111 : prefixInteger 111 = 515626679979748392132078585833496292725387594059638161703133789416543487257869245297571863107556052368405718099206724017342057375501748151715384995535382437441436327577932997238560593090533704562543 := by
  change prefixInteger (95+16) = _
  rw [prefixInteger_add,seed_prefix_95] <;> rfl

private lemma seed_prefix_integer : prefixInteger 127 = 2677286790635590474558565543810361250770144361692034550893157395897587046623669959301936399013801386840581756326246412486045348846233786346517703000746003133710510135932773180338947391221069862277696466049313873093475775951396634495 := by
  change prefixInteger (111+16) = _
  rw [prefixInteger_add,seed_prefix_111] <;> rfl

private lemma seed_positive : PositiveWord seed := by
  have h : seed.all (fun d => decide (1 ≤ d)) = true := by
    simp only [seed, List.all_append] <;> rfl
  exact fun d hd => of_decide_eq_true (List.all_eq_true.mp h d hd)

private lemma seed_bounded : seed.all (fun d => decide (d < 2*peak 7)) = true := by
  simp only [seed, List.all_append] <;> rfl

private lemma seed_value : cfEval seed 0 = R 8 := by
  rw [cfEval_zero_eq seed seed_positive,seed_matrix]
  unfold R
  rw [prefix_eq]
  have h7 : radix 7 = 128 := by rfl
  have h8 : radix 8 = 256 := by rfl
  rw [show (8 : ℕ)-1=7 by decide,h7,h8]
  norm_num [invRadix, extrapolate]
  have hL : L 127 = 769 := by
    simpa [h7] using L_radix 7 (by decide)
  rw [hL]
  have hpow : (2:ℕ)^769 = 3105036184601417870297958976925005110513772034233393222278104076052101905372753772661756817657292955900975461394262146412343160088229628782888574550082362278408909952041699811100530571263196889650525998387432937501785693707632115712 := by 
    rw [show 769 = 3*(16*16)+1 by decide, pow_add, pow_mul, pow_mul] <;> rfl
  have hpowR : (2:ℝ)^769 = 3105036184601417870297958976925005110513772034233393222278104076052101905372753772661756817657292955900975461394262146412343160088229628782888574550082362278408909952041699811100530571263196889650525998387432937501785693707632115712 := by exact_mod_cast hpow
  rw [hpowR]
  rw [seed_prefix_integer]
  norm_num

private lemma seed_scan :
    recordCount (seed.length+1) = 7 ∧
    ∀ j (hj : j < (scanRecords 1 0 seed).length), IsRecord (scanRecords 1 0 seed)[j].1 ∧
      recordCount (scanRecords 1 0 seed)[j].1 = 1+j ∧
      t (scanRecords 1 0 seed)[j].1 = (scanRecords 1 0 seed)[j].2 := by
  have hzero := initial_terms.1
  have hcount : recordCount 1 = 1 := by
    classical
    have hz : IsRecord 0 := by intro i h; omega
    have h0 : recordCount 0 = 0 := by simp [recordCount]
    rw [show (1:ℕ)=0+1 by rfl, recordCount_succ_pos _ hz, h0]
  have hz := words_fit_C seed seed_positive (by rw [seed_length] <;> decide) 8 (by decide) seed_value
  have hc := scanRecords_correct seed 1 0
    (fun i hi => by
      have h : i=0 := by omega
      simp [h,hzero])
    ⟨0,by decide,hzero⟩
    (fun i hi => by simpa [Nat.add_comm] using word_terms seed seed_positive hz i hi)
  rw [hcount] at hc
  have hcr := hc.1
  rw [seed_records] at hcr
  constructor
  · simpa [Nat.add_comm] using hcr
  · exact hc.2

private lemma seed_invariant : PrefixInvariant 8 := by
  refine ⟨seed,seed_positive,by rw [seed_length] <;> decide,seed_value,?_ ,seed_scan.1⟩
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp seed_bounded d hd)

private lemma seed_lengths (n : ℕ) (h4 : 4≤n) (h8 : n<8) :
    (a n:ℤ) = 2^n-2*n+1 := by
  interval_cases n
  · have hip : 2 < (scanRecords 1 0 seed).length := by rw [seed_records]; decide
    have hh : IsRecord 14 ∧ recordCount 14 = 3 ∧ t 14 = 298 := by
      simpa [seed_records] using seed_scan.2 2 hip
    obtain ⟨hr,hc,ht⟩ := hh
    have hN := rank_of_record _ hr
    rw [hc] at hN
    have hd : (Nat.digits 2 298).length = 9 := by decide
    norm_num [a,hN,ht,hd]
  · have hip : 3 < (scanRecords 1 0 seed).length := by rw [seed_records]; decide
    have hh : IsRecord 30 ∧ recordCount 30 = 4 ∧ t 30 = 4534532 := by
      simpa [seed_records] using seed_scan.2 3 hip
    obtain ⟨hr,hc,ht⟩ := hh
    have hN := rank_of_record _ hr
    rw [hc] at hN
    have hd : (Nat.digits 2 4534532).length = 23 := by decide
    norm_num [a,hN,ht,hd]
  · have hip : 4 < (scanRecords 1 0 seed).length := by rw [seed_records]; decide
    have hh : IsRecord 64 ∧ recordCount 64 = 5 ∧ t 64 = 4682854730443938 := by
      simpa [seed_records] using seed_scan.2 4 hip
    obtain ⟨hr,hc,ht⟩ := hh
    have hN := rank_of_record _ hr
    rw [hc] at hN
    have hd : (Nat.digits 2 4682854730443938).length = 53 := by decide
    norm_num [a,hN,ht,hd]
  · have hip : 5 < (scanRecords 1 0 seed).length := by rw [seed_records]; decide
    have hh : IsRecord 152 ∧ recordCount 152 = 6 ∧ t 152 = 21178658483534445867705807931242133 := by
      simpa [seed_records] using seed_scan.2 5 hip
    obtain ⟨hr,hc,ht⟩ := hh
    have hN := rank_of_record _ hr
    rw [hc] at hN
    have hd : (Nat.digits 2 21178658483534445867705807931242133).length = 115 := by decide
    norm_num [a,hN,ht,hd]

private lemma invariant (w : ℕ) (hw : 8≤w) : PrefixInvariant w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  induction k with
  | zero => exact seed_invariant
  | succ k ih =>
    rw [show 8+(k+1)=8+k+1 by omega]
    exact (step_invariant (8+k) (by omega) (ih (by omega))).1

private lemma closed_form (w : ℕ) (hw : 4≤w) : (a w:ℤ) = 2^w-2*w+1 := by
  by_cases h : 8≤w
  · exact (step_invariant w h (invariant w h)).2
  · exact seed_lengths w hw (by omega)

end OMA.A244331Proof

theorem oma_root_main_oeis_a244331 : type_of% @OMA.S_oeis_a244331.main := by
  exact OMA.A244331Proof.exact_claim_iff.mpr OMA.A244331Proof.closed_form

theorem OMA.solution : OMA.R_oeis_a244331_R1.H3 :=
  oma_root_main_oeis_a244331.2.2
