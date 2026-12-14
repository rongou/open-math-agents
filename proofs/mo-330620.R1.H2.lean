import OMAReductions.R_mo_330620_R1

-- The interval sandwich is suggested by Veronica Phan, MathOverflow 515713.
-- A discrete count using prefix sums and residues gives the comparison of interval powers.
-- A rational factorial estimate leaves five short parameter ranges for exact checking.
namespace H2Proof

open Polynomial OMA.S_mo_330620 OMA.R_mo_330620_R1

private def LeC (p q : Polynomial ℕ) : Prop := ∀ i, p.coeff i ≤ q.coeff i

private theorem lec_rfl (p : Polynomial ℕ) : LeC p p := fun _ => le_rfl

private theorem lec_trans {p q r : Polynomial ℕ} (h : LeC p q) (h' : LeC q r) :
    LeC p r := fun i => (h i).trans (h' i)

private theorem lec_left (p q : Polynomial ℕ) : LeC p (p + q) := by
  intro i
  simpa only [coeff_add] using Nat.le_add_right (p.coeff i) (q.coeff i)

private noncomputable def interval : ℕ → Polynomial ℕ
  | 0 => 1
  | w + 1 => interval w + X ^ (w + 1)

private theorem interval_coeff (w i : ℕ) : (interval w).coeff i = if i ≤ w then 1 else 0 := by
  induction w with
  | zero => simp [interval, coeff_one]
  | succ w ih =>
    rw [interval, coeff_add, ih, coeff_X_pow]
    by_cases h : i ≤ w
    · simp [h, show i ≠ w + 1 by omega, show i ≤ w + 1 by omega]
    · by_cases hh : i = w + 1
      · simp [hh]
      · simp [h, hh, show ¬ i ≤ w + 1 by omega]

private theorem pow_lower (p q : Polynomial ℕ) (r : ℕ) :
    LeC (p ^ (r + 1) + C (r + 1) * q * p ^ r) ((p + q) ^ (r + 1)) := by
  induction r with
  | zero => simpa using lec_rfl (p + q)
  | succ r ih =>
    have h := coeff_le_add (coeff_le_mul ih (lec_rfl p))
      (coeff_le_mul (coeff_le_pow (lec_left p q) (r + 1)) (lec_rfl q))
    have hp : (p ^ (r + 1) + C (r + 1) * q * p ^ r) * p + p ^ (r + 1) * q =
        p ^ (r + 1 + 1) + C (r + 1 + 1) * q * p ^ (r + 1) := by
      simp only [map_add, map_one, pow_succ]
      ring
    have hq : (p + q) ^ (r + 1) * p + (p + q) ^ (r + 1) * q = (p + q) ^ (r + 1 + 1) := by
      rw [← mul_add, ← pow_succ]
    rw [hp, hq] at h
    exact h

private theorem pow_upper (p q : Polynomial ℕ) (r : ℕ) :
    LeC ((p + q) ^ (r + 1)) (p ^ (r + 1) + C (r + 1) * q * (p + q) ^ r) := by
  induction r with
  | zero => simpa using lec_rfl (p + q)
  | succ r ih =>
    have h := coeff_le_add (coeff_le_mul ih (lec_rfl p)) (lec_rfl ((p + q) ^ (r + 1) * q))
    have hp : (p + q) ^ (r + 1) * p + (p + q) ^ (r + 1) * q = (p + q) ^ (r + 1 + 1) := by
      rw [← mul_add, ← pow_succ]
    rw [hp, add_mul, mul_assoc (C (r + 1) * q), ← pow_succ] at h
    apply lec_trans h
    have hq := coeff_le_mul (lec_rfl (C (r + 1) * q))
      (coeff_le_mul (lec_rfl ((p + q) ^ r)) (lec_left p q))
    rw [← pow_succ] at hq
    have hh := coeff_le_add (coeff_le_add (lec_rfl (p ^ (r + 1 + 1))) hq)
      (lec_rfl ((p + q) ^ (r + 1) * q))
    have he : p ^ (r + 1 + 1) + C (r + 1) * q * (p + q) ^ (r + 1) + (p + q) ^ (r + 1) * q =
        p ^ (r + 1 + 1) + C (r + 1 + 1) * q * (p + q) ^ (r + 1) := by
      simp only [map_add, map_one]
      ring
    rwa [he] at hh

-- The two factorial bounds follow from q-Pascal and the first two terms of a binomial power.
private theorem interval_le_gaussian (w r : ℕ) :
    LeC (interval w ^ r) (C r.factorial * gaussianBinomial (w + r) r) := by
  induction w generalizing r with
  | zero =>
    intro i
    simp only [interval, one_pow, zero_add, gb_self, mul_one]
    by_cases h : i = 0
    · subst i
      simpa using (show 1 ≤ r.factorial from Nat.factorial_pos r)
    · simp [coeff_one, h]
  | succ w ihw =>
    induction r with
    | zero => intro i; simp [gb_zero_right]
    | succ r ihr =>
      rw [interval]
      refine lec_trans (pow_upper _ _ _) ?_
      rw [interval] at ihr
      have h := coeff_le_add (ihw (r + 1))
        (coeff_le_mul (lec_rfl (C (r + 1) * X ^ (w + 1))) ihr)
      refine lec_trans h ?_
      have he : gaussianBinomial (w + 1 + (r + 1)) (r + 1) =
          X ^ (w + 1) * gaussianBinomial (w + (r + 1)) r + gaussianBinomial (w + (r + 1)) (r + 1) := by
        have h := gb_succ_succ_dual (w + 1 + r) r (by omega)
        rw [show w + 1 + r - r = w + 1 by omega,
          show w + 1 + r = w + (r + 1) by omega] at h
        rw [show w + 1 + (r + 1) = w + (r + 1) + 1 by omega]
        exact h
      intro i
      rw [he, Nat.factorial_succ, map_mul, show w + 1 + r = w + (r + 1) by omega]
      exact le_of_eq (congrArg (fun p : Polynomial ℕ => p.coeff i) (by ring))

private def triangular : ℕ → ℕ
  | 0 => 0
  | n + 1 => triangular n + n

private theorem two_triangular (n : ℕ) : 2 * triangular n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [triangular, Nat.add_sub_cancel] at *; nlinarith

private theorem gaussian_le_interval (w r : ℕ) :
    LeC (C r.factorial * X ^ triangular r * gaussianBinomial (w + 1) r) (interval w ^ r) := by
  induction w generalizing r with
  | zero =>
    cases r with
    | zero => intro i; simp [triangular, gb_zero_right]
    | succ r =>
      cases r with
      | zero => intro i; simp [interval, triangular, gb_self]
      | succ r => intro i; simp [gb_gt 1 (r + 1 + 1) (by omega)]
  | succ w ih =>
    cases r with
    | zero => intro i; simp [triangular, gb_zero_right]
    | succ r =>
      by_cases hr : r ≤ w + 1
      · rw [gb_succ_succ_dual (w + 1) r hr]
        have h := coeff_le_add (ih (r + 1))
          (coeff_le_mul (lec_rfl (C (r + 1) * X ^ (w + 1))) (ih r))
        have he : C (r + 1).factorial * X ^ triangular (r + 1) *
              (X ^ (w + 1 - r) * gaussianBinomial (w + 1) r + gaussianBinomial (w + 1) (r + 1)) =
            C (r + 1).factorial * X ^ triangular (r + 1) * gaussianBinomial (w + 1) (r + 1) +
              C (r + 1) * X ^ (w + 1) * (C r.factorial * X ^ triangular r * gaussianBinomial (w + 1) r) := by
          have hpow : (X : Polynomial ℕ) ^ triangular (r + 1) * X ^ (w + 1 - r) =
              X ^ (w + 1) * X ^ triangular r := by
            rw [← pow_add, ← pow_add]
            congr 1
            simp only [triangular]
            omega
          rw [Nat.factorial_succ, map_mul, mul_add, ← mul_assoc,
            mul_assoc (C (r + 1) * C r.factorial), hpow]
          ring
        rw [he, interval]
        exact lec_trans h (pow_lower _ _ _)
      · intro i; simp [gb_gt (w + 1 + 1) (r + 1) (by omega)]

private theorem interval_slide (w : ℕ) : interval w + X ^ (w + 1) = 1 + X * interval w := by
  induction w with
  | zero => simp [interval]
  | succ w ih =>
    change interval w + X ^ (w + 1) + X ^ (w + 1 + 1) =
      1 + X * (interval w + X ^ (w + 1))
    conv_lhs => rw [ih, pow_succ _ (w + 1)]
    ring

private theorem interval_unimodal (w m : ℕ) :
    ∀ l r : ℕ, l ≤ r → 2 * r ≤ m * w → (interval w ^ m).coeff l ≤ (interval w ^ m).coeff r := by
  induction m with
  | zero =>
    intro l r hl hr
    have h : l = r := by omega
    rw [h]
  | succ m ih =>
    intro l r hl hr
    induction r with
    | zero =>
      have h : l = 0 := by omega
      rw [h]
    | succ r ihr =>
      by_cases hlr : l = r + 1
      · rw [hlr]
      apply (ihr (by omega) (by omega)).trans
      let p := interval w ^ m
      have he := congrArg (fun f : Polynomial ℕ => (f * p).coeff (r + 1)) (interval_slide w)
      simp only [add_mul, coeff_add, one_mul, mul_assoc, coeff_X_pow_mul_eq] at he
      have hX : (X * (interval w * p)).coeff (r + 1) = (interval w * p).coeff r := by
        simpa only [pow_one, if_pos (Nat.succ_le_succ (Nat.zero_le r)), Nat.add_sub_cancel] using
          (coeff_X_pow_mul_eq (interval w * p) 1 (r + 1))
      rw [hX] at he
      have hc : (if w + 1 ≤ r + 1 then p.coeff (r + 1 - (w + 1)) else 0) ≤ p.coeff (r + 1) := by
        split
        next hw =>
          have he' : r + 1 - (w + 1) + (r + 1) ≤ m * w := by rw [Nat.succ_mul m w] at hr; omega
          have hl' : r + 1 - (w + 1) ≤ r + 1 := Nat.sub_le _ _
          by_cases hh : 2 * (r + 1) ≤ m * w
          · exact ih _ _ hl' hh
          · have hpal := pow_palindromic (p := interval w) (d := w)
                (fun i hi => by rw [interval_coeff, if_neg (by omega)])
                (fun i hi => by simp [interval_coeff, hi]) m (r + 1) (by omega)
            rw [← hpal]
            exact ih _ _ (by omega) (by omega)
        next => exact Nat.zero_le _
      rw [pow_succ' (interval w) m]
      change (interval w * p).coeff r ≤ (interval w * p).coeff (r + 1)
      apply Nat.le_of_add_le_add_right (b := p.coeff (r + 1))
      calc
        _ = p.coeff (r + 1) + (interval w * p).coeff r := Nat.add_comm _ _
        _ = (interval w * p).coeff (r + 1) + (if w + 1 ≤ r + 1 then p.coeff (r + 1 - (w + 1)) else 0) := he.symm
        _ ≤ _ := Nat.add_le_add_left hc _


open scoped BigOperators

private abbrev Slice (w m n : ℕ) := {v : Fin m → Fin (w + 1) // (∑ i, (v i).val) = n}

private theorem interval_sum (w : ℕ) : interval w = ∑ i : Fin (w + 1), X ^ i.val := by
  ext n
  rw [interval_coeff, finsetSum_coeff]
  by_cases h : n ≤ w
  · let i : Fin (w + 1) := ⟨n, by omega⟩
    rw [if_pos h, Finset.sum_eq_single i]
    · simp [coeff_X_pow, i]
    · intro j _ hj
      simp [coeff_X_pow, show n ≠ j.val from fun he => hj (Fin.ext he.symm)]
    · simp
  · rw [if_neg h, Finset.sum_eq_zero]
    intro i _
    have hi := i.isLt
    simp [coeff_X_pow, show n ≠ i.val by omega]

private theorem slice_card (w m n : ℕ) : Fintype.card (Slice w m n) = (interval w ^ m).coeff n := by
  have he : interval w ^ m = ∑ v : Fin m → Fin (w + 1), X ^ (∑ i, (v i).val) := by
    rw [← show (∏ _ : Fin m, interval w) = interval w ^ m by simp, interval_sum, Fintype.prod_sum]
    simp only [Finset.prod_pow_eq_pow_sum]
  rw [he, Fintype.card_subtype, finsetSum_coeff, Finset.card_filter]
  simp only [coeff_X_pow, eq_comm]

private def prefixValue {w m : ℕ} (v : Fin m → Fin (w + 1)) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), (v j).val

private theorem prefix_zero {w m : ℕ} (v : Fin m → Fin (w + 1)) : prefixValue v 0 = 0 := by
  simp [prefixValue]

private theorem prefix_end {w m : ℕ} (v : Fin m → Fin (w + 1)) : prefixValue v m = ∑ j, (v j).val := by
  simp [prefixValue]

private theorem prefix_succ {w m : ℕ} (v : Fin m → Fin (w + 1)) (i : Fin m) :
    prefixValue v (i.val + 1) = prefixValue v i.val + (v i).val := by
  classical
  have he : Finset.univ.filter (fun j : Fin m => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold prefixValue
  rw [he, Finset.sum_insert (by simp), add_comm]

private def position {m : ℕ} (v : Fin m → ℕ) (n i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ m then v ⟨i - 1, by omega⟩ else if i = 0 then 0 else n

private theorem position_zero {m : ℕ} (v : Fin m → ℕ) (n : ℕ) : position v n 0 = 0 := by
  simp [position]

private theorem position_end {m : ℕ} (v : Fin m → ℕ) (n : ℕ) : position v n (m + 1) = n := by
  simp [position, show ¬ m + 1 ≤ m by omega]

private theorem position_mid {m : ℕ} (v : Fin m → ℕ) (n : ℕ) (i : Fin m) :
    position v n (i.val + 1) = v i := by
  have hi := i.isLt
  simp [position, show i.val + 1 ≤ m by omega]

private theorem position_eq {m n : ℕ} {v : Fin m → ℕ} {f : ℕ → ℕ}
    (h₀ : f 0 = 0) (h₁ : f (m + 1) = n) (hm : ∀ i : Fin m, f (i.val + 1) = v i)
    (i : ℕ) (hi : i ≤ m + 1) : position v n i = f i := by
  cases i with
  | zero => rw [position_zero, h₀]
  | succ i =>
    by_cases h : i < m
    · exact (position_mid v n ⟨i, h⟩).trans (hm ⟨i, h⟩).symm
    · have he : i = m := by omega
      subst i
      rw [position_end, h₁]

private abbrev Path (w m n : ℕ) := {v : Fin m → Fin (n + 1) // ∀ i : Fin (m + 1),
  position (fun j => (v j).val) n i.val ≤ position (fun j => (v j).val) n (i.val + 1) ∧
  position (fun j => (v j).val) n (i.val + 1) ≤ position (fun j => (v j).val) n i.val + w}

private def pathPosition {w m n : ℕ} (v : Path w m n) (i : ℕ) := position (fun j => (v.val j).val) n i

private def fromSlice {w m n : ℕ} (s : Slice w (m + 1) n) : Path w m n := by
  let v : Fin m → Fin (n + 1) := fun i => ⟨prefixValue s.val (i.val + 1), by
    have h : prefixValue s.val (i.val + 1) ≤ ∑ j, (s.val j).val :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [s.property] at h
    omega⟩
  have hv := position_eq (v := fun j => (v j).val) (prefix_zero s.val)
    ((prefix_end s.val).trans s.property) (fun _ => rfl)
  refine ⟨v, ?_⟩
  intro i
  have hi := i.isLt
  rw [hv _ (by omega), hv _ (by omega), prefix_succ s.val i]
  have h := (s.val i).isLt
  omega

private theorem fromSlice_mid {w m n : ℕ} (s : Slice w (m + 1) n) (i : Fin m) :
    ((fromSlice s).val i).val = prefixValue s.val (i.val + 1) := rfl

private def steps {w m n : ℕ} (v : Path w m n) : Fin (m + 1) → Fin (w + 1) := fun i =>
  ⟨pathPosition v (i.val + 1) - pathPosition v i.val, by
    have h : pathPosition v (i.val + 1) ≤ pathPosition v i.val + w := (v.property i).2
    omega⟩

private theorem steps_prefix {w m n : ℕ} (v : Path w m n) (i : ℕ) (hi : i ≤ m + 1) :
    prefixValue (steps v) i = pathPosition v i := by
  induction i with
  | zero => rw [prefix_zero, pathPosition, position_zero]
  | succ i ih =>
    let j : Fin (m + 1) := ⟨i, by omega⟩
    change prefixValue (steps v) (j.val + 1) = pathPosition v (j.val + 1)
    rw [prefix_succ, ih (by omega)]
    change pathPosition v j.val + (pathPosition v (j.val + 1) - pathPosition v j.val) = _
    exact Nat.add_sub_of_le (v.property j).1

private def toSlice {w m n : ℕ} (v : Path w m n) : Slice w (m + 1) n :=
  ⟨steps v, by rw [← prefix_end, steps_prefix v (m + 1) le_rfl, pathPosition, position_end]⟩

private theorem path_card (w m n : ℕ) : Fintype.card (Path w m n) = (interval w ^ (m + 1)).coeff n := by
  rw [← slice_card]
  apply Fintype.card_congr
  refine ⟨toSlice, fromSlice, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [fromSlice_mid]
    change prefixValue (steps v) (i.val + 1) = (v.val i).val
    rw [steps_prefix _ _ (by omega), pathPosition, position_mid]
  · intro s
    apply Subtype.ext
    funext j
    apply Fin.ext
    change pathPosition (fromSlice s) (j.val + 1) - pathPosition (fromSlice s) j.val = (s.val j).val
    have hp := position_eq (v := fun i => ((fromSlice s).val i).val) (prefix_zero s.val)
      ((prefix_end s.val).trans s.property) (fromSlice_mid s)
    have hj := j.isLt
    rw [pathPosition, pathPosition, hp _ (by omega), hp _ (by omega), prefix_succ]
    omega

private theorem card_residues (m p : ℕ) : Fintype.card (Fin m → Fin p) = p ^ m := by
  simp [Fintype.card_pi]

-- Scale each path position, keep an independent remainder at each interior position,
-- and divide by the larger step bound. The new positions and remainders determine the input.
private theorem carry_compare (A B m n : ℕ) (hA : 0 < A) :
    let d := (A * n + (m + 1) * (A - 1)) / (B + 2)
    (interval B ^ (m + 1)).coeff n * A ^ m ≤ (interval A ^ (m + 1)).coeff d * (B + 2) ^ m := by
  let q := B + 2
  have hq : 0 < q := by omega
  let N := A * n + (m + 1) * (A - 1)
  let d := N / q
  change _ ≤ (interval A ^ (m + 1)).coeff d * q ^ m
  let E := Path B m n × (Fin m → Fin A)
  let fine (s : E) (i : ℕ) := A * pathPosition s.1 i + i * (A - 1) + position (fun j => (s.2 j).val) 0 i
  have h0 (s : E) : fine s 0 = 0 := by simp [fine, pathPosition, position_zero]
  have hN (s : E) : fine s (m + 1) = N := by simp [fine, pathPosition, position_end, N]
  have hres (s : E) (i : ℕ) : position (fun j => (s.2 j).val) 0 i < A := by
    unfold position
    split
    · exact Fin.isLt _
    · simpa using hA
  have hstep (s : E) (i : ℕ) (hi : i ≤ m) : fine s i ≤ fine s (i + 1) ∧ fine s (i + 1) ≤ fine s i + q * A := by
    let j : Fin (m + 1) := ⟨i, by omega⟩
    have hstep₁ : pathPosition s.1 i ≤ pathPosition s.1 (i + 1) := (s.1.property j).1
    have hstep₂ : pathPosition s.1 (i + 1) ≤ pathPosition s.1 i + B := (s.1.property j).2
    have hL := Nat.mul_le_mul_left A hstep₁
    have hU := Nat.mul_le_mul_left A hstep₂
    rw [Nat.mul_add] at hU
    have he : q * A = A * B + A + A := by dsimp [q]; ring
    simp only [fine, Nat.add_mul, one_mul, he]
    have h₁ := hres s i
    have h₂ := hres s (i + 1)
    omega
  have hmono (s : E) (k : ℕ) (hk : k ≤ m + 1) : ∀ i ≤ k, fine s i ≤ fine s k := by
    induction k with
    | zero =>
      intro i hi
      have he : i = 0 := by omega
      rw [he]
    | succ k ih =>
      intro i hi
      by_cases h : i ≤ k
      · exact (ih (by omega) i h).trans (hstep s k (by omega)).1
      · have he : i = k + 1 := by omega
        rw [he]
  let coarse (s : E) (i : Fin m) : Fin (d + 1) := ⟨fine s (i.val + 1) / q, by
    have h := hmono s (m + 1) le_rfl (i.val + 1) (by omega)
    rw [hN] at h
    exact Nat.lt_succ_of_le (Nat.div_le_div_right h)⟩
  have hquot (s : E) := position_eq (f := fun i => fine s i / q) (v := fun i => (coarse s i).val)
    (by rw [h0 s, Nat.zero_div] : fine s 0 / q = 0)
    (by rw [hN s] : fine s (m + 1) / q = d) (fun _ => rfl)
  let imagePath (s : E) : Path A m d := ⟨coarse s, by
    intro i
    have hi := i.isLt
    rw [hquot _ _ (by omega), hquot _ _ (by omega)]
    refine ⟨Nat.div_le_div_right (hstep s i.val (by omega)).1, ?_⟩
    exact (Nat.div_le_div_right (hstep s i.val (by omega)).2).trans_eq (Nat.add_mul_div_left _ _ hq)⟩
  let dst (s : E) : Path A m d × (Fin m → Fin q) :=
    (imagePath s, fun i => ⟨fine s (i.val + 1) % q, Nat.mod_lt _ hq⟩)
  have hd : Function.Injective dst := by
    intro s t h
    have hdata (i : Fin m) : fine s (i.val + 1) = fine t (i.val + 1) := by
      have h₁ := congrArg (fun x : Path A m d × (Fin m → Fin q) => (x.1.val i).val) h
      have h₂ := congrArg (fun x : Path A m d × (Fin m → Fin q) => (x.2 i).val) h
      change fine s (i.val + 1) / q = fine t (i.val + 1) / q at h₁
      change fine s (i.val + 1) % q = fine t (i.val + 1) % q at h₂
      rw [← Nat.div_add_mod (fine s (i.val + 1)) q, ← Nat.div_add_mod (fine t (i.val + 1)) q, h₁, h₂]
    have hrecon (i : Fin m) : (s.2 i).val + A * (s.1.val i).val = (t.2 i).val + A * (t.1.val i).val := by
      have h := hdata i
      simp only [fine, pathPosition, position_mid] at h
      omega
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      have hi := congrArg (fun x => x / A) (hrecon i)
      simpa only [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt (s.2 i).isLt,
        Nat.div_eq_of_lt (t.2 i).isLt, zero_add] using hi
    · funext i
      apply Fin.ext
      have hi := congrArg (fun x => x % A) (hrecon i)
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.2 i).isLt,
        Nat.mod_eq_of_lt (t.2 i).isLt] using hi
  have hc := Fintype.card_le_of_injective dst hd
  simpa only [E, Fintype.card_prod, path_card, card_residues] using hc

-- The divided path ends no later than the centered target on the lower half.
private theorem interval_compare (A B m n d : ℕ) (hA : B + 2 ≤ A)
    (hn : 2 * n ≤ (m + 1) * B) (hd : 2 * d = (m + 1) * (A - B)) :
    (interval B ^ (m + 1)).coeff n * A ^ m ≤ (interval A ^ (m + 1)).coeff (n + d) * (B + 2) ^ m := by
  have hcarry := carry_compare A B m n (by omega)
  dsimp only at hcarry
  apply hcarry.trans
  apply Nat.mul_le_mul_right
  apply interval_unimodal
  · have h : A * n + (m + 1) * (A - 1) ≤ (B + 2) * (n + d) := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hA
      rw [show B + 2 + s - B = 2 + s by omega] at hd
      have h' : (B + 2 + s) * (2 * n + 2 * (m + 1)) ≤ (B + 2) * (2 * (n + d)) := calc
        _ = (B + 2) * (2 * n) + s * (2 * n) + 2 * (m + 1) * (B + 2 + s) := by ring
        _ ≤ (B + 2) * (2 * n) + s * ((m + 1) * B) + 2 * (m + 1) * (B + 2 + s) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left s hn) _) _
        _ = (B + 2) * (2 * n + (m + 1) * (2 + s)) := by ring
        _ = _ := by rw [← hd]; ring
      have h'' : 2 * ((B + 2 + s) * n + (m + 1) * (B + 2 + s)) ≤ 2 * ((B + 2) * (n + d)) := by
        convert h' using 1 <;> ring
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _).trans (by omega)
    exact (Nat.div_le_div_right h).trans_eq (by rw [Nat.mul_comm, Nat.mul_div_cancel _ (by omega)])
  · calc
      2 * (n + d) = 2 * n + (m + 1) * (A - B) := by rw [Nat.mul_add, hd]
      _ ≤ (m + 1) * B + (m + 1) * (A - B) := Nat.add_le_add_right hn _
      _ = (m + 1) * A := by rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : B ≤ A)]

-- Evaluate large powers in blocks small enough for bounded numeral reduction.
private def chunkPow (x n : ℕ) : ℕ := (x ^ 32) ^ (n / 32) * x ^ (n % 32)

private theorem chunkPow_eq (x n : ℕ) : chunkPow x n = x ^ n := by
  rw [chunkPow, ← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem geometric_bound (z : ℚ) (hz : 0 ≤ z) (n : ℕ) :
    (1 + z) ^ n * (1 - (n : ℚ) * z) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (1 + z) * (1 - ((n : ℚ) + 1) * z) ≤ 1 - (n : ℚ) * z := by
      have h' : 0 ≤ ((n : ℚ) + 1) * z ^ 2 := by positivity
      nlinarith only [h']
    simpa only [Nat.cast_succ, pow_succ, mul_assoc] using
      (mul_le_mul_of_nonneg_left h (show 0 ≤ (1 + z) ^ n by positivity)).trans ih

private def majorant (s : ℚ) := (6 + 4 * s + s ^ 2) / (2 * (3 - s))

private theorem majorant_step (s z : ℚ) (hs : 0 ≤ s) (hz : 0 ≤ z) (h : s + z ≤ 4 / 3) :
    (1 + z) * majorant s ≤ majorant (s + z) := by
  unfold majorant
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  have hp : 0 ≤ 2 * (s ^ 3 * z + z ^ 2 * (s ^ 2 + 3 * s + 9)) := by positivity
  nlinarith only [hp]

private theorem power_le_four (z : ℚ) (hz : 0 ≤ z) (n : ℕ) (h : (n : ℚ) * z ≤ 4 / 3) :
    (1 + z) ^ n ≤ 4 := by
  have hpow (n : ℕ) (h : (n : ℚ) * z ≤ 4 / 3) : (1 + z) ^ n ≤ majorant ((n : ℚ) * z) := by
    induction n with
    | zero => norm_num [majorant]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at h ⊢
      rw [pow_succ, mul_comm]
      exact (mul_le_mul_of_nonneg_left (ih (by linarith)) (by positivity)).trans
        (majorant_step _ _ (by positivity) hz h)
  apply (hpow n h).trans
  unfold majorant
  have hn : 0 ≤ (n : ℚ) * z := by positivity
  apply (div_le_iff₀ (by linarith)).mpr
  have hsq := mul_le_mul_of_nonneg_right h hn
  nlinarith only [hsq, h]

-- Normalize the factorial by n^n. Its consecutive ratios decrease.
private def fNorm (n : ℕ) : ℚ := (n.factorial : ℚ) / (n : ℚ) ^ n
private def fStep (n : ℕ) : ℚ := ((n : ℚ) / ((n : ℚ) + 1)) ^ n
private def fMargin (n : ℕ) : ℚ := fNorm n / fStep n ^ n

private theorem fNorm_pos (n : ℕ) : 0 < fNorm n := by
  cases n with
  | zero => norm_num [fNorm]
  | succ n =>
    unfold fNorm
    have hp : (0 : ℚ) < ((n + 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    exact div_pos hp (by positivity)

private theorem fStep_pos (n : ℕ) : 0 < fStep n := by
  cases n with
  | zero => norm_num [fStep]
  | succ n =>
    unfold fStep
    have hn : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    exact pow_pos (div_pos hn (by linarith)) _

private theorem fNorm_succ (n : ℕ) : fNorm (n + 1) = fNorm n * fStep n := by
  cases n with
  | zero => norm_num [fNorm, fStep, Nat.factorial]
  | succ n =>
    have hn : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    unfold fNorm fStep
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_pow, div_mul_div_comm, pow_succ]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring

private theorem fStep_antitone : Antitone fStep := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases hn0 : n = 0
  · subst n
    norm_num [fStep]
  have hn : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  let x : ℚ := n
  let z : ℚ := 1 / (x * (x + 2))
  have hx : 0 < x := hn
  have hz : 0 ≤ z := div_nonneg (by norm_num) (mul_nonneg hx.le (by linarith))
  have hz1 : 1 + z = (x + 1) ^ 2 / (x * (x + 2)) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold z
    rw [add_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  have he : (1 + z) * (x / (x + 1)) = (x + 1) / (x + 2) := by
    rw [hz1, div_mul_div_comm]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  have hz2 : x * z = 1 / (x + 2) := by
    unfold z
    rw [← mul_div_assoc]
    exact mul_div_mul_left 1 (x + 2) hx.ne'
  have he' : 1 - (n : ℚ) * z = (x + 1) / (x + 2) := by
    change 1 - x * z = _
    rw [hz2]
    apply (eq_div_iff (by positivity)).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  have hg := geometric_bound z hz n
  rw [he'] at hg
  calc
    fStep (n + 1) = (((1 + z) * (x / (x + 1))) ^ n) * ((x + 1) / (x + 2)) := by
      rw [he, ← pow_succ]
      unfold fStep x
      push_cast
      ring_nf
    _ = fStep n * ((1 + z) ^ n * ((x + 1) / (x + 2))) := by rw [mul_pow]; unfold fStep x; ring
    _ ≤ fStep n * 1 := mul_le_mul_of_nonneg_left hg (fStep_pos n).le
    _ = fStep n := mul_one _

private theorem fMargin_monotone : Monotone fMargin := by
  apply monotone_nat_of_le_succ
  intro n
  have hpow : fStep (n + 1) ^ (n + 1) ≤ fStep n ^ (n + 1) :=
    pow_le_pow_left₀ (fStep_pos _).le (fStep_antitone (Nat.le_succ _)) _
  have hpos : 0 < fStep (n + 1) ^ (n + 1) := pow_pos (fStep_pos _) _
  calc
    fMargin n = fNorm (n + 1) / fStep n ^ (n + 1) := by
      rw [fMargin, fNorm_succ, pow_succ]
      exact (mul_div_mul_right _ _ (fStep_pos n).ne').symm
    _ ≤ fMargin (n + 1) := div_le_div_of_nonneg_left (fNorm_pos _).le hpos hpow

private theorem fNorm_bound (x d : ℕ) : fNorm (x + d) ≤ fNorm x * fStep x ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, fNorm_succ, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (fStep_antitone (Nat.le_add_right _ _)) (fStep_pos _).le
      (mul_nonneg (fNorm_pos _).le (pow_nonneg (fStep_pos _).le _))

private theorem factorial_margin (a j k : ℕ) (hj : j ≤ k) :
    fMargin (a * j) ^ (k - j) * fNorm (a * k) ^ j ≤ fNorm (a * j) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  have hf : fNorm (a * (j + d)) ≤ fNorm (a * j) * fStep (a * j) ^ (a * d) := by
    simpa only [Nat.mul_add] using fNorm_bound (a * j) (a * d)
  calc
    _ ≤ fMargin (a * j) ^ d * (fNorm (a * j) * fStep (a * j) ^ (a * d)) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fNorm_pos _).le hf _) (by
        unfold fMargin
        exact pow_nonneg (div_nonneg (fNorm_pos _).le (pow_nonneg (fStep_pos _).le _)) _)
    _ = fNorm (a * j) ^ j * (fMargin (a * j) * fStep (a * j) ^ (a * j)) ^ d := by
      rw [mul_pow, ← pow_mul, show a * d * j = a * j * d by ring, pow_mul, mul_pow]
      ring
    _ = _ := by rw [fMargin, div_mul_cancel₀ _ (pow_ne_zero _ (fStep_pos _).ne'), ← pow_add]

private def FacBound (a j k c : ℕ) : Prop :=
    (a * k).factorial ^ j * (j * (c + a) + 1) ^ (a * j * k - 1) ≤
      (a * j).factorial ^ k * (k * c) ^ (a * j * k - 1)

private instance (a j k c : ℕ) : Decidable (FacBound a j k c) :=
  decidable_of_iff
    ((a * k).factorial ^ j * chunkPow (j * (c + a) + 1) (a * j * k - 1) ≤
      (a * j).factorial ^ k * chunkPow (k * c) (a * j * k - 1))
    (by simp only [chunkPow_eq, FacBound])

private theorem factorial_from_margin (a j k c : ℕ) (ha : 0 < a) (hj : 0 < j) (hjk : j ≤ k) (hc : 0 < c)
    (h : (k : ℚ) / j * (1 + ((a * j : ℕ) + 1 : ℚ) / ((j * c : ℕ) : ℚ)) ^ (a * j * k - 1) ≤
        fMargin (a * j) ^ (k - j)) : FacBound a j k c := by
  let m := a * j * k
  let u : ℚ := ((j * (c + a) + 1 : ℕ) : ℚ)
  let v : ℚ := ((k * c : ℕ) : ℚ)
  let x : ℚ := (a * j : ℕ)
  let y : ℚ := (a * k : ℕ)
  have hk : 0 < k := by omega
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hjq : (0 : ℚ) < (j : ℚ) := by positivity
  have he : (k : ℚ) / j * (u / v) = 1 + ((a * j : ℕ) + 1 : ℚ) / ((j * c : ℕ) : ℚ) := by
    unfold u v
    push_cast
    rw [div_mul_div_comm, add_div' ((a : ℚ) * j + 1) 1 ((j : ℚ) * c) (by positivity)]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  have hr : (k : ℚ) / j = y / x := by
    unfold y x
    push_cast
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  have hM : m - 1 + 1 = m := by
    have hp : 0 < m := by dsimp [m]; positivity
    omega
  have h' : (y / x) ^ m * (u / v) ^ (m - 1) * fNorm (a * k) ^ j ≤ fNorm (a * j) ^ k := by
    calc
      _ = ((k : ℚ) / j) * (1 + ((a * j : ℕ) + 1 : ℚ) / ((j * c : ℕ) : ℚ)) ^ (m - 1) *
          fNorm (a * k) ^ j := by
        rw [← he, mul_pow, hr, ← mul_assoc, ← pow_succ', hM]
      _ ≤ fMargin (a * j) ^ (k - j) * fNorm (a * k) ^ j :=
        mul_le_mul_of_nonneg_right h (pow_nonneg (fNorm_pos _).le _)
      _ ≤ _ := factorial_margin a j k hjk
  have hxf : fNorm (a * j) ^ k = (((a * j).factorial : ℚ) ^ k) / x ^ m := by
    rw [fNorm, div_pow, ← pow_mul]
  have hyf : fNorm (a * k) ^ j = (((a * k).factorial : ℚ) ^ j) / y ^ m := by
    rw [fNorm, div_pow, ← pow_mul, show a * k * j = m by dsimp [m]; ring]
  rw [hxf, hyf, div_pow, div_pow] at h'
  have ht : y ^ m / x ^ m * (u ^ (m - 1) / v ^ (m - 1)) *
      (((a * k).factorial : ℚ) ^ j / y ^ m) =
      (((a * k).factorial : ℚ) ^ j * u ^ (m - 1)) / (x ^ m * v ^ (m - 1)) := by
    rw [div_mul_div_comm, div_mul_div_comm]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  rw [ht] at h'
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp h'
  have hz : (((a * k).factorial : ℚ) ^ j * u ^ (m - 1)) ≤
      (((a * j).factorial : ℚ) ^ k * v ^ (m - 1)) := by
    have hpos : 0 < x ^ m := pow_pos hx _
    have hle : (((a * k).factorial : ℚ) ^ j * u ^ (m - 1)) * x ^ m / x ^ m ≤
        (((a * j).factorial : ℚ) ^ k * v ^ (m - 1)) :=
      (div_le_iff₀ hpos).mpr (hh.trans_eq (by ring))
    rwa [mul_div_cancel_right₀ _ hpos.ne'] at hle
  unfold FacBound
  dsimp [u, v, m] at hz
  exact_mod_cast hz

private theorem factorial_large (a j k c : ℕ) (ha : 0 < a) (hj : 2 ≤ j) (hjk : j < k)
    (hk : k < 2 * j) (hc : a ^ 2 * j * k < c) (hx : 16 ≤ a * j) : FacBound a j k c := by
  have hcp : 0 < c := by omega
  have hjp : 0 < j := by omega
  have hkp : 0 < k := by omega
  apply factorial_from_margin a j k c ha hjp hjk.le hcp
  let z : ℚ := ((a * j : ℕ) + 1 : ℚ) / ((j * c : ℕ) : ℚ)
  let m := a * j * k
  have hp : 0 < m := by dsimp [m]; positivity
  have hz : 0 ≤ z := by
    change 0 ≤ (((a * j : ℕ) : ℚ) + 1) / ((j * c : ℕ) : ℚ)
    exact div_nonneg (by positivity) (by positivity)
  have hzc : (m : ℚ) * z ≤ 4 / 3 := by
    have h1 : (3 : ℚ) ≤ (a : ℚ) * j := by exact_mod_cast (show 3 ≤ a * j by omega)
    have h2 : (a : ℚ) ^ 2 * j * k ≤ c := by exact_mod_cast hc.le
    have he : (m : ℚ) * z = (((a : ℚ) * j + 1) * ((a : ℚ) * k)) / c := by
      unfold z m
      push_cast
      rw [← mul_div_assoc]
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      ring
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ((4 : ℚ) / 3 * ((a : ℚ) * j)) * ((a : ℚ) * k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (4 : ℚ) / 3 * ((a : ℚ) ^ 2 * j * k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h4 : (1 + z) ^ (m - 1) ≤ 4 := by
    exact (pow_le_pow_right₀ (by linarith) (Nat.sub_le m 1)).trans (power_le_four z hz m hzc)
  have h6 : (6 : ℚ) ≤ fMargin (a * j) :=
    (show (6 : ℚ) ≤ fMargin 16 by norm_num [fMargin, fNorm, fStep, Nat.factorial]).trans (fMargin_monotone hx)
  have hr : 0 ≤ (k : ℚ) / j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  change (k : ℚ) / j * (1 + z) ^ (m - 1) ≤ fMargin (a * j) ^ (k - j)
  refine (mul_le_mul_of_nonneg_left h4 hr).trans ?_
  by_cases hd : k - j = 1
  · rw [hd, pow_one]
    have hh : (k : ℚ) / j ≤ 3 / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have h1 : (k : ℚ) = (j : ℚ) + 1 := by exact_mod_cast (show k = j + 1 by omega)
      have h2 : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      linarith
    exact (show (k : ℚ) / j * 4 ≤ 6 by linarith).trans h6
  · have hh : (k : ℚ) / j ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast hk.le
    calc
      _ ≤ 8 := by linarith
      _ ≤ (6 : ℚ) ^ 2 := by norm_num
      _ ≤ fMargin (a * j) ^ 2 := pow_le_pow_left₀ (by norm_num) h6 _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

private theorem factorial_c_mono (a j k c₀ c : ℕ) (hk : 0 < k) (hc₀ : 0 < c₀) (hc : c₀ ≤ c)
    (h : FacBound a j k c₀) : FacBound a j k c := by
  let r := a * j * k - 1
  have he : (j * (c + a) + 1) * (k * c₀) ≤ (j * (c₀ + a) + 1) * (k * c) := calc
    _ = j * k * c * c₀ + (j * a + 1) * k * c₀ := by ring
    _ ≤ j * k * c * c₀ + (j * a + 1) * k * c := Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
    _ = _ := by ring
  have hpow := Nat.pow_le_pow_left he r
  rw [mul_pow (j * (c + a) + 1), mul_pow (j * (c₀ + a) + 1)] at hpow
  unfold FacBound at h ⊢
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (k * c₀) ^ r by positivity)
  calc
    _ = (a * k).factorial ^ j * ((j * (c + a) + 1) ^ r * (k * c₀) ^ r) := by ring
    _ ≤ (a * k).factorial ^ j * ((j * (c₀ + a) + 1) ^ r * (k * c) ^ r) := Nat.mul_le_mul_left _ hpow
    _ = ((a * k).factorial ^ j * (j * (c₀ + a) + 1) ^ r) * (k * c) ^ r := by ring
    _ ≤ ((a * j).factorial ^ k * (k * c₀) ^ r) * (k * c) ^ r := Nat.mul_le_mul_right _ h
    _ = _ := by ring

private def cutoff : ℕ → ℕ → ℕ → ℕ
  | 1, 2, 3 => 14
  | 1, 3, 4 => 18
  | 1, 4, 5 => 24
  | 2, 2, 3 => 32
  | 3, 2, 3 => 57
  | a, j, k => a ^ 2 * j * k + 1

set_option maxHeartbeats 2000000 in
private theorem factorial_table : ∀ (a : Fin 8) (j : Fin 16) (k : Fin 32),
    0 < a.val → 2 ≤ j.val → j.val < k.val → k.val < 2 * j.val → a.val * j.val < 16 →
    FacBound a.val j.val k.val (cutoff a.val j.val k.val) := by decide +kernel

private theorem cutoff_pos (a j k : ℕ) : 0 < cutoff a j k := by
  unfold cutoff
  split <;> omega

private theorem factorial_good (a j k c : ℕ) (ha : 0 < a) (hj : 2 ≤ j) (hjk : j < k)
    (hk : k < 2 * j) (hc : a ^ 2 * j * k < c) (hcut : cutoff a j k ≤ c) : FacBound a j k c := by
  by_cases hx : 16 ≤ a * j
  · exact factorial_large a j k c ha hj hjk hk hc hx
  have ha' : a < 8 := by
    have h := Nat.mul_le_mul_left a hj
    omega
  have hj' : j < 16 := by
    have h : j ≤ a * j := Nat.le_mul_of_pos_left j ha
    omega
  have hk' : k < 32 := by omega
  exact factorial_c_mono a j k _ c (by omega) (cutoff_pos a j k) hcut
    (factorial_table ⟨a, ha'⟩ ⟨j, hj'⟩ ⟨k, hk'⟩ ha hj hjk hk (show a * j < 16 from Nat.not_le.mp hx))

private theorem good_coeff_bound (a b j k i : ℕ) (ha : 0 < a) (hab : a ≤ b) (hj : 2 ≤ j)
    (hjk : j < k) (hc : a ^ 2 * j * k < b - a) (hF : FacBound a j k (b - a))
    (hi : a * (b - a) * j * (k - j) * k / 2 ≤ i) (hi₂ : 2 * i ≤ j * k ^ 2 * a * (b - a)) :
    (X ^ (a * (b - a) * j * (k - j) * k / 2) * gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
      (gaussianBinomial (k * b) (k * a) ^ j).coeff i := by
  let c := b - a
  let M := a * j * k
  let A := k * c
  let B := j * b - 1
  let s := a * c * j * (k - j) * k / 2
  let T := k * triangular (a * j)
  let t := i - s
  have hb : b = c + a := by dsimp [c]; omega
  have hjp : 0 < j := by omega
  have hkp : 0 < k := by omega
  have hbp : 0 < b := by omega
  have hB₀ : 0 < j * b := Nat.mul_pos hjp hbp
  have hx : 0 < a * j := Nat.mul_pos ha hjp
  have hM : 0 < M := Nat.mul_pos hx hkp
  have B₁ : B + 1 = j * b := by dsimp [B]; omega
  have B₂ : B + 2 = j * (c + a) + 1 := by rw [← hb]; dsimp [B]; omega
  have A₁ : A + a * k = k * b := calc
    _ = k * (c + a) := by dsimp [A]; ring
    _ = _ := congrArg (k * ·) hb.symm
  have hA : A = j * c + (k - j) * c := by
    dsimp [A]
    rw [← Nat.add_mul, Nat.add_sub_of_le hjk.le]
  have hB : B = j * c + (a * j - 1) := by
    dsimp [B]
    rw [hb, Nat.mul_add, Nat.mul_comm j a]
    omega
  have ha2 : a * j ≤ a ^ 2 * j * k := by
    calc
      a * j ≤ (a * j) * (a * k) := Nat.le_mul_of_pos_right _ (Nat.mul_pos ha hkp)
      _ = _ := by ring
  have hca : a * j < c := ha2.trans_lt hc
  have hprod : c ≤ (k - j) * c := Nat.le_mul_of_pos_left _ (by omega)
  have hAB : B + 2 ≤ A := by omega
  have hAB' : A - B + (a * j - 1) = (k - j) * c := by omega
  have hs : 2 * s = M * ((k - j) * c) := by
    let z := a * c * j * (k - j) * k
    have hdiv : 2 ∣ z := by
      have hd : 2 ∣ (a * c) * (j * (k - j) * k) := dvd_mul_of_dvd_right (even_mul_sub_mul j k hjk.le) _
      dsimp [z]
      convert hd using 1
      ring
    calc
      2 * s = z := by change 2 * (z / 2) = z; rw [Nat.mul_comm]; exact Nat.div_mul_cancel hdiv
      _ = _ := by dsimp [z, M]; ring
  have hT : 2 * T = M * (a * j - 1) := calc
    _ = k * (2 * triangular (a * j)) := by dsimp [T]; ring
    _ = _ := by rw [two_triangular]; dsimp [M]; ring
  have hst : 2 * s = M * (A - B) + 2 * T := by rw [hs, hT, ← Nat.mul_add, hAB']
  have hTs : T ≤ s := by omega
  let d := s - T
  let u := t + T
  have hd : 2 * d = M * (A - B) := by dsimp [d]; omega
  have hui : u + d = i := calc
    _ = t + (T + (s - T)) := Nat.add_assoc _ _ _
    _ = t + s := by rw [Nat.add_sub_of_le hTs]
    _ = i := Nat.sub_add_cancel (show s ≤ i from hi)
  have hiA : 2 * i ≤ M * A := hi₂.trans_eq (by dsimp [M, A, c]; ring)
  have hiB : 2 * u ≤ M * B := by
    have h := Nat.mul_add M B (A - B)
    rw [Nat.add_sub_of_le (by omega : B ≤ A)] at h
    have he : 2 * i = 2 * u + M * (A - B) := by rw [← hui, Nat.mul_add, hd]
    omega
  have hMm : M - 1 + 1 = M := by omega
  have hU := interval_compare A B (M - 1) u d hAB (by rw [hMm]; exact hiB) (by rw [hMm]; exact hd)
  rw [hMm, hui] at hU
  have huR := coeff_le_pow (gaussian_le_interval B (a * j)) k u
  rw [B₁, mul_pow, mul_pow, ← map_pow, ← pow_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul_eq] at huR
  have hhT : triangular (a * j) * k = T := Nat.mul_comm _ _
  rw [hhT, if_pos (by dsimp [u]; omega), show u - T = t by dsimp [u]; omega,
    Nat.mul_comm a j] at huR
  have huL := coeff_le_pow (interval_le_gaussian A (a * k)) j i
  rw [A₁, ← pow_mul, mul_pow, ← map_pow, coeff_C_mul, Nat.mul_comm a k] at huL
  have hR : j * a * k = M := by dsimp [M]; ring
  have hL : k * a * j = M := by dsimp [M]; ring
  rw [← pow_mul, hR] at huR
  have huL' : (interval A ^ M).coeff i ≤ (a * k).factorial ^ j * (gaussianBinomial (k * b) (k * a) ^ j).coeff i := by
    rw [← hL, Nat.mul_comm a k]
    exact huL
  have huR' : (a * j).factorial ^ k * (gaussianBinomial (j * b) (j * a) ^ k).coeff t ≤ (interval B ^ M).coeff u := by
    rwa [Nat.mul_comm a j]
  let F := (a * j).factorial ^ k
  let G := (a * k).factorial ^ j
  let R := (gaussianBinomial (j * b) (j * a) ^ k).coeff t
  let L := (gaussianBinomial (k * b) (k * a) ^ j).coeff i
  let P := A ^ (M - 1)
  let Q := (B + 2) ^ (M - 1)
  have hfact : G * Q ≤ F * P := by dsimp [Q]; rw [B₂]; exact hF
  have hRP : R * (F * P) ≤ L * (F * P) := calc
    _ = (F * R) * P := by ring
    _ ≤ (interval B ^ M).coeff u * P := Nat.mul_le_mul_right _ huR'
    _ ≤ (interval A ^ M).coeff i * Q := hU
    _ ≤ (G * L) * Q := Nat.mul_le_mul_right _ huL'
    _ = L * (G * Q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hfact
  have hP : 0 < F * P := by
    dsimp [F, P]
    apply Nat.mul_pos (pow_pos (Nat.factorial_pos _) _)
    exact pow_pos (by omega) _
  rw [coeff_X_pow_mul_eq, if_pos hi]
  exact Nat.le_of_mul_le_mul_right hRP hP


private def qProd (q w : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => qProd q w r * (q ^ (w + r + 1) - 1)

private def evalGaussian (q w r : ℕ) : ℕ := qProd q w r / qProd q 0 r

private def guardMask (bits d : ℕ) :=
  let q := 2 ^ (bits + 1)
  2 ^ bits * ((chunkPow q d - 1) / (q - 1))

private def guardCheck (bits d x y : ℕ) : Bool :=
  let q := 2 ^ (bits + 1)
  let mask := guardMask bits d
  let upper := chunkPow q d
  decide (((y % upper + mask - x % upper) &&& mask) = mask)

private def laneBits (a j k : ℕ) := 8 * (a * j * k)

private def smallCheck (a j k c : ℕ) : Bool :=
  let bits := laneBits a j k
  let q := 2 ^ (bits + 1)
  let s := a * c * j * (k - j) * k / 2
  guardCheck bits (j * k ^ 2 * a * c / 2 + 1)
    (chunkPow q s * evalGaussian q (j * c) (j * a) ^ k)
    (evalGaussian q (k * c) (k * a) ^ j)

private noncomputable def pack (q : ℕ) (p : Polynomial ℕ) : ℕ :=
  p.sum fun i v => v * q ^ i

private theorem pack_monomial (q i v : ℕ) : pack q (monomial i v) = v * q ^ i := by
  unfold pack
  rw [sum_monomial_index _ _ (by simp)]

private theorem pack_X (q i : ℕ) : pack q (X ^ i) = q ^ i := by
  rw [X_pow_eq_monomial, pack_monomial, one_mul]

private theorem pack_add (q : ℕ) (p r : Polynomial ℕ) : pack q (p + r) = pack q p + pack q r := by
  unfold pack
  apply sum_add_index <;> simp [add_mul]

private theorem pack_mul (q : ℕ) (p r : Polynomial ℕ) : pack q (p * r) = pack q p * pack q r := by
  induction p using Polynomial.induction_on' with
  | add p p' h₁ h₂ => simp only [add_mul, pack_add, h₁, h₂]
  | monomial i a =>
    induction r using Polynomial.induction_on' with
    | add p p' h₁ h₂ => simp only [mul_add, pack_add, h₁, h₂]
    | monomial j b => rw [monomial_mul_monomial, pack_monomial, pack_monomial, pack_monomial, pow_add]; ring

private theorem pack_zero (q : ℕ) : pack q 0 = 0 := by simp [pack]

private theorem pack_one (q : ℕ) : pack q 1 = 1 := by simpa only [pow_zero] using pack_X q 0

private theorem pack_pow (q : ℕ) (p : Polynomial ℕ) (n : ℕ) : pack q (p ^ n) = pack q p ^ n := by
  induction n with
  | zero => simp [pack_one]
  | succ n ih => rw [pow_succ, pack_mul, ih, pow_succ]

private theorem qProd_first (q w r : ℕ) : qProd q w (r + 1) = (q ^ (w + 1) - 1) * qProd q (w + 1) r := by
  induction r with
  | zero => simp [qProd]
  | succ r ih =>
    rw [qProd, ih, qProd, mul_assoc, show w + (r + 1) + 1 = w + 1 + r + 1 by omega]

private theorem qProd_pos (q w r : ℕ) (hq : 1 < q) : 0 < qProd q w r := by
  induction r with
  | zero => simp [qProd]
  | succ r ih =>
    rw [qProd]
    exact Nat.mul_pos ih (by have h := Nat.one_lt_pow (show w + r + 1 ≠ 0 by omega) hq; omega)

private theorem packGaussianProd (q w r : ℕ) (hq : 1 < q) :
    pack q (gaussianBinomial (w + r) r) * qProd q 0 r = qProd q w r := by
  induction w generalizing r with
  | zero => simp [gb_self, pack_one]
  | succ w ihw =>
    induction r with
    | zero => simp [gb_zero_right, pack_one, qProd]
    | succ r ihr =>
      have heq : gaussianBinomial (w + 1 + (r + 1)) (r + 1) =
          gaussianBinomial (w + 1 + r) r + X ^ (r + 1) * gaussianBinomial (w + (r + 1)) (r + 1) := by
        rw [show w + 1 + (r + 1) = w + 1 + r + 1 by omega, gaussianBinomial]
        rw [show w + 1 + r = w + (r + 1) by omega]
      rw [heq, pack_add, pack_mul, pack_X, add_mul, mul_assoc (q ^ (r + 1)), ihw]
      have h₁ : pack q (gaussianBinomial (w + 1 + r) r) * qProd q 0 (r + 1) =
          qProd q (w + 1) r * (q ^ (r + 1) - 1) := by
        rw [qProd, zero_add, ← mul_assoc, ihr]
      rw [h₁, qProd_first q w r]
      change _ = qProd q (w + 1) r * (q ^ (w + 1 + r + 1) - 1)
      have hq1 := Nat.one_le_pow (r + 1) q (by omega)
      have hq2 := Nat.one_le_pow (w + 1) q (by omega)
      have hs : (q ^ (r + 1) - 1) + q ^ (r + 1) * (q ^ (w + 1) - 1) = q ^ (w + 1 + r + 1) - 1 := by
        have he : q ^ (r + 1) * (q ^ (w + 1) - 1) + q ^ (r + 1) = q ^ (w + 1 + r + 1) := by
          calc
            _ = q ^ (r + 1) * ((q ^ (w + 1) - 1) + 1) := by rw [Nat.mul_add, mul_one]
            _ = _ := by
              rw [Nat.sub_add_cancel hq2, ← pow_add]
              congr 1
              omega
        omega
      calc
        _ = qProd q (w + 1) r * ((q ^ (r + 1) - 1) + q ^ (r + 1) * (q ^ (w + 1) - 1)) := by ring
        _ = _ := by rw [hs]

private theorem pack_gaussian (q w r : ℕ) (hq : 1 < q) :
    pack q (gaussianBinomial (w + r) r) = evalGaussian q w r := by
  rw [evalGaussian, ← packGaussianProd q w r hq, Nat.mul_div_cancel _ (qProd_pos q 0 r hq)]

private theorem pack_at_one (n r : ℕ) : pack 1 (gaussianBinomial n r) = n.choose r := by
  induction n generalizing r with
  | zero => cases r <;> simp [gaussianBinomial, pack_zero, pack_one]
  | succ n ih =>
    cases r with
    | zero => simp [gb_zero_right, pack_one]
    | succ r => rw [gaussianBinomial, pack_add, pack_mul, pack_X, one_pow, one_mul, ih, ih, Nat.choose_succ_succ]

private theorem choose_le_power (n r : ℕ) : n.choose r ≤ n ^ r := by
  induction n generalizing r with
  | zero => cases r <;> simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ]
      calc
        _ ≤ n ^ r + n ^ (r + 1) := Nat.add_le_add (ih _) (ih _)
        _ = (n + 1) * n ^ r := by rw [pow_succ, add_mul]; ring
        _ ≤ (n + 1) * (n + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
        _ = _ := (pow_succ' _ _).symm

private theorem coeff_le_pack_one (p : Polynomial ℕ) (i : ℕ) : p.coeff i ≤ pack 1 p := by
  by_cases h : p.coeff i = 0
  · simp [h]
  unfold pack
  rw [sum_def]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr h)

private theorem pack_range (q : ℕ) (p : Polynomial ℕ) (N : ℕ) (h : ∀ j ∈ p.support, j < N) :
    pack q p = ∑ j ∈ Finset.range N, p.coeff j * q ^ j := by
  unfold pack
  rw [sum_def]
  apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (h _ hj))
  intro j _ hj
  have he : p.coeff j = 0 := by by_contra hn; exact hj (mem_support_iff.mpr hn)
  simp [he]

private theorem digits_of_range (q N : ℕ) (f : ℕ → ℕ) (hq : 0 < q) (hf : ∀ i < N, f i < q)
    (i : ℕ) (hi : i < N) : ((∑ j ∈ Finset.range N, f j * q ^ j) / q ^ i) % q = f i := by
  induction N generalizing f i with
  | zero => omega
  | succ N ih =>
    have he : (∑ j ∈ Finset.range (N + 1), f j * q ^ j) = f 0 + q * (∑ j ∈ Finset.range N, f (j + 1) * q ^ j) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]; ring
    rw [he]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf _ hi)]
    | succ i =>
      rw [pow_succ' q i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      exact ih (fun j => f (j + 1)) (fun j hj => hf _ (by omega)) i (by omega)

private def encode (q d : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range d, f j * q ^ j

private theorem encode_lt (q d : ℕ) (f : ℕ → ℕ) (hf : ∀ i < d, f i < q) : encode q d f < q ^ d := by
  induction d with
  | zero => simp [encode]
  | succ d ih =>
    have h := ih (fun i hi => hf _ (by omega))
    unfold encode at h ⊢
    rw [Finset.sum_range_succ, pow_succ]
    calc
      _ < q ^ d + f d * q ^ d := Nat.add_lt_add_right h _
      _ = (f d + 1) * q ^ d := by ring
      _ ≤ _ := by rw [mul_comm (q ^ d) q]; exact Nat.mul_le_mul_right _ (hf d (by omega))

private theorem pack_mod (q d : ℕ) (p : Polynomial ℕ) (h : ∀ i < d, p.coeff i < q) :
    pack q p % q ^ d = encode q d p.coeff := by
  let N := max (p.support.sup id + 1) d
  have hN (j : ℕ) (hj : j ∈ p.support) : j < N := by
    have h₁ : j ≤ p.support.sup id := Finset.le_sup (f := id) hj
    exact (Nat.lt_succ_of_le h₁).trans_le (le_max_left _ _)
  have hNd : d ≤ N := le_max_right _ _
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hNd
  rw [pack_range q p N hN, hr, Finset.sum_range_add]
  have he : (∑ i ∈ Finset.range r, p.coeff (d + i) * q ^ (d + i)) =
      q ^ d * (∑ i ∈ Finset.range r, p.coeff (d + i) * q ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]; ring
  rw [he, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (encode_lt q d p.coeff h)

private theorem geom_exact (q d : ℕ) (hq : 1 < q) :
    (∑ j ∈ Finset.range d, q ^ j) = (q ^ d - 1) / (q - 1) := by
  have he : (∑ j ∈ Finset.range d, q ^ j) * (q - 1) + 1 = q ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, pow_succ]
      calc
        _ = ((∑ j ∈ Finset.range d, q ^ j) * (q - 1) + 1) + q ^ d * (q - 1) := by ring
        _ = q ^ d * (q - 1 + 1) := by rw [ih, Nat.mul_add, mul_one]; ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [← he, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

private theorem encode_mask (bits d : ℕ) :
    encode (2 ^ (bits + 1)) d (fun _ => 2 ^ bits) = guardMask bits d := by
  simp only [encode, guardMask, chunkPow_eq]
  rw [← Finset.mul_sum, geom_exact]
  exact Nat.one_lt_pow (by omega) (by decide)

private theorem topBit_iff (bits x : ℕ) (h : x < 2 ^ (bits + 1)) :
    x.testBit bits = true ↔ 2 ^ bits ≤ x := by
  have hp : 0 < (2 : ℕ) ^ bits := by positivity
  have hl : x / 2 ^ bits < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← pow_succ' 2 bits]; exact h)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.mod_eq_of_lt hl]
  have he : x / 2 ^ bits = 1 ↔ 1 ≤ x / 2 ^ bits := by omega
  rw [he, Nat.le_div_iff_mul_le hp, one_mul]

private theorem bit_at_digit (bits z i : ℕ) :
    ((z / (2 ^ (bits + 1)) ^ i) % (2 ^ (bits + 1))).testBit bits = z.testBit ((bits + 1) * i + bits) := by
  rw [Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow]
  simp [Nat.add_comm]

-- A guard bit per radix digit prevents borrow from crossing a coefficient boundary.
private theorem mask_coeff_le (bits d : ℕ) (p r : Polynomial ℕ) (hp : ∀ i, p.coeff i < 2 ^ bits)
    (hr : ∀ i, r.coeff i < 2 ^ bits) (h : guardCheck bits d (pack (2 ^ (bits + 1)) p) (pack (2 ^ (bits + 1)) r) = true)
    (i : ℕ) (hi : i < d) : p.coeff i ≤ r.coeff i := by
  let K : ℕ := 2 ^ bits
  let q : ℕ := 2 ^ (bits + 1)
  let g := guardMask bits d
  let z := pack q r % q ^ d + g - pack q p % q ^ d
  let f (j : ℕ) := r.coeff j + K - p.coeff j
  have hq : 0 < q := by dsimp [q]; positivity
  have hqy : q = K + K := by dsimp [q, K]; rw [pow_succ]; ring
  have hz : z = encode q d f := by
    dsimp only [z]
    rw [pack_mod _ _ _ (fun j _ => (hr j).trans (by omega)), pack_mod _ _ _ (fun j _ => (hp j).trans (by omega))]
    have he : encode q d p.coeff + encode q d f = encode q d r.coeff + g := by
      have hg : g = encode q d (fun _ => K) := (encode_mask bits d).symm
      rw [hg]
      unfold encode
      simp only [← Finset.sum_add_distrib, ← Nat.add_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (· * q ^ j) (Nat.add_sub_of_le ((hp j).le.trans (Nat.le_add_left _ _)))
    omega
  have hm : (z &&& g) = g := by
    have h' := of_decide_eq_true h
    simpa only [chunkPow_eq] using h'
  have hb := congrArg (fun x : ℕ => x.testBit ((bits + 1) * i + bits)) hm
  rw [Nat.testBit_and, ← bit_at_digit bits z i, ← bit_at_digit bits g i] at hb
  have hzg : (z / q ^ i) % q = f i := by
    rw [hz]
    exact digits_of_range q d f hq (fun j _ => by
      have hh : r.coeff j < K := hr j
      dsimp [f]
      omega) i hi
  have hgg : (g / q ^ i) % q = K := by
    change (guardMask bits d / q ^ i) % q = K
    rw [← encode_mask bits d]
    exact digits_of_range q d (fun _ => K) hq (fun _ _ => by omega) i hi
  change ((z / q ^ i % q).testBit bits && (g / q ^ i % q).testBit bits) = (g / q ^ i % q).testBit bits at hb
  rw [hzg, hgg, (topBit_iff bits K (by change K < q; omega)).mpr le_rfl] at hb
  have hf : f i < q := by
    have hh : r.coeff i < K := hr i
    dsimp [f]
    omega
  have hfi : K ≤ f i := (topBit_iff bits (f i) hf).mp (by simpa using hb)
  dsimp [f] at hfi
  have hp' : p.coeff i < K := hp i
  omega

private theorem small_apply (a j k c i : ℕ) (ha : 0 < a) (hj : 0 < j) (hjk : j ≤ k)
    (hkb : k * (c + a) < 256) (h : smallCheck a j k c = true) (hi : 2 * i ≤ j * k ^ 2 * a * c) :
    (X ^ (a * c * j * (k - j) * k / 2) * gaussianBinomial (j * (c + a)) (j * a) ^ k).coeff i ≤
      (gaussianBinomial (k * (c + a)) (k * a) ^ j).coeff i := by
  let s := a * c * j * (k - j) * k / 2
  let M := a * j * k
  let bits := laneBits a j k
  let q := 2 ^ (bits + 1)
  let p := X ^ s * gaussianBinomial (j * (c + a)) (j * a) ^ k
  let r := gaussianBinomial (k * (c + a)) (k * a) ^ j
  have hm : 0 < M := by dsimp [M]; exact Nat.mul_pos (Nat.mul_pos ha hj) (by omega)
  have hq : 1 < q := Nat.one_lt_pow (by omega) (by decide)
  have hbase : (2 : ℕ) ^ bits = 256 ^ M := by dsimp [bits, laneBits]; rw [pow_mul]; rfl
  have pack_lt (x y : ℕ) (hxy : x ≤ k) (hM : x * a * y = M) :
      pack 1 (gaussianBinomial (x * (c + a)) (x * a) ^ y) < 2 ^ bits := by
    rw [pack_pow, pack_at_one, hbase]
    calc
      _ ≤ ((x * (c + a)) ^ (x * a)) ^ y := Nat.pow_le_pow_left (choose_le_power _ _) _
      _ = (x * (c + a)) ^ M := by rw [← pow_mul, hM]
      _ < _ := Nat.pow_lt_pow_left ((Nat.mul_le_mul_right _ hxy).trans_lt hkb) hm.ne'
  have hp (n : ℕ) : p.coeff n < 2 ^ bits := by
    apply (coeff_le_pack_one p n).trans_lt
    dsimp [p]
    rw [pack_mul, pack_X, one_pow, one_mul]
    exact pack_lt j k hjk (by dsimp [M]; ring)
  have hr (n : ℕ) : r.coeff n < 2 ^ bits :=
    (coeff_le_pack_one r n).trans_lt (pack_lt k j le_rfl (by dsimp [M]; ring))
  have hL : pack q p = q ^ s * evalGaussian q (j * c) (j * a) ^ k := by
    dsimp [p]
    rw [pack_mul, pack_X, pack_pow, Nat.mul_add, pack_gaussian _ _ _ hq]
  have hR : pack q r = evalGaussian q (k * c) (k * a) ^ j := by
    dsimp [r]
    rw [pack_pow, Nat.mul_add, pack_gaussian _ _ _ hq]
  have he : i < j * k ^ 2 * a * c / 2 + 1 := by omega
  apply mask_coeff_le bits _ p r hp hr _ i he
  change guardCheck bits _ (pack q p) (pack q r) = true
  rw [hL, hR]
  simpa only [smallCheck, chunkPow_eq] using h

-- All coefficient comparisons left by the five exceptional cutoffs.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table123 : ∀ c : Fin 7, smallCheck 1 2 3 (c.val + 7) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table134 : ∀ c : Fin 5, smallCheck 1 3 4 (c.val + 13) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table145 : ∀ c : Fin 3, smallCheck 1 4 5 (c.val + 21) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table223 : ∀ c : Fin 7, smallCheck 2 2 3 (c.val + 25) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table323 : ∀ c : Fin 2, smallCheck 3 2 3 (c.val + 55) = true := by decide +kernel

private theorem check_from_table {a j k c low len : ℕ}
    (tab : ∀ t : Fin len, smallCheck a j k (t.val + low) = true)
    (hl : low ≤ c) (hh : c < low + len) : smallCheck a j k c = true := by
  let t : Fin len := ⟨c - low, by omega⟩
  have h : smallCheck a j k (c - low + low) = true := tab t
  rwa [Nat.sub_add_cancel hl] at h

private theorem exceptional_checked (a j k c : ℕ) (hc : a ^ 2 * j * k < c) (hcut : c < cutoff a j k) :
    smallCheck a j k c = true ∧ k * (c + a) < 256 := by
  unfold cutoff at hcut
  split at hcut
  · exact ⟨check_from_table (low := 7) table123 (by omega) (by omega), by omega⟩
  · exact ⟨check_from_table (low := 13) table134 (by omega) (by omega), by omega⟩
  · exact ⟨check_from_table (low := 21) table145 (by omega) (by omega), by omega⟩
  · exact ⟨check_from_table (low := 25) table223 (by omega) (by omega), by omega⟩
  · exact ⟨check_from_table (low := 55) table323 (by omega) (by omega), by omega⟩
  · omega

end H2Proof

open H2Proof in
theorem OMA.solution : OMA.R_mo_330620_R1.H2 := by
  unfold OMA.R_mo_330620_R1.H2
  intro a b j k ha hab hc hj hjk hk _
  dsimp only
  intro i hi hi₂
  by_cases hcut : cutoff a j k ≤ b - a
  · exact good_coeff_bound a b j k i ha (by omega) hj hjk hc
      (factorial_good a j k (b - a) ha hj hjk hk hc hcut) hi.le hi₂
  · let c := b - a
    have hb : b = c + a := by dsimp [c]; omega
    obtain ⟨hcheck, hkb⟩ := exceptional_checked a j k c hc (Nat.lt_of_not_ge hcut)
    have h := small_apply a j k c i ha (by omega) hjk.le hkb hcheck hi₂
    rwa [← hb] at h
