import OMAStatements.S_mo_350213
import Mathlib

/-!
Proof for mo-350213. With S(q) = sum |q_l|^2 and T(q) = sum <q_l, q_(l+1)>, one has
Omega(a)(q) = (cos a S - T)/sin a, so W = {-c <= a <= 0, cos a * S(q) <= T(q)} (at a = 0 this is
S = T, i.e. q diagonal). The cosine and sine waves of frequency f in 0..m (tensored with the unit
vectors of R^n) form an orthogonal basis of eigenvectors of the symmetrised shift (eigenvalue
cos(2 pi f/N)); V+ is spanned by those with cos(2 pi f/N) > cos c, of dimension n + 2 n I.
f = coordinates of the V+ part, g(v) = (-c, v), H(s,(a,q)) = ((1-s)a - s c, q+ + (1-s) q-);
cos is monotone on [-pi, 0], so H stays in W; f is proper since q- is controlled by q+ on W,
and g, H are proper because f o g = id and f o H = f o snd.
-/

namespace OMA.P_mo_350213

open OMA.S_mo_350213

/-! ## Waves on `ZMod (2m+1)` -/

abbrev Sp (m n : ℕ) := ZMod (2 * m + 1) → Fin n → ℝ

noncomputable def th (m f : ℕ) : ℝ := 2 * Real.pi * (f : ℝ) / ((2 * m + 1 : ℕ) : ℝ)

noncomputable def wc (m f : ℕ) (k : ZMod (2 * m + 1)) : ℝ := Real.cos (th m f * (k.val : ℝ))

noncomputable def ws (m f : ℕ) (k : ZMod (2 * m + 1)) : ℝ := Real.sin (th m f * (k.val : ℝ))

theorem N_pos (m : ℕ) : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity

theorem th_mul_N (m f : ℕ) : th m f * ((2 * m + 1 : ℕ) : ℝ) = (f : ℝ) * (2 * Real.pi) := by
  have h := (N_pos m).ne'
  unfold th
  field_simp

theorem exists_val_intCast (m : ℕ) (z : ℤ) : ∃ t : ℤ,
    (((z : ZMod (2 * m + 1)).val : ℕ) : ℝ) = (z : ℝ) + ((2 * m + 1 : ℕ) : ℝ) * (t : ℝ) := by
  refine ⟨-(z / ((2 * m + 1 : ℕ) : ℤ)), ?_⟩
  have h : (((z : ZMod (2 * m + 1)).val : ℕ) : ℤ) = z % ((2 * m + 1 : ℕ) : ℤ) :=
    ZMod.val_intCast z
  have h' : (((z : ZMod (2 * m + 1)).val : ℕ) : ℝ) = (((z % ((2 * m + 1 : ℕ) : ℤ) : ℤ)) : ℝ) := by
    rw [← h]; norm_cast
  rw [h', Int.emod_def]
  push_cast
  ring

private theorem angle_intCast (m f : ℕ) (z : ℤ) :
    ∃ t : ℤ, th m f * (((z : ZMod (2 * m + 1)).val : ℝ)) = th m f * z + (t : ℝ) * (2 * Real.pi) := by
  obtain ⟨t, ht⟩ := exists_val_intCast m z
  refine ⟨(f : ℤ) * t, ?_⟩
  have h := th_mul_N m f
  rw [ht, Int.cast_mul, Int.cast_natCast]
  linear_combination (t : ℝ) * h

theorem wc_intCast (m f : ℕ) (z : ℤ) : wc m f (z : ZMod (2 * m + 1)) = Real.cos (th m f * z) := by
  obtain ⟨t, ht⟩ := angle_intCast m f z
  rw [wc, ht, Real.cos_add_int_mul_two_pi]

theorem ws_intCast (m f : ℕ) (z : ℤ) : ws m f (z : ZMod (2 * m + 1)) = Real.sin (th m f * z) := by
  obtain ⟨t, ht⟩ := angle_intCast m f z
  rw [ws, ht, Real.sin_add_int_mul_two_pi]

theorem cast_val_add_one (m : ℕ) (k : ZMod (2 * m + 1)) :
    ((((k.val : ℤ) + 1 : ℤ)) : ZMod (2 * m + 1)) = k + 1 := by simp

theorem cast_val_sub_one (m : ℕ) (k : ZMod (2 * m + 1)) :
    ((((k.val : ℤ) - 1 : ℤ)) : ZMod (2 * m + 1)) = k - 1 := by simp

theorem cast_neg_val (m : ℕ) (k : ZMod (2 * m + 1)) :
    (((-(k.val : ℤ)) : ℤ) : ZMod (2 * m + 1)) = -k := by simp

theorem wc_shift (m f : ℕ) (k : ZMod (2 * m + 1)) :
    wc m f (k + 1) + wc m f (k - 1) = 2 * Real.cos (th m f) * wc m f k := by
  rw [← cast_val_add_one, ← cast_val_sub_one, wc_intCast, wc_intCast, wc]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [mul_add, mul_sub, mul_one, Real.cos_add, Real.cos_sub]
  ring

theorem ws_shift (m f : ℕ) (k : ZMod (2 * m + 1)) :
    ws m f (k + 1) + ws m f (k - 1) = 2 * Real.cos (th m f) * ws m f k := by
  rw [← cast_val_add_one, ← cast_val_sub_one, ws_intCast, ws_intCast, ws]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [mul_add, mul_sub, mul_one, Real.sin_add, Real.sin_sub]
  ring

theorem wc_neg (m f : ℕ) (k : ZMod (2 * m + 1)) : wc m f (-k) = wc m f k := by
  rw [← cast_neg_val, wc_intCast, wc]
  simp only [Int.cast_neg, Int.cast_natCast, mul_neg, Real.cos_neg]

theorem ws_neg (m f : ℕ) (k : ZMod (2 * m + 1)) : ws m f (-k) = -ws m f k := by
  rw [← cast_neg_val, ws_intCast, ws]
  simp only [Int.cast_neg, Int.cast_natCast, mul_neg, Real.sin_neg]

theorem sum_wc_ws (m f : ℕ) : ∑ k : ZMod (2 * m + 1), wc m f k * ws m f k = 0 := by
  have h : ∑ k : ZMod (2 * m + 1), wc m f (-k) * ws m f (-k) =
      ∑ k : ZMod (2 * m + 1), wc m f k * ws m f k :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => rfl)
  simp only [wc_neg, ws_neg, mul_neg, Finset.sum_neg_distrib] at h
  linarith

theorem th_nonneg (m f : ℕ) : 0 ≤ th m f := by unfold th; positivity

theorem th_lt_pi (m f : ℕ) (hf : f ≤ m) : th m f < Real.pi := by
  unfold th
  rw [div_lt_iff₀ (N_pos m)]
  have h1 : (2 * (f : ℝ)) < ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    have : (f : ℝ) ≤ m := by exact_mod_cast hf
    linarith
  nlinarith [Real.pi_pos]

/-! ## Frequencies and the vectors `bv` -/

def freq (m : ℕ) : Fin (m + 1) ⊕ Fin m → ℕ
  | Sum.inl l => l.val
  | Sum.inr l => l.val + 1

noncomputable def wave (m : ℕ) : Fin (m + 1) ⊕ Fin m → ZMod (2 * m + 1) → ℝ
  | Sum.inl l => wc m l.val
  | Sum.inr l => ws m (l.val + 1)

noncomputable def mu (m : ℕ) (s : Fin (m + 1) ⊕ Fin m) : ℝ := Real.cos (th m (freq m s))

theorem freq_le (m : ℕ) (s : Fin (m + 1) ⊕ Fin m) : freq m s ≤ m := by
  cases s with
  | inl l => have := l.isLt; simp only [freq]; omega
  | inr l => have := l.isLt; simp only [freq]; omega

theorem wave_shift (m : ℕ) (s : Fin (m + 1) ⊕ Fin m) (k : ZMod (2 * m + 1)) :
    wave m s (k + 1) + wave m s (k - 1) = 2 * mu m s * wave m s k := by
  cases s with
  | inl l => exact wc_shift m l.val k
  | inr l => exact ws_shift m (l.val + 1) k

theorem mu_ne (m : ℕ) (s s' : Fin (m + 1) ⊕ Fin m) (h : freq m s ≠ freq m s') :
    mu m s ≠ mu m s' := by
  intro heq
  have h1 := Real.injOn_cos ⟨th_nonneg m _, (th_lt_pi m _ (freq_le m s)).le⟩
    ⟨th_nonneg m _, (th_lt_pi m _ (freq_le m s')).le⟩ heq
  apply h
  have hc : (2 * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ≠ 0 := by
    have := N_pos m; positivity
  have key : ((freq m s : ℕ) : ℝ) = ((freq m s' : ℕ) : ℝ) := by
    apply mul_left_cancel₀ hc
    calc 2 * Real.pi / ((2 * m + 1 : ℕ) : ℝ) * (freq m s : ℝ) = th m (freq m s) := by
          unfold th; ring
      _ = th m (freq m s') := h1
      _ = 2 * Real.pi / ((2 * m + 1 : ℕ) : ℝ) * (freq m s' : ℝ) := by unfold th; ring
  exact_mod_cast key

abbrev Jx (m n : ℕ) := Fin n × (Fin (m + 1) ⊕ Fin m)

noncomputable def bv (m n : ℕ) (j : Jx m n) : Sp m n := fun k r => if r = j.1 then wave m j.2 k else 0

/-! ## Bilinear forms -/

private noncomputable def shiftPairing (m n : ℕ)
    (σ : ZMod (2 * m + 1) → ZMod (2 * m + 1)) : Sp m n →ₗ[ℝ] Sp m n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ k, ∑ r, x k r * y (σ k) r)
    (fun x x' y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun a x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y y' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun a x y => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])

noncomputable def ip (m n : ℕ) := shiftPairing m n id

noncomputable def sh (m n : ℕ) := shiftPairing m n (· + 1)

noncomputable def Bf (m n : ℕ) : Sp m n →ₗ[ℝ] Sp m n →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • (sh m n + (sh m n).flip)

theorem ip_apply (m n : ℕ) (x y : Sp m n) : ip m n x y = ∑ k, ∑ r, x k r * y k r := rfl

theorem sh_apply (m n : ℕ) (x y : Sp m n) : sh m n x y = ∑ k, ∑ r, x k r * y (k + 1) r := rfl

theorem Bf_apply (m n : ℕ) (x y : Sp m n) : Bf m n x y = (sh m n x y + sh m n y x) / 2 := by
  simp only [Bf, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, smul_eq_mul]
  ring

theorem ip_comm (m n : ℕ) (x y : Sp m n) : ip m n x y = ip m n y x := by
  simp only [ip_apply, mul_comm]

theorem Bf_comm (m n : ℕ) (x y : Sp m n) : Bf m n x y = Bf m n y x := by
  rw [Bf_apply, Bf_apply, add_comm]

/-- `S` and `T` as in the statement. -/
noncomputable def Sf (m n : ℕ) (q : Sp m n) : ℝ := ∑ k, ∑ r, q k r ^ 2

noncomputable def Tf (m n : ℕ) (q : Sp m n) : ℝ := ∑ k, ∑ r, q k r * q (k + 1) r

theorem Sf_eq (m n : ℕ) (q : Sp m n) : Sf m n q = ip m n q q := by
  simp only [Sf, ip_apply, sq]

theorem Tf_eq (m n : ℕ) (q : Sp m n) : Tf m n q = Bf m n q q := by
  rw [Bf_apply, Tf, sh_apply]; ring

theorem Sf_cont (m n : ℕ) : Continuous (Sf m n) := by
  unfold Sf
  exact continuous_finsetSum _ (fun k _ => continuous_finsetSum _
    (fun r _ => (continuous_apply_apply k r).pow 2))

theorem Tf_cont (m n : ℕ) : Continuous (Tf m n) := by
  unfold Tf
  exact continuous_finsetSum _ (fun k _ => continuous_finsetSum _
    (fun r _ => (continuous_apply_apply k r).mul (continuous_apply_apply (k + 1) r)))

theorem sum_shift_sq (m n : ℕ) (q : Sp m n) : ∑ k, ∑ r, q (k + 1) r ^ 2 = Sf m n q :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun k => rfl)

theorem two_S_sub_T (m n : ℕ) (q : Sp m n) :
    2 * (Sf m n q - Tf m n q) = ∑ k, ∑ r, (q k r - q (k + 1) r) ^ 2 := by
  have h1 : ∀ k r, (q k r - q (k + 1) r) ^ 2 =
      q k r ^ 2 + q (k + 1) r ^ 2 - 2 * (q k r * q (k + 1) r) := fun k r => by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_shift_sq]
  unfold Sf Tf
  ring

theorem Sf_nonneg (m n : ℕ) (q : Sp m n) : 0 ≤ Sf m n q := by
  unfold Sf
  positivity

theorem Tf_le_Sf (m n : ℕ) (q : Sp m n) : Tf m n q ≤ Sf m n q := by
  have h : 0 ≤ ∑ k, ∑ r, (q k r - q (k + 1) r) ^ 2 := by positivity
  rw [← two_S_sub_T] at h
  linarith

theorem sq_le_Sf (m n : ℕ) (q : Sp m n) (k : ZMod (2 * m + 1)) (r : Fin n) : q k r ^ 2 ≤ Sf m n q := by
  unfold Sf
  calc q k r ^ 2 ≤ ∑ r', q k r' ^ 2 :=
        Finset.single_le_sum (f := fun r' => q k r' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    _ ≤ ∑ k', ∑ r', q k' r' ^ 2 :=
        Finset.single_le_sum (f := fun k' => ∑ r', q k' r' ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ k)

theorem diag_iff (m n : ℕ) (q : Sp m n) :
    Sf m n q ≤ Tf m n q ↔ ∀ l₁ l₂ : ZMod (2 * m + 1), q l₁ = q l₂ := by
  constructor
  · intro h
    have h1 := two_S_sub_T m n q
    have hz : ∑ k, ∑ r, (q k r - q (k + 1) r) ^ 2 = 0 := by
      have p1 : 0 ≤ ∑ k, ∑ r, (q k r - q (k + 1) r) ^ 2 :=
        Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun r _ => sq_nonneg _))
      linarith
    have hstep : ∀ k, q (k + 1) = q k := by
      intro k
      funext r
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg
        (fun r _ => sq_nonneg (q k r - q (k + 1) r)))).mp hz k (Finset.mem_univ k)
      have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (q k r - q (k + 1) r))).mp
        hk r (Finset.mem_univ r)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hr
      linarith
    have hall : ∀ t : ℕ, q (t : ZMod (2 * m + 1)) = q 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.cast_succ, hstep, ih]
    intro l₁ l₂
    rw [← ZMod.natCast_zmod_val l₁, ← ZMod.natCast_zmod_val l₂, hall, hall]
  · intro h
    have : Tf m n q = Sf m n q := by
      unfold Tf Sf
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun r _ => ?_))
      rw [h (k + 1) k, sq]
    rw [this]

theorem Omega_eq (m n : ℕ) (a : ℝ) (q : Sp m n) :
    Omega m n a q = (Real.tan a)⁻¹ * Sf m n q - (Real.sin a)⁻¹ * Tf m n q := by
  unfold Omega Sf Tf
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]

theorem memW (m n : ℕ) {c : ℝ} (_hc0 : 0 < c) (hcπ : c < Real.pi) (p : ℝ × Sp m n) :
    p ∈ WPrime m n c ↔ -c ≤ p.1 ∧ p.1 ≤ 0 ∧ Real.cos p.1 * Sf m n p.2 ≤ Tf m n p.2 := by
  obtain ⟨a, q⟩ := p
  simp only [WPrime, Set.mem_ofPred_eq]
  have hneg (ha : a < 0) (hca : -c ≤ a) :
      0 ≤ Omega m n a q ↔ Real.cos a * Sf m n q ≤ Tf m n q := by
    have hs := Real.sin_neg_of_neg_of_neg_pi_lt ha (by linarith)
    have hform : (Real.tan a)⁻¹ * Sf m n q - (Real.sin a)⁻¹ * Tf m n q =
        (Real.cos a * Sf m n q - Tf m n q) / Real.sin a := by
      rw [Real.tan_eq_sin_div_cos, inv_div]
      ring
    rw [Omega_eq, hform]
    constructor
    · intro h
      rcases div_nonneg_iff.mp h with ⟨_, hb⟩ | ⟨hb, _⟩ <;> linarith
    · intro h
      exact div_nonneg_of_nonpos (sub_nonpos.mpr h) hs.le
  constructor
  · rintro ⟨hl, hu, hd, hq⟩
    refine ⟨hl, hu, ?_⟩
    rcases eq_or_lt_of_le hu with rfl | ha
    · simpa only [Real.cos_zero, one_mul] using (diag_iff m n q).mpr (hd rfl)
    · exact (hneg ha hl).mp (hq ha.ne)
  · rintro ⟨hl, hu, hq⟩
    refine ⟨hl, hu, ?_, fun ha => (hneg (lt_of_le_of_ne hu ha) hl).mpr hq⟩
    rintro rfl
    exact (diag_iff m n q).mp (by simpa only [Real.cos_zero, one_mul] using hq)

theorem W_closed (m n : ℕ) {c : ℝ} (hc0 : 0 < c) (hcπ : c < Real.pi) : IsClosed (WPrime m n c) := by
  have : WPrime m n c = {p : ℝ × Sp m n | -c ≤ p.1} ∩ {p | p.1 ≤ 0} ∩
      {p | Real.cos p.1 * Sf m n p.2 ≤ Tf m n p.2} := by
    ext p
    rw [memW m n hc0 hcπ]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  rw [this]
  refine ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)).inter (isClosed_le ?_ ?_)
  · exact (Real.continuous_cos.comp continuous_fst).mul ((Sf_cont m n).comp continuous_snd)
  · exact (Tf_cont m n).comp continuous_snd

/-! ## Eigen-relations and orthogonality -/

theorem bv_shift (m n : ℕ) (j : Jx m n) (k : ZMod (2 * m + 1)) (r : Fin n) :
    bv m n j (k + 1) r + bv m n j (k - 1) r = 2 * mu m j.2 * bv m n j k r := by
  unfold bv
  split_ifs
  · exact wave_shift m j.2 k
  · ring

theorem eigen (m n : ℕ) (x : Sp m n) (j : Jx m n) :
    Bf m n x (bv m n j) = mu m j.2 * ip m n x (bv m n j) := by
  rw [Bf_apply]
  have hre : sh m n (bv m n j) x = ∑ k, ∑ r, x k r * bv m n j (k - 1) r := by
    rw [sh_apply]
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun k => ?_)
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)
  rw [hre, sh_apply, ip_apply]
  have h4 : ∀ k r, x k r * bv m n j (k + 1) r + x k r * bv m n j (k - 1) r =
      2 * mu m j.2 * (x k r * bv m n j k r) := by
    intro k r; rw [← mul_add, bv_shift]; ring
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, h4, ← Finset.mul_sum]
  ring

theorem ip_bv (m n : ℕ) (j j' : Jx m n) : ip m n (bv m n j) (bv m n j') =
    if j.1 = j'.1 then ∑ k, wave m j.2 k * wave m j'.2 k else 0 := by
  have h : ∀ k, ∑ r : Fin n, (if r = j.1 then wave m j.2 k else 0) *
      (if r = j'.1 then wave m j'.2 k else 0) =
      if j.1 = j'.1 then wave m j.2 k * wave m j'.2 k else 0 := by
    intro k
    rw [Finset.sum_eq_single j.1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [ip_apply]
  simp only [bv, h]
  by_cases hj : j.1 = j'.1 <;> simp [hj]

theorem ip_bv_ne (m n : ℕ) (j j' : Jx m n) (hne : j ≠ j') : ip m n (bv m n j) (bv m n j') = 0 := by
  by_cases hf : freq m j.2 = freq m j'.2
  · rw [ip_bv]
    split_ifs with h1
    · have h2 : j.2 ≠ j'.2 := fun h => hne (Prod.ext h1 h)
      obtain ⟨r, s⟩ := j
      obtain ⟨r', s'⟩ := j'
      simp only at h1 h2 hf ⊢
      cases s with
      | inl l =>
        cases s' with
        | inl l' => exact absurd (congrArg Sum.inl (Fin.ext hf)) h2
        | inr l' =>
          have hf' : l.val = l'.val + 1 := hf
          show ∑ k, wc m l.val k * ws m (l'.val + 1) k = 0
          rw [hf']; exact sum_wc_ws m _
      | inr l =>
        cases s' with
        | inl l' =>
          have hf' : l'.val = l.val + 1 := hf.symm
          show ∑ k, ws m (l.val + 1) k * wc m l'.val k = 0
          rw [hf']; simp only [mul_comm (ws m _ _)]; exact sum_wc_ws m _
        | inr l' =>
          have hf' : l.val + 1 = l'.val + 1 := hf
          exact absurd (congrArg Sum.inr (Fin.ext (by omega))) h2
    · rfl
  · have hmu := mu_ne m j.2 j'.2 hf
    have e1 := eigen m n (bv m n j) j'
    have e2 := eigen m n (bv m n j') j
    rw [Bf_comm, ip_comm] at e2
    have h3 : (mu m j'.2 - mu m j.2) * ip m n (bv m n j) (bv m n j') = 0 := by
      linear_combination e2 - e1
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hmu
    · exact h

theorem ip_bv_eq (m n : ℕ) (i j : Jx m n) :
    ip m n (bv m n i) (bv m n j) = if i = j then ip m n (bv m n j) (bv m n j) else 0 := by
  split_ifs with h
  · rw [h]
  · exact ip_bv_ne m n i j h

theorem Sj_pos (m n : ℕ) (j : Jx m n) : 0 < ip m n (bv m n j) (bv m n j) := by
  rw [ip_bv, if_pos rfl]
  obtain ⟨r, s⟩ := j
  obtain ⟨k, hk⟩ : ∃ k, 0 < wave m s k := by
    cases s with
    | inl l => exact ⟨0, by simp [wave, wc]⟩
    | inr l =>
      refine ⟨1, ?_⟩
      have hv : ((1 : ZMod (2 * m + 1)).val) = 1 := ZMod.val_one'' (by have := l.isLt; omega)
      show 0 < Real.sin (th m (l.val + 1) * (((1 : ZMod (2 * m + 1)).val : ℕ) : ℝ))
      rw [hv, Nat.cast_one, mul_one]
      exact Real.sin_pos_of_pos_of_lt_pi (by unfold th; positivity) (th_lt_pi m _ (Nat.succ_le_of_lt l.isLt))
  exact (mul_pos hk hk).trans_le
    (Finset.single_le_sum (f := fun k => wave m s k * wave m s k)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k))

theorem ip_comb_bv (m n : ℕ) (s : Finset (Jx m n)) (c : Jx m n → ℝ) (j : Jx m n) :
    ip m n (∑ i ∈ s, c i • bv m n i) (bv m n j) =
      if j ∈ s then c j * ip m n (bv m n j) (bv m n j) else 0 := by
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h : ∀ i ∈ s, c i * ip m n (bv m n i) (bv m n j) =
      if i = j then c i * ip m n (bv m n j) (bv m n j) else 0 := by
    intro i _
    rw [ip_bv_eq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']

theorem ip_comb (m n : ℕ) (s t : Finset (Jx m n)) (c d : Jx m n → ℝ) :
    ip m n (∑ i ∈ s, c i • bv m n i) (∑ j ∈ t, d j • bv m n j) =
      ∑ j ∈ t, if j ∈ s then c j * d j * ip m n (bv m n j) (bv m n j) else 0 := by
  rw [map_sum (ip m n (∑ i ∈ s, c i • bv m n i))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul, ip_comb_bv]
  split_ifs <;> ring

theorem Bf_comb (m n : ℕ) (s t : Finset (Jx m n)) (c d : Jx m n → ℝ) :
    Bf m n (∑ i ∈ s, c i • bv m n i) (∑ j ∈ t, d j • bv m n j) =
      ∑ j ∈ t, if j ∈ s then c j * d j * mu m j.2 * ip m n (bv m n j) (bv m n j) else 0 := by
  rw [map_sum (Bf m n (∑ i ∈ s, c i • bv m n i))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul, eigen, ip_comb_bv]
  split_ifs <;> ring

theorem bv_li (m n : ℕ) : LinearIndependent ℝ (bv m n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun x => ip m n x (bv m n j)) hg
  simp only [map_zero, LinearMap.zero_apply] at h
  rw [ip_comb_bv, if_pos (Finset.mem_univ j)] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact h'
  · exact absurd h' (Sj_pos m n j).ne'

theorem card_J (m n : ℕ) : Fintype.card (Jx m n) = Module.finrank ℝ (Sp m n) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul, Fintype.card_prod, Fintype.card_sum]
  ring

/-! ## The positive part -/

noncomputable def Jp (m n : ℕ) (c : ℝ) : Finset (Jx m n) :=
  Finset.univ.filter (fun j => Real.cos c < mu m j.2)

theorem key_expr (c x : ℝ) :
    (Real.tan (-c))⁻¹ - (Real.sin (-c))⁻¹ * x = (x - Real.cos c) / Real.sin c := by
  rw [Real.tan_neg, Real.sin_neg, Real.tan_eq_sin_div_cos, inv_neg, inv_neg, inv_div]
  ring

theorem card_Jp (m n : ℕ) {c : ℝ} (hc0 : 0 < c) (hcπ : c < Real.pi) :
    (Jp m n c).card = 2 * n * posModeCount m c + n := by
  have hs : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcπ
  have hcond : ∀ l : ℕ, (0 < (Real.tan (-c))⁻¹ - (Real.sin (-c))⁻¹ *
      Real.cos (2 * Real.pi * (l : ℝ) / (2 * m + 1 : ℕ))) ↔ Real.cos c < Real.cos (th m l) := by
    intro l
    rw [key_expr, div_pos_iff_of_pos_right hs, sub_pos, th]
  have hP : posModeCount m c =
      ∑ i ∈ Finset.range m, (if Real.cos c < Real.cos (th m (i + 1)) then 1 else 0) := by
    unfold posModeCount
    rw [Finset.card_filter]
    simp only [hcond]
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add' (fun i =>
      if Real.cos c < Real.cos (th m i) then 1 else 0) 0 m 1, Finset.range_eq_Ico]
  have h0 : Real.cos c < Real.cos (th m 0) := by
    rw [show th m 0 = 0 by simp [th], Real.cos_zero]
    calc Real.cos c < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hcπ.le hc0
      _ = 1 := Real.cos_zero
  have hfil : Jp m n c = (Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ.filter (fun s : Fin (m + 1) ⊕ Fin m => Real.cos c < mu m s)) := by
    ext ⟨r, s⟩
    simp [Jp]
  have hA : (∑ a : Fin (m + 1), if Real.cos c < mu m (Sum.inl a) then 1 else 0) =
      ∑ i ∈ Finset.range (m + 1), if Real.cos c < Real.cos (th m i) then 1 else 0 := by
    rw [Finset.sum_range]; rfl
  have hB : (∑ a : Fin m, if Real.cos c < mu m (Sum.inr a) then 1 else 0) =
      ∑ i ∈ Finset.range m, if Real.cos c < Real.cos (th m (i + 1)) then 1 else 0 := by
    rw [Finset.sum_range]; rfl
  rw [hfil, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_filter,
    Fintype.sum_sum_type, hA, hB, Finset.sum_range_succ', if_pos h0, hP]
  ring


/-! ## The topological part -/

theorem topo_core (m n : ℕ) {c : ℝ} (hc0 : 0 < c) (hcπ : c < Real.pi) (D : ℕ)
    (Fam : Sp m n →ₗ[ℝ] (Fin D → ℝ)) (Lg : (Fin D → ℝ) →ₗ[ℝ] Sp m n)
    (hFL : ∀ v, Fam (Lg v) = v) (δ : ℝ) (hδ : 0 < δ)
    (hpos : ∀ v, Real.cos c * Sf m n (Lg v) ≤ Tf m n (Lg v))
    (hS : ∀ (q : Sp m n) (t : ℝ), Sf m n (Lg (Fam q) + t • (q - Lg (Fam q))) =
      Sf m n (Lg (Fam q)) + t ^ 2 * Sf m n (q - Lg (Fam q)))
    (hT : ∀ (q : Sp m n) (t : ℝ), Tf m n (Lg (Fam q) + t • (q - Lg (Fam q))) =
      Tf m n (Lg (Fam q)) + t ^ 2 * Tf m n (q - Lg (Fam q)))
    (hneg : ∀ q : Sp m n, Tf m n (q - Lg (Fam q)) - Real.cos c * Sf m n (q - Lg (Fam q)) ≤
      -(δ * Sf m n (q - Lg (Fam q)))) :
    ∃ (f : C(WPrime m n c, Fin D → ℝ)) (g : C(Fin D → ℝ, WPrime m n c)),
      IsProperMap f ∧ IsProperMap g ∧ (∀ v, f (g v) = v) ∧
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id (WPrime m n c)) (g.comp f),
        IsProperMap H := by
  have hWc := W_closed m n hc0 hcπ
  have hFc : Continuous Fam := LinearMap.continuous_of_finiteDimensional Fam
  have hLc : Continuous Lg := LinearMap.continuous_of_finiteDimensional Lg
  have hq1 : ∀ q : Sp m n, Lg (Fam q) + (1 : ℝ) • (q - Lg (Fam q)) = q := fun q => by
    rw [one_smul, add_sub_cancel]
  have hSq : ∀ q, Sf m n q = Sf m n (Lg (Fam q)) + Sf m n (q - Lg (Fam q)) := fun q => by
    have h := hS q 1
    rw [hq1] at h
    rw [h]; ring
  have hTq : ∀ q, Tf m n q = Tf m n (Lg (Fam q)) + Tf m n (q - Lg (Fam q)) := fun q => by
    have h := hT q 1
    rw [hq1] at h
    rw [h]; ring
  have memg : ∀ v, ((-c, Lg v) : ℝ × Sp m n) ∈ WPrime m n c := by
    intro v
    rw [memW m n hc0 hcπ]
    refine ⟨le_rfl, by linarith, ?_⟩
    simpa only [Real.cos_neg] using hpos v
  let fF : C(WPrime m n c, Fin D → ℝ) :=
    ⟨fun p => Fam p.1.2, hFc.comp (continuous_snd.comp continuous_subtype_val)⟩
  let gG : C(Fin D → ℝ, WPrime m n c) :=
    ⟨fun v => ⟨(-c, Lg v), memg v⟩, (continuous_const.prodMk hLc).subtype_mk _⟩
  have hfg : ∀ v, fF (gG v) = v := fun v => hFL v
  have hfP : IsProperMap fF := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨fF.continuous, fun K hK => ?_⟩
    obtain ⟨C, hC⟩ : ∃ C, ∀ v ∈ K, Sf m n (Lg v) ≤ C := by
      obtain ⟨C, hC⟩ := (hK.image ((Sf_cont m n).comp hLc)).bddAbove
      exact ⟨C, fun v hv => hC ⟨v, hv, rfl⟩⟩
    have hZc : IsCompact {x : ℝ × Sp m n | x ∈ WPrime m n c ∧ Fam x.2 ∈ K} := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact hWc.inter (hK.isClosed.preimage (hFc.comp continuous_snd))
      · rw [isBounded_iff_forall_norm_le]
        refine ⟨max c (Real.sqrt (C + 2 * C / δ)), ?_⟩
        rintro ⟨a, q⟩ ⟨hW, hK'⟩
        rw [memW m n hc0 hcπ] at hW
        obtain ⟨h1, h2, h3⟩ := hW
        have hCP : Sf m n (Lg (Fam q)) ≤ C := hC _ hK'
        have hSM := Sf_nonneg m n (q - Lg (Fam q))
        have hSP := Sf_nonneg m n (Lg (Fam q))
        have hca : Real.cos c ≤ Real.cos a := by
          rw [← Real.cos_neg a]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hcπ.le (by linarith)
        have hTPle : Tf m n (Lg (Fam q)) ≤ Sf m n (Lg (Fam q)) :=
          Tf_le_Sf m n (Lg (Fam q))
        have hcos1 := Real.neg_one_le_cos a
        have hn := hneg q
        have h3' := h3
        rw [hSq q, hTq q, mul_add] at h3'
        have hbound : δ * Sf m n (q - Lg (Fam q)) ≤ 2 * Sf m n (Lg (Fam q)) := by
          linarith [mul_le_mul_of_nonneg_right hca hSM, mul_le_mul_of_nonneg_right hcos1 hSP]
        have hSqle : Sf m n q ≤ C + 2 * C / δ := by
          have h4 : Sf m n (q - Lg (Fam q)) ≤ 2 * C / δ := by
            rw [le_div_iff₀ hδ]; linarith
          linarith [hSq q]
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · refine le_trans ?_ (le_max_left _ _)
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · refine le_trans ?_ (le_max_right _ _)
          refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun k => ?_)
          refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun r => ?_)
          rw [Real.norm_eq_abs]
          exact Real.abs_le_sqrt ((sq_le_Sf m n q k r).trans hSqle)
    rw [Subtype.isCompact_iff]
    convert hZc using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hW, hK'⟩
      exact ⟨⟨x, hW⟩, hK', rfl⟩
  have hgP : IsProperMap gG := by
    apply isProperMap_of_comp_of_t2 gG.continuous fF.continuous
    have h : (fF ∘ gG) = id := funext hfg
    rw [h]
    exact isProperMap_id
  have memH : ∀ x : unitInterval × WPrime m n c,
      ((((1 - (x.1 : ℝ)) * x.2.1.1 - (x.1 : ℝ) * c),
        Lg (Fam x.2.1.2) + (1 - (x.1 : ℝ)) • (x.2.1.2 - Lg (Fam x.2.1.2))) : ℝ × Sp m n) ∈
        WPrime m n c := by
    intro x
    obtain ⟨s, ⟨⟨a, q⟩, hp⟩⟩ := x
    show (((1 - (s : ℝ)) * a - (s : ℝ) * c, Lg (Fam q) + (1 - (s : ℝ)) • (q - Lg (Fam q))) :
      ℝ × Sp m n) ∈ WPrime m n c
    rw [memW m n hc0 hcπ] at hp ⊢
    have h1 : -c ≤ a := hp.1
    have h2 : a ≤ 0 := hp.2.1
    have h3 : Real.cos a * Sf m n q ≤ Tf m n q := hp.2.2
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ha1 : -c ≤ (1 - (s : ℝ)) * a - s * c := by nlinarith
    have ha2 : (1 - (s : ℝ)) * a - s * c ≤ a := by nlinarith
    refine ⟨ha1, by linarith, ?_⟩
    show Real.cos ((1 - (s : ℝ)) * a - (s : ℝ) * c) *
        Sf m n (Lg (Fam q) + (1 - (s : ℝ)) • (q - Lg (Fam q))) ≤
      Tf m n (Lg (Fam q) + (1 - (s : ℝ)) • (q - Lg (Fam q)))
    rw [hS, hT]
    have hca' : Real.cos ((1 - (s : ℝ)) * a - s * c) ≤ Real.cos a := by
      rw [← Real.cos_neg a, ← Real.cos_neg ((1 - (s : ℝ)) * a - s * c)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hcc' : Real.cos c ≤ Real.cos ((1 - (s : ℝ)) * a - s * c) := by
      rw [← Real.cos_neg ((1 - (s : ℝ)) * a - s * c)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hcπ.le (by linarith)
    have hSM := Sf_nonneg m n (q - Lg (Fam q))
    have hSqn := Sf_nonneg m n q
    have hn := hneg q
    have e1 := hSq q
    have e2 := hTq q
    have hX : Tf m n (q - Lg (Fam q)) -
        Real.cos ((1 - (s : ℝ)) * a - s * c) * Sf m n (q - Lg (Fam q)) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_right hcc' hSM]
    have ht2 : (1 - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have e3 := mul_le_mul_of_nonneg_right hca' hSqn
    rw [e1] at e3
    rw [e1, e2] at h3
    nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (neg_nonneg.mpr hX)]
  have hHc : Continuous (fun x : unitInterval × WPrime m n c =>
      (⟨(((1 - (x.1 : ℝ)) * x.2.1.1 - (x.1 : ℝ) * c),
        Lg (Fam x.2.1.2) + (1 - (x.1 : ℝ)) • (x.2.1.2 - Lg (Fam x.2.1.2))), memH x⟩ :
          WPrime m n c)) := by
    have hsc : Continuous (fun x : unitInterval × WPrime m n c => (x.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hac : Continuous (fun x : unitInterval × WPrime m n c => x.2.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have hqc : Continuous (fun x : unitInterval × WPrime m n c => x.2.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    have hPc : Continuous (fun x : unitInterval × WPrime m n c => Lg (Fam x.2.1.2)) :=
      hLc.comp (hFc.comp hqc)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) memH
    · exact ((continuous_const.sub hsc).mul hac).sub (hsc.mul continuous_const)
    · exact hPc.add ((continuous_const.sub hsc).smul (hqc.sub hPc))
  let HH : ContinuousMap.Homotopy (ContinuousMap.id (WPrime m n c)) (gG.comp fF) :=
    { toFun := fun x => ⟨_, memH x⟩
      continuous_toFun := hHc
      map_zero_left := fun p => by
        apply Subtype.ext
        simp
      map_one_left := fun p => by
        apply Subtype.ext
        simp [gG, fF] }
  have hfH : (fF ∘ HH) = fF ∘ Prod.snd := by
    funext x
    show Fam (Lg (Fam x.2.1.2) + (1 - (x.1 : ℝ)) • (x.2.1.2 - Lg (Fam x.2.1.2))) = Fam x.2.1.2
    rw [map_add, map_smul, map_sub, hFL, sub_self, smul_zero, add_zero]
  have hHP : IsProperMap HH := by
    apply isProperMap_of_comp_of_t2 HH.continuous fF.continuous
    rw [hfH]
    exact hfP.comp isProperMap_snd_of_compactSpace
  exact ⟨fF, gG, hfP, hgP, hfg, HH, hHP⟩

end OMA.P_mo_350213

open OMA.P_mo_350213 in
theorem OMA.solution : type_of% @OMA.S_mo_350213.main := by
  intro m n R T hR hT hlt c hnd Dplus1
  have hR2 : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hNR : 0 < ((2 * m + 1 : ℕ) : ℝ) * R ^ 2 := mul_pos (N_pos m) hR2
  have hc0 : 0 < c := div_pos (by linarith) hNR
  have hcπ : c < Real.pi := by
    dsimp [c]
    rw [mul_div_assoc]
    linarith
  have hmu : ∀ s : Fin (m + 1) ⊕ Fin m, mu m s ≠ Real.cos c := by
    intro s
    by_cases h0 : freq m s = 0
    · have h1 : mu m s = 1 := by simp [mu, h0, th]
      rw [h1]
      have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hcπ.le hc0
      rw [Real.cos_zero] at h2
      exact h2.ne'
    · have hmem : freq m s ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, freq_le m s⟩
      have h := hnd (freq m s) hmem
      rw [key_expr] at h
      intro heq
      apply h
      rw [show Real.cos (2 * Real.pi * ((freq m s : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) = mu m s from rfl,
        heq, sub_self, zero_div]
  let β : Module.Basis (Jx m n) ℝ (Sp m n) :=
    basisOfLinearIndependentOfCardEqFinrank' (bv m n) (bv_li m n) (card_J m n)
  have hβ : ⇑β = bv m n := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hcard : (Jp m n c).card = Dplus1 := card_Jp m n hc0 hcπ
  let e : Fin Dplus1 ≃ {j // j ∈ Jp m n c} := (Finset.equivFinOfCardEq hcard).symm
  let Fam : Sp m n →ₗ[ℝ] (Fin Dplus1 → ℝ) := LinearMap.pi (fun i => β.coord (e i : Jx m n))
  let Lg : (Fin Dplus1 → ℝ) →ₗ[ℝ] Sp m n :=
    { toFun := fun v => ∑ i, v i • bv m n (e i : Jx m n)
      map_add' := fun v w => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hLF : ∀ q, Lg (Fam q) = ∑ j ∈ Jp m n c, β.repr q j • bv m n j := by
    intro q
    show ∑ i, β.coord (e i : Jx m n) q • bv m n (e i : Jx m n) = _
    simp only [Module.Basis.coord_apply]
    rw [Equiv.sum_comp e (fun x : {j // j ∈ Jp m n c} => β.repr q x • bv m n x)]
    exact Finset.sum_coe_sort (Jp m n c) (fun j => β.repr q j • bv m n j)
  have hFL : ∀ v, Fam (Lg v) = v := by
    intro v
    funext i
    show β.coord (e i : Jx m n) (∑ i', v i' • bv m n (e i' : Jx m n)) = v i
    rw [Module.Basis.coord_apply, ← hβ]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hinj : ∀ i', ((e i' : Jx m n) = (e i : Jx m n)) ↔ i' = i :=
      fun i' => ⟨fun h => e.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdec : ∀ q, q - Lg (Fam q) = ∑ j ∈ (Jp m n c)ᶜ, β.repr q j • bv m n j := by
    intro q
    rw [hLF, sub_eq_iff_eq_add', Finset.sum_add_sum_compl, ← hβ]
    exact (β.sum_repr q).symm
  have hJc : ∀ j ∈ (Jp m n c)ᶜ, mu m j.2 < Real.cos c := by
    intro j hj
    have hj' : ¬ (Real.cos c < mu m j.2) := by
      intro h
      exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    exact lt_of_le_of_ne (not_lt.mp hj') (hmu j.2)
  obtain ⟨δ, hδ, hδJ⟩ : ∃ δ > 0, ∀ j ∈ (Jp m n c)ᶜ, mu m j.2 ≤ Real.cos c - δ := by
    by_cases hne : ((Jp m n c)ᶜ).Nonempty
    · obtain ⟨j0, hj0, hmin⟩ :=
        ((Jp m n c)ᶜ).exists_min_image (fun j => Real.cos c - mu m j.2) hne
      exact ⟨Real.cos c - mu m j0.2, by linarith [hJc j0 hj0], fun j hj => by linarith [hmin j hj]⟩
    · exact ⟨1, one_pos, fun j hj => absurd ⟨j, hj⟩ hne⟩
  have gap (s : Finset (Jx m n)) (r : Jx m n → ℝ) (a : ℝ) :
      Tf m n (∑ j ∈ s, r j • bv m n j) - a * Sf m n (∑ j ∈ s, r j • bv m n j) =
        ∑ j ∈ s, (mu m j.2 - a) * (r j ^ 2 * ip m n (bv m n j) (bv m n j)) := by
    rw [Sf_eq, Tf_eq, ip_comb, Bf_comb, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [if_pos hj]
    ring
  have hipPM : ∀ (r : Jx m n → ℝ),
      ip m n (∑ j ∈ Jp m n c, r j • bv m n j) (∑ j ∈ (Jp m n c)ᶜ, r j • bv m n j) = 0 := by
    intro r
    rw [ip_comb]
    exact Finset.sum_eq_zero (fun j hj => if_neg (Finset.mem_compl.mp hj))
  have hBPM : ∀ (r : Jx m n → ℝ),
      Bf m n (∑ j ∈ Jp m n c, r j • bv m n j) (∑ j ∈ (Jp m n c)ᶜ, r j • bv m n j) = 0 := by
    intro r
    rw [Bf_comb]
    exact Finset.sum_eq_zero (fun j hj => if_neg (Finset.mem_compl.mp hj))
  refine topo_core m n hc0 hcπ Dplus1 Fam Lg hFL δ hδ ?_ ?_ ?_ ?_
  · intro v
    have hv : Lg v = ∑ j ∈ Jp m n c, β.repr (Lg v) j • bv m n j := by
      rw [← hLF, hFL]
    rw [hv, ← sub_nonneg, gap]
    exact Finset.sum_nonneg fun j hj => mul_nonneg
      (sub_nonneg.mpr ((Finset.mem_filter.mp hj).2.le))
      (mul_nonneg (sq_nonneg _) (Sj_pos m n j).le)
  · intro q t
    rw [hdec, hLF]
    simp only [Sf_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [ip_comm m n (∑ j ∈ (Jp m n c)ᶜ, β.repr q j • bv m n j), hipPM]
    ring
  · intro q t
    rw [hdec, hLF]
    simp only [Tf_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Bf_comm m n (∑ j ∈ (Jp m n c)ᶜ, β.repr q j • bv m n j), hBPM]
    ring
  · intro q
    rw [hdec]
    let v := ∑ j ∈ (Jp m n c)ᶜ, β.repr q j • bv m n j
    change Tf m n v - Real.cos c * Sf m n v ≤ -(δ * Sf m n v)
    have hgap : Tf m n v - (Real.cos c - δ) * Sf m n v ≤ 0 := by
      dsimp only [v]
      rw [gap]
      exact Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hδJ j hj)) (mul_nonneg (sq_nonneg _) (Sj_pos m n j).le)
    nlinarith only [hgap]
