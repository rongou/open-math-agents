import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1

/-! Formalization of Eichhorn (2009) Lemma 2.1 and eq. (2.2) for odd partition counts via
characteristic-two formal power series, Jacobi's cube identity mod 2, and Fermat two-square
uniqueness for `p` and `9 * p` (`p ≡ 5 (mod 8)`). -/

-- Step PartitionParity.bellaiche_nicolas.odd_explicit.R1.H1.R1.H2: hypothesis H2 of reduction PartitionParity.bellaiche_nicolas.odd_explicit.R1.H1.R1
-- Credit: @rongou

namespace OMA.EichhornH2

open PowerSeries PowerSeries.WithPiTopology Finset Real

private abbrev PS2 := PowerSeries (ZMod 2)
private noncomputable abbrev q : PS2 := PowerSeries.X
private noncomputable abbrev E : PS2 := PowerSeries.pentagonalSeries (ZMod 2)
private noncomputable abbrev P : PS2 := PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)

private lemma two_eq_zero_ps2 : (2 : PS2) = 0 := by
  rw [← one_add_one_eq_two]
  ext n
  cases n <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

private lemma add_self_ps2 (f : PS2) : f + f = 0 := by
  rw [← two_mul, two_eq_zero_ps2, zero_mul]

private lemma sub_eq_add_ps2 (f g : PS2) : f - g = f + g := by
  rw [sub_eq_add_neg]
  congr 1
  exact neg_eq_iff_add_eq_zero.mpr (add_self_ps2 g)

private lemma add_self_poly (f : Polynomial PS2) : f + f = 0 := by
  ext n
  simp [add_self_ps2]

private lemma P_mul_E : P * E = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : P = ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : PS2) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
    simpa [P, Nat.Partition.restricted, Nat.partitionNumber] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : PS2)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [show E = ∏' i, (1 - X ^ (i + 1) : PS2) from (tprod_one_sub_X_pow (ZMod 2)).symm,
    h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : PS2)) * (1 - X ^ (i + 1)) = 1 := fun i => by
    simpa [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i + 1) : PS2)) (by simp)
  simp_rw [h2]
  exact tprod_one

private lemma char_two_expand (f : PS2) (i : ℕ) :
    f ^ (2 ^ i) = PowerSeries.expand (2 ^ i) (by positivity) f := by
  have h : iterateFrobenius (ZMod 2) 2 i = RingHom.id _ := by
    apply RingHom.ext
    intro x
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    simp
  have g := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide : 2 ≠ 0) f i
  rw [h, MvPowerSeries.map_id] at g
  exact g.symm

private lemma expand16_E_mul_P :
    PowerSeries.expand 16 (by decide) E * P =
      E ^ 3 * PowerSeries.expand 4 (by decide) (E ^ 3) := by
  have h16 : E ^ 16 = PowerSeries.expand 16 (by decide) E := char_two_expand E 4
  have h4 : (E ^ 3) ^ 4 = PowerSeries.expand 4 (by decide) (E ^ 3) := char_two_expand (E ^ 3) 2
  rw [← h16, ← h4]
  have hEP : E * P = 1 := by rw [mul_comm]; exact P_mul_E
  calc E ^ 16 * P = E ^ 15 * (E * P) := by ring
    _ = E ^ 15 * 1 := by rw [hEP]
    _ = E ^ 3 * (E ^ 3) ^ 4 := by ring

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  unfold tri
  have h : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  exact Nat.mul_div_cancel' h

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  have h1 := two_mul_tri k
  have h2 := two_mul_tri (k + 1)
  nlinarith

private lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k => by rw [tri_succ]; omega

private lemma le_tri (k : ℕ) : k ≤ tri k := by
  have h := two_mul_tri k
  cases k with
  | zero => simp [tri]
  | succ m => nlinarith

private lemma sum_range_succ_eq_tri (N : ℕ) : ∑ k ∈ range N, (k + 1) = tri N := by
  induction N with
  | zero => simp [tri]
  | succ m ih => rw [sum_range_succ, ih, tri_succ]

private def triIdx (N j : ℕ) : ℕ :=
  if j ≤ N then tri (N - j) else tri (j - N - 1)

private lemma triIdx_zero (N : ℕ) : triIdx N 0 = tri N := by
  simp [triIdx]

private lemma triIdx_step {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * N) :
    N + triIdx N j = (j - 1) + triIdx N (j - 1) := by
  unfold triIdx
  by_cases h1 : j ≤ N
  · have h2 : j - 1 ≤ N := by omega
    rw [if_pos h1, if_pos h2]
    have hsub : N - (j - 1) = (N - j) + 1 := by omega
    rw [hsub, tri_succ]
    omega
  · by_cases h2 : j = N + 1
    · subst h2
      rw [if_neg (by omega), if_pos (by omega)]
      simp [tri]
    · rw [if_neg h1, if_neg (by omega)]
      have hsub : j - N - 1 = (j - 1 - N - 1) + 1 := by omega
      rw [hsub, tri_succ]
      omega

private noncomputable def D (m : ℕ) : PS2 :=
  ∏ j ∈ range m, (1 + q ^ (j + 1))

private lemma D_zero : D 0 = 1 := by simp [D]

private lemma D_succ (m : ℕ) : D (m + 1) = D m * (1 + q ^ (m + 1)) := by
  simp only [D, prod_range_succ]

private lemma constantCoeff_D (m : ℕ) : PowerSeries.constantCoeff (D m) = 1 := by
  unfold D q
  rw [map_prod]
  refine prod_eq_one fun j _ => ?_
  rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero j),
    add_zero]

private lemma coeff_D_eq_E {m d : ℕ} (hd : d < m) :
    PowerSeries.coeff d (D m) = PowerSeries.coeff d E := by
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) d
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s := s₀ ∪ range m
  have hprod : PowerSeries.coeff d (∏ j ∈ s, (1 - q ^ (j + 1))) = PowerSeries.coeff d E :=
    hs₀ s subset_union_left
  have hD_sub : D m = ∏ j ∈ range m, (1 - q ^ (j + 1)) := by
    unfold D
    refine prod_congr rfl fun j _ => (sub_eq_add_ps2 1 (q ^ (j + 1))).symm
  have hsplit : (∏ j ∈ s, (1 - q ^ (j + 1))) =
      D m * ∏ j ∈ s \ range m, (1 - q ^ (j + 1)) := by
    rw [hD_sub, mul_comm, prod_sdiff (subset_union_right : range m ⊆ s)]
  rw [← hprod, hsplit]
  symm
  refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (s \ range m) (D m)
    (fun j => q ^ (j + 1)) fun j hj => ?_
  have hj_ge : m ≤ j := by
    have hnot : j ∉ range m := (mem_sdiff.mp hj).2
    rw [mem_range] at hnot
    omega
  rw [q, PowerSeries.order_X_pow]
  exact Nat.cast_lt.mpr (by omega)

private lemma coeff_mul_congr {d : ℕ} {f₁ f₂ g₁ g₂ : PS2}
    (hf : ∀ i ≤ d, PowerSeries.coeff i f₁ = PowerSeries.coeff i f₂)
    (hg : ∀ i ≤ d, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    PowerSeries.coeff d (f₁ * g₁) = PowerSeries.coeff d (f₂ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = d := by simpa using hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma coeff_cancel_unit_prefix {d : ℕ} {u₁ u₂ f g : PS2}
    (hu0 : PowerSeries.constantCoeff u₁ = 1)
    (hu : ∀ i ≤ d, PowerSeries.coeff i u₁ = PowerSeries.coeff i u₂)
    (hprod : ∀ i ≤ d, PowerSeries.coeff i (u₁ * f) = PowerSeries.coeff i (u₂ * g)) :
    ∀ i ≤ d, PowerSeries.coeff i f = PowerSeries.coeff i g := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hid
    have h := hprod i hid
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ', sum_range_succ'] at h
    have htail :
        ∑ k ∈ range i, PowerSeries.coeff (k + 1) u₁ * PowerSeries.coeff (i - (k + 1)) f =
        ∑ k ∈ range i, PowerSeries.coeff (k + 1) u₂ * PowerSeries.coeff (i - (k + 1)) g := by
      refine sum_congr rfl fun k hk => ?_
      have hki : k < i := mem_range.mp hk
      rw [hu (k + 1) (by omega), ih (i - (k + 1)) (by omega) (by omega)]
    rw [htail] at h
    have hu0' : PowerSeries.coeff 0 u₁ = 1 := by simpa using hu0
    have hu20 : PowerSeries.coeff 0 u₂ = 1 := by rw [← hu 0 (by omega), hu0']
    simp only [Nat.sub_zero, hu0', hu20, one_mul] at h
    exact add_left_cancel h

private noncomputable def PN (N : ℕ) : Polynomial PS2 :=
  ∏ k ∈ range N, (1 + Polynomial.C (q ^ k) * Polynomial.X) *
    (Polynomial.X + Polynomial.C (q ^ (k + 1)))

private lemma poly_comp_C_mul_X_coeff (F : Polynomial PS2) (c : PS2) (j : ℕ) :
    (F.comp (Polynomial.C c * Polynomial.X)).coeff j = c ^ j * F.coeff j := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hf, hg, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma PN_comp_func_eq (N : ℕ) :
    Polynomial.C (q ^ N) * (1 + Polynomial.C (q ^ N) * Polynomial.X) * PN N =
      (Polynomial.X + Polynomial.C (q ^ N)) * (PN N).comp (Polynomial.C q * Polynomial.X) := by
  let A₁ : Polynomial PS2 := ∏ k ∈ range N, (1 + Polynomial.C (q ^ k) * Polynomial.X)
  let A₂ : Polynomial PS2 := ∏ k ∈ range N, (1 + Polynomial.C (q ^ (k + 1)) * Polynomial.X)
  let B₁ : Polynomial PS2 := ∏ k ∈ range N, (Polynomial.X + Polynomial.C (q ^ (k + 1)))
  let B₂ : Polynomial PS2 := ∏ k ∈ range N, (Polynomial.X + Polynomial.C (q ^ k))
  have hPN : PN N = A₁ * B₁ := prod_mul_distrib
  have hcomp : (PN N).comp (Polynomial.C q * Polynomial.X) = Polynomial.C (q ^ N) * (A₂ * B₂) := by
    rw [hPN, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
    have hA : (∏ k ∈ range N, (1 + Polynomial.C (q ^ k) * Polynomial.X).comp
        (Polynomial.C q * Polynomial.X)) = A₂ := by
      refine prod_congr rfl fun k _ => ?_
      simp [pow_succ, mul_assoc]
    have hB : (∏ k ∈ range N, (Polynomial.X + Polynomial.C (q ^ (k + 1))).comp
        (Polynomial.C q * Polynomial.X)) = Polynomial.C (q ^ N) * B₂ := by
      have hfact : ∀ k ∈ range N,
          (Polynomial.X + Polynomial.C (q ^ (k + 1))).comp (Polynomial.C q * Polynomial.X) =
            Polynomial.C q * (Polynomial.X + Polynomial.C (q ^ k)) := fun k _ => by
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, pow_succ, map_mul]
        ring
      rw [prod_congr rfl hfact, prod_mul_distrib, prod_const, card_range, ← map_pow]
    rw [hA, hB]
    ring
  have hArel : A₁ * (1 + Polynomial.C (q ^ N) * Polynomial.X) = (1 + Polynomial.X) * A₂ := by
    have h1 := prod_range_succ (fun k => (1 + Polynomial.C (q ^ k) * Polynomial.X : Polynomial PS2)) N
    have h2 := prod_range_succ' (fun k => (1 + Polynomial.C (q ^ k) * Polynomial.X : Polynomial PS2)) N
    rw [pow_zero, map_one, one_mul, mul_comm] at h2
    exact h1.symm.trans h2
  have hBrel : B₂ * (Polynomial.X + Polynomial.C (q ^ N)) = (1 + Polynomial.X) * B₁ := by
    have h1 := prod_range_succ (fun k => (Polynomial.X + Polynomial.C (q ^ k) : Polynomial PS2)) N
    have h2 := prod_range_succ' (fun k => (Polynomial.X + Polynomial.C (q ^ k) : Polynomial PS2)) N
    rw [pow_zero, map_one, add_comm Polynomial.X 1, mul_comm] at h2
    exact h1.symm.trans h2
  rw [hcomp, hPN]
  calc Polynomial.C (q ^ N) * (1 + Polynomial.C (q ^ N) * Polynomial.X) * (A₁ * B₁)
      = Polynomial.C (q ^ N) * ((A₁ * (1 + Polynomial.C (q ^ N) * Polynomial.X)) * B₁) := by ring
    _ = Polynomial.C (q ^ N) * (A₂ * ((1 + Polynomial.X) * B₁)) := by rw [hArel]; ring
    _ = Polynomial.C (q ^ N) * (A₂ * (B₂ * (Polynomial.X + Polynomial.C (q ^ N)))) := by rw [← hBrel]
    _ = (Polynomial.X + Polynomial.C (q ^ N)) * (Polynomial.C (q ^ N) * (A₂ * B₂)) := by ring

private lemma PN_coeff_zero (N : ℕ) : (PN N).coeff 0 = q ^ (tri N) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, PN, Polynomial.eval_prod]
  have h : ∀ k ∈ range N,
      ((1 + Polynomial.C (q ^ k) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (q ^ (k + 1)))).eval 0 = q ^ (k + 1) := fun k _ => by
    simp
  rw [prod_congr rfl h, prod_pow_eq_pow_sum, sum_range_succ_eq_tri]

private lemma PN_coeff_rec {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * N) :
    q ^ N * (1 + q ^ j) * (PN N).coeff j =
      q ^ (j - 1) * (1 + q ^ (2 * N - j + 1)) * (PN N).coeff (j - 1) := by
  have h := congrArg (fun F : Polynomial PS2 => F.coeff j) (PN_comp_func_eq N)
  have hL : (Polynomial.C (q ^ N) * (1 + Polynomial.C (q ^ N) * Polynomial.X) * PN N).coeff j =
      q ^ N * (PN N).coeff j + q ^ (2 * N) * (PN N).coeff (j - 1) := by
    have hmul : Polynomial.C (q ^ N) * (1 + Polynomial.C (q ^ N) * Polynomial.X) * PN N =
        Polynomial.C (q ^ N) * PN N + Polynomial.C (q ^ (2 * N)) * (Polynomial.X * PN N) := by
      rw [show q ^ (2 * N) = q ^ N * q ^ N by rw [← pow_add, two_mul], map_mul]
      ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
    simp
  have hR : ((Polynomial.X + Polynomial.C (q ^ N)) * (PN N).comp (Polynomial.C q * Polynomial.X)).coeff j =
      q ^ (j - 1) * (PN N).coeff (j - 1) + q ^ N * (q ^ j * (PN N).coeff j) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, poly_comp_C_mul_X_coeff]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
    simp only [Polynomial.coeff_X_mul, Nat.succ_sub_one]
    rw [poly_comp_C_mul_X_coeff]
  rw [hL, hR] at h
  have hadd :
      (q ^ N * (PN N).coeff j + q ^ (2 * N) * (PN N).coeff (j - 1)) +
        (q ^ (2 * N) * (PN N).coeff (j - 1) + q ^ N * (q ^ j * (PN N).coeff j)) =
      (q ^ (j - 1) * (PN N).coeff (j - 1) + q ^ N * (q ^ j * (PN N).coeff j)) +
        (q ^ (2 * N) * (PN N).coeff (j - 1) + q ^ N * (q ^ j * (PN N).coeff j)) :=
    congrArg (· + (q ^ (2 * N) * (PN N).coeff (j - 1) + q ^ N * (q ^ j * (PN N).coeff j))) h
  have hsimpL :
      (q ^ N * (PN N).coeff j + q ^ (2 * N) * (PN N).coeff (j - 1)) +
        (q ^ (2 * N) * (PN N).coeff (j - 1) + q ^ N * (q ^ j * (PN N).coeff j)) =
      q ^ N * (1 + q ^ j) * (PN N).coeff j := by
    calc _ = q ^ N * (1 + q ^ j) * (PN N).coeff j +
            (q ^ (2 * N) * (PN N).coeff (j - 1) + q ^ (2 * N) * (PN N).coeff (j - 1)) := by ring
      _ = q ^ N * (1 + q ^ j) * (PN N).coeff j := by rw [add_self_ps2, add_zero]
  have hsimpR :
      (q ^ (j - 1) * (PN N).coeff (j - 1) + q ^ N * (q ^ j * (PN N).coeff j)) +
        (q ^ (2 * N) * (PN N).coeff (j - 1) + q ^ N * (q ^ j * (PN N).coeff j)) =
      q ^ (j - 1) * (1 + q ^ (2 * N - j + 1)) * (PN N).coeff (j - 1) := by
    have hexp : q ^ (2 * N) = q ^ (j - 1) * q ^ (2 * N - j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc _ = (q ^ (j - 1) + q ^ (2 * N)) * (PN N).coeff (j - 1) +
            (q ^ N * (q ^ j * (PN N).coeff j) + q ^ N * (q ^ j * (PN N).coeff j)) := by ring
      _ = (q ^ (j - 1) + q ^ (j - 1) * q ^ (2 * N - j + 1)) * (PN N).coeff (j - 1) := by
          rw [add_self_ps2, add_zero, hexp]
      _ = q ^ (j - 1) * (1 + q ^ (2 * N - j + 1)) * (PN N).coeff (j - 1) := by ring
  rw [hsimpL, hsimpR] at hadd
  exact hadd

private lemma D_mul_PN_coeff (N : ℕ) :
    ∀ j ≤ 2 * N, D j * D (2 * N - j) * (PN N).coeff j = q ^ (triIdx N j) * D (2 * N) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [D_zero, PN_coeff_zero, triIdx_zero, mul_comm]
  | succ m ih =>
    intro hm
    have hrec := PN_coeff_rec (N := N) (j := m + 1) (by omega) hm
    have hsub : 2 * N - (m + 1) + 1 = 2 * N - m := by omega
    rw [hsub, Nat.add_sub_cancel] at hrec
    have hmul := congrArg (· * (D m * D (2 * N - (m + 1)))) hrec
    have hL : q ^ N * (1 + q ^ (m + 1)) * (PN N).coeff (m + 1) * (D m * D (2 * N - (m + 1))) =
        q ^ N * (D (m + 1) * D (2 * N - (m + 1)) * (PN N).coeff (m + 1)) := by
      rw [D_succ m]
      ring
    have hR : q ^ m * (1 + q ^ (2 * N - m)) * (PN N).coeff m * (D m * D (2 * N - (m + 1))) =
        q ^ N * (q ^ (triIdx N (m + 1)) * D (2 * N)) := by
      have hD2 : D (2 * N - (m + 1)) * (1 + q ^ (2 * N - m)) = D (2 * N - m) := by
        have hstep : 2 * N - m = (2 * N - (m + 1)) + 1 := by omega
        conv_rhs => rw [hstep, D_succ]
        rw [← hstep]
      have hih := ih (by omega)
      have hexp : m + triIdx N m = N + triIdx N (m + 1) := by
        have hs := triIdx_step (N := N) (j := m + 1) (by omega) hm
        simpa using hs.symm
      calc q ^ m * (1 + q ^ (2 * N - m)) * (PN N).coeff m * (D m * D (2 * N - (m + 1)))
          = q ^ m * (D m * (D (2 * N - (m + 1)) * (1 + q ^ (2 * N - m))) * (PN N).coeff m) := by ring
        _ = q ^ m * (D m * D (2 * N - m) * (PN N).coeff m) := by rw [hD2]
        _ = q ^ m * (q ^ (triIdx N m) * D (2 * N)) := by rw [hih]
        _ = q ^ (m + triIdx N m) * D (2 * N) := by rw [← mul_assoc, ← pow_add]
        _ = q ^ (N + triIdx N (m + 1)) * D (2 * N) := by rw [hexp]
        _ = q ^ N * (q ^ (triIdx N (m + 1)) * D (2 * N)) := by rw [pow_add, mul_assoc]
    rw [hL, hR] at hmul
    have hqN : (q : PS2) ^ N ≠ 0 := pow_ne_zero N PowerSeries.X_ne_zero
    exact mul_left_cancel₀ hqN hmul

private lemma PN_natDegree_le (N : ℕ) : (PN N).natDegree ≤ 2 * N := by
  unfold PN
  calc (∏ k ∈ range N, (1 + Polynomial.C (q ^ k) * Polynomial.X) *
          (Polynomial.X + Polynomial.C (q ^ (k + 1)))).natDegree
      ≤ ∑ k ∈ range N, ((1 + Polynomial.C (q ^ k) * Polynomial.X) *
          (Polynomial.X + Polynomial.C (q ^ (k + 1)))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ range N, 2 := by
        refine sum_le_sum fun k _ => ?_
        have h1 : (1 + Polynomial.C (q ^ k) * Polynomial.X).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have h2 : (Polynomial.X + Polynomial.C (q ^ (k + 1))).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simp
        exact (Polynomial.natDegree_mul_le).trans (by omega)
    _ = 2 * N := by simp [mul_comm]

private lemma PN_deriv_eval_one (m : ℕ) :
    (PN (m + 1)).derivative.eval 1 = D m * D (m + 1) := by
  let Q : Polynomial PS2 :=
    (Polynomial.X + Polynomial.C q) *
      ∏ k ∈ range m, (1 + Polynomial.C (q ^ (k + 1)) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (q ^ (k + 2)))
  have hfac : PN (m + 1) = (1 + Polynomial.X) * Q := by
    unfold PN
    rw [prod_range_succ']
    simp only [pow_zero, map_one, one_mul, zero_add, pow_one]
    dsimp only [Q]
    rw [mul_comm, mul_assoc]
  rw [hfac, Polynomial.derivative_mul]
  have hd : (1 + Polynomial.X : Polynomial PS2).derivative = 1 := by simp
  have hzero : ((1 + Polynomial.X) * Q.derivative).eval 1 = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      add_self_ps2 1, zero_mul]
  rw [hd, one_mul, Polynomial.eval_add, hzero, add_zero]
  dsimp only [Q]
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod]
  have hprod : (∏ k ∈ range m,
      ((1 + Polynomial.C (q ^ (k + 1)) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (q ^ (k + 2)))).eval 1) =
      (∏ k ∈ range m, (1 + q ^ (k + 1))) * (∏ k ∈ range m, (1 + q ^ (k + 2))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    simp
  rw [hprod]
  have hDm1 : D (m + 1) = (1 + q) * ∏ k ∈ range m, (1 + q ^ (k + 2)) := by
    unfold D
    rw [prod_range_succ', mul_comm]
    simp
  rw [hDm1]
  unfold D
  ring

private lemma coeff_D_mul_PN_coeff_eq {d j : ℕ} (hj : j ≤ 2 * (2 * d + 2)) :
    PowerSeries.coeff d (D (2 * d + 2) * (PN (2 * d + 2)).coeff j) =
      PowerSeries.coeff d (q ^ (triIdx (2 * d + 2) j)) := by
  set N := 2 * d + 2
  have hrel : (D j * D (2 * N - j)) * (D N * (PN N).coeff j) =
      (D N * D (2 * N)) * q ^ (triIdx N j) := by
    have h := D_mul_PN_coeff N j hj
    calc (D j * D (2 * N - j)) * (D N * (PN N).coeff j)
        = D N * (D j * D (2 * N - j) * (PN N).coeff j) := by ring
      _ = D N * (q ^ (triIdx N j) * D (2 * N)) := by rw [h]
      _ = (D N * D (2 * N)) * q ^ (triIdx N j) := by ring
  have hu0 : PowerSeries.constantCoeff (D j * D (2 * N - j)) = 1 := by
    rw [map_mul, constantCoeff_D, constantCoeff_D, mul_one]
  by_cases hle : triIdx N j ≤ d
  · have hj_lo : d < j := by
      unfold triIdx at hle
      by_cases h1 : j ≤ N
      · rw [if_pos h1] at hle
        have := le_tri (N - j)
        omega
      · omega
    have hj_hi : d < 2 * N - j := by
      unfold triIdx at hle
      by_cases h1 : j ≤ N
      · omega
      · rw [if_neg h1] at hle
        have := le_tri (j - N - 1)
        omega
    have hu : ∀ i ≤ d, PowerSeries.coeff i (D j * D (2 * N - j)) =
        PowerSeries.coeff i (D N * D (2 * N)) := fun i hi => by
      refine coeff_mul_congr (fun r hr => ?_) (fun r hr => ?_)
      · rw [coeff_D_eq_E (by omega), coeff_D_eq_E (by omega)]
      · rw [coeff_D_eq_E (by omega), coeff_D_eq_E (by omega)]
    exact coeff_cancel_unit_prefix hu0 hu (fun i _ => by rw [hrel]) d le_rfl
  · have hzero : ∀ i ≤ d, PowerSeries.coeff i ((D N * D (2 * N)) * q ^ (triIdx N j)) = 0 := by
      intro i hi
      rw [PowerSeries.coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      have hp' : p.1 + p.2 = i := by simpa using hp
      have hq0 : PowerSeries.coeff p.2 (q ^ (triIdx N j)) = 0 := by
        rw [q, PowerSeries.coeff_X_pow, if_neg (by omega)]
      rw [hq0, mul_zero]
    have hprod : ∀ i ≤ d, PowerSeries.coeff i ((D j * D (2 * N - j)) * (D N * (PN N).coeff j)) =
        PowerSeries.coeff i ((D j * D (2 * N - j)) * 0) := fun i hi => by
      rw [hrel, hzero i hi, mul_zero, map_zero]
    have hres := coeff_cancel_unit_prefix hu0 (fun _ _ => rfl) hprod d le_rfl
    rw [hres, map_zero, q, PowerSeries.coeff_X_pow, if_neg (by omega)]

open Classical in
private lemma coeff_E_cube (d : ℕ) :
    PowerSeries.coeff d (E ^ 3) = if ∃ k : ℕ, d = tri k then 1 else 0 := by
  set N := 2 * d + 2
  have hE3 : PowerSeries.coeff d (E ^ 3) = PowerSeries.coeff d (D N * (D (N - 1) * D N)) := by
    rw [show E ^ 3 = E * (E * E) by ring]
    symm
    refine coeff_mul_congr (fun i hi => coeff_D_eq_E (by omega)) fun i hi => ?_
    exact coeff_mul_congr (fun r hr => coeff_D_eq_E (by omega))
      (fun r hr => coeff_D_eq_E (by omega))
  have hderiv : D (N - 1) * D N = (PN N).derivative.eval 1 := by
    have hN : N = (2 * d + 1) + 1 := rfl
    have h := PN_deriv_eval_one (2 * d + 1)
    simpa [N] using h.symm
  have hsum_eval : (PN N).derivative.eval 1 =
      ∑ j ∈ range (2 * N), ((j + 1 : ℕ) : PS2) * (PN N).coeff (j + 1) := by
    have hdeg : (PN N).derivative.natDegree < 2 * N := by
      by_cases h0 : (PN N).natDegree = 0
      · have hle := Polynomial.natDegree_derivative_le (PN N)
        omega
      · have hlt := Polynomial.natDegree_derivative_lt h0
        have h2 := PN_natDegree_le N
        omega
    rw [Polynomial.eval_eq_sum_range' hdeg 1]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_derivative, one_pow, mul_one, mul_comm, Nat.cast_succ]
  have hpair : ∑ j ∈ range (2 * N), ((j + 1 : ℕ) : PS2) * (PN N).coeff (j + 1) =
      ∑ k ∈ range N, (((N - k : ℕ) : PS2) * (PN N).coeff (N - k) +
        ((N + 1 + k : ℕ) : PS2) * (PN N).coeff (N + 1 + k)) := by
    rw [show 2 * N = N + N by omega, sum_range_add, sum_add_distrib]
    congr 1
    · rw [← sum_range_reflect (fun j => ((j + 1 : ℕ) : PS2) * (PN N).coeff (j + 1)) N]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have hidx : N - 1 - k + 1 = N - k := by omega
      rw [hidx]
    · refine sum_congr rfl fun k _ => ?_
      have hidx : N + k + 1 = N + 1 + k := by omega
      rw [hidx]
  rw [hE3, hderiv, hsum_eval, hpair, mul_sum, map_sum]
  have hterm : ∀ k ∈ range N,
      PowerSeries.coeff d (D N * (((N - k : ℕ) : PS2) * (PN N).coeff (N - k) +
        ((N + 1 + k : ℕ) : PS2) * (PN N).coeff (N + 1 + k))) =
      if d = tri k then (1 : ZMod 2) else 0 := by
    intro k hk
    have hk' := mem_range.mp hk
    have hmul1 : ∀ (c : ℕ) (f : PS2),
        PowerSeries.coeff d ((c : PS2) * f) = (c : ZMod 2) * PowerSeries.coeff d f := fun c f => by
      rw [← map_natCast PowerSeries.C c, PowerSeries.coeff_C_mul]
    rw [mul_add, map_add,
      show D N * (((N - k : ℕ) : PS2) * (PN N).coeff (N - k)) =
        ((N - k : ℕ) : PS2) * (D N * (PN N).coeff (N - k)) by ring,
      show D N * (((N + 1 + k : ℕ) : PS2) * (PN N).coeff (N + 1 + k)) =
        ((N + 1 + k : ℕ) : PS2) * (D N * (PN N).coeff (N + 1 + k)) by ring,
      hmul1, hmul1,
      coeff_D_mul_PN_coeff_eq (d := d) (j := N - k) (by omega),
      coeff_D_mul_PN_coeff_eq (d := d) (j := N + 1 + k) (by omega)]
    have ht1 : triIdx N (N - k) = tri k := by
      unfold triIdx
      rw [if_pos (by omega), show N - (N - k) = k by omega]
    have ht2 : triIdx N (N + 1 + k) = tri k := by
      unfold triIdx
      rw [if_neg (by omega), show N + 1 + k - N - 1 = k by omega]
    rw [ht1, ht2, ← add_mul]
    have hodd : ((N - k : ℕ) : ZMod 2) + ((N + 1 + k : ℕ) : ZMod 2) = 1 := by
      rw [← Nat.cast_add, show (N - k) + (N + 1 + k) = 2 * N + 1 by omega]
      push_cast
      simp [show (2 : ZMod 2) = 0 by decide]
    rw [hodd, one_mul, q, PowerSeries.coeff_X_pow]
  rw [sum_congr rfl hterm, sum_boole]
  by_cases hex : ∃ k : ℕ, d = tri k
  · rw [if_pos hex]
    obtain ⟨k₀, hk₀⟩ := hex
    have hk₀_lt : k₀ < N := by
      have := le_tri k₀
      omega
    have hfilt : (range N).filter (fun k => d = tri k) = {k₀} := by
      ext k
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨_, hk⟩
        exact tri_strictMono.injective (hk.symm.trans hk₀)
      · rintro rfl
        exact ⟨hk₀_lt, hk₀⟩
    rw [hfilt, card_singleton, Nat.cast_one]
  · rw [if_neg hex]
    have hfilt : (range N).filter (fun k => d = tri k) = ∅ := by
      ext k
      simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and]
      intro _ hk
      exact hex ⟨k, hk⟩
    rw [hfilt, card_empty, Nat.cast_zero]

private lemma odd_sq_add_even_sq_unique {p x₁ y₁ x₂ y₂ : ℕ}
    (hp : p.Prime)
    (h1 : x₁ ^ 2 + y₁ ^ 2 = p) (h2 : x₂ ^ 2 + y₂ ^ 2 = p)
    (hx1 : Odd x₁) (hy1 : Even y₁) (hx2 : Odd x₂) (_hy2 : Even y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hy1_pos : 0 < y₁ := by
    by_contra h
    have hy0 : y₁ = 0 := by omega
    rw [hy0] at h1
    have : x₁ ^ 2 = p := by omega
    have hx1_ge : 2 ≤ x₁ := by
      have := hp.two_le
      nlinarith
    have hdv : x₁ ∣ p := ⟨x₁, by nlinarith⟩
    rcases hp.eq_one_or_self_of_dvd x₁ hdv with h' | h'
    · omega
    · nlinarith
  have hy2_pos : 0 < y₂ := by
    by_contra h
    have hy0 : y₂ = 0 := by omega
    rw [hy0] at h2
    have hx2_ge : 2 ≤ x₂ := by
      have := hp.two_le
      nlinarith
    have hdv : x₂ ∣ p := ⟨x₂, by nlinarith⟩
    rcases hp.eq_one_or_self_of_dvd x₂ hdv with h' | h'
    · omega
    · nlinarith
  have hx1_pos : 0 < x₁ := by rcases hx1 with ⟨k, rfl⟩; omega
  have hx2_pos : 0 < x₂ := by rcases hx2 with ⟨k, rfl⟩; omega
  have hz1 : (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 = p := by exact_mod_cast h1
  have hz2 : (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 = p := by exact_mod_cast h2
  have hbrah1 : ((x₁ : ℤ) * x₂ + y₁ * y₂) ^ 2 + ((x₁ : ℤ) * y₂ - x₂ * y₁) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination ((x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2) * hz1 + (p : ℤ) * hz2
  have hbrah2 : ((x₁ : ℤ) * x₂ - y₁ * y₂) ^ 2 + ((x₁ : ℤ) * y₂ + x₂ * y₁) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination ((x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2) * hz1 + (p : ℤ) * hz2
  have hdiv_prod : (p : ℤ) ∣ ((x₁ : ℤ) * y₂ - x₂ * y₁) * ((x₁ : ℤ) * y₂ + x₂ * y₁) := by
    refine ⟨(x₁ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2, ?_⟩
    linear_combination -(x₂ : ℤ) ^ 2 * hz1 + (x₁ : ℤ) ^ 2 * hz2
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pos_z : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hxy_pos1 : (0 : ℤ) < (x₁ : ℤ) * y₂ := by positivity
  have hxy_pos2 : (0 : ℤ) < (x₂ : ℤ) * y₁ := by positivity
  have hsum_le : (x₁ : ℤ) * y₂ + x₂ * y₁ ≤ p := by
    have hsq_le : ((x₁ : ℤ) * y₂ + x₂ * y₁) ^ 2 ≤ (p : ℤ) ^ 2 := by
      have : (0 : ℤ) ≤ ((x₁ : ℤ) * x₂ - y₁ * y₂) ^ 2 := sq_nonneg _
      linarith
    nlinarith only [hsq_le, hp_pos_z, hxy_pos1, hxy_pos2]
  rcases hprime_int.dvd_or_dvd hdiv_prod with hminus | hplus
  · have hlt1 : (x₁ : ℤ) * y₂ - x₂ * y₁ < p := by linarith
    have hlt2 : -(p : ℤ) < (x₁ : ℤ) * y₂ - x₂ * y₁ := by linarith
    obtain ⟨k, hk⟩ := hminus
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : k ≤ -1 := by omega
        nlinarith only [hk, hlt2, hp_pos_z, this]
      · have : 1 ≤ k := by omega
        nlinarith only [hk, hlt1, hp_pos_z, this]
    have heq : (x₁ : ℤ) * y₂ = x₂ * y₁ := by rw [hk0, mul_zero] at hk; linarith
    have hsq : (p : ℤ) * (x₁ : ℤ) ^ 2 = (p : ℤ) * (x₂ : ℤ) ^ 2 := by
      linear_combination (x₂ : ℤ) ^ 2 * hz1 - (x₁ : ℤ) ^ 2 * hz2 + ((x₁ : ℤ) * y₂ + x₂ * y₁) * heq
    have hxsq_z : (x₁ : ℤ) ^ 2 = (x₂ : ℤ) ^ 2 := mul_left_cancel₀ hp_pos_z.ne' hsq
    have hxsq : x₁ ^ 2 = x₂ ^ 2 := by exact_mod_cast hxsq_z
    have hx : x₁ = x₂ := by nlinarith only [hxsq]
    have hy : y₁ = y₂ := by
      have : y₁ ^ 2 = y₂ ^ 2 := by rw [hx] at h1; omega
      nlinarith only [this]
    exact ⟨hx, hy⟩
  · have hpos : (0 : ℤ) < (x₁ : ℤ) * y₂ + x₂ * y₁ := by linarith
    obtain ⟨k, hk⟩ := hplus
    have hk1 : k = 1 := by
      have hk_ge : 1 ≤ k := by nlinarith only [hk, hpos, hp_pos_z]
      have hk_le : k ≤ 1 := by nlinarith only [hk, hsum_le, hp_pos_z]
      omega
    have heq_p : (x₁ : ℤ) * y₂ + x₂ * y₁ = p := by rw [hk1, mul_one] at hk; exact hk
    have hzero_sq : ((x₁ : ℤ) * x₂ - y₁ * y₂) ^ 2 = 0 := by rw [heq_p] at hbrah2; linarith
    have hzero : (x₁ : ℤ) * x₂ - y₁ * y₂ = 0 := sq_eq_zero_iff.mp hzero_sq
    have hnat : x₁ * x₂ = y₁ * y₂ := by exact_mod_cast sub_eq_zero.mp hzero
    have hodd_l : Odd (x₁ * x₂) := hx1.mul hx2
    have heven_r : Even (y₁ * y₂) := hy1.mul_right y₂
    rw [hnat] at hodd_l
    exact absurd hodd_l (Nat.not_odd_iff_even.mpr heven_r)

private lemma exists_unique_rep_prime {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5) :
    ∃! ab : ℕ × ℕ, (2 * ab.1 + 1) ^ 2 + (4 * ab.2 + 2) ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hpar : (Odd u ∧ Even v) ∨ (Odd v ∧ Even u) := by
    have h1 := Nat.even_or_odd u
    have h2 := Nat.even_or_odd v
    rcases h1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases h2 with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have : (a + a) ^ 2 + (b + b) ^ 2 = 4 * (a ^ 2 + b ^ 2) := by ring
      omega
    · right; exact ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
    · left; exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · have : (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1) := by ring
      omega
  obtain ⟨x, y, hxy, hx_odd, hy_even⟩ : ∃ x y, x ^ 2 + y ^ 2 = p ∧ Odd x ∧ Even y := by
    rcases hpar with ⟨ho, he⟩ | ⟨ho, he⟩
    · exact ⟨u, v, huv, ho, he⟩
    · exact ⟨v, u, by linarith, ho, he⟩
  obtain ⟨a, ha⟩ := hx_odd
  obtain ⟨t, ht⟩ := hy_even
  have ht_odd : t % 2 = 1 := by
    have hsq : (2 * a + 1) ^ 2 % 8 = 1 := by
      have : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
      have hev : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
      rcases hev with ⟨m, hm⟩
      omega
    have hy4 : (t + t) ^ 2 = 4 * t ^ 2 := by ring
    have hmod8 : (4 * t ^ 2) % 8 = 4 := by
      rw [ha, ht, hy4] at hxy
      omega
    have htm : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases htm with h0 | h1
    · have : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      rcases this with ⟨s, rfl⟩
      have : 4 * (2 * s) ^ 2 = 8 * (2 * s ^ 2) := by ring
      omega
    · exact h1
  have hrep0 : (2 * a + 1) ^ 2 + (4 * (t / 2) + 2) ^ 2 = p := by
    have h4 : 4 * (t / 2) + 2 = t + t := by omega
    rw [h4, ← ha, ← ht]
    exact hxy
  refine ⟨(a, t / 2), hrep0, ?_⟩
  rintro ⟨a', b'⟩ h'
  dsimp only at h'
  have huniq := odd_sq_add_even_sq_unique hp h' hrep0
    ⟨a', rfl⟩ ⟨2 * b' + 1, by ring⟩ ⟨a, rfl⟩ ⟨2 * (t / 2) + 1, by ring⟩
  ext <;> dsimp <;> omega

private lemma exists_unique_rep_nine_prime {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5) :
    ∃! ab : ℕ × ℕ, (2 * ab.1 + 1) ^ 2 + (4 * ab.2 + 2) ^ 2 = 9 * p := by
  obtain ⟨⟨a₀, b₀⟩, h0, huniq0⟩ := exists_unique_rep_prime hp hmod
  dsimp only at h0
  refine ⟨(3 * a₀ + 1, 3 * b₀ + 1), ?_, ?_⟩
  · dsimp only
    have hcalc : (2 * (3 * a₀ + 1) + 1) ^ 2 + (4 * (3 * b₀ + 1) + 2) ^ 2 =
        9 * ((2 * a₀ + 1) ^ 2 + (4 * b₀ + 2) ^ 2) := by ring
    rw [hcalc, h0]
  · rintro ⟨a, b⟩ hab
    dsimp only at hab
    have h3 : (2 * a + 1) % 3 = 0 ∧ (4 * b + 2) % 3 = 0 := by
      have hmod3 : ((2 * a + 1) ^ 2 + (4 * b + 2) ^ 2) % 3 = 0 := by
        rw [hab]
        omega
      have hr1 : (2 * a + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hr2 : (4 * b + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hsq : ∀ m : ℕ, m ^ 2 % 3 = (m % 3) ^ 2 % 3 := fun m => by
        rw [Nat.pow_mod]
      have hsum : (((2 * a + 1) % 3) ^ 2 + ((4 * b + 2) % 3) ^ 2) % 3 = 0 := by
        rw [Nat.add_mod, ← hsq, ← hsq, ← Nat.add_mod]
        exact hmod3
      set r1 := (2 * a + 1) % 3
      set r2 := (4 * b + 2) % 3
      interval_cases r1 <;> interval_cases r2 <;> first | exact ⟨rfl, rfl⟩ | omega
    have ha3 : ∃ a', a = 3 * a' + 1 := ⟨a / 3, by omega⟩
    have hb3 : ∃ b', b = 3 * b' + 1 := ⟨b / 3, by omega⟩
    obtain ⟨a', rfl⟩ := ha3
    obtain ⟨b', rfl⟩ := hb3
    have hred : (2 * a' + 1) ^ 2 + (4 * b' + 2) ^ 2 = p := by
      have hcalc : (2 * (3 * a' + 1) + 1) ^ 2 + (4 * (3 * b' + 1) + 2) ^ 2 =
          9 * ((2 * a' + 1) ^ 2 + (4 * b' + 2) ^ 2) := by ring
      rw [hcalc] at hab
      omega
    have heq := huniq0 (a', b') hred
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rfl

private lemma tri_eq_iff_sq (n a b : ℕ) :
    tri a + 4 * tri b = n ↔ (2 * a + 1) ^ 2 + (4 * b + 2) ^ 2 = 8 * n + 5 := by
  have ha := two_mul_tri a
  have hb := two_mul_tri b
  constructor <;> intro h <;> nlinarith

open Classical in
private lemma coeff_expand16_E_mul_P_eq_one_of_unique {n : ℕ}
    (huniq : ∃! ab : ℕ × ℕ, (2 * ab.1 + 1) ^ 2 + (4 * ab.2 + 2) ^ 2 = 8 * n + 5) :
    PowerSeries.coeff n (PowerSeries.expand 16 (by decide) E * P) = 1 := by
  rw [expand16_E_mul_P, PowerSeries.coeff_mul]
  obtain ⟨⟨a₀, b₀⟩, h0, huniq0⟩ := huniq
  have hsum0 : tri a₀ + 4 * tri b₀ = n := (tri_eq_iff_sq n a₀ b₀).mpr h0
  have hmem0 : (tri a₀, 4 * tri b₀) ∈ Finset.HasAntidiagonal.antidiagonal n := by
    simpa using hsum0
  rw [Finset.sum_eq_single (tri a₀, 4 * tri b₀)]
  · rw [coeff_E_cube, if_pos ⟨a₀, rfl⟩, PowerSeries.coeff_expand]
    have h4 : 4 ∣ 4 * tri b₀ := ⟨tri b₀, rfl⟩
    rw [if_pos h4, Nat.mul_div_cancel_left _ (by decide), coeff_E_cube, if_pos ⟨b₀, rfl⟩, mul_one]
  · intro ij hij hne
    have hsum : ij.1 + ij.2 = n := by simpa using hij
    rw [coeff_E_cube, PowerSeries.coeff_expand]
    split_ifs with h1 h2
    · rw [coeff_E_cube]
      split_ifs with h3
      · exfalso
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h3
        have h4b : ij.2 = 4 * tri b := by
          have := Nat.mul_div_cancel' h2
          omega
        have hab : tri a + 4 * tri b = n := by omega
        have heq := huniq0 (a, b) ((tri_eq_iff_sq n a b).mp hab)
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        apply hne
        exact Prod.ext ha h4b
      · simp
    · simp
    · simp
    · simp
  · intro hnot
    exact absurd hmem0 hnot

private lemma shift_bound (x : ℝ) (hx : 10 ^ 10 ≤ x) :
    let R : ℝ := Real.sqrt (x / 24 + 1 / 36)
    let Z : Finset ℤ := Finset.Icc ⌈(1 / 6 : ℝ) - R⌉ ⌊(1 / 6 : ℝ) + R⌋
    (Z.card : ℝ) ≤ 0.42 * Real.sqrt x := by
  intro R Z
  have hx_pos : 0 < x := by positivity
  have hrad : 0 ≤ x / 24 + 1 / 36 := by positivity
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hcard : (Z.card : ℝ) ≤ 2 * R + 1 := by
    dsimp only [Z]
    rw [Int.card_Icc]
    by_cases hle : ⌈(1 / 6 : ℝ) - R⌉ ≤ ⌊(1 / 6 : ℝ) + R⌋
    · have hnn : 0 ≤ ⌊(1 / 6 : ℝ) + R⌋ + 1 - ⌈(1 / 6 : ℝ) - R⌉ := by omega
      have hcast : ((⌊(1 / 6 : ℝ) + R⌋ + 1 - ⌈(1 / 6 : ℝ) - R⌉).toNat : ℝ) =
          (⌊(1 / 6 : ℝ) + R⌋ : ℝ) + 1 - (⌈(1 / 6 : ℝ) - R⌉ : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        push_cast
        ring
      rw [hcast]
      have hfl : (⌊(1 / 6 : ℝ) + R⌋ : ℝ) ≤ 1 / 6 + R := Int.floor_le _
      have hce : 1 / 6 - R ≤ (⌈(1 / 6 : ℝ) - R⌉ : ℝ) := Int.le_ceil _
      linarith
    · have h0 : (⌊(1 / 6 : ℝ) + R⌋ + 1 - ⌈(1 / 6 : ℝ) - R⌉).toNat = 0 := by omega
      rw [h0, Nat.cast_zero]
      linarith
  have hsq_x : (10 ^ 5 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]
    linarith
  have h2R : 2 * R ≤ 0.42 * Real.sqrt x - 1 := by
    have hrhs_pos : 0 ≤ 0.42 * Real.sqrt x - 1 := by linarith
    have hsq_le : (2 * R) ^ 2 ≤ (0.42 * Real.sqrt x - 1) ^ 2 := by
      have hR2 : R ^ 2 = x / 24 + 1 / 36 := Real.sq_sqrt hrad
      have hsx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
      nlinarith
    nlinarith
  linarith

private lemma mem_Z_of_sixteen_pentagonal_le {x : ℝ} (hx : 0 ≤ x) {z : ℤ}
    (hz : (16 * pentagonal z : ℝ) ≤ x) :
    z ∈ Finset.Icc ⌈(1 / 6 : ℝ) - Real.sqrt (x / 24 + 1 / 36)⌉
      ⌊(1 / 6 : ℝ) + Real.sqrt (x / 24 + 1 / 36)⌋ := by
  have hpent : (2 : ℝ) * (pentagonal z : ℝ) = (z : ℝ) * (3 * (z : ℝ) - 1) := by
    exact_mod_cast two_mul_natCast_pentagonal z
  have hquad : ((z : ℝ) - 1 / 6) ^ 2 ≤ x / 24 + 1 / 36 := by
    nlinarith
  have hrad : 0 ≤ x / 24 + 1 / 36 := by positivity
  have habs : |(z : ℝ) - 1 / 6| ≤ Real.sqrt (x / 24 + 1 / 36) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hquad
  rw [abs_le] at habs
  rw [Finset.mem_Icc]
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

end OMA.EichhornH2

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1.H2 := by
  classical
  intro x hx
  have hx_nonneg : 0 ≤ x := by linarith
  let S₁ : Set ℕ := {p : ℕ | (p : ℝ) ≤ 8 * x ∧ Nat.Prime p ∧ p % 8 = 5}
  let S₂ : Set ℕ := {p : ℕ | (p : ℝ) ≤ 8 * x / 9 ∧ Nat.Prime p ∧ p % 8 = 5}
  let F₁ : Finset ℕ := (Finset.range (⌊8 * x⌋₊ + 1)).filter fun p => Nat.Prime p ∧ p % 8 = 5
  let F₂ : Finset ℕ := (Finset.range (⌊8 * x / 9⌋₊ + 1)).filter fun p => Nat.Prime p ∧ p % 8 = 5
  have hS1 : S₁ = (F₁ : Set ℕ) := by
    ext p
    simp only [S₁, F₁, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff, Nat.le_floor_iff (by positivity : 0 ≤ 8 * x)]
  have hS2 : S₂ = (F₂ : Set ℕ) := by
    ext p
    simp only [S₂, F₂, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff, Nat.le_floor_iff (by positivity : 0 ≤ 8 * x / 9)]
  let A : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter fun n => Odd (Nat.partitionNumber n)
  have hA : ({n : ℕ | (n : ℝ) ≤ x ∧ Odd (Nat.partitionNumber n)} : Set ℕ) = (A : Set ℕ) := by
    ext n
    simp only [A, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff, Nat.le_floor_iff hx_nonneg]
  change (S₁.ncard : ℝ) + (S₂.ncard : ℝ) ≤
    0.42 * Real.sqrt x * (({n : ℕ | (n : ℝ) ≤ x ∧ Odd (Nat.partitionNumber n)} : Set ℕ).ncard : ℝ)
  rw [hS1, hS2, hA, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  let W : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter fun n =>
    PowerSeries.coeff n (PowerSeries.expand 16 (by decide) OMA.EichhornH2.E * OMA.EichhornH2.P) ≠ 0
  let f₁ : ℕ → ℕ := fun p => (p - 5) / 8
  let f₂ : ℕ → ℕ := fun p => (9 * p - 5) / 8
  have hsub1 : F₁.image f₁ ⊆ W := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    simp only [F₁, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff (by positivity : 0 ≤ 8 * x)] at hp
    rcases hp with ⟨hpx, hprime, hmod⟩
    have hp5 : 5 ≤ p := by omega
    have h8n : 8 * f₁ p + 5 = p := by dsimp [f₁]; omega
    have hn_le : (f₁ p : ℝ) ≤ x := by
      have : (8 * f₁ p + 5 : ℝ) = p := by exact_mod_cast h8n
      linarith
    simp only [W, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hx_nonneg]
    refine ⟨hn_le, ?_⟩
    have h1 := OMA.EichhornH2.coeff_expand16_E_mul_P_eq_one_of_unique
      (h8n ▸ OMA.EichhornH2.exists_unique_rep_prime hprime hmod)
    rw [h1]
    decide
  have hsub2 : F₂.image f₂ ⊆ W := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    simp only [F₂, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff (by positivity : 0 ≤ 8 * x / 9)] at hp
    rcases hp with ⟨hpx, hprime, hmod⟩
    have h8n : 8 * f₂ p + 5 = 9 * p := by dsimp [f₂]; omega
    have hn_le : (f₂ p : ℝ) ≤ x := by
      have : (8 * f₂ p + 5 : ℝ) = 9 * p := by exact_mod_cast h8n
      linarith
    simp only [W, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hx_nonneg]
    refine ⟨hn_le, ?_⟩
    have h1 := OMA.EichhornH2.coeff_expand16_E_mul_P_eq_one_of_unique
      (h8n ▸ OMA.EichhornH2.exists_unique_rep_nine_prime hprime hmod)
    rw [h1]
    decide
  have hinj1 : Set.InjOn f₁ (F₁ : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [F₁, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    dsimp [f₁] at heq
    omega
  have hinj2 : Set.InjOn f₂ (F₂ : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [F₂, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    dsimp [f₂] at heq
    omega
  have hdisj : Disjoint (F₁.image f₁) (F₂.image f₂) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rcases Finset.mem_image.mp hn1 with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hn2 with ⟨p₂, hp₂, heq⟩
    simp only [F₁, F₂, Finset.mem_filter] at hp₁ hp₂
    have h1 : 8 * f₁ p₁ + 5 = p₁ := by dsimp [f₁]; omega
    have h2 : 8 * f₂ p₂ + 5 = 9 * p₂ := by dsimp [f₂]; omega
    have hp_eq : p₁ = 9 * p₂ := by omega
    have h9 : 3 ∣ p₁ := ⟨3 * p₂, by omega⟩
    rcases hp₁.2.1.eq_one_or_self_of_dvd 3 h9 with h | h
    · omega
    · omega
  have hF_le_W : F₁.card + F₂.card ≤ W.card := by
    calc F₁.card + F₂.card
        = (F₁.image f₁).card + (F₂.image f₂).card := by
            rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
      _ = (F₁.image f₁ ∪ F₂.image f₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  let Z : Finset ℤ := Finset.Icc ⌈(1 / 6 : ℝ) - Real.sqrt (x / 24 + 1 / 36)⌉
    ⌊(1 / 6 : ℝ) + Real.sqrt (x / 24 + 1 / 36)⌋
  have hW_sub : W ⊆ (A ×ˢ Z).image (fun p : ℕ × ℤ => p.1 + 16 * pentagonal p.2) := by
    intro n hn
    simp only [W, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hx_nonneg] at hn
    rcases hn with ⟨hnx, hne⟩
    rw [PowerSeries.coeff_mul] at hne
    obtain ⟨ij, hij, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hsum : ij.1 + ij.2 = n := by simpa using hij
    obtain ⟨hE_ne, hP_ne⟩ := mul_ne_zero_iff.mp hterm
    rw [PowerSeries.coeff_expand] at hE_ne
    split_ifs at hE_ne with h16
    · have hz_mem : ij.1 / 16 ∈ Set.range pentagonal := by
        by_contra hnot
        exact hE_ne (PowerSeries.coeff_pentagonalSeries_eq_zero _ hnot)
      obtain ⟨z, hz⟩ := hz_mem
      have hodd : Odd (Nat.partitionNumber ij.2) := by
        simpa [OMA.EichhornH2.P, ZMod.natCast_eq_zero_iff_even] using hP_ne
      have h16z : 16 * pentagonal z = ij.1 := by
        rw [hz]
        exact Nat.mul_div_cancel' h16
      have hm_le : (ij.2 : ℝ) ≤ x := by
        have : (ij.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ij.2 ≤ n by omega)
        linarith
      have hz_le : (16 * pentagonal z : ℝ) ≤ x := by
        have : (16 * pentagonal z : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 16 * pentagonal z ≤ n by omega)
        linarith
      refine Finset.mem_image.mpr ⟨(ij.2, z), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
          Nat.le_floor_iff hx_nonneg]
        exact ⟨hm_le, hodd⟩
      · exact OMA.EichhornH2.mem_Z_of_sixteen_pentagonal_le hx_nonneg hz_le
      · dsimp only
        omega
    · exact absurd rfl hE_ne
  have hW_le : W.card ≤ A.card * Z.card := by
    calc W.card
        ≤ ((A ×ˢ Z).image (fun p : ℕ × ℤ => p.1 + 16 * pentagonal p.2)).card :=
          Finset.card_le_card hW_sub
      _ ≤ (A ×ˢ Z).card := Finset.card_image_le
      _ = A.card * Z.card := Finset.card_product A Z
  have hZ_le : (Z.card : ℝ) ≤ 0.42 * Real.sqrt x := OMA.EichhornH2.shift_bound x hx
  have hnat : (F₁.card : ℝ) + (F₂.card : ℝ) ≤ (A.card : ℝ) * (Z.card : ℝ) := by
    exact_mod_cast hF_le_W.trans hW_le
  calc (F₁.card : ℝ) + (F₂.card : ℝ)
      ≤ (A.card : ℝ) * (Z.card : ℝ) := hnat
    _ ≤ (A.card : ℝ) * (0.42 * Real.sqrt x) := by gcongr
    _ = 0.42 * Real.sqrt x * (A.card : ℝ) := by ring
