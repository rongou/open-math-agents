import OMAReductions.R_arxiv_2002_12874_R1
import Mathlib

/-!
# Proof of `arxiv-2002.12874.R1.H3`

Given a nonzero polynomial relation `P(s, z, D(s, z)) = 0` for the Dyck-path symmetry generating
function `D(s, z) ∈ ℚ[s][[z]]`, we shift `s = 1 + t` and expand `D(1 + t, z) = C(z) + t · G(t, z)`,
where `C(z)` is the Catalan generating function (`z C(z)^2 - C(z) + 1 = 0`) and `G(0, z) = M(z)` is
the marked-edge generating function. Extracting the lowest-degree `t`-term yields a nonzero
polynomial relation `R₀(M(z)) = 0` over `ℚ[z][C(z)]`, reducing modulo `z C(z)^2 = C(z) - 1` to
`A₀(z, M(z)) + B₀(z, M(z)) C(z) = 0`, and taking the Catalan norm gives a nonzero polynomial
`Q(z, U) = z A₀^2 + A₀ B₀ + B₀^2 ∈ ℚ[z][U]` annihilating `M(z)` formally and analytically on
`(-1/4, 1/4)` (hence eventually on `𝓝[<] (1/4)`).
-/

namespace Arxiv200212874H3

open Filter Set Polynomial OMA.S_arxiv_2002_12874
open scoped Topology BigOperators

/-! ### Part 1: Catalan recurrence and convergence bounds for Dyck paths -/

lemma height_zero {n : ℕ} (steps : Fin (2 * n) → Bool) : height steps 0 = 0 := by
  simp [height]

lemma height_succ {n : ℕ} (steps : Fin (2 * n) → Bool) {k : ℕ} (hk : k < 2 * n) :
    height steps (k + 1) = height steps k + (if steps ⟨k, hk⟩ then 1 else -1) := by
  unfold height
  have hterm : ∀ i : Fin (2 * n),
      (if i.val < k + 1 then (if steps i then (1 : ℤ) else -1) else 0) =
      (if i.val < k then (if steps i then (1 : ℤ) else -1) else 0) +
      (if i = ⟨k, hk⟩ then (if steps ⟨k, hk⟩ then (1 : ℤ) else -1) else 0) := by
    intro i
    by_cases h1 : i.val < k
    · have h2 : i.val < k + 1 := by omega
      have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      simp [h1, h2, hne]
    · by_cases h2 : i.val = k
      · have heq : i = ⟨k, hk⟩ := Fin.ext h2
        subst heq
        simp
      · have h3 : ¬ i.val < k + 1 := by omega
        have hne : i ≠ ⟨k, hk⟩ := fun h => h2 (congrArg Fin.val h)
        simp [h1, h3, hne]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp

lemma height_parity {n : ℕ} (steps : Fin (2 * n) → Bool) :
    ∀ k ≤ 2 * n, (height steps k + (k : ℤ)) % 2 = 0 := by
  intro k
  induction k with
  | zero => intro _; simp [height_zero]
  | succ k ih =>
    intro hk
    rw [height_succ steps (by omega)]
    have hprev := ih (by omega)
    cases steps ⟨k, by omega⟩ <;> push_cast <;> omega

lemma height_even_of_zero {n : ℕ} (steps : Fin (2 * n) → Bool) {k : ℕ} (hk : k ≤ 2 * n)
    (hz : height steps k = 0) : k % 2 = 0 := by
  have hp := height_parity steps k hk
  rw [hz, zero_add] at hp
  omega

lemma height_sub_shift {n m : ℕ} (steps : Fin (2 * n) → Bool) (sub : Fin (2 * m) → Bool)
    (a : ℕ) (ha : a + 2 * m ≤ 2 * n)
    (hmatch : ∀ i : Fin (2 * m), sub i = steps ⟨a + i.val, by omega⟩) :
    ∀ j ≤ 2 * m, height sub j = height steps (a + j) - height steps a := by
  intro j
  induction j with
  | zero => intro _; simp [height_zero]
  | succ j ih =>
    intro hj
    rw [height_succ sub (by omega), ih (by omega)]
    have hstep := height_succ steps (k := a + j) (by omega)
    rw [show a + (j + 1) = a + j + 1 by omega, hstep, hmatch ⟨j, by omega⟩]
    ring

noncomputable def dyckCard (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsDyck (n := n))).card

lemma dyckCard_zero : dyckCard 0 = 1 := by
  classical
  have h : (Finset.univ.filter (IsDyck (n := 0))) = Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, IsDyck]
    refine ⟨height_zero s, fun k hk => ?_⟩
    have : k = 0 := by omega
    subst this
    simp [height_zero]
  rw [dyckCard, h]
  simp

lemma dyckCard_le (n : ℕ) : dyckCard n ≤ 4 ^ n := by
  classical
  calc dyckCard n ≤ (Finset.univ : Finset (Fin (2 * n) → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ (2 * n) := by simp
    _ = 4 ^ n := by rw [pow_mul]; norm_num

private def joinDyck {n : ℕ} (k : Fin (n + 1))
    (l : Fin (2 * k.val) → Bool) (r : Fin (2 * (n - k.val)) → Bool) :
    Fin (2 * (n + 1)) → Bool := fun i =>
  if h0 : i.val = 0 then true
  else if h1 : i.val ≤ 2 * k.val then l ⟨i.val - 1, by omega⟩
  else if h2 : i.val = 2 * k.val + 1 then false
  else r ⟨i.val - (2 * k.val + 2), by have := k.isLt; have := i.isLt; omega⟩

private lemma height_join_first {n : ℕ} (k : Fin (n + 1))
    (l : Fin (2 * k.val) → Bool) (r : Fin (2 * (n - k.val)) → Bool) :
    ∀ j ≤ 2 * k.val, height (joinDyck k l r) (j + 1) = 1 + height l j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [height_succ _ (by omega), height_zero]
    simp [joinDyck, height_zero]
  | succ j ih =>
    intro hj
    rw [height_succ _ (by have := k.isLt; omega), ih (by omega), height_succ l (by omega)]
    have hval : joinDyck k l r ⟨j + 1, by have := k.isLt; omega⟩ = l ⟨j, by omega⟩ := by
      unfold joinDyck
      have hle : j + 1 ≤ 2 * k.val := by omega
      simp only [Nat.succ_ne_zero, ↓reduceDIte, hle, Nat.add_sub_cancel]
    rw [hval]
    ring

private lemma height_join_return {n : ℕ} (k : Fin (n + 1))
    (l : Fin (2 * k.val) → Bool) (r : Fin (2 * (n - k.val)) → Bool)
    (hl : IsDyck l) :
    height (joinDyck k l r) (2 * k.val + 2) = 0 := by
  rw [height_succ _ (by have := k.isLt; omega), height_join_first k l r (2 * k.val) le_rfl, hl.1]
  have hval : joinDyck k l r ⟨2 * k.val + 1, by have := k.isLt; omega⟩ = false := by
    unfold joinDyck
    have h2 : ¬ (2 * k.val + 1 ≤ 2 * k.val) := by omega
    simp [h2]
  simp [hval]

private lemma height_join_tail {n : ℕ} (k : Fin (n + 1))
    (l : Fin (2 * k.val) → Bool) (r : Fin (2 * (n - k.val)) → Bool)
    (hl : IsDyck l) :
    ∀ j ≤ 2 * (n - k.val), height (joinDyck k l r) (2 * k.val + 2 + j) = height r j := by
  intro j hj
  have hsub := height_sub_shift (joinDyck k l r) r (2 * k.val + 2) (by have := k.isLt; omega) (fun i => by
    unfold joinDyck
    have h1 : ¬ (2 * k.val + 2 + i.val = 0) := by omega
    have h2 : ¬ (2 * k.val + 2 + i.val ≤ 2 * k.val) := by omega
    have h3 : ¬ (2 * k.val + 2 + i.val = 2 * k.val + 1) := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    apply congrArg r; ext; dsimp only; omega) j hj
  rw [height_join_return k l r hl, sub_zero] at hsub
  exact hsub.symm

private lemma isDyck_join {n : ℕ} (k : Fin (n + 1))
    {l : Fin (2 * k.val) → Bool} {r : Fin (2 * (n - k.val)) → Bool}
    (hl : IsDyck l) (hr : IsDyck r) :
    IsDyck (joinDyck k l r) := by
  constructor
  · have h := height_join_tail k l r hl (2 * (n - k.val)) le_rfl
    have heq : 2 * k.val + 2 + 2 * (n - k.val) = 2 * (n + 1) := by omega
    rw [heq] at h
    rw [h, hr.1]
  · intro j hj
    by_cases h0 : j = 0
    · subst h0; simp [height_zero]
    · by_cases h1 : j ≤ 2 * k.val + 1
      · have h := height_join_first k l r (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at h
        rw [h]
        have := hl.2 (j - 1) (by omega)
        omega
      · have h := height_join_tail k l r hl (j - (2 * k.val + 2)) (by omega)
        rw [show 2 * k.val + 2 + (j - (2 * k.val + 2)) = j by omega] at h
        rw [h]
        exact hr.2 _ (by omega)

private noncomputable def firstReturnIdx {n : ℕ} (s : Fin (2 * (n + 1)) → Bool) (hs : IsDyck s) :
    Fin (n + 1) := by
  classical
  let Z := (Finset.Icc 1 (2 * (n + 1))).filter (fun m => height s m = 0)
  have hZ : Z.Nonempty := ⟨2 * (n + 1), Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hs.1⟩⟩
  let m := Z.min' hZ
  have hm_mem : m ∈ Z := Finset.min'_mem Z hZ
  have hm_icc := (Finset.mem_filter.mp hm_mem).1
  have hm_zero : height s m = 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_le : m ≤ 2 * (n + 1) := (Finset.mem_Icc.mp hm_icc).2
  have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
  have hm_even : m % 2 = 0 := height_even_of_zero s hm_le hm_zero
  exact ⟨m / 2 - 1, by omega⟩

private lemma firstReturnIdx_spec {n : ℕ} (s : Fin (2 * (n + 1)) → Bool) (hs : IsDyck s) :
    let k := firstReturnIdx s hs
    height s (2 * k.val + 2) = 0 ∧ ∀ j, 1 ≤ j → j < 2 * k.val + 2 → 1 ≤ height s j := by
  classical
  let Z := (Finset.Icc 1 (2 * (n + 1))).filter (fun m => height s m = 0)
  have hZ : Z.Nonempty := ⟨2 * (n + 1), Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hs.1⟩⟩
  let m := Z.min' hZ
  have hm_mem : m ∈ Z := Finset.min'_mem Z hZ
  have hm_icc := (Finset.mem_filter.mp hm_mem).1
  have hm_zero : height s m = 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_le : m ≤ 2 * (n + 1) := (Finset.mem_Icc.mp hm_icc).2
  have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
  have hm_even : m % 2 = 0 := height_even_of_zero s hm_le hm_zero
  have hm_eq : 2 * (firstReturnIdx s hs).val + 2 = m := by
    change 2 * (m / 2 - 1) + 2 = m
    omega
  refine ⟨by rw [hm_eq]; exact hm_zero, fun j hj1 hj2 => ?_⟩
  rw [hm_eq] at hj2
  have hge0 := hs.2 j (by omega)
  have hne0 : height s j ≠ 0 := by
    intro hz
    have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hz⟩
    have hle : m ≤ j := Finset.min'_le Z j hjZ
    omega
  omega

private lemma dyck_first_last {n : ℕ} (s : Fin (2 * (n + 1)) → Bool) (hs : IsDyck s) :
    let k := firstReturnIdx s hs
    s ⟨0, by omega⟩ = true ∧ s ⟨2 * k.val + 1, by omega⟩ = false := by
  have ⟨hz, hpos⟩ := firstReturnIdx_spec s hs
  constructor
  · have h1 := height_succ s (k := 0) (by omega)
    rw [height_zero, zero_add] at h1
    have hge := hs.2 1 (by omega)
    cases h0 : s ⟨0, by omega⟩
    · rw [h0] at h1; simp at h1; omega
    · rfl
  · have h2 := height_succ s (k := 2 * (firstReturnIdx s hs).val + 1) (by omega)
    rw [show 2 * (firstReturnIdx s hs).val + 1 + 1 = 2 * (firstReturnIdx s hs).val + 2 by omega, hz] at h2
    have hgt := hpos (2 * (firstReturnIdx s hs).val + 1) (by omega) (by omega)
    cases hf : s ⟨2 * (firstReturnIdx s hs).val + 1, by omega⟩
    · rfl
    · rw [hf] at h2; simp at h2; omega

lemma dyckCard_succ (n : ℕ) :
    dyckCard (n + 1) = ∑ k ∈ Finset.range (n + 1), dyckCard k * dyckCard (n - k) := by
  classical
  let D (m : ℕ) := { s : Fin (2 * m) → Bool // IsDyck s }
  have hcard : ∀ m, dyckCard m = Fintype.card (D m) := fun m => by
    simp [dyckCard, D, Fintype.card_subtype]
  let toFun : (Σ k : Fin (n + 1), D k.val × D (n - k.val)) → D (n + 1) :=
    fun ⟨k, l, r⟩ => ⟨joinDyck k l.1 r.1, isDyck_join k l.2 r.2⟩
  let invFun : D (n + 1) → (Σ k : Fin (n + 1), D k.val × D (n - k.val)) := fun ⟨s, hs⟩ =>
    let k := firstReturnIdx s hs
    let l : Fin (2 * k.val) → Bool := fun i => s ⟨1 + i.val, by omega⟩
    let r : Fin (2 * (n - k.val)) → Bool := fun i => s ⟨2 * k.val + 2 + i.val, by omega⟩
    have hspec := firstReturnIdx_spec s hs
    have hfl := dyck_first_last s hs
    have h1 : height s 1 = 1 := by
      rw [height_succ s (by omega), height_zero, hfl.1]; simp
    have hl_h : ∀ j ≤ 2 * k.val, height l j = height s (1 + j) - 1 := fun j hj => by
      have := height_sub_shift s l 1 (by omega) (fun _ => rfl) j hj
      rwa [h1] at this
    have hl : IsDyck l := by
      constructor
      · rw [hl_h (2 * k.val) le_rfl]
        have hstep := height_succ s (k := 2 * k.val + 1) (by omega)
        rw [show 2 * k.val + 1 + 1 = 2 * k.val + 2 by omega, hspec.1, hfl.2] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        have : 1 + 2 * k.val = 2 * k.val + 1 := by omega
        rw [this]; omega
      · intro j hj
        rw [hl_h j hj]
        have := hspec.2 (1 + j) (by omega) (by omega)
        omega
    have hr_h : ∀ j ≤ 2 * (n - k.val), height r j = height s (2 * k.val + 2 + j) := fun j hj => by
      have := height_sub_shift s r (2 * k.val + 2) (by omega) (fun _ => rfl) j hj
      rwa [hspec.1, sub_zero] at this
    have hr : IsDyck r := by
      constructor
      · rw [hr_h (2 * (n - k.val)) le_rfl, show 2 * k.val + 2 + 2 * (n - k.val) = 2 * (n + 1) by omega]
        exact hs.1
      · intro j hj
        rw [hr_h j hj]
        exact hs.2 _ (by omega)
    ⟨k, ⟨l, hl⟩, ⟨r, hr⟩⟩
  have sigma_pair_heq : ∀ {k1 k2 : Fin (n + 1)} (hk : k1 = k2)
      (p1 : D k1.val × D (n - k1.val)) (p2 : D k2.val × D (n - k2.val)),
      (∀ i : Fin (2 * k1.val), p1.1.1 i = p2.1.1 ⟨i.val, by rw [← hk]; exact i.isLt⟩) →
      (∀ i : Fin (2 * (n - k1.val)), p1.2.1 i = p2.2.1 ⟨i.val, by rw [← hk]; exact i.isLt⟩) →
      HEq p1 p2 := by
    rintro k1 k2 rfl ⟨⟨l1, hl1⟩, ⟨r1, hr1⟩⟩ ⟨⟨l2, hl2⟩, ⟨r2, hr2⟩⟩ h1 h2
    refine heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · funext i; exact h1 i
    · funext i; exact h2 i
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨k, ⟨l, hl⟩, ⟨r, hr⟩⟩
    have hfirst : firstReturnIdx (joinDyck k l r) (isDyck_join k hl hr) = k := by
      have hspec := firstReturnIdx_spec (joinDyck k l r) (isDyck_join k hl hr)
      have hz := height_join_return k l r hl
      set k' := firstReturnIdx (joinDyck k l r) (isDyck_join k hl hr)
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos := height_join_first k l r (2 * k'.val + 1) (by omega)
        rw [show 2 * k'.val + 1 + 1 = 2 * k'.val + 2 by omega, hspec.1] at hpos
        have := hl.2 (2 * k'.val + 1) (by omega)
        omega
      · have := hspec.2 (2 * k.val + 2) (by omega) (by omega)
        omega
    refine Sigma.ext hfirst (sigma_pair_heq hfirst _ _ ?_ ?_)
    · intro i
      dsimp only [toFun, invFun]
      have hkv : (firstReturnIdx (joinDyck k l r) (isDyck_join k hl hr)).val = k.val :=
        congrArg Fin.val hfirst
      have hi : i.val < 2 * k.val := by have := i.isLt; omega
      rw [joinDyck]
      split_ifs with h0 h1 h2
      · exfalso; dsimp only at h0; omega
      · apply congrArg l; ext; dsimp only; omega
      · exfalso; dsimp only at h1; omega
      · exfalso; dsimp only at h1; omega
    · intro i
      dsimp only [toFun, invFun]
      have hkv : (firstReturnIdx (joinDyck k l r) (isDyck_join k hl hr)).val = k.val :=
        congrArg Fin.val hfirst
      rw [joinDyck]
      split_ifs with h0 h1 h2
      · exfalso; dsimp only at h0; omega
      · exfalso; dsimp only at h1; omega
      · exfalso; dsimp only at h2; omega
      · apply congrArg r; ext; dsimp only; omega
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨s, hs⟩
    ext i
    dsimp [toFun, invFun]
    set k := firstReturnIdx s hs
    have hfl := dyck_first_last s hs
    unfold joinDyck
    split_ifs with h0 h1 h2
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi, hfl.1]
    · apply congrArg s; ext; dsimp only; omega
    · have hi : i = ⟨2 * k.val + 1, by have := k.isLt; omega⟩ := Fin.ext h2
      rw [hi, hfl.2]
    · apply congrArg s; ext; dsimp only; omega
  have eqv : (Σ k : Fin (n + 1), D k.val × D (n - k.val)) ≃ D (n + 1) :=
    ⟨toFun, invFun, hleft, hright⟩
  rw [hcard (n + 1), ← Fintype.card_congr eqv, Fintype.card_sigma]
  simp_rw [Fintype.card_prod, ← hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k => dyckCard k * dyckCard (n - k))]

noncomputable def catalanSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (dyckCard n : ℚ)

lemma catalan_eq : PowerSeries.X * catalanSeries ^ 2 - catalanSeries + 1 = 0 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [catalanSeries, dyckCard_zero]
  | succ n =>
    rw [map_add, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), add_zero,
      PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul, map_zero]
    simp only [catalanSeries, PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (dyckCard i : ℚ) * (dyckCard j : ℚ)),
      dyckCard_succ n]
    push_cast
    ring

/-! ### Part 2: Purely algebraic derivation of a nonzero polynomial relation for `M(z)` -/

noncomputable def markedTotalQ (n : ℕ) : ℚ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (IsDyck (n := n)), (symmetryDegree p : ℚ)

noncomputable def markedSeriesQ : PowerSeries ℚ :=
  PowerSeries.mk markedTotalQ

noncomputable def shiftS : Weight →+* Weight :=
  Polynomial.eval₂RingHom Polynomial.C (1 + Polynomial.X)

noncomputable def unshiftS : Weight →+* Weight :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1)

lemma unshiftS_comp_shiftS : unshiftS.comp shiftS = RingHom.id Weight := by
  apply Polynomial.ringHom_ext'
  · ext q; simp [shiftS, unshiftS]
  · simp [shiftS, unshiftS]

lemma shiftS_injective : Function.Injective shiftS :=
  Function.LeftInverse.injective (fun p => by
    have := RingHom.congr_fun unshiftS_comp_shiftS p
    simpa using this)

lemma eval_zero_shiftS (p : Weight) : (shiftS p).eval 0 = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [shiftS, Polynomial.eval₂_monomial]

lemma coeff_one_shiftS (p : Weight) : (shiftS p).coeff 1 = (Polynomial.derivative p).eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [shiftS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
    cases n with
    | zero => simp
    | succ n =>
      rw [add_comm (1 : Weight) Polynomial.X, add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 1]
      · simp [Polynomial.coeff_C_mul]
      · intro k _ hne
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma dyck_eval_one (n : ℕ) : (PowerSeries.coeff n dyckSeries).eval 1 = (dyckCard n : ℚ) := by
  classical
  simp [dyckSeries, dyckCard, Polynomial.eval_finsetSum]

lemma dyck_deriv_one (n : ℕ) :
    (Polynomial.derivative (PowerSeries.coeff n dyckSeries)).eval 1 = markedTotalQ n := by
  classical
  simp [dyckSeries, markedTotalQ, map_sum, Polynomial.eval_finsetSum, Polynomial.derivative_X_pow]

noncomputable def dyckShift : PowerSeries Weight :=
  dyckSeries.map shiftS

noncomputable def G_ps : PowerSeries Weight :=
  PowerSeries.mk fun n => (shiftS (PowerSeries.coeff n dyckSeries)).divX

lemma dyckShift_eq :
    dyckShift = catalanSeries.map Polynomial.C + PowerSeries.C Polynomial.X * G_ps := by
  apply PowerSeries.ext
  intro n
  simp only [dyckShift, PowerSeries.coeff_map, map_add, PowerSeries.coeff_C_mul,
    catalanSeries, G_ps, PowerSeries.coeff_mk]
  have hdiv := Polynomial.X_mul_divX_add (shiftS (PowerSeries.coeff n dyckSeries))
  have h0 : (shiftS (PowerSeries.coeff n dyckSeries)).coeff 0 = (dyckCard n : ℚ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_shiftS, dyck_eval_one]
  rw [h0] at hdiv
  linear_combination -hdiv

lemma G_ps_eval_zero : G_ps.map (Polynomial.evalRingHom 0) = markedSeriesQ := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, G_ps, markedSeriesQ, PowerSeries.coeff_mk,
    Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_divX, zero_add, coeff_one_shiftS, dyck_deriv_one]

noncomputable def sliceT (f : Polynomial Weight) (k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ f.support, Polynomial.monomial j ((f.coeff j).coeff k)

lemma sliceT_coeff (f : Polynomial Weight) (k j : ℕ) :
    (sliceT f k).coeff j = (f.coeff j).coeff k := by
  classical
  unfold sliceT
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ∈ f.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro h; exact absurd hj h
  · have hz : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [hz, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b ≠ j := fun h => hj (h ▸ hb)
    simp [Polynomial.coeff_monomial, hne]

lemma sliceT_eq_zero_of_gt (f : Polynomial Weight) {K k : ℕ}
    (hK : ∀ j ∈ f.support, (f.coeff j).natDegree ≤ K) (hk : K < k) :
    sliceT f k = 0 := by
  ext j
  rw [sliceT_coeff, Polynomial.coeff_zero]
  by_cases hj : j ∈ f.support
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hK j hj) hk)
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero]

lemma poly_eq_sum_sliceT (f : Polynomial Weight) {K : ℕ}
    (hK : ∀ j ∈ f.support, (f.coeff j).natDegree ≤ K) :
    (f.toPowerSeries : PowerSeries Weight) =
      ∑ k ∈ Finset.range (K + 1),
        PowerSeries.C (Polynomial.X ^ k) * ((sliceT f k).toPowerSeries.map Polynomial.C) := by
  apply PowerSeries.ext
  intro j
  simp only [Polynomial.coeff_coe, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    sliceT_coeff]
  by_cases hj : j ∈ f.support
  · have hdeg : (f.coeff j).natDegree ≤ K := hK j hj
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (f.coeff j) (Nat.lt_succ_of_le hdeg)]
    apply Finset.sum_congr rfl; intro k _; ring
  · have hz : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp

noncomputable def maxTDeg (P1 : Polynomial (Polynomial Weight)) : ℕ :=
  (Finset.range (P1.natDegree + 1)).sup fun i =>
    (P1.coeff i).support.sup fun j => ((P1.coeff i).coeff j).natDegree

lemma coeff_tdeg_le_maxTDeg (P1 : Polynomial (Polynomial Weight)) {i j : ℕ}
    (hj : j ∈ (P1.coeff i).support) :
    ((P1.coeff i).coeff j).natDegree ≤ maxTDeg P1 := by
  have hi : i ≤ P1.natDegree := by
    by_contra hlt
    have hz : P1.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, Polynomial.support_zero] at hj
    exact Finset.notMem_empty _ hj
  exact le_trans
    (Finset.le_sup (f := fun j => ((P1.coeff i).coeff j).natDegree) hj)
    (Finset.le_sup (f := fun i => (P1.coeff i).support.sup fun j => ((P1.coeff i).coeff j).natDegree)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

noncomputable def R_poly (P1 : Polynomial (Polynomial Weight)) (m : ℕ) :
    Polynomial (PowerSeries ℚ) :=
  ∑ i ∈ Finset.range (P1.natDegree + 1),
    ∑ r ∈ Finset.range (min i m + 1),
      Polynomial.monomial r
        ((Nat.choose i r : PowerSeries ℚ) *
          (sliceT (P1.coeff i) (m - r)).toPowerSeries * catalanSeries ^ (i - r))

lemma R_poly_exists_ne_zero {P1 : Polynomial (Polynomial Weight)} (hP1 : P1 ≠ 0) :
    ∃ m : ℕ, R_poly P1 m ≠ 0 := by
  let i₀ := P1.natDegree
  have hi₀ : P1.coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP1
  have hsupp : (P1.coeff i₀).support.Nonempty := Polynomial.support_nonempty.mpr hi₀
  obtain ⟨j, hj⟩ := hsupp
  have hcj : (P1.coeff i₀).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hcj
  have hck : ((P1.coeff i₀).coeff j).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  refine ⟨i₀ + k, fun hz => hck ?_⟩
  have hcoeff := congrArg (fun q : Polynomial (PowerSeries ℚ) => PowerSeries.coeff j (q.coeff i₀)) hz
  simp only [Polynomial.coeff_zero, map_zero] at hcoeff
  rw [R_poly, Polynomial.finsetSum_coeff] at hcoeff
  rw [Finset.sum_eq_single i₀] at hcoeff
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀] at hcoeff
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_coe,
        sliceT_coeff] at hcoeff
      exact hcoeff
    · intro r _ hne
      simp [Polynomial.coeff_monomial, hne]
    · intro habs
      exfalso; apply habs
      exact Finset.mem_range.mpr (by omega)
  · intro i hi hne
    have hlt : i < i₀ := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro r hr
    have hrlt : r ≠ i₀ := by have := Finset.mem_range.mp hr; omega
    simp [Polynomial.coeff_monomial, hrlt]
  · intro habs
    exfalso; apply habs
    exact Finset.mem_range.mpr (Nat.lt_succ_self i₀)

lemma sum_R_poly_eval (P1 : Polynomial (Polynomial Weight)) (G : PowerSeries Weight) :
    ∑ m ∈ Finset.range (P1.natDegree + maxTDeg P1 + 1),
      PowerSeries.C (Polynomial.X ^ m) *
        (R_poly P1 m).eval₂ (PowerSeries.map Polynomial.C) G =
      P1.eval₂ Polynomial.coeToPowerSeries.ringHom
        (catalanSeries.map Polynomial.C + PowerSeries.C Polynomial.X * G) := by
  let D := P1.natDegree
  let K := maxTDeg P1
  have hinner : ∀ m : ℕ,
      PowerSeries.C (Polynomial.X ^ m) *
        (R_poly P1 m).eval₂ (PowerSeries.map Polynomial.C) G =
      ∑ i ∈ Finset.range (D + 1),
        ∑ r ∈ Finset.range (i + 1),
          if r ≤ m then
            PowerSeries.C (Polynomial.X ^ (m - r)) *
              ((sliceT (P1.coeff i) (m - r)).toPowerSeries.map Polynomial.C) *
              ((Nat.choose i r : PowerSeries Weight) *
                (catalanSeries.map Polynomial.C) ^ (i - r) *
                (PowerSeries.C Polynomial.X * G) ^ r)
          else 0 := by
    intro m
    unfold R_poly
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hsub : ∀ r ∈ Finset.range (min i m + 1), r ∈ Finset.range (i + 1) := by
      intro r hr; rw [Finset.mem_range] at hr ⊢; omega
    rw [← Finset.sum_subset (s₁ := Finset.range (min i m + 1)) (s₂ := Finset.range (i + 1)) hsub]
    · apply Finset.sum_congr rfl; intro r hr
      have hrm : r ≤ m := by have := Finset.mem_range.mp hr; omega
      rw [if_pos hrm]
      simp only [map_mul, map_pow, map_natCast, mul_pow]
      have hpow : (PowerSeries.C Polynomial.X : PowerSeries Weight) ^ m =
          (PowerSeries.C Polynomial.X) ^ (m - r) * (PowerSeries.C Polynomial.X) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrm]
      rw [hpow]
      ring
    · intro r hr hnot
      have hgt : ¬ r ≤ m := by
        rw [Finset.mem_range] at hr hnot; omega
      rw [if_neg hgt]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  rw [Polynomial.eval₂_eq_sum_range]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.sum_comm]
  have hsum_m : ∀ r ∈ Finset.range (i + 1),
      (∑ m ∈ Finset.range (D + K + 1),
        if r ≤ m then
          PowerSeries.C (Polynomial.X ^ (m - r)) *
            ((sliceT (P1.coeff i) (m - r)).toPowerSeries.map Polynomial.C) *
            ((Nat.choose i r : PowerSeries Weight) *
              (catalanSeries.map Polynomial.C) ^ (i - r) *
              (PowerSeries.C Polynomial.X * G) ^ r)
        else 0) =
      (P1.coeff i).toPowerSeries *
        ((Nat.choose i r : PowerSeries Weight) *
          (catalanSeries.map Polynomial.C) ^ (i - r) *
          (PowerSeries.C Polynomial.X * G) ^ r) := by
    intro r hr
    have hri : r ≤ i := by have := Finset.mem_range.mp hr; omega
    have hiD : i ≤ D := by have := Finset.mem_range.mp hi; omega
    let term (k : ℕ) : PowerSeries Weight :=
      PowerSeries.C (Polynomial.X ^ k) * ((sliceT (P1.coeff i) k).toPowerSeries.map Polynomial.C)
    have h1 : (∑ m ∈ Finset.range (D + K + 1),
        if r ≤ m then term (m - r) * ((Nat.choose i r : PowerSeries Weight) *
          (catalanSeries.map Polynomial.C) ^ (i - r) * (PowerSeries.C Polynomial.X * G) ^ r) else 0) =
      (∑ m ∈ Finset.range (D + K + 1), if r ≤ m then term (m - r) else 0) *
        ((Nat.choose i r : PowerSeries Weight) *
          (catalanSeries.map Polynomial.C) ^ (i - r) * (PowerSeries.C Polynomial.X * G) ^ r) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
    rw [h1]
    congr 1
    rw [poly_eq_sum_sliceT (P1.coeff i) (K := K) (fun j hj => coeff_tdeg_le_maxTDeg P1 hj)]
    have hzero : ∀ k, K < k → term k = 0 := fun k hk => by
      simp [term, sliceT_eq_zero_of_gt (P1.coeff i) (fun j hj => coeff_tdeg_le_maxTDeg P1 hj) hk]
    have hsubIco : Finset.Ico r (r + K + 1) ⊆ Finset.range (D + K + 1) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsubIco]
    · symm
      refine Finset.sum_nbij (fun k => k + r) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k1 _ k2 _ heq; dsimp only at heq; omega
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_Ico] at hm
        exact ⟨m - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro k _
        have hle : r ≤ k + r := by omega
        dsimp only [term]
        rw [if_pos hle, Nat.add_sub_cancel]
    · intro m hm hnot
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Ico] at hnot
      by_cases hrm : r ≤ m
      · rw [if_pos hrm]
        exact hzero (m - r) (by omega)
      · rw [if_neg hrm]
  rw [Finset.sum_congr rfl hsum_m, ← Finset.mul_sum]
  congr 1
  rw [add_comm (catalanSeries.map Polynomial.C), add_pow]
  apply Finset.sum_congr rfl; intro r _
  ring

/-! ### Part 2b: Catalan linear reduction `z^k * C(z)^k = α_k(z) + β_k(z) * C(z)` -/

noncomputable def catPair : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (1, 0)
  | k + 1 =>
    let p := catPair k
    (-p.2, Polynomial.X * p.1 + p.2)

lemma catPair_spec (k : ℕ) :
    PowerSeries.X ^ k * catalanSeries ^ k =
      (catPair k).1.toPowerSeries + (catPair k).2.toPowerSeries * catalanSeries := by
  induction k with
  | zero => simp [catPair]
  | succ k ih =>
    have hcat : PowerSeries.X * catalanSeries ^ 2 = catalanSeries - 1 := by
      linear_combination catalan_eq
    simp only [catPair]
    rw [Polynomial.coe_neg, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X]
    have hstep : PowerSeries.X ^ (k + 1) * catalanSeries ^ (k + 1) =
        PowerSeries.X * catalanSeries * (PowerSeries.X ^ k * catalanSeries ^ k) := by ring
    rw [hstep, ih]
    linear_combination (catPair k).2.toPowerSeries * hcat

lemma exists_linear_catalan_relation {P1 : Polynomial (Polynomial Weight)} (hP1 : P1 ≠ 0)
    (hEq : P1.eval₂ Polynomial.coeToPowerSeries.ringHom dyckShift = 0) :
    ∃ A B : Polynomial (Polynomial ℚ), (A ≠ 0 ∨ B ≠ 0) ∧
      A.eval₂ Polynomial.coeToPowerSeries.ringHom markedSeriesQ +
        B.eval₂ Polynomial.coeToPowerSeries.ringHom markedSeriesQ * catalanSeries = 0 := by
  classical
  have hex := R_poly_exists_ne_zero hP1
  let m₀ := Nat.find hex
  have hm₀_ne : R_poly P1 m₀ ≠ 0 := Nat.find_spec hex
  have hm₀_min : ∀ m < m₀, R_poly P1 m = 0 := fun m hm => not_not.mp (Nat.find_min hex hm)
  let D := P1.natDegree
  let K := maxTDeg P1
  have hR_zero_of_gt : ∀ m, D + K < m → R_poly P1 m = 0 := by
    intro m hm
    unfold R_poly
    apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro r hr
    have hiD : i ≤ D := by have := Finset.mem_range.mp hi; omega
    have hri : r ≤ i := by have := Finset.mem_range.mp hr; omega
    have hgt : K < m - r := by omega
    rw [sliceT_eq_zero_of_gt (P1.coeff i) (fun j hj => coeff_tdeg_le_maxTDeg P1 hj) hgt]
    simp
  have hm₀_le : m₀ ≤ D + K := by
    by_contra hgt
    exact hm₀_ne (hR_zero_of_gt m₀ (by omega))
  have hsum0 : ∑ m ∈ Finset.range (D + K + 1),
      PowerSeries.C (Polynomial.X ^ m) *
        (R_poly P1 m).eval₂ (PowerSeries.map Polynomial.C) G_ps = 0 := by
    rw [sum_R_poly_eval P1 G_ps, ← dyckShift_eq, hEq]
  have hfactor : PowerSeries.C (Polynomial.X ^ m₀) *
      (∑ m ∈ Finset.Ico m₀ (D + K + 1),
        PowerSeries.C (Polynomial.X ^ (m - m₀)) *
          (R_poly P1 m).eval₂ (PowerSeries.map Polynomial.C) G_ps) = 0 := by
    rw [Finset.mul_sum]
    have hsub : Finset.Ico m₀ (D + K + 1) ⊆ Finset.range (D + K + 1) := by
      intro m hm; rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr hm.2
    rw [← hsum0, ← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro m hm
      rw [Finset.mem_Ico] at hm
      rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_cancel' hm.1]
    · intro m hm hnot
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Ico] at hnot
      have hlt : m < m₀ := by omega
      rw [hm₀_min m hlt, Polynomial.eval₂_zero, mul_zero]
  have hCX_ne : (PowerSeries.C (Polynomial.X ^ m₀) : PowerSeries Weight) ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp only [PowerSeries.coeff_zero_C, map_zero] at h0
    exact pow_ne_zero m₀ Polynomial.X_ne_zero h0
  have htail0 : ∑ m ∈ Finset.Ico m₀ (D + K + 1),
      PowerSeries.C (Polynomial.X ^ (m - m₀)) *
        (R_poly P1 m).eval₂ (PowerSeries.map Polynomial.C) G_ps = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hCX_ne
  have hev0 := congrArg (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ))) htail0
  rw [map_zero, map_sum] at hev0
  rw [Finset.sum_eq_single m₀] at hev0
  · simp only [Nat.sub_self, pow_zero, map_one, one_mul] at hev0
    have hcomp : (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ))).comp (PowerSeries.map Polynomial.C) =
        RingHom.id (PowerSeries ℚ) := by
      ext f n
      simp
    have hRm₀_eval : (R_poly P1 m₀).eval markedSeriesQ = 0 := by
      rw [← G_ps_eval_zero]
      have hhom := Polynomial.hom_eval₂ (R_poly P1 m₀) (PowerSeries.map Polynomial.C)
        (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ))) G_ps
      rw [hcomp] at hhom
      rw [Polynomial.eval, ← hhom]
      exact hev0
    -- Now multiply R_poly P1 m₀ by z^D and reduce C(z)^(i - r) via catPair
    let A : Polynomial (Polynomial ℚ) :=
      ∑ i ∈ Finset.range (D + 1),
        ∑ r ∈ Finset.range (min i m₀ + 1),
          Polynomial.monomial r
            ((Nat.choose i r : Polynomial ℚ) *
              Polynomial.X ^ (D - (i - r)) *
              sliceT (P1.coeff i) (m₀ - r) *
              (catPair (i - r)).1)
    let B : Polynomial (Polynomial ℚ) :=
      ∑ i ∈ Finset.range (D + 1),
        ∑ r ∈ Finset.range (min i m₀ + 1),
          Polynomial.monomial r
            ((Nat.choose i r : Polynomial ℚ) *
              Polynomial.X ^ (D - (i - r)) *
              sliceT (P1.coeff i) (m₀ - r) *
              (catPair (i - r)).2)
    have hcoeff_AB : ∀ r : ℕ,
        PowerSeries.X ^ D * (R_poly P1 m₀).coeff r =
          (A.coeff r).toPowerSeries + (B.coeff r).toPowerSeries * catalanSeries := by
      intro r
      have hL : PowerSeries.X ^ D * (R_poly P1 m₀).coeff r =
          ∑ i ∈ Finset.range (D + 1), ∑ s ∈ Finset.range (min i m₀ + 1),
            PowerSeries.X ^ D *
              (Polynomial.monomial s ((Nat.choose i s : PowerSeries ℚ) *
                (sliceT (P1.coeff i) (m₀ - s)).toPowerSeries * catalanSeries ^ (i - s))).coeff r := by
        simp only [R_poly, D, Polynomial.finsetSum_coeff, Finset.mul_sum]
      have hA : (A.coeff r).toPowerSeries =
          ∑ i ∈ Finset.range (D + 1), ∑ s ∈ Finset.range (min i m₀ + 1),
            ((Polynomial.monomial s ((Nat.choose i s : Polynomial ℚ) * Polynomial.X ^ (D - (i - s)) *
              sliceT (P1.coeff i) (m₀ - s) * (catPair (i - s)).1)).coeff r).toPowerSeries := by
        change Polynomial.coeToPowerSeries.ringHom (A.coeff r) = _
        simp only [A, Polynomial.finsetSum_coeff, map_sum]
        rfl
      have hB : (B.coeff r).toPowerSeries * catalanSeries =
          ∑ i ∈ Finset.range (D + 1), ∑ s ∈ Finset.range (min i m₀ + 1),
            ((Polynomial.monomial s ((Nat.choose i s : Polynomial ℚ) * Polynomial.X ^ (D - (i - s)) *
              sliceT (P1.coeff i) (m₀ - s) * (catPair (i - s)).2)).coeff r).toPowerSeries * catalanSeries := by
        change Polynomial.coeToPowerSeries.ringHom (B.coeff r) * catalanSeries = _
        simp only [B, Polynomial.finsetSum_coeff, map_sum, Finset.sum_mul]
        rfl
      rw [hL, hA, hB, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hiD : i ≤ D := by have := Finset.mem_range.mp hi; omega
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro s hs
      by_cases hsr : s = r
      · subst hsr
        simp only [Polynomial.coeff_monomial, ↓reduceIte]
        have h1 : (((Nat.choose i s : Polynomial ℚ) * Polynomial.X ^ (D - (i - s)) *
            sliceT (P1.coeff i) (m₀ - s) * (catPair (i - s)).1).toPowerSeries) =
            (Nat.choose i s : PowerSeries ℚ) * PowerSeries.X ^ (D - (i - s)) *
              (sliceT (P1.coeff i) (m₀ - s)).toPowerSeries * (catPair (i - s)).1.toPowerSeries := by
          rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
            Polynomial.coe_pow, Polynomial.coe_X]
          congr 3
          exact map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) (Nat.choose i s)
        have h2 : (((Nat.choose i s : Polynomial ℚ) * Polynomial.X ^ (D - (i - s)) *
            sliceT (P1.coeff i) (m₀ - s) * (catPair (i - s)).2).toPowerSeries) =
            (Nat.choose i s : PowerSeries ℚ) * PowerSeries.X ^ (D - (i - s)) *
              (sliceT (P1.coeff i) (m₀ - s)).toPowerSeries * (catPair (i - s)).2.toPowerSeries := by
          rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
            Polynomial.coe_pow, Polynomial.coe_X]
          congr 3
          exact map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) (Nat.choose i s)
        rw [h1, h2]
        have hle : i - s ≤ D := by omega
        have hpow : (PowerSeries.X : PowerSeries ℚ) ^ D =
            PowerSeries.X ^ (D - (i - s)) * PowerSeries.X ^ (i - s) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hcp := catPair_spec (i - s)
        calc PowerSeries.X ^ D * ((Nat.choose i s : PowerSeries ℚ) *
              (sliceT (P1.coeff i) (m₀ - s)).toPowerSeries * catalanSeries ^ (i - s))
            = (Nat.choose i s : PowerSeries ℚ) * PowerSeries.X ^ (D - (i - s)) *
              (sliceT (P1.coeff i) (m₀ - s)).toPowerSeries *
              (PowerSeries.X ^ (i - s) * catalanSeries ^ (i - s)) := by rw [hpow]; ring
          _ = (Nat.choose i s : PowerSeries ℚ) * PowerSeries.X ^ (D - (i - s)) *
              (sliceT (P1.coeff i) (m₀ - s)).toPowerSeries *
              ((catPair (i - s)).1.toPowerSeries + (catPair (i - s)).2.toPowerSeries * catalanSeries) := by
                rw [hcp]
          _ = _ := by ring
      · simp [Polynomial.coeff_monomial, hsr]
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hA0, hB0⟩
      apply hm₀_ne
      apply Polynomial.ext; intro r
      have hc := hcoeff_AB r
      rw [hA0, hB0, Polynomial.coeff_zero, Polynomial.coe_zero, zero_mul, add_zero] at hc
      rw [Polynomial.coeff_zero]
      exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero D (PowerSeries.X_ne_zero (R := ℚ)))
    refine ⟨A, B, hAB_ne, ?_⟩
    let N := max (max A.natDegree B.natDegree) (R_poly P1 m₀).natDegree
    have heval_sum : ∀ (F : Polynomial (Polynomial ℚ)), F.natDegree ≤ N →
        F.eval₂ Polynomial.coeToPowerSeries.ringHom markedSeriesQ =
          ∑ r ∈ Finset.range (N + 1), (F.coeff r).toPowerSeries * markedSeriesQ ^ r := by
      intro F hF
      rw [Polynomial.eval₂_eq_sum_range' Polynomial.coeToPowerSeries.ringHom (Nat.lt_succ_of_le hF) markedSeriesQ]
      rfl
    have hRN : (R_poly P1 m₀).natDegree ≤ N := le_max_right _ _
    have hevalR : (R_poly P1 m₀).eval markedSeriesQ =
        ∑ r ∈ Finset.range (N + 1), (R_poly P1 m₀).coeff r * markedSeriesQ ^ r := by
      rw [Polynomial.eval,
        Polynomial.eval₂_eq_sum_range' (RingHom.id _) (Nat.lt_succ_of_le hRN) markedSeriesQ]
      simp
    rw [heval_sum A (le_trans (le_max_left _ _) (le_max_left _ _)),
        heval_sum B (le_trans (le_max_right _ _) (le_max_left _ _)),
        Finset.sum_mul, ← Finset.sum_add_distrib]
    have hrewrite : (∑ r ∈ Finset.range (N + 1),
        ((A.coeff r).toPowerSeries * markedSeriesQ ^ r +
          (B.coeff r).toPowerSeries * markedSeriesQ ^ r * catalanSeries)) =
        PowerSeries.X ^ D * (R_poly P1 m₀).eval markedSeriesQ := by
      rw [hevalR, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      have hc := hcoeff_AB r
      calc (A.coeff r).toPowerSeries * markedSeriesQ ^ r +
            (B.coeff r).toPowerSeries * markedSeriesQ ^ r * catalanSeries
          = ((A.coeff r).toPowerSeries + (B.coeff r).toPowerSeries * catalanSeries) * markedSeriesQ ^ r := by ring
        _ = PowerSeries.X ^ D * (R_poly P1 m₀).coeff r * markedSeriesQ ^ r := by rw [← hc]
        _ = PowerSeries.X ^ D * ((R_poly P1 m₀).coeff r * markedSeriesQ ^ r) := by ring
    rw [hrewrite, hRm₀_eval, mul_zero]
  · intro m hm hne
    rw [Finset.mem_Ico] at hm
    have hpos : m - m₀ ≠ 0 := by omega
    rw [map_mul, PowerSeries.map_C]
    have h0 : Polynomial.evalRingHom (0 : ℚ) (Polynomial.X ^ (m - m₀)) = 0 := by
      simp [zero_pow hpos]
    rw [h0, map_zero, zero_mul]
  · intro habs
    exfalso; apply habs
    exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩

/-! ### Part 2c: Catalan norm elimination and non-vanishing via variable swap -/

noncomputable def swapPoly : Polynomial (Polynomial ℚ) →+* Polynomial (Polynomial ℚ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

lemma swapPoly_C (p : Polynomial ℚ) :
    swapPoly (Polynomial.C p) = p.map Polynomial.C := by
  simp [swapPoly]

lemma swapPoly_X : swapPoly (Polynomial.X : Polynomial (Polynomial ℚ)) = Polynomial.C Polynomial.X := by
  simp [swapPoly]

lemma swapPoly_C_X : swapPoly (Polynomial.C (Polynomial.X : Polynomial ℚ)) = Polynomial.X := by
  simp [swapPoly]

lemma swapPoly_comp_swapPoly : swapPoly.comp swapPoly = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext q; simp [swapPoly]
    · simp [swapPoly]
  · simp [swapPoly]

lemma swapPoly_injective : Function.Injective swapPoly :=
  Function.LeftInverse.injective (fun p => by
    have := RingHom.congr_fun swapPoly_comp_swapPoly p
    simpa using this)

lemma catalan_norm_ne_zero {A B : Polynomial (Polynomial ℚ)} (hAB : A ≠ 0 ∨ B ≠ 0) :
    Polynomial.C Polynomial.X * A ^ 2 + A * B + B ^ 2 ≠ 0 := by
  intro hQ0
  let F := swapPoly (2 * B + A)
  let G := swapPoly A
  have h4 : (4 : Polynomial (Polynomial ℚ)) * (Polynomial.C Polynomial.X * A ^ 2 + A * B + B ^ 2) =
      (2 * B + A) ^ 2 + (4 * Polynomial.C Polynomial.X - 1) * A ^ 2 := by ring
  have hswap : 0 = F ^ 2 + (4 * Polynomial.X - 1) * G ^ 2 := by
    have h := congrArg swapPoly h4
    rw [hQ0, mul_zero, map_zero] at h
    rw [h, map_add, map_pow, map_mul, map_sub, map_mul, map_ofNat, swapPoly_C_X, map_one, map_pow]
  have hG0 : G = 0 := by
    by_contra hGne
    have hlin_deg : (4 * Polynomial.X - 1 : Polynomial (Polynomial ℚ)).natDegree = 1 := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      · have h4ne : (4 : Polynomial ℚ) ≠ 0 := by
          intro h
          have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
          simp at this
        simp [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_one, h4ne]
    have hlin_ne : (4 * Polynomial.X - 1 : Polynomial (Polynomial ℚ)) ≠ 0 := by
      intro hz; rw [hz, Polynomial.natDegree_zero] at hlin_deg; omega
    have hG2_ne : G ^ 2 ≠ 0 := pow_ne_zero 2 hGne
    have hFne : F ≠ 0 := by
      intro hF0
      rw [hF0, zero_pow (by decide : 2 ≠ 0), zero_add] at hswap
      exact mul_ne_zero hlin_ne hG2_ne hswap.symm
    have heq : F ^ 2 = -((4 * Polynomial.X - 1) * G ^ 2) := by linear_combination -hswap
    have hdegL : (F ^ 2).natDegree = 2 * F.natDegree := by
      rw [Polynomial.natDegree_pow]
    have hdegR : (-((4 * Polynomial.X - 1) * G ^ 2)).natDegree = 1 + 2 * G.natDegree := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hlin_ne hG2_ne, hlin_deg,
        Polynomial.natDegree_pow]
    have hdegEq := congrArg Polynomial.natDegree heq
    rw [hdegL, hdegR] at hdegEq
    omega
  have hA0 : A = 0 := swapPoly_injective (by simpa [G] using hG0)
  rw [hG0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hswap
  have hF0 : F = 0 := by
    rw [sq] at hswap
    exact mul_self_eq_zero.mp hswap.symm
  have h2BA : 2 * B + A = 0 := swapPoly_injective (by simpa [F] using hF0)
  rw [hA0, add_zero] at h2BA
  have hB0 : B = 0 := by
    have h2 : (2 : Polynomial (Polynomial ℚ)) ≠ 0 := by
      intro h
      have := congrArg (fun p : Polynomial (Polynomial ℚ) => (p.coeff 0).coeff 0) h
      simp at this
    exact (mul_eq_zero.mp h2BA).resolve_left h2
  rcases hAB with h | h
  · exact h hA0
  · exact h hB0

lemma exists_formal_marked_relation
    {P : Polynomial (Polynomial Weight)} (hP : P ≠ 0)
    (hEq : P.eval₂ Polynomial.coeToPowerSeries.ringHom dyckSeries = 0) :
    ∃ Q : Polynomial (Polynomial ℚ), Q ≠ 0 ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom markedSeriesQ = 0 := by
  let P1 : Polynomial (Polynomial Weight) := P.map (Polynomial.mapRingHom shiftS)
  have hmap_inj : Function.Injective (Polynomial.mapRingHom shiftS) :=
    Polynomial.map_injective shiftS shiftS_injective
  have hP1 : P1 ≠ 0 := by
    intro hz
    apply hP
    exact Polynomial.map_injective _ hmap_inj (by simpa [P1] using hz)
  have hP1_eq : P1.eval₂ Polynomial.coeToPowerSeries.ringHom dyckShift = 0 := by
    have hcomm : Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom shiftS) =
        (PowerSeries.map shiftS).comp Polynomial.coeToPowerSeries.ringHom := by
      apply RingHom.ext; intro f; apply PowerSeries.ext; intro n
      simp
    have h1 := Polynomial.hom_eval₂ P Polynomial.coeToPowerSeries.ringHom (PowerSeries.map shiftS) dyckSeries
    rw [hEq, map_zero] at h1
    change (P.map (Polynomial.mapRingHom shiftS)).eval₂ Polynomial.coeToPowerSeries.ringHom
      (dyckSeries.map shiftS) = 0
    rw [Polynomial.eval₂_map, hcomm, ← h1]
  obtain ⟨A, B, hAB, hlin⟩ := exists_linear_catalan_relation hP1 hP1_eq
  let Q : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X * A ^ 2 + A * B + B ^ 2
  refine ⟨Q, catalan_norm_ne_zero hAB, ?_⟩
  simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C]
  have hX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial ℚ) = PowerSeries.X :=
    Polynomial.coe_X
  rw [hX]
  let a := A.eval₂ Polynomial.coeToPowerSeries.ringHom markedSeriesQ
  let b := B.eval₂ Polynomial.coeToPowerSeries.ringHom markedSeriesQ
  change PowerSeries.X * a ^ 2 + a * b + b ^ 2 = 0
  have hlin' : a + b * catalanSeries = 0 := hlin
  linear_combination (PowerSeries.X * a + b - PowerSeries.X * b * catalanSeries) * hlin' +
    b ^ 2 * catalan_eq

/-! ### Part 3: Absolute convergence on `(-1/4, 1/4)` and evaluation homomorphism -/

lemma symmetryDegree_le {n : ℕ} (steps : Fin (2 * n) → Bool) : symmetryDegree steps ≤ n := by
  calc symmetryDegree steps ≤ (Finset.range n).card := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

lemma markedTotalQ_nonneg (n : ℕ) : (0 : ℝ) ≤ (markedTotalQ n : ℝ) := by
  classical
  simp only [markedTotalQ, Rat.cast_sum, Rat.cast_natCast]
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma markedTotalQ_le (n : ℕ) : (markedTotalQ n : ℝ) ≤ (n : ℝ) * 4 ^ n := by
  classical
  simp only [markedTotalQ, Rat.cast_sum, Rat.cast_natCast]
  calc ∑ p ∈ Finset.univ.filter (IsDyck (n := n)), (symmetryDegree p : ℝ)
      ≤ ∑ _p ∈ Finset.univ.filter (IsDyck (n := n)), (n : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact_mod_cast symmetryDegree_le p
    _ = (dyckCard n : ℝ) * (n : ℝ) := by simp [dyckCard]
    _ ≤ (4 ^ n : ℝ) * (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
        exact_mod_cast dyckCard_le n
    _ = (n : ℝ) * 4 ^ n := by ring

lemma summable_markedSeries_norm {z : ℝ} (hz : |z| < 1 / 4) :
    Summable (fun n : ℕ => ‖(markedTotalQ n : ℝ) * z ^ n‖) := by
  let r : ℝ := 4 * |z|
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hr_lt_ρ : r < ρ := by dsimp [ρ]; linarith
  let r1 : ℝ := (r + ρ) / 2
  have hr1_pos : 0 < r1 := by dsimp [r1]; linarith
  have hr_le_r1 : r ≤ r1 := by dsimp [r1]; linarith
  have hr1_lt_ρ : r1 < ρ := by dsimp [r1]; linarith
  let α : ℝ := Real.log (ρ / r1)
  have hα_pos : 0 < α := Real.log_pos (by rw [one_lt_div hr1_pos]; exact hr1_lt_ρ)
  have hexp_α : Real.exp α = ρ / r1 := Real.exp_log (div_pos hρ_pos hr1_pos)
  have hgeom : Summable (fun n : ℕ => (1 / α) * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ_pos.le hρ_lt).mul_left (1 / α)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (markedTotalQ_nonneg n), norm_pow, Real.norm_eq_abs]
  have h1 : (markedTotalQ n : ℝ) * |z| ^ n ≤ (n : ℝ) * r ^ n := by
    have hmul : (n : ℝ) * 4 ^ n * |z| ^ n = (n : ℝ) * r ^ n := by dsimp [r]; rw [mul_pow]; ring
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right (markedTotalQ_le n) (pow_nonneg (abs_nonneg z) n)
  have h2 : (n : ℝ) * r ^ n ≤ (n : ℝ) * r1 ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nonneg hr_le_r1 n) (Nat.cast_nonneg n)
  have h3 : (n : ℝ) ≤ (1 / α) * (Real.exp α) ^ n := by
    rw [← Real.exp_nat_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ hα_pos]
    have := Real.add_one_le_exp ((n : ℝ) * α)
    linarith
  calc (markedTotalQ n : ℝ) * |z| ^ n ≤ (n : ℝ) * r1 ^ n := h1.trans h2
    _ ≤ ((1 / α) * (Real.exp α) ^ n) * r1 ^ n :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg hr1_pos.le n)
    _ = (1 / α) * (Real.exp α * r1) ^ n := by rw [mul_pow]; ring
    _ = (1 / α) * ρ ^ n := by rw [hexp_α, div_mul_cancel₀ _ hr1_pos.ne']

def IsAbsConv (z : ℝ) (f : PowerSeries ℝ) : Prop :=
  Summable (fun n : ℕ => ‖PowerSeries.coeff n f * z ^ n‖)

noncomputable def evalPS (z : ℝ) (f : PowerSeries ℝ) : ℝ :=
  ∑' n : ℕ, PowerSeries.coeff n f * z ^ n

lemma isAbsConv_zero (z : ℝ) : IsAbsConv z 0 := by
  simp [IsAbsConv]

lemma evalPS_zero (z : ℝ) : evalPS z 0 = 0 := by
  simp [evalPS]

lemma isAbsConv_poly (z : ℝ) (p : Polynomial ℝ) : IsAbsConv z p.toPowerSeries := by
  unfold IsAbsConv
  apply summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1))
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n)]

lemma evalPS_poly (z : ℝ) (p : Polynomial ℝ) : evalPS z p.toPowerSeries = p.eval z := by
  unfold evalPS
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_congr rfl; intro n _; simp
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n)]

lemma isAbsConv_add {z : ℝ} {f g : PowerSeries ℝ} (hf : IsAbsConv z f) (hg : IsAbsConv z g) :
    IsAbsConv z (f + g) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hf.add hg)
  rw [map_add, add_mul]
  exact norm_add_le _ _

lemma evalPS_add {z : ℝ} {f g : PowerSeries ℝ} (hf : IsAbsConv z f) (hg : IsAbsConv z g) :
    evalPS z (f + g) = evalPS z f + evalPS z g := by
  unfold evalPS
  simp_rw [map_add, add_mul]
  exact hf.of_norm.tsum_add hg.of_norm

lemma isAbsConv_mul {z : ℝ} {f g : PowerSeries ℝ} (hf : IsAbsConv z f) (hg : IsAbsConv z g) :
    IsAbsConv z (f * g) := by
  have hprod := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  refine hprod.congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro p hp
  have hsum : p.1 + p.2 = n := by simpa using hp
  rw [← hsum, pow_add]; ring

lemma evalPS_mul {z : ℝ} {f g : PowerSeries ℝ} (hf : IsAbsConv z f) (hg : IsAbsConv z g) :
    evalPS z (f * g) = evalPS z f * evalPS z g := by
  unfold evalPS
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  apply tsum_congr; intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p hp
  have hsum : p.1 + p.2 = n := by simpa using hp
  rw [← hsum, pow_add]; ring

lemma isAbsConv_pow {z : ℝ} {f : PowerSeries ℝ} (hf : IsAbsConv z f) :
    ∀ k : ℕ, IsAbsConv z (f ^ k)
  | 0 => by simpa using isAbsConv_poly z 1
  | k + 1 => by rw [pow_succ]; exact isAbsConv_mul (isAbsConv_pow hf k) hf

lemma evalPS_pow {z : ℝ} {f : PowerSeries ℝ} (hf : IsAbsConv z f) :
    ∀ k : ℕ, evalPS z (f ^ k) = (evalPS z f) ^ k
  | 0 => by simpa using evalPS_poly z 1
  | k + 1 => by
    rw [pow_succ, pow_succ, evalPS_mul (isAbsConv_pow hf k) hf, evalPS_pow hf k]

lemma evalPS_eval₂ {z : ℝ} {f : PowerSeries ℝ} (hf : IsAbsConv z f)
    (Q : Polynomial (Polynomial ℝ)) :
    IsAbsConv z (Q.eval₂ Polynomial.coeToPowerSeries.ringHom f) ∧
      evalPS z (Q.eval₂ Polynomial.coeToPowerSeries.ringHom f) =
        Q.eval₂ (Polynomial.evalRingHom z) (evalPS z f) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add]
    exact ⟨isAbsConv_add hp.1 hq.1, by rw [evalPS_add hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
    have hc := isAbsConv_poly z c
    have hfpow := isAbsConv_pow hf n
    refine ⟨isAbsConv_mul hc hfpow, ?_⟩
    change evalPS z (c.toPowerSeries * f ^ n) = (Polynomial.evalRingHom z) c * (evalPS z f) ^ n
    rw [evalPS_mul hc hfpow, evalPS_poly z c, evalPS_pow hf n]
    rfl

theorem h3_proof : OMA.R_arxiv_2002_12874_R1.H3 := by
  intro ⟨P, hP, hEq⟩
  obtain ⟨Q, hQ, hQ_eq⟩ := exists_formal_marked_relation hP hEq
  let castPoly : Polynomial ℚ →+* Polynomial ℝ := Polynomial.mapRingHom (Rat.castHom ℝ)
  let Q_R : Polynomial (Polynomial ℝ) := Q.map castPoly
  have hcast_inj : Function.Injective castPoly :=
    Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective
  have hQR_ne : Q_R ≠ 0 := by
    intro hz
    apply hQ
    exact Polynomial.map_injective _ hcast_inj (by simpa [Q_R] using hz)
  let markedSeriesR : PowerSeries ℝ := markedSeriesQ.map (Rat.castHom ℝ)
  have hQR_eq : Q_R.eval₂ Polynomial.coeToPowerSeries.ringHom markedSeriesR = 0 := by
    have hcomm : Polynomial.coeToPowerSeries.ringHom.comp castPoly =
        (PowerSeries.map (Rat.castHom ℝ)).comp Polynomial.coeToPowerSeries.ringHom := by
      apply RingHom.ext; intro f; apply PowerSeries.ext; intro n; simp [castPoly]
    have h1 := Polynomial.hom_eval₂ Q Polynomial.coeToPowerSeries.ringHom
      (PowerSeries.map (Rat.castHom ℝ)) markedSeriesQ
    rw [hQ_eq, map_zero] at h1
    change (Q.map castPoly).eval₂ Polynomial.coeToPowerSeries.ringHom
      (markedSeriesQ.map (Rat.castHom ℝ)) = 0
    rw [Polynomial.eval₂_map, hcomm, ← h1]
  refine ⟨Q_R, hQR_ne, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
  have hz_abs : |z| < 1 / 4 := by
    rw [abs_of_pos hz.1]
    exact hz.2
  have hconv : IsAbsConv z markedSeriesR := by
    unfold IsAbsConv
    simpa [markedSeriesR, markedSeriesQ] using summable_markedSeries_norm hz_abs
  have heval_eq : evalPS z markedSeriesR =
      ∑' n : ℕ, (by classical exact ∑ p ∈ Finset.univ.filter (IsDyck (n := n)), (symmetryDegree p : ℝ)) * z ^ n := by
    unfold evalPS
    apply tsum_congr; intro n
    classical
    simp [markedSeriesR, markedSeriesQ, markedTotalQ]
  have h0 := (evalPS_eval₂ hconv Q_R).2
  rw [hQR_eq, evalPS_zero] at h0
  rw [h0]
  congr 1
  exact heval_eq.symm

end Arxiv200212874H3

theorem OMA.solution : OMA.R_arxiv_2002_12874_R1.H3 :=
  Arxiv200212874H3.h3_proof

