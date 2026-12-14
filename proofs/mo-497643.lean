/-
Proof of MathOverflow 497643: Grassmannians, Schubert symbols and maps on cohomology.
Zero extra imports; constructive (zero Classical.choice).
-/
import OMAStatements.S_mo_497643

namespace OMA.P_mo_497643

open OMA.S_mo_497643

/-! ### Section 1: Basic field, `Nat`, `Int`, `finSum`, and `snoc` infrastructure -/

private theorem field_one_ne_zero {K : Type _} [Field K] : (1 : K) ≠ 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := Nontrivial.exists_pair_ne (α := K)
  apply hab
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * 0 := by rw [h]
    _ = 0 := mul_zero a
    _ = b * 0 := (mul_zero b).symm
    _ = b * 1 := by rw [← h]
    _ = b := mul_one b

private theorem field_inv_mul_cancel {K : Type _} [Field K] {a : K} (ha : a ≠ 0) :
    a⁻¹ * a = 1 := by
  rw [mul_comm, Field.mul_inv_cancel a ha]

private theorem field_mul_ne_zero {K : Type _} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  apply hb
  calc
    b = 1 * b := (one_mul b).symm
    _ = (a⁻¹ * a) * b := by rw [field_inv_mul_cancel ha]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * 0 := by rw [h]
    _ = 0 := mul_zero _

private theorem field_inv_ne_zero {K : Type _} [Field K] {a : K} (ha : a ≠ 0) :
    a⁻¹ ≠ 0 := by
  intro h
  apply field_one_ne_zero (K := K)
  calc
    (1 : K) = a * a⁻¹ := (Field.mul_inv_cancel a ha).symm
    _ = a * 0 := by rw [h]
    _ = 0 := mul_zero a

private theorem field_neg_ne_zero {K : Type _} [Field K] {a : K} (ha : a ≠ 0) :
    -a ≠ 0 := by
  intro h
  apply ha
  calc
    a = a + 0 := (add_zero a).symm
    _ = a + (-a) := by rw [← h]
    _ = 0 := add_neg_cancel a

private theorem field_eq_zero_of_mul_eq_zero_left {K : Type _} [Field K] {a b : K}
    (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  calc
    b = 1 * b := (one_mul b).symm
    _ = (a⁻¹ * a) * b := by rw [field_inv_mul_cancel ha]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * 0 := by rw [h]
    _ = 0 := mul_zero _

private theorem field_eq_zero_of_mul_eq_zero_right {K : Type _} [Field K] {a b : K}
    (hb : b ≠ 0) (h : a * b = 0) : a = 0 := by
  rw [mul_comm] at h
  exact field_eq_zero_of_mul_eq_zero_left hb h

private theorem snoc_castSucc {α : Type _} {m : Nat} (f : Fin m → α) (a : α) (i : Fin m) :
    snoc f a i.castSucc = f i := by
  simp [snoc, i.isLt]

private theorem snoc_last {α : Type _} {m : Nat} (f : Fin m → α) (a : α) :
    snoc f a ⟨m, Nat.lt_succ_self m⟩ = a := by
  simp [snoc]

private theorem snoc_eta {α : Type _} {m : Nat} (g : Fin (m + 1) → α) :
    snoc (fun i => g i.castSucc) (g ⟨m, Nat.lt_succ_self m⟩) = g := by
  funext i
  by_cases h : i.val < m
  · simp [snoc, h]
  · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := by
      apply Fin.ext
      change i.val = m
      have := i.isLt
      omega
    subst hi
    simp [snoc]

private theorem finSum_congr {α : Type _} [Add α] [Zero α] {m : Nat}
    {f g : Fin m → α} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_zero_field {K : Type _} [Field K] {m : Nat} :
    finSum (m := m) (fun _ => (0 : K)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih, add_zero]

private theorem finSum_zero_int {m : Nat} :
    finSum (m := m) (fun _ => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih, Int.add_zero]

private theorem finSum_zero_nat {m : Nat} :
    finSum (m := m) (fun _ => (0 : Nat)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih, Nat.add_zero]

private theorem finSum_eq_zero_field {K : Type _} [Field K] {m : Nat}
    {f : Fin m → K} (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [finSum_congr h, finSum_zero_field]

private theorem finSum_eq_zero_int {m : Nat}
    {f : Fin m → Int} (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [finSum_congr h, finSum_zero_int]

private theorem finSum_single_field {K : Type _} [Field K] {m : Nat}
    (i₀ : Fin m) (f : Fin m → K) (h : ∀ i, i ≠ i₀ → f i = 0) :
    finSum f = f i₀ := by
  induction m with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    simp only [finSum]
    by_cases hlast : i₀.val < m
    · have hflast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        apply h
        intro heq
        have : m = i₀.val := congrArg Fin.val heq
        omega
      rw [hflast, add_zero]
      have hsub := ih ⟨i₀.val, hlast⟩ (fun i => f i.castSucc) (fun i hi => by
        apply h
        intro heq
        apply hi
        apply Fin.ext
        exact (congrArg Fin.val heq : i.val = i₀.val))
      simpa using hsub
    · have hi₀ : i₀ = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext
        change i₀.val = m
        have := i₀.isLt
        omega
      subst hi₀
      have hprefix : finSum (fun i : Fin m => f i.castSucc) = 0 := by
        apply finSum_eq_zero_field
        intro i
        apply h
        intro heq
        have : i.val = m := congrArg Fin.val heq
        have := i.isLt
        omega
      rw [hprefix, zero_add]

private theorem finSum_single_int {m : Nat}
    (i₀ : Fin m) (f : Fin m → Int) (h : ∀ i, i ≠ i₀ → f i = 0) :
    finSum f = f i₀ := by
  induction m with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    simp only [finSum]
    by_cases hlast : i₀.val < m
    · have hflast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        apply h
        intro heq
        have : m = i₀.val := congrArg Fin.val heq
        omega
      rw [hflast, Int.add_zero]
      have hsub := ih ⟨i₀.val, hlast⟩ (fun i => f i.castSucc) (fun i hi => by
        apply h
        intro heq
        apply hi
        apply Fin.ext
        exact (congrArg Fin.val heq : i.val = i₀.val))
      simpa using hsub
    · have hi₀ : i₀ = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext
        change i₀.val = m
        have := i₀.isLt
        omega
      subst hi₀
      have hprefix : finSum (fun i : Fin m => f i.castSucc) = 0 := by
        apply finSum_eq_zero_int
        intro i
        apply h
        intro heq
        have : i.val = m := congrArg Fin.val heq
        have := i.isLt
        omega
      rw [hprefix, Int.zero_add]

private theorem finSum_mul_left_field {K : Type _} [Field K] {m : Nat}
    (c : K) (f : Fin m → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum, mul_zero]
  | succ m ih =>
    simp only [finSum, ih, left_distrib]

private theorem finSum_mul_left_int {m : Nat} (c : Int) (f : Fin m → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Int.mul_add]

private theorem finSum_mul_right_int {m : Nat} (f : Fin m → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Int.add_mul]

private theorem finSum_add_int {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_fin1_field {K : Type _} [Field K] (f : Fin 1 → K) :
    finSum f = f ⟨0, Nat.zero_lt_succ 0⟩ := by
  simp [finSum, zero_add]

private theorem finSum_fin2_field {K : Type _} [Field K] (f : Fin 2 → K) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp [finSum, zero_add]

private theorem finSum_nat_eq_zero_iff {m : Nat} (f : Fin m → Nat) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  induction m with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ m ih =>
    simp only [finSum, Nat.add_eq_zero_iff]
    constructor
    · intro ⟨h1, h2⟩ i
      by_cases h : i.val < m
      · exact (ih (fun j => f j.castSucc)).mp h1 ⟨i.val, h⟩
      · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; change i.val = m; have := i.isLt; omega
        subst hi; exact h2
    · intro h
      exact ⟨(ih _).mpr (fun j => h j.castSucc), h ⟨m, Nat.lt_succ_self m⟩⟩

private theorem monomDeg_snoc {n : Nat} (α : Monom n) (a : Nat) :
    monomDeg (snoc α a) = monomDeg α + a := by
  simp only [monomDeg, finSum, snoc_last]
  congr 1
  apply finSum_congr
  intro i
  exact snoc_castSucc α a i

/-! ### Section 2: Part 1 — Existence of generic Chern Schubert maps `Phi` -/

/-- Number of indices `i < bound` with `alpha i = 0`. -/
private def zeroCount {n : Nat} (α : Monom n) : ∀ (bound : Nat), bound ≤ n → Nat
  | 0, _ => 0
  | b + 1, hb =>
    zeroCount α b (Nat.le_of_succ_le hb) + if α ⟨b, hb⟩ = 0 then 1 else 0

private theorem zeroCount_mono {n : Nat} (α : Monom n) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ n) :
    zeroCount α a (Nat.le_trans hab hb) ≤ zeroCount α b hb := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have := ih h (Nat.le_of_succ_le hb)
      simp only [zeroCount]
      omega
    · have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

private theorem zeroCount_lt_of_zero {n : Nat} (α : Monom n) {i j : Nat}
    (hij : i < j) (hj : j ≤ n) (hi0 : α ⟨i, Nat.lt_of_lt_of_le hij hj⟩ = 0) :
    zeroCount α i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)) < zeroCount α j hj := by
  have h1 : zeroCount α i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)) + 1 =
      zeroCount α (i + 1) (Nat.le_trans hij hj) := by
    simp [zeroCount, hi0]
  have h2 : zeroCount α (i + 1) (Nat.le_trans hij hj) ≤ zeroCount α j hj :=
    zeroCount_mono α hij hj
  rw [← h1] at h2
  exact h2

private theorem zeroCount_surj {n : Nat} (α : Monom n) :
    ∀ (b : Nat) (hb : b ≤ n) (s : Nat), s < zeroCount α b hb →
      ∃ j : Fin n, j.val < b ∧ α j = 0 ∧
        zeroCount α j.val (Nat.le_of_lt j.isLt) = s := by
  intro b
  induction b with
  | zero =>
    intro _ s hs
    simp [zeroCount] at hs
  | succ b ih =>
    intro hb s hs
    simp only [zeroCount] at hs
    by_cases h0 : α ⟨b, hb⟩ = 0
    · simp only [h0, ↓reduceIte] at hs
      by_cases hlt : s < zeroCount α b (Nat.le_of_succ_le hb)
      · obtain ⟨j, hjb, hj0, hjs⟩ := ih (Nat.le_of_succ_le hb) s hlt
        exact ⟨j, Nat.lt_succ_of_lt hjb, hj0, hjs⟩
      · have hsEq : s = zeroCount α b (Nat.le_of_succ_le hb) := by omega
        exact ⟨⟨b, hb⟩, Nat.lt_succ_self b, h0, hsEq.symm⟩
    · simp only [h0, ↓reduceIte, Nat.add_zero] at hs
      obtain ⟨j, hjb, hj0, hjs⟩ := ih (Nat.le_of_succ_le hb) s hs
      exact ⟨j, Nat.lt_succ_of_lt hjb, hj0, hjs⟩

private def prefixSum {n : Nat} (α : Monom n) : ∀ (b : Nat), b ≤ n → Nat
  | 0, _ => 0
  | b + 1, hb => prefixSum α b (Nat.le_of_succ_le hb) + α ⟨b, hb⟩

private theorem prefixSum_eq_monomDeg {n : Nat} (α : Monom n) :
    prefixSum α n (Nat.le_refl n) = monomDeg α := by
  suffices h : ∀ (b : Nat) (hb : b ≤ n),
      prefixSum α b hb = finSum (m := b) (fun i => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩) by
    simpa [monomDeg] using h n (Nat.le_refl n)
  intro b
  induction b with
  | zero => intro _; rfl
  | succ b ih =>
    intro hb
    simp only [prefixSum, finSum]
    rw [ih (Nat.le_of_succ_le hb)]
    rfl

private theorem prefixSum_ge_nonzeros {n : Nat} (α : Monom n) :
    ∀ (b : Nat) (hb : b ≤ n),
      prefixSum α b hb + zeroCount α b hb ≥ b := by
  intro b
  induction b with
  | zero => intro _; simp [prefixSum, zeroCount]
  | succ b ih =>
    intro hb
    have hprev := ih (Nat.le_of_succ_le hb)
    simp only [prefixSum, zeroCount]
    by_cases h0 : α ⟨b, hb⟩ = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]; omega

private theorem prefixSum_gt_nonzeros_of_ge_two {n : Nat} (α : Monom n) :
    ∀ (b : Nat) (hb : b ≤ n),
      (∃ j : Fin n, j.val < b ∧ α j ≥ 2) →
      prefixSum α b hb + zeroCount α b hb ≥ b + 1 := by
  intro b
  induction b with
  | zero =>
    intro _ ⟨j, hj, _⟩
    omega
  | succ b ih =>
    intro hb ⟨j, hjb, hj2⟩
    simp only [prefixSum, zeroCount]
    by_cases hlt : j.val < b
    · have hprev := ih (Nat.le_of_succ_le hb) ⟨j, hlt, hj2⟩
      by_cases h0 : α ⟨b, hb⟩ = 0
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h0, ↓reduceIte]; omega
    · have hjEq : j = ⟨b, hb⟩ := by apply Fin.ext; change j.val = b; omega
      subst hjEq
      have hprev := prefixSum_ge_nonzeros α b (Nat.le_of_succ_le hb)
      have hne : α ⟨b, hb⟩ ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      omega

private theorem prefixSum_eq_nonzeros_of_le_one {n : Nat} (α : Monom n)
    (hle : ∀ j : Fin n, α j ≤ 1) :
    ∀ (b : Nat) (hb : b ≤ n),
      prefixSum α b hb + zeroCount α b hb = b := by
  intro b
  induction b with
  | zero => intro _; simp [prefixSum, zeroCount]
  | succ b ih =>
    intro hb
    have hprev := ih (Nat.le_of_succ_le hb)
    have h1 := hle ⟨b, hb⟩
    simp only [prefixSum, zeroCount]
    by_cases h0 : α ⟨b, hb⟩ = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]; omega

private theorem part1_generic_chern_exists
    (K : Type _) [Field K] (n k : Nat) (α : Monom n)
    (hk : k ≤ n) (hdeg : monomDeg α = k) :
    ∃ Φ : ChernMap K α k, IsGenericChern Φ := by
  let Φ : ChernMap K α k := fun j r s =>
    if α j = 0 then
      if s.val = zeroCount α j.val (Nat.le_of_lt j.isLt) then 1 else 0
    else
      if r.val = 0 ∧ s.val = n - k then 1 else 0
  refine ⟨Φ, ?_, ?_⟩
  · intro ⟨j₂, hj₂⟩ η hη s
    have hsum : monomDeg α + zeroCount α n (Nat.le_refl n) ≥ n + 1 := by
      rw [← prefixSum_eq_monomDeg]
      exact prefixSum_gt_nonzeros_of_ge_two α n (Nat.le_refl n) ⟨j₂, j₂.isLt, hj₂⟩
    have hzc : s.val < zeroCount α n (Nat.le_refl n) := by
      have hs := s.isLt
      omega
    obtain ⟨j, _, hj0, hjs⟩ := zeroCount_surj α n (Nat.le_refl n) s.val hzc
    have hvan := hη j hj0
    have heval : finSum (fun t => η t * Φ j ⟨0, Nat.zero_lt_succ _⟩ t) = η s := by
      rw [finSum_single_field s]
      · simp [Φ, hj0, hjs, mul_one]
      · intro t ht
        have hne : t.val ≠ zeroCount α j.val (Nat.le_of_lt j.isLt) := by
          rw [hjs]
          intro heq
          exact ht (Fin.ext heq)
        simp [Φ, hj0, hne, mul_zero]
    rw [heval] at hvan
    exact hvan
  · intro hle
    have hsum : monomDeg α + zeroCount α n (Nat.le_refl n) = n := by
      rw [← prefixSum_eq_monomDeg]
      exact prefixSum_eq_nonzeros_of_le_one α hle n (Nat.le_refl n)
    have hzcEq : zeroCount α n (Nat.le_refl n) = n - k := by omega
    let sLast : Fin (n - k + 1) := ⟨n - k, Nat.lt_succ_self (n - k)⟩
    let η₀ : Fin (n - k + 1) → K := fun s => if s.val = n - k then 1 else 0
    refine ⟨η₀, ⟨sLast, by simp [η₀, sLast, field_one_ne_zero]⟩, ?_, ?_, ?_⟩
    · intro j hj0
      have hlt : zeroCount α j.val (Nat.le_of_lt j.isLt) < n - k := by
        rw [← hzcEq]
        exact zeroCount_lt_of_zero α j.isLt (Nat.le_refl n) hj0
      apply finSum_eq_zero_field
      intro s
      by_cases hs : s.val = n - k
      · have hne : s.val ≠ zeroCount α j.val (Nat.le_of_lt j.isLt) := by omega
        simp [Φ, hj0, hne, mul_zero]
      · simp [η₀, hs, zero_mul]
    · intro η hη
      refine ⟨η sLast, fun s => ?_⟩
      by_cases hs : s.val = n - k
      · have hsEq : s = sLast := Fin.ext hs
        subst hsEq
        simp [η₀, sLast, mul_one]
      · have hlt : s.val < zeroCount α n (Nat.le_refl n) := by
          have := s.isLt
          omega
        obtain ⟨j, _, hj0, hjs⟩ := zeroCount_surj α n (Nat.le_refl n) s.val hlt
        have hvan := hη j hj0
        have heval : finSum (fun t => η t * Φ j ⟨0, Nat.zero_lt_succ _⟩ t) = η s := by
          rw [finSum_single_field s]
          · simp [Φ, hj0, hjs, mul_one]
          · intro t ht
            have hne : t.val ≠ zeroCount α j.val (Nat.le_of_lt j.isLt) := by
              rw [hjs]
              intro heq
              exact ht (Fin.ext heq)
            simp [Φ, hj0, hne, mul_zero]
        rw [heval] at hvan
        simp [η₀, hs, mul_zero, hvan]
    · intro j hj1
      left
      have hjne : α j ≠ 0 := by omega
      have heval : finSum (fun s => η₀ s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) = 1 := by
        rw [finSum_single_field sLast]
        · simp [Φ, η₀, sLast, hjne, mul_one]
        · intro s hs
          have hne : s.val ≠ n - k := fun h => hs (Fin.ext h)
          simp [η₀, hne, zero_mul]
      rw [heval]
      exact field_one_ne_zero

/-! ### Section 3: Part 2 — Exact geometric Chern Schubert intersection numbers -/

private theorem evalCovector_zero_of_alpha_zero {K : Type _} [Field K]
    {n k : Nat} {α : Monom n} (Φ : ChernMap K α k)
    (η : Fin (n - k + 1) → K) (j : Fin n) (hj0 : α j = 0)
    (v : NZVec K (α j)) (hev : evalCovector Φ η j v.val = 0) :
    finSum (fun s => η s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) = 0 := by
  obtain ⟨r, hr⟩ := v.property
  have hr0 : r = ⟨0, Nat.zero_lt_succ _⟩ := by
    apply Fin.ext
    have := r.isLt
    omega
  subst hr0
  have hsum : evalCovector Φ η j v.val =
      v.val ⟨0, Nat.zero_lt_succ _⟩ * finSum (fun s => η s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) := by
    unfold evalCovector
    rw [finSum_single_field ⟨0, Nat.zero_lt_succ _⟩]
    intro i hi
    exfalso
    apply hi
    apply Fin.ext
    have := i.isLt
    omega
  rw [hsum] at hev
  exact field_eq_zero_of_mul_eq_zero_left hr hev

private theorem evalCovector_smul_eta {K : Type _} [Field K]
    {n k : Nat} {α : Monom n} (Φ : ChernMap K α k)
    (η₀ : Fin (n - k + 1) → K) (c : K) (j : Fin n) (v : Fin (α j + 1) → K) :
    evalCovector Φ (fun s => c * η₀ s) j v = c * evalCovector Φ η₀ j v := by
  unfold evalCovector
  rw [← finSum_mul_left_field]
  apply finSum_congr
  intro r
  have hinner : finSum (fun s => (c * η₀ s) * Φ j r s) =
      c * finSum (fun s => η₀ s * Φ j r s) := by
    rw [← finSum_mul_left_field]
    apply finSum_congr
    intro s
    exact mul_assoc c (η₀ s) (Φ j r s)
  rw [hinner]
  calc
    v r * (c * finSum (fun s => η₀ s * Φ j r s))
      = (v r * c) * finSum (fun s => η₀ s * Φ j r s) := (mul_assoc _ _ _).symm
    _ = (c * v r) * finSum (fun s => η₀ s * Φ j r s) := by rw [mul_comm (v r) c]
    _ = c * (v r * finSum (fun s => η₀ s * Φ j r s)) := mul_assoc _ _ _

private theorem nzVec_zero_equiv {K : Type _} [Field K] {d : Nat} (hd : d = 0)
    (u v : NZVec K d) : ProjEquiv u v := by
  obtain ⟨ru, hru⟩ := u.property
  obtain ⟨rv, hrv⟩ := v.property
  have hru0 : ru = ⟨0, Nat.zero_lt_succ _⟩ := by apply Fin.ext; change ru.val = 0; have := ru.isLt; omega
  have hrv0 : rv = ⟨0, Nat.zero_lt_succ _⟩ := by apply Fin.ext; change rv.val = 0; have := rv.isLt; omega
  subst hru0; subst hrv0
  refine ⟨u.val ⟨0, Nat.zero_lt_succ _⟩ * (v.val ⟨0, Nat.zero_lt_succ _⟩)⁻¹,
    field_mul_ne_zero hru (field_inv_ne_zero hrv), fun r => ?_⟩
  have hr0 : r = ⟨0, Nat.zero_lt_succ _⟩ := by apply Fin.ext; change r.val = 0; have := r.isLt; omega
  subst hr0
  calc
    u.val ⟨0, Nat.zero_lt_succ _⟩
      = u.val ⟨0, Nat.zero_lt_succ _⟩ * 1 := (mul_one _).symm
    _ = u.val ⟨0, Nat.zero_lt_succ _⟩ * ((v.val ⟨0, Nat.zero_lt_succ _⟩)⁻¹ * v.val ⟨0, Nat.zero_lt_succ _⟩) := by
        rw [field_inv_mul_cancel hrv]
    _ = (u.val ⟨0, Nat.zero_lt_succ _⟩ * (v.val ⟨0, Nat.zero_lt_succ _⟩)⁻¹) * v.val ⟨0, Nat.zero_lt_succ _⟩ :=
        (mul_assoc _ _ _).symm

private theorem line_in_plane_unique {K : Type _} [Field K] {d : Nat} (hd : d = 1)
    {c₀ c₁ : K} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (u : NZVec K d)
    (hu : u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀ + u.val ⟨1, by omega⟩ * c₁ = 0) :
    ∃ t : K, t ≠ 0 ∧
      u.val ⟨0, Nat.zero_lt_succ _⟩ = t * (-c₁) ∧
      u.val ⟨1, by omega⟩ = t * c₀ := by
  obtain ⟨ru, hru⟩ := u.property
  have hru_cases : u.val ⟨0, Nat.zero_lt_succ _⟩ ≠ 0 ∨ u.val ⟨1, by omega⟩ ≠ 0 := by
    by_cases h0 : ru.val = 0
    · left
      have : ru = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
      rwa [← this]
    · right
      have : ru = ⟨1, by omega⟩ := by apply Fin.ext; change ru.val = 1; have := ru.isLt; omega
      rwa [← this]
  cases hc with
  | inl hc0 =>
    have hu1 : u.val ⟨1, by omega⟩ ≠ 0 := by
      intro h1
      rw [h1, zero_mul, add_zero] at hu
      have h0 : u.val ⟨0, Nat.zero_lt_succ _⟩ = 0 :=
        field_eq_zero_of_mul_eq_zero_right hc0 hu
      cases hru_cases with
      | inl h => exact h h0
      | inr h => exact h h1
    refine ⟨u.val ⟨1, by omega⟩ * c₀⁻¹, field_mul_ne_zero hu1 (field_inv_ne_zero hc0), ?_, ?_⟩
    · have heq : u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀ = -(u.val ⟨1, by omega⟩ * c₁) := by
        calc
          u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀
            = (u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀ + u.val ⟨1, by omega⟩ * c₁) +
                (-(u.val ⟨1, by omega⟩ * c₁)) := by
                rw [add_assoc, add_neg_cancel, add_zero]
          _ = 0 + (-(u.val ⟨1, by omega⟩ * c₁)) := by rw [hu]
          _ = -(u.val ⟨1, by omega⟩ * c₁) := zero_add _
      have hneg : -(u.val ⟨1, by omega⟩ * c₁) = u.val ⟨1, by omega⟩ * (-c₁) := by
        calc
          -(u.val ⟨1, by omega⟩ * c₁)
            = -(u.val ⟨1, by omega⟩ * c₁) + 0 := (add_zero _).symm
          _ = -(u.val ⟨1, by omega⟩ * c₁) + (u.val ⟨1, by omega⟩ * (c₁ + (-c₁))) := by
              rw [add_neg_cancel, mul_zero]
          _ = -(u.val ⟨1, by omega⟩ * c₁) + (u.val ⟨1, by omega⟩ * c₁ + u.val ⟨1, by omega⟩ * (-c₁)) := by
              rw [left_distrib]
          _ = (-(u.val ⟨1, by omega⟩ * c₁) + u.val ⟨1, by omega⟩ * c₁) + u.val ⟨1, by omega⟩ * (-c₁) :=
              (add_assoc _ _ _).symm
          _ = 0 + u.val ⟨1, by omega⟩ * (-c₁) := by rw [add_comm (-(u.val ⟨1, by omega⟩ * c₁)), add_neg_cancel]
          _ = u.val ⟨1, by omega⟩ * (-c₁) := zero_add _
      calc
        u.val ⟨0, Nat.zero_lt_succ _⟩
          = u.val ⟨0, Nat.zero_lt_succ _⟩ * 1 := (mul_one _).symm
        _ = u.val ⟨0, Nat.zero_lt_succ _⟩ * (c₀ * c₀⁻¹) := by rw [Field.mul_inv_cancel c₀ hc0]
        _ = (u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀) * c₀⁻¹ := (mul_assoc _ _ _).symm
        _ = (u.val ⟨1, by omega⟩ * (-c₁)) * c₀⁻¹ := by rw [heq, hneg]
        _ = u.val ⟨1, by omega⟩ * ((-c₁) * c₀⁻¹) := mul_assoc _ _ _
        _ = u.val ⟨1, by omega⟩ * (c₀⁻¹ * (-c₁)) := by rw [mul_comm (-c₁) c₀⁻¹]
        _ = (u.val ⟨1, by omega⟩ * c₀⁻¹) * (-c₁) := (mul_assoc _ _ _).symm
    · calc
        u.val ⟨1, by omega⟩
          = u.val ⟨1, by omega⟩ * 1 := (mul_one _).symm
        _ = u.val ⟨1, by omega⟩ * (c₀⁻¹ * c₀) := by rw [field_inv_mul_cancel hc0]
        _ = (u.val ⟨1, by omega⟩ * c₀⁻¹) * c₀ := (mul_assoc _ _ _).symm
  | inr hc1 =>
    have hu0 : u.val ⟨0, Nat.zero_lt_succ _⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hu
      have h1 : u.val ⟨1, by omega⟩ = 0 :=
        field_eq_zero_of_mul_eq_zero_right hc1 hu
      cases hru_cases with
      | inl h => exact h h0
      | inr h => exact h h1
    refine ⟨-(u.val ⟨0, Nat.zero_lt_succ _⟩ * c₁⁻¹),
      field_neg_ne_zero (field_mul_ne_zero hu0 (field_inv_ne_zero hc1)), ?_, ?_⟩
    · have hnegmul : ∀ x y : K, (-x) * (-y) = x * y := by
        intro x y
        have h1 : x * (-y) + x * y = 0 := by
          rw [← left_distrib, add_comm (-y) y, add_neg_cancel, mul_zero]
        have h2 : (-x) * (-y) + x * (-y) = 0 := by
          rw [← right_distrib, add_comm (-x) x, add_neg_cancel, zero_mul]
        calc
          (-x) * (-y) = (-x) * (-y) + 0 := (add_zero _).symm
          _ = (-x) * (-y) + (x * (-y) + x * y) := by rw [← h1]
          _ = ((-x) * (-y) + x * (-y)) + x * y := (add_assoc _ _ _).symm
          _ = 0 + x * y := by rw [h2]
          _ = x * y := zero_add _
      rw [hnegmul]
      calc
        u.val ⟨0, Nat.zero_lt_succ _⟩
          = u.val ⟨0, Nat.zero_lt_succ _⟩ * 1 := (mul_one _).symm
        _ = u.val ⟨0, Nat.zero_lt_succ _⟩ * (c₁⁻¹ * c₁) := by rw [field_inv_mul_cancel hc1]
        _ = (u.val ⟨0, Nat.zero_lt_succ _⟩ * c₁⁻¹) * c₁ := (mul_assoc _ _ _).symm
    · have heq : u.val ⟨1, by omega⟩ * c₁ = -(u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀) := by
        calc
          u.val ⟨1, by omega⟩ * c₁
            = (u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀ + u.val ⟨1, by omega⟩ * c₁) +
                (-(u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀)) := by
                rw [add_comm (u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀), add_assoc, add_neg_cancel, add_zero]
          _ = 0 + (-(u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀)) := by rw [hu]
          _ = -(u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀) := zero_add _
      have hneg_l : ∀ x y : K, (-x) * y = -(x * y) := by
        intro x y
        have h1 : (-x) * y + x * y = 0 := by
          rw [← right_distrib, add_comm (-x) x, add_neg_cancel, zero_mul]
        calc
          (-x) * y = (-x) * y + 0 := (add_zero _).symm
          _ = (-x) * y + (x * y + (-(x * y))) := by rw [add_neg_cancel]
          _ = ((-x) * y + x * y) + (-(x * y)) := (add_assoc _ _ _).symm
          _ = 0 + (-(x * y)) := by rw [h1]
          _ = -(x * y) := zero_add _
      calc
        u.val ⟨1, by omega⟩
          = u.val ⟨1, by omega⟩ * 1 := (mul_one _).symm
        _ = u.val ⟨1, by omega⟩ * (c₁ * c₁⁻¹) := by rw [Field.mul_inv_cancel c₁ hc1]
        _ = (u.val ⟨1, by omega⟩ * c₁) * c₁⁻¹ := (mul_assoc _ _ _).symm
        _ = (-(u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀)) * c₁⁻¹ := by rw [heq]
        _ = -((u.val ⟨0, Nat.zero_lt_succ _⟩ * c₀) * c₁⁻¹) := hneg_l _ _
        _ = -(u.val ⟨0, Nat.zero_lt_succ _⟩ * (c₀ * c₁⁻¹)) := by rw [mul_assoc]
        _ = -(u.val ⟨0, Nat.zero_lt_succ _⟩ * (c₁⁻¹ * c₀)) := by rw [mul_comm c₀ c₁⁻¹]
        _ = -((u.val ⟨0, Nat.zero_lt_succ _⟩ * c₁⁻¹) * c₀) := by rw [mul_assoc]
        _ = (-(u.val ⟨0, Nat.zero_lt_succ _⟩ * c₁⁻¹)) * c₀ := (hneg_l _ _).symm

private theorem evalCovector_fin2 {K : Type _} [Field K]
    {n k : Nat} {α : Monom n} (Φ : ChernMap K α k)
    (η : Fin (n - k + 1) → K) (j : Fin n) (hj1 : α j = 1)
    (v : Fin (α j + 1) → K) :
    evalCovector Φ η j v =
      v ⟨0, Nat.zero_lt_succ _⟩ * finSum (fun s => η s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) +
      v ⟨1, by omega⟩ * finSum (fun s => η s * Φ j ⟨1, by omega⟩ s) := by
  unfold evalCovector
  have h : ∀ (d : Nat) (hd : d = 1) (f : Fin (d + 1) → K),
      finSum f = f ⟨0, Nat.zero_lt_succ _⟩ + f ⟨1, by omega⟩ := by
    intro d hd f
    subst hd
    exact finSum_fin2_field f
  exact h (α j) hj1 _

private theorem part2_chern_intersection_numbers
    (K : Type _) [Field K] (n k : Nat) (α : Monom n) (Φ : ChernMap K α k)
    (_hk : k ≤ n) (_hdeg : monomDeg α = k) (hgen : IsGenericChern Φ) :
    ((∀ j : Fin n, α j ≤ 1) ↔
      ∃ L : ProductCycle K n α, InChernSchubert Φ L ∧
        ∀ L', InChernSchubert Φ L' → L' = L) ∧
    ((∃ j : Fin n, α j ≥ 2) ↔
      ∀ L : ProductCycle K n α, ¬ InChernSchubert Φ L) := by
  have hEmpty : (∃ j : Fin n, α j ≥ 2) → ∀ L : ProductCycle K n α, ¬ InChernSchubert Φ L := by
    intro hex L ⟨η, ⟨s₀, hs₀⟩, hL⟩
    have hη0 : ∀ j : Fin n, α j = 0 →
        finSum (fun s => η s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) = 0 := by
      intro j hj0
      obtain ⟨v, _, hev⟩ := hL j
      exact evalCovector_zero_of_alpha_zero Φ η j hj0 v hev
    exact hs₀ (hgen.1 hex η hη0 s₀)
  have hUnique : (∀ j : Fin n, α j ≤ 1) →
      ∃ L : ProductCycle K n α, InChernSchubert Φ L ∧
        ∀ L', InChernSchubert Φ L' → L' = L := by
    intro hle
    obtain ⟨η₀, ⟨s₀, hs₀⟩, hη₀_zero, hη₀_span, hη₀_trans⟩ := hgen.2 hle
    let vStar : ∀ j : Fin n, NZVec K (α j) := fun j =>
      if h0 : α j = 0 then
        ⟨fun _ => 1, ⟨⟨0, Nat.zero_lt_succ _⟩, field_one_ne_zero⟩⟩
      else
        let h1 : α j = 1 := by have := hle j; omega
        let c₀ : K := finSum (fun s => η₀ s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s)
        let c₁ : K := finSum (fun s => η₀ s * Φ j ⟨1, by omega⟩ s)
        ⟨fun r => if r.val = 0 then -c₁ else c₀, by
          cases hη₀_trans j h1 with
          | inl hc0 => exact ⟨⟨1, by omega⟩, by simpa [c₀] using hc0⟩
          | inr hc1 => exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simpa [c₁] using field_neg_ne_zero hc1⟩⟩
    let LStar : ProductCycle K n α := fun j => Quotient.mk (projSetoid K (α j)) (vStar j)
    refine ⟨LStar, ?_, ?_⟩
    · refine ⟨η₀, ⟨s₀, hs₀⟩, fun j => ⟨vStar j, rfl, ?_⟩⟩
      by_cases h0 : α j = 0
      · have hv : (vStar j).val = fun _ => 1 := by
          simp [vStar, h0]
        rw [hv]
        unfold evalCovector
        rw [finSum_single_field ⟨0, Nat.zero_lt_succ _⟩]
        · rw [one_mul, hη₀_zero j h0]
        · intro r hr
          exfalso; apply hr; apply Fin.ext; have := r.isLt; omega
      · have h1 : α j = 1 := by have := hle j; omega
        rw [evalCovector_fin2 Φ η₀ j h1]
        have hv0 : (vStar j).val ⟨0, Nat.zero_lt_succ _⟩ =
            -(finSum (fun s => η₀ s * Φ j ⟨1, by omega⟩ s)) := by
          simp [vStar, h0]
        have hv1 : (vStar j).val ⟨1, by omega⟩ =
            finSum (fun s => η₀ s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) := by
          simp [vStar, h0]
        rw [hv0, hv1]
        have hneg_l : ∀ x y : K, (-x) * y = -(x * y) := by
          intro x y
          have hsum : (-x) * y + x * y = 0 := by
            rw [← right_distrib, add_comm (-x) x, add_neg_cancel, zero_mul]
          calc
            (-x) * y = (-x) * y + 0 := (add_zero _).symm
            _ = (-x) * y + (x * y + (-(x * y))) := by rw [add_neg_cancel]
            _ = ((-x) * y + x * y) + (-(x * y)) := (add_assoc _ _ _).symm
            _ = 0 + (-(x * y)) := by rw [hsum]
            _ = -(x * y) := zero_add _
        rw [hneg_l, mul_comm (finSum (fun s => η₀ s * Φ j ⟨1, by omega⟩ s)),
          add_comm (-(_ * _)), add_neg_cancel]
    · intro L' ⟨η, ⟨s₁, hs₁⟩, hL'⟩
      have hη_zero : ∀ j : Fin n, α j = 0 →
          finSum (fun s => η s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) = 0 := by
        intro j hj0
        obtain ⟨v, _, hev⟩ := hL' j
        exact evalCovector_zero_of_alpha_zero Φ η j hj0 v hev
      obtain ⟨c, hcEq⟩ := hη₀_span η hη_zero
      have hcNe : c ≠ 0 := by
        intro hc0
        apply hs₁
        rw [hcEq s₁, hc0, zero_mul]
      funext j
      obtain ⟨v, hvEq, hev⟩ := hL' j
      rw [← hvEq]
      apply Quotient.sound
      by_cases h0 : α j = 0
      · exact nzVec_zero_equiv h0 v (vStar j)
      · have h1 : α j = 1 := by have := hle j; omega
        have hev0 : evalCovector Φ η₀ j v.val = 0 := by
          have hηFun : η = fun s => c * η₀ s := funext hcEq
          rw [hηFun, evalCovector_smul_eta] at hev
          exact field_eq_zero_of_mul_eq_zero_left hcNe hev
        rw [evalCovector_fin2 Φ η₀ j h1] at hev0
        obtain ⟨t, htNe, ht0, ht1⟩ :=
          line_in_plane_unique h1 (hη₀_trans j h1) v hev0
        refine ⟨t, htNe, fun r => ?_⟩
        by_cases hr : r.val = 0
        · have hr0 : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr
          subst hr0
          simpa [vStar, h0] using ht0
        · have hr1 : r = ⟨1, by omega⟩ := by apply Fin.ext; change r.val = 1; have := r.isLt; omega
          subst hr1
          simpa [vStar, h0] using ht1
  constructor
  · constructor
    · exact hUnique
    · intro ⟨L, hL, _⟩ j
      by_cases hj : α j ≤ 1
      · exact hj
      · exfalso
        exact hEmpty ⟨j, by omega⟩ L hL
  · constructor
    · exact hEmpty
    · intro hNo
      by_cases hle : ∀ j : Fin n, α j ≤ 1
      · obtain ⟨L, hL, _⟩ := hUnique hle
        exact False.elim (hNo L hL)
      · -- Constructive witness from decidable quantifier on `Fin n`
        have hex : ∃ j : Fin n, ¬ (α j ≤ 1) := by
          have : ∀ m (f : Fin m → Nat), (¬ ∀ j : Fin m, f j ≤ 1) → ∃ j : Fin m, ¬ (f j ≤ 1) := by
            intro m
            induction m with
            | zero =>
              intro f h
              exfalso; apply h; intro j; exact Fin.elim0 j
            | succ m ih =>
              intro f h
              by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ ≤ 1
              · have hsub : ¬ ∀ j : Fin m, f j.castSucc ≤ 1 := by
                  intro hall
                  apply h
                  intro j
                  by_cases hj : j.val < m
                  · exact hall ⟨j.val, hj⟩
                  · have : j = ⟨m, Nat.lt_succ_self m⟩ := by apply Fin.ext; change j.val = m; have := j.isLt; omega
                    subst this; exact hlast
                obtain ⟨j, hj⟩ := ih (fun i => f i.castSucc) hsub
                exact ⟨j.castSucc, hj⟩
              · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
          exact this n α hle
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, by omega⟩

/-! ### Section 4: Part 3 — Generic Segre Schubert maps & exact intersection numbers -/

/-- Offset `sum_{i < b} (alpha i + 1)` flattening `bigoplus_j K^{alpha_j + 1}` to `K^{n + k}`. -/
private def flatOffset {n : Nat} (α : Monom n) : ∀ (b : Nat), b ≤ n → Nat
  | 0, _ => 0
  | b + 1, hb => flatOffset α b (Nat.le_of_succ_le hb) + (α ⟨b, hb⟩ + 1)

private theorem flatOffset_eq {n : Nat} (α : Monom n) :
    ∀ (b : Nat) (hb : b ≤ n), flatOffset α b hb = prefixSum α b hb + b := by
  intro b
  induction b with
  | zero => intro _; simp [flatOffset, prefixSum]
  | succ b ih =>
    intro hb
    simp only [flatOffset, prefixSum]
    rw [ih (Nat.le_of_succ_le hb)]
    omega

private theorem flatOffset_mono {n : Nat} (α : Monom n) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ n) :
    flatOffset α a (Nat.le_trans hab hb) ≤ flatOffset α b hb := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have := ih h (Nat.le_of_succ_le hb)
      simp only [flatOffset]
      omega
    · have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

private theorem flatOffset_step_le {n : Nat} (α : Monom n) {i j : Nat}
    (hij : i < j) (hj : j ≤ n) :
    flatOffset α i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)) +
      (α ⟨i, Nat.lt_of_lt_of_le hij hj⟩ + 1) ≤ flatOffset α j hj := by
  have h1 : flatOffset α (i + 1) (Nat.le_trans hij hj) =
      flatOffset α i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)) +
        (α ⟨i, Nat.lt_of_lt_of_le hij hj⟩ + 1) := rfl
  rw [← h1]
  exact flatOffset_mono α hij hj

private theorem flatIdx_lt {n k : Nat} {α : Monom n} (hdeg : monomDeg α = k)
    (j : Fin n) (r : Fin (α j + 1)) :
    flatOffset α j.val (Nat.le_of_lt j.isLt) + r.val < n + k := by
  have hstep : flatOffset α (j.val + 1) j.isLt ≤ flatOffset α n (Nat.le_refl n) :=
    flatOffset_mono α j.isLt (Nat.le_refl n)
  have htot : flatOffset α n (Nat.le_refl n) = n + k := by
    rw [flatOffset_eq, prefixSum_eq_monomDeg, hdeg]; omega
  simp only [flatOffset] at hstep
  have hr := r.isLt
  have hjEta : (⟨j.val, j.isLt⟩ : Fin n) = j := rfl
  rw [hjEta] at hstep
  omega

private theorem flatIdx_inj {n : Nat} {α : Monom n}
    {j₁ j₂ : Fin n} {r₁ : Fin (α j₁ + 1)} {r₂ : Fin (α j₂ + 1)}
    (heq : flatOffset α j₁.val (Nat.le_of_lt j₁.isLt) + r₁.val =
           flatOffset α j₂.val (Nat.le_of_lt j₂.isLt) + r₂.val) :
    j₁ = j₂ ∧ r₁.val = r₂.val := by
  by_cases hlt : j₁.val < j₂.val
  · have hle := flatOffset_step_le α hlt (Nat.le_of_lt j₂.isLt)
    have hr1 := r₁.isLt
    have hj1 : (⟨j₁.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt j₂.isLt)⟩ : Fin n) = j₁ := rfl
    rw [hj1] at hle
    omega
  · by_cases hgt : j₂.val < j₁.val
    · have hle := flatOffset_step_le α hgt (Nat.le_of_lt j₁.isLt)
      have hr2 := r₂.isLt
      have hj2 : (⟨j₂.val, Nat.lt_of_lt_of_le hgt (Nat.le_of_lt j₁.isLt)⟩ : Fin n) = j₂ := rfl
      rw [hj2] at hle
      omega
    · have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hj
      exact ⟨rfl, by omega⟩

private theorem part3_segre_schubert
    (K : Type _) [Field K] (n k : Nat) (α : Monom n)
    (hn : 1 ≤ n) (hdeg : monomDeg α = k) :
    (∃ Ψ : SegreMap K α k, IsGenericSegre Ψ) ∧
    (∀ Ψ : SegreMap K α k, IsGenericSegre Ψ →
      ∃ L : ProductCycle K n α, InSegreSchubert Ψ L ∧
        ∀ L', InSegreSchubert Ψ L' → L' = L) := by
  constructor
  · -- Construct explicit generic `Psi` whose kernel is spanned by `(e_0, ..., e_0)`.
    let jZero : Fin n := ⟨0, by omega⟩
    let flat : (j : Fin n) → Fin (α j + 1) → Nat := fun j r =>
      flatOffset α j.val (Nat.le_of_lt j.isLt) + r.val
    let Ψ : SegreMap K α k := fun j r s =>
      if flat j r = s.val + 1 then 1
      else if j.val = 0 ∧ r.val = 0 ∧
        (∃ j' : Fin n, j'.val ≠ 0 ∧ flatOffset α j'.val (Nat.le_of_lt j'.isLt) = s.val + 1) then -1
      else 0
    let w : ∀ j : Fin n, NZVec K (α j) := fun j =>
      ⟨fun r => if r.val = 0 then 1 else 0,
       ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [field_one_ne_zero]⟩⟩
    have hflat_zero : flat jZero ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
      simp [flat, jZero, flatOffset]
    have happly_pair : ∀ (u : ∀ j : Fin n, Fin (α j + 1) → K)
        (j : Fin n) (r : Fin (α j + 1)) (hpos : flat j r ≥ 1),
        let s : Fin (n + k - 1) := ⟨flat j r - 1, by
          have hlt := flatIdx_lt hdeg j r; dsimp [flat] at hpos ⊢; omega⟩
        applySegre Ψ u s =
          if r.val = 0 then u j r + (-u jZero ⟨0, Nat.zero_lt_succ _⟩) else u j r := by
      intro u j r hpos s
      have hsVal : s.val + 1 = flat j r := by simp [s]; omega
      have hne0 : ¬ (j.val = 0 ∧ r.val = 0) := by
        intro ⟨hj0, hr0⟩
        have : flat j r = 0 := by
          have hjEq : j = jZero := Fin.ext hj0
          subst hjEq
          simp [flat, jZero, flatOffset, hr0]
        omega
      by_cases hr0 : r.val = 0
      · have hjne : j.val ≠ 0 := fun h => hne0 ⟨h, hr0⟩
        have hex : ∃ j' : Fin n, j'.val ≠ 0 ∧
            flatOffset α j'.val (Nat.le_of_lt j'.isLt) = s.val + 1 :=
          ⟨j, hjne, by simpa [flat, hr0] using hsVal.symm⟩
        have hinner_other : ∀ j' : Fin n, j' ≠ j → j' ≠ jZero →
            finSum (fun r' : Fin (α j' + 1) => u j' r' * Ψ j' r' s) = 0 := by
          intro j' hj'1 hj'2
          apply finSum_eq_zero_field
          intro r'
          have hne_flat : flat j' r' ≠ s.val + 1 := by
            rw [hsVal]
            intro heq
            exact hj'1 (flatIdx_inj heq).1
          have hj'ne0 : j'.val ≠ 0 := fun h => hj'2 (Fin.ext h)
          simp [Ψ, hne_flat, hj'ne0, mul_zero]
        have hinner_j : finSum (fun r' : Fin (α j + 1) => u j r' * Ψ j r' s) = u j r := by
          rw [finSum_single_field r]
          · simp [Ψ, hsVal, mul_one]
          · intro r' hr'
            have hne_flat : flat j r' ≠ s.val + 1 := by
              rw [hsVal]
              intro heq
              exact hr' (Fin.ext (flatIdx_inj heq).2)
            simp [Ψ, hne_flat, hjne, mul_zero]
        have hinner_0 : finSum (fun r' : Fin (α jZero + 1) => u jZero r' * Ψ jZero r' s) =
            -u jZero ⟨0, Nat.zero_lt_succ _⟩ := by
          rw [finSum_single_field ⟨0, Nat.zero_lt_succ _⟩]
          · have hne_flat : flat jZero ⟨0, Nat.zero_lt_succ _⟩ ≠ s.val + 1 := by
              rw [hflat_zero]; omega
            have hneg_r : ∀ x : K, x * (-1 : K) = -x := by
              intro x
              have hsum : x * (-1 : K) + x = 0 := by
                calc
                  x * (-1 : K) + x = x * (-1 : K) + x * 1 := by rw [mul_one]
                  _ = x * ((-1 : K) + 1) := (left_distrib _ _ _).symm
                  _ = x * 0 := by rw [add_comm (-1 : K), add_neg_cancel]
                  _ = 0 := mul_zero _
              calc
                x * (-1 : K) = x * (-1 : K) + 0 := (add_zero _).symm
                _ = x * (-1 : K) + (x + (-x)) := by rw [add_neg_cancel]
                _ = (x * (-1 : K) + x) + (-x) := (add_assoc _ _ _).symm
                _ = 0 + (-x) := by rw [hsum]
                _ = -x := zero_add _
            simp only [Ψ, hne_flat, jZero, ↓reduceIte, true_and, hex]
            exact hneg_r _
          · intro r' hr'
            have hr'ne0 : r'.val ≠ 0 := fun h => hr' (Fin.ext h)
            have hne_flat : flat jZero r' ≠ s.val + 1 := by
              rw [hsVal]
              intro heq
              have := (flatIdx_inj heq).1
              exact hjne (congrArg Fin.val this.symm)
            have hΨ0 : Ψ jZero r' s = 0 := by
              dsimp only [Ψ]
              rw [if_neg hne_flat, if_neg (fun h => hr'ne0 h.2.1)]
            rw [hΨ0, mul_zero]
        -- Sum over `j' : Fin n` has only `jZero` and `j` nonzero (and `j ≠ jZero`).
        have hsum_two : ∀ (m : Nat) (a b : Fin m) (hab : a ≠ b) (g : Fin m → K),
            (∀ i, i ≠ a → i ≠ b → g i = 0) → finSum g = g a + g b := by
          intro m
          induction m with
          | zero => intro a; exact Fin.elim0 a
          | succ m ih =>
            intro a b hab g hg
            simp only [finSum]
            by_cases ha : a.val < m
            · by_cases hb : b.val < m
              · have hlast : g ⟨m, Nat.lt_succ_self m⟩ = 0 := by
                  apply hg
                  · intro h; have : m = a.val := congrArg Fin.val h; omega
                  · intro h; have : m = b.val := congrArg Fin.val h; omega
                rw [hlast, add_zero]
                exact ih ⟨a.val, ha⟩ ⟨b.val, hb⟩
                  (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
                  (fun i => g i.castSucc)
                  (fun i hia hib => hg i.castSucc
                    (fun h => hia (Fin.ext (congrArg Fin.val h : i.val = a.val)))
                    (fun h => hib (Fin.ext (congrArg Fin.val h : i.val = b.val))))
              · have hbEq : b = ⟨m, Nat.lt_succ_self m⟩ := by
                  apply Fin.ext; change b.val = m; have := b.isLt; omega
                subst hbEq
                rw [finSum_single_field ⟨a.val, ha⟩]
                · rfl
                · intro i hi
                  apply hg i.castSucc
                  · intro h; exact hi (Fin.ext (congrArg Fin.val h : i.val = a.val))
                  · intro h; have : i.val = m := congrArg Fin.val h; have := i.isLt; omega
            · have haEq : a = ⟨m, Nat.lt_succ_self m⟩ := by
                apply Fin.ext; change a.val = m; have := a.isLt; omega
              subst haEq
              have hb : b.val < m := by
                have hblt := b.isLt
                by_cases hbm : b.val < m
                · exact hbm
                · exfalso; apply hab; apply Fin.ext; change m = b.val; omega
              rw [finSum_single_field ⟨b.val, hb⟩]
              · exact add_comm _ _
              · intro i hi
                apply hg i.castSucc
                · intro h; have : i.val = m := congrArg Fin.val h; have := i.isLt; omega
                · intro h; exact hi (Fin.ext (congrArg Fin.val h : i.val = b.val))
        unfold applySegre
        rw [hsum_two n j jZero (fun h => hjne (congrArg Fin.val h)) _ hinner_other,
          hinner_j, hinner_0]
        simp [hr0]
      · -- `r.val ≠ 0`, so no `j'` has `flatOffset α j' = s.val + 1`.
        have hnoex : ¬ ∃ j' : Fin n, j'.val ≠ 0 ∧
            flatOffset α j'.val (Nat.le_of_lt j'.isLt) = s.val + 1 := by
          intro ⟨j', _, hj'eq⟩
          have heq : flat j' ⟨0, Nat.zero_lt_succ _⟩ = flat j r := by
            simp only [flat, Nat.add_zero]
            rw [hj'eq, hsVal]
          have := (flatIdx_inj heq).2
          exact hr0 this.symm
        unfold applySegre
        rw [finSum_single_field j]
        · rw [finSum_single_field r]
          · simp [Ψ, hsVal, hr0, mul_one]
          · intro r' hr'
            have hne_flat : flat j r' ≠ s.val + 1 := by
              rw [hsVal]
              intro heq
              exact hr' (Fin.ext (flatIdx_inj heq).2)
            simp [Ψ, hne_flat, hnoex, mul_zero]
        · intro j' hj'
          apply finSum_eq_zero_field
          intro r'
          have hne_flat : flat j' r' ≠ s.val + 1 := by
            rw [hsVal]
            intro heq
            exact hj' (flatIdx_inj heq).1
          simp [Ψ, hne_flat, hnoex, mul_zero]
    refine ⟨Ψ, w, ?_, ?_⟩
    · -- `applySegre Ψ w s = 0` for every `s`.
      intro s
      -- Find `(j, r)` with `flat j r = s.val + 1`.
      have hsurj : ∀ (b : Nat) (hb : b ≤ n) (t : Nat), t < flatOffset α b hb →
          ∃ (j : Fin n) (r : Fin (α j + 1)), j.val < b ∧ flat j r = t := by
        intro b
        induction b with
        | zero => intro _ t ht; simp [flatOffset] at ht
        | succ b ih =>
          intro hb t ht
          simp only [flatOffset] at ht
          by_cases hlt : t < flatOffset α b (Nat.le_of_succ_le hb)
          · obtain ⟨j, r, hjb, hfr⟩ := ih (Nat.le_of_succ_le hb) t hlt
            exact ⟨j, r, Nat.lt_succ_of_lt hjb, hfr⟩
          · exact ⟨⟨b, hb⟩, ⟨t - flatOffset α b (Nat.le_of_succ_le hb), by omega⟩,
              Nat.lt_succ_self b, by simp [flat]; omega⟩
      have ht : s.val + 1 < flatOffset α n (Nat.le_refl n) := by
        rw [flatOffset_eq, prefixSum_eq_monomDeg, hdeg]
        have := s.isLt
        omega
      obtain ⟨j, r, _, hfr⟩ := hsurj n (Nat.le_refl n) (s.val + 1) ht
      have hsEq : s = ⟨flat j r - 1, by have hlt := flatIdx_lt hdeg j r; dsimp [flat] at hfr ⊢; omega⟩ := by
        apply Fin.ext; change s.val = flat j r - 1; omega
      rw [hsEq, happly_pair (fun j => (w j).val) j r (by omega)]
      by_cases hr0 : r.val = 0
      · simp [w, hr0, add_neg_cancel]
      · simp [w, hr0]
    · -- Any `u` in `ker Ψ` is a scalar multiple of `w`.
      intro u hu
      refine ⟨u jZero ⟨0, Nat.zero_lt_succ _⟩, fun j r => ?_⟩
      by_cases h0 : j.val = 0 ∧ r.val = 0
      · have hjEq : j = jZero := Fin.ext h0.1
        subst hjEq
        have hrEq : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0.2
        subst hrEq
        simp [w, mul_one]
      · have hpos : flat j r ≥ 1 := by
          by_cases h : flat j r ≥ 1
          · exact h
          · exfalso
            have h0f : flat j r = 0 := by omega
            have heq : flat j r = flat jZero ⟨0, Nat.zero_lt_succ _⟩ := by
              rw [h0f, hflat_zero]
            have ⟨hj, hr⟩ := flatIdx_inj heq
            exact h0 ⟨congrArg Fin.val hj, hr⟩
        have hev := happly_pair u j r hpos
        have hzero := hu ⟨flat j r - 1, by have hlt := flatIdx_lt hdeg j r; dsimp [flat] at hpos ⊢; omega⟩
        rw [hev] at hzero
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceIte] at hzero ⊢
          simp only [w, hr0, ↓reduceIte, mul_one]
          calc
            u j r = u j r + 0 := (add_zero _).symm
            _ = u j r + ((-u jZero ⟨0, Nat.zero_lt_succ _⟩) + u jZero ⟨0, Nat.zero_lt_succ _⟩) := by
                rw [add_comm (-u jZero _), add_neg_cancel]
            _ = (u j r + (-u jZero ⟨0, Nat.zero_lt_succ _⟩)) + u jZero ⟨0, Nat.zero_lt_succ _⟩ :=
                (add_assoc _ _ _).symm
            _ = 0 + u jZero ⟨0, Nat.zero_lt_succ _⟩ := by rw [hzero]
            _ = u jZero ⟨0, Nat.zero_lt_succ _⟩ := zero_add _
        · simp only [hr0, ↓reduceIte] at hzero ⊢
          simp [w, hr0, mul_zero, hzero]
  · -- Exact intersection number = 1 for every generic `Psi`.
    intro Ψ ⟨w, hwKer, hwSpan⟩
    let LStar : ProductCycle K n α := fun j => Quotient.mk (projSetoid K (α j)) (w j)
    refine ⟨LStar, ?_, ?_⟩
    · refine ⟨fun _ => 1, w, ⟨⟨0, by omega⟩, field_one_ne_zero⟩, fun _ => rfl, fun s => ?_⟩
      simpa [one_mul] using hwKer s
    · intro L' ⟨c, v, ⟨j₀, hj₀⟩, hvEq, hvKer⟩
      obtain ⟨lam, hlam⟩ := hwSpan (fun j r => c j * (v j).val r) hvKer
      obtain ⟨r₀, hr₀⟩ := (v j₀).property
      have hlamNe : lam ≠ 0 := by
        intro hlam0
        have heq := hlam j₀ r₀
        rw [hlam0, zero_mul] at heq
        exact field_mul_ne_zero hj₀ hr₀ heq
      funext j
      rw [← hvEq j]
      apply Quotient.sound
      obtain ⟨r₁, hr₁⟩ := (w j).property
      have hcjNe : c j ≠ 0 := by
        intro hcj0
        have heq := hlam j r₁
        rw [hcj0, zero_mul] at heq
        exact field_mul_ne_zero hlamNe hr₁ heq.symm
      refine ⟨(c j)⁻¹ * lam, field_mul_ne_zero (field_inv_ne_zero hcjNe) hlamNe, fun r => ?_⟩
      calc
        (v j).val r = 1 * (v j).val r := (one_mul _).symm
        _ = ((c j)⁻¹ * c j) * (v j).val r := by rw [field_inv_mul_cancel hcjNe]
        _ = (c j)⁻¹ * (c j * (v j).val r) := mul_assoc _ _ _
        _ = (c j)⁻¹ * (lam * (w j).val r) := by rw [hlam j r]
        _ = ((c j)⁻¹ * lam) * (w j).val r := (mul_assoc _ _ _).symm

/-! ### Section 5: Part 4 — Chern-Segre inversion identity -/

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, _ + 1, h => by
    simp only [binom]
    rw [binom_eq_zero_of_lt (by omega), binom_eq_zero_of_lt (by omega)]

private def suppCount : ∀ {n : Nat}, Monom n → Nat
  | 0, _ => 0
  | _ + 1, α =>
    suppCount (fun i => α i.castSucc) + if α ⟨_, Nat.lt_succ_self _⟩ ≥ 1 then 1 else 0

private theorem suppCount_le_monomDeg : ∀ {n : Nat} (α : Monom n), suppCount α ≤ monomDeg α
  | 0, _ => Nat.le_refl 0
  | _ + 1, α => by
    have ih := suppCount_le_monomDeg (fun i => α i.castSucc)
    change suppCount (fun i => α i.castSucc) + (if α ⟨_, Nat.lt_succ_self _⟩ ≥ 1 then 1 else 0) ≤
      monomDeg (fun i => α i.castSucc) + α ⟨_, Nat.lt_succ_self _⟩
    by_cases h : α ⟨_, Nat.lt_succ_self _⟩ ≥ 1
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

private theorem suppCount_pos_of_deg_pos :
    ∀ {n : Nat} (α : Monom n), 1 ≤ monomDeg α → 1 ≤ suppCount α
  | 0, _, h => by simp [monomDeg, finSum] at h
  | _ + 1, α, h => by
    have h' : 1 ≤ monomDeg (fun i => α i.castSucc) + α ⟨_, Nat.lt_succ_self _⟩ := h
    simp only [suppCount]
    by_cases hlast : α ⟨_, Nat.lt_succ_self _⟩ ≥ 1
    · rw [if_pos hlast]; omega
    · rw [if_neg hlast, Nat.add_zero]
      exact suppCount_pos_of_deg_pos (fun i => α i.castSucc) (by omega)

private theorem elemSym_snoc {n k a : Nat} (β : Monom n) :
    elemSym (n + 1) k (snoc β a) =
      if a ≤ 1 ∧ a ≤ k then elemSym n (k - a) β else 0 := by
  simp only [elemSym, monomDeg_snoc]
  by_cases ha : a ≤ 1 ∧ a ≤ k
  · rw [if_pos ha]
    have hiff : (monomDeg β + a = k ∧ ∀ j : Fin (n + 1), snoc β a j ≤ 1) ↔
        (monomDeg β = k - a ∧ ∀ j : Fin n, β j ≤ 1) := by
      constructor
      · intro ⟨hd, hle⟩
        refine ⟨by omega, fun j => ?_⟩
        simpa [snoc_castSucc] using hle j.castSucc
      · intro ⟨hd, hle⟩
        refine ⟨by omega, fun j => ?_⟩
        by_cases hj : j.val < n
        · simp [snoc, hj]; exact hle ⟨j.val, hj⟩
        · simp [snoc, hj]; exact ha.1
    by_cases h : monomDeg β = k - a ∧ ∀ j : Fin n, β j ≤ 1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · rw [if_neg ha]
    apply if_neg
    intro ⟨hd, hle⟩
    apply ha
    have hlast : a ≤ 1 := by simpa [snoc_last] using hle ⟨n, Nat.lt_succ_self n⟩
    exact ⟨hlast, by omega⟩

private theorem completeSym_snoc {n k a : Nat} (γ : Monom n) :
    completeSym (n + 1) k (snoc γ a) =
      if a ≤ k then completeSym n (k - a) γ else 0 := by
  simp only [completeSym, monomDeg_snoc]
  by_cases ha : a ≤ k
  · rw [if_pos ha]
    by_cases h : monomDeg γ = k - a
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · rw [if_neg ha]
    apply if_neg
    omega

private theorem seriesMul_congr : ∀ {n : Nat} {f₁ f₂ g₁ g₂ : Series n},
    (∀ α, f₁ α = f₂ α) → (∀ α, g₁ α = g₂ α) → ∀ α, seriesMul f₁ g₁ α = seriesMul f₂ g₂ α
  | 0, _, _, _, _, hf, hg, α => by simp only [seriesMul, hf α, hg α]
  | _ + 1, _, _, _, _, hf, hg, α => by
    simp only [seriesMul]
    apply finSum_congr
    intro a
    exact seriesMul_congr (fun β => hf (snoc β a.val)) (fun γ => hg (snoc γ _)) _

private theorem seriesMul_zero_left : ∀ {n : Nat} (g : Series n) (α : Monom n),
    seriesMul seriesZero g α = 0
  | 0, _, _ => by simp [seriesMul, seriesZero]
  | _ + 1, g, α => by
    simp only [seriesMul]
    apply finSum_eq_zero_int
    intro a
    exact seriesMul_zero_left (fun γ => g (snoc γ _)) _

private theorem seriesMul_zero_right : ∀ {n : Nat} (f : Series n) (α : Monom n),
    seriesMul f seriesZero α = 0
  | 0, _, _ => by simp [seriesMul, seriesZero]
  | _ + 1, f, α => by
    simp only [seriesMul]
    apply finSum_eq_zero_int
    intro a
    exact seriesMul_zero_right (fun β => f (snoc β a.val)) _

private theorem seriesMul_elemSym_completeSym :
    ∀ {n : Nat} (i j : Nat) (α : Monom n),
      seriesMul (elemSym n i) (completeSym n j) α =
        if monomDeg α = i + j then (binom (suppCount α) i : Int) else 0
  | 0, i, j, α => by
    have hdeg0 : monomDeg α = 0 := rfl
    simp only [seriesMul, elemSym, completeSym, hdeg0]
    by_cases h0 : 0 = i + j
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      have hall : ∀ r : Fin 0, α r ≤ 1 := fun r => Fin.elim0 r
      simp [hall, suppCount, binom]
    · rw [if_neg h0]
      by_cases hi : 0 = i
      · have hjne : 0 ≠ j := by omega
        simp [hjne]
      · simp [hi]
  | n + 1, i, j, α => by
    let last := α ⟨n, Nat.lt_succ_self n⟩
    let α' : Monom n := fun r => α r.castSucc
    have hdeg_split : monomDeg α = monomDeg α' + last := by
      simp [monomDeg, finSum, α', last]
    have hterm : ∀ a : Fin (last + 1),
        seriesMul (fun β => elemSym (n + 1) i (snoc β a.val))
          (fun γ => completeSym (n + 1) j (snoc γ (last - a.val))) α' =
        if a.val ≤ 1 ∧ a.val ≤ i ∧ last - a.val ≤ j then
          seriesMul (elemSym n (i - a.val)) (completeSym n (j - (last - a.val))) α'
        else 0 := by
      intro a
      by_cases hcond : a.val ≤ 1 ∧ a.val ≤ i ∧ last - a.val ≤ j
      · rw [if_pos hcond]
        apply seriesMul_congr
        · intro β; simp [elemSym_snoc, hcond.1, hcond.2.1]
        · intro γ; simp [completeSym_snoc, hcond.2.2]
      · rw [if_neg hcond]
        by_cases ha1 : a.val ≤ 1 ∧ a.val ≤ i
        · have hj : ¬ (last - a.val ≤ j) := fun h => hcond ⟨ha1.1, ha1.2, h⟩
          rw [seriesMul_congr (g₂ := seriesZero) (fun _ => rfl)
            (fun γ => by simp [completeSym_snoc, hj, seriesZero])]
          exact seriesMul_zero_right _ _
        · rw [seriesMul_congr (f₂ := seriesZero)
            (fun β => by simp [elemSym_snoc, ha1, seriesZero]) (fun _ => rfl)]
          exact seriesMul_zero_left _ _
    simp only [seriesMul]
    rw [finSum_congr hterm]
    by_cases hlast0 : last = 0
    · rw [finSum_single_int ⟨0, Nat.zero_lt_succ last⟩]
      · have hsupp : suppCount α = suppCount α' := by
          simp only [suppCount]
          have hnot : ¬ (α ⟨n, Nat.lt_succ_self n⟩ ≥ 1) := by dsimp [last] at hlast0; omega
          rw [if_neg hnot, Nat.add_zero]
        have hcond0 : (0 : Nat) ≤ 1 ∧ 0 ≤ i ∧ last - 0 ≤ j := by omega
        dsimp only []
        rw [if_pos hcond0, Nat.sub_zero, Nat.sub_zero, hlast0, Nat.sub_zero,
          seriesMul_elemSym_completeSym i j α', hsupp, hdeg_split, hlast0, Nat.add_zero]
      · intro a ha
        exfalso; apply ha; apply Fin.ext; change a.val = 0; have := a.isLt; omega
    · have hlast1 : last ≥ 1 := by omega
      have hsupp : suppCount α = suppCount α' + 1 := by
        simp only [suppCount]
        have hge : α ⟨n, Nat.lt_succ_self n⟩ ≥ 1 := hlast1
        rw [if_pos hge]
      have hsplit2 : ∀ (m : Nat) (hm : m ≥ 1) (f : Fin (m + 1) → Int),
          (∀ a : Fin (m + 1), a.val ≥ 2 → f a = 0) →
          finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        intro m hm f hf
        induction m with
        | zero => omega
        | succ m' ih =>
          simp only [finSum]
          by_cases hm' : m' = 0
          · subst hm'
            simp [finSum]
          · have hlastz : f ⟨m' + 1, Nat.lt_succ_self _⟩ = 0 :=
              hf ⟨m' + 1, Nat.lt_succ_self _⟩ (by change m' + 1 ≥ 2; omega)
            rw [hlastz, Int.add_zero]
            exact ih (by omega) (fun a => f a.castSucc) (fun a ha => hf a.castSucc ha)
      rw [hsplit2 last hlast1 _ (fun a ha => by
        rw [if_neg (by omega)])]
      by_cases hdeg : monomDeg α = i + j
      · rw [if_pos hdeg, hsupp]
        have ht0 :
            (if (0 : Nat) ≤ 1 ∧ 0 ≤ i ∧ last - 0 ≤ j then
              seriesMul (elemSym n (i - 0)) (completeSym n (j - (last - 0))) α'
            else 0) = (binom (suppCount α') i : Int) := by
          by_cases hlj : last ≤ j
          · rw [if_pos (by omega), Nat.sub_zero, Nat.sub_zero,
              seriesMul_elemSym_completeSym i (j - last) α', if_pos (by omega)]
          · rw [if_neg (by omega)]
            have hlt : suppCount α' < i := by
              have := suppCount_le_monomDeg α'
              omega
            rw [binom_eq_zero_of_lt hlt]
            rfl
        have ht1 :
            (if (1 : Nat) ≤ 1 ∧ 1 ≤ i ∧ last - 1 ≤ j then
              seriesMul (elemSym n (i - 1)) (completeSym n (j - (last - 1))) α'
            else 0) = if 1 ≤ i then (binom (suppCount α') (i - 1) : Int) else 0 := by
          by_cases hi1 : 1 ≤ i
          · rw [if_pos hi1]
            by_cases hlj : last - 1 ≤ j
            · rw [if_pos (by omega),
                seriesMul_elemSym_completeSym (i - 1) (j - (last - 1)) α', if_pos (by omega)]
            · rw [if_neg (by omega)]
              have hlt : suppCount α' < i - 1 := by
                have := suppCount_le_monomDeg α'
                omega
              rw [binom_eq_zero_of_lt hlt]
              rfl
          · rw [if_neg hi1, if_neg (by omega)]
        dsimp only []
        rw [ht0, ht1]
        cases i with
        | zero => simp [binom]
        | succ i' =>
          rw [if_pos (Nat.succ_le_succ (Nat.zero_le i'))]
          simp only [Nat.succ_sub_one, binom]
          omega
      · rw [if_neg hdeg]
        have hz0 :
            (if (0 : Nat) ≤ 1 ∧ 0 ≤ i ∧ last - 0 ≤ j then
              seriesMul (elemSym n (i - 0)) (completeSym n (j - (last - 0))) α'
            else 0) = 0 := by
          by_cases hc : (0 : Nat) ≤ 1 ∧ 0 ≤ i ∧ last - 0 ≤ j
          · rw [if_pos hc, seriesMul_elemSym_completeSym, if_neg (by omega)]
          · rw [if_neg hc]
        have hz1 :
            (if (1 : Nat) ≤ 1 ∧ 1 ≤ i ∧ last - 1 ≤ j then
              seriesMul (elemSym n (i - 1)) (completeSym n (j - (last - 1))) α'
            else 0) = 0 := by
          by_cases hc : (1 : Nat) ≤ 1 ∧ 1 ≤ i ∧ last - 1 ≤ j
          · rw [if_pos hc, seriesMul_elemSym_completeSym, if_neg (by omega)]
          · rw [if_neg hc]
        dsimp only []
        rw [hz0, hz1, Int.add_zero]

private theorem altSign_succ (i : Nat) : altSign (i + 1) = -altSign i := by
  unfold altSign
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem altSum_choose_zero :
    ∀ (s k : Nat), 1 ≤ s → s ≤ k →
      finSum (m := k + 1) (fun i => altSign i.val * (binom s i.val : Int)) = 0 := by
  intro s k hs hsk
  have htrunc : ∀ (m : Nat), s ≤ m →
      finSum (m := m + 1) (fun i => altSign i.val * (binom s i.val : Int)) =
      finSum (m := s + 1) (fun i => altSign i.val * (binom s i.val : Int)) := by
    intro m hm
    induction m with
    | zero =>
      have : s = 0 := by omega
      subst this; rfl
    | succ m' ih =>
      by_cases hsm : s ≤ m'
      · change finSum (m := m' + 1) (fun i => altSign i.val * (binom s i.val : Int)) +
            altSign (m' + 1) * (binom s (m' + 1) : Int) = _
        rw [binom_eq_zero_of_lt (by omega)]
        simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero]
        exact ih hsm
      · have : s = m' + 1 := by omega
        subst this; rfl
  rw [htrunc k hsk]
  cases s with
  | zero => omega
  | succ r =>
    have htelescope : ∀ (m : Nat),
        finSum (m := m + 1) (fun i => altSign i.val * (binom (r + 1) i.val : Int)) =
        altSign m * (binom r m : Int) := by
      intro m
      induction m with
      | zero => simp [finSum, altSign, binom]
      | succ m' ih =>
        change finSum (m := m' + 1) (fun i => altSign i.val * (binom (r + 1) i.val : Int)) +
            altSign (m' + 1) * (binom (r + 1) (m' + 1) : Int) = _
        rw [ih, binom, altSign_succ]
        have : altSign m' = 1 ∨ altSign m' = -1 := by
          unfold altSign
          by_cases h : m' % 2 = 0 <;> simp [h]
        rcases this with h | h <;> rw [h] <;> omega
    rw [htelescope (r + 1), binom_eq_zero_of_lt (Nat.lt_succ_self r)]
    simp

private theorem part4_chern_segre_inversion
    (n k : Nat) (hk : 1 ≤ k) (α : Monom n) :
    finSum (m := k + 1) (fun i =>
      altSign i.val * seriesMul (elemSym n i.val) (completeSym n (k - i.val)) α) = 0 := by
  by_cases hdeg : monomDeg α = k
  · have hcongr : finSum (m := k + 1) (fun i =>
        altSign i.val * seriesMul (elemSym n i.val) (completeSym n (k - i.val)) α) =
      finSum (m := k + 1) (fun i =>
        altSign i.val * (binom (suppCount α) i.val : Int)) := by
      apply finSum_congr
      intro i
      have hi : i.val ≤ k := by have := i.isLt; omega
      rw [seriesMul_elemSym_completeSym, if_pos (by omega)]
    rw [hcongr]
    exact altSum_choose_zero (suppCount α) k
      (suppCount_pos_of_deg_pos α (by omega))
      (by have := suppCount_le_monomDeg α; omega)
  · apply finSum_eq_zero_int
    intro i
    have hi : i.val ≤ k := by have := i.isLt; omega
    rw [seriesMul_elemSym_completeSym, if_neg (by omega), Int.mul_zero]

/-! ### Section 6: Parts 5 & 7 — Algebraic independence via lexicographic leading monomials -/

private def monomLt {n : Nat} (α β : Monom n) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j.val < i.val → α j = β j) ∧ α i < β i

private theorem monomLt_irrefl {n : Nat} (α : Monom n) : ¬ monomLt α α := by
  intro ⟨i, _, hi⟩
  exact Nat.lt_irrefl _ hi

private theorem monomLt_trans {n : Nat} {α β γ : Monom n}
    (h1 : monomLt α β) (h2 : monomLt β γ) : monomLt α γ := by
  obtain ⟨i1, heq1, hlt1⟩ := h1
  obtain ⟨i2, heq2, hlt2⟩ := h2
  by_cases h : i1.val < i2.val
  · refine ⟨i1, fun j hj => ?_, ?_⟩
    · rw [heq1 j hj, heq2 j (Nat.lt_trans hj h)]
    · rw [← heq2 i1 h]; exact hlt1
  · by_cases h' : i2.val < i1.val
    · refine ⟨i2, fun j hj => ?_, ?_⟩
      · rw [heq1 j (Nat.lt_trans hj h'), heq2 j hj]
      · rw [heq1 i2 h']; exact hlt2
    · have hi : i1 = i2 := Fin.ext (by omega)
      subst hi
      exact ⟨i1, fun j hj => (heq1 j hj).trans (heq2 j hj), Nat.lt_trans hlt1 hlt2⟩

private theorem monomLt_trichotomy {n : Nat} (α β : Monom n) :
    α = β ∨ monomLt α β ∨ monomLt β α := by
  have hscan : ∀ (b : Nat) (hb : b ≤ n),
      (∀ j : Fin n, j.val < b → α j = β j) ∨ monomLt α β ∨ monomLt β α := by
    intro b
    induction b with
    | zero =>
      intro _
      left; intro j hj; omega
    | succ b ih =>
      intro hb
      cases ih (Nat.le_of_succ_le hb) with
      | inr h => exact Or.inr h
      | inl hpref =>
        let idx : Fin n := ⟨b, hb⟩
        by_cases heq : α idx = β idx
        · left
          intro j hj
          by_cases hlt : j.val < b
          · exact hpref j hlt
          · have : j = idx := Fin.ext (by change j.val = b; omega)
            subst this; exact heq
        · by_cases hlt : α idx < β idx
          · exact Or.inr (Or.inl ⟨idx, hpref, hlt⟩)
          · exact Or.inr (Or.inr ⟨idx, fun j hj => (hpref j hj).symm, by omega⟩)
  cases hscan n (Nat.le_refl n) with
  | inl hall => exact Or.inl (funext (fun j => hall j j.isLt))
  | inr h => exact Or.inr h

private theorem monomLt_add {n : Nat} {α₁ α₂ β₁ β₂ : Monom n}
    (h1 : α₁ = β₁ ∨ monomLt α₁ β₁) (h2 : α₂ = β₂ ∨ monomLt α₂ β₂) :
    ((fun i => α₁ i + α₂ i) = (fun i => β₁ i + β₂ i) ∧ α₁ = β₁ ∧ α₂ = β₂) ∨
      monomLt (fun i => α₁ i + α₂ i) (fun i => β₁ i + β₂ i) := by
  rcases h1 with heq1 | ⟨i1, hpref1, hlt1⟩
  · subst heq1
    rcases h2 with heq2 | ⟨i, hpref, hlt⟩
    · subst heq2
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨i, fun j hj => by dsimp only []; rw [hpref j hj], Nat.add_lt_add_left hlt _⟩
  · rcases h2 with heq2 | ⟨i2, hpref2, hlt2⟩
    · subst heq2
      exact Or.inr ⟨i1, fun j hj => by dsimp only []; rw [hpref1 j hj], Nat.add_lt_add_right hlt1 _⟩
    · by_cases h : i1.val < i2.val
      · exact Or.inr ⟨i1, fun j hj => by dsimp only []; rw [hpref1 j hj, hpref2 j (Nat.lt_trans hj h)],
          by dsimp only []; rw [hpref2 i1 h]; exact Nat.add_lt_add_right hlt1 _⟩
      · by_cases h' : i2.val < i1.val
        · exact Or.inr ⟨i2, fun j hj => by dsimp only []; rw [hpref1 j (Nat.lt_trans hj h'), hpref2 j hj],
            by dsimp only []; rw [hpref1 i2 h']; exact Nat.add_lt_add_left hlt2 _⟩
        · have hi : i1 = i2 := Fin.ext (by omega)
          subst hi
          exact Or.inr ⟨i1, fun j hj => by dsimp only []; rw [hpref1 j hj, hpref2 j hj],
            Nat.add_lt_add hlt1 hlt2⟩

private theorem seriesMul_exists_split :
    ∀ {n : Nat} {f g : Series n} {α : Monom n},
      seriesMul f g α ≠ 0 →
      ∃ β γ : Monom n, (∀ i : Fin n, β i + γ i = α i) ∧ f β ≠ 0 ∧ g γ ≠ 0
  | 0, f, g, α, hne => by
    simp only [seriesMul] at hne
    refine ⟨α, α, fun i => Fin.elim0 i, ?_, ?_⟩
    · intro hf; rw [hf, Int.zero_mul] at hne; exact hne rfl
    · intro hg; rw [hg, Int.mul_zero] at hne; exact hne rfl
  | n + 1, f, g, α, hne => by
    have hex_fin : ∀ {m : Nat} (F : Fin m → Int), finSum F ≠ 0 → ∃ a : Fin m, F a ≠ 0 := by
      intro m
      induction m with
      | zero => intro F h; simp [finSum] at h
      | succ m ih =>
        intro F h
        simp only [finSum] at h
        by_cases hlast : F ⟨m, Nat.lt_succ_self m⟩ = 0
        · rw [hlast, Int.add_zero] at h
          obtain ⟨a, ha⟩ := ih (fun i => F i.castSucc) h
          exact ⟨a.castSucc, ha⟩
        · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    simp only [seriesMul] at hne
    obtain ⟨a, ha⟩ := hex_fin _ hne
    obtain ⟨β', γ', hsplit', hf', hg'⟩ := seriesMul_exists_split ha
    refine ⟨snoc β' a.val, snoc γ' (α ⟨n, Nat.lt_succ_self n⟩ - a.val), ?_, hf', hg'⟩
    intro i
    by_cases hi : i.val < n
    · have := hsplit' ⟨i.val, hi⟩
      simpa [snoc, hi] using this
    · have hiEq : i = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext; change i.val = n; have := i.isLt; omega
      subst hiEq
      simp only [snoc_last]
      have haLt := a.isLt
      omega

private theorem seriesMul_eq_single_of_split :
    ∀ {n : Nat} {f g : Series n} {α β₀ γ₀ : Monom n},
      (∀ i : Fin n, β₀ i + γ₀ i = α i) →
      (∀ β γ : Monom n, (∀ i : Fin n, β i + γ i = α i) →
        (β ≠ β₀ ∨ γ ≠ γ₀) → f β = 0 ∨ g γ = 0) →
      seriesMul f g α = f β₀ * g γ₀
  | 0, f, g, α, β₀, γ₀, _, _ => by
    have h1 : α = β₀ := funext (fun i => Fin.elim0 i)
    have h2 : α = γ₀ := funext (fun i => Fin.elim0 i)
    rw [← h1, ← h2]
    rfl
  | n + 1, f, g, α, β₀, γ₀, hsplit, huniq => by
    let last := α ⟨n, Nat.lt_succ_self n⟩
    have hlast_eq : β₀ ⟨n, Nat.lt_succ_self n⟩ + γ₀ ⟨n, Nat.lt_succ_self n⟩ = last :=
      hsplit ⟨n, Nat.lt_succ_self n⟩
    let a₀ : Fin (last + 1) := ⟨β₀ ⟨n, Nat.lt_succ_self n⟩, by omega⟩
    simp only [seriesMul]
    rw [finSum_single_int a₀]
    · have hrec := seriesMul_eq_single_of_split
        (f := fun β => f (snoc β a₀.val))
        (g := fun γ => g (snoc γ (last - a₀.val)))
        (α := fun i => α i.castSucc)
        (β₀ := fun i => β₀ i.castSucc)
        (γ₀ := fun i => γ₀ i.castSucc)
        (fun i => hsplit i.castSucc)
        (fun β γ hsp hne => by
          apply huniq (snoc β a₀.val) (snoc γ (last - a₀.val))
          · intro i
            by_cases hi : i.val < n
            · simpa [snoc, hi] using hsp ⟨i.val, hi⟩
            · have hiEq : i = ⟨n, Nat.lt_succ_self n⟩ := by
                apply Fin.ext; change i.val = n; have := i.isLt; omega
              subst hiEq
              simp only [snoc_last]
              dsimp [a₀]; omega
          · cases hne with
            | inl hβ =>
              left; intro heq
              apply hβ; funext i
              have := congrFun heq i.castSucc
              simpa [snoc_castSucc] using this
            | inr hγ =>
              right; intro heq
              apply hγ; funext i
              have := congrFun heq i.castSucc
              simpa [snoc_castSucc] using this)
      have hβeta : snoc (fun i => β₀ i.castSucc) a₀.val = β₀ := snoc_eta β₀
      have hγeta : snoc (fun i => γ₀ i.castSucc) (last - a₀.val) = γ₀ := by
        have hsub : last - a₀.val = γ₀ ⟨n, Nat.lt_succ_self n⟩ := by dsimp [a₀]; omega
        rw [hsub]
        exact snoc_eta γ₀
      rw [hrec, hβeta, hγeta]
    · intro a ha
      by_cases h0 : seriesMul (fun β => f (snoc β a.val))
          (fun γ => g (snoc γ (last - a.val))) (fun i => α i.castSucc) = 0
      · exact h0
      · exfalso
        obtain ⟨β', γ', hsp', hf', hg'⟩ := seriesMul_exists_split h0
        have hne : snoc β' a.val ≠ β₀ := by
          intro heq
          apply ha; apply Fin.ext
          have := congrFun heq ⟨n, Nat.lt_succ_self n⟩
          simpa [snoc_last, a₀] using this
        have hspFull : ∀ i : Fin (n + 1), snoc β' a.val i + snoc γ' (last - a.val) i = α i := by
          intro i
          by_cases hi : i.val < n
          · simpa [snoc, hi] using hsp' ⟨i.val, hi⟩
          · have hiEq : i = ⟨n, Nat.lt_succ_self n⟩ := by
              apply Fin.ext; change i.val = n; have := i.isLt; omega
            subst hiEq
            simp only [snoc_last]
            have := a.isLt; omega
        cases huniq _ _ hspFull (Or.inl hne) with
        | inl h => exact hf' h
        | inr h => exact hg' h

private def HasUniqueLead {n : Nat} (f : Series n) (μ : Monom n) : Prop :=
  f μ = 1 ∧ ∀ α : Monom n, f α ≠ 0 → α = μ ∨ monomLt α μ

private theorem hasUniqueLead_one (n : Nat) :
    HasUniqueLead (seriesOne (n := n)) (fun _ => 0) := by
  constructor
  · simp [seriesOne, monomDeg, finSum_zero_nat]
  · intro α hne
    by_cases h0 : monomDeg α = 0
    · left
      funext i
      exact (finSum_nat_eq_zero_iff α).mp h0 i
    · exfalso; simp [seriesOne, h0] at hne

private theorem hasUniqueLead_mul {n : Nat} {f g : Series n} {μ ν : Monom n}
    (hf : HasUniqueLead f μ) (hg : HasUniqueLead g ν) :
    HasUniqueLead (seriesMul f g) (fun i => μ i + ν i) := by
  constructor
  · rw [seriesMul_eq_single_of_split (β₀ := μ) (γ₀ := ν) (fun _ => rfl)]
    · rw [hf.1, hg.1]; rfl
    · intro β γ hsp hne
      by_cases hf0 : f β = 0
      · exact Or.inl hf0
      · by_cases hg0 : g γ = 0
        · exact Or.inr hg0
        · exfalso
          have hadd := monomLt_add (hf.2 β hf0) (hg.2 γ hg0)
          have hsumEq : (fun i => β i + γ i) = (fun i => μ i + ν i) := funext hsp
          rcases hadd with ⟨_, hβ, hγ⟩ | hlt
          · cases hne with
            | inl h => exact h hβ
            | inr h => exact h hγ
          · rw [hsumEq] at hlt
            exact monomLt_irrefl _ hlt
  · intro α hne
    obtain ⟨β, γ, hsp, hf', hg'⟩ := seriesMul_exists_split hne
    have hadd := monomLt_add (hf.2 β hf') (hg.2 γ hg')
    have hsumEq : (fun i => β i + γ i) = α := funext hsp
    rw [hsumEq] at hadd
    rcases hadd with ⟨heq, _, _⟩ | hlt
    · exact Or.inl heq
    · exact Or.inr hlt

private theorem hasUniqueLead_pow {n : Nat} {f : Series n} {μ : Monom n}
    (hf : HasUniqueLead f μ) (k : Nat) :
    HasUniqueLead (seriesPow f k) (fun i => k * μ i) := by
  induction k with
  | zero =>
    simpa [seriesPow, Nat.zero_mul] using hasUniqueLead_one n
  | succ k ih =>
    have hmul := hasUniqueLead_mul ih hf
    have heq : (fun i => k * μ i + μ i) = (fun i => (k + 1) * μ i) := by
      funext i; rw [Nat.succ_mul]
    rw [heq] at hmul
    exact hmul

private theorem hasUniqueLead_monomProd :
    ∀ {m n : Nat} {imgs : Fin m → Series n} {lead : Fin m → Monom n},
      (∀ r : Fin m, HasUniqueLead (imgs r) (lead r)) →
      ∀ β : Monom m,
        HasUniqueLead (seriesMonomProd imgs β) (fun j => finSum (fun r => β r * lead r j))
  | 0, n, _, _, _, _ => by
    simpa [seriesMonomProd, finSum] using hasUniqueLead_one n
  | m + 1, n, imgs, lead, hlead, β => by
    have ih := hasUniqueLead_monomProd (fun r : Fin m => hlead r.castSucc) (fun r => β r.castSucc)
    have hlast := hasUniqueLead_pow (hlead ⟨m, Nat.lt_succ_self m⟩) (β ⟨m, Nat.lt_succ_self m⟩)
    exact hasUniqueLead_mul ih hlast

private theorem sumBoundedMonoms_zero :
    ∀ {m : Nat} (d : Nat) (F : Monom m → Int),
      (∀ β : Monom m, monomDeg β ≤ d → F β = 0) →
      sumBoundedMonoms d F = 0
  | 0, _, F, hF => hF Fin.elim0 (Nat.zero_le _)
  | _ + 1, d, F, hF => by
    simp only [sumBoundedMonoms]
    apply finSum_eq_zero_int
    intro a
    apply sumBoundedMonoms_zero
    intro β hβ
    apply hF
    rw [monomDeg_snoc]
    have ha := a.isLt
    omega

private theorem sumBoundedMonoms_single :
    ∀ {m : Nat} (d : Nat) (β₀ : Monom m) (F : Monom m → Int),
      monomDeg β₀ ≤ d →
      (∀ β : Monom m, monomDeg β ≤ d → β ≠ β₀ → F β = 0) →
      sumBoundedMonoms d F = F β₀
  | 0, _, β₀, F, _, _ => by
    have h : β₀ = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [h]; rfl
  | m + 1, d, β₀, F, hdeg, huniq => by
    let last := β₀ ⟨m, Nat.lt_succ_self m⟩
    have hsplit : monomDeg β₀ = monomDeg (fun i => β₀ i.castSucc) + last := by
      simp [monomDeg, finSum, last]
    let a₀ : Fin (d + 1) := ⟨last, by omega⟩
    simp only [sumBoundedMonoms]
    rw [finSum_single_int a₀]
    · have hrec := sumBoundedMonoms_single (d - a₀.val)
        (fun i => β₀ i.castSucc) (fun β => F (snoc β a₀.val))
        (by dsimp [a₀]; omega)
        (fun β hβ hne => by
          apply huniq (snoc β a₀.val)
          · rw [monomDeg_snoc]; dsimp only [a₀] at hβ ⊢; omega
          · intro heq
            apply hne; funext i
            have := congrFun heq i.castSucc
            simpa [snoc_castSucc] using this)
      rw [hrec, snoc_eta β₀]
    · intro a ha
      apply sumBoundedMonoms_zero
      intro β hβ
      apply huniq (snoc β a.val)
      · rw [monomDeg_snoc]; have := a.isLt; omega
      · intro heq
        apply ha; apply Fin.ext
        have := congrFun heq ⟨m, Nat.lt_succ_self m⟩
        simpa [snoc_last, a₀] using this

/-- Constructively pick the larger of two optional monomials under `monomLt` on `leadMap`. -/
private def pickMaxOpt {m n : Nat} (leadMap : Monom m → Monom n)
    (o₁ o₂ : Option (Monom m)) : Option (Monom m) :=
  match o₁, o₂ with
  | none, o => o
  | o, none => o
  | some β₁, some β₂ =>
    if ∃ i : Fin n, (∀ j : Fin n, j.val < i.val → leadMap β₁ j = leadMap β₂ j) ∧
        leadMap β₁ i < leadMap β₂ i then
      some β₂
    else
      some β₁

private def findMaxFin {m n : Nat} (leadMap : Monom m → Monom n) :
    ∀ {k : Nat}, (Fin k → Option (Monom m)) → Option (Monom m)
  | 0, _ => none
  | _ + 1, f =>
    pickMaxOpt leadMap (findMaxFin leadMap (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

private def findMaxBounded {m n : Nat} (leadMap : Monom m → Monom n) (P : Series m) :
    ∀ {k : Nat}, Nat → (Monom k → Monom m) → Option (Monom m)
  | 0, _, embed =>
    let β := embed Fin.elim0
    if P β = 0 then none else some β
  | _ + 1, d, embed =>
    findMaxFin leadMap (m := m) (n := n) (k := d + 1) (fun a =>
      findMaxBounded leadMap P (d - a.val) (fun γ => embed (snoc γ a.val)))

private theorem pickMaxOpt_spec {m n : Nat} (leadMap : Monom m → Monom n)
    (P : Series m) (d : Nat) (o₁ o₂ : Option (Monom m))
    (h1 : ∀ β, o₁ = some β → monomDeg β ≤ d ∧ P β ≠ 0)
    (h2 : ∀ β, o₂ = some β → monomDeg β ≤ d ∧ P β ≠ 0) :
    (∀ β, pickMaxOpt leadMap o₁ o₂ = some β → monomDeg β ≤ d ∧ P β ≠ 0) ∧
    (∀ β₁, o₁ = some β₁ → ∃ β, pickMaxOpt leadMap o₁ o₂ = some β ∧
      (leadMap β₁ = leadMap β ∨ monomLt (leadMap β₁) (leadMap β))) ∧
    (∀ β₂, o₂ = some β₂ → ∃ β, pickMaxOpt leadMap o₁ o₂ = some β ∧
      (leadMap β₂ = leadMap β ∨ monomLt (leadMap β₂) (leadMap β))) := by
  cases o₁ with
  | none =>
    refine ⟨h2, fun _ h => (by cases h), fun β₂ h => ⟨β₂, h, Or.inl rfl⟩⟩
  | some β₁ =>
    cases o₂ with
    | none =>
      refine ⟨h1, fun β₁' h => ⟨β₁', h, Or.inl rfl⟩, fun _ h => (by cases h)⟩
    | some β₂ =>
      simp only [pickMaxOpt]
      by_cases hlt : ∃ i : Fin n,
          (∀ j : Fin n, j.val < i.val → leadMap β₁ j = leadMap β₂ j) ∧
          leadMap β₁ i < leadMap β₂ i
      · rw [if_pos hlt]
        refine ⟨fun β h => h2 β h,
          fun β₁' h => by cases h; exact ⟨β₂, rfl, Or.inr hlt⟩,
          fun β₂' h => by cases h; exact ⟨β₂, rfl, Or.inl rfl⟩⟩
      · rw [if_neg hlt]
        refine ⟨fun β h => h1 β h,
          fun β₁' h => by cases h; exact ⟨β₁, rfl, Or.inl rfl⟩,
          fun β₂' h => by
            cases h
            refine ⟨β₁, rfl, ?_⟩
            cases monomLt_trichotomy (leadMap β₁) (leadMap β₂) with
            | inl heq => exact Or.inl heq.symm
            | inr hc =>
              cases hc with
              | inl h12 => exact False.elim (hlt h12)
              | inr h21 => exact Or.inr h21⟩

private theorem findMaxFin_spec {m n : Nat} (leadMap : Monom m → Monom n)
    (P : Series m) (d : Nat) :
    ∀ {k : Nat} (f : Fin k → Option (Monom m)),
      (∀ i β, f i = some β → monomDeg β ≤ d ∧ P β ≠ 0) →
      (∀ β, findMaxFin leadMap f = some β → monomDeg β ≤ d ∧ P β ≠ 0) ∧
      (∀ i β₀, f i = some β₀ → ∃ β, findMaxFin leadMap f = some β ∧
        (leadMap β₀ = leadMap β ∨ monomLt (leadMap β₀) (leadMap β)))
  | 0, _, _ => ⟨fun _ h => (by cases h), fun i => Fin.elim0 i⟩
  | k + 1, f, hf => by
    have ⟨ihValid, ihDom⟩ := findMaxFin_spec leadMap P d (fun i => f i.castSucc)
      (fun i β h => hf i.castSucc β h)
    have ⟨hValid, hDom1, hDom2⟩ := pickMaxOpt_spec leadMap P d
      (findMaxFin leadMap (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)
      ihValid (hf ⟨k, Nat.lt_succ_self k⟩)
    refine ⟨hValid, fun i β₀ hi => ?_⟩
    by_cases hlt : i.val < k
    · obtain ⟨β₁, hβ₁, hle1⟩ := ihDom ⟨i.val, hlt⟩ β₀ hi
      obtain ⟨β, hβ, hle2⟩ := hDom1 β₁ hβ₁
      refine ⟨β, hβ, ?_⟩
      cases hle1 with
      | inl e1 => rw [e1]; exact hle2
      | inr l1 =>
        cases hle2 with
        | inl e2 => rw [← e2]; exact Or.inr l1
        | inr l2 => exact Or.inr (monomLt_trans l1 l2)
    · have hiEq : i = ⟨k, Nat.lt_succ_self k⟩ := by
        apply Fin.ext; change i.val = k; have := i.isLt; omega
      subst hiEq
      exact hDom2 β₀ hi

private theorem findMaxBounded_spec {m n : Nat} (leadMap : Monom m → Monom n)
    (P : Series m) (D : Nat) :
    ∀ {k : Nat} (d : Nat) (embed : Monom k → Monom m),
      (∀ γ : Monom k, monomDeg γ ≤ d → monomDeg (embed γ) ≤ D) →
      (∀ β, findMaxBounded leadMap P d embed = some β → monomDeg β ≤ D ∧ P β ≠ 0) ∧
      (∀ γ : Monom k, monomDeg γ ≤ d → P (embed γ) ≠ 0 →
        ∃ β, findMaxBounded leadMap P d embed = some β ∧
          (leadMap (embed γ) = leadMap β ∨ monomLt (leadMap (embed γ)) (leadMap β)))
  | 0, _, embed, hdeg => by
    simp only [findMaxBounded]
    by_cases h0 : P (embed Fin.elim0) = 0
    · rw [if_pos h0]
      refine ⟨fun _ h => (by cases h), fun γ _ hne => ?_⟩
      have : γ = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [this] at hne; exact False.elim (hne h0)
    · rw [if_neg h0]
      refine ⟨fun β h => by
        cases h
        exact ⟨hdeg Fin.elim0 (Nat.zero_le _), h0⟩,
        fun γ _ _ => by
          have : γ = Fin.elim0 := funext (fun i => Fin.elim0 i)
          rw [this]
          exact ⟨embed Fin.elim0, rfl, Or.inl rfl⟩⟩
  | k + 1, d, embed, hdeg => by
    simp only [findMaxBounded]
    have hstep : ∀ a : Fin (d + 1),
        (∀ β, findMaxBounded leadMap P (d - a.val) (fun γ => embed (snoc γ a.val)) = some β →
          monomDeg β ≤ D ∧ P β ≠ 0) ∧
        (∀ γ : Monom k, monomDeg γ ≤ d - a.val → P (embed (snoc γ a.val)) ≠ 0 →
          ∃ β, findMaxBounded leadMap P (d - a.val) (fun γ' => embed (snoc γ' a.val)) = some β ∧
            (leadMap (embed (snoc γ a.val)) = leadMap β ∨
              monomLt (leadMap (embed (snoc γ a.val))) (leadMap β))) := fun a =>
      findMaxBounded_spec leadMap P D (d - a.val) (fun γ => embed (snoc γ a.val))
        (fun γ hγ => hdeg (snoc γ a.val) (by rw [monomDeg_snoc]; have := a.isLt; omega))
    have ⟨hValid, hDom⟩ := findMaxFin_spec leadMap P D
      (fun a : Fin (d + 1) => findMaxBounded leadMap P (d - a.val) (fun γ => embed (snoc γ a.val)))
      (fun a => (hstep a).1)
    refine ⟨hValid, fun γ hγ hne => ?_⟩
    let last := γ ⟨k, Nat.lt_succ_self k⟩
    have hsplit : monomDeg γ = monomDeg (fun i => γ i.castSucc) + last := by
      simp [monomDeg, finSum, last]
    let a : Fin (d + 1) := ⟨last, by omega⟩
    have hγeta : snoc (fun i => γ i.castSucc) a.val = γ := snoc_eta γ
    have hne' : P (embed (snoc (fun i => γ i.castSucc) a.val)) ≠ 0 := by rwa [hγeta]
    obtain ⟨β₁, hβ₁, hle1⟩ := (hstep a).2 (fun i => γ i.castSucc) (by dsimp [a]; omega) hne'
    obtain ⟨β, hβ, hle2⟩ := hDom a β₁ hβ₁
    refine ⟨β, hβ, ?_⟩
    rw [hγeta] at hle1
    cases hle1 with
    | inl e1 => rw [e1]; exact hle2
    | inr l1 =>
      cases hle2 with
      | inl e2 => rw [← e2]; exact Or.inr l1
      | inr l2 => exact Or.inr (monomLt_trans l1 l2)

private theorem substPoly_injective_of_lead {m n d : Nat}
    (imgs : Fin m → Series n) (lead : Fin m → Monom n)
    (hlead : ∀ r : Fin m, HasUniqueLead (imgs r) (lead r))
    (hinj : ∀ β₁ β₂ : Monom m,
      (fun j => finSum (fun r => β₁ r * lead r j)) =
      (fun j => finSum (fun r => β₂ r * lead r j)) → β₁ = β₂)
    (P : Series m) (hdeg : HasDegBound d P)
    (hzero : substPoly d imgs P = seriesZero) :
    P = seriesZero := by
  let leadMap : Monom m → Monom n := fun β j => finSum (fun r => β r * lead r j)
  funext β₀
  by_cases h0 : P β₀ = 0
  · exact h0
  · exfalso
    have hβ₀deg : monomDeg β₀ ≤ d := by
      by_cases hle : monomDeg β₀ ≤ d
      · exact hle
      · exfalso; exact h0 (hdeg β₀ (by omega))
    have ⟨hValid, hDom⟩ := findMaxBounded_spec leadMap P d d (fun β => β) (fun _ h => h)
    obtain ⟨βStar, hStar, _⟩ := hDom β₀ hβ₀deg h0
    have ⟨hStarDeg, hStarNe⟩ := hValid βStar hStar
    have heval : substPoly d imgs P (leadMap βStar) = P βStar := by
      unfold substPoly
      rw [sumBoundedMonoms_single d βStar _ hStarDeg]
      · have hl := hasUniqueLead_monomProd hlead βStar
        change P βStar * seriesMonomProd imgs βStar (leadMap βStar) = P βStar
        rw [hl.1, Int.mul_one]
      · intro β hβdeg hβne
        by_cases hPβ : P β = 0
        · rw [hPβ, Int.zero_mul]
        · obtain ⟨β', hβ', hle⟩ := hDom β hβdeg hPβ
          rw [hStar] at hβ'
          cases hβ'
          have hlt : monomLt (leadMap β) (leadMap βStar) := by
            cases hle with
            | inl heq => exact False.elim (hβne (hinj β βStar heq))
            | inr hlt => exact hlt
          have hprod0 : seriesMonomProd imgs β (leadMap βStar) = 0 := by
            by_cases hz : seriesMonomProd imgs β (leadMap βStar) = 0
            · exact hz
            · exfalso
              have hl := hasUniqueLead_monomProd hlead β
              cases hl.2 (leadMap βStar) hz with
              | inl heq =>
                rw [heq] at hlt
                exact monomLt_irrefl _ hlt
              | inr hgt =>
                exact monomLt_irrefl _ (monomLt_trans hlt hgt)
          rw [hprod0, Int.mul_zero]
    have hzeroAt : substPoly d imgs P (leadMap βStar) = 0 := congrFun hzero (leadMap βStar)
    rw [heval] at hzeroAt
    exact hStarNe hzeroAt

private theorem finSum_nat_prefix_ones (n r : Nat) (hr : r < n) :
    finSum (m := n) (fun j => if j.val ≤ r then (1 : Nat) else 0) = r + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [finSum]
    by_cases h : r < n
    · have hnot : ¬ (n ≤ r) := by omega
      rw [if_neg hnot, Nat.add_zero]
      exact ih h
    · have hrEq : r = n := by omega
      subst hrEq
      rw [if_pos (Nat.le_refl r)]
      have hall : finSum (m := r) (fun j : Fin r => if j.castSucc.val ≤ r then (1 : Nat) else 0) = r := by
        have hconst : ∀ m, finSum (m := m) (fun _ : Fin m => (1 : Nat)) = m := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => simp [finSum, ihm]
        rw [finSum_congr (fun j : Fin r => by rw [if_pos (by change j.val ≤ r; exact Nat.le_of_lt j.isLt)])]
        exact hconst r
      rw [hall]

private theorem hasUniqueLead_elemSym (n : Nat) (r : Fin n) :
    HasUniqueLead (elemSym n (r.val + 1)) (fun j => if j.val ≤ r.val then 1 else 0) := by
  let μ : Monom n := fun j => if j.val ≤ r.val then 1 else 0
  have hdegμ : monomDeg μ = r.val + 1 := finSum_nat_prefix_ones n r.val r.isLt
  constructor
  · simp only [elemSym]
    rw [if_pos ⟨hdegμ, fun j => by by_cases h : j.val ≤ r.val <;> simp [h]⟩]
  · intro α hne
    have hcond : monomDeg α = r.val + 1 ∧ ∀ j : Fin n, α j ≤ 1 := by
      by_cases hc : monomDeg α = r.val + 1 ∧ ∀ j : Fin n, α j ≤ 1
      · exact hc
      · exfalso; simp [elemSym, hc] at hne
    rcases monomLt_trichotomy α μ with heq | hlt | ⟨i, hpref, hgt⟩
    · exact Or.inl heq
    · exact Or.inr hlt
    ·
        exfalso
        -- `μ i < α i ≤ 1` forces `μ i = 0` and `α i = 1`, so `i.val > r.val`.
        have hle_i := hcond.2 i
        have hi_gt : r.val < i.val := by
          by_cases h : i.val ≤ r.val
          · have hμi : μ i = 1 := by simp [μ, h]
            omega
          · omega
        -- Since `α j = μ j = 1` for all `j ≤ r` AND `α i = 1` with `i > r`, `monomDeg α ≥ r + 2`!
        have hge : ∀ (b : Nat) (hb : b ≤ n),
            prefixSum α b hb ≥
              (if r.val < b then r.val + 1 else b) + (if i.val < b then 1 else 0) := by
          intro b
          induction b with
          | zero => intro _; simp [prefixSum]
          | succ b ih =>
            intro hb
            have hprev := ih (Nat.le_of_succ_le hb)
            simp only [prefixSum]
            by_cases hbr : b ≤ r.val
            · have hαb : α ⟨b, hb⟩ = 1 := by
                have heq := hpref ⟨b, hb⟩ (by change b < i.val; omega)
                simp [μ, hbr] at heq
                exact heq.symm
              rw [hαb]
              have h1 : ¬ (i.val < b) := by omega
              have h2 : ¬ (i.val < b + 1) := by omega
              rw [if_neg h1] at hprev
              rw [if_neg h2]
              by_cases hbr' : r.val < b + 1
              · rw [if_pos hbr']
                have : ¬ (r.val < b) := by omega
                rw [if_neg this] at hprev
                omega
              · rw [if_neg hbr']
                have : ¬ (r.val < b) := by omega
                rw [if_neg this] at hprev
                omega
            · by_cases hbi : b = i.val
              · have hαi : α ⟨b, hb⟩ = 1 := by
                  have hEq : (⟨b, hb⟩ : Fin n) = i := Fin.ext hbi
                  rw [hEq]
                  have hμi : μ i = 0 := by simp [μ]; omega
                  omega
                rw [hαi]
                have h1 : r.val < b := by omega
                have h2 : r.val < b + 1 := by omega
                have h3 : ¬ (i.val < b) := by omega
                have h4 : i.val < b + 1 := by omega
                rw [if_pos h1, if_neg h3] at hprev
                rw [if_pos h2, if_pos h4]
                omega
              · have h1 : r.val < b := by omega
                have h2 : r.val < b + 1 := by omega
                rw [if_pos h1] at hprev
                rw [if_pos h2]
                by_cases hlti : i.val < b
                · have hlti' : i.val < b + 1 := by omega
                  rw [if_pos hlti] at hprev
                  rw [if_pos hlti']
                  omega
                · have hlti' : ¬ (i.val < b + 1) := by omega
                  rw [if_neg hlti] at hprev
                  rw [if_neg hlti']
                  omega
        have htot := hge n (Nat.le_refl n)
        rw [prefixSum_eq_monomDeg, hcond.1, if_pos r.isLt, if_pos i.isLt] at htot
        omega

private theorem finSum_tail_eq_sub {n : Nat} (β : Monom n) (j : Fin n) :
    finSum (m := n) (fun r => β r * (if j.val ≤ r.val then 1 else 0)) =
      β j + if j.val + 1 < n then
        finSum (m := n) (fun r => β r * (if j.val + 1 ≤ r.val then 1 else 0))
      else 0 := by
  have hdiff : ∀ (m : Nat) (f g : Fin m → Nat) (i₀ : Fin m),
      (∀ r : Fin m, r ≠ i₀ → f r = g r) → f i₀ = g i₀ + β j →
      finSum f = finSum g + β j := by
    intro m
    induction m with
    | zero => intro _ _ i₀; exact Fin.elim0 i₀
    | succ m ih =>
      intro f g i₀ hne heq
      simp only [finSum]
      by_cases h : i₀.val < m
      · have hlast : f ⟨m, Nat.lt_succ_self m⟩ = g ⟨m, Nat.lt_succ_self m⟩ := by
          apply hne; intro e; have : m = i₀.val := congrArg Fin.val e; omega
        rw [hlast]
        have hrec := ih (fun r => f r.castSucc) (fun r => g r.castSucc) ⟨i₀.val, h⟩
          (fun r hr => hne r.castSucc (fun e => hr (Fin.ext (congrArg Fin.val e : r.val = i₀.val))))
          heq
        rw [hrec]; omega
      · have hi₀ : i₀ = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; change i₀.val = m; have := i₀.isLt; omega
        subst hi₀
        have hpref : finSum (fun r : Fin m => f r.castSucc) =
            finSum (fun r : Fin m => g r.castSucc) := by
          apply finSum_congr
          intro r
          apply hne r.castSucc
          intro e; have : r.val = m := congrArg Fin.val e; have := r.isLt; omega
        rw [hpref, heq]; omega
  by_cases h : j.val + 1 < n
  · rw [if_pos h, Nat.add_comm]
    apply hdiff n _ _ j
    · intro r hr
      have hrne : r.val ≠ j.val := fun e => hr (Fin.ext e)
      by_cases hle : j.val ≤ r.val
      · have hle' : j.val + 1 ≤ r.val := by omega
        simp [hle, hle']
      · have hle' : ¬ (j.val + 1 ≤ r.val) := by omega
        simp [hle, hle']
    · have h1 : j.val ≤ j.val := Nat.le_refl _
      have h2 : ¬ (j.val + 1 ≤ j.val) := by omega
      simp [h2]
  · rw [if_neg h, Nat.add_zero]
    have hsingle : ∀ r : Fin n, r ≠ j → β r * (if j.val ≤ r.val then 1 else 0) = 0 := by
      intro r hr
      have hrne : r.val ≠ j.val := fun e => hr (Fin.ext e)
      have hnot : ¬ (j.val ≤ r.val) := by have := r.isLt; omega
      simp [hnot]
    have hfn : finSum (m := n) (fun r => β r * (if j.val ≤ r.val then 1 else 0)) =
        finSum (m := n) (fun _ => (0 : Nat)) + β j := by
      apply hdiff n _ _ j
      · intro r hr; exact hsingle r hr
      · simp
    rw [hfn, finSum_zero_nat, Nat.zero_add]

private theorem part5_chern_injective (n d : Nat) (P : Series n)
    (hdeg : HasDegBound d P) (hzero : substPoly d (chernImgs n) P = seriesZero) :
    P = seriesZero := by
  let lead : Fin n → Monom n := fun r j => if j.val ≤ r.val then 1 else 0
  apply substPoly_injective_of_lead (chernImgs n) lead
  · intro r
    exact hasUniqueLead_elemSym n r
  · intro β₁ β₂ heq
    funext j
    have h1 := congrFun heq j
    have heq1 := finSum_tail_eq_sub β₁ j
    have heq2 := finSum_tail_eq_sub β₂ j
    by_cases hj : j.val + 1 < n
    · have hnext := congrFun heq ⟨j.val + 1, hj⟩
      simp only [lead] at h1 hnext
      rw [if_pos hj] at heq1 heq2
      omega
    · simp only [lead] at h1
      rw [if_neg hj, Nat.add_zero] at heq1 heq2
      omega
  · exact hdeg
  · exact hzero

private theorem hasUniqueLead_liftLeft (p q : Nat) {f : Series p} {μ : Monom p}
    (hf : HasUniqueLead f μ) :
    HasUniqueLead (liftLeft p q f)
      (fun j => if h : j.val < p then μ ⟨j.val, h⟩ else 0) := by
  let μ' : Monom (p + q) := fun j => if h : j.val < p then μ ⟨j.val, h⟩ else 0
  constructor
  · simp only [liftLeft]
    have hzeroR : ∀ j : Fin q, μ' ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ = 0 := by
      intro j; dsimp [μ']; rw [dif_neg (by omega)]
    rw [if_pos hzeroR]
    have hleft : (fun i : Fin p => μ' ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) = μ := by
      funext i; simp [μ', i.isLt]
    rw [hleft, hf.1]
  · intro α hne
    have hzeroR : ∀ j : Fin q, α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ = 0 := by
      by_cases hz : ∀ j : Fin q, α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ = 0
      · exact hz
      · exfalso; simp [liftLeft, hz] at hne
    let αL : Monom p := fun i => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
    have hfne : f αL ≠ 0 := by simpa [liftLeft, hzeroR, αL] using hne
    rcases hf.2 αL hfne with heq | ⟨i, hpref, hlt⟩
    · left
      funext j
      by_cases hj : j.val < p
      · rw [dif_pos hj]
        exact congrFun heq ⟨j.val, hj⟩
      · rw [dif_neg hj]
        have hEq : j = ⟨p + (j.val - p), Nat.add_lt_add_left (by have := j.isLt; omega) p⟩ := by
          apply Fin.ext; change j.val = p + (j.val - p); omega
        rw [hEq]
        exact hzeroR ⟨j.val - p, by have := j.isLt; omega⟩
    · right
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩, ?_, ?_⟩
      · intro j hj
        have hjp : j.val < p := Nat.lt_trans hj i.isLt
        dsimp only []
        rw [dif_pos hjp]
        exact hpref ⟨j.val, hjp⟩ hj
      · dsimp only []
        rw [dif_pos i.isLt]
        exact hlt

private theorem hasUniqueLead_liftRight (p q : Nat) {g : Series q} {ν : Monom q}
    (hg : HasUniqueLead g ν) :
    HasUniqueLead (liftRight p q g)
      (fun j => if h : p ≤ j.val then ν ⟨j.val - p, by have := j.isLt; omega⟩ else 0) := by
  let ν' : Monom (p + q) := fun j =>
    if h : p ≤ j.val then ν ⟨j.val - p, by have := j.isLt; omega⟩ else 0
  constructor
  · simp only [liftRight]
    have hzeroL : ∀ i : Fin p, ν' ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ = 0 := by
      intro i; dsimp [ν']; rw [dif_neg (by have := i.isLt; omega)]
    rw [if_pos hzeroL]
    have hright : (fun j : Fin q => ν' ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) = ν := by
      funext j
      dsimp [ν']
      rw [dif_pos (Nat.le_add_right p j.val)]
      congr 1; apply Fin.ext; change p + j.val - p = j.val; omega
    rw [hright, hg.1]
  · intro α hne
    have hzeroL : ∀ i : Fin p, α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ = 0 := by
      by_cases hz : ∀ i : Fin p, α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ = 0
      · exact hz
      · exfalso; simp [liftRight, hz] at hne
    let αR : Monom q := fun j => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
    have hgne : g αR ≠ 0 := by simpa [liftRight, hzeroL, αR] using hne
    rcases hg.2 αR hgne with heq | ⟨i, hpref, hlt⟩
    · left
      funext j
      by_cases hj : p ≤ j.val
      · rw [dif_pos hj]
        have hEq : α j = α ⟨p + (j.val - p), Nat.add_lt_add_left (by have := j.isLt; omega) p⟩ := by
          congr 1; apply Fin.ext; change j.val = p + (j.val - p); omega
        rw [hEq]
        exact congrFun heq ⟨j.val - p, by have := j.isLt; omega⟩
      · rw [dif_neg hj]
        exact hzeroL ⟨j.val, by omega⟩
    · right
      refine ⟨⟨p + i.val, Nat.add_lt_add_left i.isLt p⟩, ?_, ?_⟩
      · intro j hj
        dsimp only []
        by_cases hjp : p ≤ j.val
        · rw [dif_pos hjp]
          have hEq : α j = α ⟨p + (j.val - p), Nat.add_lt_add_left (by have := j.isLt; omega) p⟩ := by
            congr 1; apply Fin.ext; change j.val = p + (j.val - p); omega
          rw [hEq]
          exact hpref ⟨j.val - p, by have := j.isLt; omega⟩ (by change j.val < p + i.val at hj; change j.val - p < i.val; omega)
        · rw [dif_neg hjp]
          exact hzeroL ⟨j.val, by omega⟩
      · dsimp only []
        rw [dif_pos (Nat.le_add_right p i.val)]
        have hsub : (⟨p + i.val - p, by have := i.isLt; omega⟩ : Fin q) = i := by
          apply Fin.ext; change p + i.val - p = i.val; omega
        rw [hsub]
        exact hlt

private theorem finSum_add_split {m n : Nat} (f : Fin (m + n) → Nat) :
    finSum f =
      finSum (m := m) (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      finSum (m := n) (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    change finSum (m := m + n) (fun i => f i.castSucc) + f ⟨m + n, Nat.lt_succ_self (m + n)⟩ =
      finSum (m := m) (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (n + 1))⟩) +
      (finSum (m := n) (fun j => f ⟨m + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) m⟩) +
       f ⟨m + n, Nat.lt_succ_self (m + n)⟩)
    rw [ih (fun i => f i.castSucc), Nat.add_assoc]
    rfl

private theorem part7_prodChern_injective (p q d : Nat) (P : Series (p + q))
    (hdeg : HasDegBound d P) (hzero : substPoly d (prodChernImgs p q) P = seriesZero) :
    P = seriesZero := by
  let lead : Fin (p + q) → Monom (p + q) := fun r j =>
    if r.val < p then
      if j.val ≤ r.val then 1 else 0
    else
      if p ≤ j.val ∧ j.val ≤ r.val then 1 else 0
  apply substPoly_injective_of_lead (prodChernImgs p q) lead
  · intro r
    simp only [prodChernImgs]
    by_cases hr : r.val < p
    · rw [if_pos hr]
      have hl := hasUniqueLead_liftLeft p q (hasUniqueLead_elemSym p ⟨r.val, hr⟩)
      have heq : (fun j : Fin (p + q) =>
          if h : j.val < p then (if (⟨j.val, h⟩ : Fin p).val ≤ r.val then 1 else 0) else 0) =
          lead r := by
        funext j
        dsimp [lead]
        rw [if_pos hr]
        by_cases hj : j.val < p
        · rw [dif_pos hj]
        · rw [dif_neg hj, if_neg (by omega)]
      rwa [heq] at hl
    · rw [if_neg hr]
      have hl := hasUniqueLead_liftRight p q
        (hasUniqueLead_elemSym q ⟨r.val - p, by have := r.isLt; omega⟩)
      have heq : (fun j : Fin (p + q) =>
          if h : p ≤ j.val then (if j.val - p ≤ r.val - p then 1 else 0) else 0) =
          lead r := by
        funext j
        dsimp [lead]
        rw [if_neg hr]
        by_cases hj : p ≤ j.val
        · rw [if_pos hj]
          by_cases hle : j.val ≤ r.val
          · rw [if_pos (by omega), if_pos ⟨hj, hle⟩]
          · rw [if_neg (by omega), if_neg (fun hc => hle hc.2)]
        · rw [if_neg hj, if_neg (fun hc => hj hc.1)]
      rwa [heq] at hl
  · intro β₁ β₂ heq
    -- Split `leadMap` into first `p` coordinates (depends only on `r < p`) and last `q` coordinates (`r ≥ p`).
    have hL : ∀ (β : Monom (p + q)) (i : Fin p),
        finSum (m := p + q) (fun r => β r * lead r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) =
        finSum (m := p) (fun r =>
          β ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right p q)⟩ *
            (if i.val ≤ r.val then 1 else 0)) := by
      intro β i
      rw [finSum_add_split]
      have hR0 : finSum (m := q) (fun j =>
          β ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ *
            lead ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) = 0 := by
        have h0 : ∀ j : Fin q,
            β ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ *
              lead ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ = 0 := by
          intro j
          dsimp [lead]
          rw [if_neg (by omega), if_neg (by have := i.isLt; omega), Nat.mul_zero]
        rw [finSum_congr h0, finSum_zero_nat]
      rw [hR0, Nat.add_zero]
      apply finSum_congr
      intro r
      dsimp [lead]
      rw [if_pos r.isLt]
    have hR : ∀ (β : Monom (p + q)) (j : Fin q),
        finSum (m := p + q) (fun r => β r * lead r ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) =
        finSum (m := q) (fun r =>
          β ⟨p + r.val, Nat.add_lt_add_left r.isLt p⟩ *
            (if j.val ≤ r.val then 1 else 0)) := by
      intro β j
      rw [finSum_add_split]
      have hL0 : finSum (m := p) (fun i =>
          β ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ *
            lead ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
              ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) = 0 := by
        have h0 : ∀ i : Fin p,
            β ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ *
              lead ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
                ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ = 0 := by
          intro i
          dsimp [lead]
          rw [if_pos i.isLt, if_neg (by have := i.isLt; omega), Nat.mul_zero]
        rw [finSum_congr h0, finSum_zero_nat]
      rw [hL0, Nat.zero_add]
      apply finSum_congr
      intro r
      dsimp [lead]
      rw [if_neg (by omega)]
      by_cases hle : j.val ≤ r.val
      · rw [if_pos (by omega), if_pos hle]
      · rw [if_neg (by omega), if_neg hle]
    let β₁L : Monom p := fun i => β₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
    let β₂L : Monom p := fun i => β₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
    let β₁R : Monom q := fun j => β₁ ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
    let β₂R : Monom q := fun j => β₂ ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
    funext idx
    by_cases hidx : idx.val < p
    · let i : Fin p := ⟨idx.val, hidx⟩
      have h1 := congrFun heq ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
      rw [hL β₁ i, hL β₂ i] at h1
      have heq1 := finSum_tail_eq_sub β₁L i
      have heq2 := finSum_tail_eq_sub β₂L i
      have hEqIdx : β₁ idx = β₁L i ∧ β₂ idx = β₂L i := ⟨rfl, rfl⟩
      rw [hEqIdx.1, hEqIdx.2]
      by_cases hi : i.val + 1 < p
      · have hnext := congrFun heq ⟨i.val + 1, Nat.lt_of_lt_of_le hi (Nat.le_add_right p q)⟩
        rw [hL β₁ ⟨i.val + 1, hi⟩, hL β₂ ⟨i.val + 1, hi⟩] at hnext
        rw [if_pos hi] at heq1 heq2
        dsimp [β₁L, β₂L] at heq1 heq2 hnext ⊢
        omega
      · rw [if_neg hi, Nat.add_zero] at heq1 heq2
        dsimp [β₁L, β₂L] at heq1 heq2 ⊢
        omega
    · let j : Fin q := ⟨idx.val - p, by have := idx.isLt; omega⟩
      have hidxEq : idx = ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ := by
        apply Fin.ext; change idx.val = p + (idx.val - p); omega
      have h1 := congrFun heq ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
      rw [hR β₁ j, hR β₂ j] at h1
      have heq1 := finSum_tail_eq_sub β₁R j
      have heq2 := finSum_tail_eq_sub β₂R j
      rw [hidxEq]
      change β₁R j = β₂R j
      by_cases hj : j.val + 1 < q
      · have hnext := congrFun heq ⟨p + (j.val + 1), Nat.add_lt_add_left hj p⟩
        rw [hR β₁ ⟨j.val + 1, hj⟩, hR β₂ ⟨j.val + 1, hj⟩] at hnext
        rw [if_pos hj] at heq1 heq2
        dsimp [β₁R, β₂R] at heq1 heq2 hnext ⊢
        omega
      · rw [if_neg hj, Nat.add_zero] at heq1 heq2
        dsimp [β₁R, β₂R] at heq1 heq2 ⊢
        omega
  · exact hdeg
  · exact hzero

/-! ### Section 7: Parts 6 & 8 — Elementary symmetric splitting & Whitney sum formula -/

private theorem seriesMul_liftLeft_liftRight (p q : Nat) (f : Series p) (g : Series q)
    (α : Monom (p + q)) :
    seriesMul (liftLeft p q f) (liftRight p q g) α =
      f (fun i => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) *
      g (fun j => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) := by
  let β₀ : Monom (p + q) := fun r => if r.val < p then α r else 0
  let γ₀ : Monom (p + q) := fun r => if r.val < p then 0 else α r
  have hsplit : ∀ r : Fin (p + q), β₀ r + γ₀ r = α r := by
    intro r
    dsimp [β₀, γ₀]
    by_cases h : r.val < p <;> simp [h]
  rw [seriesMul_eq_single_of_split hsplit]
  · have hL : liftLeft p q f β₀ =
        f (fun i => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) := by
      simp only [liftLeft]
      have hz : ∀ j : Fin q, β₀ ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ = 0 := by
        intro j; dsimp [β₀]; rw [if_neg (by omega)]
      rw [if_pos hz]
      congr 1; funext i; dsimp [β₀]; rw [if_pos i.isLt]
    have hR : liftRight p q g γ₀ =
        g (fun j => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) := by
      simp only [liftRight]
      have hz : ∀ i : Fin p, γ₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ = 0 := by
        intro i; dsimp [γ₀]; rw [if_pos i.isLt]
      rw [if_pos hz]
      congr 1; funext j; dsimp [γ₀]; rw [if_neg (by omega)]
    rw [hL, hR]
  · intro β γ hsp hne
    by_cases hβR : ∀ j : Fin q, β ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ = 0
    · by_cases hγL : ∀ i : Fin p, γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ = 0
      · exfalso
        have hβEq : β = β₀ := by
          funext r
          dsimp [β₀]
          by_cases hr : r.val < p
          · rw [if_pos hr]
            have h1 := hsp r
            have h2 := hγL ⟨r.val, hr⟩
            have hEq : γ r = 0 := h2
            rw [hEq, Nat.add_zero] at h1
            exact h1
          · rw [if_neg hr]
            have hEq : β r = β ⟨p + (r.val - p), Nat.add_lt_add_left (by have := r.isLt; omega) p⟩ := by
              congr 1; apply Fin.ext; change r.val = p + (r.val - p); omega
            rw [hEq]
            exact hβR ⟨r.val - p, by have := r.isLt; omega⟩
        have hγEq : γ = γ₀ := by
          funext r
          have h1 := hsp r
          have h2 := hsplit r
          have h3 := congrFun hβEq r
          omega
        cases hne with
        | inl h => exact h hβEq
        | inr h => exact h hγEq
      · right; simp [liftRight, hγL]
    · left; simp [liftLeft, hβR]

private theorem part6_elemSym_split (p q k : Nat) (α : Monom (p + q)) :
    elemSym (p + q) k α =
      finSum (m := k + 1) (fun i =>
        seriesMul (liftLeft p q (elemSym p i.val))
          (liftRight p q (elemSym q (k - i.val))) α) := by
  let αL : Monom p := fun i => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
  let αR : Monom q := fun j => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
  have hdegSplit : monomDeg α = monomDeg αL + monomDeg αR := finSum_add_split α
  have hcongr : finSum (m := k + 1) (fun i =>
      seriesMul (liftLeft p q (elemSym p i.val))
        (liftRight p q (elemSym q (k - i.val))) α) =
    finSum (m := k + 1) (fun i => elemSym p i.val αL * elemSym q (k - i.val) αR) := by
    apply finSum_congr
    intro i
    exact seriesMul_liftLeft_liftRight p q (elemSym p i.val) (elemSym q (k - i.val)) α
  rw [hcongr]
  simp only [elemSym]
  by_cases hcond : monomDeg α = k ∧ ∀ r : Fin (p + q), α r ≤ 1
  · rw [if_pos hcond]
    have hLle : ∀ i : Fin p, αL i ≤ 1 := fun i =>
      hcond.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
    have hRle : ∀ j : Fin q, αR j ≤ 1 := fun j =>
      hcond.2 ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
    let i₀ : Fin (k + 1) := ⟨monomDeg αL, by omega⟩
    rw [finSum_single_int i₀]
    · have h1 : monomDeg αL = i₀.val ∧ ∀ i : Fin p, αL i ≤ 1 := ⟨rfl, hLle⟩
      have h2 : monomDeg αR = k - i₀.val ∧ ∀ j : Fin q, αR j ≤ 1 := ⟨by dsimp [i₀]; omega, hRle⟩
      rw [if_pos h1, if_pos h2]
      rfl
    · intro i hi
      have hne : monomDeg αL ≠ i.val := fun h => hi (Fin.ext (by change i.val = monomDeg αL; omega))
      rw [if_neg (fun h => hne h.1), Int.zero_mul]
  · rw [if_neg hcond]
    symm
    apply finSum_eq_zero_int
    intro i
    by_cases h1 : monomDeg αL = i.val ∧ ∀ r : Fin p, αL r ≤ 1
    · by_cases h2 : monomDeg αR = k - i.val ∧ ∀ r : Fin q, αR r ≤ 1
      · exfalso
        apply hcond
        refine ⟨by have := i.isLt; omega, fun r => ?_⟩
        by_cases hr : r.val < p
        · exact h1.2 ⟨r.val, hr⟩
        · have hEq : α r = αR ⟨r.val - p, by have := r.isLt; omega⟩ := by
            dsimp [αR]; congr 1; apply Fin.ext; change r.val = p + (r.val - p); omega
          rw [hEq]
          exact h2.2 ⟨r.val - p, by have := r.isLt; omega⟩
      · rw [if_neg h2, Int.mul_zero]
    · rw [if_neg h1, Int.zero_mul]

private theorem seriesMul_one_left {n : Nat} (g : Series n) (α : Monom n) :
    seriesMul seriesOne g α = g α := by
  rw [seriesMul_eq_single_of_split (β₀ := fun _ => 0) (γ₀ := α) (fun _ => Nat.zero_add _)]
  · have h1 : seriesOne (n := n) (fun _ => 0) = 1 := by
      simp [seriesOne, monomDeg, finSum_zero_nat]
    rw [h1, Int.one_mul]
  · intro β γ hsp hne
    by_cases hβ0 : monomDeg β = 0
    · exfalso
      have hβz : β = fun _ => 0 := funext (fun i => (finSum_nat_eq_zero_iff β).mp hβ0 i)
      have hγEq : γ = α := funext (fun i => by have := hsp i; have := congrFun hβz i; omega)
      cases hne with
      | inl h => exact h hβz
      | inr h => exact h hγEq
    · left; simp [seriesOne, hβ0]

private theorem seriesMul_one_right {n : Nat} (f : Series n) (α : Monom n) :
    seriesMul f seriesOne α = f α := by
  rw [seriesMul_eq_single_of_split (β₀ := α) (γ₀ := fun _ => 0) (fun _ => Nat.add_zero _)]
  · have h1 : seriesOne (n := n) (fun _ => 0) = 1 := by
      simp [seriesOne, monomDeg, finSum_zero_nat]
    rw [h1, Int.mul_one]
  · intro β γ hsp hne
    by_cases hγ0 : monomDeg γ = 0
    · exfalso
      have hγz : γ = fun _ => 0 := funext (fun i => (finSum_nat_eq_zero_iff γ).mp hγ0 i)
      have hβEq : β = α := funext (fun i => by have := hsp i; have := congrFun hγz i; omega)
      cases hne with
      | inl h => exact h hβEq
      | inr h => exact h hγz
    · right; simp [seriesOne, hγ0]

private theorem seriesMonomProd_congr :
    ∀ {m n : Nat} {imgs : Fin m → Series n} {β₁ β₂ : Monom m},
      (∀ r, β₁ r = β₂ r) → seriesMonomProd imgs β₁ = seriesMonomProd imgs β₂ := by
  intro m n imgs β₁ β₂ h
  have : β₁ = β₂ := funext h
  rw [this]

private theorem seriesMonomProd_zero :
    ∀ {m n : Nat} (imgs : Fin m → Series n),
      seriesMonomProd imgs (fun _ => 0) = seriesOne
  | 0, _, _ => rfl
  | _ + 1, _, imgs => by
    simp only [seriesMonomProd, seriesPow]
    rw [seriesMonomProd_zero (fun i => imgs i.castSucc)]
    funext α
    exact seriesMul_one_right seriesOne α

private theorem seriesMonomProd_single :
    ∀ {m n : Nat} (imgs : Fin m → Series n) (idx : Fin m),
      seriesMonomProd imgs (fun r => if r.val = idx.val then 1 else 0) = imgs idx
  | 0, _, _, idx => Fin.elim0 idx
  | m + 1, _, imgs, idx => by
    simp only [seriesMonomProd]
    by_cases h : idx.val < m
    · have hne : ¬ (m = idx.val) := by omega
      rw [if_neg hne]
      simp only [seriesPow]
      have hsub := seriesMonomProd_single (fun i => imgs i.castSucc) ⟨idx.val, h⟩
      have harg : (fun i : Fin m => if i.castSucc.val = idx.val then 1 else 0) =
          (fun i : Fin m => if i.val = (⟨idx.val, h⟩ : Fin m).val then 1 else 0) := rfl
      rw [harg, hsub]
      funext α
      rw [seriesMul_one_right]
      rfl
    · have hidx : idx = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; change idx.val = m; have := idx.isLt; omega
      subst hidx
      rw [if_pos rfl]
      have hzero : (fun i : Fin m => if i.castSucc.val = m then 1 else 0) = fun _ => 0 := by
        funext i; rw [if_neg (by change i.val ≠ m; have := i.isLt; omega)]
      rw [hzero, seriesMonomProd_zero]
      simp only [seriesPow]
      funext α
      rw [seriesMul_one_left, seriesMul_one_left]

private theorem seriesMonomProd_pair :
    ∀ {m n : Nat} (imgs : Fin m → Series n) (i j : Fin m), i.val < j.val →
      seriesMonomProd imgs (fun r => if r.val = i.val ∨ r.val = j.val then 1 else 0) =
        seriesMul (imgs i) (imgs j)
  | 0, _, _, i, _, _ => Fin.elim0 i
  | m + 1, _, imgs, i, j, hij => by
    simp only [seriesMonomProd]
    by_cases hj : j.val < m
    · have hi : i.val < m := Nat.lt_trans hij hj
      have hne : ¬ (m = i.val ∨ m = j.val) := by omega
      rw [if_neg hne]
      simp only [seriesPow]
      have hsub := seriesMonomProd_pair (fun r => imgs r.castSucc) ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      have harg : (fun r : Fin m => if r.castSucc.val = i.val ∨ r.castSucc.val = j.val then 1 else 0) =
          (fun r : Fin m => if r.val = (⟨i.val, hi⟩ : Fin m).val ∨ r.val = (⟨j.val, hj⟩ : Fin m).val then 1 else 0) := rfl
      rw [harg, hsub]
      funext α
      rw [seriesMul_one_right]
      rfl
    · have hjEq : j = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; change j.val = m; have := j.isLt; omega
      subst hjEq
      have hi : i.val < m := hij
      rw [if_pos (Or.inr rfl)]
      have harg : (fun r : Fin m => if r.castSucc.val = i.val ∨ r.castSucc.val = m then 1 else 0) =
          (fun r : Fin m => if r.val = (⟨i.val, hi⟩ : Fin m).val then 1 else 0) := by
        funext r
        have hne : r.castSucc.val ≠ m := by change r.val ≠ m; have := r.isLt; omega
        by_cases hr : r.val = i.val
        · rw [if_pos (Or.inl (by change r.val = i.val; exact hr)), if_pos hr]
        · rw [if_neg (fun h => by cases h with | inl h1 => exact hr h1 | inr h2 => exact hne h2), if_neg hr]
      rw [harg, seriesMonomProd_single]
      simp only [seriesPow]
      funext α
      apply seriesMul_congr (fun _ => rfl) (fun β => seriesMul_one_left _ β)

private theorem elemSym_zero_eq_one (n : Nat) : elemSym n 0 = seriesOne := by
  funext α
  simp only [elemSym, seriesOne]
  by_cases h0 : monomDeg α = 0
  · have hle : ∀ j : Fin n, α j ≤ 1 := by
      intro j
      have := (finSum_nat_eq_zero_iff α).mp h0 j
      omega
    rw [if_pos ⟨h0, hle⟩, if_pos h0]
  · rw [if_neg (fun h => h0 h.1), if_neg h0]

private theorem elemSym_gt_zero {n k : Nat} (hk : n < k) (α : Monom n) :
    elemSym n k α = 0 := by
  simp only [elemSym]
  apply if_neg
  intro ⟨hdeg, hle⟩
  have hbound : ∀ {m : Nat} (f : Fin m → Nat), (∀ i, f i ≤ 1) → finSum f ≤ m := by
    intro m
    induction m with
    | zero => intro _ _; exact Nat.le_refl 0
    | succ m ih =>
      intro f hf
      simp only [finSum]
      have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 := hf ⟨m, Nat.lt_succ_self m⟩
      omega
  have := hbound α hle
  unfold monomDeg at hdeg
  omega

private theorem liftLeft_one (p q : Nat) : liftLeft p q seriesOne = seriesOne := by
  funext α
  simp only [liftLeft, seriesOne]
  have hsplit : monomDeg α =
      monomDeg (fun i : Fin p => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) +
      monomDeg (fun j : Fin q => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) :=
    finSum_add_split α
  by_cases hR : ∀ j : Fin q, α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ = 0
  · rw [if_pos hR]
    have hRdeg : monomDeg (fun j : Fin q => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) = 0 :=
      (finSum_nat_eq_zero_iff _).mpr hR
    by_cases hL : monomDeg (fun i : Fin p => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) = 0
    · rw [if_pos hL, if_pos (by omega)]
    · rw [if_neg hL, if_neg (by omega)]
  · rw [if_neg hR]
    have hRne : monomDeg (fun j : Fin q => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) ≠ 0 :=
      fun h => hR ((finSum_nat_eq_zero_iff _).mp h)
    rw [if_neg (by omega)]

private theorem liftRight_one (p q : Nat) : liftRight p q seriesOne = seriesOne := by
  funext α
  simp only [liftRight, seriesOne]
  have hsplit : monomDeg α =
      monomDeg (fun i : Fin p => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) +
      monomDeg (fun j : Fin q => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) :=
    finSum_add_split α
  by_cases hL : ∀ i : Fin p, α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ = 0
  · rw [if_pos hL]
    have hLdeg : monomDeg (fun i : Fin p => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) = 0 :=
      (finSum_nat_eq_zero_iff _).mpr hL
    by_cases hR : monomDeg (fun j : Fin q => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) = 0
    · rw [if_pos hR, if_pos (by omega)]
    · rw [if_neg hR, if_neg (by omega)]
  · rw [if_neg hL]
    have hLne : monomDeg (fun i : Fin p => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) ≠ 0 :=
      fun h => hL ((finSum_nat_eq_zero_iff _).mp h)
    rw [if_neg (by omega)]

private theorem sumBoundedMonoms_congr :
    ∀ {m : Nat} (d : Nat) {F G : Monom m → Int},
      (∀ β, monomDeg β ≤ d → F β = G β) →
      sumBoundedMonoms d F = sumBoundedMonoms d G
  | 0, _, _, _, h => h Fin.elim0 (Nat.zero_le _)
  | _ + 1, d, _, _, h => by
    simp only [sumBoundedMonoms]
    apply finSum_congr
    intro a
    apply sumBoundedMonoms_congr
    intro β hβ
    apply h
    rw [monomDeg_snoc]; have := a.isLt; omega

private theorem sumBoundedMonoms_add :
    ∀ {m : Nat} (d : Nat) (F G : Monom m → Int),
      sumBoundedMonoms d (fun β => F β + G β) =
        sumBoundedMonoms d F + sumBoundedMonoms d G
  | 0, _, _, _ => rfl
  | _ + 1, d, F, G => by
    simp only [sumBoundedMonoms]
    rw [← finSum_add_int]
    apply finSum_congr
    intro a
    exact sumBoundedMonoms_add (d - a.val) (fun β => F (snoc β a.val)) (fun β => G (snoc β a.val))

private theorem sumBoundedMonoms_sub :
    ∀ {m : Nat} (d : Nat) (F G : Monom m → Int),
      sumBoundedMonoms d (fun β => F β - G β) =
        sumBoundedMonoms d F - sumBoundedMonoms d G
  | 0, _, _, _ => rfl
  | _ + 1, d, F, G => by
    have hsub : ∀ {r : Nat} (A B : Fin r → Int),
        finSum (fun i => A i - B i) = finSum A - finSum B := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r ih =>
        intro A B
        simp only [finSum, ih (fun i => A i.castSucc) (fun i => B i.castSucc)]
        omega
    simp only [sumBoundedMonoms]
    rw [← hsub]
    apply finSum_congr
    intro a
    exact sumBoundedMonoms_sub (d - a.val) (fun β => F (snoc β a.val)) (fun β => G (snoc β a.val))

private theorem sumBoundedMonoms_finSum :
    ∀ {m r : Nat} (d : Nat) (F : Fin r → Monom m → Int),
      sumBoundedMonoms d (fun β => finSum (fun i => F i β)) =
        finSum (fun i => sumBoundedMonoms d (F i))
  | _, 0, d, _ => sumBoundedMonoms_zero d (fun _ => 0) (fun _ _ => rfl)
  | m, r + 1, d, F => by
    simp only [finSum]
    rw [sumBoundedMonoms_add, sumBoundedMonoms_finSum d (fun i => F i.castSucc)]

private theorem sumBoundedMonoms_deg_invar :
    ∀ {m : Nat} {d₁ d₂ : Nat} (F : Monom m → Int),
      d₁ ≤ d₂ → (∀ β : Monom m, monomDeg β > d₁ → F β = 0) →
      sumBoundedMonoms d₂ F = sumBoundedMonoms d₁ F
  | 0, _, _, _, _, _ => rfl
  | _ + 1, d₁, d₂, F, hle, hvan => by
    simp only [sumBoundedMonoms]
    have htrunc : ∀ (u v : Nat) (huv : u ≤ v) (G : Nat → Int),
        (∀ a, a > u → G a = 0) →
        finSum (m := v + 1) (fun a => G a.val) = finSum (m := u + 1) (fun a => G a.val) := by
      intro u v huv G hG
      induction v with
      | zero =>
        have : u = 0 := by omega
        subst this; rfl
      | succ v' ih =>
        by_cases h : u ≤ v'
        · change finSum (m := v' + 1) (fun a => G a.val) + G (v' + 1) = _
          rw [hG (v' + 1) (by omega), Int.add_zero]
          exact ih h
        · have : u = v' + 1 := by omega
          subst this; rfl
    have hstep1 : finSum (m := d₂ + 1) (fun a => sumBoundedMonoms (d₂ - a.val) (fun β => F (snoc β a.val))) =
        finSum (m := d₁ + 1) (fun a => sumBoundedMonoms (d₂ - a.val) (fun β => F (snoc β a.val))) :=
      htrunc d₁ d₂ hle (fun a => sumBoundedMonoms (d₂ - a) (fun β => F (snoc β a))) (fun a ha => by
        apply sumBoundedMonoms_zero
        intro β _
        apply hvan
        rw [monomDeg_snoc]; omega)
    rw [hstep1]
    apply finSum_congr
    intro a
    have ha : a.val ≤ d₁ := by have := a.isLt; omega
    exact sumBoundedMonoms_deg_invar (fun β => F (snoc β a.val)) (by omega) (fun β hβ => by
      apply hvan
      rw [monomDeg_snoc]; omega)

private theorem finSum_indicator_single {m : Nat} (i₀ : Fin m) :
    finSum (m := m) (fun r => if r.val = i₀.val then (1 : Nat) else 0) = 1 := by
  induction m with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    simp only [finSum]
    by_cases h : i₀.val < m
    · rw [if_neg (by omega), Nat.add_zero]
      exact ih ⟨i₀.val, h⟩
    · have hi : i₀ = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; change i₀.val = m; have := i₀.isLt; omega
      subst hi
      rw [if_pos rfl]
      have hz : finSum (m := m) (fun r : Fin m => if r.castSucc.val = m then (1 : Nat) else 0) = 0 := by
        rw [finSum_congr (fun r : Fin m => if_neg (by change r.val ≠ m; have := r.isLt; omega)), finSum_zero_nat]
      rw [hz, Nat.zero_add]

private theorem finSum_indicator_pair {m : Nat} (i₀ j₀ : Fin m) (hne : i₀.val ≠ j₀.val) :
    finSum (m := m) (fun r => if r.val = i₀.val ∨ r.val = j₀.val then (1 : Nat) else 0) = 2 := by
  have hsplit : ∀ r : Fin m,
      (if r.val = i₀.val ∨ r.val = j₀.val then (1 : Nat) else 0) =
      (if r.val = i₀.val then (1 : Nat) else 0) + (if r.val = j₀.val then (1 : Nat) else 0) := by
    intro r
    by_cases hi : r.val = i₀.val
    · have hj : r.val ≠ j₀.val := by omega
      rw [if_pos (Or.inl hi), if_pos hi, if_neg hj]
    · by_cases hj : r.val = j₀.val
      · rw [if_pos (Or.inr hj), if_neg hi, if_pos hj]
      · rw [if_neg (fun h => by cases h with | inl h1 => exact hi h1 | inr h2 => exact hj h2), if_neg hi, if_neg hj]
  have hadd : ∀ {r : Nat} (f g : Fin r → Nat),
      finSum (fun x => f x + g x) = finSum f + finSum g := by
    intro r
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro f g
      simp only [finSum, ih (fun x => f x.castSucc) (fun x => g x.castSucc)]
      omega
  rw [finSum_congr hsplit, hadd, finSum_indicator_single i₀, finSum_indicator_single j₀]

/-- The single-term indicator in `whitneyPoly p q k` corresponding to splitting `k = i + (k - i)`. -/
private def whitneyTerm (p q k i : Nat) : Series (p + q) :=
  fun β =>
    if i ≤ p ∧ k - i ≤ q ∧ i ≤ k ∧
      ((i = 0 ∧ k - i = 0 ∧ monomDeg β = 0) ∨
       (1 ≤ i ∧ k - i = 0 ∧ ∀ r : Fin (p + q), β r = if r.val = i - 1 then 1 else 0) ∨
       (i = 0 ∧ 1 ≤ k - i ∧ ∀ r : Fin (p + q), β r = if r.val = p + (k - i - 1) then 1 else 0) ∨
       (1 ≤ i ∧ 1 ≤ k - i ∧
         ∀ r : Fin (p + q), β r = if r.val = i - 1 ∨ r.val = p + (k - i - 1) then 1 else 0))
    then 1 else 0

private theorem part8_whitney_sum (p q k : Nat) (_hk : k ≤ p + q) :
    HasDegBound 2 (whitneyPoly p q k) ∧
    substPoly 2 (prodChernImgs p q) (whitneyPoly p q k) = elemSym (p + q) k ∧
    ∀ (d : Nat) (P : Series (p + q)),
      HasDegBound d P →
      substPoly d (prodChernImgs p q) P = elemSym (p + q) k →
      P = whitneyPoly p q k := by
  have hDeg2 : HasDegBound 2 (whitneyPoly p q k) := by
    intro β hgt
    simp only [whitneyPoly]
    apply if_neg
    intro h
    rcases h with ⟨_, h0⟩ | ⟨i, _, hi⟩ | ⟨j, _, hj⟩ | ⟨i, j, _, hij⟩
    · omega
    · have h1 : monomDeg β = 1 := by
        unfold monomDeg
        rw [finSum_congr hi]
        exact finSum_indicator_single ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
      omega
    · have h1 : monomDeg β = 1 := by
        unfold monomDeg
        rw [finSum_congr hj]
        exact finSum_indicator_single ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
      omega
    · have h2 : monomDeg β = 2 := by
        unfold monomDeg
        rw [finSum_congr hij]
        exact finSum_indicator_pair
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩
          ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩
          (by change i.val ≠ p + j.val; have := i.isLt; omega)
      omega
  have hSubst : substPoly 2 (prodChernImgs p q) (whitneyPoly p q k) = elemSym (p + q) k := by
    -- Express `whitneyPoly p q k β` as `finSum (m := k + 1) (fun i => whitneyTerm p q k i.val β)`.
    have hdecomp : ∀ β : Monom (p + q),
        whitneyPoly p q k β = finSum (m := k + 1) (fun i => whitneyTerm p q k i.val β) := by
      intro β
      -- Uniqueness of `i` among nonzero `whitneyTerm p q k i.val β`.
      have hterm_degL : ∀ (i : Fin (k + 1)), whitneyTerm p q k i.val β ≠ 0 →
          (if i.val = 0 then ∀ r : Fin p, β ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right p q)⟩ = 0
           else ∃ hiLt : i.val - 1 < p + q, β ⟨i.val - 1, hiLt⟩ = 1 ∧
             ∀ r : Fin p, r.val ≠ i.val - 1 → β ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right p q)⟩ = 0) := by
        intro i hi
        have hc : i.val ≤ p ∧ k - i.val ≤ q ∧ i.val ≤ k ∧
            ((i.val = 0 ∧ k - i.val = 0 ∧ monomDeg β = 0) ∨
             (1 ≤ i.val ∧ k - i.val = 0 ∧ ∀ r : Fin (p + q), β r = if r.val = i.val - 1 then 1 else 0) ∨
             (i.val = 0 ∧ 1 ≤ k - i.val ∧ ∀ r : Fin (p + q), β r = if r.val = p + (k - i.val - 1) then 1 else 0) ∨
             (1 ≤ i.val ∧ 1 ≤ k - i.val ∧
               ∀ r : Fin (p + q), β r = if r.val = i.val - 1 ∨ r.val = p + (k - i.val - 1) then 1 else 0)) := by
          dsimp only [whitneyTerm] at hi
          split at hi
          · assumption
          · exact False.elim (hi rfl)
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0]
          intro r
          rcases hc.2.2.2 with ⟨_, _, h0⟩ | ⟨h1, _, _⟩ | ⟨_, _, hβ⟩ | ⟨h1, _, _⟩
          · exact (finSum_nat_eq_zero_iff β).mp h0 _
          · omega
          · rw [hβ]; rw [if_neg (by change r.val ≠ p + (k - i.val - 1); have := r.isLt; omega)]
          · omega
        · rw [if_neg hi0]
          rcases hc.2.2.2 with ⟨h0, _, _⟩ | ⟨_, _, hβ⟩ | ⟨h0, _, _⟩ | ⟨_, _, hβ⟩
          · omega
          · refine ⟨by have := hc.1; omega, by rw [hβ]; simp, fun r hr => by rw [hβ]; rw [if_neg hr]⟩
          · omega
          · refine ⟨by have := hc.1; omega, by rw [hβ]; simp, fun r hr => by
              rw [hβ]; rw [if_neg (by intro h; rcases h with h1 | h2; exact hr h1; change r.val = p + (k - i.val - 1) at h2; have := r.isLt; omega)]⟩
      have huniq_i : ∀ i₁ i₂ : Fin (k + 1),
          whitneyTerm p q k i₁.val β ≠ 0 → whitneyTerm p q k i₂.val β ≠ 0 → i₁ = i₂ := by
        intro i₁ i₂ h1 h2
        have d1 := hterm_degL i₁ h1
        have d2 := hterm_degL i₂ h2
        apply Fin.ext
        by_cases h01 : i₁.val = 0
        · by_cases h02 : i₂.val = 0
          · omega
          · exfalso
            rw [if_pos h01] at d1
            rw [if_neg h02] at d2
            have hi2p : i₂.val ≤ p := by
              by_cases h : i₂.val ≤ p
              · exact h
              · exfalso; simp [whitneyTerm, h] at h2
            obtain ⟨_, ho, _⟩ := d2
            have hz := d1 ⟨i₂.val - 1, by omega⟩
            rw [hz] at ho
            exact Nat.zero_ne_one ho
        · by_cases h02 : i₂.val = 0
          · exfalso
            rw [if_neg h01] at d1
            rw [if_pos h02] at d2
            have hi1p : i₁.val ≤ p := by
              by_cases h : i₁.val ≤ p
              · exact h
              · exfalso; simp [whitneyTerm, h] at h1
            obtain ⟨_, ho, _⟩ := d1
            have hz := d2 ⟨i₁.val - 1, by omega⟩
            rw [hz] at ho
            exact Nat.zero_ne_one ho
          · rw [if_neg h01] at d1
            rw [if_neg h02] at d2
            have hi1p : i₁.val ≤ p := by
              by_cases h : i₁.val ≤ p
              · exact h
              · exfalso; simp [whitneyTerm, h] at h1
            by_cases heq : i₁.val - 1 = i₂.val - 1
            · omega
            · exfalso
              obtain ⟨_, ho, _⟩ := d1
              obtain ⟨_, _, hzall⟩ := d2
              have hz := hzall ⟨i₁.val - 1, by omega⟩ heq
              rw [hz] at ho
              exact Nat.zero_ne_one ho
      by_cases hw :
          (k = 0 ∧ monomDeg β = 0) ∨
          (∃ i : Fin p, i.val + 1 = k ∧
            ∀ r : Fin (p + q), β r = if r.val = i.val then 1 else 0) ∨
          (∃ j : Fin q, j.val + 1 = k ∧
            ∀ r : Fin (p + q), β r = if r.val = p + j.val then 1 else 0) ∨
          (∃ (i : Fin p) (j : Fin q), (i.val + 1) + (j.val + 1) = k ∧
            ∀ r : Fin (p + q), β r = if r.val = i.val ∨ r.val = p + j.val then 1 else 0)
      · have hwp : whitneyPoly p q k β = 1 := by simp only [whitneyPoly]; rw [if_pos hw]
        rw [hwp]
        have hex_i : ∃ i₀ : Fin (k + 1), whitneyTerm p q k i₀.val β = 1 := by
          rcases hw with ⟨hk0, hdeg0⟩ | ⟨i, hik, hβ⟩ | ⟨j, hjk, hβ⟩ | ⟨i, j, hijk, hβ⟩
          · refine ⟨⟨0, Nat.zero_lt_succ k⟩, ?_⟩
            dsimp only [whitneyTerm]
            rw [if_pos ⟨Nat.zero_le p, by omega, Nat.zero_le k, Or.inl ⟨rfl, by omega, hdeg0⟩⟩]
          · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
            dsimp only [whitneyTerm]
            have hip : k ≤ p := by have := i.isLt; omega
            have hsub : k - 1 = i.val := by omega
            rw [if_pos ⟨hip, by omega, Nat.le_refl k, Or.inr (Or.inl ⟨by omega, by omega, by simpa [hsub] using hβ⟩)⟩]
          · refine ⟨⟨0, Nat.zero_lt_succ k⟩, ?_⟩
            dsimp only [whitneyTerm]
            have hjq : k ≤ q := by have := j.isLt; omega
            have hsub : k - 0 - 1 = j.val := by omega
            have hβ' : ∀ r : Fin (p + q), β r = if r.val = p + (k - 0 - 1) then 1 else 0 := by
              intro r; rw [hsub]; exact hβ r
            rw [if_pos ⟨Nat.zero_le p, by omega, Nat.zero_le k,
              Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hβ'⟩))⟩]
          · refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
            simp only [whitneyTerm]
            have hip : i.val + 1 ≤ p := i.isLt
            have hjq : k - (i.val + 1) ≤ q := by have := j.isLt; omega
            have hsub1 : i.val + 1 - 1 = i.val := by omega
            have hsub2 : k - (i.val + 1) - 1 = j.val := by omega
            rw [if_pos ⟨hip, hjq, by omega,
              Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by simpa [hsub1, hsub2] using hβ⟩))⟩]
        obtain ⟨i₀, hi₀⟩ := hex_i
        symm
        rw [finSum_single_int i₀]
        · exact hi₀
        · intro i hi
          by_cases hz : whitneyTerm p q k i.val β = 0
          · exact hz
          · exfalso
            exact hi (huniq_i i i₀ hz (by rw [hi₀]; decide))
      · have hwp : whitneyPoly p q k β = 0 := by simp only [whitneyPoly]; rw [if_neg hw]
        rw [hwp]
        symm
        apply finSum_eq_zero_int
        intro i
        simp only [whitneyTerm]
        apply if_neg
        intro ⟨hip, hjq, hik, hcases⟩
        apply hw
        rcases hcases with ⟨hi0, hki0, hdeg0⟩ | ⟨hi1, hki0, hβ⟩ | ⟨hi0, hki1, hβ⟩ | ⟨hi1, hki1, hβ⟩
        · exact Or.inl ⟨by omega, hdeg0⟩
        · exact Or.inr (Or.inl ⟨⟨i.val - 1, by omega⟩, by change i.val - 1 + 1 = k; omega, hβ⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨k - i.val - 1, by omega⟩, by change k - i.val - 1 + 1 = k; omega, hβ⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, ⟨k - i.val - 1, by omega⟩,
            by change (i.val - 1 + 1) + (k - i.val - 1 + 1) = k; omega, hβ⟩))
    -- Now evaluate `substPoly 2 (prodChernImgs p q) (whitneyPoly p q k) α` term by term!
    funext α
    rw [part6_elemSym_split p q k α]
    unfold substPoly
    have hmul : ∀ β : Monom (p + q),
        whitneyPoly p q k β * seriesMonomProd (prodChernImgs p q) β α =
        finSum (m := k + 1) (fun i =>
          whitneyTerm p q k i.val β * seriesMonomProd (prodChernImgs p q) β α) := by
      intro β
      rw [hdecomp β, finSum_mul_right_int]
    rw [sumBoundedMonoms_congr 2 (fun β _ => hmul β), sumBoundedMonoms_finSum]
    apply finSum_congr
    intro i
    have hik : i.val ≤ k := by have := i.isLt; omega
    by_cases hrange : i.val ≤ p ∧ k - i.val ≤ q
    · by_cases hi0 : i.val = 0
      · by_cases hj0 : k - i.val = 0
        · -- `(0, 0)` case: `β₀ = 0`
          let β₀ : Monom (p + q) := fun _ => 0
          rw [sumBoundedMonoms_single 2 β₀]
          · have hwt : whitneyTerm p q k i.val β₀ = 1 := by
              simp only [whitneyTerm]
              rw [if_pos ⟨hrange.1, hrange.2, hik, Or.inl ⟨hi0, hj0, by simp [β₀, monomDeg, finSum_zero_nat]⟩⟩]
            rw [hwt, Int.one_mul, seriesMonomProd_zero, hj0, hi0,
              elemSym_zero_eq_one, elemSym_zero_eq_one, liftLeft_one, liftRight_one,
              seriesMul_one_left]
          · simp [β₀, monomDeg, finSum_zero_nat]
          · intro β _ hne
            have hdegne : monomDeg β ≠ 0 := by
              intro h0
              exact hne (funext (fun r => (finSum_nat_eq_zero_iff β).mp h0 r))
            have hwt0 : whitneyTerm p q k i.val β = 0 := by
              simp only [whitneyTerm]
              apply if_neg
              intro ⟨_, _, _, hc⟩
              rcases hc with ⟨_, _, h0⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _, _⟩
              · exact hdegne h0
              · omega
              · omega
              · omega
            rw [hwt0, Int.zero_mul]
        · -- `(0, j ≥ 1)` case: `β₀ = e_{p + (k - i - 1)}`
          let jIdx : Fin q := ⟨k - i.val - 1, by omega⟩
          let idx : Fin (p + q) := ⟨p + jIdx.val, Nat.add_lt_add_left jIdx.isLt p⟩
          let β₀ : Monom (p + q) := fun r => if r.val = idx.val then 1 else 0
          rw [sumBoundedMonoms_single 2 β₀]
          · have hwt : whitneyTerm p q k i.val β₀ = 1 := by
              simp only [whitneyTerm]
              rw [if_pos ⟨hrange.1, hrange.2, hik, Or.inr (Or.inr (Or.inl ⟨hi0, by omega, fun _ => rfl⟩))⟩]
            rw [hwt, Int.one_mul, seriesMonomProd_single, hi0, elemSym_zero_eq_one, liftLeft_one,
              seriesMul_one_left]
            simp only [prodChernImgs, idx]
            rw [if_neg (by omega)]
            have harg : p + jIdx.val - p + 1 = k - 0 := by dsimp [jIdx]; omega
            rw [harg]
          · have h1 : monomDeg β₀ = 1 := finSum_indicator_single idx
            omega
          · intro β _ hne
            have hwt0 : whitneyTerm p q k i.val β = 0 := by
              simp only [whitneyTerm]
              apply if_neg
              intro ⟨_, _, _, hc⟩
              rcases hc with ⟨_, h0, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, hβ⟩ | ⟨h1, _, _⟩
              · exact hj0 h0
              · omega
              · exact hne (funext hβ)
              · omega
            rw [hwt0, Int.zero_mul]
      · by_cases hj0 : k - i.val = 0
        · -- `(i ≥ 1, 0)` case: `β₀ = e_{i - 1}`
          let iIdx : Fin p := ⟨i.val - 1, by omega⟩
          let idx : Fin (p + q) := ⟨iIdx.val, Nat.lt_of_lt_of_le iIdx.isLt (Nat.le_add_right p q)⟩
          let β₀ : Monom (p + q) := fun r => if r.val = idx.val then 1 else 0
          rw [sumBoundedMonoms_single 2 β₀]
          · have hwt : whitneyTerm p q k i.val β₀ = 1 := by
              simp only [whitneyTerm]
              rw [if_pos ⟨hrange.1, hrange.2, hik, Or.inr (Or.inl ⟨by omega, hj0, fun _ => rfl⟩)⟩]
            rw [hwt, Int.one_mul, seriesMonomProd_single, hj0, elemSym_zero_eq_one, liftRight_one,
              seriesMul_one_right]
            simp only [prodChernImgs, idx]
            rw [if_pos iIdx.isLt]
            have harg : iIdx.val + 1 = i.val := by dsimp [iIdx]; omega
            rw [harg]
          · have h1 : monomDeg β₀ = 1 := finSum_indicator_single idx
            omega
          · intro β _ hne
            have hwt0 : whitneyTerm p q k i.val β = 0 := by
              simp only [whitneyTerm]
              apply if_neg
              intro ⟨_, _, _, hc⟩
              rcases hc with ⟨h0, _, _⟩ | ⟨_, _, hβ⟩ | ⟨h0, _, _⟩ | ⟨_, h1, _⟩
              · exact hi0 h0
              · exact hne (funext hβ)
              · exact hi0 h0
              · omega
            rw [hwt0, Int.zero_mul]
        · -- `(i ≥ 1, j ≥ 1)` case: `β₀ = e_{i - 1} + e_{p + (k - i - 1)}`
          let iIdx : Fin p := ⟨i.val - 1, by omega⟩
          let jIdx : Fin q := ⟨k - i.val - 1, by omega⟩
          let idx1 : Fin (p + q) := ⟨iIdx.val, Nat.lt_of_lt_of_le iIdx.isLt (Nat.le_add_right p q)⟩
          let idx2 : Fin (p + q) := ⟨p + jIdx.val, Nat.add_lt_add_left jIdx.isLt p⟩
          let β₀ : Monom (p + q) := fun r => if r.val = idx1.val ∨ r.val = idx2.val then 1 else 0
          rw [sumBoundedMonoms_single 2 β₀]
          · have hwt : whitneyTerm p q k i.val β₀ = 1 := by
              simp only [whitneyTerm]
              rw [if_pos ⟨hrange.1, hrange.2, hik, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun _ => rfl⟩))⟩]
            rw [hwt, Int.one_mul, seriesMonomProd_pair (prodChernImgs p q) idx1 idx2 (by dsimp [idx1, idx2]; have := iIdx.isLt; omega)]
            simp only [prodChernImgs, idx1, idx2]
            rw [if_pos iIdx.isLt, if_neg (by omega)]
            have harg1 : iIdx.val + 1 = i.val := by dsimp [iIdx]; omega
            have harg2 : p + jIdx.val - p + 1 = k - i.val := by dsimp [jIdx]; omega
            rw [harg1, harg2]
          · have h2 : monomDeg β₀ = 2 :=
              finSum_indicator_pair idx1 idx2 (by dsimp [idx1, idx2]; have := iIdx.isLt; omega)
            omega
          · intro β _ hne
            have hwt0 : whitneyTerm p q k i.val β = 0 := by
              simp only [whitneyTerm]
              apply if_neg
              intro ⟨_, _, _, hc⟩
              rcases hc with ⟨h0, _, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, hβ⟩
              · exact hi0 h0
              · exact hj0 h0
              · exact hi0 h0
              · exact hne (funext hβ)
            rw [hwt0, Int.zero_mul]
    · -- Out of range (`i > p` or `k - i > q`): both sides are `0`.
      have hL : sumBoundedMonoms 2 (fun β => whitneyTerm p q k i.val β *
          seriesMonomProd (prodChernImgs p q) β α) = 0 := by
        apply sumBoundedMonoms_zero
        intro β _
        have hwt0 : whitneyTerm p q k i.val β = 0 := by
          simp only [whitneyTerm]
          apply if_neg
          intro h
          exact hrange ⟨h.1, h.2.1⟩
        rw [hwt0, Int.zero_mul]
      rw [hL, seriesMul_liftLeft_liftRight]
      by_cases hip : i.val ≤ p
      · have hgt : q < k - i.val := by omega
        rw [elemSym_gt_zero hgt, Int.mul_zero]
      · have hgt : p < i.val := by omega
        rw [elemSym_gt_zero hgt, Int.zero_mul]
  refine ⟨hDeg2, hSubst, ?_⟩
  -- Uniqueness via Part 7 (`part7_prodChern_injective`).
  intro d P hdegP hsubstP
  let D := max d 2
  have hleD1 : d ≤ D := Nat.le_max_left d 2
  have hleD2 : 2 ≤ D := Nat.le_max_right d 2
  have hP_D : substPoly D (prodChernImgs p q) P = elemSym (p + q) k := by
    rw [← hsubstP]
    funext α
    unfold substPoly
    exact sumBoundedMonoms_deg_invar _ hleD1 (fun β hβ => by rw [hdegP β hβ, Int.zero_mul])
  have hW_D : substPoly D (prodChernImgs p q) (whitneyPoly p q k) = elemSym (p + q) k := by
    rw [← hSubst]
    funext α
    unfold substPoly
    exact sumBoundedMonoms_deg_invar _ hleD2 (fun β hβ => by rw [hDeg2 β hβ, Int.zero_mul])
  let diff : Series (p + q) := fun β => P β - whitneyPoly p q k β
  have hdegDiff : HasDegBound D diff := by
    intro β hβ
    dsimp [diff]
    rw [hdegP β (by omega), hDeg2 β (by omega)]
    rfl
  have hzeroDiff : substPoly D (prodChernImgs p q) diff = seriesZero := by
    funext α
    unfold substPoly seriesZero
    have hmul : ∀ β : Monom (p + q),
        diff β * seriesMonomProd (prodChernImgs p q) β α =
        P β * seriesMonomProd (prodChernImgs p q) β α -
        whitneyPoly p q k β * seriesMonomProd (prodChernImgs p q) β α := by
      intro β
      exact Int.sub_mul (P β) (whitneyPoly p q k β) _
    rw [sumBoundedMonoms_congr D (fun β _ => hmul β), sumBoundedMonoms_sub]
    have h1 := congrFun hP_D α
    have h2 := congrFun hW_D α
    unfold substPoly at h1 h2
    rw [h1, h2]
    exact Int.sub_self _
  have hdiff0 := part7_prodChern_injective p q D diff hdegDiff hzeroDiff
  funext β
  have h0 : P β - whitneyPoly p q k β = 0 := congrFun hdiff0 β
  omega

/-- Complete proof of MathOverflow 497643. -/
theorem proof_main :
    (∀ (K : Type _) [Field K] (n k : Nat) (α : Monom n),
      k ≤ n → monomDeg α = k → ∃ Φ : ChernMap K α k, IsGenericChern Φ) ∧
    (∀ (K : Type _) [Field K] (n k : Nat) (α : Monom n) (Φ : ChernMap K α k),
      k ≤ n → monomDeg α = k → IsGenericChern Φ →
      ((∀ j : Fin n, α j ≤ 1) ↔
        ∃ L : ProductCycle K n α, InChernSchubert Φ L ∧
          ∀ L', InChernSchubert Φ L' → L' = L) ∧
      ((∃ j : Fin n, α j ≥ 2) ↔
        ∀ L : ProductCycle K n α, ¬ InChernSchubert Φ L)) ∧
    (∀ (K : Type _) [Field K] (n k : Nat) (α : Monom n),
      1 ≤ n → monomDeg α = k →
      (∃ Ψ : SegreMap K α k, IsGenericSegre Ψ) ∧
      (∀ Ψ : SegreMap K α k, IsGenericSegre Ψ →
        ∃ L : ProductCycle K n α, InSegreSchubert Ψ L ∧
          ∀ L', InSegreSchubert Ψ L' → L' = L)) ∧
    (∀ (n k : Nat), 1 ≤ k →
      ∀ α : Monom n,
        finSum (m := k + 1) (fun i =>
          altSign i.val * seriesMul (elemSym n i.val) (completeSym n (k - i.val)) α) = 0) ∧
    (∀ (n d : Nat) (P : Series n),
      HasDegBound d P →
      substPoly d (chernImgs n) P = seriesZero →
      P = seriesZero) ∧
    (∀ (p q k : Nat) (α : Monom (p + q)),
      elemSym (p + q) k α =
        finSum (m := k + 1) (fun i =>
          seriesMul (liftLeft p q (elemSym p i.val))
            (liftRight p q (elemSym q (k - i.val))) α)) ∧
    (∀ (p q d : Nat) (P : Series (p + q)),
      HasDegBound d P →
      substPoly d (prodChernImgs p q) P = seriesZero →
      P = seriesZero) ∧
    (∀ (p q k : Nat), k ≤ p + q →
      HasDegBound 2 (whitneyPoly p q k) ∧
      substPoly 2 (prodChernImgs p q) (whitneyPoly p q k) = elemSym (p + q) k ∧
      ∀ (d : Nat) (P : Series (p + q)),
        HasDegBound d P →
        substPoly d (prodChernImgs p q) P = elemSym (p + q) k →
        P = whitneyPoly p q k) :=
  ⟨fun K _ n k α hk hdeg => part1_generic_chern_exists K n k α hk hdeg,
   fun K _ n k α Φ hk hdeg hgen => part2_chern_intersection_numbers K n k α Φ hk hdeg hgen,
   fun K _ n k α hn hdeg => part3_segre_schubert K n k α hn hdeg,
   part4_chern_segre_inversion,
   part5_chern_injective,
   part6_elemSym_split,
   part7_prodChern_injective,
   part8_whitney_sum⟩

end OMA.P_mo_497643

theorem OMA.solution : type_of% @OMA.S_mo_497643.main :=
  OMA.P_mo_497643.proof_main
