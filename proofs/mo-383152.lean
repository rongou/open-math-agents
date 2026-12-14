import OMAStatements.S_mo_383152
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_383152
open scoped TensorProduct

section BasicFPS

private lemma fps_zero_apply {A : Type*} [Zero A] (k : ℕ) : (0 : FPS A) k = 0 := rfl

private lemma fps_one_apply {A : Type*} [Zero A] [One A] (k : ℕ) :
    (1 : FPS A) k = if k = 0 then 1 else 0 := rfl

private lemma fps_add_apply {A : Type*} [Add A] (f g : FPS A) (k : ℕ) :
    (f + g) k = f k + g k := rfl

private lemma fps_sub_apply {A : Type*} [Sub A] (f g : FPS A) (k : ℕ) :
    (f - g) k = f k - g k := rfl

private lemma fps_neg_apply {A : Type*} [Neg A] (f : FPS A) (k : ℕ) :
    (-f) k = -(f k) := rfl

private lemma fps_mul_apply {A : Type*} [Semiring A] (f g : FPS A) (k : ℕ) :
    (f * g) k = ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 := rfl

private lemma fps_mul_zero_coeff {A : Type*} [Ring A] (f g : FPS A) :
    (f * g) 0 = f 0 * g 0 := by
  simp [fps_mul_apply]

private lemma sum_nbij_of_zero {α β γ : Type*} [AddCommMonoid γ]
    {s : Finset α} {t : Finset β} {f : α → γ} {g : β → γ}
    (i : α → β)
    (hi : ∀ a ∈ s, f a = 0 ∨ i a ∈ t)
    (i_inj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, i a₁ ∈ t → i a₂ ∈ t → i a₁ = i a₂ → a₁ = a₂)
    (i_surj : ∀ b ∈ t, ∃ a ∈ s, i a = b)
    (h : ∀ a ∈ s, i a ∈ t → f a = g (i a)) :
    ∑ a ∈ s, f a = ∑ b ∈ t, g b := by
  classical
  have hsub : ∑ a ∈ s, f a = ∑ a ∈ s.filter (fun a => i a ∈ t), f a := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ s) ?_
    intro a ha hnot
    simp only [Finset.mem_filter, ha, true_and] at hnot
    exact (hi a ha).resolve_right hnot
  rw [hsub]
  refine Finset.sum_nbij i ?_ ?_ ?_ ?_
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a₁ ha₁ a₂ ha₂ heq
    exact i_inj a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1
      (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2 heq
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := i_surj b hb
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩, rfl⟩
  · intro a ha
    exact h a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2

private lemma fps_pow_eq_zero_of_lt {A : Type*} [Ring A] {f : FPS A} (hf : f 0 = 0) :
    ∀ {n k : ℕ}, k < n → (f ^ n) k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [pow_succ, fps_mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, hf, mul_zero]
    · have hp1 : p.1 < n := by omega
      rw [ih hp1, zero_mul]

private lemma fps_mul_pow_eq_zero_of_lt {A : Type*} [Ring A] {f g : FPS A}
    (hf : f 0 = 0) (hg : g 0 = 0) {i j k : ℕ} (hk : k < i + j) :
    (f ^ i * g ^ j) k = 0 := by
  rw [fps_mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < i
  · rw [fps_pow_eq_zero_of_lt hf h1, zero_mul]
  · have h2 : p.2 < j := by omega
    rw [fps_pow_eq_zero_of_lt hg h2, mul_zero]

private lemma mapFPS_add {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (f g : FPS A) :
    mapFPS φ (f + g) = mapFPS φ f + mapFPS φ g := by
  funext k; exact map_add φ (f k) (g k)

private lemma mapFPS_sub {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (f g : FPS A) :
    mapFPS φ (f - g) = mapFPS φ f - mapFPS φ g := by
  funext k; exact map_sub φ (f k) (g k)

private lemma mapFPS_one {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) :
    mapFPS φ (1 : FPS A) = 1 := by
  funext k
  change φ (if k = 0 then 1 else 0) = if k = 0 then 1 else 0
  split_ifs <;> simp

private lemma mapFPS_mul {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (f g : FPS A) :
    mapFPS φ (f * g) = mapFPS φ f * mapFPS φ g := by
  funext k
  change φ (∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2) =
    ∑ p ∈ Finset.antidiagonal k, φ (f p.1) * φ (g p.2)
  simp [map_sum, map_mul]

private lemma mapFPS_pow {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (f : FPS A) (n : ℕ) :
    mapFPS φ (f ^ n) = (mapFPS φ f) ^ n := by
  induction n with
  | zero => simpa using mapFPS_one φ
  | succ n ih => rw [pow_succ, pow_succ, mapFPS_mul, ih]

private lemma mapFPS_expFPS {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (f : FPS A) :
    mapFPS φ.toRingHom (expFPS (K := K) f) = expFPS (K := K) (mapFPS φ.toRingHom f) := by
  funext k
  change φ (∑ n ∈ Finset.range (k + 1), (Nat.factorial n : K)⁻¹ • (f ^ n) k) =
    ∑ n ∈ Finset.range (k + 1), (Nat.factorial n : K)⁻¹ • ((mapFPS φ.toRingHom f) ^ n) k
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← mapFPS_pow φ.toRingHom f n]
  rfl

private lemma mapFPS_logFPS {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (g : FPS A) :
    mapFPS φ.toRingHom (logFPS (K := K) g) = logFPS (K := K) (mapFPS φ.toRingHom g) := by
  funext k
  change φ (∑ n ∈ Finset.Icc 1 k, ((-1 : K) ^ (n - 1) * (n : K)⁻¹) • ((g - 1) ^ n) k) =
    ∑ n ∈ Finset.Icc 1 k, ((-1 : K) ^ (n - 1) * (n : K)⁻¹) • ((mapFPS φ.toRingHom g - 1) ^ n) k
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← mapFPS_one φ.toRingHom, ← mapFPS_sub φ.toRingHom g 1,
    ← mapFPS_pow φ.toRingHom (g - 1) n]
  rfl

private lemma expFPS_zero_coeff {K A : Type*} [Field K] [Ring A] [Algebra K A] (f : FPS A) :
    expFPS (K := K) f 0 = 1 := by
  simp [expFPS, fps_one_apply]

private lemma logFPS_zero_coeff {K A : Type*} [Field K] [Ring A] [Algebra K A] (g : FPS A) :
    logFPS (K := K) g 0 = 0 := by
  simp [logFPS]

private lemma expFPS_zero {K A : Type*} [Field K] [Ring A] [Algebra K A] :
    expFPS (K := K) (0 : FPS A) = 1 := by
  funext k
  unfold expFPS
  rw [Finset.sum_eq_single 0]
  · simp [fps_one_apply]
  · intro n _ hn
    rw [zero_pow hn]
    simp [fps_zero_apply]
  · intro h; simp at h

end BasicFPS

section Substitution

private def substFPS {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (u : FPS K) (f : FPS A) : FPS A :=
  fun k => ∑ n ∈ Finset.range (k + 1), u n • (f ^ n) k

private lemma substFPS_eq_sum_of_le {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (u : FPS K) {f : FPS A} (hf : f 0 = 0) {k N : ℕ} (hN : k ≤ N) :
    substFPS u f k = ∑ n ∈ Finset.range (N + 1), u n • (f ^ n) k := by
  unfold substFPS
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro n _ hn
  have hlt : k < n := by
    simp only [Finset.mem_range] at hn
    omega
  rw [fps_pow_eq_zero_of_lt hf hlt, smul_zero]

private lemma substFPS_zero_coeff {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (u : FPS K) (f : FPS A) :
    substFPS u f 0 = u 0 • (1 : A) := by
  simp [substFPS, fps_one_apply]

private lemma substFPS_one {K A : Type*} [Field K] [Ring A] [Algebra K A] (f : FPS A) :
    substFPS (1 : FPS K) f = 1 := by
  funext k
  unfold substFPS
  rw [Finset.sum_eq_single 0]
  · simp [fps_one_apply]
  · intro n _ hn
    simp [fps_one_apply, hn]
  · intro h; simp at h

private def fpsX (K : Type*) [Field K] : FPS K :=
  fun k => if k = 1 then 1 else 0

private lemma substFPS_X {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {f : FPS A} (hf : f 0 = 0) :
    substFPS (fpsX K) f = f := by
  funext k
  cases k with
  | zero =>
    simp [substFPS, fpsX, hf]
  | succ k =>
    unfold substFPS
    rw [Finset.sum_eq_single 1]
    · simp [fpsX]
    · intro n _ hn
      simp [fpsX, hn]
    · intro h; simp at h

private lemma substFPS_add {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (u v : FPS K) (f : FPS A) :
    substFPS (u + v) f = substFPS u f + substFPS v f := by
  funext k
  simp only [substFPS, fps_add_apply, add_smul, Finset.sum_add_distrib]

private lemma substFPS_mul {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (u v : FPS K) {f : FPS A} (hf : f 0 = 0) :
    substFPS (u * v) f = substFPS u f * substFPS v f := by
  funext k
  have h1 : substFPS (u * v) f k =
      ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), (u p.1 * v p.2) • (f ^ (p.1 + p.2)) k := by
    unfold substFPS
    simp only [fps_mul_apply, Finset.sum_smul]
    rw [Finset.sum_sigma']
    symm
    refine sum_nbij_of_zero
      (fun p : ℕ × ℕ => (⟨p.1 + p.2, p⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      by_cases hsum : p.1 + p.2 ≤ k
      · exact Or.inr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_antidiagonal.mpr rfl⟩)
      · exact Or.inl (by rw [fps_pow_eq_zero_of_lt hf (by omega), smul_zero])
    · intro p₁ _ p₂ _ _ _ h
      exact congrArg Sigma.snd h
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
      refine ⟨x.2, Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
      rcases x with ⟨n, ⟨a, b⟩⟩
      dsimp at hx ⊢
      rcases hx with ⟨_, rfl⟩
      rfl
    · intro p _ _
      rfl
  rw [h1, Finset.sum_product, fps_mul_apply]
  have hrhs : ∑ q ∈ Finset.antidiagonal k, substFPS u f q.1 * substFPS v f q.2 =
      ∑ q ∈ Finset.antidiagonal k,
        (∑ i ∈ Finset.range (k + 1), u i • (f ^ i) q.1) *
        (∑ j ∈ Finset.range (k + 1), v j • (f ^ j) q.2) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsum : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
    rw [substFPS_eq_sum_of_le u hf (by omega : q.1 ≤ k),
        substFPS_eq_sum_of_le v hf (by omega : q.2 ≤ k)]
  rw [hrhs]
  symm
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, fps_mul_apply, Finset.smul_sum]

private lemma substFPS_pow {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (u : FPS K) {f : FPS A} (hf : f 0 = 0) (m : ℕ) :
    substFPS (u ^ m) f = (substFPS u f) ^ m := by
  induction m with
  | zero => simpa using substFPS_one f
  | succ m ih => rw [pow_succ, pow_succ, substFPS_mul _ _ hf, ih]

private lemma substFPS_assoc {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (u v : FPS K) (hv : v 0 = 0) {f : FPS A} (hf : f 0 = 0) :
    substFPS u (substFPS v f) = substFPS (substFPS u v) f := by
  funext k
  unfold substFPS
  calc
    ∑ n ∈ Finset.range (k + 1), u n • ((substFPS v f) ^ n) k
        = ∑ n ∈ Finset.range (k + 1), u n • (substFPS (v ^ n) f) k := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [substFPS_pow v hf n]
    _ = ∑ n ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
          (u n * (v ^ n) m) • (f ^ m) k := by
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [substFPS, Finset.smul_sum, smul_smul]
    _ = ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1),
          (u n * (v ^ n) m) • (f ^ m) k := Finset.sum_comm
    _ = ∑ m ∈ Finset.range (k + 1),
          (∑ n ∈ Finset.range (m + 1), u n • (v ^ n) m) • (f ^ m) k := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [← Finset.sum_smul]
          congr 1
          symm
          refine Finset.sum_subset (Finset.range_mono (by simp only [Finset.mem_range] at hm; omega)) ?_
          intro n _ hn
          simp only [Finset.mem_range] at hn
          have hlt : m < n := by omega
          rw [fps_pow_eq_zero_of_lt hv hlt, smul_zero]

private def expCoeff (K : Type*) [Field K] : FPS K :=
  fun n => (Nat.factorial n : K)⁻¹

private def logCoeff (K : Type*) [Field K] : FPS K :=
  fun n => if n = 0 then 0 else (-1 : K) ^ (n - 1) * (n : K)⁻¹

private lemma expFPS_eq_substFPS {K A : Type*} [Field K] [Ring A] [Algebra K A] (f : FPS A) :
    expFPS (K := K) f = substFPS (expCoeff K) f := rfl

private lemma logFPS_eq_substFPS {K A : Type*} [Field K] [Ring A] [Algebra K A] (g : FPS A) :
    logFPS (K := K) g = substFPS (logCoeff K) (g - 1) := by
  funext k
  unfold logFPS substFPS logCoeff
  cases k with
  | zero => simp
  | succ k =>
    have hsplit : Finset.range (k + 1 + 1) = insert 0 (Finset.Icc 1 (k + 1)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [ite_true, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
    simp [hn0]

private def derivFPS {K : Type*} [Field K] (u : FPS K) : FPS K :=
  fun k => ((k + 1 : ℕ) : K) * u (k + 1)

private lemma eq_of_derivFPS_eq {K : Type*} [Field K] [CharZero K] {u v : FPS K}
    (h0 : u 0 = v 0) (hd : derivFPS u = derivFPS v) : u = v := by
  funext k
  cases k with
  | zero => exact h0
  | succ k =>
    have h := congrFun hd k
    simp only [derivFPS] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) h

private lemma derivFPS_mul {K : Type*} [Field K] (u v : FPS K) :
    derivFPS (u * v) = derivFPS u * v + u * derivFPS v := by
  funext k
  simp only [derivFPS, fps_mul_apply, fps_add_apply]
  have h1 : ((k + 1 : ℕ) : K) * ∑ p ∈ Finset.antidiagonal (k + 1), u p.1 * v p.2 =
      ∑ p ∈ Finset.antidiagonal (k + 1), ((p.1 : K) * u p.1 * v p.2 + u p.1 * ((p.2 : K) * v p.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = k + 1 := Finset.mem_antidiagonal.mp hp
    have hcast : ((k + 1 : ℕ) : K) = (p.1 : K) + (p.2 : K) := by
      rw [← hsum, Nat.cast_add]
    rw [hcast]
    ring
  rw [h1, Finset.sum_add_distrib]
  congr 1
  · refine sum_nbij_of_zero (fun p : ℕ × ℕ => (p.1 - 1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      cases hp1 : p.1 with
      | zero => exact Or.inl (by simp)
      | succ m => exact Or.inr (Finset.mem_antidiagonal.mpr (by omega))
    · intro p₁ hp₁ p₂ hp₂ _ _ heq
      rw [Finset.mem_antidiagonal] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := (Prod.mk.inj heq).2
      exact Prod.ext (by omega) h2
    · intro q hq
      rw [Finset.mem_antidiagonal] at hq
      exact ⟨(q.1 + 1, q.2), Finset.mem_antidiagonal.mpr (by omega), by simp⟩
    · intro p hp hmem
      rw [Finset.mem_antidiagonal] at hp hmem
      have hp1 : p.1 - 1 + 1 = p.1 := by omega
      simp only [hp1, mul_assoc]
  · refine sum_nbij_of_zero (fun p : ℕ × ℕ => (p.1, p.2 - 1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      cases hp2 : p.2 with
      | zero => exact Or.inl (by simp)
      | succ m => exact Or.inr (Finset.mem_antidiagonal.mpr (by omega))
    · intro p₁ hp₁ p₂ hp₂ _ _ heq
      rw [Finset.mem_antidiagonal] at hp₁ hp₂
      have h1' : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
      exact Prod.ext h1' (by omega)
    · intro q hq
      rw [Finset.mem_antidiagonal] at hq
      exact ⟨(q.1, q.2 + 1), Finset.mem_antidiagonal.mpr (by omega), by simp⟩
    · intro p hp hmem
      rw [Finset.mem_antidiagonal] at hp hmem
      have hp2 : p.2 - 1 + 1 = p.2 := by omega
      simp only [hp2]

private lemma derivFPS_pow {K : Type*} [Field K] (v : FPS K) (n : ℕ) :
    derivFPS (v ^ n) = (n : K) • (v ^ (n - 1) * derivFPS v) := by
  induction n with
  | zero =>
    rw [pow_zero]
    funext k
    change ((k + 1 : ℕ) : K) * (1 : FPS K) (k + 1) = ((0 : ℕ) : K) * (1 * derivFPS v) k
    simp [fps_one_apply]
  | succ n ih =>
    rw [pow_succ, derivFPS_mul, ih]
    cases n with
    | zero =>
      funext k
      simp only [Nat.cast_zero, pow_zero, one_mul, fps_add_apply, fps_mul_apply]
      have hz : ∀ m, ((0 : K) • (v ^ (0 - 1) * derivFPS v)) m = 0 := fun m => zero_mul _
      simp only [hz, zero_mul, Finset.sum_const_zero, zero_add]
      change derivFPS v k = ((1 : ℕ) : K) * (1 * derivFPS v) k
      simp
    | succ n =>
      funext k
      have hcomm : v ^ n * derivFPS v * v = v ^ (n + 1) * derivFPS v := by
        have hmul_comm : ∀ a b : FPS K, a * b = b * a := fun a b => by
          funext m
          simp only [fps_mul_apply]
          rw [← Finset.Nat.sum_antidiagonal_swap]
          refine Finset.sum_congr rfl fun p _ => mul_comm _ _
        calc
          v ^ n * derivFPS v * v = v ^ n * (derivFPS v * v) := mul_assoc _ _ _
          _ = v ^ n * (v * derivFPS v) := by rw [hmul_comm (derivFPS v) v]
          _ = (v ^ n * v) * derivFPS v := (mul_assoc _ _ _).symm
          _ = v ^ (n + 1) * derivFPS v := by rw [pow_succ]
      change (((n + 1 : ℕ) : K) • (v ^ n * derivFPS v) * v + v ^ (n + 1) * derivFPS v) k =
        (((n + 2 : ℕ) : K) • (v ^ (n + 1) * derivFPS v)) k
      have hsmul_mul : (((n + 1 : ℕ) : K) • (v ^ n * derivFPS v)) * v =
          ((n + 1 : ℕ) : K) • (v ^ n * derivFPS v * v) := by
        funext m
        change ∑ p ∈ Finset.antidiagonal m,
            (((n + 1 : ℕ) : K) * (v ^ n * derivFPS v) p.1) * v p.2 =
          ((n + 1 : ℕ) : K) * ∑ p ∈ Finset.antidiagonal m, (v ^ n * derivFPS v) p.1 * v p.2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsmul_mul, hcomm]
      change ((n + 1 : ℕ) : K) * (v ^ (n + 1) * derivFPS v) k + (v ^ (n + 1) * derivFPS v) k =
        ((n + 2 : ℕ) : K) * (v ^ (n + 1) * derivFPS v) k
      push_cast
      ring

private lemma derivFPS_substFPS {K : Type*} [Field K] (u v : FPS K) (hv : v 0 = 0) :
    derivFPS (substFPS u v) = substFPS (derivFPS u) v * derivFPS v := by
  funext k
  have h1 : derivFPS (substFPS u v) k =
      ∑ n ∈ Finset.range (k + 2), u n * derivFPS (v ^ n) k := by
    change ((k + 1 : ℕ) : K) * (∑ n ∈ Finset.range (k + 2), u n * (v ^ n) (k + 1)) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [derivFPS]
    ring
  have h0term : derivFPS (v ^ 0) k = 0 := by
    simp [derivFPS, fps_one_apply]
  have h2 : ∑ n ∈ Finset.range (k + 1), u (n + 1) * derivFPS (v ^ (n + 1)) k =
      ∑ n ∈ Finset.range (k + 1), (derivFPS u n) * (v ^ n * derivFPS v) k := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [derivFPS_pow]
    change u (n + 1) * (((n + 1 : ℕ) : K) * (v ^ n * derivFPS v) k) =
      (((n + 1 : ℕ) : K) * u (n + 1)) * (v ^ n * derivFPS v) k
    ring
  rw [h1, Finset.sum_range_succ', h0term, mul_zero, add_zero, h2, fps_mul_apply]
  have h3 : ∑ p ∈ Finset.antidiagonal k, substFPS (derivFPS u) v p.1 * derivFPS v p.2 =
      ∑ p ∈ Finset.antidiagonal k,
        (∑ n ∈ Finset.range (k + 1), derivFPS u n * (v ^ n) p.1) * derivFPS v p.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    rw [substFPS_eq_sum_of_le (derivFPS u) hv (by omega : p.1 ≤ k)]
    rfl
  rw [h3]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [fps_mul_apply, Finset.mul_sum]

private lemma derivFPS_expCoeff (K : Type*) [Field K] [CharZero K] :
    derivFPS (expCoeff K) = expCoeff K := by
  funext k
  simp only [derivFPS, expCoeff, Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h2 : (Nat.factorial k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [h1, h2]

private lemma derivFPS_logCoeff_mul (K : Type*) [Field K] [CharZero K] :
    derivFPS (logCoeff K) * (1 + fpsX K) = 1 := by
  funext k
  rw [fps_mul_apply]
  cases k with
  | zero =>
    simp [derivFPS, logCoeff, fpsX, fps_one_apply, fps_add_apply]
  | succ k =>
    have hsum : ∑ p ∈ Finset.antidiagonal (k + 1),
        derivFPS (logCoeff K) p.1 * (1 + fpsX K) p.2 =
        derivFPS (logCoeff K) (k + 1) * 1 + derivFPS (logCoeff K) k * 1 := by
      have hsub : {(k + 1, 0), (k, 1)} ⊆ Finset.antidiagonal (k + 1) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [Finset.mem_antidiagonal]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by simp [Prod.ext_iff])]
        simp [fps_add_apply, fps_one_apply, fpsX]
      · intro p hp hnot
        have hadd : p.1 + p.2 = k + 1 := Finset.mem_antidiagonal.mp hp
        have hp2_0 : p.2 ≠ 0 := by
          intro h0; apply hnot; simp [Prod.ext_iff, h0]; omega
        have hp2_1 : p.2 ≠ 1 := by
          intro h1; apply hnot; simp [Prod.ext_iff, h1]; omega
        simp [fps_add_apply, fps_one_apply, fpsX, hp2_0, hp2_1]
    rw [hsum]
    simp only [derivFPS, logCoeff, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, mul_one,
      fps_one_apply]
    have h1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h2 : ((k + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    have hpow : (-1 : K) ^ (k + 1) = -((-1 : K) ^ k) := by rw [pow_succ]; ring
    field_simp [h1, h2]
    rw [hpow]
    ring

private lemma substFPS_log_exp_scalar (K : Type*) [Field K] [CharZero K] :
    substFPS (logCoeff K) (expCoeff K - 1) = fpsX K := by
  have he0 : (expCoeff K - 1) 0 = 0 := by simp [expCoeff, fps_sub_apply, fps_one_apply]
  have hd_sub : derivFPS (expCoeff K - 1) = expCoeff K := by
    funext k
    change ((k + 1 : ℕ) : K) * (expCoeff K (k + 1) - (1 : FPS K) (k + 1)) = expCoeff K k
    simp only [fps_one_apply, Nat.succ_ne_zero, ite_false, sub_zero]
    exact congrFun (derivFPS_expCoeff K) k
  apply eq_of_derivFPS_eq
  · simp [substFPS_zero_coeff, logCoeff, fpsX]
  · rw [derivFPS_substFPS (logCoeff K) (expCoeff K - 1) he0, hd_sub]
    have hexp_eq : expCoeff K = substFPS (1 + fpsX K) (expCoeff K - 1) := by
      rw [substFPS_add, substFPS_one, substFPS_X he0]
      funext k; simp [fps_add_apply, fps_sub_apply]
    have h1 : substFPS (derivFPS (logCoeff K)) (expCoeff K - 1) * expCoeff K = 1 := by
      conv_lhs => rhs; rw [hexp_eq]
      rw [← substFPS_mul _ _ he0, derivFPS_logCoeff_mul K, substFPS_one]
    rw [h1]
    funext k
    cases k with
    | zero => simp [derivFPS, fpsX, fps_one_apply]
    | succ k => simp [derivFPS, fpsX, fps_one_apply]

private lemma substFPS_exp_log_scalar (K : Type*) [Field K] [CharZero K] :
    substFPS (expCoeff K) (logCoeff K) = 1 + fpsX K := by
  let h : FPS K := substFPS (expCoeff K) (logCoeff K)
  have hl0 : logCoeff K 0 = 0 := by simp [logCoeff]
  have h0 : h 0 = 1 := by simp [h, substFPS_zero_coeff, expCoeff]
  have hode : derivFPS h * (1 + fpsX K) = h := by
    dsimp only [h]
    rw [derivFPS_substFPS (expCoeff K) (logCoeff K) hl0, derivFPS_expCoeff K,
      mul_assoc, derivFPS_logCoeff_mul K, mul_one]
  have h1 : h 1 = 1 := by
    have hode0 := congrFun hode 0
    have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    simp only [fps_mul_apply, ha0, Finset.sum_singleton, derivFPS,
      fps_add_apply, fps_one_apply, fpsX, ite_true, ite_false, zero_ne_one, add_zero, mul_one,
      zero_add, Nat.cast_one, one_mul] at hode0
    rw [hode0, h0]
  have hge2 : ∀ k ≥ 2, h k = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      have hode_m := congrFun hode m
      cases m with
      | zero => omega
      | succ r =>
        have hsum : (derivFPS h * (1 + fpsX K)) (r + 1) =
            derivFPS h (r + 1) + derivFPS h r := by
          rw [fps_mul_apply]
          have hsub : {(r + 1, 0), (r, 1)} ⊆ Finset.antidiagonal (r + 1) := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> simp [Finset.mem_antidiagonal]
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by simp [Prod.ext_iff])]
            simp [fps_add_apply, fps_one_apply, fpsX]
          · intro p hp hnot
            have hadd : p.1 + p.2 = r + 1 := Finset.mem_antidiagonal.mp hp
            have hp2_0 : p.2 ≠ 0 := by intro h0; apply hnot; simp [Prod.ext_iff, h0]; omega
            have hp2_1 : p.2 ≠ 1 := by intro h1; apply hnot; simp [Prod.ext_iff, h1]; omega
            simp [fps_add_apply, fps_one_apply, fpsX, hp2_0, hp2_1]
        rw [hsum] at hode_m
        simp only [derivFPS] at hode_m
        cases r with
        | zero =>
          have h2ne : ((2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
          have hzero : ((2 : ℕ) : K) * h 2 = 0 := by
            have hadd : ((2 : ℕ) : K) * h 2 + h 1 = 0 + h 1 := by
              rw [zero_add]
              simpa [Nat.cast_one, one_mul] using hode_m
            exact add_right_cancel hadd
          exact (mul_eq_zero.mp hzero).resolve_left h2ne
        | succ r =>
          have hprev : h (r + 2) = 0 := ih (by omega)
          have hne : ((r + 3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hzero : ((r + 3 : ℕ) : K) * h (r + 3) = 0 := by
            have heq : ((r + 3 : ℕ) : K) * h (r + 3) + ((r + 2 : ℕ) : K) * h (r + 2) = h (r + 2) := by
              exact hode_m
            rw [hprev, mul_zero, add_zero] at heq
            exact heq
          exact (mul_eq_zero.mp hzero).resolve_left hne
  funext k
  change h k = (1 + fpsX K) k
  match k with
  | 0 => simp [h0, fps_add_apply, fps_one_apply, fpsX]
  | 1 => simp [h1, fps_add_apply, fps_one_apply, fpsX]
  | k + 2 =>
    rw [hge2 (k + 2) (by omega)]
    simp [fps_add_apply, fps_one_apply, fpsX]

private lemma logFPS_expFPS {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    {f : FPS A} (hf : f 0 = 0) :
    logFPS (K := K) (expFPS (K := K) f) = f := by
  rw [logFPS_eq_substFPS, expFPS_eq_substFPS]
  have hsub : substFPS (expCoeff K) f - 1 = substFPS (expCoeff K - 1) f := by
    have h1 : substFPS (expCoeff K - 1) f + substFPS (1 : FPS K) f = substFPS (expCoeff K) f := by
      rw [← substFPS_add]
      congr 1; funext k; simp [fps_add_apply, fps_sub_apply]
    rw [substFPS_one] at h1
    exact eq_sub_of_add_eq h1 |>.symm
  rw [hsub, substFPS_assoc (logCoeff K) (expCoeff K - 1)
    (by simp [expCoeff, fps_sub_apply, fps_one_apply]) hf,
    substFPS_log_exp_scalar K, substFPS_X hf]

private lemma expFPS_logFPS {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    {g : FPS A} (hg : g 0 = 1) :
    expFPS (K := K) (logFPS (K := K) g) = g := by
  have hg1 : (g - 1) 0 = 0 := by simp [fps_sub_apply, fps_one_apply, hg]
  rw [expFPS_eq_substFPS, logFPS_eq_substFPS,
    substFPS_assoc (expCoeff K) (logCoeff K) (by simp [logCoeff]) hg1,
    substFPS_exp_log_scalar K, substFPS_add, substFPS_one, substFPS_X hg1]
  funext k; simp [fps_add_apply, fps_sub_apply]

private lemma expFPS_add_of_commute {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    {f g : FPS A} (hf : f 0 = 0) (hg : g 0 = 0) (hcomm : Commute f g) :
    expFPS (K := K) (f + g) = expFPS (K := K) f * expFPS (K := K) g := by
  funext k
  rw [fps_mul_apply]
  have h1 : expFPS (K := K) (f + g) k =
      ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
        ((Nat.factorial p.1 : K)⁻¹ * (Nat.factorial p.2 : K)⁻¹) • (f ^ p.1 * g ^ p.2) k := by
    unfold expFPS
    have hpow : ∀ n, (Nat.factorial n : K)⁻¹ • ((f + g) ^ n) k =
        ∑ i ∈ Finset.range (n + 1),
          ((Nat.factorial i : K)⁻¹ * (Nat.factorial (n - i) : K)⁻¹) • (f ^ i * g ^ (n - i)) k := by
      intro n
      rw [hcomm.add_pow n]
      have hsum_apply : (∑ i ∈ Finset.range (n + 1), f ^ i * g ^ (n - i) * (n.choose i : FPS A)) k =
          ∑ i ∈ Finset.range (n + 1), (n.choose i : K) • (f ^ i * g ^ (n - i)) k := by
        have hfin : ∀ (s : Finset ℕ) (F : ℕ → FPS A), (∑ i ∈ s, F i) k = ∑ i ∈ s, F i k := by
          intro s F
          refine Finset.induction_on s (by rfl) ?_
          intro a s ha ih
          rw [Finset.sum_insert ha, Finset.sum_insert ha, fps_add_apply, ih]
        rw [hfin]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnat : ∀ (m : ℕ) (h : FPS A), (h * (m : FPS A)) k = (m : K) • h k := by
          intro m h
          induction m with
          | zero => simp [fps_zero_apply]
          | succ m ihm =>
            rw [Nat.cast_succ, mul_add, mul_one, fps_add_apply, ihm, Nat.cast_succ, add_smul, one_smul]
        exact hnat (n.choose i) (f ^ i * g ^ (n - i))
      rw [hsum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [smul_smul]
      congr 1
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch := Nat.choose_mul_factorial_mul_factorial hle
      have hchK : (n.choose i : K) * (Nat.factorial i : K) * (Nat.factorial (n - i) : K) =
          (Nat.factorial n : K) := by
        exact_mod_cast hch
      have hfn : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfi : (Nat.factorial i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfj : (Nat.factorial (n - i) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
      have hchn : (n.choose i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
      rw [← hchK]
      field_simp [hfn, hfi, hfj, hchn]
    simp_rw [hpow]
    rw [Finset.sum_sigma']
    symm
    refine sum_nbij_of_zero
      (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      by_cases hsum : p.1 + p.2 ≤ k
      · exact Or.inr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩)
      · exact Or.inl (by rw [fps_mul_pow_eq_zero_of_lt hf hg (by omega), smul_zero])
    · intro p₁ _ p₂ _ _ _ heq
      have h1' : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst heq
      have h2' : p₁.1 = p₂.1 := by
        have := (Sigma.mk.inj_iff.mp heq).2
        exact eq_of_heq this
      exact Prod.ext h2' (by omega)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      refine ⟨(x.2, x.1 - x.2),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
      rcases x with ⟨n, i⟩
      dsimp at hx ⊢
      exact Sigma.ext (Nat.add_sub_of_le (by omega)) HEq.rfl
    · intro p _ _
      simp
  rw [h1, Finset.sum_product]
  have hrhs : ∑ q ∈ Finset.antidiagonal k, expFPS (K := K) f q.1 * expFPS (K := K) g q.2 =
      ∑ q ∈ Finset.antidiagonal k,
        (∑ i ∈ Finset.range (k + 1), (Nat.factorial i : K)⁻¹ • (f ^ i) q.1) *
        (∑ j ∈ Finset.range (k + 1), (Nat.factorial j : K)⁻¹ • (g ^ j) q.2) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsum : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
    congr 1
    · exact substFPS_eq_sum_of_le (expCoeff K) hf (by omega : q.1 ≤ k)
    · exact substFPS_eq_sum_of_le (expCoeff K) hg (by omega : q.2 ≤ k)
  rw [hrhs]
  symm
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fps_mul_apply, Finset.smul_sum]

private lemma logFPS_mul_of_commute {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    {u v : FPS A} (hu : u 0 = 1) (hv : v 0 = 1) (hcomm : Commute u v) :
    logFPS (K := K) (u * v) = logFPS (K := K) u + logFPS (K := K) v := by
  have hlu : logFPS (K := K) u 0 = 0 := logFPS_zero_coeff u
  have hlv : logFPS (K := K) v 0 = 0 := logFPS_zero_coeff v
  have hcomm_log : Commute (logFPS (K := K) u) (logFPS (K := K) v) := by
    have hcomm_sub : Commute (u - 1) (v - 1) :=
      (hcomm.sub_left (Commute.one_left v)).sub_right (Commute.one_right (u - 1))
    change logFPS (K := K) u * logFPS (K := K) v = logFPS (K := K) v * logFPS (K := K) u
    have hpow_comm : ∀ i j : ℕ, (u - 1) ^ i * (v - 1) ^ j = (v - 1) ^ j * (u - 1) ^ i :=
      fun i j => (hcomm_sub.pow_left i).pow_right j
    funext k
    simp only [logFPS_eq_substFPS]
    have h1 : ∀ a b : FPS A, a 0 = 0 → b 0 = 0 →
        (∀ i j, a ^ i * b ^ j = b ^ j * a ^ i) →
        (substFPS (logCoeff K) a * substFPS (logCoeff K) b) k =
        (substFPS (logCoeff K) b * substFPS (logCoeff K) a) k := by
      intro a b ha hb hpc
      have hexp_prod : ∀ x y : FPS A, x 0 = 0 → y 0 = 0 →
          (substFPS (logCoeff K) x * substFPS (logCoeff K) y) k =
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (logCoeff K i * logCoeff K j) • (x ^ i * y ^ j) k := by
        intro x y hx hy
        rw [fps_mul_apply]
        have hsub : ∑ q ∈ Finset.antidiagonal k, substFPS (logCoeff K) x q.1 * substFPS (logCoeff K) y q.2 =
            ∑ q ∈ Finset.antidiagonal k,
              (∑ i ∈ Finset.range (k + 1), logCoeff K i • (x ^ i) q.1) *
              (∑ j ∈ Finset.range (k + 1), logCoeff K j • (y ^ j) q.2) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hsum : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
          rw [substFPS_eq_sum_of_le (logCoeff K) hx (by omega : q.1 ≤ k),
              substFPS_eq_sum_of_le (logCoeff K) hy (by omega : q.2 ≤ k)]
        rw [hsub]
        simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fps_mul_apply, Finset.smul_sum]
      rw [hexp_prod a b ha hb, hexp_prod b a hb ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (logCoeff K i) (logCoeff K j), hpc j i]
    exact h1 (u - 1) (v - 1) (by simp [fps_sub_apply, fps_one_apply, hu])
      (by simp [fps_sub_apply, fps_one_apply, hv]) hpow_comm
  have hexp : expFPS (K := K) (logFPS (K := K) u + logFPS (K := K) v) = u * v := by
    rw [expFPS_add_of_commute hlu hlv hcomm_log, expFPS_logFPS hu, expFPS_logFPS hv]
  rw [← hexp, logFPS_expFPS (by simp [fps_add_apply, hlu, hlv])]

end Substitution

section HopfAndBCH

private lemma tensorMulFPS_one_one {K A : Type*} [CommRing K] [Ring A] [Algebra K A] :
    tensorMulFPS (K := K) (1 : FPS A) (1 : FPS A) = 1 := by
  funext k
  unfold tensorMulFPS
  cases k with
  | zero => simp [fps_one_apply]; rfl
  | succ k =>
    simp only [fps_one_apply, Nat.succ_ne_zero, ite_false]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k + 1 := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := by omega
      simp [h1, h2]
    · simp [h1]

private lemma tensorMulFPS_mul {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (f₁ f₂ g₁ g₂ : FPS A) :
    tensorMulFPS (K := K) (f₁ * f₂) (g₁ * g₂) =
      tensorMulFPS (K := K) f₁ g₁ * tensorMulFPS (K := K) f₂ g₂ := by
  funext k
  rw [fps_mul_apply]
  unfold tensorMulFPS
  simp only [fps_mul_apply]
  have hL : ∑ p ∈ Finset.antidiagonal k,
      (∑ q ∈ Finset.antidiagonal p.1, f₁ q.1 * f₂ q.2) ⊗ₜ[K]
      (∑ r ∈ Finset.antidiagonal p.2, g₁ r.1 * g₂ r.2) =
      ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal p.1, ∑ r ∈ Finset.antidiagonal p.2,
        (f₁ q.1 * f₂ q.2) ⊗ₜ[K] (g₁ r.1 * g₂ r.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  have hR : ∑ p ∈ Finset.antidiagonal k,
      (∑ q ∈ Finset.antidiagonal p.1, f₁ q.1 ⊗ₜ[K] g₁ q.2) *
      (∑ r ∈ Finset.antidiagonal p.2, f₂ r.1 ⊗ₜ[K] g₂ r.2) =
      ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal p.1, ∑ r ∈ Finset.antidiagonal p.2,
        (f₁ q.1 * f₂ r.1) ⊗ₜ[K] (g₁ q.2 * g₂ r.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hL, hR]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨⟨(x.1.2.1 + x.2.1, x.1.2.2 + x.2.2), (x.1.2.1, x.2.1)⟩, (x.1.2.2, x.2.2)⟩)
    (fun y => ⟨⟨(y.1.2.1 + y.2.1, y.1.2.2 + y.2.2), (y.1.2.1, y.2.1)⟩, (y.1.2.2, y.2.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨⟨by omega, trivial⟩, trivial⟩
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
    exact ⟨⟨by omega, trivial⟩, trivial⟩
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    rcases x with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, f⟩⟩
    dsimp at hx ⊢
    congr 1; congr 1
    exact Prod.ext (by omega) (by omega)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    rcases y with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, f⟩⟩
    dsimp at hy ⊢
    congr 1; congr 1
    exact Prod.ext (by omega) (by omega)
  · intro _ _; rfl

private lemma tensorMulFPS_left_eq_mapFPS {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (f : FPS A) :
    tensorMulFPS (K := K) f 1 =
      mapFPS ((Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom) f := by
  funext k
  unfold tensorMulFPS mapFPS
  rw [Finset.sum_eq_single (k, 0)]
  · simp [fps_one_apply]
  · intro p hp hne
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    have hp2 : p.2 ≠ 0 := by intro h0; apply hne; exact Prod.ext (by omega) h0
    simp [fps_one_apply, hp2]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) h

private lemma tensorMulFPS_right_eq_mapFPS {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (g : FPS A) :
    tensorMulFPS (K := K) 1 g =
      mapFPS ((Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A).toRingHom) g := by
  funext k
  unfold tensorMulFPS mapFPS
  rw [Finset.sum_eq_single (0, k)]
  · simp [fps_one_apply]
  · intro p hp hne
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ 0 := by intro h0; apply hne; exact Prod.ext h0 (by omega)
    simp [fps_one_apply, hp1]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h

private lemma tensorMulFPS_commute_one {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (f g : FPS A) :
    Commute (tensorMulFPS (K := K) f 1) (tensorMulFPS (K := K) 1 g) := by
  change tensorMulFPS (K := K) f 1 * tensorMulFPS (K := K) 1 g =
    tensorMulFPS (K := K) 1 g * tensorMulFPS (K := K) f 1
  rw [← tensorMulFPS_mul, ← tensorMulFPS_mul, mul_one, one_mul, one_mul, mul_one]

private lemma isGroupLike_one (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    IsGroupLike (K := K) (L := L) 1 := by
  refine ⟨by simp [fps_one_apply], ?_⟩
  rw [mapFPS_one, tensorMulFPS_one_one]

private lemma isGroupLike_mul {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {g₁ g₂ : FPS (UniversalEnvelopingAlgebra K L)}
    (h₁ : IsGroupLike (K := K) (L := L) g₁) (h₂ : IsGroupLike (K := K) (L := L) g₂) :
    IsGroupLike (K := K) (L := L) (g₁ * g₂) := by
  refine ⟨by rw [fps_mul_zero_coeff, h₁.1, h₂.1, mul_one], ?_⟩
  rw [mapFPS_mul, h₁.2, h₂.2, ← tensorMulFPS_mul]

private lemma isGroupLike_expFPS {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] {f : FPS (UniversalEnvelopingAlgebra K L)}
    (hf : IsPrimitive (K := K) (L := L) f) :
    IsGroupLike (K := K) (L := L) (expFPS (K := K) f) := by
  refine ⟨expFPS_zero_coeff f, ?_⟩
  rw [mapFPS_expFPS (ueaComul K L) f, hf.2]
  have hfL0 : tensorMulFPS (K := K) f 1 0 = 0 := by
    rw [tensorMulFPS_left_eq_mapFPS]; simp [mapFPS, hf.1]
  have hfR0 : tensorMulFPS (K := K) 1 f 0 = 0 := by
    rw [tensorMulFPS_right_eq_mapFPS]; simp [mapFPS, hf.1]
  rw [expFPS_add_of_commute hfL0 hfR0 (tensorMulFPS_commute_one f f)]
  rw [tensorMulFPS_left_eq_mapFPS, tensorMulFPS_right_eq_mapFPS]
  rw [← mapFPS_expFPS (Algebra.TensorProduct.includeLeft :
        UniversalEnvelopingAlgebra K L →ₐ[K]
          UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) f,
      ← mapFPS_expFPS (Algebra.TensorProduct.includeRight :
        UniversalEnvelopingAlgebra K L →ₐ[K]
          UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) f]
  rw [← tensorMulFPS_left_eq_mapFPS, ← tensorMulFPS_right_eq_mapFPS, ← tensorMulFPS_mul,
      mul_one, one_mul]

private lemma isPrimitive_logFPS {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] {g : FPS (UniversalEnvelopingAlgebra K L)}
    (hg : IsGroupLike (K := K) (L := L) g) :
    IsPrimitive (K := K) (L := L) (logFPS (K := K) g) := by
  refine ⟨logFPS_zero_coeff g, ?_⟩
  rw [mapFPS_logFPS (ueaComul K L) g, hg.2]
  have hgg : tensorMulFPS (K := K) g g =
      tensorMulFPS (K := K) g 1 * tensorMulFPS (K := K) 1 g := by
    rw [← tensorMulFPS_mul, mul_one, one_mul]
  have hgL0 : tensorMulFPS (K := K) g 1 0 = 1 := by
    rw [tensorMulFPS_left_eq_mapFPS]; simp [mapFPS, hg.1]; rfl
  have hgR0 : tensorMulFPS (K := K) 1 g 0 = 1 := by
    rw [tensorMulFPS_right_eq_mapFPS]; simp [mapFPS, hg.1]; rfl
  rw [hgg, logFPS_mul_of_commute hgL0 hgR0 (tensorMulFPS_commute_one g g)]
  rw [tensorMulFPS_left_eq_mapFPS, tensorMulFPS_right_eq_mapFPS]
  rw [← mapFPS_logFPS (Algebra.TensorProduct.includeLeft :
        UniversalEnvelopingAlgebra K L →ₐ[K]
          UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) g,
      ← mapFPS_logFPS (Algebra.TensorProduct.includeRight :
        UniversalEnvelopingAlgebra K L →ₐ[K]
          UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) g]
  rw [← tensorMulFPS_left_eq_mapFPS, ← tensorMulFPS_right_eq_mapFPS]

private lemma isPrimitive_neg {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {f : FPS (UniversalEnvelopingAlgebra K L)} (hf : IsPrimitive (K := K) (L := L) f) :
    IsPrimitive (K := K) (L := L) (-f) := by
  refine ⟨by simp [fps_neg_apply, hf.1], ?_⟩
  funext k
  have h := congrFun hf.2 k
  change (ueaComul K L) (-f k) =
    (∑ p ∈ Finset.antidiagonal k, (-f p.1) ⊗ₜ[K] (1 : FPS _) p.2) +
    (∑ p ∈ Finset.antidiagonal k, (1 : FPS _) p.1 ⊗ₜ[K] (-f p.2))
  simp only [map_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg, Finset.sum_neg_distrib]
  change -mapFPS (ueaComul K L).toRingHom f k =
    -(tensorMulFPS (K := K) f 1 k) + -(tensorMulFPS (K := K) 1 f k)
  rw [h]
  simp only [fps_add_apply]
  abel

private lemma isGroupLike_inv {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] {g : FPS (UniversalEnvelopingAlgebra K L)}
    (hg : IsGroupLike (K := K) (L := L) g) :
    ∃ g_inv, IsGroupLike (K := K) (L := L) g_inv ∧ g * g_inv = 1 ∧ g_inv * g = 1 := by
  let f := logFPS (K := K) g
  have hf : IsPrimitive (K := K) (L := L) f := isPrimitive_logFPS hg
  refine ⟨expFPS (K := K) (-f), isGroupLike_expFPS (isPrimitive_neg hf), ?_, ?_⟩
  · have hge : g = expFPS (K := K) f := (expFPS_logFPS hg.1).symm
    conv_lhs => rw [hge]
    rw [← expFPS_add_of_commute hf.1 (by simp [fps_neg_apply, hf.1]) (Commute.neg_right (Commute.refl f)),
        add_neg_cancel, expFPS_zero]
  · have hge : g = expFPS (K := K) f := (expFPS_logFPS hg.1).symm
    conv_lhs => rw [hge]
    rw [← expFPS_add_of_commute (by simp [fps_neg_apply, hf.1]) hf.1 (Commute.neg_left (Commute.refl f)),
        neg_add_cancel, expFPS_zero]

private lemma isPrimitive_linearCurve (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    (x : L) : IsPrimitive (K := K) (L := L) (linearCurve (K := K) x) := by
  refine ⟨by simp [linearCurve], ?_⟩
  rw [tensorMulFPS_left_eq_mapFPS, tensorMulFPS_right_eq_mapFPS]
  funext k
  by_cases hk : k = 1
  · subst hk
    simp only [mapFPS, linearCurve, ite_true, fps_add_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
    exact UniversalEnvelopingAlgebra.lift_ι_apply K _ x
  · simp [mapFPS, linearCurve, hk, fps_add_apply]

private lemma linearCurve_pow {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (x : L) (n k : ℕ) :
    (linearCurve (K := K) x ^ n) k =
      if k = n then (UniversalEnvelopingAlgebra.ι K x) ^ n else 0 := by
  induction n generalizing k with
  | zero => simp [fps_one_apply]
  | succ n ih =>
    rw [pow_succ, fps_mul_apply]
    by_cases hk : k = n + 1
    · subst hk
      rw [Finset.sum_eq_single (n, 1)]
      · simp [ih, linearCurve, pow_succ]
      · intro p hp hne
        have hsum : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
        by_cases hp2 : p.2 = 1
        · have hp1 : p.1 = n := by omega
          exact absurd (Prod.ext hp1 hp2) hne
        · simp [linearCurve, hp2]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : n + 1 = n + 1)) h
    · simp only [hk, ite_false]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 1
      · have hp1 : p.1 ≠ n := by omega
        simp [ih, hp1]
      · simp [linearCurve, hp2]

private lemma expFPS_linearCurve {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (x : L) (k : ℕ) :
    expFPS (K := K) (linearCurve (K := K) x) k =
      (Nat.factorial k : K)⁻¹ • (UniversalEnvelopingAlgebra.ι K x) ^ k := by
  unfold expFPS
  rw [Finset.sum_eq_single k]
  · simp [linearCurve_pow]
  · intro n _ hn
    simp [linearCurve_pow, Ne.symm hn]
  · intro h; simp at h

private lemma neg_linearCurve {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] (x : L) :
    -(linearCurve (K := K) x) = linearCurve (K := K) (-x) := by
  funext k
  by_cases hk : k = 1 <;> simp [fps_neg_apply, linearCurve, hk]

private lemma bch_low_orders (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] (x y : L) :
    bchMul (K := K) (linearCurve (K := K) x) (linearCurve (K := K) y) 1 =
      UniversalEnvelopingAlgebra.ι K (x + y) ∧
    bchMul (K := K) (linearCurve (K := K) x) (linearCurve (K := K) y) 2 =
      (2 : K)⁻¹ • UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ ∧
    bchMul (K := K) (linearCurve (K := K) x) (linearCurve (K := K) y) 3 =
      (12 : K)⁻¹ • UniversalEnvelopingAlgebra.ι K (⁅x, ⁅x, y⁆⁆ + ⁅y, ⁅y, x⁆⁆) ∧
    logFPS (K := K)
      (expFPS (K := K) (linearCurve (K := K) x) * expFPS (K := K) (linearCurve (K := K) y) *
       expFPS (K := K) (-linearCurve (K := K) x) * expFPS (K := K) (-linearCurve (K := K) y)) 2 =
      UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ := by
  let _ : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (UniversalEnvelopingAlgebra K L) := LieAlgebra.ofAssociativeAlgebra
  let a : UniversalEnvelopingAlgebra K L := UniversalEnvelopingAlgebra.ι K x
  let b : UniversalEnvelopingAlgebra K L := UniversalEnvelopingAlgebra.ι K y
  let ex := expFPS (K := K) (linearCurve (K := K) x)
  let ey := expFPS (K := K) (linearCurve (K := K) y)
  let h := ex * ey - 1
  have hdef : ex * ey - 1 = h := rfl
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hf3 : (Nat.factorial 3 : K) = 6 := by norm_num [Nat.factorial]
  have hex0 : ex 0 = 1 := expFPS_zero_coeff _
  have hey0 : ey 0 = 1 := expFPS_zero_coeff _
  have hex1 : ex 1 = a := by simp [ex, expFPS_linearCurve, a]
  have hey1 : ey 1 = b := by simp [ey, expFPS_linearCurve, b]
  have hex2 : ex 2 = (2 : K)⁻¹ • (a * a) := by
    simp [ex, expFPS_linearCurve, a, sq]
  have hey2 : ey 2 = (2 : K)⁻¹ • (b * b) := by
    simp [ey, expFPS_linearCurve, b, sq]
  have hex3 : ex 3 = (6 : K)⁻¹ • (a * a * a) := by
    simp [ex, expFPS_linearCurve, a, hf3, pow_succ]
  have hey3 : ey 3 = (6 : K)⁻¹ • (b * b * b) := by
    simp [ey, expFPS_linearCurve, b, hf3, pow_succ]
  have h0 : h 0 = 0 := by
    simp [h, ex, ey, fps_sub_apply, fps_mul_zero_coeff, expFPS_zero_coeff, fps_one_apply]
  have h1 : h 1 = a + b := by
    change (∑ p ∈ Finset.antidiagonal 1, ex p.1 * ey p.2) - (1 : FPS _) 1 = a + b
    rw [ha1, Finset.sum_pair (by decide)]
    simp [hex0, hey0, hex1, hey1, fps_one_apply, add_comm]
  have h2 : h 2 = (2 : K)⁻¹ • (a * a) + a * b + (2 : K)⁻¹ • (b * b) := by
    change (∑ p ∈ Finset.antidiagonal 2, ex p.1 * ey p.2) - (1 : FPS _) 2 = _
    rw [ha2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [hex0, hey0, hex1, hey1, hex2, hey2, one_mul, mul_one, fps_one_apply,
      show (2 : ℕ) ≠ 0 by decide, ite_false, sub_zero]
    abel
  have h3 : h 3 = (6 : K)⁻¹ • (a * a * a) + (2 : K)⁻¹ • (a * a * b) +
      (2 : K)⁻¹ • (a * b * b) + (6 : K)⁻¹ • (b * b * b) := by
    change (∑ p ∈ Finset.antidiagonal 3, ex p.1 * ey p.2) - (1 : FPS _) 3 = _
    rw [ha3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [hex0, hey0, hex1, hey1, hex2, hey2, hex3, hey3, one_mul, mul_one, fps_one_apply,
      show (3 : ℕ) ≠ 0 by decide, ite_false, sub_zero, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel
  have hh2 : (h ^ 2) 2 = h 1 * h 1 := by
    rw [pow_two, fps_mul_apply, ha2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [h0]
  have hh2_3 : (h ^ 2) 3 = h 1 * h 2 + h 2 * h 1 := by
    rw [pow_two, fps_mul_apply, ha3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp [h0]
  have hh3_3 : (h ^ 3) 3 = h 1 * h 1 * h 1 := by
    rw [pow_succ, fps_mul_apply, ha3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    have hh2_0 : (h ^ 2) 0 = 0 := fps_pow_eq_zero_of_lt h0 (by decide)
    have hh2_1 : (h ^ 2) 1 = 0 := fps_pow_eq_zero_of_lt h0 (by decide)
    simp [h0, hh2_0, hh2_1, hh2]
  have hlie_xy : UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ = a * b - b * a := by
    simp [a, b, Ring.lie_def]
  have hlie_xxy : UniversalEnvelopingAlgebra.ι K ⁅x, ⁅x, y⁆⁆ =
      a * a * b - (2 : K) • (a * b * a) + b * a * a := by
    have h1' := (UniversalEnvelopingAlgebra.ι K).map_lie x ⁅x, y⁆
    rw [Ring.lie_def, hlie_xy] at h1'
    change UniversalEnvelopingAlgebra.ι K ⁅x, ⁅x, y⁆⁆ = _
    rw [h1']
    simp only [a, b, two_smul]
    noncomm_ring
  have hlie_yyx : UniversalEnvelopingAlgebra.ι K ⁅y, ⁅y, x⁆⁆ =
      b * b * a - (2 : K) • (b * a * b) + a * b * b := by
    have h1' := (UniversalEnvelopingAlgebra.ι K).map_lie y ⁅y, x⁆
    have hlie_yx : UniversalEnvelopingAlgebra.ι K ⁅y, x⁆ = b * a - a * b := by
      simp [a, b, Ring.lie_def]
    rw [Ring.lie_def, hlie_yx] at h1'
    change UniversalEnvelopingAlgebra.ι K ⁅y, ⁅y, x⁆⁆ = _
    rw [h1']
    simp only [a, b, two_smul]
    noncomm_ring
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h3ne : (3 : K) ≠ 0 := by norm_num
  have h6ne : (6 : K) ≠ 0 := by norm_num
  have h12ne : (12 : K) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · change logFPS (K := K) (ex * ey) 1 = _
    unfold logFPS
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton, hdef]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, inv_one, mul_one, one_smul, pow_one]
    rw [h1, map_add]
  · change logFPS (K := K) (ex * ey) 2 = _
    unfold logFPS
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), hdef]
    simp only [Nat.sub_self, show 2 - 1 = 1 by decide, pow_zero, pow_one, Nat.cast_one,
      Nat.cast_ofNat, inv_one, mul_one, one_smul, neg_mul, one_mul]
    rw [hh2, h1, h2, hlie_xy]
    have hmul2 : (2 : K) • ((2 : K)⁻¹ • (a * a) + a * b + (2 : K)⁻¹ • (b * b) +
        (-(2 : K)⁻¹) • ((a + b) * (a + b))) =
        (2 : K) • ((2 : K)⁻¹ • (a * b - b * a)) := by
      simp only [smul_add, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ h2ne, one_smul,
        mul_add, add_mul]
      simp only [two_smul]
      noncomm_ring
    exact smul_right_injective _ h2ne hmul2
  · change logFPS (K := K) (ex * ey) 3 = _
    unfold logFPS
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hdef]
    simp only [Nat.sub_self, show 2 - 1 = 1 by decide, show 3 - 1 = 2 by decide,
      pow_zero, pow_one, show (-1 : K) ^ 2 = 1 by norm_num, neg_mul, one_mul,
      Nat.cast_one, Nat.cast_ofNat, inv_one, mul_one, one_smul]
    rw [hh2_3, hh3_3, h1, h2, h3, map_add, hlie_xxy, hlie_yyx]
    have hmul12 : (12 : K) • (
        ((6 : K)⁻¹ • (a * a * a) + (2 : K)⁻¹ • (a * a * b) +
          (2 : K)⁻¹ • (a * b * b) + (6 : K)⁻¹ • (b * b * b)) +
        ((-(2 : K)⁻¹) • ((a + b) * ((2 : K)⁻¹ • (a * a) + a * b + (2 : K)⁻¹ • (b * b)) +
          ((2 : K)⁻¹ • (a * a) + a * b + (2 : K)⁻¹ • (b * b)) * (a + b)) +
        (3 : K)⁻¹ • ((a + b) * (a + b) * (a + b)))) =
        (12 : K) • ((12 : K)⁻¹ • (a * a * b - (2 : K) • (a * b * a) + b * a * a +
          (b * b * a - (2 : K) • (b * a * b) + a * b * b))) := by
      have c12_6 : (12 : K) * (6 : K)⁻¹ = 2 := by field_simp [h6ne]; norm_num
      have c12_2 : (12 : K) * (2 : K)⁻¹ = 6 := by field_simp [h2ne]; norm_num
      have c12_3 : (12 : K) * (3 : K)⁻¹ = 4 := by field_simp [h3ne]; norm_num
      have c12_4 : (12 : K) * ((2 : K)⁻¹ * (2 : K)⁻¹) = 3 := by field_simp [h2ne]; norm_num
      have c12_12 : (12 : K) * (12 : K)⁻¹ = 1 := mul_inv_cancel₀ h12ne
      have c12_12_2 : (12 : K) * ((12 : K)⁻¹ * (2 : K)) = 2 := by field_simp [h12ne]
      simp only [smul_add, smul_sub, smul_neg, neg_smul, mul_add, add_mul,
        smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul,
        c12_6, c12_2, c12_3, c12_4, c12_12, c12_12_2, one_smul]
      have s2 : ∀ z : UniversalEnvelopingAlgebra K L, (2 : K) • z = z + z := fun z => two_smul K z
      have s3 : ∀ z : UniversalEnvelopingAlgebra K L, (3 : K) • z = z + z + z := fun z => by
        rw [show (3 : K) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
      have s4 : ∀ z : UniversalEnvelopingAlgebra K L, (4 : K) • z = z + z + z + z := fun z => by
        rw [show (4 : K) = 2 + 2 by norm_num, add_smul, two_smul]; abel
      have s6 : ∀ z : UniversalEnvelopingAlgebra K L, (6 : K) • z = z + z + z + z + z + z := fun z => by
        rw [show (6 : K) = 3 + 3 by norm_num, add_smul, s3]; abel
      simp only [s2, s3, s4, s6]
      noncomm_ring
    exact smul_right_injective _ h12ne hmul12
  · let enx := expFPS (K := K) (-linearCurve (K := K) x)
    let eny := expFPS (K := K) (-linearCurve (K := K) y)
    have henx : ∀ k, enx k = (Nat.factorial k : K)⁻¹ • (-a) ^ k := fun k => by
      dsimp only [enx]
      rw [neg_linearCurve, expFPS_linearCurve, map_neg]
    have heny : ∀ k, eny k = (Nat.factorial k : K)⁻¹ • (-b) ^ k := fun k => by
      dsimp only [eny]
      rw [neg_linearCurve, expFPS_linearCurve, map_neg]
    have henx0 : enx 0 = 1 := expFPS_zero_coeff _
    have heny0 : eny 0 = 1 := expFPS_zero_coeff _
    have henx1 : enx 1 = -a := by simp [henx]
    have heny1 : eny 1 = -b := by simp [heny]
    have henx2 : enx 2 = (2 : K)⁻¹ • (a * a) := by
      simp [henx, sq]
    have heny2 : eny 2 = (2 : K)⁻¹ • (b * b) := by
      simp [heny, sq]
    let C := ex * ey * enx * eny
    have hC0 : C 0 = 1 := by
      simp [C, ex, ey, enx, eny, fps_mul_zero_coeff, expFPS_zero_coeff]
    have hxy1 : (ex * ey) 1 = a + b := by
      rw [fps_mul_apply, ha1, Finset.sum_pair (by decide)]
      simp [hex0, hey0, hex1, hey1, add_comm]
    have hnxy1 : (enx * eny) 1 = -a + -b := by
      rw [fps_mul_apply, ha1, Finset.sum_pair (by decide)]
      simp [henx0, heny0, henx1, heny1, add_comm]
    have hC1 : C 1 = 0 := by
      have hCeq : C = (ex * ey) * (enx * eny) := by simp [C, mul_assoc]
      rw [hCeq, fps_mul_apply, ha1, Finset.sum_pair (by decide)]
      simp [fps_mul_zero_coeff, hex0, hey0, henx0, heny0, hxy1, hnxy1]
      abel
    have hC2 : C 2 = a * b - b * a := by
      have hxy2 : (ex * ey) 2 = (2 : K)⁻¹ • (a * a) + a * b + (2 : K)⁻¹ • (b * b) := by
        rw [fps_mul_apply, ha2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp only [hex0, hey0, hex1, hey1, hex2, hey2, one_mul, mul_one]
        abel
      have hnxy2 : (enx * eny) 2 = (2 : K)⁻¹ • (a * a) + a * b + (2 : K)⁻¹ • (b * b) := by
        rw [fps_mul_apply, ha2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp only [henx0, heny0, henx1, heny1, henx2, heny2, one_mul, mul_one, neg_mul_neg]
        abel
      have hCeq : C = (ex * ey) * (enx * eny) := by simp [C, mul_assoc]
      rw [hCeq, fps_mul_apply, ha2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [fps_mul_zero_coeff, hex0, hey0, henx0, heny0, one_mul, mul_one,
        hxy1, hnxy1, hxy2, hnxy2]
      have hmul2 : (2 : K) • (((2 : K)⁻¹ • (a * a) + a * b + (2 : K)⁻¹ • (b * b)) +
          ((a + b) * (-a + -b) + ((2 : K)⁻¹ • (a * a) + a * b + (2 : K)⁻¹ • (b * b)))) =
          (2 : K) • (a * b - b * a) := by
        simp only [smul_add, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
        simp only [two_smul]
        noncomm_ring
      exact smul_right_injective _ h2ne hmul2
    change logFPS (K := K) C 2 = UniversalEnvelopingAlgebra.ι K ⁅x, y⁆
    unfold logFPS
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have hc10 : (C - 1) 0 = 0 := by simp [fps_sub_apply, fps_one_apply, hC0]
    have hc11 : (C - 1) 1 = 0 := by simp [fps_sub_apply, fps_one_apply, hC1]
    have hc12 : (C - 1) 2 = a * b - b * a := by simp [fps_sub_apply, fps_one_apply, hC2]
    have hc22 : ((C - 1 : FPS (UniversalEnvelopingAlgebra K L)) ^ 2) 2 = 0 := by
      rw [pow_two, fps_mul_apply, ha2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp [hc10, hc11]
    simp [hc12, hc22, hlie_xy]

end HopfAndBCH

theorem OMA.solution : type_of% @OMA.S_mo_383152.main := by
  intro K _ _ L _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact ⟨expFPS_zero_coeff f, logFPS_expFPS hf⟩
  · intro g hg
    exact ⟨logFPS_zero_coeff g, expFPS_logFPS hg⟩
  · refine ⟨isGroupLike_one K L, fun g₁ g₂ h₁ h₂ => isGroupLike_mul h₁ h₂, fun g hg => isGroupLike_inv hg⟩
  · exact ⟨fun f hf => isGroupLike_expFPS hf, fun g hg => isPrimitive_logFPS hg⟩
  · refine ⟨fun X Y hX hY => isPrimitive_logFPS (isGroupLike_mul (isGroupLike_expFPS hX) (isGroupLike_expFPS hY)),
      fun x y => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := bch_low_orders K L x y
    exact ⟨isPrimitive_linearCurve K L x, h1, h2, h3, h4⟩
  · intro V _ _ _ _ ρ
    let Φ := (UniversalEnvelopingAlgebra.lift K ρ).toRingHom
    refine ⟨fun g₁ g₂ => mapFPS_mul Φ g₁ g₂,
      fun f => mapFPS_expFPS (UniversalEnvelopingAlgebra.lift K ρ) f,
      fun g hg => ?_⟩
    obtain ⟨g_inv, _, hmul1, hmul2⟩ := isGroupLike_inv hg
    refine ⟨mapFPS Φ g_inv, ?_, ?_⟩
    · rw [← mapFPS_mul, hmul1, mapFPS_one]
    · rw [← mapFPS_mul, hmul2, mapFPS_one]
