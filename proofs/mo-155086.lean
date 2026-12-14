import OMAStatements.S_mo_155086
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-
Crux. Every alternating bilinear form in odd dimension has a nonzero kernel.

∀ (k : ℕ) (B : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ),
  IsBilinear B →
  (∀ x : Fin (2 * k + 1) → ℝ, B x x = 0) →
  ∃ u : Fin (2 * k + 1) → ℝ, u ≠ 0 ∧
    ∀ y : Fin (2 * k + 1) → ℝ, B u y = 0.
-/

open OMA.S_mo_155086
open scoped BigOperators

private theorem skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (halt : ∀ x, B x x = 0)
    (x y : V) : B x y = -B y x := by
  have h := halt (x + y)
  rw [hB.1, hB.2.2.1, hB.2.2.1, halt, halt] at h
  linarith

private def evalLeft {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (y : V) : V →ₗ[ℝ] ℝ where
  toFun x := B x y
  map_add' x x' := hB.1 x x' y
  map_smul' c x := hB.2.1 c x y

private def evalRight {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsBilinear B) (x : V) : V →ₗ[ℝ] ℝ where
  toFun y := B x y
  map_add' y y' := hB.2.2.1 x y y'
  map_smul' c y := hB.2.2.2 c x y

private theorem coordSum {n : ℕ} (u : Fin n → ℝ) :
    (∑ i, u i • Pi.single i (1 : ℝ)) = u := by
  ext j
  simp [Pi.single_apply]

private theorem oddKernel (k : ℕ) (B : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ)
    (hB : IsBilinear B) (halt : ∀ x, B x x = 0) : ∃ u, u ≠ 0 ∧ u ∈ sympKernel B := by
  classical
  let n := 2 * k + 1
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => B (e i) (e j)
  have htrans : A.transpose = -A := by
    ext i j
    exact skew hB halt (e j) (e i)
  have hsign : (-1 : ℝ) ^ Fintype.card (Fin n) = -1 := by
    simp [n, pow_add, pow_mul]
  have hdet : A.det = 0 := by
    have h := Matrix.det_transpose A
    rw [htrans, Matrix.det_neg, hsign, neg_one_mul] at h
    linarith
  obtain ⟨u, hu, huk⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := A)).2 hdet
  refine ⟨u, hu, ?_⟩
  change ∀ y, B u y = 0
  have he (j : Fin n) : B u (e j) = 0 := by
    change evalLeft hB (e j) u = 0
    rw [← coordSum u, map_sum]
    simpa [evalLeft, Matrix.vecMul, dotProduct, A, e] using congrFun huk j
  intro y
  change evalRight hB u y = 0
  rw [← coordSum y, map_sum]
  change (∑ i, evalRight hB u (y i • e i)) = 0
  simp [map_smul, evalRight, he]

private theorem lieZeroLeft {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (y : V) : br 0 y = 0 := by
  simpa only [zero_smul] using hbr.2.1 0 0 y

private theorem lieZeroRight {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (x : V) : br x 0 = 0 := by
  simpa only [zero_smul] using hbr.2.2.2.1 0 x 0

private theorem lieSkew {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (x y : V) : br x y = -br y x := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [hbr.1, hbr.2.2.1, hbr.2.2.2.2.1, zero_add, add_zero] using
    hbr.2.2.2.2.1 (x + y)

private theorem lieNegRight {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (x y : V) : br x (-y) = -br x y := by
  simpa only [neg_one_smul] using hbr.2.2.2.1 (-1) x y

private theorem lieCyclic {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (x y z : V) :
    br (br x y) z + br (br y z) x + br (br z x) y = 0 := by
  rw [lieSkew hbr (br x y) z, lieSkew hbr (br y z) x, lieSkew hbr (br z x) y]
  calc
    _ = -(br x (br y z) + br y (br z x) + br z (br x y)) := by abel
    _ = 0 := by rw [hbr.2.2.2.2.2, neg_zero]

private theorem kksCocycle {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} {g : V → V → ℝ}
    (hbr : IsLieBracket br) (hg : IsBilinear g) (w : V) : IsCE2Cocycle br (kksForm br g w) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> unfold kksForm
  · intro x₁ x₂ y
    rw [hbr.1, hg.2.2.1]
  · intro c x y
    rw [hbr.2.1, hg.2.2.2]
  · intro x y₁ y₂
    rw [hbr.2.2.1, hg.2.2.1]
  · intro c x y
    rw [hbr.2.2.2.1, hg.2.2.2]
  · intro x
    rw [hbr.2.2.2.2.1]
    exact (evalRight hg w).map_zero
  · intro x y z
    rw [← hg.2.2.1, ← hg.2.2.1, lieCyclic hbr]
    exact (evalRight hg w).map_zero

private theorem kksKernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} {g : V → V → ℝ} (hg : IsAdInvariantInner br g) (w x : V) :
    x ∈ sympKernel (kksForm br g w) ↔ br w x = 0 := by
  change (∀ y, g w (br x y) = 0) ↔ _
  simp only [← hg.2.2.2 w x]
  exact ⟨hg.2.2.1 _, fun h y => h ▸ (evalLeft hg.1 y).map_zero⟩

private theorem kksInvariant {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} {g : V → V → ℝ} (hbr : IsLieBracket br) (hg : IsAdInvariantInner br g)
    (w h x y : V) (hwh : br w h = 0) :
    kksForm br g w (br h x) y + kksForm br g w x (br h y) = 0 := by
  have hj := hbr.2.2.2.2.2 h x y
  rw [lieSkew hbr y h, lieNegRight hbr, lieSkew hbr y (br h x)] at hj
  have hb : br (br h x) y + br x (br h y) = br h (br x y) := by
    calc
      _ = br h (br x y) - (br h (br x y) + -br x (br h y) + -br (br h x) y) := by abel
      _ = _ := by rw [hj, sub_zero]
  unfold kksForm
  rw [← hg.1.2.2.1, hb, ← hg.2.2.2, hwh]
  exact (evalLeft hg.1 _).map_zero

private theorem kksSingular {V : Type*} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} {g : V → V → ℝ} (hbr : IsLieBracket br) (hg : IsAdInvariantInner br g)
    (hn : ∃ x : V, x ≠ 0) (w : V) : ∃ x, x ≠ 0 ∧ x ∈ sympKernel (kksForm br g w) := by
  by_cases hw : w = 0
  · obtain ⟨x, hx⟩ := hn
    exact ⟨x, hx, (kksKernel hg w x).2 (hw ▸ lieZeroLeft hbr x)⟩
  · exact ⟨w, hw, (kksKernel hg w w).2 (hbr.2.2.2.2.1 w)⟩

private theorem productMixed {Z S : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup S] [Module ℝ S] {br : S → S → S} (hbr : IsLieBracket br) (hp : IsPerfectLie br)
    {B : (Z × S) → (Z × S) → ℝ}
    (hB : IsCE2Cocycle (fun a b => ((0 : Z), br a.2 b.2)) B)
    (z : Z) (s : S) : B (z, 0) (0, s) = 0 ∧ B (0, s) (z, 0) = 0 := by
  have hxy (x y : S) : B (0, br x y) (z, 0) = 0 := by
    have h := hB.2.2 (0, x) (0, y) (z, 0)
    change B (0, br x y) (z, 0) + B (0, br y 0) (0, x) + B (0, br 0 x) (0, y) = 0 at h
    have hz (a : Z × S) : B 0 a = 0 := (evalLeft hB.1 a).map_zero
    simpa only [lieZeroRight hbr, lieZeroLeft hbr, ← Prod.zero_eq_mk, hz, add_zero] using h
  have hs : B (0, s) (z, 0) = 0 := by
    obtain ⟨k, x, y, rfl⟩ := hp s
    let f : S →ₗ[ℝ] ℝ := (evalLeft hB.1 (z, 0)).comp (LinearMap.inr ℝ Z S)
    change f (∑ i, br (x i) (y i)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hxy (x i) (y i)
  exact ⟨by rw [skew hB.1 hB.2.1, hs, neg_zero], hs⟩

private theorem productSplit {Z S : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup S] [Module ℝ S] {B : (Z × S) → (Z × S) → ℝ}
    (hB : IsBilinear B) (hm : ∀ z s, B (z, 0) (0, s) = 0 ∧ B (0, s) (z, 0) = 0)
    (z₁ z₂ : Z) (s₁ s₂ : S) : B (z₁, s₁) (z₂, s₂) = B (z₁, 0) (z₂, 0) + B (0, s₁) (0, s₂) := by
  have pair (z : Z) (s : S) : (z, 0) + (0, s) = (z, s) := by ext <;> simp
  conv_lhs => rw [← pair z₁ s₁, ← pair z₂ s₂]
  simp only [hB.1, hB.2.2.1, (hm z₁ s₂).1, (hm z₂ s₁).2, add_zero, zero_add]

private theorem productKernel {Z S : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup S] [Module ℝ S] {B : (Z × S) → (Z × S) → ℝ}
    (hB : IsBilinear B) (hm : ∀ z s, B (z, 0) (0, s) = 0 ∧ B (0, s) (z, 0) = 0)
    (z : Z) (s : S) : (z, s) ∈ sympKernel B ↔
      z ∈ sympKernel (fun a b => B (a, 0) (b, 0)) ∧ s ∈ sympKernel (fun a b => B (0, a) (0, b)) := by
  have hz (a : Z × S) : B a 0 = 0 := (evalRight hB a).map_zero
  change (∀ p, B (z, s) p = 0) ↔ (∀ a, B (z, 0) (a, 0) = 0) ∧ (∀ b, B (0, s) (0, b) = 0)
  constructor
  · intro h
    constructor
    · intro a
      have ha := h (a, 0)
      rwa [productSplit hB hm, ← Prod.zero_eq_mk, hz, add_zero] at ha
    · intro b
      have hb := h (0, b)
      rwa [productSplit hB hm, ← Prod.zero_eq_mk, hz, zero_add] at hb
  · rintro ⟨ha, hb⟩ ⟨a, b⟩
    rw [productSplit hB hm, ha, hb, add_zero]

private abbrev R3 := ℝ × ℝ × ℝ

private def e₁ : R3 := (1, 0, 0)
private def e₂ : R3 := (0, 1, 0)
private def e₃ : R3 := (0, 0, 1)

private theorem soLie : IsLieBracket so3Bracket := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x x' y
    ext <;> simp [so3Bracket] <;> ring
  · intro c x y
    ext <;> simp [so3Bracket, smul_eq_mul] <;> ring
  · intro x y y'
    ext <;> simp [so3Bracket] <;> ring
  · intro c x y
    ext <;> simp [so3Bracket, smul_eq_mul] <;> ring
  · intro x
    ext <;> simp [so3Bracket, mul_comm]
  · intro x y z
    ext <;> simp [so3Bracket] <;> ring

private theorem soExpansion (x : R3) : x = x.1 • e₁ + x.2.1 • e₂ + x.2.2 • e₃ := by
  ext <;> simp [e₁, e₂, e₃, smul_eq_mul]

private theorem soPerfect : IsPerfectLie so3Bracket := by
  intro x
  have h₂₃ : so3Bracket e₂ e₃ = e₁ := by norm_num [so3Bracket, e₁, e₂, e₃]
  have h₃₁ : so3Bracket e₃ e₁ = e₂ := by norm_num [so3Bracket, e₁, e₂, e₃]
  have h₁₂ : so3Bracket e₁ e₂ = e₃ := by norm_num [so3Bracket, e₁, e₂, e₃]
  refine ⟨3, ![e₂, e₃, e₁], ![x.1 • e₃, x.2.1 • e₁, x.2.2 • e₂], ?_⟩
  simpa [Fin.sum_univ_three, soLie.2.2.2.1, h₂₃, h₃₁, h₁₂, add_assoc] using soExpansion x

private theorem soInner : IsAdInvariantInner so3Bracket so3Dot := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x x' y
    simp [so3Dot] <;> ring
  · intro c x y
    simp [so3Dot, smul_eq_mul] <;> ring
  · intro x y y'
    simp [so3Dot] <;> ring
  · intro c x y
    simp [so3Dot, smul_eq_mul] <;> ring
  · intro x y
    simp [so3Dot, mul_comm]
  · intro x hx
    have h₁ := hx e₁
    have h₂ := hx e₂
    have h₃ := hx e₃
    simp [so3Dot, e₁, e₂, e₃] at h₁ h₂ h₃
    ext <;> assumption
  · intro x y z
    simp [so3Dot, so3Bracket] <;> ring

private theorem soClassify (B : R3 → R3 → ℝ) : IsCE2Cocycle so3Bracket B ↔
    ∃! w : R3, ∀ x y, B x y = kksForm so3Bracket so3Dot w x y := by
  constructor
  · intro hB
    let w : R3 := (B e₂ e₃, B e₃ e₁, B e₁ e₂)
    refine ⟨w, ?_, ?_⟩
    · intro x y
      conv_lhs => rw [soExpansion x, soExpansion y]
      simp only [hB.1.1, hB.1.2.1, hB.1.2.2.1, hB.1.2.2.2, hB.2.1,
        skew hB.1 hB.2.1 e₂ e₁, skew hB.1 hB.2.1 e₁ e₃, skew hB.1 hB.2.1 e₃ e₂,
        w, kksForm, so3Bracket, so3Dot]
      ring
    · intro v hv
      have h₁ := hv e₂ e₃
      have h₂ := hv e₃ e₁
      have h₃ := hv e₁ e₂
      simp [kksForm, so3Bracket, so3Dot, e₁, e₂, e₃] at h₁ h₂ h₃
      ext <;> first | exact h₁.symm | exact h₂.symm | exact h₃.symm
  · rintro ⟨w, hw, _⟩
    have he : B = kksForm so3Bracket so3Dot w := funext fun x => funext (hw x)
    rw [he]
    exact kksCocycle soLie soInner.1 w

private theorem soParallel (w : R3) (hw : w ≠ 0) (x : R3) :
    so3Bracket w x = 0 ↔ ∃ c : ℝ, x = c • w := by
  constructor
  · intro h
    rcases w with ⟨a, b, c⟩
    rcases x with ⟨d, e, f⟩
    have h₁ : b * f - c * e = 0 := congrArg Prod.fst h
    have h₂ : c * d - a * f = 0 := congrArg (fun p : R3 => p.2.1) h
    have h₃ : a * e - b * d = 0 := congrArg (fun p : R3 => p.2.2) h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hc : c ≠ 0 := by
          intro hc
          exact hw (by simp [ha, hb, hc])
        refine ⟨f / c, ?_⟩
        change (d, e, f) = (f / c * a, f / c * b, f / c * c)
        ext <;> dsimp <;> field_simp [hc] <;> nlinarith only [h₁, h₂, h₃]
      · refine ⟨e / b, ?_⟩
        change (d, e, f) = (e / b * a, e / b * b, e / b * c)
        ext <;> dsimp <;> field_simp [hb] <;> nlinarith only [h₁, h₂, h₃]
    · refine ⟨d / a, ?_⟩
      change (d, e, f) = (d / a * a, d / a * b, d / a * c)
      ext <;> dsimp <;> field_simp [ha] <;> nlinarith only [h₁, h₂, h₃]
  · rintro ⟨c, rfl⟩
    rw [soLie.2.2.2.1, soLie.2.2.2.2.1, smul_zero]

private theorem soNonzero : ∃ x : R3, x ≠ 0 := by
  refine ⟨e₁, fun h => ?_⟩
  have h₁ : (1 : ℝ) = 0 := congrArg Prod.fst h
  exact one_ne_zero h₁

private theorem torusBilinear (k : ℕ) : IsBilinear (torusStdForm k) := by
  unfold IsBilinear torusStdForm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u u' v
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  · intro c u v
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro u v v'
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  · intro c u v
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem torusCocycle (k : ℕ) :
    IsCE2Cocycle (fun _ _ : Fin (2 * k) → ℝ => 0) (torusStdForm k) := by
  refine ⟨torusBilinear k, ?_, ?_⟩
  · intro u
    simp [torusStdForm, mul_comm]
  · intro u v t
    have h (a : Fin (2 * k) → ℝ) : torusStdForm k 0 a = 0 := (evalLeft (torusBilinear k) a).map_zero
    simp only [h, add_zero]

private def evenIndex {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.val, by omega⟩

private def oddIndex {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.val + 1, by omega⟩

private theorem evenIndex_injective {k : ℕ} : Function.Injective (@evenIndex k) := by
  intro i j h
  apply Fin.ext
  have hv : 2 * i.val = 2 * j.val := congrArg Fin.val h
  omega

private theorem oddIndex_injective {k : ℕ} : Function.Injective (@oddIndex k) := by
  intro i j h
  apply Fin.ext
  have hv : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val h
  omega

private theorem evenIndex_ne_oddIndex {k : ℕ} (i j : Fin k) : evenIndex i ≠ oddIndex j := by
  intro h
  have hv : 2 * i.val = 2 * j.val + 1 := congrArg Fin.val h
  omega

private theorem torusKernel (k : ℕ) (u : Fin (2 * k) → ℝ) (hu : u ∈ sympKernel (torusStdForm k)) :
    u = 0 := by
  change ∀ v, torusStdForm k u v = 0 at hu
  have he (i : Fin k) : u (evenIndex i) = 0 := by
    let v : Fin (2 * k) → ℝ := Pi.single (oddIndex i) 1
    have h := hu v
    change (∑ j, (u (evenIndex j) * v (oddIndex j) - u (oddIndex j) * v (evenIndex j))) = 0 at h
    rw [Finset.sum_eq_single i] at h
    · simpa [v, Pi.single_apply, evenIndex_ne_oddIndex, Ne.symm (evenIndex_ne_oddIndex i i)] using h
    · intro j _ hji
      have hj : oddIndex i ≠ oddIndex j := fun h => hji (oddIndex_injective h.symm)
      simp [v, Pi.single_apply, hj, Ne.symm (evenIndex_ne_oddIndex j i)]
    · simp
  have ho (i : Fin k) : u (oddIndex i) = 0 := by
    let v : Fin (2 * k) → ℝ := Pi.single (evenIndex i) 1
    have h := hu v
    change (∑ j, (u (evenIndex j) * v (oddIndex j) - u (oddIndex j) * v (evenIndex j))) = 0 at h
    rw [Finset.sum_eq_single i] at h
    · simpa [v, Pi.single_apply, evenIndex_ne_oddIndex] using h
    · intro j _ hji
      have hj : evenIndex i ≠ evenIndex j := fun h => hji (evenIndex_injective h.symm)
      simp [v, Pi.single_apply, hj, evenIndex_ne_oddIndex]
    · simp
  funext j
  change u j = 0
  let i : Fin k := ⟨j.val / 2, by omega⟩
  by_cases hj : j.val % 2 = 0
  · have h : evenIndex i = j := by
      apply Fin.ext
      change 2 * (j.val / 2) = j.val
      omega
    rw [← h, he]
  · have h : oddIndex i = j := by
      apply Fin.ext
      change 2 * (j.val / 2) + 1 = j.val
      omega
    rw [← h, ho]

private theorem sumCocycle {Z S : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup S] [Module ℝ S] {br : S → S → S} {A : Z → Z → ℝ} {B : S → S → ℝ}
    (hA : IsCE2Cocycle (fun _ _ => 0) A) (hB : IsCE2Cocycle br B) :
    IsCE2Cocycle (fun a b : Z × S => (0, br a.2 b.2))
      (fun a b => A a.1 b.1 + B a.2 b.2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a a' b
    simp only [Prod.fst_add, Prod.snd_add, hA.1.1, hB.1.1]
    ring
  · intro c a b
    change A (c • a.1) b.1 + B (c • a.2) b.2 = c * (A a.1 b.1 + B a.2 b.2)
    rw [hA.1.2.1, hB.1.2.1, mul_add]
  · intro a b b'
    simp only [Prod.fst_add, Prod.snd_add, hA.1.2.2.1, hB.1.2.2.1]
    ring
  · intro c a b
    change A a.1 (c • b.1) + B a.2 (c • b.2) = c * (A a.1 b.1 + B a.2 b.2)
    rw [hA.1.2.2.2, hB.1.2.2.2, mul_add]
  · intro a
    simp only [hA.2.1, hB.2.1, add_zero]
  · intro a b c
    have hz (z : Z) : A 0 z = 0 := (evalLeft hA.1 z).map_zero
    simpa only [hz, zero_add] using hB.2.2 a.2 b.2 c.2

private theorem sumKernel {Z S : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup S] [Module ℝ S] {A : Z → Z → ℝ} {B : S → S → ℝ}
    (hA : IsBilinear A) (hB : IsBilinear B) (z : Z) (s : S) :
    (z, s) ∈ sympKernel (fun a b => A a.1 b.1 + B a.2 b.2) ↔
      z ∈ sympKernel A ∧ s ∈ sympKernel B := by
  change (∀ p : Z × S, A z p.1 + B s p.2 = 0) ↔ (∀ a, A z a = 0) ∧ (∀ b, B s b = 0)
  have hAz : A z 0 = 0 := (evalRight hA z).map_zero
  have hBz : B s 0 = 0 := (evalRight hB s).map_zero
  constructor
  · intro h
    exact ⟨fun a => by simpa only [hBz, add_zero] using h (a, 0),
      fun b => by simpa only [hAz, zero_add] using h (0, b)⟩
  · rintro ⟨ha, hb⟩ ⟨a, b⟩
    simp only [ha, hb, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_155086.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Z S _ _ _ _ br hbr hp B hB
    have hm := productMixed hbr hp hB
    exact ⟨hm, productSplit hB.1 hm, productKernel hB.1 hm⟩
  · intro S _ _ br g hbr hg
    exact ⟨kksCocycle hbr hg.1, kksKernel hg, kksInvariant hbr hg, kksSingular hbr hg⟩
  · refine ⟨⟨soLie, soPerfect, soInner⟩, soClassify, ?_, ?_⟩
    · intro w
      refine ⟨?_, ?_, kksSingular soLie soInner soNonzero w⟩
      · rintro rfl x
        exact (kksKernel soInner 0 x).2 (lieZeroLeft soLie x)
      · intro hw x
        exact (kksKernel soInner w x).trans (soParallel w hw x)
    · intro k w hw
      dsimp only
      have hT := torusCocycle k
      have hW := kksCocycle soLie soInner.1 w
      refine ⟨sumCocycle hT hW, ?_⟩
      intro z s
      rw [sumKernel hT.1 hW.1, kksKernel soInner, soParallel w hw]
      exact and_congr ⟨torusKernel k z, fun hz => by
        subst z
        exact fun y => (evalLeft hT.1 y).map_zero⟩ Iff.rfl
  · refine ⟨fun k => ⟨torusCocycle k, torusKernel k⟩, ?_⟩
    intro k B hB
    exact oddKernel k B hB.1 hB.2.1
