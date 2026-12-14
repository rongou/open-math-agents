import OMAStatements.S_mo_156836
import Mathlib
-- Credit: @pankajarm
-- Proof: explicit determinant-one 2x2 matrices for Steinitz splitting, induction for the sweep,
-- determinant/Laplace argument for cancellation, projective splitting for Levy's decomposition,
-- and Z[sqrt -5] with H = (2, 1 + sqrt -5) (norm argument) for the explicit witness.

namespace OMA.X182W4

open OMA.S_mo_156836 nonZeroDivisors

variable {D K : Type} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]

/-- A `2 × 2` matrix with entries in `K` and determinant one, acting between products of
submodules of `K`. -/
noncomputable def matEquiv (P1 P2 Q1 Q2 : Submodule D K) (x1 x2 y1 y2 : K)
    (hdet : x1 * y2 - x2 * y1 = 1)
    (f11 : ∀ a ∈ P1, x1 * a ∈ Q1) (f12 : ∀ a ∈ P2, x2 * a ∈ Q1)
    (f21 : ∀ a ∈ P1, y1 * a ∈ Q2) (f22 : ∀ a ∈ P2, y2 * a ∈ Q2)
    (b11 : ∀ u ∈ Q1, y2 * u ∈ P1) (b12 : ∀ w ∈ Q2, x2 * w ∈ P1)
    (b21 : ∀ u ∈ Q1, y1 * u ∈ P2) (b22 : ∀ w ∈ Q2, x1 * w ∈ P2) :
    (↥P1 × ↥P2) ≃ₗ[D] (↥Q1 × ↥Q2) where
  toFun p := (⟨x1 * p.1 + x2 * p.2, Q1.add_mem (f11 _ p.1.2) (f12 _ p.2.2)⟩,
    ⟨y1 * p.1 + y2 * p.2, Q2.add_mem (f21 _ p.1.2) (f22 _ p.2.2)⟩)
  invFun r := (⟨y2 * r.1 - x2 * r.2, P1.sub_mem (b11 _ r.1.2) (b12 _ r.2.2)⟩,
    ⟨-(y1 * r.1) + x1 * r.2, P2.add_mem (P2.neg_mem (b21 _ r.1.2)) (b22 _ r.2.2)⟩)
  map_add' p p' := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add] <;> ring
  map_smul' d p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Algebra.smul_def,
      RingHom.id_apply] <;> ring
  left_inv p := by
    ext
    · show y2 * (x1 * p.1 + x2 * p.2) - x2 * (y1 * p.1 + y2 * p.2) = (p.1 : K)
      linear_combination (p.1 : K) * hdet
    · show -(y1 * (x1 * p.1 + x2 * p.2)) + x1 * (y1 * p.1 + y2 * p.2) = (p.2 : K)
      linear_combination (p.2 : K) * hdet
  right_inv r := by
    ext
    · show x1 * (y2 * r.1 - x2 * r.2) + x2 * (-(y1 * r.1) + x1 * r.2) = (r.1 : K)
      linear_combination (r.1 : K) * hdet
    · show y1 * (y2 * r.1 - x2 * r.2) + y2 * (-(y1 * r.1) + x1 * r.2) = (r.2 : K)
      linear_combination (r.2 : K) * hdet

theorem matEquiv_apply (P1 P2 Q1 Q2 : Submodule D K) (x1 x2 y1 y2 : K)
    (hdet : x1 * y2 - x2 * y1 = 1) f11 f12 f21 f22 b11 b12 b21 b22 (p : ↥P1 × ↥P2) :
    ((matEquiv P1 P2 Q1 Q2 x1 x2 y1 y2 hdet f11 f12 f21 f22 b11 b12 b21 b22 p).1 : K) =
      x1 * p.1 + x2 * p.2 ∧
    ((matEquiv P1 P2 Q1 Q2 x1 x2 y1 y2 hdet f11 f12 f21 f22 b11 b12 b21 b22 p).2 : K) =
      y1 * p.1 + y2 * p.2 := ⟨rfl, rfl⟩

theorem matEquiv_symm_apply (P1 P2 Q1 Q2 : Submodule D K) (x1 x2 y1 y2 : K)
    (hdet : x1 * y2 - x2 * y1 = 1) f11 f12 f21 f22 b11 b12 b21 b22 (r : ↥Q1 × ↥Q2) :
    (((matEquiv P1 P2 Q1 Q2 x1 x2 y1 y2 hdet f11 f12 f21 f22 b11 b12 b21 b22).symm r).1 : K) =
      y2 * r.1 - x2 * r.2 ∧
    (((matEquiv P1 P2 Q1 Q2 x1 x2 y1 y2 hdet f11 f12 f21 f22 b11 b12 b21 b22).symm r).2 : K) =
      -(y1 * r.1) + x1 * r.2 := ⟨rfl, rfl⟩

/-- Mapping of product submodules under a linear equivalence of products. -/
theorem map_prod_eq {M1 M2 N1 N2 : Type} [AddCommGroup M1] [Module D M1] [AddCommGroup M2]
    [Module D M2] [AddCommGroup N1] [Module D N1] [AddCommGroup N2] [Module D N2]
    (Φ : (M1 × M2) ≃ₗ[D] (N1 × N2)) (S1 : Submodule D M1) (S2 : Submodule D M2)
    (T1 : Submodule D N1) (T2 : Submodule D N2)
    (hf : ∀ p : M1 × M2, p.1 ∈ S1 → p.2 ∈ S2 → (Φ p).1 ∈ T1 ∧ (Φ p).2 ∈ T2)
    (hb : ∀ r : N1 × N2, r.1 ∈ T1 → r.2 ∈ T2 → (Φ.symm r).1 ∈ S1 ∧ (Φ.symm r).2 ∈ S2) :
    (S1.prod S2).map Φ.toLinearMap = T1.prod T2 := by
  ext r
  simp only [Submodule.mem_map, Submodule.mem_prod]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact hf p h1 h2
  · rintro ⟨h1, h2⟩
    exact ⟨Φ.symm r, hb r h1 h2, by simp⟩

/-- The `D`-module `↥(1 : Submodule D K)` is isomorphic to `D`. -/
noncomputable def oneEquiv : ↥(1 : Submodule D K) ≃ₗ[D] D :=
  (LinearEquiv.ofEq _ _ (Submodule.one_eq_range (R := D) (A := K))).trans
    (LinearEquiv.ofInjective (Algebra.linearMap D K)
      (IsFractionRing.injective D K)).symm

theorem oneEquiv_spec (u : ↥(1 : Submodule D K)) :
    algebraMap D K (oneEquiv u) = (u : K) := by
  unfold oneEquiv
  simp only [LinearEquiv.trans_apply]
  set v := LinearEquiv.ofEq _ _ (Submodule.one_eq_range (R := D) (A := K)) u with hv
  have h1 := congrArg Subtype.val
    ((LinearEquiv.ofInjective (Algebra.linearMap D K) (IsFractionRing.injective D K)).apply_symm_apply v)
  exact h1


open FractionalIdeal in
theorem incl (x : K) (P Q : FractionalIdeal D⁰ K) (h : spanSingleton D⁰ x * P ≤ Q) :
    ∀ a ∈ (P : Submodule D K), x * a ∈ (Q : Submodule D K) :=
  fun a ha => h (mem_singleton_mul.2 ⟨a, ha, rfl⟩)

/-- `↥(1 : FractionalIdeal)` is isomorphic to `D`. -/
noncomputable def oneE : ↥((1 : FractionalIdeal D⁰ K) : Submodule D K) ≃ₗ[D] D :=
  (LinearEquiv.ofEq _ _ (FractionalIdeal.coe_one)).trans oneEquiv

theorem oneE_spec (u : ↥((1 : FractionalIdeal D⁰ K) : Submodule D K)) :
    algebraMap D K (oneE u) = (u : K) := oneEquiv_spec _

theorem oneE_symm_spec (d : D) :
    ((oneE (K := K)).symm d : K) = algebraMap D K d := by
  rw [← oneE_spec ((oneE (K := K)).symm d), LinearEquiv.apply_symm_apply]

open FractionalIdeal in
theorem memL (L : Ideal D) (d : D) (h : algebraMap D K d ∈ (L : FractionalIdeal D⁰ K)) :
    d ∈ L := by
  obtain ⟨d', hd', he⟩ := (mem_coeIdeal D⁰).1 h
  rwa [IsFractionRing.injective D K he] at hd'

open FractionalIdeal in
theorem addM {a b : K} {I : FractionalIdeal D⁰ K} (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  mem_coe.1 (Submodule.add_mem _ (mem_coe.2 ha) (mem_coe.2 hb))

open FractionalIdeal in
theorem subM {a b : K} {I : FractionalIdeal D⁰ K} (ha : a ∈ I) (hb : b ∈ I) : a - b ∈ I :=
  mem_coe.1 (Submodule.sub_mem _ (mem_coe.2 ha) (mem_coe.2 hb))

open FractionalIdeal in
theorem memS {a b : K} {I J : FractionalIdeal D⁰ K} (hb : b ∈ I) (h : spanSingleton D⁰ a * I ≤ J) :
    a * b ∈ J := h (mem_singleton_mul.2 ⟨b, hb, rfl⟩)

open FractionalIdeal in
theorem part2 [IsDedekindDomain D] (A₁ A₂ : FractionalIdeal D⁰ K) (L₁ L₂ : Ideal D)
    (h1 : A₁ ≠ 0) (h2 : A₂ ≠ 0) (hL2 : L₂ ≠ 0) (hL : L₂ ≤ L₁) :
    ∃ Φ : (FracMod A₁ × FracMod A₂) ≃ₗ[D] (D × FracMod (A₁ * A₂)),
      ((idealScaled L₁ A₁).prod (idealScaled L₂ A₂)).map Φ.toLinearMap =
        Submodule.prod L₁ (idealScaled L₂ (A₁ * A₂)) := by
  classical
  have hL1 : L₁ ≠ 0 := fun h => hL2 (by rw [h] at hL; exact le_antisymm hL bot_le)
  set F1 : FractionalIdeal D⁰ K := (L₁ : FractionalIdeal D⁰ K) with hF1
  set F2 : FractionalIdeal D⁰ K := (L₂ : FractionalIdeal D⁰ K) with hF2
  have hF1z : F1 ≠ 0 := by rw [hF1, ne_eq, coeIdeal_eq_zero]; exact hL1
  have hF2z : F2 ≠ 0 := by rw [hF2, ne_eq, coeIdeal_eq_zero]; exact hL2
  have hF1le : F1 ≤ 1 := coeIdeal_le_one
  have hF2le : F2 ≤ F1 := (coeIdeal_le_coeIdeal K).2 hL
  have hA2i : A₂⁻¹ ≠ 0 := inv_ne_zero h2
  obtain ⟨x2, hx2, hx2z⟩ : ∃ x2 ∈ A₂⁻¹, x2 ≠ (0 : K) := by
    by_contra hc
    push Not at hc
    apply hA2i
    ext t
    exact ⟨fun ht => by rw [hc t ht]; exact zero_mem _, fun ht => by
      rw [(mem_zero_iff _).1 ht]; exact zero_mem _⟩
  set J := spanSingleton D⁰ x2 * A₂ with hJ
  set C := F2 * F1⁻¹ with hC
  have hJle : J ≤ 1 := by
    rw [hJ, ← inv_mul_cancel₀ h2]
    exact mul_le_mul_left (spanSingleton_le_iff_mem.2 hx2) _
  have hCle : C ≤ 1 := by
    rw [hC, ← mul_inv_cancel₀ hF1z]
    exact mul_le_mul_left hF2le _
  have ha1 : J * C ≤ 1 := by
    calc J * C ≤ 1 * 1 := mul_le_mul' hJle hCle
      _ = 1 := one_mul 1
  have ha0 : J * C ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ h2) (mul_ne_zero hF2z (inv_ne_zero hF1z))
    rwa [ne_eq, spanSingleton_eq_zero_iff]
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq ha1 ha0 h1
  have hxA : spanSingleton D⁰ x * A₁ ≤ 1 := by
    intro t ht
    rw [← hx]
    exact (mem_add _ _ _).2 ⟨0, zero_mem _, t, ht, zero_add t⟩
  have h1mem : (1 : K) ∈ J * C + spanSingleton D⁰ x * A₁ := by
    rw [hx]; exact one_mem_one _
  obtain ⟨c, hc, i, hi, hci⟩ := (mem_add _ _ _).1 h1mem
  rw [hJ, mul_assoc] at hc
  obtain ⟨z, hz, rfl⟩ := mem_singleton_mul.1 hc
  obtain ⟨y, hy, rfl⟩ := mem_singleton_mul.1 hi
  have hdet : x * y - x2 * (-z) = 1 := by linear_combination hci
  have hzA : spanSingleton D⁰ z ≤ A₂ := by
    rw [spanSingleton_le_iff_mem]
    have : A₂ * C ≤ A₂ := by
      calc A₂ * C ≤ A₂ * 1 := mul_le_mul' le_rfl hCle
        _ = A₂ := mul_one _
    exact this hz
  have hzA' : spanSingleton D⁰ (-z) ≤ A₂ :=
    spanSingleton_le_iff_mem.2 (mem_coe.1 (Submodule.neg_mem _ (mem_coe.2 (spanSingleton_le_iff_mem.1 hzA))))
  have hyA : spanSingleton D⁰ y ≤ A₁ := spanSingleton_le_iff_mem.2 hy
  have hzC : spanSingleton D⁰ (-z) ≤ A₂ * C :=
    spanSingleton_le_iff_mem.2 (mem_coe.1 (Submodule.neg_mem _ (mem_coe.2 hz)))
  have f21 : spanSingleton D⁰ (-z) * A₁ ≤ A₁ * A₂ := by
    rw [mul_comm A₁]; exact mul_le_mul_left hzA' _
  have f22 : spanSingleton D⁰ y * A₂ ≤ A₁ * A₂ := mul_le_mul_left hyA _
  have b11 : spanSingleton D⁰ y * 1 ≤ A₁ := by rw [mul_one]; exact hyA
  have b12 : spanSingleton D⁰ x2 * (A₁ * A₂) ≤ A₁ := by
    calc spanSingleton D⁰ x2 * (A₁ * A₂) = A₁ * J := by rw [hJ]; ring
      _ ≤ A₁ * 1 := mul_le_mul' le_rfl hJle
      _ = A₁ := mul_one _
  have b21 : spanSingleton D⁰ (-z) * 1 ≤ A₂ := by rw [mul_one]; exact hzA'
  have b22 : spanSingleton D⁰ x * (A₁ * A₂) ≤ A₂ := by
    calc spanSingleton D⁰ x * (A₁ * A₂) = (spanSingleton D⁰ x * A₁) * A₂ := by ring
      _ ≤ 1 * A₂ := mul_le_mul' hxA le_rfl
      _ = A₂ := one_mul _
  let Φ0 := matEquiv (A₁ : Submodule D K) (A₂ : Submodule D K)
    ((1 : FractionalIdeal D⁰ K) : Submodule D K) ((A₁ * A₂ : FractionalIdeal D⁰ K) : Submodule D K)
    x x2 (-z) y hdet (incl _ _ _ hxA) (incl _ _ _ hJle) (incl _ _ _ f21) (incl _ _ _ f22)
    (incl _ _ _ b11) (incl _ _ _ b12) (incl _ _ _ b21) (incl _ _ _ b22)
  let Φ : (FracMod A₁ × FracMod A₂) ≃ₗ[D] (D × FracMod (A₁ * A₂)) :=
    Φ0.trans (LinearEquiv.prodCongr oneE (LinearEquiv.refl D _))
  refine ⟨Φ, map_prod_eq Φ _ _ _ _ ?_ ?_⟩
  · rintro ⟨p1, p2⟩ hp1 hp2
    have hp1' : (p1 : K) ∈ F1 * A₁ := hp1
    have hp2' : (p2 : K) ∈ F2 * A₂ := hp2
    constructor
    · show oneE (Φ0 (p1, p2)).1 ∈ L₁
      apply memL (K := K)
      rw [oneE_spec]
      show x * (p1 : K) + x2 * (p2 : K) ∈ F1
      refine addM (memS hp1' ?_) (memS hp2' ?_)
      · calc spanSingleton D⁰ x * (F1 * A₁) = F1 * (spanSingleton D⁰ x * A₁) := by ring
          _ ≤ F1 * 1 := mul_le_mul' le_rfl hxA
          _ = F1 := mul_one _
      · calc spanSingleton D⁰ x2 * (F2 * A₂) = F2 * J := by rw [hJ]; ring
          _ ≤ F2 * 1 := mul_le_mul' le_rfl hJle
          _ ≤ F1 := by rw [mul_one]; exact hF2le
    · show ((Φ0 (p1, p2)).2 : K) ∈ F2 * (A₁ * A₂)
      show (-z) * (p1 : K) + y * (p2 : K) ∈ F2 * (A₁ * A₂)
      refine addM (memS hp1' ?_) (memS hp2' ?_)
      · calc spanSingleton D⁰ (-z) * (F1 * A₁) ≤ (A₂ * C) * (F1 * A₁) := mul_le_mul' hzC le_rfl
          _ = F2 * (A₁ * A₂) * (F1⁻¹ * F1) := by rw [hC]; ring
          _ = F2 * (A₁ * A₂) := by rw [inv_mul_cancel₀ hF1z, mul_one]
      · calc spanSingleton D⁰ y * (F2 * A₂) ≤ A₁ * (F2 * A₂) := mul_le_mul' hyA le_rfl
          _ = F2 * (A₁ * A₂) := by ring
  · rintro ⟨r1, r2⟩ hr1 hr2
    have hu : algebraMap D K r1 ∈ F1 := mem_coeIdeal_of_mem _ hr1
    have hw : (r2 : K) ∈ F2 * (A₁ * A₂) := hr2
    have hsymm : Φ.symm (r1, r2) = Φ0.symm ((oneE (K := K)).symm r1, r2) := rfl
    rw [hsymm]
    constructor
    · show (y * ((oneE (K := K)).symm r1 : K) - x2 * (r2 : K)) ∈ F1 * A₁
      rw [oneE_symm_spec]
      refine subM (memS hu ?_) (memS hw ?_)
      · calc spanSingleton D⁰ y * F1 ≤ A₁ * F1 := mul_le_mul' hyA le_rfl
          _ = F1 * A₁ := mul_comm _ _
      · calc spanSingleton D⁰ x2 * (F2 * (A₁ * A₂)) = F2 * A₁ * J := by rw [hJ]; ring
          _ ≤ F2 * A₁ * 1 := mul_le_mul' le_rfl hJle
          _ ≤ F1 * A₁ := by rw [mul_one]; exact mul_le_mul' hF2le le_rfl
    · show (-((-z) * ((oneE (K := K)).symm r1 : K)) + x * (r2 : K)) ∈ F2 * A₂
      rw [oneE_symm_spec]
      refine addM (mem_coe.1 (Submodule.neg_mem _ (mem_coe.2 (memS hu ?_)))) (memS hw ?_)
      · calc spanSingleton D⁰ (-z) * F1 ≤ (A₂ * C) * F1 := mul_le_mul' hzC le_rfl
          _ = F2 * A₂ * (F1⁻¹ * F1) := by rw [hC]; ring
          _ = F2 * A₂ := by rw [inv_mul_cancel₀ hF1z, mul_one]
      · calc spanSingleton D⁰ x * (F2 * (A₁ * A₂)) = F2 * A₂ * (spanSingleton D⁰ x * A₁) := by ring
          _ ≤ F2 * A₂ * 1 := mul_le_mul' le_rfl hxA
          _ = F2 * A₂ := mul_one _

theorem part1 [IsDedekindDomain D] (H : FractionalIdeal D⁰ K) (hH : H ≠ 0) :
    Nonempty ((FracMod (H⁻¹) × FracMod H) ≃ₗ[D] (D × D)) := by
  obtain ⟨Φ, -⟩ := part2 H H⁻¹ ⊤ ⊤ hH (inv_ne_zero hH) (by simp) le_rfl
  have e : ((H * H⁻¹ : FractionalIdeal D⁰ K) : Submodule D K) =
      ((1 : FractionalIdeal D⁰ K) : Submodule D K) := by rw [mul_inv_cancel₀ hH]
  exact ⟨(LinearEquiv.prodComm D _ _).trans (Φ.trans (LinearEquiv.prodCongr (LinearEquiv.refl D D)
    ((LinearEquiv.ofEq _ _ e).trans oneE)))⟩


theorem map_eq_of_iff {M N : Type} [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]
    (Φ : M ≃ₗ[D] N) (S : Submodule D M) (T : Submodule D N) (h : ∀ x, x ∈ S ↔ Φ x ∈ T) :
    S.map Φ.toLinearMap = T := by
  ext y
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (h x).1 hx
  · intro hy; exact ⟨Φ.symm y, (h _).2 (by simpa using hy), by simp⟩

theorem mem_of_map_eq {M N : Type} [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]
    (Φ : M ≃ₗ[D] N) (S : Submodule D M) (T : Submodule D N) (h : S.map Φ.toLinearMap = T) (x : M) :
    x ∈ S ↔ Φ x ∈ T := by
  rw [← h]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    have : y = x := Φ.injective he
    rwa [← this]

/-- swap the first two factors -/
def swapMid (M N P : Type) [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]
    [AddCommGroup P] [Module D P] : (M × (N × P)) ≃ₗ[D] (N × (M × P)) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun y := (y.2.1, (y.1, y.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem mem_idealScaled (L : Ideal D) (A : FractionalIdeal D⁰ K) (p : FracMod A) :
    p ∈ idealScaled L A ↔ (p : K) ∈ (L : FractionalIdeal D⁰ K) * A := Iff.rfl

theorem sweep [IsDedekindDomain D] (r : ℕ) (A : Fin (r + 1) → FractionalIdeal D⁰ K)
    (L : Fin (r + 1) → Ideal D) (hA : ∀ i, A i ≠ 0) (hL : ∀ i, L i ≠ 0)
    (hmono : ∀ i j : Fin (r + 1), i ≤ j → L j ≤ L i) :
    ∃ Φ : (∀ i : Fin (r + 1), FracMod (A i)) ≃ₗ[D] ((Fin r → D) × FracMod (∏ i, A i)),
      (Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))).map Φ.toLinearMap =
        (Submodule.pi Set.univ (fun i : Fin r => L i.castSucc)).prod
          (idealScaled (L (Fin.last r)) (∏ i, A i)) := by
  induction r with
  | zero =>
    have h : ((A default : FractionalIdeal D⁰ K) : Submodule D K) =
        ((∏ i, A i : FractionalIdeal D⁰ K) : Submodule D K) := by
      rw [Fin.prod_univ_one]; rfl
    let Φ0 : (∀ i : Fin 1, FracMod (A i)) ≃ₗ[D] ((Fin 0 → D) × FracMod (∏ i, A i)) :=
      ((LinearEquiv.piUnique D (fun i : Fin 1 => FracMod (A i))).trans
        (LinearEquiv.ofEq _ _ h)).trans LinearEquiv.uniqueProd.symm
    have hc : ∀ x, ((Φ0 x).2 : K) = ((x 0 : FracMod (A 0)) : K) := fun x => rfl
    refine ⟨Φ0, map_eq_of_iff _ _ _ fun x => ?_⟩
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_prod,
      IsEmpty.forall_iff, true_and]
    rw [mem_idealScaled, hc, Fin.prod_univ_one]
    constructor
    · intro hx; exact hx 0
    · intro hx i
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      exact hx
  | succ r ih =>
    obtain ⟨Φt, hΦt⟩ := ih (fun i => A i.succ) (fun i => L i.succ) (fun i => hA _)
      (fun i => hL _) (fun i j hij => hmono _ _ (Fin.succ_le_succ_iff.2 hij))
    have hP : (∏ i : Fin (r + 1), A i.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => hA _
    obtain ⟨Φ2, hΦ2⟩ := part2 (A 0) (∏ i : Fin (r + 1), A i.succ) (L 0) (L (Fin.last r).succ)
      (hA 0) hP (hL _) (hmono _ _ (Fin.zero_le _))
    have h : ((A 0 * ∏ i : Fin (r + 1), A i.succ : FractionalIdeal D⁰ K) : Submodule D K) =
        ((∏ i, A i : FractionalIdeal D⁰ K) : Submodule D K) := by
      congr 1; exact (Fin.prod_univ_succ A).symm
    let Φ := (((((((Fin.consLinearEquiv D (fun i => FracMod (A i))).symm.trans
      (LinearEquiv.prodCongr (LinearEquiv.refl D _) Φt)).trans (swapMid _ _ _)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl D _) Φ2)).trans (swapMid _ _ _)).trans
      (LinearEquiv.prodAssoc D _ _ _).symm).trans
      (LinearEquiv.prodCongr (Fin.consLinearEquiv D (fun _ => D)) (LinearEquiv.ofEq _ _ h)))
    have happ1 : ∀ x, (Φ x).1 = Fin.cons (Φ2 (x 0, (Φt (fun i => x i.succ)).2)).1
        (Φt (fun i => x i.succ)).1 := fun x => rfl
    have happ2 : ∀ x, ((Φ x).2 : K) = ((Φ2 (x 0, (Φt (fun i => x i.succ)).2)).2 : K) :=
      fun x => rfl
    refine ⟨Φ, map_eq_of_iff _ _ _ fun x => ?_⟩
    have e1 := mem_of_map_eq _ _ _ hΦt (fun i => x i.succ)
    have e2 := mem_of_map_eq _ _ _ hΦ2 (x 0, (Φt (fun i => x i.succ)).2)
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_prod] at e1 e2 ⊢
    rw [happ1, Fin.forall_fin_succ, e1]
    have h2 : (Φ x).2 ∈ idealScaled (L (Fin.last (r + 1))) (∏ i, A i) ↔
        (Φ2 (x 0, (Φt fun i => x i.succ).2)).2 ∈
          idealScaled (L (Fin.last r).succ) (A 0 * ∏ i : Fin (r + 1), A i.succ) := by
      rw [mem_idealScaled, mem_idealScaled, happ2, Fin.succ_last, Fin.prod_univ_succ A]
    have hc : ∀ (a : D) (b : Fin r → D), (∀ i : Fin (r + 1),
        (Fin.cons a b : Fin (r + 1) → D) i ∈ L i.castSucc) ↔
          a ∈ L 0 ∧ ∀ i : Fin r, b i ∈ L i.castSucc.succ := by
      intro a b
      rw [Fin.forall_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Fin.succ_castSucc]
    rw [hc, h2]
    tauto

theorem part3 [IsDedekindDomain D] (r : ℕ) (hr : 1 ≤ r)
    (A : Fin r → FractionalIdeal (nonZeroDivisors D) K) (L : Fin r → Ideal D)
    (hA : ∀ i, A i ≠ 0) (hL : ∀ i, L i ≠ 0) (hmono : ∀ i j : Fin r, i ≤ j → L j ≤ L i) :
    ∃ Φ : (∀ i : Fin r, FracMod (A i)) ≃ₗ[D] ((Fin (r - 1) → D) × FracMod (∏ i : Fin r, A i)),
      (Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))).map Φ.toLinearMap =
        (Submodule.pi Set.univ (fun i : Fin (r - 1) => L ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)).prod
          (idealScaled (L ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) (∏ i : Fin r, A i)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  exact sweep s A L hA hL hmono

theorem exists_ne_zero_mem (J : FractionalIdeal D⁰ K) (hJ : J ≠ 0) : ∃ j ∈ J, j ≠ (0 : K) := by
  by_contra hc
  push Not at hc
  apply hJ
  ext t
  exact ⟨fun ht => by rw [hc t ht]; exact FractionalIdeal.zero_mem _, fun ht => by
    rw [(FractionalIdeal.mem_zero_iff _).1 ht]; exact FractionalIdeal.zero_mem _⟩

/-- coordinates in `K` -/
noncomputable def compL (n : ℕ) (J : FractionalIdeal D⁰ K) :
    ((Fin n → D) × FracMod J) →ₗ[D] (Fin (n + 1) → K) where
  toFun p := Fin.snoc (fun k => algebraMap D K (p.1 k)) (p.2 : K)
  map_add' p q := by
    ext k
    induction k using Fin.lastCases with
    | last => simp
    | cast k => simp
  map_smul' d p := by
    ext k
    induction k using Fin.lastCases with
    | last => simp [Algebra.smul_def]
    | cast k => simp [Algebra.smul_def]

theorem part4 (n : ℕ) (J : FractionalIdeal D⁰ K) (hJ : J ≠ 0)
    (he : Nonempty (((Fin n → D) × FracMod J) ≃ₗ[D] (Fin (n + 1) → D))) :
    IsPrincipalFractional J := by
  classical
  obtain ⟨e⟩ := he
  obtain ⟨j0, hj0, hj0z⟩ := exists_ne_zero_mem J hJ
  let v0 : FracMod J := ⟨j0, hj0⟩
  let w : Fin (n + 1) → K := fun l => algebraMap D K (e (0, v0) l) / j0
  have fJ : ∀ x : FracMod J, ∀ l, algebraMap D K (e (0, x) l) = (x : K) * w l := by
    intro x l
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := D) ((x : K) / j0)
    have hB : algebraMap D K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have h2 : algebraMap D K a * j0 = algebraMap D K b * x := by
      rw [div_eq_div_iff hB hj0z] at hab; linear_combination hab
    have hsm : b • x = a • v0 := by
      ext; simp only [Submodule.coe_smul, Algebra.smul_def, v0]; rw [h2]
    have hsm2 : b • e (0, x) = a • e (0, v0) := by
      rw [← LinearEquiv.map_smul, ← LinearEquiv.map_smul, Prod.smul_mk, Prod.smul_mk,
        smul_zero, smul_zero, hsm]
    have h1 : algebraMap D K b * algebraMap D K (e (0, x) l) =
        algebraMap D K a * algebraMap D K (e (0, v0) l) := by
      rw [← map_mul, ← map_mul]
      have := congrFun hsm2 l
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]
    have h3 : algebraMap D K b * (algebraMap D K (e (0, x) l) * j0 -
        (x : K) * algebraMap D K (e (0, v0) l)) = 0 := by
      linear_combination j0 * h1 + algebraMap D K (e (0, v0) l) * h2
    have h4 := (mul_eq_zero.1 h3).resolve_left hB
    simp only [w]
    field_simp
    linear_combination h4
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun l i =>
    Fin.snoc (α := fun _ => K) (fun i' => algebraMap D K (e (Pi.single i' 1, 0) l)) (w l) i
  let N' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun k l =>
    compL n J (e.symm (Pi.single l 1)) k
  have hmul : ∀ c : Fin (n + 1) → D, ∀ k,
      ∑ l, N' k l * algebraMap D K (c l) = compL n J (e.symm c) k := by
    intro c k
    have hc : c = ∑ l, c l • Pi.single l 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, N', Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, mul_comm]
  have hNN : N' * N = 1 := by
    ext k i
    rw [Matrix.mul_apply]
    induction i using Fin.lastCases with
    | last =>
      have : ∑ l, N' k l * N l (Fin.last n) =
          (∑ l, N' k l * algebraMap D K (e (0, v0) l)) / j0 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [N, Matrix.of_apply, Fin.snoc_last, w]
        ring
      rw [this, hmul, LinearEquiv.symm_apply_apply]
      induction k using Fin.lastCases with
      | last => simp [compL, v0, hj0z]
      | cast k =>
        simp [compL, Matrix.one_apply]
    | cast i =>
      have : ∑ l, N' k l * N l (Fin.castSucc i) =
          ∑ l, N' k l * algebraMap D K (e (Pi.single i 1, 0) l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [N, Matrix.of_apply, Fin.snoc_castSucc]
      rw [this, hmul, LinearEquiv.symm_apply_apply]
      induction k using Fin.lastCases with
      | last => simp [compL, Matrix.one_apply, (Fin.castSucc_lt_last i).ne']
      | cast k =>
        simp [compL, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hdet : N'.det * N.det = 1 := by rw [← Matrix.det_mul, hNN, Matrix.det_one]
  set u := N'.det with hu
  have huJ : u ∈ J := by
    rw [hu, Matrix.det_succ_row N' (Fin.last n)]
    refine Submodule.sum_mem (J : Submodule D K) fun j _ => ?_
    have hsub : N'.submatrix (Fin.last n).succAbove j.succAbove =
        (algebraMap D K).mapMatrix
          (Matrix.of fun k j' => (e.symm (Pi.single (j.succAbove j') 1)).1 k) := by
      ext k j'
      simp [N', compL, Fin.succAbove_last]
    rw [hsub, ← RingHom.map_det]
    have hz : N' (Fin.last n) j ∈ (J : Submodule D K) := by
      simp only [N', Matrix.of_apply, compL, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
      exact (e.symm (Pi.single j 1)).2.2
    have := Submodule.smul_mem (J : Submodule D K)
      ((-1) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
        (Matrix.of fun k j' => (e.symm (Pi.single (j.succAbove j') 1)).1 k).det) hz
    rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_one] at this
    convert this using 1
    ring
  refine ⟨u, left_ne_zero_of_mul_eq_one hdet, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ : ∃ d : D, algebraMap D K d = x * N.det := by
      let Mx : Matrix (Fin (n + 1)) (Fin (n + 1)) D := Matrix.of fun l i =>
        Fin.snoc (α := fun _ => D) (fun i' => e (Pi.single i' 1, 0) l)
          (e (0, ⟨x, hx⟩) l) i
      refine ⟨Mx.det, ?_⟩
      rw [RingHom.map_det]
      have : N.updateCol (Fin.last n) (x • fun l => N l (Fin.last n)) =
          (algebraMap D K).mapMatrix Mx := by
        ext l i
        induction i using Fin.lastCases with
        | last =>
          simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
            Matrix.map_apply, Mx, N, Matrix.of_apply, Fin.snoc_last]
          rw [fJ]
        | cast i =>
          rw [Matrix.updateCol_ne (Fin.castSucc_lt_last i).ne]
          simp [Mx, N]
      rw [← this, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
    refine ⟨d, ?_⟩
    rw [hd, mul_assoc, mul_comm N.det, hdet, mul_one]
  · rintro ⟨d, rfl⟩
    have := Submodule.smul_mem (J : Submodule D K) d huJ
    rwa [Algebra.smul_def] at this


/-- `Fin.snoc` as a linear equivalence. -/
def snocL (s : ℕ) : ((Fin s → D) × D) ≃ₗ[D] (Fin (s + 1) → D) where
  toFun p := Fin.snoc (α := fun _ => D) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last s))
  map_add' p q := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  map_smul' c p := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  left_inv p := by simp
  right_inv f := by simp

/-- the inverse of a principal generator map -/
noncomputable def genMap (J : FractionalIdeal D⁰ K) (u : K)
    (hu : ∀ x : K, x ∈ J ↔ ∃ d : D, algebraMap D K d * u = x) : D →ₗ[D] FracMod J where
  toFun d := ⟨algebraMap D K d * u, (hu _).2 ⟨d, rfl⟩⟩
  map_add' a b := by ext; simp [add_mul]
  map_smul' a b := by ext; simp [Algebra.smul_def, mul_assoc]

theorem genMap_bij (J : FractionalIdeal D⁰ K) (u : K) (hu0 : u ≠ 0)
    (hu : ∀ x : K, x ∈ J ↔ ∃ d : D, algebraMap D K d * u = x) :
    Function.Bijective (genMap J u hu) := ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [genMap, LinearMap.coe_mk, AddHom.coe_mk] at h'
      exact IsFractionRing.injective D K (mul_right_cancel₀ hu0 h'),
    fun p => by
      obtain ⟨d, hd⟩ := (hu p).1 p.2
      exact ⟨d, Subtype.ext hd⟩⟩

noncomputable def princEquiv (J : FractionalIdeal D⁰ K) (u : K) (hu0 : u ≠ 0)
    (hu : ∀ x : K, x ∈ J ↔ ∃ d : D, algebraMap D K d * u = x) : FracMod J ≃ₗ[D] D :=
  (LinearEquiv.ofBijective (genMap J u hu) (genMap_bij J u hu0 hu)).symm

theorem princEquiv_spec (J : FractionalIdeal D⁰ K) (u : K) (hu0 : u ≠ 0)
    (hu : ∀ x : K, x ∈ J ↔ ∃ d : D, algebraMap D K d * u = x) (p : FracMod J) :
    algebraMap D K (princEquiv J u hu0 hu p) * u = p := by
  have := (LinearEquiv.ofBijective (genMap J u hu) (genMap_bij J u hu0 hu)).apply_symm_apply p
  exact congrArg Subtype.val this

theorem princEquiv_mem (J : FractionalIdeal D⁰ K) (u : K) (hu0 : u ≠ 0)
    (hu : ∀ x : K, x ∈ J ↔ ∃ d : D, algebraMap D K d * u = x) (L' : Ideal D) (p : FracMod J) :
    p ∈ idealScaled L' J ↔ princEquiv J u hu0 hu p ∈ L' := by
  rw [mem_idealScaled, ← princEquiv_spec J u hu0 hu p]
  set d := princEquiv J u hu0 hu p
  have hJ : J = FractionalIdeal.spanSingleton D⁰ u := by
    ext x
    rw [hu, FractionalIdeal.mem_spanSingleton]
    simp only [Algebra.smul_def]
  rw [hJ, mul_comm, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨z, hz, hz'⟩
    apply memL (K := K)
    have : z = algebraMap D K d := by
      apply mul_left_cancel₀ hu0; linear_combination -hz'
    rwa [← this]
  · intro hd
    exact ⟨algebraMap D K d, FractionalIdeal.mem_coeIdeal_of_mem _ hd, mul_comm _ _⟩

theorem part6 [IsDedekindDomain D] (n : ℕ) (hn : 1 ≤ n)
    (M : Submodule D (Fin n → D))
    (A : Fin n → FractionalIdeal (nonZeroDivisors D) K) (L : Fin n → Ideal D)
    (hA : ∀ i, A i ≠ 0) (hL : ∀ i, L i ≠ 0) (hmono : ∀ i j : Fin n, i ≤ j → L j ≤ L i)
    (he : ∃ e : (Fin n → D) ≃ₗ[D] (∀ i : Fin n, FracMod (A i)),
        M.map e.toLinearMap = Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))) :
    ∃ Ψ : (Fin n → D) ≃ₗ[D] (Fin n → D), M.map Ψ.toLinearMap = Submodule.pi Set.univ L := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, he⟩ := he
  obtain ⟨Φ, hΦ⟩ := sweep s A L hA hL hmono
  have hP : (∏ i, A i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hA i
  obtain ⟨u, hu0, hu⟩ := part4 s (∏ i, A i) hP ⟨(e.trans Φ).symm⟩
  let Ψ := (e.trans Φ).trans ((LinearEquiv.prodCongr (LinearEquiv.refl D _)
    (princEquiv _ u hu0 hu)).trans (snocL s))
  have happ : ∀ x, Ψ x = Fin.snoc (α := fun _ => D) (Φ (e x)).1
      (princEquiv _ u hu0 hu (Φ (e x)).2) := fun x => rfl
  refine ⟨Ψ, map_eq_of_iff _ _ _ fun x => ?_⟩
  rw [mem_of_map_eq _ _ _ he x, mem_of_map_eq _ _ _ hΦ (e x), happ]
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_prod]
  rw [Fin.forall_fin_succ', princEquiv_mem _ u hu0 hu]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

open FractionalIdeal in
/-- multiplication by a nonzero scalar between fractional ideals -/
noncomputable def scaleEquiv (I J : FractionalIdeal D⁰ K) (c : K) (hc : c ≠ 0)
    (h : I = spanSingleton D⁰ c * J) : FracMod J ≃ₗ[D] FracMod I where
  toFun x := ⟨c * x, by
    have : c * (x : K) ∈ I := by rw [h]; exact mem_singleton_mul.2 ⟨x, x.2, rfl⟩
    exact this⟩
  invFun y := ⟨c⁻¹ * y, by
    have hy0 : (y : K) ∈ I := y.2
    have hy : (y : K) ∈ spanSingleton D⁰ c * J := by rw [← h]; exact hy0
    obtain ⟨z, hz, hzy⟩ := mem_singleton_mul.1 hy
    have : c⁻¹ * (y : K) = z := by rw [hzy, inv_mul_cancel_left₀ hc]
    rw [this]; exact hz⟩
  map_add' a b := by ext; simp [mul_add]
  map_smul' a b := by ext; simp [Algebra.smul_def, mul_left_comm]
  left_inv x := by ext; simp [inv_mul_cancel_left₀ hc]
  right_inv y := by ext; simp [mul_inv_cancel_left₀ hc]

open FractionalIdeal in
theorem scaleEquiv_mem (I J : FractionalIdeal D⁰ K) (c : K) (hc : c ≠ 0)
    (h : I = spanSingleton D⁰ c * J) (L' : Ideal D) (x : FracMod J) :
    x ∈ idealScaled L' J ↔ scaleEquiv I J c hc h x ∈ idealScaled L' I := by
  rw [mem_idealScaled, mem_idealScaled]
  show (x : K) ∈ (L' : FractionalIdeal D⁰ K) * J ↔ c * (x : K) ∈ (L' : FractionalIdeal D⁰ K) * I
  rw [h, mul_left_comm, mem_singleton_mul]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    have e := mul_left_cancel₀ hc hzx
    first | (rw [← e]; exact hz) | (rw [e]; exact hz) | (rw [e] at hz; exact hz) | (rw [← e] at hz; exact hz)

/-- rearrangement -/
def rearr1 (A1 B C A2 : Type) [AddCommGroup A1] [Module D A1] [AddCommGroup B] [Module D B]
    [AddCommGroup C] [Module D C] [AddCommGroup A2] [Module D A2] :
    ((A1 × B) × (C × A2)) ≃ₗ[D] ((A1 × A2) × (B × C)) where
  toFun x := ((x.1.1, x.2.2), (x.1.2, x.2.1))
  invFun y := ((y.1.1, y.2.1), (y.2.2, y.1.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `D^a × D^b ≃ D^(a+b)` -/
def appendL (a b : ℕ) : ((Fin a → D) × (Fin b → D)) ≃ₗ[D] (Fin (a + b) → D) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) D D).symm.trans
    (LinearEquiv.funCongrLeft D D finSumFinEquiv.symm)

theorem part5 [IsDedekindDomain D] (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n)
    (M : Submodule D (Fin n → D))
    (T : Type) [AddCommGroup T] [Module D T]
    (H : FractionalIdeal (nonZeroDivisors D) K) (hH : H ≠ 0)
    (eN : ((Fin n → D) ⧸ M) ≃ₗ[D] (T × (FracMod H × (Fin (n - r - 1) → D))))
    (A : Fin r → FractionalIdeal (nonZeroDivisors D) K) (L : Fin r → Ideal D)
    (hA : ∀ i, A i ≠ 0) (hL : ∀ i, L i ≠ 0) (hmono : ∀ i j : Fin r, i ≤ j → L j ≤ L i) :
      let M_sat : Submodule D (Fin n → D) :=
        LinearMap.ker ((LinearMap.snd D T (FracMod H × (Fin (n - r - 1) → D))).comp
          (eN.toLinearMap.comp M.mkQ))
      (∃ eM : ↥M_sat ≃ₗ[D] (∀ i : Fin r, FracMod (A i)),
        (M.comap M_sat.subtype).map eM.toLinearMap =
          Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))) →
      ∃ Ψ : (Fin n → D) ≃ₗ[D]
        ((Fin (r - 1) → D) × FracMod (H⁻¹) × FracMod H × (Fin (n - r - 1) → D)),
        M.map Ψ.toLinearMap =
          (Submodule.pi Set.univ (fun i : Fin (r - 1) =>
            L ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)).prod
            ((idealScaled (L ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) (H⁻¹)).prod
              ((⊥ : Submodule D (FracMod H)).prod (⊥ : Submodule D (Fin (n - r - 1) → D)))) := by
  intro M_sat hex
  obtain ⟨eM, heM⟩ := hex
  let π : (Fin n → D) →ₗ[D] (FracMod H × (Fin (n - r - 1) → D)) :=
    (LinearMap.snd D T (FracMod H × (Fin (n - r - 1) → D))).comp (eN.toLinearMap.comp M.mkQ)
  have hπs : Function.Surjective π := by
    intro q
    obtain ⟨y, hy⟩ := eN.surjective (0, q)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M y
    exact ⟨x, by show (eN (M.mkQ x)).2 = q; rw [hy]⟩
  have hπM : ∀ x ∈ M, π x = 0 := by
    intro x hx
    simp [π, (Submodule.Quotient.mk_eq_zero M).2 hx]
  obtain ⟨Φ1⟩ := part1 H hH
  have : Module.Projective D (FracMod H⁻¹ × FracMod H) := Module.Projective.of_equiv' Φ1.symm
  have : Module.Projective D (FracMod H) :=
    Module.Projective.of_split (LinearMap.inr D (FracMod H⁻¹) (FracMod H))
      (LinearMap.snd D (FracMod H⁻¹) (FracMod H)) (by ext; rfl)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.2 hπs)
  have hs' : ∀ q, π (s q) = q := fun q => LinearMap.congr_fun hs q
  have hker : ∀ x, x ∈ M_sat ↔ π x = 0 := fun x => Iff.rfl
  let E1 : (Fin n → D) ≃ₗ[D] (↥M_sat × (FracMod H × (Fin (n - r - 1) → D))) :=
    { toFun := fun x => (⟨x - s (π x), by rw [hker, map_sub, hs', sub_self]⟩, π x)
      invFun := fun p => (p.1 : Fin n → D) + s p.2
      map_add' := fun x y => Prod.ext (Subtype.ext (by
        show x + y - s (π (x + y)) = (x - s (π x)) + (y - s (π y))
        rw [map_add, map_add]; abel)) (map_add π x y)
      map_smul' := fun c x => by
        ext <;> simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
          RingHom.id_apply, smul_sub]
      left_inv := fun x => by simp
      right_inv := fun p => by
        have h1 : π p.1 = 0 := (hker _).1 p.1.2
        ext <;> simp [hs', h1] }
  have hE1 : ∀ x, x ∈ M ↔ (E1 x).1 ∈ M.comap M_sat.subtype ∧ π x = 0 := by
    intro x
    constructor
    · intro hx
      refine ⟨?_, hπM x hx⟩
      show x - s (π x) ∈ M
      rw [hπM x hx, map_zero, sub_zero]; exact hx
    · rintro ⟨h1, h2⟩
      have : x - s (π x) ∈ M := h1
      rwa [h2, map_zero, sub_zero] at this
  set P := ∏ i : Fin r, A i with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hA i
  obtain ⟨Φ, hΦ⟩ := part3 r hr1 A L hA hL hmono
  obtain ⟨Φ2, -⟩ := part2 P H ⊤ ⊤ hP hH (by simp) le_rfl
  have hPH : P * H ≠ 0 := mul_ne_zero hP hH
  set m := r - 1 + (n - r - 1) with hm
  have hm1 : m + 1 + 1 = n := by omega
  let G1 : (Fin n → D) ≃ₗ[D] ((Fin (m + 1) → D) × FracMod (P * H)) :=
    ((((E1.trans (LinearEquiv.prodCongr (eM.trans Φ) (LinearEquiv.refl D _))).trans
      (rearr1 _ _ _ _)).trans (LinearEquiv.prodCongr (appendL _ _) Φ2)).trans
      (LinearEquiv.prodAssoc D _ _ _).symm).trans
      (LinearEquiv.prodCongr (snocL m) (LinearEquiv.refl D _))
  let G : ((Fin (m + 1) → D) × FracMod (P * H)) ≃ₗ[D] (Fin (m + 1 + 1) → D) :=
    G1.symm.trans (LinearEquiv.funCongrLeft D D (finCongr hm1))
  obtain ⟨u, hu0, hu⟩ := part4 (m + 1) (P * H) hPH ⟨G⟩
  have hPHu : P * H = FractionalIdeal.spanSingleton D⁰ u := by
    ext x
    rw [hu, FractionalIdeal.mem_spanSingleton]
    simp only [Algebra.smul_def]
  have hPeq : P = FractionalIdeal.spanSingleton D⁰ u * H⁻¹ := by
    rw [← hPHu, mul_assoc, mul_inv_cancel₀ hH, mul_one]
  let S := scaleEquiv P H⁻¹ u hu0 hPeq
  let Ψ : (Fin n → D) ≃ₗ[D]
      ((Fin (r - 1) → D) × FracMod (H⁻¹) × FracMod H × (Fin (n - r - 1) → D)) :=
    ((E1.trans (LinearEquiv.prodCongr (eM.trans Φ) (LinearEquiv.refl D _))).trans
      (LinearEquiv.prodAssoc D _ _ _)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl D _)
        (LinearEquiv.prodCongr S.symm (LinearEquiv.refl D _)))
  have happ : ∀ x, Ψ x = ((Φ (eM (E1 x).1)).1, (S.symm (Φ (eM (E1 x).1)).2, π x)) :=
    fun x => rfl
  refine ⟨Ψ, map_eq_of_iff _ _ _ fun x => ?_⟩
  rw [hE1, mem_of_map_eq _ _ _ heM, mem_of_map_eq _ _ _ hΦ, happ]
  have hS : ∀ p : FracMod P, S.symm p ∈ idealScaled (L ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) H⁻¹ ↔
      p ∈ idealScaled (L ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) P := by
    intro p
    rw [scaleEquiv_mem P H⁻¹ u hu0 hPeq, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_prod, Submodule.mem_bot]
  rw [hS, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  tauto


section Z5

abbrev R5 : Type := Zsqrtd (-5)

theorem r5_noZero : NoZeroDivisors R5 where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have h1 := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).1 h2)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).1 h2)

instance r5_isDom : IsDomain R5 := @NoZeroDivisors.to_isDomain _ _ _ r5_noZero

abbrev K5 : Type := FractionRing R5

/-- the ideal `(2, 1 + √-5)` -/
abbrev I5 : Ideal R5 := Ideal.span {(2 : R5), ⟨1, 1⟩}

theorem I5_parity (y : R5) (hy : y ∈ I5) : (2 : ℤ) ∣ y.re - y.im := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hy
  refine ⟨a.re - a.im - 3 * b.im, ?_⟩
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat,
    Zsqrtd.im_ofNat]
  ring

theorem I5_two : (2 : R5) ∈ I5 := Ideal.subset_span (by simp)
theorem I5_a : (⟨1, 1⟩ : R5) ∈ I5 := Ideal.subset_span (by simp)

theorem I5_ne_top : I5 ≠ ⊤ := by
  intro h
  have := I5_parity 1 (h ▸ Submodule.mem_top)
  simp at this

theorem I5_ne_bot : I5 ≠ ⊥ := by
  intro h
  have := I5_two
  rw [h, Ideal.mem_bot] at this
  exact two_ne_zero this

abbrev H5 : FractionalIdeal R5⁰ K5 := (I5 : FractionalIdeal R5⁰ K5)

theorem H5_ne : H5 ≠ 0 := by
  rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact I5_ne_bot

theorem alg2_ne : algebraMap R5 K5 2 ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R5 K5)]; exact two_ne_zero

theorem H5_mem (y : R5) (hy : y ∈ I5) : algebraMap R5 K5 y ∈ H5 :=
  FractionalIdeal.mem_coeIdeal_of_mem _ hy

theorem H5_le_one : H5 ≤ 1 := FractionalIdeal.coeIdeal_le_one

theorem x2_mem : algebraMap R5 K5 ⟨1, -1⟩ / algebraMap R5 K5 2 ∈ H5⁻¹ := by
  rw [FractionalIdeal.mem_inv_iff H5_ne]
  intro y hy
  obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hy'
  rw [FractionalIdeal.mem_one_iff]
  refine ⟨⟨1, -1⟩ * a + 3 * b, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff alg2_ne, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp <;> ring

theorem y2_mem : algebraMap R5 K5 2 ∈ H5⁻¹ := by
  rw [FractionalIdeal.mem_inv_iff H5_ne]
  intro y hy
  obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_one_iff _).1 (H5_le_one hy)
  exact (FractionalIdeal.mem_one_iff _).2 ⟨2 * y', map_mul _ _ _⟩

theorem hdet5 : algebraMap R5 K5 2 * algebraMap R5 K5 2 -
    algebraMap R5 K5 ⟨1, -1⟩ / algebraMap R5 K5 2 * algebraMap R5 K5 ⟨1, 1⟩ = 1 := by
  have h1 : (⟨1, -1⟩ : R5) * ⟨1, 1⟩ = 3 * 2 := by ext <;> simp
  rw [div_mul_eq_mul_div, ← map_mul (algebraMap R5 K5) ⟨1, -1⟩, h1, map_mul, mul_div_assoc, div_self alg2_ne, mul_one,
    ← map_mul, ← map_sub, ← map_one (algebraMap R5 K5)]
  congr 1

open FractionalIdeal in
theorem mem_one_mul {I : FractionalIdeal D⁰ K} {x u : K} (hx : x ∈ I) (hu : u ∈ (1 : FractionalIdeal D⁰ K)) :
    x * u ∈ I := by
  obtain ⟨d, rfl⟩ := (mem_one_iff _).1 hu
  have := Submodule.smul_mem (I : Submodule D K) d (mem_coe.2 hx)
  rwa [Algebra.smul_def, mul_comm] at this

open FractionalIdeal in
theorem inv_mem_mul {I : FractionalIdeal D⁰ K} (hI : I ≠ 0) {x a : K} (hx : x ∈ I) (ha : a ∈ I⁻¹) :
    x * a ∈ (1 : FractionalIdeal D⁰ K) := by
  rw [mul_comm]; exact (mem_inv_iff hI).1 ha x hx

theorem H5_inv_mul : H5⁻¹ * H5 = 1 := by
  apply le_antisymm
  · rw [FractionalIdeal.mul_le]
    intro i hi j hj
    rw [mul_comm]; exact inv_mem_mul H5_ne hj hi
  · rw [FractionalIdeal.one_le, ← hdet5]
    refine subM ?_ ?_
    · exact FractionalIdeal.mul_mem_mul y2_mem (H5_mem _ I5_two)
    · exact FractionalIdeal.mul_mem_mul x2_mem (H5_mem _ I5_a)

theorem H5_split : Nonempty ((FracMod (H5⁻¹) × FracMod H5) ≃ₗ[R5] (R5 × R5)) := by
  let Φ0 := matEquiv ((H5⁻¹ : FractionalIdeal R5⁰ K5) : Submodule R5 K5)
    ((H5 : FractionalIdeal R5⁰ K5) : Submodule R5 K5)
    ((1 : FractionalIdeal R5⁰ K5) : Submodule R5 K5) ((1 : FractionalIdeal R5⁰ K5) : Submodule R5 K5)
    _ _ _ _ hdet5
    (fun a ha => inv_mem_mul H5_ne (H5_mem _ I5_two) ha)
    (fun a ha => by rw [mul_comm]; exact inv_mem_mul H5_ne ha x2_mem)
    (fun a ha => inv_mem_mul H5_ne (H5_mem _ I5_a) ha)
    (fun a ha => by rw [mul_comm]; exact inv_mem_mul H5_ne ha y2_mem)
    (fun u hu => mem_one_mul y2_mem hu)
    (fun u hu => mem_one_mul x2_mem hu)
    (fun u hu => mem_one_mul (H5_mem _ I5_a) hu)
    (fun u hu => mem_one_mul (H5_mem _ I5_two) hu)
  exact ⟨Φ0.trans (LinearEquiv.prodCongr oneE oneE)⟩

theorem H5_not_principal : ¬ IsPrincipalFractional H5 := by
  rintro ⟨u, hu0, hu⟩
  obtain ⟨α, hα, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ((hu u).2 ⟨1, by simp⟩)
  have inj := IsFractionRing.injective R5 K5
  obtain ⟨d, hd⟩ := (hu _).1 (H5_mem _ I5_two)
  obtain ⟨d', hd'⟩ := (hu _).1 (H5_mem _ I5_a)
  rw [← map_mul] at hd hd'
  have e1 := congrArg Zsqrtd.norm (inj hd)
  have e2 := congrArg Zsqrtd.norm (inj hd')
  rw [Zsqrtd.norm_mul] at e1 e2
  have n4 : Zsqrtd.norm (2 : R5) = 4 := by rw [Zsqrtd.norm_def]; simp
  have n6 : Zsqrtd.norm (⟨1, 1⟩ : R5) = 6 := by rw [Zsqrtd.norm_def]; norm_num
  rw [n4] at e1
  rw [n6] at e2
  have hdv : α.norm ∣ 2 := by
    have h1 : α.norm ∣ 4 := ⟨d.norm, by rw [← e1, mul_comm]⟩
    have h2 : α.norm ∣ 6 := ⟨d'.norm, by rw [← e2, mul_comm]⟩
    have := dvd_sub h2 h1
    norm_num at this
    exact this
  have hpos : 0 < α.norm := by
    rcases (Zsqrtd.norm_nonneg (by norm_num) α).lt_or_eq with h | h
    · exact h
    · rw [← h] at hdv; norm_num at hdv
  have hle := Int.le_of_dvd (by norm_num) hdv
  obtain ⟨k, hk⟩ := I5_parity α hα
  rw [Zsqrtd.norm_def] at hpos hle
  have hre : α.re = α.im + 2 * k := by linarith
  rw [hre] at hpos hle
  have hQ0 : 0 < 3 * (α.im * α.im) + 2 * (α.im * k) + 2 * (k * k) := by nlinarith
  have hQ1 : 3 * (α.im * α.im) + 2 * (α.im * k) + 2 * (k * k) ≤ 1 := by nlinarith
  have him : α.im * α.im ≤ 0 := by nlinarith [sq_nonneg (α.im + k), sq_nonneg k]
  have him0 : α.im = 0 := mul_self_eq_zero.1 (le_antisymm him (mul_self_nonneg _))
  rw [him0] at hQ0 hQ1
  generalize k * k = m at hQ0 hQ1
  omega

theorem part7 : ∃ (D K : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Field K)
      (_ : Algebra D K) (_ : IsFractionRing D K)
      (H : FractionalIdeal (nonZeroDivisors D) K) (L₁ L₂ : Ideal D)
      (M : Submodule D (Fin 3 → D)),
      H ≠ 0 ∧ ¬ IsPrincipalFractional H ∧ H⁻¹ * H = 1 ∧
      L₂ ≠ 0 ∧ L₂ ≤ L₁ ∧ L₁ ≠ ⊤ ∧
      Nonempty ((FracMod (H⁻¹) × FracMod H) ≃ₗ[D] (D × D)) ∧
      ∃ Ψ : (Fin 3 → D) ≃ₗ[D] (D × FracMod (H⁻¹) × FracMod H),
        M.map Ψ.toLinearMap =
          Submodule.prod L₁ ((idealScaled L₂ (H⁻¹)).prod (⊥ : Submodule D (FracMod H))) := by
  obtain ⟨Φ⟩ := H5_split
  let Ψ : (Fin 3 → R5) ≃ₗ[R5] (R5 × FracMod (H5⁻¹) × FracMod H5) :=
    (Fin.consLinearEquiv R5 (fun _ : Fin 3 => R5)).symm.trans
      (LinearEquiv.prodCongr (LinearEquiv.refl R5 R5)
        ((LinearEquiv.finTwoArrow R5 R5).trans Φ.symm))
  refine ⟨R5, K5, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    H5, I5, I5, (Submodule.prod I5 ((idealScaled I5 (H5⁻¹)).prod
      (⊥ : Submodule R5 (FracMod H5)))).comap Ψ.toLinearMap,
    H5_ne, H5_not_principal, H5_inv_mul, ?_, le_rfl, I5_ne_top, ⟨Φ⟩, Ψ, ?_⟩
  · exact I5_ne_bot
  · exact Submodule.map_comap_eq_of_surjective Ψ.surjective _

end Z5


end OMA.X182W4

open OMA.X182W4 in
theorem OMA.solution : type_of% @OMA.S_mo_156836.main :=
  ⟨fun _ _ _ _ _ _ _ _ H hH => part1 H hH,
   fun _ _ _ _ _ _ _ _ A₁ A₂ L₁ L₂ h1 h2 hL2 hL => part2 A₁ A₂ L₁ L₂ h1 h2 hL2 hL,
   fun _ _ _ _ _ _ _ _ r hr A L hA hL hm => part3 r hr A L hA hL hm,
   fun _ _ _ _ _ _ _ n J hJ he => part4 n J hJ he,
   fun _ _ _ _ _ _ _ _ n r hr1 hrn M T _ _ H hH eN A L hA hL hm =>
     part5 n r hr1 hrn M T H hH eN A L hA hL hm,
   fun _ _ _ _ _ _ _ _ n hn M A L hA hL hm he => part6 n hn M A L hA hL hm he,
   part7⟩
