import OMAStatements.S_mo_381450
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/- Crux. For every k, r, s : Nat with 1 ≤ k and every pair w, v : CharWeight,
CharEvalEq k r s w v holds exactly when the following respective coordinates agree.
For a weight (x, y, z, d, e), set a = x - d and b = y - e.
If 0 < r and 0 < s, the coordinates are (a - b, z + k * b).
If r = 0 and 0 < s, the coordinate is z + k * b.
If 0 < r and s = 0, the coordinate is z + k * a.
If r = s = 0, the coordinate is (z : ZMod k). -/

open OMA.S_mo_381450 Matrix

private def aExp (w : CharWeight) : ℤ := w.1 - w.2.2.2.1
private def bExp (w : CharWeight) : ℤ := w.2.1 - w.2.2.2.2
private def lExp (w : CharWeight) : ℤ := w.2.2.1

private def evalWeight {G : Type} [CommGroup G] (a b l d e : G) (w : CharWeight) : G :=
  a ^ w.1 * b ^ w.2.1 * l ^ w.2.2.1 * d ^ w.2.2.2.1 * e ^ w.2.2.2.2

private def weightRel (k r s : ℕ) (w v : CharWeight) : Prop :=
  ∀ (G : Type) [CommGroup G] (a b l : G),
    a * b = l ^ k → (r = 0 → a = 1) → (s = 0 → b = 1) →
    evalWeight a b l a⁻¹ b⁻¹ w = evalWeight a b l a⁻¹ b⁻¹ v

private theorem eval_reduced {G : Type} [CommGroup G] (a b l : G) (w : CharWeight) :
    evalWeight a b l a⁻¹ b⁻¹ w = a ^ aExp w * b ^ bExp w * l ^ lExp w := by
  simp only [evalWeight, aExp, bExp, lExp, zpow_sub, inv_zpow]
  ac_rfl

private theorem pow_shift {G : Type} [CommGroup G] (l : G) (k : ℕ) (x y : ℤ) :
    l ^ (x + (k : ℤ) * y) = (l ^ k) ^ y * l ^ x := by
  rw [zpow_add, zpow_mul, zpow_natCast, mul_comm]

private def bothCoord (k : ℕ) (w : CharWeight) : ℤ × ℤ :=
  (aExp w - bExp w, lExp w + (k : ℤ) * bExp w)

private def rightCoord (k : ℕ) (w : CharWeight) : ℤ := lExp w + (k : ℤ) * bExp w
private def leftCoord (k : ℕ) (w : CharWeight) : ℤ := lExp w + (k : ℤ) * aExp w

private theorem eval_both {G : Type} [CommGroup G] {k : ℕ} {a b l : G}
    (h : a * b = l ^ k) (w : CharWeight) :
    evalWeight a b l a⁻¹ b⁻¹ w = a ^ (bothCoord k w).1 * l ^ (bothCoord k w).2 := by
  have hb : b = a⁻¹ * l ^ k := eq_inv_mul_of_mul_eq h
  rw [eval_reduced, hb, mul_zpow, inv_zpow]
  change _ = a ^ (aExp w - bExp w) * l ^ (lExp w + (k : ℤ) * bExp w)
  rw [zpow_sub, pow_shift]
  simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem eval_right {G : Type} [CommGroup G] {k : ℕ} {a b l : G}
    (h : a * b = l ^ k) (ha : a = 1) (w : CharWeight) :
    evalWeight a b l a⁻¹ b⁻¹ w = l ^ rightCoord k w := by
  have hb : b = l ^ k := by simpa [ha] using h
  rw [eval_reduced, ha, hb, rightCoord, pow_shift, one_zpow, one_mul]

private theorem eval_left {G : Type} [CommGroup G] {k : ℕ} {a b l : G}
    (h : a * b = l ^ k) (hb : b = 1) (w : CharWeight) :
    evalWeight a b l a⁻¹ b⁻¹ w = l ^ leftCoord k w := by
  have ha : a = l ^ k := by simpa [hb] using h
  rw [eval_reduced, ha, hb, leftCoord, pow_shift, one_zpow, mul_one]

private theorem eval_empty {G : Type} [CommGroup G] (l : G) (w : CharWeight) :
    evalWeight 1 1 l (1 : G)⁻¹ (1 : G)⁻¹ w = l ^ lExp w := by
  simpa only [inv_one, one_zpow, one_mul] using eval_reduced (1 : G) (1 : G) l w

private theorem test_zpow {A : Type} [Ring A] (z : ℤ) :
    (Multiplicative.ofAdd (1 : A)) ^ z = Multiplicative.ofAdd (z : A) := by
  change Multiplicative.ofAdd (z • (1 : A)) = _
  rw [zsmul_one]

private theorem rel_both {k r s : ℕ} {w v : CharWeight} (hr : 0 < r) (hs : 0 < s) :
    weightRel k r s w v ↔ bothCoord k w = bothCoord k v := by
  constructor
  · intro h
    let t := Multiplicative.ofAdd (1 : ℤ)
    have h₁ := h (Multiplicative ℤ) t t⁻¹ 1 (by simp)
      (fun h => (Nat.ne_of_gt hr h).elim) (fun h => (Nat.ne_of_gt hs h).elim)
    have h₂ := h (Multiplicative ℤ) 1 (t ^ k) t (by simp)
      (fun _ => rfl) (fun h => (Nat.ne_of_gt hs h).elim)
    rw [eval_both (by simp : t * t⁻¹ = (1 : Multiplicative ℤ) ^ k),
      eval_both (by simp : t * t⁻¹ = (1 : Multiplicative ℤ) ^ k)] at h₁
    rw [eval_both (one_mul (t ^ k)), eval_both (one_mul (t ^ k))] at h₂
    simp only [one_zpow, mul_one, one_mul, t, test_zpow, Int.cast_id] at h₁ h₂
    exact Prod.ext (Multiplicative.ofAdd.injective h₁) (Multiplicative.ofAdd.injective h₂)
  · intro h G _ a b l hl _ _
    rw [eval_both hl, eval_both hl, h]

private theorem rel_right {k s : ℕ} {w v : CharWeight} (hs : 0 < s) :
    weightRel k 0 s w v ↔ rightCoord k w = rightCoord k v := by
  constructor
  · intro h
    let t := Multiplicative.ofAdd (1 : ℤ)
    have ht := h (Multiplicative ℤ) 1 (t ^ k) t (one_mul _) (fun _ => rfl)
      (fun h => (Nat.ne_of_gt hs h).elim)
    rw [eval_right (one_mul (t ^ k)) rfl, eval_right (one_mul (t ^ k)) rfl] at ht
    simp only [t, test_zpow, Int.cast_id] at ht
    exact Multiplicative.ofAdd.injective ht
  · intro h G _ a b l hl ha _
    rw [eval_right hl (ha rfl), eval_right hl (ha rfl), h]

private theorem rel_left {k r : ℕ} {w v : CharWeight} (hr : 0 < r) :
    weightRel k r 0 w v ↔ leftCoord k w = leftCoord k v := by
  constructor
  · intro h
    let t := Multiplicative.ofAdd (1 : ℤ)
    have ht := h (Multiplicative ℤ) (t ^ k) 1 t (mul_one _)
      (fun h => (Nat.ne_of_gt hr h).elim) (fun _ => rfl)
    rw [eval_left (mul_one (t ^ k)) rfl, eval_left (mul_one (t ^ k)) rfl] at ht
    simp only [t, test_zpow, Int.cast_id] at ht
    exact Multiplicative.ofAdd.injective ht
  · intro h G _ a b l hl _ hb
    rw [eval_left hl (hb rfl), eval_left hl (hb rfl), h]

private theorem rel_empty {k : ℕ} {w v : CharWeight} :
    weightRel k 0 0 w v ↔ (lExp w : ZMod k) = (lExp v : ZMod k) := by
  constructor
  · intro h
    let t := Multiplicative.ofAdd (1 : ZMod k)
    have ht : t ^ k = 1 := by
      change (Multiplicative.ofAdd (1 : ZMod k)) ^ k = 1
      rw [← zpow_natCast, test_zpow, Int.cast_natCast, ZMod.natCast_self]
      rfl
    have he := h (Multiplicative (ZMod k)) 1 1 t (by rw [ht, one_mul])
      (fun _ => rfl) (fun _ => rfl)
    rw [eval_empty, eval_empty] at he
    simp only [t, test_zpow] at he
    exact Multiplicative.ofAdd.injective he
  · intro h G _ a b l hl ha hb
    have ea := ha rfl
    have eb := hb rfl
    subst a
    subst b
    have hl' : l ^ k = 1 := by simpa using hl.symm
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    have hd' : lExp v = lExp w + (k : ℤ) * d := by linarith only [hd]
    rw [eval_empty, eval_empty, hd', pow_shift, hl', one_zpow, one_mul]

private theorem block_product {R : Type} [CommRing R] {k r s : ℕ}
    (g : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) R)
    (g' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) R) :
    g * JBlock R k r s * g'.transpose =
      fromBlocks (g.toBlocks₁₁ * g'.toBlocks₁₁.transpose)
        (g.toBlocks₁₁ * g'.toBlocks₂₁.transpose)
        (g.toBlocks₂₁ * g'.toBlocks₁₁.transpose)
        (g.toBlocks₂₁ * g'.toBlocks₂₁.transpose) := by
  conv_lhs => rw [← g.fromBlocks_toBlocks, ← g'.fromBlocks_toBlocks]
  simp [JBlock, fromBlocks_multiply, fromBlocks_transpose]

private theorem stab_iff {R : Type} [CommRing R] {k r s : ℕ}
    (g : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) R)
    (g' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) R) (l : Rˣ) :
    (g * JBlock R k r s * g'.transpose = (l : R) • JBlock R k r s) ↔
      (g.toBlocks₂₁ = 0 ∧ g'.toBlocks₂₁ = 0 ∧
        g.toBlocks₁₁ * g'.toBlocks₁₁.transpose = (l : R) • (1 : Matrix (Fin k) (Fin k) R)) := by
  rw [block_product, JBlock, fromBlocks_smul]
  simp only [smul_zero, fromBlocks_inj]
  constructor
  · rintro ⟨hA, hB, hC, _⟩
    have hd : g.toBlocks₁₁.det * g'.toBlocks₁₁.transpose.det = (l : R) ^ k := by
      simpa [det_mul, det_smul] using congrArg Matrix.det hA
    have hu : IsUnit (g.toBlocks₁₁.det * g'.toBlocks₁₁.transpose.det) :=
      hd ▸ l.isUnit.pow k
    obtain ⟨hg, hg'⟩ := IsUnit.mul_iff.mp hu
    refine ⟨?_, ?_, hA⟩
    · rw [← mul_nonsing_inv_cancel_right _ g.toBlocks₂₁ hg', hC, Matrix.zero_mul]
    · have hBt : g'.toBlocks₂₁.transpose = 0 := by
        rw [← nonsing_inv_mul_cancel_left _ g'.toBlocks₂₁.transpose hg, hB, Matrix.mul_zero]
      simpa using congrArg Matrix.transpose hBt
  · rintro ⟨h, h', hA⟩
    simp [h, h', hA]

private theorem block_det {R : Type} [CommRing R] {k r : ℕ}
    {g : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) R} (h : g.toBlocks₂₁ = 0) :
    g.det = g.toBlocks₁₁.det * g.toBlocks₂₂.det := by
  conv_lhs => rw [← g.fromBlocks_toBlocks, h]
  exact det_fromBlocks_zero₂₁ _ _ _

private theorem stab_dets {R : Type} [CommRing R] {k r s : ℕ} (h : StabH R k r s) :
    h.g.toBlocks₁₁.det * h.g.toBlocks₂₂.det = 1 ∧
    h.g'.toBlocks₁₁.det * h.g'.toBlocks₂₂.det = 1 ∧
    h.g.toBlocks₁₁.det * h.g'.toBlocks₁₁.det = (h.lam : R) ^ k ∧
    (r = 0 → h.g.toBlocks₂₂.det = 1 ∧ h.g.toBlocks₁₁.det = 1) ∧
    (s = 0 → h.g'.toBlocks₂₂.det = 1 ∧ h.g'.toBlocks₁₁.det = 1) ∧
    (r = 0 → s = 0 → (h.lam : R) ^ k = 1) := by
  obtain ⟨hC, hC', hA⟩ := (stab_iff h.g h.g' h.lam).mp h.stab_eq
  have hg := (block_det hC).symm.trans h.det_g
  have hg' := (block_det hC').symm.trans h.det_g'
  have hl : h.g.toBlocks₁₁.det * h.g'.toBlocks₁₁.det = (h.lam : R) ^ k := by
    simpa [det_mul, det_smul] using congrArg Matrix.det hA
  have hr (he : r = 0) : h.g.toBlocks₂₂.det = 1 ∧ h.g.toBlocks₁₁.det = 1 := by
    subst r
    have hd : h.g.toBlocks₂₂.det = 1 := by simp [Matrix.det_apply]
    exact ⟨hd, by simpa [hd] using hg⟩
  have hs (he : s = 0) : h.g'.toBlocks₂₂.det = 1 ∧ h.g'.toBlocks₁₁.det = 1 := by
    subst s
    have hd : h.g'.toBlocks₂₂.det = 1 := by simp [Matrix.det_apply]
    exact ⟨hd, by simpa [hd] using hg'⟩
  exact ⟨hg, hg', hl, hr, hs, fun h₀ h₀' => by simpa [(hr h₀).2, (hs h₀').2] using hl.symm⟩

private def firstDiag {R : Type} [CommRing R] (n : ℕ) (u : R) : Matrix (Fin n) (Fin n) R :=
  diagonal fun i => if i.val = 0 then u else 1

private theorem det_firstDiag {R : Type} [CommRing R] {n : ℕ}
    (u : R) (h : n = 0 → u = 1) : (firstDiag n u).det = u := by
  cases n with
  | zero => simp [firstDiag, h rfl]
  | succ n => simp [firstDiag, det_diagonal]

private theorem firstDiag_inv {R : Type} [CommRing R] (k : ℕ) (a : Rˣ) :
    firstDiag k (a : R) * firstDiag k (↑a⁻¹ : R) = 1 := by
  rw [firstDiag, firstDiag, diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  funext i
  split <;> simp [*, ← Units.val_mul]

private theorem realize {R : Type} [CommRing R] {k r s : ℕ} (hk : 1 ≤ k)
    (a b l d e : Rˣ) (hd : a * d = 1) (he : b * e = 1) (hl : a * b = l ^ k)
    (hr : r = 0 → d = 1) (hs : s = 0 → e = 1) :
    ∃ h : StabH R k r s,
      h.lam = l ∧ h.g.toBlocks₁₁.det = (a : R) ∧ h.g'.toBlocks₁₁.det = (b : R) ∧
        h.g.toBlocks₂₂.det = (d : R) ∧ h.g'.toBlocks₂₂.det = (e : R) := by
  let A := firstDiag k (a : R)
  let B := (l : R) • firstDiag k (↑a⁻¹ : R)
  let D := firstDiag r (d : R)
  let E := firstDiag s (e : R)
  have hA : A.det = (a : R) := det_firstDiag _ (fun h => by omega)
  have hB : B.det = (b : R) := by
    have hb : l ^ k * a⁻¹ = b := by rw [← hl, mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]
    change ((l : R) • firstDiag k (↑a⁻¹ : R)).det = _
    rw [det_smul, Fintype.card_fin, det_firstDiag _ (fun h : k = 0 => by omega)]
    simpa using congrArg (fun u : Rˣ => (u : R)) hb
  have hD : D.det = (d : R) := det_firstDiag _ (fun h => by simp [hr h])
  have hE : E.det = (e : R) := det_firstDiag _ (fun h => by simp [hs h])
  refine ⟨⟨fromBlocks A 0 0 D, fromBlocks B 0 0 E, l, ?_, ?_, ?_⟩, ?_⟩
  · rw [det_fromBlocks_zero₂₁, hA, hD, ← Units.val_mul, hd, Units.val_one]
  · rw [det_fromBlocks_zero₂₁, hB, hE, ← Units.val_mul, he, Units.val_one]
  · apply (stab_iff _ _ l).mpr
    refine ⟨rfl, rfl, ?_⟩
    change A * B.transpose = (l : R) • 1
    simp [A, B, transpose_smul, firstDiag_inv,
      show (firstDiag k (↑a⁻¹ : R)).transpose = firstDiag k (↑a⁻¹ : R) by
        simp [firstDiag, diagonal_transpose]]
  · exact ⟨rfl, hA, hB, hD, hE⟩

private noncomputable def unitEmbedding (G : Type) [CommGroup G] : G →* (MonoidAlgebra ℤ G)ˣ :=
  (MonoidAlgebra.of ℤ G).toHomUnits

private theorem unitEmbedding_injective (G : Type) [CommGroup G] :
    Function.Injective (unitEmbedding G) := by
  intro x y h
  apply MonoidAlgebra.of_injective (R := ℤ)
  exact congrArg (fun u : (MonoidAlgebra ℤ G)ˣ => (u : MonoidAlgebra ℤ G)) h

private theorem map_eval {G H : Type} [CommGroup G] [CommGroup H] (f : G →* H)
    (a b l d e : G) (w : CharWeight) :
    f (evalWeight a b l d e w) = evalWeight (f a) (f b) (f l) (f d) (f e) w := by
  simp only [evalWeight, map_mul, map_zpow]

private theorem evalEq_iff_rel {k r s : ℕ} (hk : 1 ≤ k) (w v : CharWeight) :
    CharEvalEq k r s w v ↔ weightRel k r s w v := by
  constructor
  · intro h G _ a b l hl ha hb
    let j := unitEmbedding G
    have had : j a * j a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hbe : j b * j b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hl' : j a * j b = j l ^ k := by rw [← map_mul, hl, map_pow]
    obtain ⟨g, hg, hA, hB, hD, hE⟩ :=
      realize (r := r) (s := s) hk (j a) (j b) (j l) (j a⁻¹) (j b⁻¹) had hbe hl'
        (fun h => by rw [ha h, inv_one, map_one]) (fun h => by rw [hb h, inv_one, map_one])
    have h' : evalWeight (j a) (j b) g.lam (j a⁻¹) (j b⁻¹) w =
        evalWeight (j a) (j b) g.lam (j a⁻¹) (j b⁻¹) v :=
      h _ g _ _ _ _ hA.symm hB.symm hD.symm hE.symm
    rw [hg] at h'
    apply unitEmbedding_injective G
    exact ((map_eval j a b l a⁻¹ b⁻¹ w).trans h').trans (map_eval j a b l a⁻¹ b⁻¹ v).symm
  · intro h R _ g a b d e hA hB hD hE
    obtain ⟨hg, hg', hl, hr, hs, _⟩ := stab_dets g
    have had : a * d = 1 := by
      apply Units.ext
      simpa only [Units.val_mul, Units.val_one, hA, hD] using hg
    have hbe : b * e = 1 := by
      apply Units.ext
      simpa only [Units.val_mul, Units.val_one, hB, hE] using hg'
    have hl' : a * b = g.lam ^ k := by
      apply Units.ext
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hA, hB] using hl
    have ha (h₀ : r = 0) : a = 1 := Units.ext (hA.trans (hr h₀).2)
    have hb (h₀ : s = 0) : b = 1 := Units.ext (hB.trans (hs h₀).2)
    have ed : d = a⁻¹ := by simpa using eq_inv_mul_of_mul_eq had
    have ee : e = b⁻¹ := by simpa using eq_inv_mul_of_mul_eq hbe
    subst d
    subst e
    exact h Rˣ a b g.lam hl' ha hb

private theorem eval_add {G : Type} [CommGroup G] (a b l d e : G) (w v : CharWeight) :
    evalWeight a b l d e (cwAdd w v) = evalWeight a b l d e w * evalWeight a b l d e v := by
  simp only [evalWeight, cwAdd, zpow_add, mul_assoc, mul_left_comm]

private theorem eval_smul {G : Type} [CommGroup G] (a b l d e : G) (m : ℤ) (w : CharWeight) :
    evalWeight a b l d e (cwSmul m w) = evalWeight a b l d e w ^ m := by
  simp only [evalWeight, cwSmul, mul_zpow, mul_comm m, zpow_mul]

private def addChars {k r s : ℕ} : CharGroup k r s → CharGroup k r s → CharGroup k r s :=
  Quot.map₂ cwAdd
    (fun w v v' h R _ g a b d e hA hB hD hE =>
      (eval_add a b g.lam d e w v).trans
        ((congrArg (evalWeight a b g.lam d e w * ·) (h R g a b d e hA hB hD hE)).trans
          (eval_add a b g.lam d e w v').symm))
    (fun w w' v h R _ g a b d e hA hB hD hE =>
      (eval_add a b g.lam d e w v).trans
        ((congrArg (· * evalWeight a b g.lam d e v) (h R g a b d e hA hB hD hE)).trans
          (eval_add a b g.lam d e w' v).symm))

private def smulChars {k r s : ℕ} (m : ℤ) : CharGroup k r s → CharGroup k r s :=
  Quot.map (cwSmul m) fun {w v} h R _ g a b d e hA hB hD hE =>
    (eval_smul a b g.lam d e m w).trans
      ((congrArg (· ^ m) (h R g a b d e hA hB hD hE)).trans
        (eval_smul a b g.lam d e m v).symm)

private theorem det_character_relation {k r s : ℕ} (hk : 1 ≤ k) :
    addChars (chiDA (k := k) (r := r) (s := s)) chiDD = chiZero ∧
    addChars (chiDA' (k := k) (r := r) (s := s)) chiDD' = chiZero ∧
    addChars (chiDA (k := k) (r := r) (s := s)) chiDA' = smulChars (k : ℤ) chiLam := by
  refine ⟨Quot.sound ((evalEq_iff_rel hk _ _).mpr ?_), Quot.sound ((evalEq_iff_rel hk _ _).mpr ?_),
    Quot.sound ((evalEq_iff_rel hk _ _).mpr ?_)⟩
  · intro G _ a b l hl ha hb
    simp [evalWeight, cwAdd, cwDA, cwDD, cwZero]
  · intro G _ a b l hl ha hb
    simp [evalWeight, cwAdd, cwDA', cwDD', cwZero]
  · intro G _ a b l hl ha hb
    simpa [evalWeight, cwAdd, cwSmul, cwDA, cwDA', cwLam] using hl

private theorem left_empty_chars {k r s : ℕ} (hk : 1 ≤ k) (hr : r = 0) :
    chiDD (k := k) (r := r) (s := s) = chiZero ∧
      chiDA (k := k) (r := r) (s := s) = chiZero := by
  refine ⟨Quot.sound ((evalEq_iff_rel hk _ _).mpr ?_), Quot.sound ((evalEq_iff_rel hk _ _).mpr ?_)⟩
  · intro G _ a b l hl ha hb
    simp [evalWeight, cwDD, cwZero, ha hr]
  · intro G _ a b l hl ha hb
    simp [evalWeight, cwDA, cwZero, ha hr]

private theorem right_empty_chars {k r s : ℕ} (hk : 1 ≤ k) (hs : s = 0) :
    chiDD' (k := k) (r := r) (s := s) = chiZero ∧
      chiDA' (k := k) (r := r) (s := s) = chiZero := by
  refine ⟨Quot.sound ((evalEq_iff_rel hk _ _).mpr ?_), Quot.sound ((evalEq_iff_rel hk _ _).mpr ?_)⟩
  · intro G _ a b l hl ha hb
    simp [evalWeight, cwDD', cwZero, hb hs]
  · intro G _ a b l hl ha hb
    simp [evalWeight, cwDA', cwZero, hb hs]

private def coordEquiv {k r s : ℕ} {T : Type} (f : CharWeight → T)
    (hf : ∀ w v, CharEvalEq k r s w v ↔ f w = f v)
    (rep : T → CharWeight) (hrep : ∀ y, f (rep y) = y) : CharGroup k r s ≃ T where
  toFun := Quot.lift f (fun w v h => (hf w v).mp h)
  invFun y := chiOf (rep y)
  left_inv q := Quot.inductionOn q fun w => Quot.sound ((hf _ w).mpr (hrep (f w)))
  right_inv := hrep

private theorem coordEquiv_add {k r s : ℕ} {T : Type} [Add T]
    (e : CharGroup k r s ≃ T) (f : CharWeight → T)
    (he : ∀ w, e (chiOf w) = f w) (hf : ∀ w v, f (cwAdd w v) = f w + f v)
    (x y : CharGroup k r s) : e (addChars x y) = e x + e y :=
  Quot.inductionOn x fun w => Quot.inductionOn y fun v => by
    change e (chiOf (cwAdd w v)) = e (chiOf w) + e (chiOf v)
    rw [he, he, he, hf]

private theorem both_equiv {k r s : ℕ} (hk : 1 ≤ k) (hr : 0 < r) (hs : 0 < s) :
    ∃ e : CharGroup k r s ≃ ℤ × ℤ,
      (∀ x y, e (addChars x y) = ((e x).1 + (e y).1, (e x).2 + (e y).2)) ∧
      e chiDA = (1, 0) ∧ e chiLam = (0, 1) := by
  let e := coordEquiv (bothCoord k) (fun w v => (evalEq_iff_rel hk w v).trans (rel_both hr hs))
    (fun x => (x.1, 0, x.2, 0, 0)) (fun x => by simp [bothCoord, aExp, bExp, lExp])
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x y
    exact coordEquiv_add e (bothCoord k) (fun _ => rfl) (fun w v => by
      apply Prod.ext <;> simp [bothCoord, aExp, bExp, lExp, cwAdd] <;> ring) x y
  · change bothCoord k cwDA = _
    simp [bothCoord, aExp, bExp, lExp, cwDA]
  · change bothCoord k cwLam = _
    simp [bothCoord, aExp, bExp, lExp, cwLam]

private theorem right_equiv {k s : ℕ} (hk : 1 ≤ k) (hs : 0 < s) :
    ∃ e : CharGroup k 0 s ≃ ℤ,
      (∀ x y, e (addChars x y) = e x + e y) ∧ e chiLam = 1 := by
  let e := coordEquiv (rightCoord k) (fun w v => (evalEq_iff_rel hk w v).trans (rel_right hs))
    (fun z => (0, 0, z, 0, 0)) (fun z => by simp [rightCoord, bExp, lExp])
  refine ⟨e, coordEquiv_add e (rightCoord k) (fun _ => rfl) ?_, ?_⟩
  · intro w v
    simp [rightCoord, bExp, lExp, cwAdd]
    ring
  · change rightCoord k cwLam = _
    simp [rightCoord, bExp, lExp, cwLam]

private theorem left_equiv {k r : ℕ} (hk : 1 ≤ k) (hr : 0 < r) :
    ∃ e : CharGroup k r 0 ≃ ℤ,
      (∀ x y, e (addChars x y) = e x + e y) ∧ e chiLam = 1 := by
  let e := coordEquiv (leftCoord k) (fun w v => (evalEq_iff_rel hk w v).trans (rel_left hr))
    (fun z => (0, 0, z, 0, 0)) (fun z => by simp [leftCoord, aExp, lExp])
  refine ⟨e, coordEquiv_add e (leftCoord k) (fun _ => rfl) ?_, ?_⟩
  · intro w v
    simp [leftCoord, aExp, lExp, cwAdd]
    ring
  · change leftCoord k cwLam = _
    simp [leftCoord, aExp, lExp, cwLam]

private def zmodFin (k : ℕ) [NeZero k] : ZMod k ≃ Fin k where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun x := x.val
  left_inv x := by simp
  right_inv x := Fin.ext (by simpa [ZMod.val_natCast] using Nat.mod_eq_of_lt x.isLt)

private theorem empty_equiv {k : ℕ} (hk : 1 ≤ k) :
    smulChars (k : ℤ) (chiLam (k := k) (r := 0) (s := 0)) = chiZero ∧
    (2 ≤ k → chiLam (k := k) (r := 0) (s := 0) ≠ chiZero) ∧
    ∃ e : CharGroup k 0 0 ≃ Fin k,
      (∀ x y, e (addChars x y) = finModAdd (e x) (e y)) ∧
      e chiLam = ⟨1 % k, Nat.mod_lt 1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ := by
  let _ : NeZero k := ⟨by omega⟩
  let f (w : CharWeight) : ZMod k := lExp w
  let e := coordEquiv f (fun w v => (evalEq_iff_rel hk w v).trans rel_empty)
    (fun z => (0, 0, (z.val : ℤ), 0, 0)) (fun z => by simp [f, lExp, ZMod.natCast_val])
  have hadd := coordEquiv_add e f (fun _ => rfl) (fun w v => by simp [f, lExp, cwAdd])
  have hlam : e chiLam = 1 := by change f cwLam = 1; simp [f, lExp, cwLam]
  have hzero : e chiZero = 0 := by change f cwZero = 0; simp [f, lExp, cwZero]
  refine ⟨e.injective ?_, ?_, e.trans (zmodFin k), ?_, ?_⟩
  · change f (cwSmul (k : ℤ) cwLam) = f cwZero
    simp [f, lExp, cwSmul, cwLam, cwZero]
  · intro h he
    let _ : Fact (1 < k) := ⟨by omega⟩
    exact one_ne_zero (hlam.symm.trans ((congrArg e he).trans hzero))
  · intro x y
    apply Fin.ext
    change (e (addChars x y)).val = ((e x).val + (e y).val) % k
    rw [hadd, ZMod.val_add]
  · apply Fin.ext
    change (e chiLam).val = 1 % k
    rw [hlam]
    simpa only [Nat.cast_one] using ZMod.val_natCast k 1

theorem OMA.solution : type_of% @OMA.S_mo_381450.main := by
  intro k r s hk
  refine ⟨fun R _ => ⟨stab_iff, stab_dets, realize hk⟩, ?_⟩
  obtain ⟨hdet, hdet', hprod⟩ := det_character_relation (r := r) (s := s) hk
  refine ⟨addChars, smulChars, fun _ _ => rfl, fun _ _ => rfl, hdet, hdet', hprod,
    both_equiv hk, ?_, ?_, ?_⟩
  · intro hr hs
    obtain ⟨hd, ha⟩ := left_empty_chars (s := s) hk hr
    exact ⟨hd, ha, hr ▸ right_equiv hk hs⟩
  · intro hr hs
    obtain ⟨hd, ha⟩ := right_empty_chars (r := r) hk hs
    exact ⟨hd, ha, hs ▸ left_equiv hk hr⟩
  · rintro rfl rfl
    obtain ⟨hd, ha⟩ := left_empty_chars (s := 0) hk rfl
    obtain ⟨hd', ha'⟩ := right_empty_chars (r := 0) hk rfl
    obtain ⟨hsmul, hne, he⟩ := empty_equiv hk
    exact ⟨hd, hd', ha, ha', hsmul, hne, he⟩
