import OMAStatements.S_mo_360089
import Mathlib

open OMA.S_mo_360089

namespace OMA.P_mo_360089

lemma lenCosh (x : ℝ) (hx : 1 ≤ x) : hypCosh (2 * arccosh x / 2) = x := by
  rw [show 2 * arccosh x / 2 = arccosh x by ring, hypCosh, ← Real.cosh_eq]
  exact Real.cosh_arcosh hx

lemma lenLt (x y : ℝ) (hx : 0 < x) (h : x < y) : 2 * arccosh x < 2 * arccosh y := by
  have h' := (Real.arcosh_lt_arcosh hx (hx.trans h)).mpr h
  change arccosh x < arccosh y at h'
  linarith

lemma lengths :
    0 < bolzaSystole ∧
      bolzaSystole < bringLen1 ∧
      bringLen1 < bringLen2 ∧
      bringLen2 < bringLen3 ∧
      hypCosh (bolzaSystole / 2) = 1 + Real.sqrt 2 ∧
      hypCosh (bringLen1 / 2) = (9 + 5 * Real.sqrt 5) / 4 ∧
      hypCosh (bringLen2 / 2) = (11 + 5 * Real.sqrt 5) / 4 ∧
      hypCosh (bringLen3 / 2) = (26 + 10 * Real.sqrt 5) / 4 ∧
      6 * bringLen1 + 3 * bringLen2 < 6 * bringLen2 + 3 * bringLen3 := by
  have s2 : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have s5 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h0 : 1 < 1 + Real.sqrt 2 := by have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2); linarith
  have h1 : (1 + Real.sqrt 2) < (9 + 5 * Real.sqrt 5) / 4 := by linarith
  have h2 : (9 + 5 * Real.sqrt 5) / 4 < (11 + 5 * Real.sqrt 5) / 4 := by linarith
  have h3 : (11 + 5 * Real.sqrt 5) / 4 < (26 + 10 * Real.sqrt 5) / 4 := by linarith
  have l1 : bolzaSystole < bringLen1 := lenLt _ _ (by linarith) h1
  have l2 : bringLen1 < bringLen2 := lenLt _ _ (by linarith) h2
  have l3 : bringLen2 < bringLen3 := lenLt _ _ (by linarith) h3
  have l0 : 0 < bolzaSystole := mul_pos (by norm_num) (Real.arcosh_pos h0)
  exact ⟨l0, l1, l2, l3, lenCosh _ h0.le, lenCosh _ (by linarith),
    lenCosh _ (by linarith), lenCosh _ (by linarith), by linarith⟩

lemma seam (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 < pantsSeamCosh a b c := by
  have sa : 0 < Real.sinh (a / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have sb : 0 < Real.sinh (b / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have h := mul_lt_mul_of_pos_right (Real.sinh_lt_cosh (x := a / 2)) sb
  have h' := mul_lt_mul_of_pos_left (Real.sinh_lt_cosh (x := b / 2)) (Real.cosh_pos (a / 2))
  unfold pantsSeamCosh
  simp only [hypCosh, hypSinh, ← Real.cosh_eq, ← Real.sinh_eq]
  apply (lt_div_iff₀ (mul_pos sa sb)).mpr
  rw [one_mul]
  linarith [Real.cosh_pos (c / 2)]

instance (u v : PantsV) : Decidable (rungAdj u v) := by unfold rungAdj; infer_instance
instance (σ : Fin 3 → Bool) (u v : PantsV) : Decidable (cycleAdj σ u v) := by unfold cycleAdj; infer_instance
instance (σ : Fin 3 → Bool) (u v : PantsV) : Decidable (pantsAdj σ u v) := by unfold pantsAdj; infer_instance
instance (σ τ : Fin 3 → Bool) (f : PantsV → PantsV) : Decidable (IsPantsIso σ τ f) := by unfold IsPantsIso; infer_instance
instance (σ : Fin 3 → Bool) : Decidable (HasTriangle σ) := by unfold HasTriangle; infer_instance

def gauge (σ : Fin 3 → Bool) (u : PantsV) : PantsV :=
  (u.1, xor u.2 (if u.1 = 0 then false else
    if u.1 = 1 then xor (σ 0) (twistParity σ)
    else xor (xor (σ 0) (twistParity σ)) (σ 1)))

def color (σ : Fin 3 → Bool) (u : PantsV) : Bool :=
  xor (gauge σ u).2 (decide (u.1 = 2))

lemma triangleNotBip (σ : Fin 3 → Bool) (ht : HasTriangle σ) : ¬ IsBipartite σ := by
  rintro ⟨col, hc⟩
  obtain ⟨u, v, w, huv, hvw, hwu⟩ := ht
  have h1 := hc u v huv
  have h2 := hc v w hvw
  have h3 := hc w u hwu
  cases hu : col u <;> cases hv : col v <;> cases hw : col w <;> simp_all

def GraphFinite (σ : Fin 3 → Bool) : Prop :=
      (∀ u : PantsV, ¬ pantsAdj σ u u) ∧
      (∀ u v : PantsV, pantsAdj σ u v → pantsAdj σ v u) ∧
      (∀ u : PantsV, ∃ v₁ v₂ v₃ : PantsV,
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        rungAdj u v₁ ∧ cycleAdj σ u v₂ ∧ cycleAdj σ u v₃ ∧
        ∀ w : PantsV, pantsAdj σ u w → w = v₁ ∨ w = v₂ ∨ w = v₃) ∧
      (twistParity σ = true →
        (∀ u v, pantsAdj σ u v → color σ u ≠ color σ v) ∧
          ¬ HasTriangle σ ∧ IsPantsIso σ sigmaK33 (gauge σ)) ∧
      (twistParity σ = false →
        HasTriangle σ ∧ IsPantsIso σ sigmaPrism (gauge σ))

set_option maxHeartbeats 3000000 in
instance (σ : Fin 3 → Bool) : Decidable (GraphFinite σ) := by
  unfold GraphFinite
  repeat' first
    | infer_instance
    | refine @instDecidableAnd _ _ ?_ ?_
    | refine @instDecidableImp _ _ ?_ ?_
    | refine @Fintype.decidableForallFintype _ _ ?_ inferInstance
    | refine @Fintype.decidableExistsFintype _ _ ?_ inferInstance
    | intro

set_option maxHeartbeats 3000000 in
lemma graphFinite : ∀ σ : Fin 3 → Bool, GraphFinite σ := by
  decide +kernel

def enc (k33 : Bool) (u : PantsV) : ℕ :=
  if xor u.2 (k33 && decide (u.1.val = 2)) = decide (u.1.val % 2 = 1)
  then u.1.val else u.1.val + 3

def dec (k33 : Bool) (n : ℕ) : PantsV :=
  (⟨n % 3, Nat.mod_lt _ (by decide)⟩,
    xor (decide (n % 2 = 1)) (k33 && decide (n % 3 = 2)))

def action (k33 : Bool) (g : D6) (u : PantsV) : PantsV :=
  dec k33 ((g.1.val + (if g.2 then 6 - enc k33 u else enc k33 u)) % 6)

def GoodAction (σ : Fin 3 → Bool) (act : D6 → PantsV → PantsV) : Prop :=
        (∀ g : D6, IsPantsIso σ σ (act g)) ∧
        (∀ g₁ g₂ : D6, (∀ v : PantsV, act g₁ v = act g₂ v) → g₁ = g₂) ∧
        (∀ u v : PantsV, ∃ g : D6, act g u = v) ∧
        (∀ u₁ v₁ u₂ v₂ : PantsV, rungAdj u₁ v₁ → rungAdj u₂ v₂ →
          ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂)) ∧
        (∀ u₁ v₁ u₂ v₂ : PantsV, cycleAdj σ u₁ v₁ → cycleAdj σ u₂ v₂ →
          ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂))

set_option maxHeartbeats 3000000 in
instance (σ : Fin 3 → Bool) (act : D6 → PantsV → PantsV) : Decidable (GoodAction σ act) := by
  unfold GoodAction
  repeat' first
    | infer_instance
    | refine @instDecidableAnd _ _ ?_ ?_
    | refine @instDecidableImp _ _ ?_ ?_
    | refine @Fintype.decidableForallFintype _ _ ?_ inferInstance
    | refine @Fintype.decidableExistsFintype _ _ ?_ inferInstance
    | intro

set_option maxHeartbeats 3000000 in
lemma goodK : GoodAction sigmaK33 (action true) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma goodP : GoodAction sigmaPrism (action false) := by
  decide +kernel

end OMA.P_mo_360089

open OMA.P_mo_360089

theorem OMA.solution : type_of% @OMA.S_mo_360089.main := by
  refine ⟨⟨?_, by decide, by decide, by decide, by decide⟩, lengths, ?_, ?_, ?_, ?_⟩
  · intro g hg
    omega
  · intro a b ha hb
    exact ⟨seam a a b ha ha, seam a b a ha hb, by unfold pantsSeamCosh; ring⟩
  · intro σ
    obtain ⟨h1,h2,h3,h4,h5⟩ := graphFinite σ
    exact ⟨h1,h2,h3, fun h => ⟨⟨color σ, (h4 h).1⟩, (h4 h).2.1, gauge σ, (h4 h).2.2⟩,
      fun h => ⟨triangleNotBip σ (h5 h).1, (h5 h).1, gauge σ, (h5 h).2⟩⟩
  · exact ⟨action true, goodK⟩
  · exact ⟨action false, goodP⟩
