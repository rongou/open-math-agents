import OMAStatements.S_mo_124442
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open OMA.S_mo_124442

namespace OMA.P_mo_124442

theorem map_once (K : FinDeltaSet) {l n : ℕ}
    {f g : Fin (l + 1) → Fin (n + 1)} {hf : StrictMono f} {hg : StrictMono g}
    (σ : K.simplex n) (h : ∀ k, f k = g k) : K.map f hf σ = K.map g hg σ := by
  have he : f = g := funext h
  subst g
  rfl

theorem map_twice (K : FinDeltaSet) {l m m' n : ℕ}
    {f : Fin (l + 1) → Fin (m + 1)} {g : Fin (m + 1) → Fin (n + 1)}
    {f' : Fin (l + 1) → Fin (m' + 1)} {g' : Fin (m' + 1) → Fin (n + 1)}
    {hf : StrictMono f} {hg : StrictMono g} {hf' : StrictMono f'} {hg' : StrictMono g'}
    (σ : K.simplex n) (h : ∀ k, g (f k) = g' (f' k)) :
    K.map f hf (K.map g hg σ) = K.map f' hf' (K.map g' hg' σ) := by
  rw [← K.map_comp, ← K.map_comp]
  exact map_once K σ h

theorem delta_sq (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
    (α : K.simplex n → R) : coboundary K (coboundary K α) = 0 := by
  funext σ
  let swap (x : Fin (n + 3) × Fin (n + 2)) :=
    (x.1.succAbove x.2, x.2.predAbove x.1)
  simp only [Pi.zero_apply, coboundary, Finset.mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution swap ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    have hf : face K (j.predAbove i) (face K (i.succAbove j) σ) =
        face K j (face K i σ) :=
      map_twice K σ (Fin.succAbove_succAbove_succAbove_predAbove i j)
    dsimp only [swap]
    rw [hf]
    rcases lt_or_ge j.castSucc i with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
      simp only [Fin.val_castSucc, Fin.val_pred]
      have hi : (i : ℕ) - 1 + 1 = (i : ℕ) := by
        change (j : ℕ) < (i : ℕ) at h
        omega
      conv_lhs => lhs; rw [← hi, pow_succ]
      ring
    · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
      simp only [Fin.val_succ, Fin.coe_castPred, pow_succ]
      ring
  · intro x _ h
    exact Fin.succAbove_ne x.1 x.2 (congrArg Prod.fst h)
  · rintro ⟨i, j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

theorem succ_value {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  by_cases h : k.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show k.castSucc < i from h), if_pos h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ k.castSucc from Nat.le_of_not_lt h), if_neg h]
    rfl

theorem front_value (p q : ℕ) (k : Fin (p + 1)) : (frontMap p q k).val = k.val := rfl

theorem back_value (p q : ℕ) (k : Fin (q + 1)) : (backMap p q k).val = p + k.val := rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 600000 in
theorem cup_rule (K : FinDeltaSet) (R : Type) [CommRing R] (p q : ℕ)
    (α : K.simplex p → R) (β : K.simplex q → R) (σ : K.simplex (p + q + 1)) :
    coboundary K (cupProd K α β) σ =
      cupProd K (coboundary K α) β
        (K.map (Fin.cast (congrArg (· + 1) (Nat.add_right_comm p 1 q))) (fun _ _ h => h) σ) +
      (-1 : R) ^ p * cupProd K α (coboundary K β) σ := by
  let e := congrArg (· + 1) (Nat.add_right_comm p 1 q)
  let τ := K.map (Fin.cast e) (fun _ _ h => h) σ
  let F (i : Fin (p + 2)) := (-1 : R) ^ (i : ℕ) *
    α (face K i (K.map (frontMap (p + 1) q) (fun _ _ h => h) τ)) *
    β (K.map (backMap (p + 1) q) (fun _ _ h => Nat.add_lt_add_left h (p + 1)) τ)
  let B (j : Fin (q + 2)) := (-1 : R) ^ (p + (j : ℕ)) *
    (α (K.map (frontMap p (q + 1)) (fun _ _ h => h) σ) *
      β (face K j (K.map (backMap p (q + 1)) (fun _ _ h => Nat.add_lt_add_left h p) σ)))
  let L (i : Fin (p + q + 2)) := (-1 : R) ^ (i : ℕ) * cupProd K α β (face K i σ)
  have front (i : Fin (p + 1)) : L ((Fin.castAdd (q + 1) i).cast e) = F i.castSucc := by
    simp only [L, F, cupProd, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
    rw [mul_assoc]
    congr 1
    congr 1
    · apply congrArg α
      simp only [face, τ]
      erw [← K.map_comp, ← K.map_comp, ← K.map_comp]
      apply map_once K σ
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, front_value, succ_value, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
      change (if (k : ℕ) < (i : ℕ) then (k : ℕ) else (k : ℕ) + 1) =
        (if (k : ℕ) < (i : ℕ) then (k : ℕ) else (k : ℕ) + 1)
      rfl
    · apply congrArg β
      simp only [face, τ]
      erw [← K.map_comp, ← K.map_comp]
      apply map_once K σ
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, back_value, succ_value, Fin.val_cast, Fin.val_castAdd]
      change (if p + (k : ℕ) < (i : ℕ) then p + (k : ℕ) else p + (k : ℕ) + 1) =
        p + 1 + (k : ℕ)
      rw [if_neg (show ¬ p + (k : ℕ) < (i : ℕ) by omega)]
      omega
  have back (j : Fin (q + 1)) : L ((Fin.natAdd (p + 1) j).cast e) = B j.succ := by
    have hs : p + 1 + (j : ℕ) = p + ((j : ℕ) + 1) := by omega
    simp only [L, B, cupProd, Fin.val_cast, Fin.val_natAdd, Fin.val_succ, hs]
    congr 1
    congr 1
    · apply congrArg α
      simp only [face]
      erw [← K.map_comp]
      apply map_once K σ
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, front_value, succ_value, Fin.val_cast, Fin.val_natAdd]
      change (if (k : ℕ) < p + 1 + (j : ℕ) then (k : ℕ) else (k : ℕ) + 1) = (k : ℕ)
      rw [if_pos (show (k : ℕ) < p + 1 + (j : ℕ) by omega)]
    · apply congrArg β
      simp only [face]
      erw [← K.map_comp, ← K.map_comp]
      apply map_once K σ
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, back_value, succ_value, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
      change (if p + (k : ℕ) < p + 1 + (j : ℕ) then p + (k : ℕ) else p + (k : ℕ) + 1) =
        p + (if (k : ℕ) < (j : ℕ) + 1 then (k : ℕ) else (k : ℕ) + 1)
      by_cases h : (k : ℕ) < (j : ℕ) + 1
      · have h' : p + (k : ℕ) < p + 1 + (j : ℕ) := by omega
        rw [if_pos h', if_pos h]
      · have h' : ¬ p + (k : ℕ) < p + 1 + (j : ℕ) := by omega
        rw [if_neg h', if_neg h]
        omega
  have seam : F (Fin.last (p + 1)) + B 0 = 0 := by
    have ha : face K (Fin.last (p + 1)) (K.map (frontMap (p + 1) q) (fun _ _ h => h) τ) =
        K.map (frontMap p (q + 1)) (fun _ _ h => h) σ := by
      simp only [face, τ]
      erw [← K.map_comp, ← K.map_comp]
      apply map_once K σ
      intro k
      apply Fin.ext
      simp [frontMap]
    have hb : face K 0
        (K.map (backMap p (q + 1)) (fun _ _ h => Nat.add_lt_add_left h p) σ) =
        K.map (backMap (p + 1) q) (fun _ _ h => Nat.add_lt_add_left h (p + 1)) τ := by
      simp only [face, τ]
      apply map_twice K σ
      intro k
      apply Fin.ext
      simp [backMap, Nat.add_assoc, Nat.add_comm 1]
    simp only [F, B, ha, hb, Fin.val_last, Fin.val_zero, Nat.add_zero, pow_succ]
    ring
  have splitL : ∑ i, L i = (∑ i : Fin (p + 1), F i.castSucc) + ∑ j : Fin (q + 1), B j.succ := by
    calc
      _ = ∑ i : Fin ((p + 1) + (q + 1)), L (i.cast e) := (Fin.sum_congr' L e).symm
      _ = (∑ i : Fin (p + 1), L ((Fin.castAdd (q + 1) i).cast e)) +
          ∑ j : Fin (q + 1), L ((Fin.natAdd (p + 1) j).cast e) :=
        Fin.sum_univ_add (fun i : Fin ((p + 1) + (q + 1)) => L (i.cast e))
      _ = _ := by simp only [front, back]
  change (∑ i, L i) = cupProd K (coboundary K α) β τ +
    (-1 : R) ^ p * cupProd K α (coboundary K β) σ
  have hF : cupProd K (coboundary K α) β τ = ∑ i, F i := by
    simp only [cupProd, coboundary, F, Finset.sum_mul]
  have hB : (-1 : R) ^ p * cupProd K α (coboundary K β) σ = ∑ j, B j := by
    simp only [cupProd, coboundary, B, Finset.mul_sum, pow_add]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [splitL, hF, hB, Fin.sum_univ_castSucc F, Fin.sum_univ_succ B]
  rw [add_assoc, ← add_assoc (F (Fin.last (p + 1))), seam, zero_add]

theorem stokes (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
    (c : K.simplex (n + 1) → R) (α : K.simplex n → R) :
    kronecker K (boundary K c) α = kronecker K c (coboundary K α) := by
  classical
  simp only [kronecker, boundary, coboundary, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Fintype.sum_ite_eq, mul_assoc]

end OMA.P_mo_124442

open OMA.P_mo_124442

theorem OMA.solution : type_of% @OMA.S_mo_124442.main := by
  refine ⟨delta_sq, cup_rule, ?_, stokes, ?_, ?_, ?_⟩
  · intros
    constructor <;> funext σ <;> simp [mapCochain, coboundary, cupProd]
  · intro K R _ n z b α β hz ha
    have addL (c d : K.simplex (n + 1) → R) (f : K.simplex (n + 1) → R) :
        kronecker K (c + d) f = kronecker K c f + kronecker K d f := by
      simp [kronecker, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have addR (c f g : K.simplex (n + 1) → R) :
        kronecker K c (f + g) = kronecker K c f + kronecker K c g := by
      simp [kronecker, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [addL, addR z, ← stokes K R n z β, hz, stokes K R (n + 1)]
    have hc : coboundary K (α + coboundary K β) = 0 := by
      funext σ
      calc
        coboundary K (α + coboundary K β) σ =
            coboundary K α σ + coboundary K (coboundary K β) σ := by
          simp only [coboundary, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        _ = 0 := by rw [ha, delta_sq K R n β]; simp
    rw [hc]
    simp [kronecker]
  · intros
    simp [kronecker, mapCochain]
  · refine ⟨?_, ⟨1 / 2, by norm_num [rp2Coboundary1]⟩, by decide, ?_, ?_, ?_, by decide, by decide⟩
    · intro x hx
      dsimp [rp2Coboundary1] at hx
      omega
    · intro x
      exact zero_ne_one
    · intro z hz
      have : z = 0 := by dsimp [rp2Coboundary1] at hz; omega
      simp [this]
    · intro z hz
      dsimp [rp2Boundary2] at hz
      omega
