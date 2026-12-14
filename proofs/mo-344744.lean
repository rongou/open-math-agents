import OMAStatements.S_mo_344744
import Mathlib
-- Credit: @pankajarm
namespace X187w3C

open OMA.S_mo_344744

section
variable {g : Nat}

lemma weightEqAux_iff (u v : Weight g) :
    ∀ (n : Nat) (h : n ≤ g), weightEqAux u v n h = true ↔ ∀ i : Fin g, i.val < n → u i = v i
  | 0, h => by simp [weightEqAux]
  | n + 1, h => by
    rw [weightEqAux, Bool.and_eq_true, weightEqAux_iff u v n (by omega), decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h1 i hi
      · have : i = ⟨n, h⟩ := Fin.ext hi
        subst this; exact h2
    · intro H
      exact ⟨fun i hi => H i (by omega), H _ (by simp)⟩

lemma weightEqb_iff (u v : Weight g) : weightEqb u v = true ↔ u = v := by
  rw [weightEqb, weightEqAux_iff]
  constructor
  · intro H; funext i; exact H i i.isLt
  · rintro rfl i _; rfl

lemma weightSumAux_eq (u : Weight g) :
    ∀ (n : Nat) (h : n ≤ g), weightSumAux u n h = ∑ i : Fin n, u (Fin.castLE h i)
  | 0, h => by simp [weightSumAux]
  | n + 1, h => by
    rw [weightSumAux, weightSumAux_eq u n (by omega), Fin.sum_univ_castSucc]
    rfl

lemma weightSum_eq (u : Weight g) : weightSum u = ∑ i : Fin g, u i := by
  rw [weightSum, weightSumAux_eq]
  rfl

/-- A strictly positive functional on positive roots. -/
def Fw (u : Weight g) : Int := ∑ i : Fin g, ((g : Int) - (i.val : Int)) * u i

lemma Fw_add (u v : Weight g) : Fw (addWeight u v) = Fw u + Fw v := by
  simp only [Fw, addWeight, mul_add, Finset.sum_add_distrib]

lemma Fw_sub (u v : Weight g) : Fw (subWeight u v) = Fw u - Fw v := by
  simp only [Fw, subWeight, mul_sub, Finset.sum_sub_distrib]

lemma Fw_zero : Fw (zeroWeight g) = 0 := by simp [Fw, zeroWeight]

lemma Fw_basis (i : Fin g) : Fw (basisWeight i) = (g : Int) - (i.val : Int) := by
  simp [Fw, basisWeight]

lemma ws_add (u v : Weight g) : weightSum (addWeight u v) = weightSum u + weightSum v := by
  simp only [weightSum_eq, addWeight, Finset.sum_add_distrib]

lemma ws_sub (u v : Weight g) : weightSum (subWeight u v) = weightSum u - weightSum v := by
  simp only [weightSum_eq, subWeight, Finset.sum_sub_distrib]

lemma ws_neg (u : Weight g) : weightSum (negWeight u) = - weightSum u := by
  simp only [weightSum_eq, negWeight, Finset.sum_neg_distrib]

lemma ws_zero : weightSum (zeroWeight g) = 0 := by simp [weightSum_eq, zeroWeight]

lemma ws_basis (i : Fin g) : weightSum (basisWeight i) = 1 := by
  simp [weightSum_eq, basisWeight]

lemma root_facts {α : Weight g} (h : IsGPosRoot α) :
    0 < Fw α ∧ (weightSum α = 0 ∨ weightSum α = 2) := by
  rcases h with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [Fw_sub, Fw_basis, Fw_basis, ws_sub, ws_basis, ws_basis]
    refine ⟨by omega, Or.inl (by ring)⟩
  · rw [Fw_add, Fw_basis, Fw_basis, ws_add, ws_basis, ws_basis]
    have := i.isLt; have := j.isLt
    refine ⟨by omega, Or.inr (by ring)⟩

lemma add_zero_w (α : Weight g) : addWeight (zeroWeight g) α = α := by
  funext i; simp [addWeight, zeroWeight]

lemma gcone_facts {δ : Weight g} (h : InGPosCone δ) :
    0 ≤ Fw δ ∧ (Fw δ = 0 → δ = zeroWeight g) ∧ ∃ n : Nat, weightSum δ = 2 * n := by
  induction h with
  | zero => exact ⟨by rw [Fw_zero], fun _ => rfl, 0, by rw [ws_zero]; simp⟩
  | add _ hα ih =>
    obtain ⟨h1, -, n, hn⟩ := ih
    obtain ⟨hF, hs⟩ := root_facts hα
    refine ⟨by rw [Fw_add]; omega, fun h => by rw [Fw_add] at h; omega, ?_⟩
    rcases hs with hs | hs
    · exact ⟨n, by rw [ws_add, hn, hs]; ring⟩
    · exact ⟨n + 1, by rw [ws_add, hn, hs]; push_cast; ring⟩

lemma mcone_gcone {δ : Weight g} (h : InMPosCone δ) : InGPosCone δ := by
  induction h with
  | zero => exact InGPosCone.zero
  | add _ hα ih => exact InGPosCone.add ih (Or.inl hα)

lemma pointed {a b : Weight g} (h1 : InGPosCone (subWeight a b))
    (h2 : InGPosCone (subWeight b a)) : a = b := by
  obtain ⟨f1, z1, -⟩ := gcone_facts h1
  obtain ⟨f2, -, -⟩ := gcone_facts h2
  rw [Fw_sub] at f1 f2 z1
  have := z1 (by omega)
  funext i
  have := congrFun this i
  simp only [subWeight, zeroWeight] at this
  omega

lemma rev_rev (i : Fin g) : revFin (revFin i) = i := by
  apply Fin.ext; simp only [revFin]; have := i.isLt; omega

lemma rev_lt {i j : Fin g} (h : i.val < j.val) : (revFin j).val < (revFin i).val := by
  simp only [revFin]; have := j.isLt; omega

lemma rev_le {i j : Fin g} (h : i.val ≤ j.val) : (revFin j).val ≤ (revFin i).val := by
  simp only [revFin]; have := j.isLt; omega

lemma basis_rev (i t : Fin g) : basisWeight i (revFin t) = basisWeight (revFin i) t := by
  simp only [basisWeight]
  have : (revFin t = i) ↔ (t = revFin i) := by
    constructor
    · rintro rfl; rw [rev_rev]
    · rintro rfl; rw [rev_rev]
  simp only [this]

lemma dual_dual (μ : Weight g) : dualWeight (dualWeight μ) = μ := by
  funext i; simp [dualWeight, rev_rev]

lemma dual_sub (a b : Weight g) :
    dualWeight (subWeight a b) = subWeight (dualWeight a) (dualWeight b) := by
  funext i; simp only [dualWeight, subWeight]; ring

lemma dual_add (a b : Weight g) :
    dualWeight (addWeight a b) = addWeight (dualWeight a) (dualWeight b) := by
  funext i; simp only [dualWeight, addWeight]; ring

lemma dual_zero : dualWeight (zeroWeight g) = zeroWeight g := by
  funext i; simp [dualWeight, zeroWeight]

lemma levi_dual {α : Weight g} (h : IsLeviPosRoot α) : IsLeviPosRoot (dualWeight α) := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine ⟨revFin j, revFin i, rev_lt hij, ?_⟩
  funext t
  simp only [dualWeight, subWeight, basis_rev]
  ring

lemma siegel_comp {β : Weight g} (h : IsSiegelPosRoot β) :
    IsSiegelPosRoot (fun t => β (revFin t)) := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine ⟨revFin j, revFin i, rev_le hij, ?_⟩
  funext t
  simp only [addWeight, basis_rev]
  ring

lemma mcone_dual {δ : Weight g} (h : InMPosCone δ) : InMPosCone (dualWeight δ) := by
  induction h with
  | zero => rw [dual_zero]; exact InMPosCone.zero
  | add _ hα ih => rw [dual_add]; exact InMPosCone.add ih (levi_dual hα)

def wRel (g : Nat) : WeylCg g where
  signs := fun _ => false
  perm := revFin
  invPerm := revFin
  left_inv := rev_rev
  right_inv := rev_rev

def wNeg (g : Nat) : WeylCg g where
  signs := fun _ => false
  perm := id
  invPerm := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma act_wRel (μ : Weight g) : weylAct (wRel g) μ = dualWeight μ := by
  funext i; simp [weylAct, wRel, dualWeight]

lemma act_wNeg (μ : Weight g) : weylAct (wNeg g) μ = negWeight μ := by
  funext i; simp [weylAct, wNeg, negWeight]

lemma mdom_of_gdom {k : Weight g} (hk : IsGDominant k) : IsMDominant (dualWeight k) := by
  intro i j hij
  simp only [dualWeight, neg_le_neg_iff]
  exact hk.1 _ _ (rev_lt hij)

lemma dual_ne {k : Weight g} (hk : IsGDominant k) (h0 : k ≠ zeroWeight g) :
    dualWeight k ≠ k := by
  intro h
  apply h0
  funext i
  have h1 := congrFun h i
  simp only [dualWeight] at h1
  have := hk.2 i; have := hk.2 (revFin i)
  simp only [zeroWeight]; omega

lemma count_eq (cs : List (MConstituent g)) (lam : Weight g)
    (h : ∀ c ∈ cs, 0 < c.mod.mult lam → c.hw = lam) :
    (cs.map (fun c => c.mod.mult lam)).sum = constituentCount cs lam := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.sum_cons, constituentCount,
      ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    by_cases hc : c.hw = lam
    · rw [if_pos ((weightEqb_iff _ _).mpr hc)]
      have : c.mod.mult lam = 1 := by
        cases c with
        | mk hw dom md =>
          simp only at hc
          subst hc
          exact md.mult_highest
      rw [this]
    · rw [if_neg (fun e => hc ((weightEqb_iff _ _).mp e))]
      have : c.mod.mult lam = 0 := by
        by_contra hne
        exact hc (h c (List.mem_cons_self) (Nat.pos_of_ne_zero hne))
      rw [this]

lemma le_sum_mem (cs : List (MConstituent g)) (μ : Weight g) (c : MConstituent g)
    (hc : c ∈ cs) : c.mod.mult μ ≤ (cs.map (fun c => c.mod.mult μ)).sum := by
  induction cs with
  | nil => simp at hc
  | cons d rest ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | h
    · omega
    · have := ih h; omega

lemma count_two (cs : List (MConstituent g)) {a b : Weight g} (hab : a ≠ b) :
    constituentCount cs a + constituentCount cs b ≤ cs.length := by
  induction cs with
  | nil => simp [constituentCount]
  | cons c rest ih =>
    simp only [constituentCount, List.length_cons]
    by_cases ha : weightEqb c.hw a = true
    · have hb : ¬ weightEqb c.hw b = true := by
        intro hb
        exact hab (((weightEqb_iff _ _).mp ha).symm.trans ((weightEqb_iff _ _).mp hb))
      rw [if_pos ha, if_neg hb]; omega
    · rw [if_neg ha]
      split_ifs <;> omega

lemma part1 (k : Weight g) (hk : IsGDominant k) (V : GWeightModule g k)
    (D : LeviDecomposition V) :
    constituentCount D.constituents k = 1 ∧
    constituentCount D.constituents (dualWeight k) = 1 ∧
    (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight k α) = 0) ∧
    (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight (dualWeight k) α) = 0) ∧
    (∀ μ : Weight g, 0 < V.mult μ →
      -(weightSum k) ≤ weightSum μ ∧
      weightSum μ ≤ weightSum k ∧
      (weightSum k - weightSum μ) % 2 = 0) ∧
    (∀ μ : Weight g, V.mult (negWeight μ) = V.mult μ) ∧
    (k ≠ zeroWeight g → dualWeight k ≠ k ∧ 2 ≤ D.constituents.length) := by
  have hdual : ∀ μ, V.mult (dualWeight μ) = V.mult μ := fun μ => by
    rw [← act_wRel]; exact V.weyl_inv _ μ
  have hneg : ∀ μ, V.mult (negWeight μ) = V.mult μ := fun μ => by
    rw [← act_wNeg]; exact V.weyl_inv _ μ
  have hwt : ∀ c ∈ D.constituents, 0 < V.mult c.hw := fun c hc => by
    rw [D.sum_mult]
    have := le_sum_mem D.constituents c.hw c hc
    rw [c.mod.mult_highest] at this; omega
  have hk1 : constituentCount D.constituents k = 1 := by
    rw [← count_eq, ← D.sum_mult, V.mult_highest]
    intro c hc hpos
    exact pointed (mcone_gcone (c.mod.support_le _ hpos)) (V.support_le _ (hwt c hc))
  have hk2 : constituentCount D.constituents (dualWeight k) = 1 := by
    rw [← count_eq, ← D.sum_mult, hdual, V.mult_highest]
    intro c hc hpos
    have h1 := mcone_dual (c.mod.support_le _ hpos)
    rw [dual_sub, dual_dual] at h1
    have h2 : 0 < V.mult (dualWeight c.hw) := by rw [hdual]; exact hwt c hc
    have := pointed (mcone_gcone h1) (V.support_le _ h2)
    rw [← this, dual_dual]
  have hlevi : ∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight k α) = 0 := by
    intro α hα
    by_contra hne
    have h := gcone_facts (V.support_le _ (Nat.pos_of_ne_zero hne))
    have hF := (root_facts (Or.inl hα : IsGPosRoot α)).1
    rw [Fw_sub, Fw_add] at h
    omega
  refine ⟨hk1, hk2, hlevi, ?_, ?_, hneg, ?_⟩
  · intro α hα
    rw [← hdual, dual_add, dual_dual]
    exact hlevi _ (levi_dual hα)
  · intro μ hμ
    obtain ⟨-, -, n, hn⟩ := gcone_facts (V.support_le _ hμ)
    have hμ' : 0 < V.mult (negWeight μ) := by rw [hneg]; exact hμ
    obtain ⟨-, -, n', hn'⟩ := gcone_facts (V.support_le _ hμ')
    rw [ws_sub] at hn
    rw [ws_sub, ws_neg] at hn'
    refine ⟨by omega, by omega, by rw [hn]; omega⟩
  · intro h0
    have hne := dual_ne hk h0
    refine ⟨hne, ?_⟩
    have := count_two D.constituents (Ne.symm hne)
    omega

/-! The standard representation. -/

def absSum (μ : Weight g) : Int := ∑ i : Fin g, |μ i|

lemma absSum_weyl (w : WeylCg g) (μ : Weight g) : absSum (weylAct w μ) = absSum μ := by
  let e : Fin g ≃ Fin g := ⟨w.invPerm, w.perm, w.right_inv, w.left_inv⟩
  have : ∀ i, |weylAct w μ i| = |μ (e i)| := by
    intro i; simp only [weylAct]; split_ifs <;> simp [e]
  simp only [absSum, this]
  exact Equiv.sum_comp e (fun i => |μ i|)

lemma absSum_basis (i : Fin g) : absSum (basisWeight i) = 1 := by
  simp [absSum, basisWeight, apply_ite]

lemma absSum_negbasis (i : Fin g) : absSum (negWeight (basisWeight i)) = 1 := by
  simp [absSum, negWeight, basisWeight, apply_ite]

lemma ws_negbasis (i : Fin g) : weightSum (negWeight (basisWeight i)) = -1 := by
  rw [ws_neg, ws_basis]

lemma absSum_struct (μ : Weight g) (h : absSum μ = 1) :
    ∃ i, μ = basisWeight i ∨ μ = negWeight (basisWeight i) := by
  have hex : ∃ i, μ i ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [absSum, hc] at h
  obtain ⟨i, hi⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ (fun t => |μ t|) (Finset.mem_univ i)
  simp only [absSum] at h
  rw [← hsplit] at h
  have hnn : 0 ≤ ∑ t ∈ Finset.univ.erase i, |μ t| :=
    Finset.sum_nonneg (fun t _ => abs_nonneg _)
  have hpos : 1 ≤ |μ i| := by
    rcases lt_trichotomy (μ i) 0 with h' | h' | h'
    · rw [abs_of_neg h']; omega
    · exact absurd h' hi
    · rw [abs_of_pos h']; omega
  have hrest : ∑ t ∈ Finset.univ.erase i, |μ t| = 0 := by omega
  have hzero : ∀ t, t ≠ i → μ t = 0 := by
    intro t ht
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => abs_nonneg (μ t))).mp hrest t
      (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
    exact abs_eq_zero.mp this
  have hi1 : |μ i| = 1 := by omega
  refine ⟨i, ?_⟩
  rcases abs_eq (zero_le_one' Int) |>.mp hi1 with h1 | h1
  · left; funext t
    by_cases ht : t = i
    · subst ht; simp [basisWeight, h1]
    · simp [basisWeight, ht, hzero t ht]
  · right; funext t
    by_cases ht : t = i
    · subst ht; simp [negWeight, basisWeight, h1]
    · simp [negWeight, basisWeight, ht, hzero t ht]

lemma basis_ne_neg (i j : Fin g) : basisWeight i ≠ negWeight (basisWeight j) := by
  intro h
  have := congrFun h i
  simp only [basisWeight, negWeight, if_true] at this
  split_ifs at this <;> omega

def stdV (g : Nat) (hg : 1 ≤ g) : GWeightModule g (basisWeight ⟨0, hg⟩) where
  mult := fun μ => if absSum μ = 1 then 1 else 0
  mult_highest := by simp [absSum_basis]
  support_le := by
    intro μ hμ
    have h : absSum μ = 1 := by by_contra hc; simp [hc] at hμ
    obtain ⟨i, rfl | rfl⟩ := absSum_struct μ h
    · by_cases hi : i = ⟨0, hg⟩
      · subst hi
        have : subWeight (basisWeight (⟨0, hg⟩ : Fin g)) (basisWeight ⟨0, hg⟩) =
            zeroWeight g := by funext t; simp [subWeight, zeroWeight]
        rw [this]; exact InGPosCone.zero
      · rw [← add_zero_w (subWeight _ _)]
        refine InGPosCone.add InGPosCone.zero (Or.inl ⟨⟨0, hg⟩, i, ?_, rfl⟩)
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp only; omega
    · rw [← add_zero_w (subWeight _ _)]
      have : subWeight (basisWeight (⟨0, hg⟩ : Fin g)) (negWeight (basisWeight i)) =
          addWeight (basisWeight ⟨0, hg⟩) (basisWeight i) := by
        funext t; simp [subWeight, addWeight, negWeight]
      rw [this]
      exact InGPosCone.add InGPosCone.zero (Or.inr ⟨⟨0, hg⟩, i, Nat.zero_le _, rfl⟩)
  weyl_inv := by
    intro w μ
    simp only [absSum_weyl]

def stdM1 (g : Nat) (hg : 1 ≤ g) : MWeightModule g (basisWeight ⟨0, hg⟩) where
  mult := fun μ => if absSum μ = 1 ∧ weightSum μ = 1 then 1 else 0
  mult_highest := by simp [absSum_basis, ws_basis]
  support_le := by
    intro μ hμ
    have h : absSum μ = 1 ∧ weightSum μ = 1 := by by_contra hc; simp [hc] at hμ
    obtain ⟨i, rfl | rfl⟩ := absSum_struct μ h.1
    · by_cases hi : i = ⟨0, hg⟩
      · subst hi
        have : subWeight (basisWeight (⟨0, hg⟩ : Fin g)) (basisWeight ⟨0, hg⟩) =
            zeroWeight g := by funext t; simp [subWeight, zeroWeight]
        rw [this]; exact InMPosCone.zero
      · rw [← add_zero_w (subWeight _ _)]
        refine InMPosCone.add InMPosCone.zero ⟨⟨0, hg⟩, i, ?_, rfl⟩
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp only; omega
    · have := h.2; rw [ws_negbasis] at this; omega

lemma dual_basis (i : Fin g) :
    dualWeight (basisWeight i) = negWeight (basisWeight (revFin i)) := by
  funext t; simp only [dualWeight, negWeight, basis_rev]

def stdM2 (g : Nat) (hg : 1 ≤ g) : MWeightModule g (dualWeight (basisWeight ⟨0, hg⟩)) where
  mult := fun μ => if absSum μ = 1 ∧ weightSum μ = -1 then 1 else 0
  mult_highest := by simp [dual_basis, absSum_negbasis, ws_negbasis]
  support_le := by
    intro μ hμ
    have h : absSum μ = 1 ∧ weightSum μ = -1 := by by_contra hc; simp [hc] at hμ
    obtain ⟨i, rfl | rfl⟩ := absSum_struct μ h.1
    · have := h.2; rw [ws_basis] at this; omega
    · rw [dual_basis]
      have e : subWeight (negWeight (basisWeight (revFin (⟨0, hg⟩ : Fin g))))
          (negWeight (basisWeight i)) =
          subWeight (basisWeight i) (basisWeight (revFin ⟨0, hg⟩)) := by
        funext t; simp only [subWeight, negWeight]; ring
      rw [e]
      by_cases hi : i = revFin ⟨0, hg⟩
      · subst hi
        have : subWeight (basisWeight (revFin (⟨0, hg⟩ : Fin g)))
            (basisWeight (revFin ⟨0, hg⟩)) = zeroWeight g := by
          funext t; simp [subWeight, zeroWeight]
        rw [this]; exact InMPosCone.zero
      · rw [← add_zero_w (subWeight _ _)]
        refine InMPosCone.add InMPosCone.zero ⟨i, revFin ⟨0, hg⟩, ?_, rfl⟩
        have h1 : i.val ≠ (revFin (⟨0, hg⟩ : Fin g)).val := fun h => hi (Fin.ext h)
        have h2 := i.isLt
        simp only [revFin] at h1 ⊢; omega

lemma gdom_e1 (g : Nat) (hg : 1 ≤ g) : IsGDominant (basisWeight (⟨0, hg⟩ : Fin g)) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have : j ≠ ⟨0, hg⟩ := fun h => by rw [h] at hij; simp at hij
    simp only [basisWeight, if_neg this]
    split_ifs <;> omega
  · simp only [basisWeight]; split_ifs <;> omega

lemma absSum_ws (μ : Weight g) (h : absSum μ = 1) : weightSum μ = 1 ∨ weightSum μ = -1 := by
  obtain ⟨i, rfl | rfl⟩ := absSum_struct μ h
  · left; exact ws_basis i
  · right; exact ws_negbasis i

def stdD (g : Nat) (hg : 1 ≤ g) : LeviDecomposition (stdV g hg) where
  constituents := [⟨_, (gdom_e1 g hg).1, stdM1 g hg⟩,
    ⟨_, mdom_of_gdom (gdom_e1 g hg), stdM2 g hg⟩]
  sum_mult := by
    intro μ
    simp only [stdV, stdM1, stdM2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h : absSum μ = 1
    · rcases absSum_ws μ h with h' | h'
      · simp [h, h']
      · simp [h, h']
    · simp [h]

lemma part2 (g : Nat) (hg : 1 ≤ g) :
    IsGDominant (basisWeight (⟨0, hg⟩ : Fin g)) ∧
      ∃ (V : GWeightModule g (basisWeight ⟨0, hg⟩)) (D : LeviDecomposition V),
        D.constituents.length = 2 ∧
        constituentCount D.constituents (basisWeight ⟨0, hg⟩) = 1 ∧
        constituentCount D.constituents (dualWeight (basisWeight ⟨0, hg⟩)) = 1 := by
  have hne : dualWeight (basisWeight (⟨0, hg⟩ : Fin g)) ≠ basisWeight ⟨0, hg⟩ := by
    apply dual_ne (gdom_e1 g hg)
    intro h
    have := congrFun h ⟨0, hg⟩
    simp [basisWeight, zeroWeight] at this
  refine ⟨gdom_e1 g hg, stdV g hg, stdD g hg, rfl, ?_, ?_⟩
  · simp only [stdD, constituentCount]
    rw [if_pos ((weightEqb_iff _ _).mpr rfl), if_neg (fun e => hne ((weightEqb_iff _ _).mp e))]
  · simp only [stdD, constituentCount]
    rw [if_neg (fun e => hne ((weightEqb_iff _ _).mp e).symm),
      if_pos ((weightEqb_iff _ _).mpr rfl)]

end

end X187w3C

open X187w3C OMA.S_mo_344744 in
theorem OMA.solution : type_of% @OMA.S_mo_344744.main := by
  refine ⟨fun g k hk => ⟨hk.1, mdom_of_gdom hk, ⟨wRel g, act_wRel k, ?_, ?_⟩,
    fun V D => part1 k hk V D⟩, fun g hg => part2 g hg⟩
  · intro α
    rw [act_wRel]
    constructor
    · intro h; have := levi_dual h; rwa [dual_dual] at this
    · exact levi_dual
  · intro α
    rw [act_wRel]
    constructor
    · intro h
      have := siegel_comp h
      have e : (fun t => dualWeight α (revFin t)) = negWeight α := by
        funext t; simp [dualWeight, negWeight, rev_rev]
      rwa [e] at this
    · intro h
      exact siegel_comp h
