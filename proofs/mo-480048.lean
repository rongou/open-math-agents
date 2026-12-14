import OMAStatements.S_mo_480048
import Mathlib

namespace OMA.MO480048

open OMA.S_mo_480048

open OMA.S_mo_480048

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

theorem fiber_singleton (t : Fiber Obj.singleton) : t = 0 := by
  have h : (t : ℕ) < 1 := t.isLt
  apply Fin.ext
  have h0 : ((0 : Fiber Obj.singleton) : ℕ) = 0 := rfl
  rw [h0]
  omega

theorem fiber_pair (t : Fiber Obj.pair) : t = 0 ∨ t = 1 := by
  have h : (t : ℕ) < 2 := t.isLt
  have h0 : ((0 : Fiber Obj.pair) : ℕ) = 0 := rfl
  have h1 : ((1 : Fiber Obj.pair) : ℕ) = 1 := rfl
  have h2 : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
  rcases h2 with h' | h'
  · left; exact Fin.ext (h'.trans h0.symm)
  · right; exact Fin.ext (h'.trans h1.symm)

theorem isZero_singleton : IsZero Obj.singleton := by
  constructor
  · intro Y
    refine ⟨⟨⟨0⟩, fun f => ?_⟩⟩
    apply Subtype.ext
    funext t
    rw [fiber_singleton t]
    exact f.property
  · intro Y
    refine ⟨⟨⟨0⟩, fun f => ?_⟩⟩
    apply Subtype.ext
    funext t
    exact (fiber_singleton _).trans (fiber_singleton _).symm

theorem id_pair_ne_zero : 𝟙 Obj.pair ≠ (0 : Obj.pair ⟶ Obj.pair) := by
  intro h
  have h2 : (1 : Fiber Obj.pair) = 0 :=
    congrArg (fun g : Obj.pair ⟶ Obj.pair => g.val 1) h
  have h3 := congrArg Fin.val h2
  have h0 : ((0 : Fiber Obj.pair) : ℕ) = 0 := rfl
  have h1 : ((1 : Fiber Obj.pair) : ℕ) = 1 := rfl
  rw [h0, h1] at h3
  exact absurd h3 (by decide)

theorem pair_hom_cases (f : Obj.pair ⟶ Obj.pair) (hne : f ≠ 0) : f = 𝟙 Obj.pair := by
  have h0 : f.val 0 = 0 := f.property
  have h1 : f.val 1 = 1 := by
    by_contra h
    apply hne
    apply Subtype.ext
    funext t
    rcases fiber_pair t with rfl | rfl
    · exact h0
    · rcases fiber_pair (f.val 1) with h' | h'
      · exact h'
      · exact absurd h' h
  apply Subtype.ext
  funext t
  rcases fiber_pair t with rfl | rfl
  · exact h0
  · exact h1

theorem simple_pair : Simple Obj.pair := by
  refine ⟨fun {Y} f _ => ⟨fun hiso hf0 => ?_, fun hne => ?_⟩⟩
  · subst hf0
    have h1 : 𝟙 Obj.pair = 0 := by
      have h := IsIso.inv_hom_id (0 : Y ⟶ Obj.pair)
      rw [comp_zero] at h
      exact h.symm
    exact id_pair_ne_zero h1
  · cases Y with
    | singleton => exact absurd (isZero_singleton.eq_of_src f 0) hne
    | pair =>
      rw [pair_hom_cases f hne]
      infer_instance

theorem not_simple_singleton : ¬ Simple Obj.singleton := by
  intro h
  exact Simple.not_isZero Obj.singleton isZero_singleton

theorem card_pair : Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) = 2 := by
  decide

theorem loc : (𝟭 Obj).IsLocalization awayFromPair := by
  apply Functor.IsLocalization.for_id
  intro X Y f hf
  obtain ⟨hX, hY⟩ := hf
  cases X with
  | pair => exact absurd rfl hX
  | singleton =>
    cases Y with
    | pair => exact absurd rfl hY
    | singleton =>
      have h : f = 𝟙 Obj.singleton := isZero_singleton.eq_of_src f _
      rw [h]
      exact MorphismProperty.isomorphisms.infer_property _

theorem chain_le (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)]
    (H : ℕ) (hH : ∀ X Y : D, Fintype.card (X ⟶ Y) ≤ H) (m : ℕ) :
    chainCount D m ≤ Fintype.card D ^ (m + 1) * H ^ m := by
  unfold chainCount
  calc ∑ X : Fin (m + 1) → D, ∏ j : Fin m, Fintype.card (X j.castSucc ⟶ X j.succ)
      ≤ ∑ _X : Fin (m + 1) → D, H ^ m := by
        apply Finset.sum_le_sum
        intro X _
        calc ∏ j : Fin m, Fintype.card (X j.castSucc ⟶ X j.succ)
            ≤ ∏ _j : Fin m, H :=
              Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => hH _ _)
          _ = H ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Fintype.card D ^ (m + 1) * H ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, smul_eq_mul]

theorem terms_nonneg (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)]
    (s : ℝ) (hs0 : 0 ≤ s) (m : ℕ) : 0 ≤ noguchiTerms D s m := by
  unfold noguchiTerms
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hs0 _)

theorem terms_bound (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)]
    (K : ℕ) (hK : ∀ m, chainCount D (m + 1) ≤ K ^ (m + 2))
    (s : ℝ) (hs0 : 0 ≤ s) (hs : (K : ℝ) * s ≤ 1 / 2) (m : ℕ) :
    noguchiTerms D s m ≤ (K : ℝ) * (1 / 2) ^ m := by
  unfold noguchiTerms
  have hc : (chainCount D (m + 1) : ℝ) ≤ (K : ℝ) ^ (m + 2) := by exact_mod_cast hK m
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith
  have hsp : 0 ≤ s ^ (m + 1) := pow_nonneg hs0 _
  have hcn : (0 : ℝ) ≤ (chainCount D (m + 1) : ℝ) := Nat.cast_nonneg _
  have h1 : (chainCount D (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (chainCount D (m + 1) : ℝ) :=
    div_le_self hcn hm
  have hKs : 0 ≤ (K : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs0
  calc (chainCount D (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) * s ^ (m + 1)
      ≤ (K : ℝ) ^ (m + 2) * s ^ (m + 1) :=
        mul_le_mul (h1.trans hc) le_rfl hsp (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (K : ℝ) * ((K : ℝ) * s) ^ (m + 1) := by ring
    _ ≤ (K : ℝ) * (1 / 2) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hKs hs _) (Nat.cast_nonneg _)
    _ ≤ (K : ℝ) * (1 / 2) ^ m :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)) (Nat.cast_nonneg _)

theorem summable_of (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)]
    (K : ℕ) (hK : ∀ m, chainCount D (m + 1) ≤ K ^ (m + 2))
    (s : ℝ) (hs0 : 0 ≤ s) (hs : (K : ℝ) * s ≤ 1 / 2) : Summable (noguchiTerms D s) :=
  Summable.of_nonneg_of_le (fun m => terms_nonneg D s hs0 m)
    (fun m => terms_bound D K hK s hs0 hs m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (K : ℝ))

theorem terms_mono (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)]
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (m : ℕ) :
    noguchiTerms D s m ≤ noguchiTerms D t m := by
  unfold noguchiTerms
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem euler_anti (s t : ℝ) (hs : 0 < s) (hst : s < t) : eulerFactor t < eulerFactor s := by
  unfold eulerFactor
  rw [card_pair]
  simp only [Nat.cast_ofNat]
  have h1 : (2 : ℝ) ^ (-t) < (2 : ℝ) ^ (-s) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h3 : 0 < 1 - (2 : ℝ) ^ (-s) := by linarith
  have h4 : 0 < 1 - (2 : ℝ) ^ (-t) := by linarith
  exact (inv_lt_inv₀ h4 h3).mpr (by linarith)

theorem part5 (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)] :
    ∃ s : ℝ, 0 < s ∧ Summable (noguchiTerms D s) ∧ eulerFactor s ≠ noguchi D s := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : ℕ, ∀ X Y : D, Fintype.card (X ⟶ Y) ≤ H :=
    ⟨Finset.univ.sup (fun p : D × D => Fintype.card (p.1 ⟶ p.2)),
      fun X Y => Finset.le_sup (f := fun p : D × D => Fintype.card (p.1 ⟶ p.2))
        (Finset.mem_univ (X, Y))⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = (Fintype.card D + 1) * (H + 1) := ⟨_, rfl⟩
  have hK1 : 0 < K := by rw [hK]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hKc : ∀ m, chainCount D (m + 1) ≤ K ^ (m + 2) := by
    intro m
    refine (chain_le D H hH (m + 1)).trans ?_
    rw [hK, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _)
      ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hs1 : (0 : ℝ) < 1 / (4 * K) := one_div_pos.mpr (by linarith)
  have hs2 : (0 : ℝ) < 1 / (2 * K) := one_div_pos.mpr (by linarith)
  have h12 : 1 / (4 * (K : ℝ)) < 1 / (2 * K) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hb1 : (K : ℝ) * (1 / (4 * K)) ≤ 1 / 2 := by
    have e : (K : ℝ) * (1 / (4 * K)) = 1 / 4 := by field_simp
    rw [e]; norm_num
  have hb2 : (K : ℝ) * (1 / (2 * K)) ≤ 1 / 2 := by
    have e : (K : ℝ) * (1 / (2 * K)) = 1 / 2 := by field_simp
    rw [e]
  have sum1 : Summable (noguchiTerms D (1 / (4 * K))) := summable_of D K hKc _ hs1.le hb1
  have sum2 : Summable (noguchiTerms D (1 / (2 * K))) := summable_of D K hKc _ hs2.le hb2
  by_contra hcon
  have e1 : eulerFactor (1 / (4 * (K : ℝ))) = noguchi D (1 / (4 * K)) := by
    by_contra hne
    exact hcon ⟨_, hs1, sum1, hne⟩
  have e2 : eulerFactor (1 / (2 * (K : ℝ))) = noguchi D (1 / (2 * K)) := by
    by_contra hne
    exact hcon ⟨_, hs2, sum2, hne⟩
  have hmono : noguchi D (1 / (4 * K)) ≤ noguchi D (1 / (2 * K)) := by
    unfold noguchi
    exact Real.exp_le_exp.mpr
      (Summable.tsum_le_tsum (fun m => terms_mono D _ _ hs1.le h12.le m) sum1 sum2)
  have hanti := euler_anti _ _ hs1 h12
  linarith

theorem main' :
    IsZero Obj.singleton ∧
    (∀ X : Obj, Simple X ↔ X = Obj.pair) ∧
    Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) = 2 ∧
    (𝟭 Obj).IsLocalization awayFromPair ∧
    (∀ (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)],
      ∃ s : ℝ, 0 < s ∧ Summable (noguchiTerms D s) ∧ eulerFactor s ≠ noguchi D s) := by
  refine ⟨isZero_singleton, ?_, card_pair, loc, fun D _ _ _ => part5 D⟩
  intro X
  cases X with
  | singleton => exact ⟨fun h => absurd h not_simple_singleton, fun h => by cases h⟩
  | pair => exact ⟨fun _ => rfl, fun _ => simple_pair⟩

end OMA.MO480048

theorem OMA.solution : type_of% @OMA.S_mo_480048.main := by
  exact OMA.MO480048.main'
