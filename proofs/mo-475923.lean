import OMAStatements.S_mo_475923
import Mathlib

namespace OMA.P_mo_475923

open OMA.S_mo_475923
open OMA.S_mo_475923.MO475923Bellman
open OMA.S_mo_475923.MO475923Brackets
open scoped ENNReal BigOperators
open Filter Topology

/-! ### Section 1: General Bellman framework & tail-cost machinery -/

section GeneralBellman

variable {S A : Type*} [Fintype A] [Nonempty A]

private lemma fair_mono {x₁ x₂ y₁ y₂ : ℝ≥0∞} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    fair x₁ y₁ ≤ fair x₂ y₂ := by
  unfold fair
  gcongr

private lemma fair_add_le (x₁ x₂ y₁ y₂ : ℝ≥0∞) :
    fair (x₁ + x₂) (y₁ + y₂) = fair x₁ y₁ + (2 : ℝ≥0∞)⁻¹ * (x₂ + y₂) := by
  unfold fair
  have h1 : x₁ + x₂ + (y₁ + y₂) = (x₁ + y₁) + (x₂ + y₂) := by ring
  rw [h1, mul_add, add_assoc]

private lemma truncated_mono (g : Model S A) (p : Strategy S A) :
    ∀ (n : ℕ) (h : History A) (x : S), truncated g p n h x ≤ truncated g p (n + 1) h x
  | 0, _, _ => zero_le
  | n + 1, h, x => by
    simp only [truncated]
    split_ifs
    · exact le_rfl
    · refine Finset.sum_le_sum (fun a _ => ?_)
      exact mul_le_mul_of_nonneg_left
        (fair_mono (truncated_mono g p n _ _) (truncated_mono g p n _ _)) zero_le

private lemma sum_stationary_weight (f : S → A) (h : History A) (x : S) (φ : A → ℝ≥0∞) :
    ∑ a, (stationary f).weight h x a * φ a = φ (f x) := by
  classical
  change ∑ a, (if a = f x then (1 : ℝ≥0∞) else 0) * φ a = φ (f x)
  simp [ite_mul]

private lemma truncated_stationary (g : Model S A) (f : S → A) :
    ∀ (n : ℕ) (h₁ h₂ : History A) (x : S),
      truncated g (stationary f) n h₁ x = truncated g (stationary f) n h₂ x
  | 0, _, _, _ => rfl
  | n + 1, h₁, h₂, x => by
    simp only [truncated]
    split_ifs with ht
    · rfl
    · rw [sum_stationary_weight, sum_stationary_weight]
      rw [truncated_stationary g f n ((f x, true) :: h₁) ((f x, true) :: h₂),
          truncated_stationary g f n ((f x, false) :: h₁) ((f x, false) :: h₂)]

private lemma truncated_stationary_succ (g : Model S A) (f : S → A) (n : ℕ) (x : S) :
    truncated g (stationary f) (n + 1) [] x =
      if g.terminal x then 0
      else fair (truncated g (stationary f) n [] (g.move x (f x) true))
                (truncated g (stationary f) n [] (g.move x (f x) false)) := by
  simp only [truncated]
  split_ifs with ht
  · rfl
  · rw [sum_stationary_weight]
    rw [truncated_stationary g f n ((f x, true) :: []) [] _,
        truncated_stationary g f n ((f x, false) :: []) [] _]

private noncomputable def bellman (g : Model S A) (V : S → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  if g.terminal x then 0
  else ⨅ a : A, fair (V (g.move x a true)) (V (g.move x a false))

private lemma bellman_mono (g : Model S A) {U V : S → ℝ≥0∞} (h : ∀ x, U x ≤ V x) (x : S) :
    bellman g U x ≤ bellman g V x := by
  unfold bellman
  split_ifs
  · exact le_rfl
  · exact iInf_mono (fun a => fair_mono (h _) (h _))

private noncomputable def bellmanIter (g : Model S A) (B : S → ℝ≥0∞) : ℕ → S → ℝ≥0∞
  | 0, x => B x
  | d + 1, x => bellman g (bellmanIter g B d) x

private lemma bellmanIter_zero_le_succ (g : Model S A) :
    ∀ (d : ℕ) (x : S), bellmanIter g (fun _ => 0) d x ≤ bellmanIter g (fun _ => 0) (d + 1) x
  | 0, _ => zero_le
  | d + 1, x => bellman_mono g (bellmanIter_zero_le_succ g d) x

private lemma bellmanIter_zero_monotone (g : Model S A) (x : S) :
    Monotone (fun d => bellmanIter g (fun _ => 0) d x) :=
  monotone_nat_of_le_succ (fun d => bellmanIter_zero_le_succ g d x)

private noncomputable def tailCost (g : Model S A) (p : Strategy S A) (Φ : S → ℝ≥0∞) :
    ℕ → History A → S → ℝ≥0∞
  | 0, _, x => if g.terminal x then 0 else Φ x
  | d + 1, h, x =>
    if g.terminal x then 0
    else ∑ a, p.weight h x a * (2 : ℝ≥0∞)⁻¹ *
      (tailCost g p Φ d ((a, true) :: h) (g.move x a true) +
       tailCost g p Φ d ((a, false) :: h) (g.move x a false))

private lemma tailCost_mono_inv (g : Model S A) (p : Strategy S A) (P : S → Prop)
    (hP : ∀ x a b, P x → P (g.move x a b)) {Φ Ψ : S → ℝ≥0∞}
    (hΦ : ∀ x, P x → g.terminal x = false → Φ x ≤ Ψ x) :
    ∀ (d : ℕ) (h : History A) (x : S), P x → tailCost g p Φ d h x ≤ tailCost g p Ψ d h x
  | 0, _, x, hx => by
    simp only [tailCost]; split_ifs with ht
    · exact le_rfl
    · exact hΦ x hx (Bool.eq_false_iff.mpr ht)
  | d + 1, h, x, hx => by
    simp only [tailCost]
    split_ifs
    · exact le_rfl
    · refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (add_le_add (tailCost_mono_inv g p P hP hΦ d _ _ (hP x a true hx))
                    (tailCost_mono_inv g p P hP hΦ d _ _ (hP x a false hx))) zero_le)

private lemma tailCost_add (g : Model S A) (p : Strategy S A) (Φ Ψ : S → ℝ≥0∞) :
    ∀ (d : ℕ) (h : History A) (x : S),
      tailCost g p (fun y => Φ y + Ψ y) d h x = tailCost g p Φ d h x + tailCost g p Ψ d h x
  | 0, _, x => by simp only [tailCost]; split_ifs <;> simp
  | d + 1, h, x => by
    simp only [tailCost]
    split_ifs
    · simp
    · simp only [tailCost_add g p Φ Ψ d, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_); ring

private lemma tailCost_const_mul (g : Model S A) (p : Strategy S A) (c : ℝ≥0∞) (Φ : S → ℝ≥0∞) :
    ∀ (d : ℕ) (h : History A) (x : S),
      tailCost g p (fun y => c * Φ y) d h x = c * tailCost g p Φ d h x
  | 0, _, x => by simp only [tailCost]; split_ifs <;> simp
  | d + 1, h, x => by
    simp only [tailCost]
    split_ifs
    · simp
    · simp only [tailCost_const_mul g p c Φ d, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_); ring

private lemma tailCost_sum {ι : Type*} (g : Model S A) (p : Strategy S A) (s : Finset ι)
    (Φ : ι → S → ℝ≥0∞) (d : ℕ) (h : History A) (x : S) :
    tailCost g p (fun y => ∑ i ∈ s, Φ i y) d h x = ∑ i ∈ s, tailCost g p (Φ i) d h x := by
  induction s using Finset.cons_induction with
  | empty => simpa using tailCost_const_mul g p 0 (fun _ => 0) d h x
  | cons a s _ ih => simp only [Finset.sum_cons, tailCost_add, ih]

/-- A family `V d` with `V (d+1) ≤ fair (V d) (V d)` after any action is bounded by the
truncated cost plus the tail cost of `V 0`. -/
private lemma le_truncated_add_tail (g : Model S A) (p : Strategy S A)
    (P : S → Prop) (hP : ∀ x a b, P x → P (g.move x a b))
    (V : ℕ → S → ℝ≥0∞) (hT : ∀ d x, P x → g.terminal x = true → V d x = 0)
    (hS : ∀ d x a, P x → g.terminal x = false →
      V (d + 1) x ≤ fair (V d (g.move x a true)) (V d (g.move x a false))) :
    ∀ (d : ℕ) (h : History A) (x : S), P x →
      V d x ≤ truncated g p d h x + tailCost g p (V 0) d h x
  | 0, _, x, hx => by
    simp only [truncated, tailCost, zero_add]
    split_ifs with ht
    · rw [hT 0 x hx ht]
    · exact le_rfl
  | d + 1, h, x, hx => by
    simp only [truncated, tailCost]
    split_ifs with ht
    · simp [hT _ x hx ht]
    · rw [← Finset.sum_add_distrib, ← one_mul (V _ x), ← p.normalized h x, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_assoc, ← mul_add, ← fair_add_le]
      exact mul_le_mul_of_nonneg_left ((hS d x a hx (by simpa using ht)).trans
        (fair_mono (le_truncated_add_tail g p P hP V hT hS d _ _ (hP x a true hx))
          (le_truncated_add_tail g p P hP V hT hS d _ _ (hP x a false hx)))) zero_le

private lemma bellmanIter_le_tail (g : Model S A) (p : Strategy S A) (B : S → ℝ≥0∞)
    (hB : ∀ x, g.terminal x = true → B x = 0) (d : ℕ) (h : History A) (x : S) :
    bellmanIter g B d x ≤ truncated g p d h x + tailCost g p B d h x :=
  le_truncated_add_tail g p (fun _ => True) (fun _ _ _ _ => trivial) (bellmanIter g B)
    (fun d x _ ht => by cases d <;> simp [bellmanIter, bellman, ht, hB])
    (fun d x a _ ht => by simp only [bellmanIter, bellman, ht]; exact iInf_le (fun a => fair _ _) a)
    d h x trivial

private lemma bellmanIter_zero_le_truncated (g : Model S A) (p : Strategy S A) (d : ℕ)
    (h : History A) (x : S) : bellmanIter g (fun _ => 0) d x ≤ truncated g p d h x := by
  have := tailCost_const_mul g p 0 (fun _ => 0) d h x
  simp only [zero_mul] at this
  simpa [this] using bellmanIter_le_tail g p _ (fun _ _ => rfl) d h x


private lemma numerator_eq_bellmanIter (g : Model S A) (B : S → ℕ) :
    ∀ (d : ℕ) (x : S),
      ((numerator g B d x : ℝ≥0∞) / (2 : ℝ≥0∞) ^ d) =
        bellmanIter g (fun y => (B y : ℝ≥0∞)) d x
  | 0, x => by simp [numerator, bellmanIter]
  | d + 1, x => by
    simp only [numerator, bellmanIter, bellman]
    split_ifs with ht
    · simp
    · have h2pos : (2 : ℝ≥0∞) ^ (d + 1) ≠ 0 := by positivity
      have h2top : (2 : ℝ≥0∞) ^ (d + 1) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      have hinf_cast : ((Finset.univ.inf' Finset.univ_nonempty (fun a : A =>
          2 ^ (d + 1) + numerator g B d (g.move x a true) +
            numerator g B d (g.move x a false)) : ℕ) : ℝ≥0∞) =
          ⨅ a : A, ((2 ^ (d + 1) + numerator g B d (g.move x a true) +
            numerator g B d (g.move x a false) : ℕ) : ℝ≥0∞) := by
        obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun a : A => 2 ^ (d + 1) + numerator g B d (g.move x a true) +
            numerator g B d (g.move x a false))
        apply le_antisymm
        · refine le_iInf (fun a => ?_)
          exact_mod_cast Finset.inf'_le _ (Finset.mem_univ a)
        · rw [ha₀]
          exact iInf_le _ a₀
      rw [hinf_cast]
      have hdiv_iInf : ∀ (F : A → ℝ≥0∞), (⨅ a, F a) / (2 : ℝ≥0∞) ^ (d + 1) =
          ⨅ a, (F a / (2 : ℝ≥0∞) ^ (d + 1)) := by
        intro F
        apply le_antisymm
        · refine le_iInf (fun a => ENNReal.div_le_div_right (iInf_le F a) _)
        · rw [ENNReal.le_div_iff_mul_le (Or.inl h2pos) (Or.inl h2top)]
          refine le_iInf (fun a => ?_)
          rw [← ENNReal.le_div_iff_mul_le (Or.inl h2pos) (Or.inl h2top)]
          exact iInf_le (fun a => F a / (2 : ℝ≥0∞) ^ (d + 1)) a
      rw [hdiv_iInf]
      refine iInf_congr (fun a => ?_)
      push_cast
      rw [ENNReal.add_div, ENNReal.add_div, ENNReal.div_self h2pos h2top]
      have hpow : (2 : ℝ≥0∞) ^ (d + 1) = 2 * (2 : ℝ≥0∞) ^ d := by rw [pow_succ']
      have hdiv2 : ∀ z : ℝ≥0∞, z / (2 : ℝ≥0∞) ^ (d + 1) = (2 : ℝ≥0∞)⁻¹ * (z / (2 : ℝ≥0∞) ^ d) := by
        intro z
        rw [hpow, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          div_eq_mul_inv]
        ring
      rw [hdiv2, hdiv2,
        numerator_eq_bellmanIter g B d (g.move x a true),
        numerator_eq_bellmanIter g B d (g.move x a false)]
      unfold fair
      ring

private lemma decode_eq_toReal_bellmanIter (g : Model S A) (B : S → ℕ) (d : ℕ) (x : S) :
    decode d (numerator g B d x) = (bellmanIter g (fun y => (B y : ℝ≥0∞)) d x).toReal := by
  rw [← numerator_eq_bellmanIter g B d x]
  unfold decode
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

private lemma fair_iSup (u v : ℕ → ℝ≥0∞) (hu : Monotone u) (hv : Monotone v) :
    (⨆ n, fair (u n) (v n)) = fair (⨆ n, u n) (⨆ n, v n) := by
  unfold fair
  rw [← ENNReal.add_iSup, ← ENNReal.mul_iSup]
  congr 1; congr 1
  apply le_antisymm
  · exact iSup_le (fun n => add_le_add (le_iSup u n) (le_iSup v n))
  · rw [ENNReal.iSup_add]
    refine iSup_le (fun i => ?_)
    rw [ENNReal.add_iSup]
    refine iSup_le (fun j => ?_)
    exact le_trans (add_le_add (hu (le_max_left i j)) (hv (le_max_right i j)))
      (le_iSup (fun n => u n + v n) (max i j))

private lemma iSup_iInf_fin {f : ℕ → A → ℝ≥0∞} (hf : ∀ a, Monotone (fun n => f n a)) :
    (⨆ n, ⨅ a, f n a) = ⨅ a, ⨆ n, f n a := by
  apply le_antisymm
  · exact iSup_le (fun n => iInf_mono (fun a => le_iSup (fun m => f m a) n))
  · have hex : ∀ n : ℕ, ∃ a : A, f n a = ⨅ b, f n b := fun n => by
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun b : A => f n b)
      refine ⟨a, ?_⟩
      apply le_antisymm
      · rw [← ha]
        exact le_iInf (fun b => Finset.inf'_le _ (Finset.mem_univ b))
      · exact iInf_le _ a
    choose act hact using hex
    have hinf : ∃ a₀ : A, ∀ N : ℕ, ∃ n ≥ N, act n = a₀ := by
      by_contra hall
      push Not at hall
      choose N hN using hall
      let M := Finset.univ.sup N
      have hge : N (act M) ≤ M := Finset.le_sup (Finset.mem_univ (act M))
      exact hN (act M) M hge rfl
    obtain ⟨a₀, ha₀⟩ := hinf
    calc (⨅ a, ⨆ n, f n a) ≤ ⨆ n, f n a₀ := iInf_le _ a₀
      _ ≤ ⨆ n, ⨅ a, f n a := by
          refine iSup_le (fun m => ?_)
          obtain ⟨n, hmn, hn⟩ := ha₀ m
          calc f m a₀ ≤ f n a₀ := hf a₀ hmn
            _ = f n (act n) := by rw [hn]
            _ = ⨅ a, f n a := hact n
            _ ≤ ⨆ k, ⨅ a, f k a := le_iSup (fun k => ⨅ a, f k a) n

private noncomputable def valStar (g : Model S A) (x : S) : ℝ≥0∞ :=
  ⨆ d, bellmanIter g (fun _ => 0) d x

private lemma valStar_bellman (g : Model S A) (x : S) :
    valStar g x = bellman g (valStar g) x := by
  unfold valStar
  have hshift : (⨆ d, bellmanIter g (fun _ => 0) d x) =
      ⨆ d, bellmanIter g (fun _ => 0) (d + 1) x := by
    apply le_antisymm
    · exact iSup_le (fun d => le_trans (bellmanIter_zero_le_succ g d x)
        (le_iSup (fun k => bellmanIter g (fun _ => 0) (k + 1) x) d))
    · exact iSup_le (fun d => le_iSup (fun k => bellmanIter g (fun _ => 0) k x) (d + 1))
  rw [hshift]
  simp only [bellmanIter, bellman]
  split_ifs with ht
  · simp
  · rw [iSup_iInf_fin (f := fun d a =>
      fair (bellmanIter g (fun _ => 0) d (g.move x a true))
           (bellmanIter g (fun _ => 0) d (g.move x a false)))
      (fun a m n hmn => fair_mono (bellmanIter_zero_monotone g _ hmn) (bellmanIter_zero_monotone g _ hmn))]
    refine iInf_congr (fun a => ?_)
    exact fair_iSup _ _ (bellmanIter_zero_monotone g _) (bellmanIter_zero_monotone g _)

private lemma exists_opt_stationary (g : Model S A) :
    ∃ f : S → A,
      (∀ x, expected g (stationary f) x = valStar g x) ∧
      (∀ x a, fair (valStar g (g.move x (f x) true)) (valStar g (g.move x (f x) false)) ≤
              fair (valStar g (g.move x a true)) (valStar g (g.move x a false))) := by
  have hex : ∀ x : S, ∃ a₀ : A, ∀ a : A,
      fair (valStar g (g.move x a₀ true)) (valStar g (g.move x a₀ false)) ≤
      fair (valStar g (g.move x a true)) (valStar g (g.move x a false)) := by
    intro x
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : A => fair (valStar g (g.move x a true)) (valStar g (g.move x a false)))
    exact ⟨a₀, fun a => ha₀ ▸ Finset.inf'_le _ (Finset.mem_univ a)⟩
  choose f hf using hex
  refine ⟨f, fun x => ?_, hf⟩
  apply le_antisymm
  · refine iSup_le (fun d => ?_)
    induction d generalizing x with
    | zero => exact zero_le
    | succ d ih =>
      rw [truncated_stationary_succ, valStar_bellman]
      unfold bellman
      split_ifs with ht
      · exact le_rfl
      · refine le_iInf (fun a => le_trans (fair_mono (ih _) (ih _)) (hf x a))
  · exact iSup_le (fun d => le_trans (bellmanIter_zero_le_truncated g (stationary f) d [] x)
      (le_iSup (fun n => truncated g (stationary f) n [] x) d))

private lemma tailCost_one_antitone (g : Model S A) (p : Strategy S A) :
    ∀ (d : ℕ) (h : History A) (x : S),
      tailCost g p (fun _ => 1) (d + 1) h x ≤ tailCost g p (fun _ => 1) d h x
  | 0, h, x => by
    simp only [tailCost]
    split_ifs with ht
    · exact le_rfl
    · calc ∑ a, p.weight h x a * (2 : ℝ≥0∞)⁻¹ *
              ((if g.terminal (g.move x a true) then 0 else 1) +
               (if g.terminal (g.move x a false) then 0 else 1))
          ≤ ∑ a, p.weight h x a * (2 : ℝ≥0∞)⁻¹ * (1 + 1) := by
            refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
              (add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)) zero_le)
        _ = ∑ a, p.weight h x a * 1 := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [mul_assoc, show (2 : ℝ≥0∞)⁻¹ * (1 + 1) = 1 by
              rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]]
        _ = 1 := by simp [p.normalized]
  | d + 1, h, x => by
    simp only [tailCost]
    split_ifs
    · exact le_rfl
    · refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (add_le_add (tailCost_one_antitone g p d _ _) (tailCost_one_antitone g p d _ _)) zero_le)

private lemma truncated_succ_eq_add_tailOne (g : Model S A) (p : Strategy S A) :
    ∀ (d : ℕ) (h : History A) (x : S),
      truncated g p (d + 1) h x = truncated g p d h x + tailCost g p (fun _ => 1) d h x
  | 0, h, x => by
    simp only [truncated, tailCost, zero_add]
    split_ifs with ht
    · rfl
    · unfold fair
      simp only [add_zero, mul_zero, mul_one, p.normalized]
  | d + 1, h, x => by
    conv_lhs => rw [truncated]
    conv_rhs => rw [truncated, tailCost]
    split_ifs with ht
    · simp
    · simp only [truncated_succ_eq_add_tailOne g p d, fair_add_le, mul_add,
        Finset.sum_add_distrib]
      congr 1
      simp only [mul_assoc]

private lemma mul_tailOne_le_truncated (g : Model S A) (p : Strategy S A) :
    ∀ (d : ℕ) (h : History A) (x : S),
      (d : ℝ≥0∞) * tailCost g p (fun _ => 1) d h x ≤ truncated g p d h x
  | 0, _, _ => by simp
  | d + 1, h, x => by
    rw [truncated_succ_eq_add_tailOne, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add
      (le_trans (mul_le_mul_of_nonneg_left (tailCost_one_antitone g p d h x) zero_le)
        (mul_tailOne_le_truncated g p d h x))
      (tailCost_one_antitone g p d h x)

private lemma expected_stationary_le_of_super_inv (g : Model S A) (f : S → A)
    (P : S → Prop) (hP : ∀ x a b, P x → P (g.move x a b))
    (V : S → ℝ≥0∞) (hV_super : ∀ x, P x → g.terminal x = false →
      fair (V (g.move x (f x) true)) (V (g.move x (f x) false)) ≤ V x)
    (x : S) (hx : P x) :
    expected g (stationary f) x ≤ V x := by
  refine iSup_le (fun d => ?_)
  induction d generalizing x with
  | zero => exact zero_le
  | succ d ih =>
    rw [truncated_stationary_succ]
    split_ifs with ht
    · exact zero_le
    · exact le_trans (fair_mono (ih _ (hP x (f x) true hx)) (ih _ (hP x (f x) false hx)))
        (hV_super x hx (Bool.eq_false_iff.mpr ht))

end GeneralBellman

/-! ### Section 2: L² tail bound for `firstArrival n K` -/

private noncomputable def sqDist {n : ℕ} (i : Fin n) (c : ℤ) (y : Position n) : ℝ≥0∞ :=
  (((y i - c).natAbs ^ 2 : ℕ) : ℝ≥0∞)

private lemma sqDist_avg_move {n : ℕ} (K : ℕ) (i : Fin n) (c : ℤ) (y : Position n) (a : Answers n) :
    (2 : ℝ≥0∞)⁻¹ * (sqDist i c ((firstArrival n K).move y a true) +
                    sqDist i c ((firstArrival n K).move y a false)) =
      sqDist i c y + 1 := by
  unfold sqDist firstArrival
  dsimp only
  have hnat : ∀ (z : ℤ), (z + 1).natAbs ^ 2 + (z - 1).natAbs ^ 2 = 2 * (z.natAbs ^ 2 + 1) := by
    intro z; zify [sq_abs]; ring
  cases h : a i
  · have h2 : (y i - 1 - c).natAbs ^ 2 + (y i + 1 - c).natAbs ^ 2 = 2 * ((y i - c).natAbs ^ 2 + 1) := by
      have := hnat (y i - c)
      rw [show y i - 1 - c = (y i - c) - 1 by omega, show y i + 1 - c = (y i - c) + 1 by omega]
      omega
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    norm_cast
    rw [h2, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · have h2 : (y i + 1 - c).natAbs ^ 2 + (y i - 1 - c).natAbs ^ 2 = 2 * ((y i - c).natAbs ^ 2 + 1) := by
      have := hnat (y i - c)
      rw [show y i - 1 - c = (y i - c) - 1 by omega, show y i + 1 - c = (y i - c) + 1 by omega]
      omega
    simp only [h, ↓reduceIte, Bool.true_eq_false]
    norm_cast
    rw [h2, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma tailCost_sqDist_le {n : ℕ} (K : ℕ) (p : Strategy (Position n) (Answers n))
    (i : Fin n) (c : ℤ) :
    ∀ (k : ℕ) (h : History (Answers n)) (y : Position n),
      tailCost (firstArrival n K) p (sqDist i c) k h y ≤
        sqDist i c y + truncated (firstArrival n K) p k h y
  | 0, _, y => by
    simp only [tailCost, truncated, add_zero]
    split_ifs <;> [exact zero_le; exact le_rfl]
  | k + 1, h, y => by
    simp only [tailCost, truncated]
    split_ifs with ht
    · exact zero_le
    · calc ∑ a, p.weight h y a * (2 : ℝ≥0∞)⁻¹ *
              (tailCost (firstArrival n K) p (sqDist i c) k ((a, true) :: h) ((firstArrival n K).move y a true) +
               tailCost (firstArrival n K) p (sqDist i c) k ((a, false) :: h) ((firstArrival n K).move y a false))
          ≤ ∑ a, p.weight h y a * (2 : ℝ≥0∞)⁻¹ *
              ((sqDist i c ((firstArrival n K).move y a true) +
                truncated (firstArrival n K) p k ((a, true) :: h) ((firstArrival n K).move y a true)) +
               (sqDist i c ((firstArrival n K).move y a false) +
                truncated (firstArrival n K) p k ((a, false) :: h) ((firstArrival n K).move y a false))) := by
            refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
              (add_le_add (tailCost_sqDist_le K p i c k _ _) (tailCost_sqDist_le K p i c k _ _)) zero_le)
        _ = ∑ a, p.weight h y a * (sqDist i c y +
              fair (truncated (firstArrival n K) p k ((a, true) :: h) ((firstArrival n K).move y a true))
                   (truncated (firstArrival n K) p k ((a, false) :: h) ((firstArrival n K).move y a false))) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            have havg := sqDist_avg_move K i c y a
            unfold fair
            have hrearr : (sqDist i c ((firstArrival n K).move y a true) +
                truncated (firstArrival n K) p k ((a, true) :: h) ((firstArrival n K).move y a true)) +
               (sqDist i c ((firstArrival n K).move y a false) +
                truncated (firstArrival n K) p k ((a, false) :: h) ((firstArrival n K).move y a false)) =
                (sqDist i c ((firstArrival n K).move y a true) +
                 sqDist i c ((firstArrival n K).move y a false)) +
                (truncated (firstArrival n K) p k ((a, true) :: h) ((firstArrival n K).move y a true) +
                 truncated (firstArrival n K) p k ((a, false) :: h) ((firstArrival n K).move y a false)) := by ring
            rw [mul_assoc, hrearr, mul_add, havg]
            ring
        _ = sqDist i c y + ∑ a, p.weight h y a *
              fair (truncated (firstArrival n K) p k ((a, true) :: h) ((firstArrival n K).move y a true))
                   (truncated (firstArrival n K) p k ((a, false) :: h) ((firstArrival n K).move y a false)) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.normalized, one_mul]

private lemma tailCost_sqDist_split {n : ℕ} (K : ℕ) (p : Strategy (Position n) (Answers n))
    (i : Fin n) (c : ℤ) (k : ℕ) :
    ∀ (m₀ : ℕ) (h : History (Answers n)) (x : Position n) (M : ℕ),
      (x i - c).natAbs ≤ M →
      tailCost (firstArrival n K) p (sqDist i c) (m₀ + k) h x +
        2 * truncated (firstArrival n K) p m₀ h x ≤
      2 * (((M + m₀) ^ 2 : ℕ) : ℝ≥0∞) * tailCost (firstArrival n K) p (fun _ => 1) (m₀ + k) h x +
        2 * truncated (firstArrival n K) p (m₀ + k) h x
  | 0, h, x, M, hM => by
    simp only [zero_add, add_zero, truncated, mul_zero]
    have hpt : ∀ y, sqDist i c y ≤ 2 * ((M ^ 2 : ℕ) : ℝ≥0∞) * 1 + 2 * sqDist i (x i) y := by
      intro y
      unfold sqDist
      norm_cast
      have htri : (y i - c).natAbs ≤ M + (y i - x i).natAbs := by omega
      have hsq : (y i - c).natAbs ^ 2 ≤ 2 * M ^ 2 + 2 * (y i - x i).natAbs ^ 2 := by
        have h2 : ∀ a b : ℕ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
          zify; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
        exact (Nat.pow_le_pow_left htri 2).trans (h2 M _)
      simpa using hsq
    calc tailCost (firstArrival n K) p (sqDist i c) k h x
        ≤ tailCost (firstArrival n K) p (fun y => 2 * ((M ^ 2 : ℕ) : ℝ≥0∞) * 1 + 2 * sqDist i (x i) y) k h x :=
          tailCost_mono_inv _ _ (fun _ => True) (fun _ _ _ _ => trivial) (fun y _ _ => hpt y) k h x trivial
      _ = 2 * ((M ^ 2 : ℕ) : ℝ≥0∞) * tailCost (firstArrival n K) p (fun _ => 1) k h x +
          2 * tailCost (firstArrival n K) p (sqDist i (x i)) k h x := by
          rw [tailCost_add, tailCost_const_mul, tailCost_const_mul]
      _ ≤ _ := by
          gcongr
          simpa [sqDist] using tailCost_sqDist_le K p i (x i) k h x
  | m₀ + 1, h, x, M, hM => by
    rw [show m₀ + 1 + k = (m₀ + k) + 1 by omega]
    simp only [tailCost, truncated]
    split_ifs with ht
    · simp
    · have hih : ∀ (a : Answers n) (b : Bool),
          tailCost (firstArrival n K) p (sqDist i c) (m₀ + k) ((a, b) :: h) ((firstArrival n K).move x a b) +
            2 * truncated (firstArrival n K) p m₀ ((a, b) :: h) ((firstArrival n K).move x a b) ≤
          2 * (((M + (m₀ + 1)) ^ 2 : ℕ) : ℝ≥0∞) *
              tailCost (firstArrival n K) p (fun _ => 1) (m₀ + k) ((a, b) :: h) ((firstArrival n K).move x a b) +
            2 * truncated (firstArrival n K) p (m₀ + k) ((a, b) :: h) ((firstArrival n K).move x a b) := by
        intro a b
        have := tailCost_sqDist_split K p i c k m₀ ((a, b) :: h) ((firstArrival n K).move x a b) (M + 1)
          (by unfold firstArrival; dsimp only; split_ifs <;> omega)
        rwa [show (M + 1) + m₀ = M + (m₀ + 1) by omega] at this
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      unfold fair
      have e : ∀ C w T₁ T₂ t₁ t₂ : ℝ≥0∞, C * (w * 2⁻¹ * (T₁ + T₂)) + 2 * (w * (1 + 2⁻¹ * (t₁ + t₂))) =
          2 * w + w * 2⁻¹ * ((C * T₁ + 2 * t₁) + (C * T₂ + 2 * t₂)) := fun _ _ _ _ _ _ => by ring
      have e1 := e 1
      simp only [one_mul] at e1
      rw [e1, e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hih a true) (hih a false)) zero_le)

private lemma tail_sq_tendsto {n : ℕ} (K : ℕ) (p : Strategy (Position n) (Answers n))
    (x : Position n) (hfin : expected (firstArrival n K) p x ≠ ⊤) (i : Fin n) (c : ℤ) :
    Tendsto (fun d => tailCost (firstArrival n K) p (sqDist i c) d [] x) atTop (𝓝 0) := by
  have hle : ∀ m, truncated (firstArrival n K) p m [] x ≤ expected (firstArrival n K) p x :=
    le_iSup (fun m => truncated (firstArrival n K) p m [] x)
  have h1 : Tendsto (fun d => tailCost (firstArrival n K) p (fun _ => 1) d [] x) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hfin)
    rw [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)),
      mul_comm]
    exact (mul_tailOne_le_truncated _ p d [] x).trans (hle d)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hT : Tendsto (fun m => expected (firstArrival n K) p x - truncated (firstArrival n K) p m [] x)
      atTop (𝓝 (expected (firstArrival n K) p x - expected (firstArrival n K) p x)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds
      (tendsto_atTop_iSup (monotone_nat_of_le_succ fun m => truncated_mono _ p m [] x)) (Or.inl hfin)
  rw [tsub_self] at hT
  obtain ⟨m, hm⟩ := ENNReal.tendsto_atTop_zero.1 hT _ (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne')
  have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2))
    (ENNReal.natCast_ne_top ((((x i - c).natAbs + m) ^ 2 : ℕ)))))
  rw [mul_zero] at h2
  obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 h2 _ (ENNReal.half_pos hε.ne')
  refine ⟨m + k, fun d hd => ?_⟩
  have hs := tailCost_sqDist_split K p i c (d - m) m [] x _ le_rfl
  rw [show m + (d - m) = d by omega] at hs
  rw [← ENNReal.add_halves ε]
  refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ne_top_of_le_ne_top hfin (hle m))) (hs.trans ?_)
  rw [add_assoc]
  refine add_le_add (hk d (by omega)) ?_
  rw [← (show (2 : ℝ≥0∞) * (ε / 2 / 2) = ε / 2 from ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top), ← mul_add]
  gcongr
  exact (hle d).trans (tsub_le_iff_right.1 (hm m le_rfl))

private lemma tail_sum_tendsto {n : ℕ} (K : ℕ) (p : Strategy (Position n) (Answers n))
    (x : Position n) (hfin : expected (firstArrival n K) p x ≠ ⊤) (Φ : Position n → ℝ≥0∞)
    (hΦ : ∀ y, (firstArrival n K).terminal y = false → Φ y ≤ ∑ i : Fin n, sqDist i (K : ℤ) y) :
    Tendsto (fun d => tailCost (firstArrival n K) p Φ d [] x) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum Finset.univ fun i _ => tail_sq_tendsto K p x hfin i K)
    (fun _ => zero_le) fun d => (tailCost_mono_inv _ p (fun _ => True) (fun _ _ _ _ => trivial)
      (fun y _ => hΦ y) d [] x trivial).trans_eq (tailCost_sum _ p _ _ d [] x)


/-! ### Section 3: Clause 1 (`n ≥ 2, K > 0`) and `fallbackNat` supersolution -/

private lemma fallbackNat_eq_fair_opposite {n : ℕ} (K : ℕ) {i j : Fin n} (hij : i ≠ j)
    (x : Position n) (ht : (firstArrival n K).terminal x = false) :
    let u : Answers n := fun r => decide (r = i)
    fair ((fallbackNat K i j ((firstArrival n K).move x u true) : ℝ≥0∞))
         ((fallbackNat K i j ((firstArrival n K).move x u false) : ℝ≥0∞)) ≤
      (fallbackNat K i j x : ℝ≥0∞) := by
  intro u
  have hlt : ∀ r : Fin n, x r < (K : ℤ) := by
    unfold firstArrival at ht
    simp only [decide_eq_false_iff_not, not_exists, not_le] at ht
    exact ht
  have hi_pos : 0 < (K : ℤ) - x i := by linarith [hlt i]
  have hj_pos : 0 < (K : ℤ) - x j := by linarith [hlt j]
  have h_bound : ∀ b : Bool,
      fallbackNat K i j ((firstArrival n K).move x u b) ≤
        ((K : ℤ) - ((firstArrival n K).move x u b) i).toNat *
        ((K : ℤ) - ((firstArrival n K).move x u b) j).toNat := by
    intro b; unfold fallbackNat; split_ifs <;> [exact Nat.zero_le _; exact le_rfl]
  have htrue_i : ((firstArrival n K).move x u true) i = x i + 1 := by simp [firstArrival, u]
  have htrue_j : ((firstArrival n K).move x u true) j = x j - 1 := by
    simp [firstArrival, u, hij.symm]
  have hfalse_i : ((firstArrival n K).move x u false) i = x i - 1 := by simp [firstArrival, u]
  have hfalse_j : ((firstArrival n K).move x u false) j = x j + 1 := by
    simp [firstArrival, u, hij.symm]
  have hsum_nat :
      (((K : ℤ) - (x i + 1)).toNat * ((K : ℤ) - (x j - 1)).toNat) +
      (((K : ℤ) - (x i - 1)).toNat * ((K : ℤ) - (x j + 1)).toNat) + 2 =
      2 * (((K : ℤ) - x i).toNat * ((K : ℤ) - x j).toNat) := by
    set a : ℕ := ((K : ℤ) - x i).toNat
    set b : ℕ := ((K : ℤ) - x j).toNat
    have ha : (a : ℤ) = (K : ℤ) - x i := Int.toNat_of_nonneg hi_pos.le
    have hb : (b : ℤ) = (K : ℤ) - x j := Int.toNat_of_nonneg hj_pos.le
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have h1 : ((K : ℤ) - (x i + 1)).toNat = a - 1 := by omega
    have h2 : ((K : ℤ) - (x j - 1)).toNat = b + 1 := by omega
    have h3 : ((K : ℤ) - (x i - 1)).toNat = a + 1 := by omega
    have h4 : ((K : ℤ) - (x j + 1)).toNat = b - 1 := by omega
    rw [h1, h2, h3, h4]
    zify [ha1, hb1]; ring
  have hle_nat : 2 + fallbackNat K i j ((firstArrival n K).move x u true) +
      fallbackNat K i j ((firstArrival n K).move x u false) ≤
      2 * fallbackNat K i j x := by
    have h0 : fallbackNat K i j x = ((K : ℤ) - x i).toNat * ((K : ℤ) - x j).toNat := by
      simp [fallbackNat, ht]
    have h1 := h_bound true
    have h2 := h_bound false
    rw [htrue_i, htrue_j] at h1
    rw [hfalse_i, hfalse_j] at h2
    omega
  unfold fair
  have hcast : (2 : ℝ≥0∞) + (fallbackNat K i j ((firstArrival n K).move x u true) : ℝ≥0∞) +
      (fallbackNat K i j ((firstArrival n K).move x u false) : ℝ≥0∞) ≤
      2 * (fallbackNat K i j x : ℝ≥0∞) := by exact_mod_cast hle_nat
  have hmul := mul_le_mul_of_nonneg_left hcast (zero_le : (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹)
  have h2inv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc 1 + (2 : ℝ≥0∞)⁻¹ * ((fallbackNat K i j ((firstArrival n K).move x u true) : ℝ≥0∞) +
        (fallbackNat K i j ((firstArrival n K).move x u false) : ℝ≥0∞))
      = (2 : ℝ≥0∞)⁻¹ * (2 + (fallbackNat K i j ((firstArrival n K).move x u true) : ℝ≥0∞) +
        (fallbackNat K i j ((firstArrival n K).move x u false) : ℝ≥0∞)) := by
          conv_rhs => rw [add_assoc (2 : ℝ≥0∞), mul_add, h2inv]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * (fallbackNat K i j x : ℝ≥0∞)) := hmul
    _ = (fallbackNat K i j x : ℝ≥0∞) := by rw [← mul_assoc, h2inv, one_mul]

private lemma fallbackNat_le_sumSq {n : ℕ} (K : ℕ) (i j : Fin n) (y : Position n) :
    (fallbackNat K i j y : ℝ≥0∞) ≤ ∑ r : Fin n, sqDist r (K : ℤ) y := by
  unfold fallbackNat
  split_ifs with ht
  · simp
  · have hlt : ∀ r : Fin n, y r < (K : ℤ) := by
      unfold firstArrival at ht
      simp only [Bool.not_eq_true, decide_eq_false_iff_not, not_exists, not_le] at ht
      exact ht
    have hi_eq : ((K : ℤ) - y i).toNat = (y i - (K : ℤ)).natAbs := by have := hlt i; omega
    have hj_eq : ((K : ℤ) - y j).toNat = (y j - (K : ℤ)).natAbs := by have := hlt j; omega
    have hle_ab : ((K : ℤ) - y i).toNat * ((K : ℤ) - y j).toNat ≤
        (y i - (K : ℤ)).natAbs ^ 2 + (y j - (K : ℤ)).natAbs ^ 2 := by
      rw [hi_eq, hj_eq]
      zify; nlinarith [sq_nonneg (((y i - (K : ℤ)).natAbs : ℤ) - ((y j - (K : ℤ)).natAbs : ℤ))]
    by_cases hij : i = j
    · subst hij
      have hsq : ((K : ℤ) - y i).toNat * ((K : ℤ) - y i).toNat = (y i - (K : ℤ)).natAbs ^ 2 := by
        rw [hi_eq, sq]
      calc ((((K : ℤ) - y i).toNat * ((K : ℤ) - y i).toNat : ℕ) : ℝ≥0∞)
          = sqDist i (K : ℤ) y := by unfold sqDist; exact_mod_cast hsq
        _ ≤ ∑ r : Fin n, sqDist r (K : ℤ) y :=
            Finset.single_le_sum (f := fun r => sqDist r (K : ℤ) y) (fun _ _ => zero_le) (Finset.mem_univ i)
    · calc ((((K : ℤ) - y i).toNat * ((K : ℤ) - y j).toNat : ℕ) : ℝ≥0∞)
          ≤ sqDist i (K : ℤ) y + sqDist j (K : ℤ) y := by
            unfold sqDist; exact_mod_cast hle_ab
        _ = ∑ r ∈ ({i, j} : Finset (Fin n)), sqDist r (K : ℤ) y := by
            rw [Finset.sum_pair hij]
        _ ≤ ∑ r : Fin n, sqDist r (K : ℤ) y :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)

private lemma optimum_eq_valStar {n : ℕ} (K : ℕ) (x : Position n) :
    optimum K x = valStar (firstArrival n K) x := by
  obtain ⟨f, hf_eq, _⟩ := exists_opt_stationary (firstArrival n K)
  apply le_antisymm
  · exact le_trans (iInf_le _ (stationary f)) (le_of_eq (hf_eq x))
  · refine le_iInf (fun p => iSup_le (fun d => ?_))
    exact le_trans (bellmanIter_zero_le_truncated (firstArrival n K) p d [] x)
      (le_iSup (fun m => truncated (firstArrival n K) p m [] x) d)

private lemma le_optimum {n K : ℕ} (P : Position n → Prop)
    (hP : ∀ y a b, P y → P ((firstArrival n K).move y a b)) (V : Position n → ℝ≥0∞)
    (hT : ∀ y, P y → (firstArrival n K).terminal y = true → V y = 0)
    (hS : ∀ y a, P y → (firstArrival n K).terminal y = false →
      V y ≤ fair (V ((firstArrival n K).move y a true)) (V ((firstArrival n K).move y a false)))
    (hQ : ∀ y, (firstArrival n K).terminal y = false → V y ≤ ∑ i : Fin n, sqDist i (K : ℤ) y)
    (x : Position n) (hx : P x) : V x ≤ optimum K x := by
  refine le_iInf fun p => ?_
  by_cases hfin : expected (firstArrival n K) p x = ⊤
  · simp [hfin]
  have := (tendsto_const_nhds (x := expected (firstArrival n K) p x)).add
    (tail_sum_tendsto K p x hfin V hQ)
  rw [add_zero] at this
  refine ge_of_tendsto' this
    fun D => (le_truncated_add_tail _ p P hP (fun _ => V) (fun _ => hT) (fun _ => hS) D [] x hx).trans
      (add_le_add (le_iSup (fun d => truncated (firstArrival n K) p d [] x) D) le_rfl)

private lemma dist_le_truncated_of_all_lt {n : ℕ} (K : ℕ) (p : Strategy (Position n) (Answers n)) :
    ∀ (d : ℕ) (h : History (Answers n)) (x : Position n),
      (∀ i : Fin n, x i + (d : ℤ) ≤ (K : ℤ)) →
      (d : ℝ≥0∞) ≤ truncated (firstArrival n K) p d h x
  | 0, _, _, _ => by simp
  | d + 1, h, x, hle => by
    have hnot : (firstArrival n K).terminal x = false := by
      unfold firstArrival
      simp only [decide_eq_false_iff_not, not_exists, not_le]
      intro i; have := hle i; omega
    simp only [truncated, hnot, Bool.false_eq_true, ↓reduceIte]
    have hstep : ∀ (a : Answers n) (b : Bool) (i : Fin n),
        ((firstArrival n K).move x a b) i + (d : ℤ) ≤ (K : ℤ) := by
      intro a b i
      unfold firstArrival; dsimp only
      have := hle i; split_ifs <;> omega
    calc ((d + 1 : ℕ) : ℝ≥0∞) = (∑ a, p.weight h x a) * ((d + 1 : ℕ) : ℝ≥0∞) := by
          rw [p.normalized, one_mul]
      _ = ∑ a, p.weight h x a * fair (d : ℝ≥0∞) (d : ℝ≥0∞) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          congr 1
          unfold fair
          have h2d : (d : ℝ≥0∞) + (d : ℝ≥0∞) = 2 * (d : ℝ≥0∞) := by ring
          rw [h2d, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
          push_cast; ring
      _ ≤ ∑ a, p.weight h x a *
            fair (truncated (firstArrival n K) p d ((a, true) :: h) ((firstArrival n K).move x a true))
                 (truncated (firstArrival n K) p d ((a, false) :: h) ((firstArrival n K).move x a false)) := by
          refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
            (fair_mono (dist_le_truncated_of_all_lt K p d _ _ (hstep a true))
                       (dist_le_truncated_of_all_lt K p d _ _ (hstep a false))) zero_le)

private lemma clause1_proof :
    ∀ n K : ℕ, 2 ≤ n → 0 < K →
      ∃ f : Position n → Answers n,
        (∀ x, expected (firstArrival n K) (stationary f) x = optimum K x) ∧
        (∀ x u, predictionCost K x (f x) ≤ predictionCost K x u) ∧
        (K : ℝ≥0∞) ≤ optimum K (fun _ : Fin n => 0) ∧
        optimum K (fun _ : Fin n => 0) ≤ (K : ℝ≥0∞) ^ 2 ∧
        ∀ (i j : Fin n), i ≠ j → ∀ (x : Position n) (ε : ℝ), 0 < ε → ∃ d : ℕ,
          let g := firstArrival n K
          let lo := decode d (numerator g (fun _ => 0) d x)
          let hi := decode d (numerator g (fallbackNat K i j) d x)
          lo ≤ (optimum K x).toReal ∧ (optimum K x).toReal ≤ hi ∧ hi - lo < ε := by
  intro n K hn hK
  obtain ⟨f, hf_eq, hf_min⟩ := exists_opt_stationary (firstArrival n K)
  refine ⟨f, fun x => by rw [hf_eq x, optimum_eq_valStar K x],
    fun x u => by unfold predictionCost; simp only [optimum_eq_valStar]; exact hf_min x u,
    ?_, ?_, ?_⟩
  · -- K ≤ optimum K 0
    refine le_iInf (fun p => ?_)
    exact le_trans (dist_le_truncated_of_all_lt K p K [] (fun _ => 0) (fun _ => by omega))
      (le_iSup (fun d => truncated (firstArrival n K) p d [] (fun _ => 0)) K)
  · -- optimum K 0 ≤ K^2
    let i0 : Fin n := ⟨0, by omega⟩
    let j0 : Fin n := ⟨1, by omega⟩
    have hij : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; simp [i0, j0] at this
    let fopp : Position n → Answers n := fun _ r => decide (r = i0)
    have hsup := expected_stationary_le_of_super_inv (firstArrival n K) fopp (fun _ => True)
      (fun _ _ _ _ => trivial) (fun y => (fallbackNat K i0 j0 y : ℝ≥0∞))
      (fun y _ ht => fallbackNat_eq_fair_opposite K hij y ht) (fun _ => 0) trivial
    have hfb0 : (fallbackNat K i0 j0 (fun _ => 0) : ℝ≥0∞) = (K : ℝ≥0∞) ^ 2 := by
      have hnt : (firstArrival n K).terminal (fun _ => 0) = false := by
        unfold firstArrival; simp only [decide_eq_false_iff_not, not_exists, not_le]
        intro _; exact_mod_cast hK
      simp only [fallbackNat, hnt, Bool.false_eq_true, ↓reduceIte, sub_zero, Int.toNat_natCast]
      push_cast; rw [sq]
    exact le_trans (iInf_le _ (stationary fopp)) (hfb0 ▸ hsup)
  · intro i j hij x ε hε
    let g := firstArrival n K
    have hfb : ∀ y, optimum K y ≤ (fallbackNat K i j y : ℝ≥0∞) := fun y =>
      (iInf_le _ (stationary fun _ r => decide (r = i))).trans
        (expected_stationary_le_of_super_inv g _ (fun _ => True) (fun _ _ _ _ => trivial) _
          (fun z _ ht => fallbackNat_eq_fair_opposite K hij z ht) y trivial)
    have hopt := optimum_eq_valStar K x
    have hfin : optimum K x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (hfb x)
    have hhi : ∀ d y, optimum K y ≤ bellmanIter g (fun z => (fallbackNat K i j z : ℝ≥0∞)) d y := by
      intro d
      induction d with
      | zero => exact hfb
      | succ d ih =>
        intro y
        rw [optimum_eq_valStar K y, valStar_bellman]
        exact bellman_mono g (fun z => by rw [← optimum_eq_valStar]; exact ih z) y
    have hlo : ∀ d, bellmanIter g (fun _ => 0) d x ≤ optimum K x := fun d =>
      hopt ▸ le_iSup (fun m => bellmanIter g (fun _ => 0) m x) d
    have hT := ENNReal.Tendsto.sub (tendsto_const_nhds.add (tail_sum_tendsto K (stationary f) x
      (by rwa [hf_eq, ← optimum_eq_valStar]) _ fun y _ => fallbackNat_le_sumSq K i j y))
      (show Tendsto (fun d => bellmanIter g (fun _ => 0) d x) atTop (𝓝 (optimum K x)) by
        rw [hopt]; exact tendsto_atTop_iSup (bellmanIter_zero_monotone g x)) (Or.inl (by simpa using hfin))
    rw [add_zero, tsub_self] at hT
    obtain ⟨d, hd⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    have htop : bellmanIter g (fun z => (fallbackNat K i j z : ℝ≥0∞)) d x ≠ ⊤ := by
      rw [← numerator_eq_bellmanIter]
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
    refine ⟨d, ?_, ?_, ?_⟩ <;> simp only [decode_eq_toReal_bellmanIter, Nat.cast_zero]
    · exact ENNReal.toReal_mono hfin (hlo d)
    · exact ENNReal.toReal_mono htop (hhi d x)
    · rw [← ENNReal.toReal_sub_of_le ((hlo d).trans (hhi d x)) htop]
      refine ENNReal.toReal_lt_of_lt_ofReal (lt_of_le_of_lt (tsub_le_tsub_right ?_ _) hd)
      rw [hopt, ← hf_eq x]
      exact (bellmanIter_le_tail g (stationary f) _ (fun y ht => by simp [fallbackNat, g, ht]) d [] x).trans
        (add_le_add (le_iSup (fun m => truncated g (stationary f) m [] x) d) le_rfl)

/-! ### Section 4: Clause 2 (`n = 2`, exact value `K^2`) -/

private lemma fallbackNat2_subsolution (K : ℕ) (x : Position 2) (u : Answers 2)
    (ht : (firstArrival 2 K).terminal x = false) :
    (fallbackNat K 0 1 x : ℝ≥0∞) ≤
      fair (fallbackNat K 0 1 ((firstArrival 2 K).move x u true) : ℝ≥0∞)
           (fallbackNat K 0 1 ((firstArrival 2 K).move x u false) : ℝ≥0∞) := by
  have hlt : ∀ r : Fin 2, x r < (K : ℤ) := by
    unfold firstArrival at ht
    simp only [decide_eq_false_iff_not, not_exists, not_le] at ht
    exact ht
  have h0_pos : 0 < (K : ℤ) - x 0 := by linarith [hlt 0]
  have h1_pos : 0 < (K : ℤ) - x 1 := by linarith [hlt 1]
  set a : ℕ := ((K : ℤ) - x 0).toNat
  set b : ℕ := ((K : ℤ) - x 1).toNat
  have ha : (a : ℤ) = (K : ℤ) - x 0 := Int.toNat_of_nonneg h0_pos.le
  have hb : (b : ℤ) = (K : ℤ) - x 1 := Int.toNat_of_nonneg h1_pos.le
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hfb_eval : ∀ y : Position 2,
      (∀ r, y r ≤ (K : ℤ)) →
      fallbackNat K 0 1 y = ((K : ℤ) - y 0).toNat * ((K : ℤ) - y 1).toNat := by
    intro y hy
    unfold fallbackNat
    split_ifs with hty
    · unfold firstArrival at hty
      simp only [decide_eq_true_eq] at hty
      obtain ⟨r, hr⟩ := hty
      fin_cases r
      · change (K : ℤ) ≤ y 0 at hr
        have h0 : ((K : ℤ) - y 0).toNat = 0 := by omega
        simp [h0]
      · change (K : ℤ) ≤ y 1 at hr
        have h1 : ((K : ℤ) - y 1).toNat = 0 := by omega
        simp [h1]
    · rfl
  have hle_move : ∀ bit : Bool, ∀ r : Fin 2, ((firstArrival 2 K).move x u bit) r ≤ (K : ℤ) := by
    intro bit r; unfold firstArrival; dsimp only; have := hlt r; split_ifs <;> omega
  have hfbx : fallbackNat K 0 1 x = a * b := by simp [fallbackNat, ht, a, b]
  have hfbT := hfb_eval _ (hle_move true)
  have hfbF := hfb_eval _ (hle_move false)
  have hnat_ineq : 2 * (a * b) ≤
      2 + fallbackNat K 0 1 ((firstArrival 2 K).move x u true) +
          fallbackNat K 0 1 ((firstArrival 2 K).move x u false) := by
    rw [hfbT, hfbF]
    unfold firstArrival; dsimp only
    cases h0 : u 0 <;> cases h1 : u 1 <;> simp only [h0, h1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · have e1 : ((K : ℤ) - (x 0 - 1)).toNat = a + 1 := by omega
      have e2 : ((K : ℤ) - (x 1 - 1)).toNat = b + 1 := by omega
      have e3 : ((K : ℤ) - (x 0 + 1)).toNat = a - 1 := by omega
      have e4 : ((K : ℤ) - (x 1 + 1)).toNat = b - 1 := by omega
      rw [e1, e2, e3, e4]; zify [ha1, hb1]; nlinarith
    · have e1 : ((K : ℤ) - (x 0 - 1)).toNat = a + 1 := by omega
      have e2 : ((K : ℤ) - (x 1 + 1)).toNat = b - 1 := by omega
      have e3 : ((K : ℤ) - (x 0 + 1)).toNat = a - 1 := by omega
      have e4 : ((K : ℤ) - (x 1 - 1)).toNat = b + 1 := by omega
      rw [e1, e2, e3, e4]; zify [ha1, hb1]; nlinarith
    · have e1 : ((K : ℤ) - (x 0 + 1)).toNat = a - 1 := by omega
      have e2 : ((K : ℤ) - (x 1 - 1)).toNat = b + 1 := by omega
      have e3 : ((K : ℤ) - (x 0 - 1)).toNat = a + 1 := by omega
      have e4 : ((K : ℤ) - (x 1 + 1)).toNat = b - 1 := by omega
      rw [e1, e2, e3, e4]; zify [ha1, hb1]; nlinarith
    · have e1 : ((K : ℤ) - (x 0 + 1)).toNat = a - 1 := by omega
      have e2 : ((K : ℤ) - (x 1 + 1)).toNat = b - 1 := by omega
      have e3 : ((K : ℤ) - (x 0 - 1)).toNat = a + 1 := by omega
      have e4 : ((K : ℤ) - (x 1 - 1)).toNat = b + 1 := by omega
      rw [e1, e2, e3, e4]; zify [ha1, hb1]; nlinarith
  rw [hfbx]
  have hcast : 2 * ((a * b : ℕ) : ℝ≥0∞) ≤
      2 + (fallbackNat K 0 1 ((firstArrival 2 K).move x u true) : ℝ≥0∞) +
          (fallbackNat K 0 1 ((firstArrival 2 K).move x u false) : ℝ≥0∞) := by exact_mod_cast hnat_ineq
  have h2inv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  unfold fair
  calc ((a * b : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * (2 * ((a * b : ℕ) : ℝ≥0∞)) := by
        rw [← mul_assoc, h2inv, one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 + (fallbackNat K 0 1 ((firstArrival 2 K).move x u true) : ℝ≥0∞) +
          (fallbackNat K 0 1 ((firstArrival 2 K).move x u false) : ℝ≥0∞)) :=
        mul_le_mul_of_nonneg_left hcast zero_le
    _ = 1 + (2 : ℝ≥0∞)⁻¹ * ((fallbackNat K 0 1 ((firstArrival 2 K).move x u true) : ℝ≥0∞) +
          (fallbackNat K 0 1 ((firstArrival 2 K).move x u false) : ℝ≥0∞)) := by
        rw [add_assoc, mul_add, h2inv]

private lemma clause2_proof :
    ∀ K : ℕ,
      let f : Position 2 → Answers 2 := fun _ i => decide (i = 0)
      expected (firstArrival 2 K) (stationary f) (fun _ => 0) = optimum K (fun _ : Fin 2 => 0) ∧
      optimum K (fun _ : Fin 2 => 0) = (K : ℝ≥0∞) ^ 2 := by
  intro K
  dsimp only
  let f : Position 2 → Answers 2 := fun _ i => decide (i = 0)
  by_cases hK : K = 0
  · subst hK
    have ht : (firstArrival 2 0).terminal (fun _ => 0) = true := by
      unfold firstArrival; simp
    have hexp0 : ∀ p : Strategy (Position 2) (Answers 2),
        expected (firstArrival 2 0) p (fun _ => 0) = 0 := by
      intro p
      unfold expected
      refine le_antisymm (iSup_le fun d => ?_) zero_le
      cases d with
      | zero => exact le_rfl
      | succ d => simp [truncated, ht]
    have hopt0 : optimum 0 (fun _ : Fin 2 => 0) = 0 := by
      unfold optimum
      haveI : Nonempty (Strategy (Position 2) (Answers 2)) := ⟨stationary f⟩
      simp [hexp0]
    simp [hexp0, hopt0]
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    have hfb0 : (fallbackNat K (0 : Fin 2) (1 : Fin 2) (fun _ => 0) : ℝ≥0∞) = (K : ℝ≥0∞) ^ 2 := by
      have hnt : (firstArrival 2 K).terminal (fun _ => 0) = false := by
        unfold firstArrival; simp only [decide_eq_false_iff_not, not_exists, not_le]
        intro _; exact_mod_cast hKpos
      simp only [fallbackNat, hnt, Bool.false_eq_true, ↓reduceIte, sub_zero, Int.toNat_natCast]
      push_cast; rw [sq]
    have hupper : expected (firstArrival 2 K) (stationary f) (fun _ => 0) ≤ (K : ℝ≥0∞) ^ 2 := by
      rw [← hfb0]
      exact expected_stationary_le_of_super_inv (firstArrival 2 K) f (fun _ => True)
        (fun _ _ _ _ => trivial) (fun y => (fallbackNat K 0 1 y : ℝ≥0∞))
        (fun y _ ht => fallbackNat_eq_fair_opposite K (by decide : (0 : Fin 2) ≠ 1) y ht)
        (fun _ => 0) trivial
    have hlower : (K : ℝ≥0∞) ^ 2 ≤ optimum K (fun _ : Fin 2 => 0) :=
      hfb0 ▸ le_optimum (fun _ => True) (fun _ _ _ _ => trivial) (fun y => (fallbackNat K 0 1 y : ℝ≥0∞))
        (fun y _ ht => by simp [fallbackNat, ht]) (fun y u _ ht => fallbackNat2_subsolution K y u ht)
        (fun y _ => fallbackNat_le_sumSq K 0 1 y) _ trivial
    have hopt_le_f : optimum K (fun _ : Fin 2 => 0) ≤ expected (firstArrival 2 K) (stationary f) (fun _ => 0) :=
      iInf_le _ (stationary f)
    have heq1 : optimum K (fun _ : Fin 2 => 0) = (K : ℝ≥0∞) ^ 2 :=
      le_antisymm (le_trans hopt_le_f hupper) hlower
    have heq2 : expected (firstArrival 2 K) (stationary f) (fun _ => 0) = (K : ℝ≥0∞) ^ 2 :=
      le_antisymm hupper (heq1 ▸ hopt_le_f)
    exact ⟨heq2.trans heq1.symm, heq1⟩

/-! ### Section 5: Clause 3 (`n = 3`, exact value `(9 K^2 + 4) / 15` for `K ≥ 2`) -/

private noncomputable def c3 (m r : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else ((6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ))) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ r

private lemma c3_nonneg (m r : ℕ) : 0 ≤ c3 m r := by
  unfold c3
  split_ifs with hm
  · exact le_rfl
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have h1 : 0 ≤ 6 * (m : ℝ) ^ 2 - 4 := by nlinarith
    have h2 : 0 ≤ ((m : ℝ) - 1) / ((m : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
    positivity

private lemma c3_le_m (m r : ℕ) (hm : 1 ≤ m) : c3 m r ≤ m := by
  unfold c3
  split_ifs with h1
  · positivity
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hq_le1 : (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ r ≤ 1 :=
      pow_le_one₀ (div_nonneg (by linarith) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith))
    have hg_le : (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) ≤ m := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hg_nn : 0 ≤ (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) :=
      div_nonneg (by nlinarith) (by linarith)
    nlinarith

private lemma c3_succ_r {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    ((m : ℝ) + 1) * c3 m (r + 1) = ((m : ℝ) - 1) * c3 m r := by
  have hm1 : ¬ m ≤ 1 := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hmp1 : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [c3, hm1, ↓reduceIte, pow_succ]
  field_simp [hmp1]

private lemma c3_recurrence_zero {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) + 1) * c3 m 0 = ((m : ℝ) - 1) * c3 (m - 1) 1 + 2 * ((m : ℝ) - 1) := by
  have hm1 : ¬ m ≤ 1 := by omega
  by_cases hm2 : m = 2
  · subst hm2; simp [c3]; norm_num
  · have hm3 : 3 ≤ m := by omega
    have hm_sub : ¬ (m - 1) ≤ 1 := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    simp only [c3, hm1, hm_sub, ↓reduceIte, pow_zero, mul_one, pow_one, hcast]
    have h0 : (m : ℝ) ≠ 0 := by positivity
    have h1 : (m : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      linarith
    field_simp [h0, h1]
    try ring

/-- Weighted Jensen inequality for `x ↦ x^r` on `[0, ∞)`. -/
private lemma pow_weighted_avg_le {w₁ w₂ a b : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    (w₁ * a + w₂ * b) ^ r ≤ w₁ * a ^ r + w₂ * b ^ r := by
  have hconv := convexOn_pow (𝕜 := ℝ) r
  have := hconv.2 ha hb hw₁ hw₂ hw
  simpa [smul_eq_mul] using this

private lemma q_weighted_avg {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) + 2) / (2 * (m : ℝ) + 2) * ((m : ℝ) / ((m : ℝ) + 2)) +
    (m : ℝ) / (2 * (m : ℝ) + 2) * (((m : ℝ) - 2) / (m : ℝ)) =
      ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 2 ≠ 0),
    (by positivity : 2 * (m : ℝ) + 2 ≠ 0), (by positivity : (m : ℝ) + 1 ≠ 0)]
  ring

private lemma q_pow_weighted_le {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ r ≤
      ((m : ℝ) + 2) / (2 * (m : ℝ) + 2) * ((m : ℝ) / ((m : ℝ) + 2)) ^ r +
      (m : ℝ) / (2 * (m : ℝ) + 2) * (((m : ℝ) - 2) / (m : ℝ)) ^ r := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [← q_weighted_avg hm]
  exact pow_weighted_avg_le
    (div_nonneg (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith))
    (by field_simp [(by linarith : 2 * (m : ℝ) + 2 ≠ 0)]; ring)
    (div_nonneg (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith)) r

private lemma action2_d0_eq_1 {m : ℕ} (hm : 2 ≤ m) {r : ℕ} (hr : 1 ≤ r) :
    c3 (m + 1) (r - 1) - c3 m r ≤ 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hdec : ∀ k : ℕ, c3 (m + 1) (k + 1) - c3 m (k + 2) ≤ c3 (m + 1) k - c3 m (k + 1) := by
    intro k
    have hm1 : ¬ m ≤ 1 := by omega
    have hmp1 : ¬ m + 1 ≤ 1 := by omega
    simp only [c3, hm1, hmp1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    set q1 : ℝ := (m : ℝ) / ((m : ℝ) + 2)
    set q0 : ℝ := ((m : ℝ) - 1) / ((m : ℝ) + 1)
    have hq_le : q0 ≤ q1 := by
      simp only [q0, q1]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hq0_nn : 0 ≤ q0 := div_nonneg (by linarith) (by linarith)
    have hq_pow : q0 ^ k ≤ q1 ^ k := pow_le_pow_left₀ hq0_nn hq_le k
    have h1_sub : 1 - q1 = 2 / ((m : ℝ) + 2) := by
      simp only [q1]; field_simp [(by linarith : (m : ℝ) + 2 ≠ 0)]; ring
    have h0_sub : 1 - q0 = 2 / ((m : ℝ) + 1) := by
      simp only [q0]; field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; ring
    have hbase : (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) * q0 * (1 - q0) ≤
        (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) * (1 - q1) := by
      rw [h1_sub, h0_sub]
      simp only [q0]
      rw [show (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) * (2 / ((m : ℝ) + 1)) =
            (2 * (6 * (m : ℝ) ^ 2 - 4) * ((m : ℝ) - 1)) / (15 * (m : ℝ) * ((m : ℝ) + 1) ^ 2) by
            field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 1 ≠ 0)],
          show (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) * (2 / ((m : ℝ) + 2)) =
            (2 * (6 * ((m : ℝ) + 1) ^ 2 - 4)) / (15 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) by
            field_simp [(by linarith : (m : ℝ) + 1 ≠ 0), (by linarith : (m : ℝ) + 2 ≠ 0)]]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    have hq0_pow_nn : 0 ≤ q0 ^ k := pow_nonneg hq0_nn k
    have hg1_nn : 0 ≤ (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) * (1 - q1) := by
      rw [h1_sub]
      exact mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (div_nonneg (by norm_num) (by linarith))
    have hmul : (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) * q0 * (1 - q0) * q0 ^ k ≤
        (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) * (1 - q1) * q1 ^ k :=
      mul_le_mul hbase hq_pow hq0_pow_nn hg1_nn
    have hsimp1 : ((m : ℝ) + 1 - 1) / ((m : ℝ) + 1 + 1) = q1 := by simp only [q1]; ring
    rw [hsimp1]
    have hdiff : ((6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) * q1 ^ k -
        (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) * q0 ^ (k + 1)) -
        ((6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) * q1 ^ (k + 1) -
        (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) * q0 ^ (k + 2)) =
        (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) * (1 - q1) * q1 ^ k -
        (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) * q0 * (1 - q0) * q0 ^ k := by
      simp only [pow_succ]; ring
    linarith
  have hle_base : c3 (m + 1) (r - 1) - c3 m r ≤ c3 (m + 1) 0 - c3 m 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    clear hr
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact le_trans (hdec k) ih
  have hbase2 : c3 (m + 1) 0 - c3 m 1 ≤ 2 := by
    have hm1 : ¬ m ≤ 1 := by omega
    have hmp1 : ¬ m + 1 ≤ 1 := by omega
    simp only [c3, hm1, hmp1, ↓reduceIte, pow_zero, mul_one, pow_one, Nat.cast_add, Nat.cast_one]
    have hnum : (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) -
        (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) ≤ 2 := by
      have hden_pos : 0 < 15 * (m : ℝ) * ((m : ℝ) + 1) := by positivity
      rw [show (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) -
            (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) =
            ((m : ℝ) * (6 * ((m : ℝ) + 1) ^ 2 - 4) - (6 * (m : ℝ) ^ 2 - 4) * ((m : ℝ) - 1)) /
              (15 * (m : ℝ) * ((m : ℝ) + 1)) by
            field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 1 ≠ 0)]; try ring]
      rw [div_le_iff₀ hden_pos]
      nlinarith
    exact hnum
  exact le_trans hle_base hbase2

private lemma action2_d0_eq_m {m : ℕ} (hm : 2 ≤ m) {r : ℕ} (hr : 1 ≤ r) :
    ((m : ℝ) + 1) * c3 (m + 1) (r - 1) + ((m : ℝ) - 1) * c3 (m - 1) (r + 1) -
      2 * (m : ℝ) * c3 m r ≤ 4 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set q1 : ℝ := (m : ℝ) / ((m : ℝ) + 2)
  set q0 : ℝ := ((m : ℝ) - 1) / ((m : ℝ) + 1)
  set qm : ℝ := ((m : ℝ) - 2) / (m : ℝ)
  set A : ℝ := (6 * ((m : ℝ) + 1) ^ 2 - 4) / 15
  set B : ℝ := if m = 2 then 0 else (6 * ((m : ℝ) - 1) ^ 2 - 4) / 15
  set C : ℝ := 2 * (6 * (m : ℝ) ^ 2 - 4) / 15
  have hF_eq : ∀ k : ℕ, 1 ≤ k →
      ((m : ℝ) + 1) * c3 (m + 1) (k - 1) + ((m : ℝ) - 1) * c3 (m - 1) (k + 1) -
        2 * (m : ℝ) * c3 m k = A * q1 ^ (k - 1) + B * qm ^ (k + 1) - C * q0 ^ k := by
    intro k hk
    have hm1 : ¬ m ≤ 1 := by omega
    have hmp1 : ¬ m + 1 ≤ 1 := by omega
    have h1 : ((m : ℝ) + 1) * c3 (m + 1) (k - 1) = A * q1 ^ (k - 1) := by
      simp only [c3, hmp1, ↓reduceIte, Nat.cast_add, Nat.cast_one, A, q1]
      rw [show ((m : ℝ) + 1 - 1) / ((m : ℝ) + 1 + 1) = (m : ℝ) / ((m : ℝ) + 2) by ring]
      field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]
    have h2 : 2 * (m : ℝ) * c3 m k = C * q0 ^ k := by
      simp only [c3, hm1, ↓reduceIte, C, q0]
      field_simp [(by linarith : (m : ℝ) ≠ 0)]
    have h3 : ((m : ℝ) - 1) * c3 (m - 1) (k + 1) = B * qm ^ (k + 1) := by
      by_cases hm2' : m = 2
      · subst hm2'; simp [c3, B]
      · have hmsub : ¬ m - 1 ≤ 1 := by omega
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
        simp only [c3, hmsub, hm2', ↓reduceIte, B, qm, hcast]
        rw [show ((m : ℝ) - 1 - 1) / ((m : ℝ) - 1 + 1) = ((m : ℝ) - 2) / (m : ℝ) by ring]
        field_simp [(by linarith : (m : ℝ) - 1 ≠ 0)]
    rw [h1, h2, h3]
  have hdec : ∀ k : ℕ, 1 ≤ k →
      A * q1 ^ k + B * qm ^ (k + 2) - C * q0 ^ (k + 1) ≤
      A * q1 ^ (k - 1) + B * qm ^ (k + 1) - C * q0 ^ k := by
    intro k hk
    set α : ℝ := A * (1 - q1) / q1
    set β : ℝ := B * (1 - qm) * qm
    set γ : ℝ := C * (1 - q0)
    set w1 : ℝ := ((m : ℝ) + 2) / (2 * (m : ℝ) + 2)
    set w2 : ℝ := (m : ℝ) / (2 * (m : ℝ) + 2)
    have hq1_pos : 0 < q1 := div_pos (by linarith) (by linarith)
    have hqm_nn : 0 ≤ qm := div_nonneg (by linarith) (by linarith)
    have hqm_le_q1 : qm ≤ q1 := by
      simp only [qm, q1]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hpow_le : qm ^ k ≤ q1 ^ k := pow_le_pow_left₀ hqm_nn hqm_le_q1 k
    have hpow_nn : 0 ≤ qm ^ k := pow_nonneg hqm_nn k
    have hdiff_id : (A * q1 ^ (k - 1) + B * qm ^ (k + 1) - C * q0 ^ k) -
        (A * q1 ^ k + B * qm ^ (k + 2) - C * q0 ^ (k + 1)) =
        α * q1 ^ k + β * qm ^ k - γ * q0 ^ k := by
      have hk1 : q1 ^ k = q1 ^ (k - 1) * q1 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      simp only [α, β, γ]
      rw [show qm ^ (k + 2) = qm ^ k * qm * qm by rw [pow_succ, pow_succ],
          show qm ^ (k + 1) = qm ^ k * qm by rw [pow_succ],
          show q0 ^ (k + 1) = q0 ^ k * q0 by rw [pow_succ]]
      rw [hk1]
      field_simp [hq1_pos.ne']; ring
    have hα_ge : γ * w1 ≤ α := by
      simp only [α, γ, w1, A, C, q1, q0]
      have h1 : 1 - (m : ℝ) / ((m : ℝ) + 2) = 2 / ((m : ℝ) + 2) := by
        field_simp [(by linarith : (m : ℝ) + 2 ≠ 0)]; ring
      have h2 : 1 - ((m : ℝ) - 1) / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by
        field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; ring
      rw [h1, h2]
      rw [show 2 * (6 * (m : ℝ) ^ 2 - 4) / 15 * (2 / ((m : ℝ) + 1)) * (((m : ℝ) + 2) / (2 * (m : ℝ) + 2)) =
            (2 * (6 * (m : ℝ) ^ 2 - 4) * ((m : ℝ) + 2)) / (15 * ((m : ℝ) + 1) ^ 2) by
            field_simp [(by linarith : (m : ℝ) + 1 ≠ 0), (by linarith : 2 * (m : ℝ) + 2 ≠ 0)]; try ring,
          show (6 * ((m : ℝ) + 1) ^ 2 - 4) / 15 * (2 / ((m : ℝ) + 2)) / ((m : ℝ) / ((m : ℝ) + 2)) =
            (2 * (6 * ((m : ℝ) + 1) ^ 2 - 4)) / (15 * (m : ℝ)) by
            field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 2 ≠ 0)]; try ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    have hsum_ge : γ ≤ α + β := by
      by_cases hm2' : m = 2
      · subst hm2'; simp [α, β, γ, A, B, C, q1, q0, qm]; norm_num
      · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
        simp only [α, β, γ, A, B, C, hm2', ↓reduceIte, q1, q0, qm]
        have h1 : 1 - (m : ℝ) / ((m : ℝ) + 2) = 2 / ((m : ℝ) + 2) := by
          field_simp [(by linarith : (m : ℝ) + 2 ≠ 0)]; ring
        have h2 : 1 - ((m : ℝ) - 1) / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by
          field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; ring
        have h3 : 1 - ((m : ℝ) - 2) / (m : ℝ) = 2 / (m : ℝ) := by
          field_simp [(by linarith : (m : ℝ) ≠ 0)]; ring
        rw [h1, h2, h3]
        rw [show 2 * (6 * (m : ℝ) ^ 2 - 4) / 15 * (2 / ((m : ℝ) + 1)) =
              (4 * (6 * (m : ℝ) ^ 2 - 4)) / (15 * ((m : ℝ) + 1)) by
              field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; try ring,
            show (6 * ((m : ℝ) + 1) ^ 2 - 4) / 15 * (2 / ((m : ℝ) + 2)) / ((m : ℝ) / ((m : ℝ) + 2)) +
              (6 * ((m : ℝ) - 1) ^ 2 - 4) / 15 * (2 / (m : ℝ)) * (((m : ℝ) - 2) / (m : ℝ)) =
              (2 * (m : ℝ) * (6 * ((m : ℝ) + 1) ^ 2 - 4) + 2 * (6 * ((m : ℝ) - 1) ^ 2 - 4) * ((m : ℝ) - 2)) /
                (15 * (m : ℝ) ^ 2) by
              field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 2 ≠ 0)]; try ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((m : ℝ) - 3)]
    have hγ_nn : 0 ≤ γ := by
      simp only [γ, C, q0]
      have h1 : 0 ≤ 1 - ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have h2 : 0 ≤ 2 * (6 * (m : ℝ) ^ 2 - 4) / 15 := by nlinarith
      exact mul_nonneg h2 h1
    have hjensen := q_pow_weighted_le hm k
    have hdecomp : α * q1 ^ k + β * qm ^ k - γ * q0 ^ k =
        (α - γ * w1) * (q1 ^ k - qm ^ k) + (α + β - γ) * qm ^ k +
        γ * (w1 * q1 ^ k + w2 * qm ^ k - q0 ^ k) := by
      have hw : w1 + w2 = 1 := by
        simp only [w1, w2]; field_simp [(by linarith : 2 * (m : ℝ) + 2 ≠ 0)]; ring
      linear_combination -(γ * qm ^ k) * hw
    have hnonneg : 0 ≤ α * q1 ^ k + β * qm ^ k - γ * q0 ^ k := by
      rw [hdecomp]
      have t1 : 0 ≤ (α - γ * w1) * (q1 ^ k - qm ^ k) :=
        mul_nonneg (by linarith) (by linarith)
      have t2 : 0 ≤ (α + β - γ) * qm ^ k := mul_nonneg (by linarith) hpow_nn
      have t3 : 0 ≤ γ * (w1 * q1 ^ k + w2 * qm ^ k - q0 ^ k) :=
        mul_nonneg hγ_nn (by linarith)
      linarith
    linarith
  have hle_base : A * q1 ^ (r - 1) + B * qm ^ (r + 1) - C * q0 ^ r ≤
      A * q1 ^ 0 + B * qm ^ 2 - C * q0 ^ 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    clear hr
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hstep := hdec (k + 1) hk1
      simp only [Nat.add_sub_cancel] at hstep ih ⊢
      exact le_trans (by simpa [Nat.add_assoc] using hstep) ih
  have hbase4 : A * q1 ^ 0 + B * qm ^ 2 - C * q0 ^ 1 ≤ 4 := by
    by_cases hm2' : m = 2
    · subst hm2'; simp [A, B, C, q1, q0, qm]; norm_num
    · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
      simp only [A, B, C, hm2', ↓reduceIte, q1, q0, qm, pow_zero, mul_one, pow_one]
      have hden_pos : 0 < 15 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) := by positivity
      rw [show (6 * ((m : ℝ) + 1) ^ 2 - 4) / 15 +
            (6 * ((m : ℝ) - 1) ^ 2 - 4) / 15 * (((m : ℝ) - 2) / (m : ℝ)) ^ 2 -
            2 * (6 * (m : ℝ) ^ 2 - 4) / 15 * (((m : ℝ) - 1) / ((m : ℝ) + 1)) =
            ((6 * ((m : ℝ) + 1) ^ 2 - 4) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) +
             (6 * ((m : ℝ) - 1) ^ 2 - 4) * ((m : ℝ) - 2) ^ 2 * ((m : ℝ) + 1) -
             2 * (6 * (m : ℝ) ^ 2 - 4) * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) /
              (15 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)) by
            field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 1 ≠ 0)]; try ring]
      rw [div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg ((m : ℝ) - 3)]
  rw [hF_eq r hr]
  exact le_trans hle_base hbase4

private lemma action3_d0_eq_1 {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    c3 (m + 1) r - c3 m r ≤ 2 := by
  by_cases hr : r = 0
  · subst hr
    have hm1 : ¬ m ≤ 1 := by omega
    have hmp1 : ¬ m + 1 ≤ 1 := by omega
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [c3, hm1, hmp1, ↓reduceIte, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
    rw [show (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) -
          (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) =
          ((m : ℝ) * (6 * ((m : ℝ) + 1) ^ 2 - 4) - ((m : ℝ) + 1) * (6 * (m : ℝ) ^ 2 - 4)) /
            (15 * (m : ℝ) * ((m : ℝ) + 1)) by
          field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 1 ≠ 0)]; try ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
    have hle_c : c3 (m + 1) r ≤ c3 (m + 1) (r - 1) := by
      have hmp1 : ¬ m + 1 ≤ 1 := by omega
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      simp only [c3, hmp1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hg_nn : 0 ≤ (6 * ((m : ℝ) + 1) ^ 2 - 4) / (15 * ((m : ℝ) + 1)) :=
        div_nonneg (by nlinarith) (by positivity)
      have hq_le1 : ((m : ℝ) + 1 - 1) / ((m : ℝ) + 1 + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hq_nn : 0 ≤ ((m : ℝ) + 1 - 1) / ((m : ℝ) + 1 + 1) := div_nonneg (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_nn hq_le1 (Nat.sub_le r 1)) hg_nn
    linarith [action2_d0_eq_1 hm hr1]

private lemma action3_d0_eq_m {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    ((m : ℝ) + 1) * c3 (m + 1) r + ((m : ℝ) - 1) * c3 (m - 1) r -
      2 * (m : ℝ) * c3 m r ≤ 4 := by
  by_cases hm2' : m = 2
  · subst hm2'
    have h1 : (3 : ℝ) * c3 3 r ≤ (3 : ℝ) * c3 3 0 := by
      simp only [c3, show ¬ (3 : ℕ) ≤ 1 by decide, ↓reduceIte, pow_zero, mul_one]
      have hpow : (((3 : ℝ) - 1) / ((3 : ℝ) + 1)) ^ r ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hg_nn : 0 ≤ (6 * (3 : ℝ) ^ 2 - 4) / (15 * (3 : ℝ)) := by norm_num
      nlinarith
    have h2 : c3 1 r = 0 := by simp [c3]
    have h3 : 0 ≤ c3 2 r := c3_nonneg 2 r
    have h4 : (3 : ℝ) * c3 3 0 ≤ 4 := by simp [c3]; norm_num
    norm_num at h1 h2 h4 ⊢
    linarith
  · have hm3 : 3 ≤ m := by omega
    have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    set q1 : ℝ := (m : ℝ) / ((m : ℝ) + 2)
    set q0 : ℝ := ((m : ℝ) - 1) / ((m : ℝ) + 1)
    set qm : ℝ := ((m : ℝ) - 2) / (m : ℝ)
    set A : ℝ := (6 * ((m : ℝ) + 1) ^ 2 - 4) / 15
    set B : ℝ := (6 * ((m : ℝ) - 1) ^ 2 - 4) / 15
    set C : ℝ := 2 * (6 * (m : ℝ) ^ 2 - 4) / 15
    have hH_eq : ∀ k : ℕ,
        ((m : ℝ) + 1) * c3 (m + 1) k + ((m : ℝ) - 1) * c3 (m - 1) k -
          2 * (m : ℝ) * c3 m k = A * q1 ^ k + B * qm ^ k - C * q0 ^ k := by
      intro k
      have hm1 : ¬ m ≤ 1 := by omega
      have hmp1 : ¬ m + 1 ≤ 1 := by omega
      have hmsub : ¬ m - 1 ≤ 1 := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      have h1 : ((m : ℝ) + 1) * c3 (m + 1) k = A * q1 ^ k := by
        simp only [c3, hmp1, ↓reduceIte, Nat.cast_add, Nat.cast_one, A, q1]
        rw [show ((m : ℝ) + 1 - 1) / ((m : ℝ) + 1 + 1) = (m : ℝ) / ((m : ℝ) + 2) by ring]
        field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]
      have h2 : 2 * (m : ℝ) * c3 m k = C * q0 ^ k := by
        simp only [c3, hm1, ↓reduceIte, C, q0]
        field_simp [(by linarith : (m : ℝ) ≠ 0)]
      have h3 : ((m : ℝ) - 1) * c3 (m - 1) k = B * qm ^ k := by
        simp only [c3, hmsub, ↓reduceIte, B, qm, hcast]
        rw [show ((m : ℝ) - 1 - 1) / ((m : ℝ) - 1 + 1) = ((m : ℝ) - 2) / (m : ℝ) by ring]
        field_simp [(by linarith : (m : ℝ) - 1 ≠ 0)]
      rw [h1, h2, h3]
    have hdec : ∀ k : ℕ,
        A * q1 ^ (k + 1) + B * qm ^ (k + 1) - C * q0 ^ (k + 1) ≤
        A * q1 ^ k + B * qm ^ k - C * q0 ^ k := by
      intro k
      set α : ℝ := A * (1 - q1)
      set β : ℝ := B * (1 - qm)
      set γ : ℝ := C * (1 - q0)
      set w1 : ℝ := ((m : ℝ) + 2) / (2 * (m : ℝ) + 2)
      set w2 : ℝ := (m : ℝ) / (2 * (m : ℝ) + 2)
      have hqm_nn : 0 ≤ qm := div_nonneg (by linarith) (by linarith)
      have hqm_le_q1 : qm ≤ q1 := by
        simp only [qm, q1]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hpow_le : qm ^ k ≤ q1 ^ k := pow_le_pow_left₀ hqm_nn hqm_le_q1 k
      have hpow_nn : 0 ≤ qm ^ k := pow_nonneg hqm_nn k
      have hdiff_id : (A * q1 ^ k + B * qm ^ k - C * q0 ^ k) -
          (A * q1 ^ (k + 1) + B * qm ^ (k + 1) - C * q0 ^ (k + 1)) =
          α * q1 ^ k + β * qm ^ k - γ * q0 ^ k := by
        simp only [α, β, γ, pow_succ]; ring
      have h1 : 1 - q1 = 2 / ((m : ℝ) + 2) := by
        simp only [q1]; field_simp [(by linarith : (m : ℝ) + 2 ≠ 0)]; ring
      have h2 : 1 - q0 = 2 / ((m : ℝ) + 1) := by
        simp only [q0]; field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; ring
      have h3 : 1 - qm = 2 / (m : ℝ) := by
        simp only [qm]; field_simp [(by linarith : (m : ℝ) ≠ 0)]; ring
      have hα_ge : γ * w1 ≤ α := by
        simp only [α, γ, w1, h1, h2, A, C]
        rw [show 2 * (6 * (m : ℝ) ^ 2 - 4) / 15 * (2 / ((m : ℝ) + 1)) * (((m : ℝ) + 2) / (2 * (m : ℝ) + 2)) =
              (2 * (6 * (m : ℝ) ^ 2 - 4) * ((m : ℝ) + 2)) / (15 * ((m : ℝ) + 1) ^ 2) by
              field_simp [(by linarith : (m : ℝ) + 1 ≠ 0), (by linarith : 2 * (m : ℝ) + 2 ≠ 0)]; try ring,
            show (6 * ((m : ℝ) + 1) ^ 2 - 4) / 15 * (2 / ((m : ℝ) + 2)) =
              (2 * (6 * ((m : ℝ) + 1) ^ 2 - 4)) / (15 * ((m : ℝ) + 2)) by
              field_simp [(by linarith : (m : ℝ) + 2 ≠ 0)]; try ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((m : ℝ) - 3)]
      have hsum_ge : γ ≤ α + β := by
        simp only [α, β, γ, h1, h2, h3, A, B, C]
        rw [show 2 * (6 * (m : ℝ) ^ 2 - 4) / 15 * (2 / ((m : ℝ) + 1)) =
              (4 * (6 * (m : ℝ) ^ 2 - 4)) / (15 * ((m : ℝ) + 1)) by
              field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; try ring,
            show (6 * ((m : ℝ) + 1) ^ 2 - 4) / 15 * (2 / ((m : ℝ) + 2)) +
              (6 * ((m : ℝ) - 1) ^ 2 - 4) / 15 * (2 / (m : ℝ)) =
              (2 * (m : ℝ) * (6 * ((m : ℝ) + 1) ^ 2 - 4) + 2 * ((m : ℝ) + 2) * (6 * ((m : ℝ) - 1) ^ 2 - 4)) /
                (15 * (m : ℝ) * ((m : ℝ) + 2)) by
              field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 2 ≠ 0)]; try ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((m : ℝ) - 3)]
      have hγ_nn : 0 ≤ γ := by
        simp only [γ, h2, C]
        exact mul_nonneg (by nlinarith) (by positivity)
      have hjensen := q_pow_weighted_le hm k
      have hdecomp : α * q1 ^ k + β * qm ^ k - γ * q0 ^ k =
          (α - γ * w1) * (q1 ^ k - qm ^ k) + (α + β - γ) * qm ^ k +
          γ * (w1 * q1 ^ k + w2 * qm ^ k - q0 ^ k) := by
        have hw : w1 + w2 = 1 := by
          simp only [w1, w2]; field_simp [(by linarith : 2 * (m : ℝ) + 2 ≠ 0)]; ring
        linear_combination -(γ * qm ^ k) * hw
      have hnonneg : 0 ≤ α * q1 ^ k + β * qm ^ k - γ * q0 ^ k := by
        rw [hdecomp]
        have t1 : 0 ≤ (α - γ * w1) * (q1 ^ k - qm ^ k) := mul_nonneg (by linarith) (by linarith)
        have t2 : 0 ≤ (α + β - γ) * qm ^ k := mul_nonneg (by linarith) hpow_nn
        have t3 : 0 ≤ γ * (w1 * q1 ^ k + w2 * qm ^ k - q0 ^ k) := mul_nonneg hγ_nn (by linarith)
        linarith
      linarith
    have hle0 : A * q1 ^ r + B * qm ^ r - C * q0 ^ r ≤ A * q1 ^ 0 + B * qm ^ 0 - C * q0 ^ 0 := by
      induction r with
      | zero => exact le_rfl
      | succ r ih => exact le_trans (hdec r) ih
    have h0 : A * q1 ^ 0 + B * qm ^ 0 - C * q0 ^ 0 = 4 / 5 := by
      simp only [A, B, C, pow_zero, mul_one]; ring
    rw [hH_eq r]; linarith

private lemma action2_r0_ineq {m : ℕ} (hm : 2 ≤ m) {d0 : ℕ} (hd0_ge : 1 ≤ d0) (hd0_lt : d0 < m) :
    ((d0 : ℝ) + 1) * c3 m 1 + ((d0 : ℝ) - 1) * c3 (m - 1) 1 -
      2 * (d0 : ℝ) * c3 m 0 ≤ 2 - 2 * (d0 : ℝ) := by
  -- Linear in d0 on [1, m-1]: check d0 = 1 and d0 = m - 1!
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 2 * c3 m 1 - 2 * c3 m 0 ≤ 0 := by
    have hle : c3 m 1 ≤ c3 m 0 := by
      have hm1 : ¬ m ≤ 1 := by omega
      simp only [c3, hm1, ↓reduceIte, pow_one, pow_zero, mul_one]
      have hg_nn : 0 ≤ (6 * (m : ℝ) ^ 2 - 4) / (15 * (m : ℝ)) :=
        div_nonneg (by nlinarith) (by positivity)
      have hq_le1 : ((m : ℝ) - 1) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    linarith
  have hm_end : (m : ℝ) * c3 m 1 + ((m : ℝ) - 2) * c3 (m - 1) 1 -
      2 * ((m : ℝ) - 1) * c3 m 0 ≤ 4 - 2 * (m : ℝ) := by
    have hrec1 : ((m : ℝ) + 1) * c3 m 1 = ((m : ℝ) - 1) * c3 m 0 := by
      simpa using c3_succ_r hm 0
    have hrec0 := c3_recurrence_zero hm
    have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hmm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    -- Express c3 m 1 and c3 (m-1) 1 in terms of c3 m 0:
    have hc1 : c3 m 1 = ((m : ℝ) - 1) / ((m : ℝ) + 1) * c3 m 0 := by
      field_simp [hmp1_pos.ne']; linarith
    have hc_prev : c3 (m - 1) 1 = ((m : ℝ) + 1) / ((m : ℝ) - 1) * c3 m 0 - 2 := by
      field_simp [hmm1_pos.ne']; linarith
    rw [hc1, hc_prev]
    have hsimp : (m : ℝ) * (((m : ℝ) - 1) / ((m : ℝ) + 1) * c3 m 0) +
        ((m : ℝ) - 2) * (((m : ℝ) + 1) / ((m : ℝ) - 1) * c3 m 0 - 2) -
        2 * ((m : ℝ) - 1) * c3 m 0 - (4 - 2 * (m : ℝ)) =
        -(4 / (((m : ℝ) + 1) * ((m : ℝ) - 1)) * c3 m 0) := by
      field_simp [hmp1_pos.ne', hmm1_pos.ne']; ring
    have hnonpos : -(4 / (((m : ℝ) + 1) * ((m : ℝ) - 1)) * c3 m 0) ≤ 0 := by
      have hc0 := c3_nonneg m 0
      have hfrac : 0 ≤ 4 / (((m : ℝ) + 1) * ((m : ℝ) - 1)) := by positivity
      linarith [mul_nonneg hfrac hc0]
    linarith
  -- Convex combination of d0 = 1 and d0 = m - 1!
  by_cases hm2' : m = 2
  · have hd01 : d0 = 1 := by omega
    subst hd01; push_cast; linarith [h1]
  · have hm_sub : (0 : ℝ) < (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
      linarith
    have hd0_r1 : (1 : ℝ) ≤ d0 := by exact_mod_cast hd0_ge
    have hd0_rm : (d0 : ℝ) ≤ (m : ℝ) - 1 := by
      have hle : d0 ≤ m - 1 := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      rw [← hcast]; exact_mod_cast hle
    -- ((m-1) - d0) * [at 1] + (d0 - 1) * [at m-1] = (m - 2) * [at d0]
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ (m : ℝ) - 1 - (d0 : ℝ)))
      (mul_le_mul_of_nonneg_left hm_end (by linarith : 0 ≤ (d0 : ℝ) - 1))
    nlinarith

/-- Sorted triple helper on `ℤ`. -/
private def sort3 (a b c : ℤ) : ℤ × ℤ × ℤ :=
  if a ≤ b then
    if b ≤ c then (a, b, c)
    else if a ≤ c then (a, c, b)
    else (c, a, b)
  else
    if a ≤ c then (b, a, c)
    else if b ≤ c then (b, c, a)
    else (c, b, a)

private lemma sort3_ordered (a b c : ℤ) :
    (sort3 a b c).1 ≤ (sort3 a b c).2.1 ∧ (sort3 a b c).2.1 ≤ (sort3 a b c).2.2 := by
  unfold sort3; split_ifs <;> dsimp only <;> omega

private lemma sort3_eq_of_le {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    sort3 a b c = (a, b, c) := by
  unfold sort3; rw [if_pos h1, if_pos h2]

private lemma sort3_perm (a b c : ℤ) :
    sort3 a b c = (a, b, c) ∨ sort3 a b c = (a, c, b) ∨ sort3 a b c = (b, a, c) ∨
    sort3 a b c = (b, c, a) ∨ sort3 a b c = (c, a, b) ∨ sort3 a b c = (c, b, a) := by
  unfold sort3; split_ifs <;> tauto

private noncomputable def V3Real (a b c : ℤ) : ℝ :=
  let s := sort3 a b c
  if s.1 ≤ 0 then 0
  else
    let d0 := s.1.toNat
    let d1 := s.2.1.toNat
    let d2 := s.2.2.toNat
    (d0 : ℝ) * ((d1 : ℝ) - c3 ((d0 + d1) / 2) ((d2 - d1) / 2))

private lemma V3Real_nonneg (a b c : ℤ) : 0 ≤ V3Real a b c := by
  unfold V3Real
  dsimp only
  split_ifs with h0
  · exact le_rfl
  · have hord := sort3_ordered a b c
    set d0 := (sort3 a b c).1.toNat
    set d1 := (sort3 a b c).2.1.toNat
    have hd0_pos : 1 ≤ d0 := by omega
    have hd0_le_d1 : d0 ≤ d1 := by omega
    have hm1 : 1 ≤ (d0 + d1) / 2 := by omega
    have hle_m := c3_le_m ((d0 + d1) / 2) (((sort3 a b c).2.2.toNat - d1) / 2) hm1
    have hm_le_d1 : ((d0 + d1) / 2 : ℕ) ≤ d1 := by omega
    have hm_le_d1r : (((d0 + d1) / 2 : ℕ) : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hm_le_d1
    exact mul_nonneg (Nat.cast_nonneg d0) (by linarith)

private lemma V3Real_eval_sorted {d0 d1 d2 : ℕ} (h0 : 1 ≤ d0) (h1 : d0 ≤ d1) (h2 : d1 ≤ d2) :
    V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) =
      (d0 : ℝ) * ((d1 : ℝ) - c3 ((d0 + d1) / 2) ((d2 - d1) / 2)) := by
  unfold V3Real
  rw [sort3_eq_of_le (by exact_mod_cast h1) (by exact_mod_cast h2)]
  dsimp only
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast]

private lemma V3Real_zero_of_min_le_zero {a b c : ℤ} (h : a ≤ 0 ∨ b ≤ 0 ∨ c ≤ 0) :
    V3Real a b c = 0 := by
  unfold V3Real; dsimp only
  have hs : (sort3 a b c).1 ≤ 0 := by unfold sort3; split_ifs <;> dsimp only <;> omega
  rw [if_pos hs]

private lemma V3Real_eval_sorted_zero {d0 d1 d2 : ℕ} (h1 : d0 ≤ d1) (h2 : d1 ≤ d2) :
    V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) =
      (d0 : ℝ) * ((d1 : ℝ) - c3 ((d0 + d1) / 2) ((d2 - d1) / 2)) := by
  by_cases h0 : d0 = 0
  · subst h0
    simp [V3Real_zero_of_min_le_zero (Or.inl le_rfl)]
  · exact V3Real_eval_sorted (Nat.pos_of_ne_zero h0) h1 h2

private lemma V3Real_perm_symm (a b c : ℤ) :
    V3Real a b c = V3Real a c b ∧ V3Real a b c = V3Real b a c ∧
    V3Real a b c = V3Real b c a ∧ V3Real a b c = V3Real c a b ∧
    V3Real a b c = V3Real c b a := by
  have hsort : ∀ x y z : ℤ,
      sort3 x y z = sort3 x z y ∧ sort3 x y z = sort3 y x z := by
    intro x y z; constructor <;>
      (unfold sort3; split_ifs <;> first | rfl | omega |
        exact Prod.ext (by first | rfl | (dsimp; omega))
          (Prod.ext (by first | rfl | (dsimp; omega)) (by first | rfl | (dsimp; omega))))
  have h1 : sort3 a b c = sort3 a c b := (hsort a b c).1
  have h2 : sort3 a b c = sort3 b a c := (hsort a b c).2
  have h3 : sort3 a b c = sort3 b c a := h2.trans (hsort b a c).1
  have h4 : sort3 a b c = sort3 c a b := h1.trans (hsort a c b).2
  have h5 : sort3 a b c = sort3 c b a := h4.trans (hsort c a b).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold V3Real; rw [h1]
  · unfold V3Real; rw [h2]
  · unfold V3Real; rw [h3]
  · unfold V3Real; rw [h4]
  · unfold V3Real; rw [h5]

/-- Core Action 0 equality on sorted parity-matched positive triples. -/
private lemma V3Real_action0_eq {d0 d1 d2 : ℕ} (h0 : 1 ≤ d0) (h1 : d0 ≤ d1) (h2 : d1 ≤ d2)
    (hp1 : (d0 + d1) % 2 = 0) (hp2 : (d2 - d1) % 2 = 0) :
    1 + (V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) + 1) ((d2 : ℤ) + 1) +
         V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) - 1) ((d2 : ℤ) - 1)) / 2 =
      V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) := by
  set m := (d0 + d1) / 2
  set r := (d2 - d1) / 2
  have h2m : 2 * m = d0 + d1 := by omega
  have h2r : 2 * r = d2 - d1 := by omega
  rw [V3Real_eval_sorted h0 h1 h2]
  by_cases hlt : d0 < d1
  · have hstep : d0 + 2 ≤ d1 := by omega
    have hv1 : V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) + 1) ((d2 : ℤ) + 1) =
        ((d0 - 1 : ℕ) : ℝ) * (((d1 + 1 : ℕ) : ℝ) - c3 m r) := by
      have hcast : ((d0 : ℤ) - 1) = ((d0 - 1 : ℕ) : ℤ) := by omega
      rw [hcast, show (d1 : ℤ) + 1 = ((d1 + 1 : ℕ) : ℤ) by omega,
          show (d2 : ℤ) + 1 = ((d2 + 1 : ℕ) : ℤ) by omega,
          V3Real_eval_sorted_zero (by omega) (by omega)]
      have hm_eq : (d0 - 1 + (d1 + 1)) / 2 = m := by omega
      have hr_eq : (d2 + 1 - (d1 + 1)) / 2 = r := by omega
      rw [hm_eq, hr_eq]
    have hv2 : V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) - 1) ((d2 : ℤ) - 1) =
        ((d0 + 1 : ℕ) : ℝ) * (((d1 - 1 : ℕ) : ℝ) - c3 m r) := by
      have hcast1 : ((d1 : ℤ) - 1) = ((d1 - 1 : ℕ) : ℤ) := by omega
      have hcast2 : ((d2 : ℤ) - 1) = ((d2 - 1 : ℕ) : ℤ) := by omega
      rw [show (d0 : ℤ) + 1 = ((d0 + 1 : ℕ) : ℤ) by omega, hcast1, hcast2,
          V3Real_eval_sorted_zero (by omega) (by omega)]
      have hm_eq : (d0 + 1 + (d1 - 1)) / 2 = m := by omega
      have hr_eq : (d2 - 1 - (d1 - 1)) / 2 = r := by omega
      rw [hm_eq, hr_eq]
    rw [hv1, hv2, Nat.cast_sub h0, Nat.cast_sub (by omega : 1 ≤ d1)]
    push_cast; ring
  · have heq : d0 = d1 := by omega
    have hm_eq : m = d0 := by omega
    subst heq
    by_cases hm1 : d0 = 1
    · subst hm1
      rw [V3Real_zero_of_min_le_zero (Or.inl (by omega)),
          V3Real_zero_of_min_le_zero (Or.inr (Or.inl (by omega)))]
      have hc : c3 m r = 0 := by simp [c3, hm_eq]
      rw [hc]; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hv1 : V3Real ((d0 : ℤ) - 1) ((d0 : ℤ) + 1) ((d2 : ℤ) + 1) =
          ((m : ℝ) - 1) * (((m : ℝ) + 1) - c3 m r) := by
        rw [show (d0 : ℤ) - 1 = ((d0 - 1 : ℕ) : ℤ) by omega,
            show (d0 : ℤ) + 1 = ((d0 + 1 : ℕ) : ℤ) by omega,
            show (d2 : ℤ) + 1 = ((d2 + 1 : ℕ) : ℤ) by omega,
            V3Real_eval_sorted_zero (by omega) (by omega)]
        rw [show (d0 - 1 + (d0 + 1)) / 2 = m by omega,
            show (d2 + 1 - (d0 + 1)) / 2 = r by omega,
            Nat.cast_sub h0, Nat.cast_add, Nat.cast_one, hm_eq]
      by_cases hr0 : r = 0
      · have hd2 : d2 = d0 := by omega
        subst d2
        have hv2 : V3Real ((d0 : ℤ) + 1) ((d0 : ℤ) - 1) ((d0 : ℤ) - 1) =
            ((m : ℝ) - 1) * (((m : ℝ) - 1) - c3 (m - 1) 1) := by
          rw [(V3Real_perm_symm _ _ _).2.2.1]
          rw [show (d0 : ℤ) - 1 = ((d0 - 1 : ℕ) : ℤ) by omega,
              show (d0 : ℤ) + 1 = ((d0 + 1 : ℕ) : ℤ) by omega,
              V3Real_eval_sorted_zero (by omega) (by omega)]
          rw [show (d0 - 1 + (d0 - 1)) / 2 = m - 1 by omega,
              show (d0 + 1 - (d0 - 1)) / 2 = 1 by omega,
              Nat.cast_sub h0, Nat.cast_one, hm_eq]
        rw [hv1, hv2, ← hm_eq, hr0, show (m + m) / 2 = m by omega, show (m - m) / 2 = 0 by omega]
        linear_combination (c3_recurrence_zero hm2) / 2
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hv2 : V3Real ((d0 : ℤ) + 1) ((d0 : ℤ) - 1) ((d2 : ℤ) - 1) =
            ((m : ℝ) - 1) * (((m : ℝ) + 1) - c3 m (r - 1)) := by
          rw [(V3Real_perm_symm _ _ _).2.1]
          rw [show (d0 : ℤ) - 1 = ((d0 - 1 : ℕ) : ℤ) by omega,
              show (d0 : ℤ) + 1 = ((d0 + 1 : ℕ) : ℤ) by omega,
              show (d2 : ℤ) - 1 = ((d2 - 1 : ℕ) : ℤ) by omega,
              V3Real_eval_sorted_zero (by omega) (by omega)]
          rw [show (d0 - 1 + (d0 + 1)) / 2 = m by omega,
              show (d2 - 1 - (d0 + 1)) / 2 = r - 1 by omega,
              Nat.cast_sub h0, Nat.cast_add, Nat.cast_one, hm_eq]
        rw [hv1, hv2, ← hm_eq, show (m + m) / 2 = m by omega, show (d2 - m) / 2 = r by omega]
        have hrec := c3_succ_r hm2 (r - 1)
        rw [show r - 1 + 1 = r by omega] at hrec
        linear_combination hrec / 2

/-- Bellman optimality on sorted parity-matched triples for all 4 action types. -/
private lemma V3Real_bellman_le_sorted {d0 d1 d2 : ℕ} (h0 : 1 ≤ d0) (h1 : d0 ≤ d1) (h2 : d1 ≤ d2)
    (hp1 : (d0 + d1) % 2 = 0) (hp2 : (d2 - d1) % 2 = 0) :
    ∀ (s0 s1 s2 : Bool),
      V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) ≤
        1 + (V3Real (if s0 then (d0 : ℤ) - 1 else (d0 : ℤ) + 1)
                    (if s1 then (d1 : ℤ) - 1 else (d1 : ℤ) + 1)
                    (if s2 then (d2 : ℤ) - 1 else (d2 : ℤ) + 1) +
             V3Real (if s0 then (d0 : ℤ) + 1 else (d0 : ℤ) - 1)
                    (if s1 then (d1 : ℤ) + 1 else (d1 : ℤ) - 1)
                    (if s2 then (d2 : ℤ) + 1 else (d2 : ℤ) - 1)) / 2 := by
  set m := (d0 + d1) / 2
  set r := (d2 - d1) / 2
  have h2m : 2 * m = d0 + d1 := by omega
  have h2r : 2 * r = d2 - d1 := by omega
  -- Prove the 4 canonical action types first:
  have hA0 : V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) ≤
      1 + (V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) + 1) ((d2 : ℤ) + 1) +
           V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) - 1) ((d2 : ℤ) - 1)) / 2 :=
    le_of_eq (V3Real_action0_eq h0 h1 h2 hp1 hp2).symm
  have hA2 : V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) ≤
      1 + (V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) + 1) ((d2 : ℤ) - 1) +
           V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) - 1) ((d2 : ℤ) + 1)) / 2 := by
    by_cases hm1 : m = 1
    · have hd0 : d0 = 1 := by omega
      have hd1 : d1 = 1 := by omega
      subst hd0 hd1
      rw [V3Real_eval_sorted le_rfl le_rfl h2]
      rw [show (1 + 1) / 2 = 1 by decide, show c3 1 ((d2 - 1) / 2) = 0 by simp [c3]]
      have hnn1 := V3Real_nonneg 2 2 ((d2 : ℤ) - 1)
      have hnn2 := V3Real_nonneg 0 0 ((d2 : ℤ) + 1)
      push_cast; linarith
    · have hm2 : 2 ≤ m := by omega
      rw [V3Real_eval_sorted h0 h1 h2]
      by_cases hr0 : r = 0
      · have hd2 : d2 = d1 := by omega
        subst d2
        by_cases hdeq : d0 = d1
        · subst d1
          have hp := (V3Real_perm_symm ((d0 : ℤ) + 1) ((d0 : ℤ) + 1) ((d0 : ℤ) - 1)).2.2.2.1
          have hp' := (V3Real_perm_symm ((d0 : ℤ) - 1) ((d0 : ℤ) - 1) ((d0 : ℤ) + 1)).2.2.2.1
          rw [hp, hp', ← V3Real_eval_sorted h0 le_rfl le_rfl]
          linarith [hA0]
        · have hd0_lt : d0 < m := by omega
          have hd0_step : d0 + 2 ≤ d1 := by omega
          have hv1 : V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) + 1) ((d1 : ℤ) - 1) =
              ((d0 : ℝ) + 1) * (((d1 : ℝ) - 1) - c3 m 1) := by
            rw [(V3Real_perm_symm _ _ _).1]
            rw [show (d0 : ℤ) + 1 = ((d0 + 1 : ℕ) : ℤ) by omega,
                show (d1 : ℤ) - 1 = ((d1 - 1 : ℕ) : ℤ) by omega,
                show (d1 : ℤ) + 1 = ((d1 + 1 : ℕ) : ℤ) by omega,
                V3Real_eval_sorted_zero (by omega) (by omega)]
            rw [show (d0 + 1 + (d1 - 1)) / 2 = m by omega,
                show (d1 + 1 - (d1 - 1)) / 2 = 1 by omega,
                Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ d1), Nat.cast_one]
          have hv2 : V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) - 1) ((d1 : ℤ) + 1) =
              ((d0 : ℝ) - 1) * (((d1 : ℝ) - 1) - c3 (m - 1) 1) := by
            rw [show (d0 : ℤ) - 1 = ((d0 - 1 : ℕ) : ℤ) by omega,
                show (d1 : ℤ) - 1 = ((d1 - 1 : ℕ) : ℤ) by omega,
                show (d1 : ℤ) + 1 = ((d1 + 1 : ℕ) : ℤ) by omega,
                V3Real_eval_sorted_zero (by omega) (by omega)]
            rw [show (d0 - 1 + (d1 - 1)) / 2 = m - 1 by omega,
                show (d1 + 1 - (d1 - 1)) / 2 = 1 by omega,
                Nat.cast_sub h0, Nat.cast_sub (by omega : 1 ≤ d1), Nat.cast_one]
          rw [hv1, hv2, Nat.sub_self, Nat.zero_div]
          linarith [action2_r0_ineq hm2 h0 hd0_lt]
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hv1 : V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) + 1) ((d2 : ℤ) - 1) =
            ((d0 : ℝ) + 1) * (((d1 : ℝ) + 1) - c3 (m + 1) (r - 1)) := by
          rw [show (d0 : ℤ) + 1 = ((d0 + 1 : ℕ) : ℤ) by omega,
              show (d1 : ℤ) + 1 = ((d1 + 1 : ℕ) : ℤ) by omega,
              show (d2 : ℤ) - 1 = ((d2 - 1 : ℕ) : ℤ) by omega,
              V3Real_eval_sorted_zero (by omega) (by omega)]
          rw [show (d0 + 1 + (d1 + 1)) / 2 = m + 1 by omega,
              show (d2 - 1 - (d1 + 1)) / 2 = r - 1 by omega,
              Nat.cast_add, Nat.cast_add, Nat.cast_one]
        have hv2 : V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) - 1) ((d2 : ℤ) + 1) =
            ((d0 : ℝ) - 1) * (((d1 : ℝ) - 1) - c3 (m - 1) (r + 1)) := by
          rw [show (d0 : ℤ) - 1 = ((d0 - 1 : ℕ) : ℤ) by omega,
              show (d1 : ℤ) - 1 = ((d1 - 1 : ℕ) : ℤ) by omega,
              show (d2 : ℤ) + 1 = ((d2 + 1 : ℕ) : ℤ) by omega,
              V3Real_eval_sorted_zero (by omega) (by omega)]
          rw [show (d0 - 1 + (d1 - 1)) / 2 = m - 1 by omega,
              show (d2 + 1 - (d1 - 1)) / 2 = r + 1 by omega,
              Nat.cast_sub h0, Nat.cast_sub (by omega : 1 ≤ d1), Nat.cast_one]
        rw [hv1, hv2]
        have he1 := action2_d0_eq_1 hm2 hr1
        have hem := action2_d0_eq_m hm2 hr1
        -- Linear interpolation on d0 ∈ [1, m]:
        have hlin : ((d0 : ℝ) + 1) * c3 (m + 1) (r - 1) + ((d0 : ℝ) - 1) * c3 (m - 1) (r + 1) -
            2 * (d0 : ℝ) * c3 m r ≤ 4 := by
          have hd0_1 : (1 : ℝ) ≤ d0 := by exact_mod_cast h0
          have hd0_m : (d0 : ℝ) ≤ m := by exact_mod_cast (show d0 ≤ m by omega)
          have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
            have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
            linarith
          have hcomb := add_le_add
            (mul_le_mul_of_nonneg_left (show 2 * c3 (m + 1) (r - 1) - 2 * c3 m r ≤ 4 by linarith)
              (by linarith : 0 ≤ (m : ℝ) - (d0 : ℝ)))
            (mul_le_mul_of_nonneg_left hem (by linarith : 0 ≤ (d0 : ℝ) - 1))
          nlinarith
        linarith
  have hA1 : V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) ≤
      1 + (V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) - 1) ((d2 : ℤ) + 1) +
           V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) + 1) ((d2 : ℤ) - 1)) / 2 := by
    by_cases hdeq01 : d0 = d1
    · subst d1
      rw [(V3Real_perm_symm ((d0 : ℤ) + 1) ((d0 : ℤ) - 1) ((d2 : ℤ) + 1)).2.1,
          (V3Real_perm_symm ((d0 : ℤ) - 1) ((d0 : ℤ) + 1) ((d2 : ℤ) - 1)).2.1]
      exact hA0
    · by_cases hdeq12 : d1 = d2
      · subst d2
        rw [(V3Real_perm_symm ((d0 : ℤ) + 1) ((d1 : ℤ) - 1) ((d1 : ℤ) + 1)).1,
            (V3Real_perm_symm ((d0 : ℤ) - 1) ((d1 : ℤ) + 1) ((d1 : ℤ) - 1)).1]
        exact hA2
      · have hm2 : 2 ≤ m := by omega
        have hr1 : 1 ≤ r := by omega
        rw [V3Real_eval_sorted h0 h1 h2]
        have hv1 : V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) - 1) ((d2 : ℤ) + 1) =
            ((d0 : ℝ) + 1) * (((d1 : ℝ) - 1) - c3 m (r + 1)) := by
          rw [show (d0 : ℤ) + 1 = ((d0 + 1 : ℕ) : ℤ) by omega,
              show (d1 : ℤ) - 1 = ((d1 - 1 : ℕ) : ℤ) by omega,
              show (d2 : ℤ) + 1 = ((d2 + 1 : ℕ) : ℤ) by omega,
              V3Real_eval_sorted_zero (by omega) (by omega)]
          rw [show (d0 + 1 + (d1 - 1)) / 2 = m by omega,
              show (d2 + 1 - (d1 - 1)) / 2 = r + 1 by omega,
              Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ d1), Nat.cast_one]
        have hv2 : V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) + 1) ((d2 : ℤ) - 1) =
            ((d0 : ℝ) - 1) * (((d1 : ℝ) + 1) - c3 m (r - 1)) := by
          rw [show (d0 : ℤ) - 1 = ((d0 - 1 : ℕ) : ℤ) by omega,
              show (d1 : ℤ) + 1 = ((d1 + 1 : ℕ) : ℤ) by omega,
              show (d2 : ℤ) - 1 = ((d2 - 1 : ℕ) : ℤ) by omega,
              V3Real_eval_sorted_zero (by omega) (by omega)]
          rw [show (d0 - 1 + (d1 + 1)) / 2 = m by omega,
              show (d2 - 1 - (d1 + 1)) / 2 = r - 1 by omega,
              Nat.cast_sub h0, Nat.cast_add, Nat.cast_one]
        rw [hv1, hv2]
        have hrec_up := c3_succ_r hm2 r
        have hrec_dn := c3_succ_r hm2 (r - 1)
        rw [show r - 1 + 1 = r by omega] at hrec_dn
        have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have hmm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        have hc_up : c3 m (r + 1) = ((m : ℝ) - 1) / ((m : ℝ) + 1) * c3 m r := by
          field_simp [hmp1_pos.ne']; linarith
        have hc_dn : c3 m (r - 1) = ((m : ℝ) + 1) / ((m : ℝ) - 1) * c3 m r := by
          field_simp [hmm1_pos.ne']; linarith
        rw [hc_up, hc_dn]
        have hid : ((d0 : ℝ) + 1) * (((m : ℝ) - 1) / ((m : ℝ) + 1) * c3 m r) +
            ((d0 : ℝ) - 1) * (((m : ℝ) + 1) / ((m : ℝ) - 1) * c3 m r) - 2 * (d0 : ℝ) * c3 m r =
            (4 * ((d0 : ℝ) - (m : ℝ))) / (((m : ℝ) + 1) * ((m : ℝ) - 1)) * c3 m r := by
          field_simp [hmp1_pos.ne', hmm1_pos.ne']; ring
        have hnonpos : (4 * ((d0 : ℝ) - (m : ℝ))) / (((m : ℝ) + 1) * ((m : ℝ) - 1)) * c3 m r ≤ 0 := by
          have hd0_le_m : (d0 : ℝ) ≤ m := by exact_mod_cast (show d0 ≤ m by omega)
          have h1 : 4 * ((d0 : ℝ) - (m : ℝ)) ≤ 0 := by linarith
          have h2 : (4 * ((d0 : ℝ) - (m : ℝ))) / (((m : ℝ) + 1) * ((m : ℝ) - 1)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg h1 (by positivity)
          exact mul_nonpos_of_nonpos_of_nonneg h2 (c3_nonneg m r)
        linarith
  have hA3 : V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) ≤
      1 + (V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) + 1) ((d2 : ℤ) + 1) +
           V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) - 1) ((d2 : ℤ) - 1)) / 2 := by
    by_cases hm1 : m = 1
    · have hd0 : d0 = 1 := by omega
      have hd1 : d1 = 1 := by omega
      subst hd0 hd1
      rw [V3Real_eval_sorted le_rfl le_rfl h2]
      rw [show (1 + 1) / 2 = 1 by decide, show c3 1 ((d2 - 1) / 2) = 0 by simp [c3]]
      have hnn1 := V3Real_nonneg 2 2 ((d2 : ℤ) + 1)
      have hnn2 := V3Real_nonneg 0 0 ((d2 : ℤ) - 1)
      push_cast; linarith
    · have hm2 : 2 ≤ m := by omega
      rw [V3Real_eval_sorted h0 h1 h2]
      have hv1 : V3Real ((d0 : ℤ) + 1) ((d1 : ℤ) + 1) ((d2 : ℤ) + 1) =
          ((d0 : ℝ) + 1) * (((d1 : ℝ) + 1) - c3 (m + 1) r) := by
        rw [show (d0 : ℤ) + 1 = ((d0 + 1 : ℕ) : ℤ) by omega,
            show (d1 : ℤ) + 1 = ((d1 + 1 : ℕ) : ℤ) by omega,
            show (d2 : ℤ) + 1 = ((d2 + 1 : ℕ) : ℤ) by omega,
            V3Real_eval_sorted_zero (by omega) (by omega)]
        rw [show (d0 + 1 + (d1 + 1)) / 2 = m + 1 by omega,
            show (d2 + 1 - (d1 + 1)) / 2 = r by omega,
            Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hv2 : V3Real ((d0 : ℤ) - 1) ((d1 : ℤ) - 1) ((d2 : ℤ) - 1) =
          ((d0 : ℝ) - 1) * (((d1 : ℝ) - 1) - c3 (m - 1) r) := by
        rw [show (d0 : ℤ) - 1 = ((d0 - 1 : ℕ) : ℤ) by omega,
            show (d1 : ℤ) - 1 = ((d1 - 1 : ℕ) : ℤ) by omega,
            show (d2 : ℤ) - 1 = ((d2 - 1 : ℕ) : ℤ) by omega,
            V3Real_eval_sorted_zero (by omega) (by omega)]
        rw [show (d0 - 1 + (d1 - 1)) / 2 = m - 1 by omega,
            show (d2 - 1 - (d1 - 1)) / 2 = r by omega,
            Nat.cast_sub h0, Nat.cast_sub (by omega : 1 ≤ d1), Nat.cast_one]
      rw [hv1, hv2]
      have he1 := action3_d0_eq_1 hm2 r
      have hem := action3_d0_eq_m hm2 r
      have hlin : ((d0 : ℝ) + 1) * c3 (m + 1) r + ((d0 : ℝ) - 1) * c3 (m - 1) r -
          2 * (d0 : ℝ) * c3 m r ≤ 4 := by
        have hd0_1 : (1 : ℝ) ≤ d0 := by exact_mod_cast h0
        have hd0_m : (d0 : ℝ) ≤ m := by exact_mod_cast (show d0 ≤ m by omega)
        have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          linarith
        have hcomb := add_le_add
          (mul_le_mul_of_nonneg_left (show 2 * c3 (m + 1) r - 2 * c3 m r ≤ 4 by linarith)
            (by linarith : 0 ≤ (m : ℝ) - (d0 : ℝ)))
          (mul_le_mul_of_nonneg_left hem (by linarith : 0 ≤ (d0 : ℝ) - 1))
        nlinarith
      linarith
  -- Dispatch all 8 Boolean triples to the 4 canonical action types
  intro s0 s1 s2
  cases s0 <;> cases s1 <;> cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true]
  · linarith [hA3]
  · linarith [hA2]
  · linarith [hA1]
  · linarith [hA0]
  · linarith [hA0]
  · linarith [hA1]
  · linarith [hA2]
  · linarith [hA3]

private def SameParity3 (x : Position 3) : Prop :=
  (x 0 + x 1) % 2 = 0 ∧ (x 1 + x 2) % 2 = 0

private lemma sameParity3_move (K : ℕ) (x : Position 3) (u : Answers 3) (b : Bool)
    (hx : SameParity3 x) : SameParity3 ((firstArrival 3 K).move x u b) := by
  unfold SameParity3 at hx ⊢
  unfold firstArrival
  dsimp only
  rcases hx with ⟨h01, h12⟩
  constructor <;> (split_ifs <;> omega)

private noncomputable def V3 (K : ℕ) (x : Position 3) : ℝ≥0∞ :=
  ENNReal.ofReal (V3Real ((K : ℤ) - x 0) ((K : ℤ) - x 1) ((K : ℤ) - x 2))

private lemma V3_term (K : ℕ) (x : Position 3) (ht : (firstArrival 3 K).terminal x = true) :
    V3 K x = 0 := by
  unfold V3
  unfold firstArrival at ht
  simp only [decide_eq_true_eq] at ht
  obtain ⟨r, hr⟩ := ht
  have hdisj : (K : ℤ) - x 0 ≤ 0 ∨ (K : ℤ) - x 1 ≤ 0 ∨ (K : ℤ) - x 2 ≤ 0 := by
    fin_cases r
    · left; change (K : ℤ) ≤ x 0 at hr; omega
    · right; left; change (K : ℤ) ≤ x 1 at hr; omega
    · right; right; change (K : ℤ) ≤ x 2 at hr; omega
  rw [V3Real_zero_of_min_le_zero hdisj, ENNReal.ofReal_zero]

private lemma V3_le_sumSq (K : ℕ) (x : Position 3) (ht : (firstArrival 3 K).terminal x = false) :
    V3 K x ≤ ∑ i : Fin 3, sqDist i (K : ℤ) x := by
  have hlt : ∀ i : Fin 3, x i < (K : ℤ) := by
    unfold firstArrival at ht
    simp only [decide_eq_false_iff_not, not_exists, not_le] at ht
    exact ht
  unfold V3 V3Real
  dsimp only
  have hord := sort3_ordered ((K : ℤ) - x 0) ((K : ℤ) - x 1) ((K : ℤ) - x 2)
  have hpos0 : 0 < (sort3 ((K : ℤ) - x 0) ((K : ℤ) - x 1) ((K : ℤ) - x 2)).1 := by
    rcases sort3_perm ((K : ℤ) - x 0) ((K : ℤ) - x 1) ((K : ℤ) - x 2) with h | h | h | h | h | h <;>
      rw [h] <;> dsimp only <;> linarith [hlt 0, hlt 1, hlt 2]
  rw [if_neg (by omega)]
  set s := sort3 ((K : ℤ) - x 0) ((K : ℤ) - x 1) ((K : ℤ) - x 2)
  have hc_nn := c3_nonneg ((s.1.toNat + s.2.1.toNat) / 2) ((s.2.2.toNat - s.2.1.toNat) / 2)
  have hle_prod : (s.1.toNat : ℝ) * ((s.2.1.toNat : ℝ) -
      c3 ((s.1.toNat + s.2.1.toNat) / 2) ((s.2.2.toNat - s.2.1.toNat) / 2)) ≤
      (s.1.toNat : ℝ) ^ 2 + (s.2.1.toNat : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((s.1.toNat : ℝ) - (s.2.1.toNat : ℝ)), Nat.cast_nonneg (α := ℝ) s.1.toNat]
  have hle_sum3 : (s.1.toNat : ℝ) ^ 2 + (s.2.1.toNat : ℝ) ^ 2 ≤
      (((x 0 - (K : ℤ)).natAbs ^ 2 : ℕ) : ℝ) +
      (((x 1 - (K : ℤ)).natAbs ^ 2 : ℕ) : ℝ) +
      (((x 2 - (K : ℤ)).natAbs ^ 2 : ℕ) : ℝ) := by
    have hnat : s.1.toNat ^ 2 + s.2.1.toNat ^ 2 ≤
        (x 0 - (K : ℤ)).natAbs ^ 2 + (x 1 - (K : ℤ)).natAbs ^ 2 + (x 2 - (K : ℤ)).natAbs ^ 2 := by
      have e0 : ((K : ℤ) - x 0).toNat = (x 0 - (K : ℤ)).natAbs := by have := hlt 0; omega
      have e1 : ((K : ℤ) - x 1).toNat = (x 1 - (K : ℤ)).natAbs := by have := hlt 1; omega
      have e2 : ((K : ℤ) - x 2).toNat = (x 2 - (K : ℤ)).natAbs := by have := hlt 2; omega
      rcases sort3_perm ((K : ℤ) - x 0) ((K : ℤ) - x 1) ((K : ℤ) - x 2) with h | h | h | h | h | h <;>
        (simp only [s, h, e0, e1, e2]; omega)
    exact_mod_cast hnat
  calc ENNReal.ofReal ((s.1.toNat : ℝ) * ((s.2.1.toNat : ℝ) -
          c3 ((s.1.toNat + s.2.1.toNat) / 2) ((s.2.2.toNat - s.2.1.toNat) / 2)))
      ≤ ENNReal.ofReal ((((x 0 - (K : ℤ)).natAbs ^ 2 : ℕ) : ℝ) +
          (((x 1 - (K : ℤ)).natAbs ^ 2 : ℕ) : ℝ) +
          (((x 2 - (K : ℤ)).natAbs ^ 2 : ℕ) : ℝ)) :=
        ENNReal.ofReal_le_ofReal (le_trans hle_prod hle_sum3)
    _ = ∑ i : Fin 3, sqDist i (K : ℤ) x := by
        rw [Fin.sum_univ_three]
        simp only [sqDist, ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ENNReal.ofReal_add (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

private def leader3 (x : Position 3) : Fin 3 :=
  if x 1 ≤ x 0 ∧ x 2 ≤ x 0 then 0
  else if x 2 ≤ x 1 then 1
  else 2

private def f3 (x : Position 3) : Answers 3 :=
  fun i => decide (i = leader3 x)

private lemma ofReal_fair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (1 + (a + b) / 2) = fair (ENNReal.ofReal a) (ENNReal.ofReal b) := by
  unfold fair
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add ha hb,
    show ENNReal.ofReal (2 : ℝ)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]

private lemma V3_bellman_sub (K : ℕ) (x : Position 3) (u : Answers 3)
    (hx : SameParity3 x) (ht : (firstArrival 3 K).terminal x = false) :
    V3 K x ≤ fair (V3 K ((firstArrival 3 K).move x u true))
                  (V3 K ((firstArrival 3 K).move x u false)) := by
  have hlt : ∀ i : Fin 3, x i < (K : ℤ) := by
    unfold firstArrival at ht
    simp only [decide_eq_false_iff_not, not_exists, not_le] at ht
    exact ht
  unfold V3
  rw [← ofReal_fair (V3Real_nonneg _ _ _) (V3Real_nonneg _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  set a0 : ℕ := ((K : ℤ) - x 0).toNat
  set a1 : ℕ := ((K : ℤ) - x 1).toNat
  set a2 : ℕ := ((K : ℤ) - x 2).toNat
  have ha0 : (a0 : ℤ) = (K : ℤ) - x 0 := Int.toNat_of_nonneg (by linarith [hlt 0])
  have ha1 : (a1 : ℤ) = (K : ℤ) - x 1 := Int.toNat_of_nonneg (by linarith [hlt 1])
  have ha2 : (a2 : ℤ) = (K : ℤ) - x 2 := Int.toNat_of_nonneg (by linarith [hlt 2])
  have hmove_gap : ∀ (i : Fin 3) (bit : Bool),
      (K : ℤ) - ((firstArrival 3 K).move x u bit) i =
        if u i = bit then ((K : ℤ) - x i) - 1 else ((K : ℤ) - x i) + 1 := by
    intro i bit; unfold firstArrival; dsimp only; split_ifs <;> omega
  simp only [hmove_gap, ← ha0, ← ha1, ← ha2]
  have hlt0 := hlt 0
  have hlt1 := hlt 1
  have hlt2 := hlt 2
  have hp01 : (a0 + a1) % 2 = 0 := by rcases hx with ⟨h01, _⟩; omega
  have hp12 : (a1 + a2) % 2 = 0 := by rcases hx with ⟨_, h12⟩; omega
  -- Case split on the relative order of a0, a1, a2 to apply V3Real_bellman_le_sorted
  have happly : ∀ (d0 d1 d2 : ℕ) (s0 s1 s2 : Bool),
      1 ≤ d0 → d0 ≤ d1 → d1 ≤ d2 → (d0 + d1) % 2 = 0 → (d2 - d1) % 2 = 0 →
      V3Real (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) ≤
        1 + (V3Real (if s0 = true then (d0 : ℤ) - 1 else (d0 : ℤ) + 1)
                    (if s1 = true then (d1 : ℤ) - 1 else (d1 : ℤ) + 1)
                    (if s2 = true then (d2 : ℤ) - 1 else (d2 : ℤ) + 1) +
             V3Real (if s0 = false then (d0 : ℤ) - 1 else (d0 : ℤ) + 1)
                    (if s1 = false then (d1 : ℤ) - 1 else (d1 : ℤ) + 1)
                    (if s2 = false then (d2 : ℤ) - 1 else (d2 : ℤ) + 1)) / 2 := by
    intro d0 d1 d2 s0 s1 s2 hd0 hd1 hd2 hpa hpb
    have := V3Real_bellman_le_sorted hd0 hd1 hd2 hpa hpb s0 s1 s2
    cases s0 <;> cases s1 <;> cases s2 <;> simpa using this
  by_cases h01 : a0 ≤ a1
  · by_cases h12 : a1 ≤ a2
    · exact happly a0 a1 a2 (u 0) (u 1) (u 2) (by omega) h01 h12 hp01 (by omega)
    · by_cases h02 : a0 ≤ a2
      · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).1,
            (V3Real_perm_symm (if u 0 = true then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                              (if u 1 = true then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                              (if u 2 = true then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).1,
            (V3Real_perm_symm (if u 0 = false then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                              (if u 1 = false then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                              (if u 2 = false then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).1]
        exact happly a0 a2 a1 (u 0) (u 2) (u 1) (by omega) h02 (by omega) (by omega) (by omega)
      · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).2.2.2.1,
            (V3Real_perm_symm (if u 0 = true then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                              (if u 1 = true then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                              (if u 2 = true then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).2.2.2.1,
            (V3Real_perm_symm (if u 0 = false then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                              (if u 1 = false then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                              (if u 2 = false then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).2.2.2.1]
        exact happly a2 a0 a1 (u 2) (u 0) (u 1) (by omega) (by omega) h01 (by omega) (by omega)
  · by_cases h02 : a0 ≤ a2
    · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).2.1,
          (V3Real_perm_symm (if u 0 = true then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                            (if u 1 = true then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                            (if u 2 = true then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).2.1,
          (V3Real_perm_symm (if u 0 = false then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                            (if u 1 = false then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                            (if u 2 = false then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).2.1]
      exact happly a1 a0 a2 (u 1) (u 0) (u 2) (by omega) (by omega) h02 (by omega) (by omega)
    · by_cases h12 : a1 ≤ a2
      · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).2.2.1,
            (V3Real_perm_symm (if u 0 = true then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                              (if u 1 = true then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                              (if u 2 = true then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).2.2.1,
            (V3Real_perm_symm (if u 0 = false then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                              (if u 1 = false then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                              (if u 2 = false then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).2.2.1]
        exact happly a1 a2 a0 (u 1) (u 2) (u 0) (by omega) h12 (by omega) hp12 (by omega)
      · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).2.2.2.2,
            (V3Real_perm_symm (if u 0 = true then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                              (if u 1 = true then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                              (if u 2 = true then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).2.2.2.2,
            (V3Real_perm_symm (if u 0 = false then (a0 : ℤ) - 1 else (a0 : ℤ) + 1)
                              (if u 1 = false then (a1 : ℤ) - 1 else (a1 : ℤ) + 1)
                              (if u 2 = false then (a2 : ℤ) - 1 else (a2 : ℤ) + 1)).2.2.2.2]
        exact happly a2 a1 a0 (u 2) (u 1) (u 0) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma V3_bellman_super_f3 (K : ℕ) (x : Position 3)
    (hx : SameParity3 x) (ht : (firstArrival 3 K).terminal x = false) :
    fair (V3 K ((firstArrival 3 K).move x (f3 x) true))
         (V3 K ((firstArrival 3 K).move x (f3 x) false)) ≤ V3 K x := by
  have hlt : ∀ i : Fin 3, x i < (K : ℤ) := by
    unfold firstArrival at ht
    simp only [decide_eq_false_iff_not, not_exists, not_le] at ht
    exact ht
  unfold V3
  rw [← ofReal_fair (V3Real_nonneg _ _ _) (V3Real_nonneg _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  set a0 : ℕ := ((K : ℤ) - x 0).toNat
  set a1 : ℕ := ((K : ℤ) - x 1).toNat
  set a2 : ℕ := ((K : ℤ) - x 2).toNat
  have ha0 : (a0 : ℤ) = (K : ℤ) - x 0 := Int.toNat_of_nonneg (by linarith [hlt 0])
  have ha1 : (a1 : ℤ) = (K : ℤ) - x 1 := Int.toNat_of_nonneg (by linarith [hlt 1])
  have ha2 : (a2 : ℤ) = (K : ℤ) - x 2 := Int.toNat_of_nonneg (by linarith [hlt 2])
  have hmove_gap : ∀ (i : Fin 3) (bit : Bool),
      (K : ℤ) - ((firstArrival 3 K).move x (f3 x) bit) i =
        if f3 x i = bit then ((K : ℤ) - x i) - 1 else ((K : ℤ) - x i) + 1 := by
    intro i bit; unfold firstArrival; dsimp only; split_ifs <;> omega
  simp only [hmove_gap, ← ha0, ← ha1, ← ha2]
  have hlt0 := hlt 0
  have hlt1 := hlt 1
  have hlt2 := hlt 2
  have hp01 : (a0 + a1) % 2 = 0 := by rcases hx with ⟨h01, _⟩; omega
  have hp12 : (a1 + a2) % 2 = 0 := by rcases hx with ⟨_, h12⟩; omega
  have hlead_min : ∀ i : Fin 3, x i ≤ x (leader3 x) := by
    intro i; unfold leader3; split_ifs <;>
      (fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega)
  -- Case split on leader3 x = 0, 1, 2
  by_cases hL0 : leader3 x = 0
  · have hf0 : f3 x 0 = true := by simp [f3, hL0]
    have hf1 : f3 x 1 = false := by simp [f3, hL0]
    have hf2 : f3 x 2 = false := by simp [f3, hL0]
    simp only [hf0, hf1, hf2, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    have h01 : a0 ≤ a1 := by have := hlead_min 1; rw [hL0] at this; omega
    have h02 : a0 ≤ a2 := by have := hlead_min 2; rw [hL0] at this; omega
    by_cases h12 : a1 ≤ a2
    · exact le_of_eq (V3Real_action0_eq (by omega) h01 h12 hp01 (by omega))
    · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).1,
          (V3Real_perm_symm ((a0 : ℤ) - 1) ((a1 : ℤ) + 1) ((a2 : ℤ) + 1)).1,
          (V3Real_perm_symm ((a0 : ℤ) + 1) ((a1 : ℤ) - 1) ((a2 : ℤ) - 1)).1]
      exact le_of_eq (V3Real_action0_eq (by omega) h02 (by omega) (by omega) (by omega))
  · by_cases hL1 : leader3 x = 1
    · have hf0 : f3 x 0 = false := by simp [f3, hL1]
      have hf1 : f3 x 1 = true := by simp [f3, hL1]
      have hf2 : f3 x 2 = false := by simp [f3, hL1]
      simp only [hf0, hf1, hf2, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      have h10 : a1 ≤ a0 := by have := hlead_min 0; rw [hL1] at this; omega
      have h12 : a1 ≤ a2 := by have := hlead_min 2; rw [hL1] at this; omega
      by_cases h02 : a0 ≤ a2
      · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).2.1,
            (V3Real_perm_symm ((a0 : ℤ) + 1) ((a1 : ℤ) - 1) ((a2 : ℤ) + 1)).2.1,
            (V3Real_perm_symm ((a0 : ℤ) - 1) ((a1 : ℤ) + 1) ((a2 : ℤ) - 1)).2.1]
        exact le_of_eq (V3Real_action0_eq (by omega) h10 h02 (by omega) (by omega))
      · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).2.2.1,
            (V3Real_perm_symm ((a0 : ℤ) + 1) ((a1 : ℤ) - 1) ((a2 : ℤ) + 1)).2.2.1,
            (V3Real_perm_symm ((a0 : ℤ) - 1) ((a1 : ℤ) + 1) ((a2 : ℤ) - 1)).2.2.1]
        exact le_of_eq (V3Real_action0_eq (by omega) h12 (by omega) hp12 (by omega))
    · have hL2 : leader3 x = 2 := by
        have := (leader3 x).isLt
        generalize leader3 x = l at hL0 hL1 ⊢
        fin_cases l <;> simp_all
      have hf0 : f3 x 0 = false := by simp [f3, hL2]
      have hf1 : f3 x 1 = false := by simp [f3, hL2]
      have hf2 : f3 x 2 = true := by simp [f3, hL2]
      simp only [hf0, hf1, hf2, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      have h20 : a2 ≤ a0 := by have := hlead_min 0; rw [hL2] at this; omega
      have h21 : a2 ≤ a1 := by have := hlead_min 1; rw [hL2] at this; omega
      by_cases h01 : a0 ≤ a1
      · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).2.2.2.1,
            (V3Real_perm_symm ((a0 : ℤ) + 1) ((a1 : ℤ) + 1) ((a2 : ℤ) - 1)).2.2.2.1,
            (V3Real_perm_symm ((a0 : ℤ) - 1) ((a1 : ℤ) - 1) ((a2 : ℤ) + 1)).2.2.2.1]
        exact le_of_eq (V3Real_action0_eq (by omega) h20 h01 (by omega) (by omega))
      · rw [(V3Real_perm_symm (a0 : ℤ) (a1 : ℤ) (a2 : ℤ)).2.2.2.2,
            (V3Real_perm_symm ((a0 : ℤ) + 1) ((a1 : ℤ) + 1) ((a2 : ℤ) - 1)).2.2.2.2,
            (V3Real_perm_symm ((a0 : ℤ) - 1) ((a1 : ℤ) - 1) ((a2 : ℤ) + 1)).2.2.2.2]
        exact le_of_eq (V3Real_action0_eq (by omega) h21 (by omega) (by omega) (by omega))

private lemma clause3_proof :
    ∀ K : ℕ, 0 < K → ∃ f : Position 3 → Answers 3,
      (∀ x, ∃ i : Fin 3, (∀ j, x j ≤ x i) ∧ ∀ j, j ≠ i → f x i ≠ f x j) ∧
      expected (firstArrival 3 K) (stationary f) (fun _ => 0) = optimum K (fun _ : Fin 3 => 0) ∧
      optimum K (fun _ : Fin 3 => 0) =
        if K = 1 then 1 else ENNReal.ofReal ((9 * (K : ℝ) ^ 2 + 4) / 15) := by
  intro K hK
  have hpar0 : SameParity3 (fun _ : Fin 3 => 0) := by simp [SameParity3]
  have hup := expected_stationary_le_of_super_inv (firstArrival 3 K) f3 SameParity3
    (sameParity3_move K) (V3 K) (V3_bellman_super_f3 K) (fun _ => 0) hpar0
  have heqV : optimum K (fun _ : Fin 3 => 0) = V3 K (fun _ => 0) :=
    le_antisymm ((iInf_le _ (stationary f3)).trans hup)
      (le_optimum SameParity3 (sameParity3_move K) (V3 K) (fun y _ => V3_term K y) (V3_bellman_sub K)
        (V3_le_sumSq K) _ hpar0)
  refine ⟨f3, ?_, ?_, ?_⟩
  · intro x
    refine ⟨leader3 x, ?_, ?_⟩
    · intro j; unfold leader3; split_ifs <;>
        (fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega)
    · intro j hj; simp [f3, hj]
  · rw [heqV]; exact le_antisymm hup (heqV.symm.le.trans (iInf_le _ (stationary f3)))
  · rw [heqV]
    unfold V3
    simp only [sub_zero]
    rw [V3Real_eval_sorted hK le_rfl le_rfl, show (K + K) / 2 = K by omega, Nat.sub_self, Nat.zero_div]
    split_ifs with hK1
    · subst hK1; simp [c3]
    · have hK2 : ¬ K ≤ 1 := by omega
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      congr 1
      simp only [c3, hK2, ↓reduceIte, pow_zero, mul_one]
      field_simp [hK_ne]; ring

end OMA.P_mo_475923

theorem OMA.solution : type_of% @OMA.S_mo_475923.main :=
  ⟨OMA.P_mo_475923.clause1_proof, OMA.P_mo_475923.clause2_proof, OMA.P_mo_475923.clause3_proof⟩
