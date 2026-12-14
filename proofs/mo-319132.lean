import OMAStatements.S_mo_319132
import Mathlib

namespace OMA.P319132

open OMA.S_mo_319132 Filter Topology Classical

lemma sum_cons {T : ℕ} (f : (Fin (T + 1) → Bool) → ℝ) :
    ∑ w, f w = ∑ w : Fin T → Bool, (f (Fin.cons true w) + f (Fin.cons false w)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

lemma X_zero {T : ℕ} (w : Fin T → Bool) : X w 0 = 0 := by simp [X]

lemma X_cons_succ {T : ℕ} (b : Bool) (w : Fin T → Bool) (m : ℕ) :
    X (Fin.cons b w : Fin (T + 1) → Bool) (m + 1) = stp b + X w m := by
  simp only [X, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  simp

/-- Starting from `x`, the walk hits `y` (within the horizon) before `z`. -/
def H {T : ℕ} (w : Fin T → Bool) (x y z : ℤ) : Prop :=
  ∃ a ≤ T, x + X w a = y ∧ ∀ m ≤ a, x + X w m ≠ z

lemma H_cons {T : ℕ} {x y z : ℤ} (hyz : y ≠ z) (b : Bool) (w : Fin T → Bool) :
    H (Fin.cons b w : Fin (T + 1) → Bool) x y z ↔ x = y ∨ (x ≠ z ∧ H w (x + stp b) y z) := by
  constructor
  · rintro ⟨a, ha, hxa, hm⟩
    rcases a with _ | a
    · left; simpa [X_zero] using hxa
    · right
      refine ⟨?_, a, by omega, ?_, ?_⟩
      · simpa [X_zero] using hm 0 (Nat.zero_le _)
      · rw [X_cons_succ] at hxa; omega
      · intro m hm'
        have := hm (m + 1) (by omega)
        rw [X_cons_succ] at this; omega
  · rintro (h | ⟨hz, a, ha, hxa, hm⟩)
    · refine ⟨0, Nat.zero_le _, by simp [X_zero, h], fun m hm => ?_⟩
      obtain rfl : m = 0 := by omega
      simp [X_zero, h, hyz]
    · refine ⟨a + 1, by omega, by rw [X_cons_succ]; omega, ?_⟩
      intro m hm'
      rcases m with _ | m
      · simpa [X_zero] using hz
      · rw [X_cons_succ]
        have := hm m (by omega)
        omega

lemma H_self {T : ℕ} {y z : ℤ} (hyz : y ≠ z) (w : Fin T → Bool) : H w y y z := by
  refine ⟨0, Nat.zero_le _, by simp [X_zero], fun m hm => ?_⟩
  obtain rfl : m = 0 := by omega
  simp [X_zero, hyz]

lemma not_H {T : ℕ} {y z : ℤ} (w : Fin T → Bool) : ¬ H w z y z := by
  rintro ⟨a, -, -, hm⟩
  exact hm 0 (Nat.zero_le _) (by simp [X_zero])

lemma H_zero {x y z : ℤ} (w : Fin 0 → Bool) (h : H w x y z) : x = y := by
  obtain ⟨a, ha, hxa, -⟩ := h
  obtain rfl : a = 0 := by omega
  simpa [X_zero] using hxa

/-- Uniform probability of a predicate on `{-1,1}^T`, as a function of the start. -/
noncomputable def pr (P : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop) (T : ℕ) (x : ℤ) : ℝ :=
  (∑ w : Fin T → Bool, if P T w x then (1 : ℝ) else 0) / 2 ^ T

lemma pr_step (P : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop) (T : ℕ) (x : ℤ)
    (h : ∀ b (w : Fin T → Bool), P (T + 1) (Fin.cons b w) x ↔ P T w (x + stp b)) :
    pr P (T + 1) x = (pr P T (x + 1) + pr P T (x - 1)) / 2 := by
  unfold pr
  rw [sum_cons]
  simp only [h, stp, if_true, Bool.false_eq_true, if_false, ← sub_eq_add_neg]
  rw [Finset.sum_add_distrib, pow_succ]
  field_simp

lemma pr_nonneg (P : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop) (T : ℕ) (x : ℤ) : 0 ≤ pr P T x := by
  unfold pr
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

lemma pr_le_one (P : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop) (T : ℕ) (x : ℤ) : pr P T x ≤ 1 := by
  unfold pr
  rw [div_le_one (by positivity)]
  calc (∑ w : Fin T → Bool, if P T w x then (1 : ℝ) else 0) ≤ ∑ _w : Fin T → Bool, (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
    _ = 2 ^ T := by simp

lemma pr_true (P : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop) (T : ℕ) (x : ℤ)
    (h : ∀ w : Fin T → Bool, P T w x) : pr P T x = 1 := by
  unfold pr
  simp only [h, if_true]
  simp

lemma pr_false (P : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop) (T : ℕ) (x : ℤ)
    (h : ∀ w : Fin T → Bool, ¬ P T w x) : pr P T x = 0 := by
  unfold pr
  simp [h]

lemma pr_congr (P P' : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop) (T : ℕ) (x x' : ℤ)
    (h : ∀ w : Fin T → Bool, P T w x ↔ P' T w x') : pr P T x = pr P' T x' := by
  unfold pr
  simp only [h]

/-- Finite-horizon absorption probabilities on an interval converge to the affine
interpolation of the boundary limits. -/
lemma G (p : ℕ → ℤ → ℝ) (a b : ℤ) (hab : a < b) (α β : ℝ)
    (hrec : ∀ T x, a < x → x < b → p (T + 1) x = (p T (x + 1) + p T (x - 1)) / 2)
    (h0 : ∀ x, a < x → x < b → p 0 x = 0)
    (hnn : ∀ T x, 0 ≤ p T x) (hle : ∀ T x, p T x ≤ 1)
    (ma : Monotone (fun T => p T a)) (mb : Monotone (fun T => p T b))
    (ta : Tendsto (fun T => p T a) atTop (𝓝 α)) (tb : Tendsto (fun T => p T b) atTop (𝓝 β)) :
    ∀ x, a ≤ x → x ≤ b → Monotone (fun T => p T x) ∧
      Tendsto (fun T => p T x) atTop
        (𝓝 (α + (β - α) * ((x - a : ℤ) : ℝ) / ((b - a : ℤ) : ℝ))) := by
  have step : ∀ T x, a ≤ x → x ≤ b → p T x ≤ p (T + 1) x := by
    intro T
    induction T with
    | zero =>
      intro x h1 h2
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact ma (Nat.zero_le 1)
      rcases eq_or_lt_of_le h2 with rfl | h2
      · exact mb (Nat.zero_le 1)
      rw [h0 x h1 h2]; exact hnn _ _
    | succ T ih =>
      intro x h1 h2
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact ma (Nat.le_succ _)
      rcases eq_or_lt_of_le h2 with rfl | h2
      · exact mb (Nat.le_succ _)
      rw [hrec (T + 1) x h1 h2, hrec T x h1 h2]
      have := ih (x + 1) (by omega) (by omega)
      have := ih (x - 1) (by omega) (by omega)
      linarith
  have mono : ∀ x, a ≤ x → x ≤ b → Monotone (fun T => p T x) := fun x h1 h2 =>
    monotone_nat_of_le_succ (fun T => step T x h1 h2)
  set L : ℤ → ℝ := fun x => ⨆ T, p T x with hL
  have tL : ∀ x, a ≤ x → x ≤ b → Tendsto (fun T => p T x) atTop (𝓝 (L x)) := fun x h1 h2 =>
    tendsto_atTop_ciSup (mono x h1 h2) ⟨1, by rintro _ ⟨T, rfl⟩; exact hle T x⟩
  have La : L a = α := tendsto_nhds_unique (tL a le_rfl hab.le) ta
  have Lb : L b = β := tendsto_nhds_unique (tL b hab.le le_rfl) tb
  have Lrec : ∀ x, a < x → x < b → L (x + 1) - L x = L x - L (x - 1) := by
    intro x h1 h2
    have e1 : Tendsto (fun T => p (T + 1) x) atTop (𝓝 (L x)) :=
      (tL x h1.le h2.le).comp (tendsto_add_atTop_nat 1)
    have e2 : Tendsto (fun T => p (T + 1) x) atTop (𝓝 ((L (x + 1) + L (x - 1)) / 2)) := by
      have : (fun T => p (T + 1) x) = fun T => (p T (x + 1) + p T (x - 1)) / 2 :=
        funext fun T => hrec T x h1 h2
      rw [this]
      exact ((tL (x + 1) (by omega) (by omega)).add (tL (x - 1) (by omega) (by omega))).div_const 2
    have := tendsto_nhds_unique e1 e2
    linarith
  set d := L (a + 1) - L a with hd
  have diff : ∀ k : ℕ, (k : ℤ) + 1 ≤ b - a → L (a + k + 1) - L (a + k) = d := by
    intro k
    induction k with
    | zero => intro _; simp [hd]
    | succ k ih =>
      intro hk
      have := Lrec (a + k + 1) (by omega) (by omega)
      have e : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
      rw [e]
      have e2 : a + (k : ℤ) + 1 - 1 = a + k := by ring
      rw [e2] at this
      rw [this, ih (by omega)]
  have val : ∀ k : ℕ, (k : ℤ) ≤ b - a → L (a + k) = α + k * d := by
    intro k
    induction k with
    | zero => intro _; simp [La]
    | succ k ih =>
      intro hk
      have e : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
      rw [e]
      have := diff k (by omega)
      rw [ih (by omega)] at this
      push_cast
      linarith
  have hba : ((b - a : ℤ) : ℝ) ≠ 0 := by
    have : (0 : ℤ) < b - a := by omega
    exact_mod_cast this.ne'
  have dval : d = (β - α) / ((b - a : ℤ) : ℝ) := by
    have := val (b - a).toNat (by omega)
    have e : a + (((b - a).toNat : ℕ) : ℤ) = b := by omega
    rw [e, Lb] at this
    have e2 : (((b - a).toNat : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) := by
      have : (((b - a).toNat : ℕ) : ℤ) = b - a := by omega
      exact_mod_cast this
    rw [e2] at this
    field_simp
    linarith
  intro x h1 h2
  refine ⟨mono x h1 h2, ?_⟩
  have := val (x - a).toNat (by omega)
  have e : a + (((x - a).toNat : ℕ) : ℤ) = x := by omega
  have e2 : (((x - a).toNat : ℕ) : ℝ) = ((x - a : ℤ) : ℝ) := by
    have : (((x - a).toNat : ℕ) : ℤ) = x - a := by omega
    exact_mod_cast this
  rw [e, e2, dval] at this
  rw [show α + (β - α) * ((x - a : ℤ) : ℝ) / ((b - a : ℤ) : ℝ) = L x by rw [this]; ring]
  exact tL x h1 h2

lemma mono_const (f : ℕ → ℝ) (c : ℝ) (h : ∀ T, f T = c) : Monotone f := by
  intro s t _; rw [h, h]

lemma tend_const (f : ℕ → ℝ) (c : ℝ) (h : ∀ T, f T = c) : Tendsto f atTop (𝓝 c) := by
  have : f = fun _ => c := funext h
  rw [this]; exact tendsto_const_nhds

theorem result (N : ℤ) (hN : 1 ≤ N) : Tendsto (fun T => prob N T) atTop (𝓝 (1 / (2 * N))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
  -- level A: hit `N` before `-N`
  let PA : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop := fun _ w x => H w x N (-N)
  have hA := G (pr PA) (-N) N (by omega) 0 1
    (fun T x h1 h2 => pr_step PA T x (fun b w => by
      simp only [PA]; rw [H_cons (by omega)]; constructor
      · rintro (h | h)
        · omega
        · exact h.2
      · intro h; exact Or.inr ⟨by omega, h⟩))
    (fun x h1 h2 => pr_false PA 0 x (fun w h => by have := H_zero w h; omega))
    (pr_nonneg PA) (pr_le_one PA)
    (mono_const _ 0 (fun T => pr_false PA T _ (fun w => not_H w)))
    (mono_const _ 1 (fun T => pr_true PA T _ (fun w => H_self (by omega) w)))
    (tend_const _ 0 (fun T => pr_false PA T _ (fun w => not_H w)))
    (tend_const _ 1 (fun T => pr_true PA T _ (fun w => H_self (by omega) w)))
  -- level C: hit `1 - N` before `N + 1`
  let PC : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop := fun _ w x => H w x (1 - N) (N + 1)
  have hC := G (pr PC) (1 - N) (N + 1) (by omega) 1 0
    (fun T x h1 h2 => pr_step PC T x (fun b w => by
      simp only [PC]; rw [H_cons (by omega)]; constructor
      · rintro (h | h)
        · omega
        · exact h.2
      · intro h; exact Or.inr ⟨by omega, h⟩))
    (fun x h1 h2 => pr_false PC 0 x (fun w h => by have := H_zero w h; omega))
    (pr_nonneg PC) (pr_le_one PC)
    (mono_const _ 1 (fun T => pr_true PC T _ (fun w => H_self (by omega) w)))
    (mono_const _ 0 (fun T => pr_false PC T _ (fun w => not_H w)))
    (tend_const _ 1 (fun T => pr_true PC T _ (fun w => H_self (by omega) w)))
    (tend_const _ 0 (fun T => pr_false PC T _ (fun w => not_H w)))
  -- both
  let P : ∀ T : ℕ, (Fin T → Bool) → ℤ → Prop := fun _ w x =>
    H w x N (-N) ∧ H w x (1 - N) (N + 1)
  have eA : ∀ T, pr P T (1 - N) = pr PA T (1 - N) := fun T =>
    pr_congr P PA T _ _ (fun w => by
      simp only [P, PA]; exact ⟨fun h => h.1, fun h => ⟨h, H_self (by omega) w⟩⟩)
  have eC : ∀ T, pr P T N = pr PC T N := fun T =>
    pr_congr P PC T _ _ (fun w => by
      simp only [P, PC]; exact ⟨fun h => h.2, fun h => ⟨H_self (by omega) w, h⟩⟩)
  obtain ⟨mA, tA⟩ := hA (1 - N) (by omega) (by omega)
  obtain ⟨mC, tC⟩ := hC N (by omega) (by omega)
  have v1 : (0 : ℝ) + (1 - 0) * ((1 - N - -N : ℤ) : ℝ) / ((N - -N : ℤ) : ℝ) = 1 / (2 * N) := by
    push_cast; field_simp; ring
  have v2 : (1 : ℝ) + (0 - 1) * ((N - (1 - N) : ℤ) : ℝ) / ((N + 1 - (1 - N) : ℤ) : ℝ) =
      1 / (2 * N) := by
    have e : ((N + 1 - (1 - N) : ℤ) : ℝ) = 2 * N := by push_cast; ring
    rw [e]; push_cast; field_simp; ring
  rw [v1] at tA
  rw [v2] at tC
  have hP := G (pr P) (1 - N) N (by omega) (1 / (2 * N)) (1 / (2 * N))
    (fun T x h1 h2 => pr_step P T x (fun b w => by
      simp only [P]; rw [H_cons (by omega), H_cons (by omega)]; constructor
      · rintro ⟨h | h, h' | h'⟩ <;> first | omega | exact ⟨h.2, h'.2⟩
      · intro h; exact ⟨Or.inr ⟨by omega, h.1⟩, Or.inr ⟨by omega, h.2⟩⟩))
    (fun x h1 h2 => pr_false P 0 x (fun w h => by have := H_zero w h.1; omega))
    (pr_nonneg P) (pr_le_one P)
    (by simp only [eA]; exact mA) (by simp only [eC]; exact mC)
    (by simp only [eA]; exact tA) (by simp only [eC]; exact tC)
  obtain ⟨-, t0⟩ := hP 0 (by omega) (by omega)
  have v3 : (1 / (2 * N) : ℝ) + (1 / (2 * N) - 1 / (2 * N)) * ((0 - (1 - N) : ℤ) : ℝ) /
      ((N - (1 - N) : ℤ) : ℝ) = 1 / (2 * N) := by ring
  rw [v3] at t0
  have eq : (fun T => prob N T) = fun T => pr P T 0 := by
    funext T
    unfold prob pr
    rw [Finset.card_filter]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have : Q N w ↔ P T w 0 := by
      simp only [Q, P, H, zero_add]
      constructor
      · rintro ⟨h1, c, hc, e, h2⟩; exact ⟨h1, c, hc, by rw [e]; ring, h2⟩
      · rintro ⟨h1, c, hc, e, h2⟩; exact ⟨h1, c, hc, by rw [e]; ring, h2⟩
    by_cases hq : P T w 0
    · rw [if_pos (this.2 hq), if_pos hq]
    · rw [if_neg (fun h => hq (this.1 h)), if_neg hq]
  rw [eq]
  exact t0

end OMA.P319132

theorem OMA.solution : type_of% @OMA.S_mo_319132.main := fun N hN => OMA.P319132.result N hN
