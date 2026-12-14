import OMAStatements.S_mo_263701
import Mathlib

namespace OMA.MoSol
open OMA.S_mo_263701

/-! Renaming of variables. -/

def tren (σ : ℕ → ℕ) : Tm → Tm
  | .var i => .var (σ i)
  | .zero => .zero
  | .one => .one
  | .add s t => .add (tren σ s) (tren σ t)
  | .mul s t => .mul (tren σ s) (tren σ t)

lemma eval_tren (σ : ℕ → ℕ) (t : Tm) (v : ℕ → ℕ) : (tren σ t).eval v = t.eval (v ∘ σ) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add s t hs ht => simp [tren, Tm.eval, hs, ht]
  | mul s t hs ht => simp [tren, Tm.eval, hs, ht]

lemma vars_tren (σ : ℕ → ℕ) (t : Tm) : (tren σ t).vars = t.vars.image σ := by
  induction t with
  | var i => simp [tren, Tm.vars]
  | zero => simp [tren, Tm.vars]
  | one => simp [tren, Tm.vars]
  | add s t hs ht => simp [tren, Tm.vars, hs, ht, Finset.image_union]
  | mul s t hs ht => simp [tren, Tm.vars, hs, ht, Finset.image_union]

def fren (σ : ℕ → ℕ) : Fm → Fm
  | .eq s t => .eq (tren σ s) (tren σ t)
  | .neg φ => .neg (fren σ φ)
  | .and φ ψ => .and (fren σ φ) (fren σ ψ)
  | .bex i t φ => .bex (σ i) (tren σ t) (fren σ φ)

lemma holds_fren {σ : ℕ → ℕ} (hσ : Function.Injective σ) (φ : Fm) :
    ∀ v, (fren σ φ).Holds v ↔ φ.Holds (v ∘ σ) := by
  induction φ with
  | eq s t => intro v; simp [fren, Fm.Holds, eval_tren]
  | neg φ ih => intro v; simp [fren, Fm.Holds, ih]
  | and φ ψ h1 h2 => intro v; simp [fren, Fm.Holds, h1, h2]
  | bex i t φ ih =>
    intro v
    simp only [fren, Fm.Holds, ih, eval_tren]
    simp only [Function.update_comp_eq_of_injective _ hσ]

lemma proper_fren {σ : ℕ → ℕ} (hσ : Function.Injective σ) (φ : Fm) (h : φ.Proper) :
    (fren σ φ).Proper := by
  induction φ with
  | eq s t => trivial
  | neg φ ih => exact ih h
  | and φ ψ h1 h2 => exact ⟨h1 h.1, h2 h.2⟩
  | bex i t φ ih =>
    refine ⟨?_, ih h.2⟩
    rw [vars_tren]; intro hm
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hm
    exact h.1 (hσ hji ▸ hj)

lemma vars_fren (σ : ℕ → ℕ) (φ : Fm) : (fren σ φ).vars = φ.vars.image σ := by
  induction φ with
  | eq s t => simp [fren, Fm.vars, vars_tren, Finset.image_union]
  | neg φ ih => simp [fren, Fm.vars, ih]
  | and φ ψ h1 h2 => simp [fren, Fm.vars, h1, h2, Finset.image_union]
  | bex i t φ ih => simp [fren, Fm.vars, ih, vars_tren, Finset.image_union, Finset.image_insert]

/-! Definability with variables in `range 6`. -/

def D (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ φ : Fm, φ.Proper ∧ φ.vars ⊆ Finset.range 6 ∧ ∀ v, φ.Holds v ↔ P v

lemma D_ext {P Q : (ℕ → ℕ) → Prop} (h : D P) (e : ∀ v, P v ↔ Q v) : D Q := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨φ, h1, h2, fun v => (h3 v).trans (e v)⟩

lemma D_eq (s t : Tm) (hs : s.vars ⊆ Finset.range 6) (ht : t.vars ⊆ Finset.range 6) :
    D (fun v => s.eval v = t.eval v) :=
  ⟨.eq s t, trivial, Finset.union_subset hs ht, fun _ => Iff.rfl⟩

lemma D_neg {P : (ℕ → ℕ) → Prop} (h : D P) : D (fun v => ¬ P v) := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨.neg φ, h1, h2, fun v => not_congr (h3 v)⟩

lemma D_and {P Q : (ℕ → ℕ) → Prop} (hP : D P) (hQ : D Q) : D (fun v => P v ∧ Q v) := by
  obtain ⟨φ, h1, h2, h3⟩ := hP
  obtain ⟨ψ, g1, g2, g3⟩ := hQ
  exact ⟨.and φ ψ, ⟨h1, g1⟩, Finset.union_subset h2 g2, fun v => and_congr (h3 v) (g3 v)⟩

lemma D_or {P Q : (ℕ → ℕ) → Prop} (hP : D P) (hQ : D Q) : D (fun v => P v ∨ Q v) :=
  D_ext (D_neg (D_and (D_neg hP) (D_neg hQ))) (fun v => by tauto)

lemma D_bex {P : (ℕ → ℕ) → Prop} (i : ℕ) (hi : i < 6) (t : Tm) (ht : t.vars ⊆ Finset.range 6)
    (hit : i ∉ t.vars) (h : D P) :
    D (fun v => ∃ m, m ≤ t.eval v ∧ P (Function.update v i m)) := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  refine ⟨.bex i t φ, ⟨hit, h1⟩, ?_, fun v => ?_⟩
  · simp only [Fm.vars]
    exact Finset.insert_subset (Finset.mem_range.2 hi) (Finset.union_subset ht h2)
  · simp only [Fm.Holds, h3]

lemma D_ren {P : (ℕ → ℕ) → Prop} (σ : ℕ → ℕ) (hσ : Function.Injective σ)
    (hK : ∀ i < 6, σ i < 6) (h : D P) : D (fun v => P (v ∘ σ)) := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  refine ⟨fren σ φ, proper_fren hσ φ h1, ?_, fun v => (holds_fren hσ φ v).trans (h3 _)⟩
  rw [vars_fren]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_range.2 (hK j (Finset.mem_range.1 (h2 hj)))

lemma D_sw {P : (ℕ → ℕ) → Prop} (a b : ℕ) (ha : a < 6) (hb : b < 6) (h : D P) :
    D (fun v => P (v ∘ Equiv.swap a b)) :=
  D_ren _ (Equiv.injective _) (fun i hi => by rw [Equiv.swap_apply_def]; split_ifs <;> omega) h

/-! Pairing. -/

def L (z : ℕ) : ℕ := z.unpair.1
def R (z : ℕ) : ℕ := z.unpair.2

lemma L_le (z : ℕ) : L z ≤ z := Nat.unpair_left_le z
lemma R_le (z : ℕ) : R z ≤ z := Nat.unpair_right_le z
lemma L_pair (a b : ℕ) : L (Nat.pair a b) = a := by simp [L]
lemma R_pair (a b : ℕ) : R (Nat.pair a b) = b := by simp [R]

lemma pair_le (a b : ℕ) : Nat.pair a b ≤ (a + b + 1) * (a + b + 1) := by
  unfold Nat.pair; split_ifs <;> nlinarith

lemma pair_zero_left (x : ℕ) : Nat.pair 0 x = x * x := by
  unfold Nat.pair
  split_ifs with h
  · simp
  · have : x = 0 := by omega
    subst this; rfl

lemma lt_iff_ex (a b : ℕ) : (∃ m, m ≤ b ∧ a + m + 1 = b) ↔ a < b :=
  ⟨fun ⟨m, _, h⟩ => by omega, fun h => ⟨b - a - 1, by omega, by omega⟩⟩

lemma PairR : D (fun v => v 2 = Nat.pair (v 0) (v 1)) := by
  have hlt := D_bex 3 (by norm_num) (.var 1) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
    (D_eq (.add (.add (.var 0) (.var 3)) .one) (.var 1) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega))
  have h1 := D_and hlt (D_eq (.var 2) (.add (.mul (.var 1) (.var 1)) (.var 0)) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega))
  have h2 := D_and (D_neg hlt)
    (D_eq (.var 2) (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) (.var 1)) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega))
  refine D_ext (D_or h1 h2) (fun v => ?_)
  simp only [Tm.eval, Function.update_apply]
  simp only [show (0:ℕ) = 3 ↔ False by decide, show (1:ℕ) = 3 ↔ False by decide,
    show (2:ℕ) = 3 ↔ False by decide, if_true, if_false, lt_iff_ex]
  by_cases h : v 0 < v 1 <;> simp [Nat.pair, h]

lemma FL : D (fun v => v 1 = L (v 0)) := by
  refine D_ext (D_bex 2 (by norm_num) (.var 0) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
    (D_sw 0 1 (by norm_num) (by norm_num) (D_sw 1 2 (by norm_num) (by norm_num) PairR))) ?_
  intro v
  constructor
  · rintro ⟨m, hm, h⟩
    simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at hm h
    rw [h, L_pair]
  · intro h
    refine ⟨R (v 0), R_le _, ?_⟩
    simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval, h, L, R]

lemma FR : D (fun v => v 1 = R (v 0)) := by
  refine D_ext (D_bex 2 (by norm_num) (.var 0) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
    (D_sw 0 2 (by norm_num) (by norm_num) PairR)) ?_
  intro v
  constructor
  · rintro ⟨m, hm, h⟩
    simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at hm h
    rw [h, R_pair]
  · intro h
    refine ⟨L (v 0), L_le _, ?_⟩
    simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval, h, L, R]

lemma Fn_comp {f g : ℕ → ℕ} (hf : D (fun v => v 1 = f (v 0))) (hg : D (fun v => v 1 = g (v 0)))
    (hle : ∀ x, f x ≤ x) : D (fun v => v 1 = g (f (v 0))) := by
  refine D_ext (D_bex 2 (by norm_num) (.var 0) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
    (D_and (D_sw 1 2 (by norm_num) (by norm_num) hf)
      (D_sw 0 2 (by norm_num) (by norm_num) hg))) ?_
  intro v
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at hm h1 h2
    rw [h2, h1]
  · intro h
    refine ⟨f (v 0), hle _, ?_, ?_⟩ <;>
      simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval, h]

lemma itL_le (j : ℕ) : ∀ z, L^[j] z ≤ z := by
  induction j with
  | zero => intro z; exact le_rfl
  | succ j ih => intro z; exact (ih (L z)).trans (L_le z)

lemma FIt (j : ℕ) : D (fun v => v 1 = L^[j] (v 0)) := by
  induction j with
  | zero => exact D_ext (D_eq (.var 1) (.var 0) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega)) (fun v => Iff.rfl)
  | succ j ih => exact D_ext (Fn_comp FL ih L_le) (fun v => Iff.rfl)

def dec (z j : ℕ) : ℕ := R (L^[j] z)

lemma dec_succ (z j : ℕ) : dec z (j + 1) = dec (L z) j := rfl
lemma dec_le (z j : ℕ) : dec z j ≤ z := (R_le _).trans (itL_le j z)

lemma Fdec (j : ℕ) : D (fun v => v 1 = dec (v 0) j) :=
  D_ext (Fn_comp (FIt j) FR (itL_le j)) (fun v => Iff.rfl)

def upd : ℕ → ℕ → ℕ → ℕ
  | 0, z, m => Nat.pair (L z) m
  | i + 1, z, m => Nat.pair (upd i (L z) m) (R z)

lemma dec_upd : ∀ i z m, dec (upd i z m) = Function.update (dec z) i m
  | 0, z, m => by
    funext j
    cases j with
    | zero => simp [dec, upd, R]
    | succ j =>
      rw [dec_succ, Function.update_of_ne (Nat.succ_ne_zero j), dec_succ]
      simp [upd, L_pair]
  | i + 1, z, m => by
    funext j
    cases j with
    | zero =>
      rw [Function.update_of_ne (Nat.succ_ne_zero i).symm]
      simp [dec, upd, R]
    | succ j =>
      rw [dec_succ]
      simp only [upd, L_pair]
      rw [dec_upd i]
      simp [Function.update_apply, dec_succ]

/-! Terms. -/

def tcol : Tm → Tm
  | .var _ => .var 0
  | .zero => .zero
  | .one => .one
  | .add s t => .add (tcol s) (tcol t)
  | .mul s t => .mul (tcol s) (tcol t)

lemma eval_tcol (t : Tm) (v : ℕ → ℕ) : (tcol t).eval v = t.eval (fun _ => v 0) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add s t hs ht => simp [tcol, Tm.eval, hs, ht]
  | mul s t hs ht => simp [tcol, Tm.eval, hs, ht]

lemma vars_tcol (t : Tm) : ∀ x ∈ (tcol t).vars, x = 0 := by
  induction t with
  | var i => simp [tcol, Tm.vars]
  | zero => simp [tcol, Tm.vars]
  | one => simp [tcol, Tm.vars]
  | add s t hs ht =>
    intro x hx; simp only [tcol, Tm.vars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hs x hx
    · exact ht x hx
  | mul s t hs ht =>
    intro x hx; simp only [tcol, Tm.vars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hs x hx
    · exact ht x hx

lemma tcol_sub (t : Tm) : (tcol t).vars ⊆ Finset.range 6 := fun x hx => by
  have := vars_tcol t x hx; subst this; simp

lemma tcol_nm (t : Tm) (i : ℕ) (hi : i ≠ 0) : i ∉ (tcol t).vars := fun hx =>
  hi (vars_tcol t i hx)

lemma eval_mono (t : Tm) {v w : ℕ → ℕ} (h : ∀ j, v j ≤ w j) : t.eval v ≤ t.eval w := by
  induction t with
  | var i => simp only [Tm.eval]; exact h i
  | zero => exact le_rfl
  | one => exact le_rfl
  | add s t hs ht => simp only [Tm.eval]; exact Nat.add_le_add hs ht
  | mul s t hs ht => simp only [Tm.eval]; exact Nat.mul_le_mul hs ht

lemma eval_dec_le (t : Tm) (v : ℕ → ℕ) : t.eval (dec (v 0)) ≤ (tcol t).eval v := by
  rw [eval_tcol]; exact eval_mono t (fun j => dec_le _ j)

lemma Ev (t : Tm) : D (fun v => v 1 = t.eval (dec (v 0))) := by
  induction t with
  | var j => exact D_ext (Fdec j) (fun v => Iff.rfl)
  | zero => exact D_ext (D_eq (.var 1) .zero (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega)) (fun v => Iff.rfl)
  | one => exact D_ext (D_eq (.var 1) .one (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega)) (fun v => Iff.rfl)
  | add s t hs ht =>
    refine D_ext (D_bex 2 (by norm_num) (tcol s) (tcol_sub s) (tcol_nm s 2 (by norm_num))
      (D_bex 3 (by norm_num) (tcol t) (tcol_sub t) (tcol_nm t 3 (by norm_num))
        (D_and (D_sw 1 2 (by norm_num) (by norm_num) hs)
          (D_and (D_sw 1 3 (by norm_num) (by norm_num) ht)
            (D_eq (.var 1) (.add (.var 2) (.var 3)) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega)))))) ?_
    intro v
    constructor
    · rintro ⟨a, ha, b, hb, h1, h2, h3⟩
      simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at h1 h2 h3
      simp only [Tm.eval]; rw [h3, h1, h2]
    · intro h
      refine ⟨s.eval (dec (v 0)), eval_dec_le s v, t.eval (dec (v 0)), ?_, ?_, ?_, ?_⟩
      · have := eval_dec_le t (Function.update v 2 (s.eval (dec (v 0))))
        simpa [Function.update_apply] using this
      all_goals simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
      simpa [Tm.eval] using h
  | mul s t hs ht =>
    refine D_ext (D_bex 2 (by norm_num) (tcol s) (tcol_sub s) (tcol_nm s 2 (by norm_num))
      (D_bex 3 (by norm_num) (tcol t) (tcol_sub t) (tcol_nm t 3 (by norm_num))
        (D_and (D_sw 1 2 (by norm_num) (by norm_num) hs)
          (D_and (D_sw 1 3 (by norm_num) (by norm_num) ht)
            (D_eq (.var 1) (.mul (.var 2) (.var 3)) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega)))))) ?_
    intro v
    constructor
    · rintro ⟨a, ha, b, hb, h1, h2, h3⟩
      simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at h1 h2 h3
      simp only [Tm.eval]; rw [h3, h1, h2]
    · intro h
      refine ⟨s.eval (dec (v 0)), eval_dec_le s v, t.eval (dec (v 0)), ?_, ?_, ?_, ?_⟩
      · have := eval_dec_le t (Function.update v 2 (s.eval (dec (v 0))))
        simpa [Function.update_apply] using this
      all_goals simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
      simpa [Tm.eval] using h

/-! The update relation. -/

lemma U (i : ℕ) : D (fun v => v 2 = upd i (v 0) (v 1)) := by
  induction i with
  | zero =>
    refine D_ext (D_bex 3 (by norm_num) (.var 0) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
      (D_and (D_sw 1 3 (by norm_num) (by norm_num) FL)
        (D_sw 0 3 (by norm_num) (by norm_num) PairR))) ?_
    intro v
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at h1 h2
      rw [h2, h1, upd]
    · intro h
      refine ⟨L (v 0), L_le _, ?_, ?_⟩ <;>
        simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval, h, upd]
  | succ i ih =>
    refine D_ext (D_bex 3 (by norm_num) (.var 0) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
      (D_and (D_sw 1 3 (by norm_num) (by norm_num) FL)
        (D_bex 4 (by norm_num) (.var 2) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
          (D_and (D_sw 2 4 (by norm_num) (by norm_num) (D_sw 0 3 (by norm_num) (by norm_num) ih))
            (D_bex 5 (by norm_num) (.var 0) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
              (D_and (D_sw 1 5 (by norm_num) (by norm_num) FR)
                (D_sw 1 5 (by norm_num) (by norm_num)
                  (D_sw 0 4 (by norm_num) (by norm_num) PairR)))))))) ?_
    intro v
    constructor
    · rintro ⟨a, ha, h1, b, hb, h2, c, hc, h3, h4⟩
      simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at h1 h2 h3 h4
      rw [h4, h2, h3, h1, upd]
    · intro h
      refine ⟨L (v 0), L_le _, ?_, upd i (L (v 0)) (v 1), ?_, ?_, R (v 0), ?_, ?_, ?_⟩
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
      · simp only [Tm.eval, Function.update_apply]
        simp only [show (2:ℕ) = 3 ↔ False by decide, if_false]
        rw [h, upd]; exact Nat.left_le_pair _ _
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
        exact R_le _
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval, h, upd]

def sq (t : Tm) : Tm := .mul t t

def Bd : ℕ → Tm
  | 0 => sq (.add (.add (.var 0) (.var 1)) .one)
  | i + 1 => sq (.add (.add (Bd i) (.var 0)) .one)

lemma vars_Bd (i : ℕ) : ∀ x ∈ (Bd i).vars, x ≤ 1 := by
  induction i with
  | zero => intro x hx; simp [Bd, sq, Tm.vars] at hx; omega
  | succ i ih =>
    intro x hx
    by_cases h : x ∈ (Bd i).vars
    · exact ih x h
    · simp [Bd, sq, Tm.vars, h] at hx; omega

lemma upd_le (i : ℕ) : ∀ z m (v : ℕ → ℕ), z ≤ v 0 → m ≤ v 1 → upd i z m ≤ (Bd i).eval v := by
  induction i with
  | zero =>
    intro z m v hz hm
    simp only [upd, Bd, sq, Tm.eval]
    have := L_le z
    exact (pair_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  | succ i ih =>
    intro z m v hz hm
    simp only [upd, Bd, sq, Tm.eval]
    have h1 := ih (L z) m v ((L_le z).trans hz) hm
    have := R_le z
    exact (pair_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))

lemma C (φ : Fm) : D (fun v => φ.Holds (dec (v 0))) := by
  induction φ with
  | eq s t =>
    refine D_ext (D_bex 1 (by norm_num) (tcol s) (tcol_sub s) (tcol_nm s 1 (by norm_num))
      (D_and (Ev s) (Ev t))) ?_
    intro v
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      simp [Function.update_apply] at h1 h2
      show s.eval _ = t.eval _
      rw [← h1, ← h2]
    · intro h
      refine ⟨s.eval (dec (v 0)), eval_dec_le s v, ?_, ?_⟩
      · simp [Function.update_apply]
      · simp [Function.update_apply]; exact h
  | neg φ ih => exact D_ext (D_neg ih) (fun v => Iff.rfl)
  | and φ ψ h1 h2 => exact D_ext (D_and h1 h2) (fun v => Iff.rfl)
  | bex i t ψ ih =>
    have hB : (Bd i).vars ⊆ Finset.range 6 := fun x hx => by
      have := vars_Bd i x hx; simp; omega
    have hB2 : 2 ∉ (Bd i).vars := fun hx => by have := vars_Bd i 2 hx; omega
    refine D_ext (D_bex 1 (by norm_num) (tcol t) (tcol_sub t) (tcol_nm t 1 (by norm_num))
      (D_and
        (D_bex 2 (by norm_num) (tcol t) (tcol_sub t) (tcol_nm t 2 (by norm_num))
          (D_and (D_sw 1 2 (by norm_num) (by norm_num) (Ev t))
            (D_bex 3 (by norm_num) (.var 2) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
              (D_eq (.add (.var 1) (.var 3)) (.var 2) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega)))))
        (D_bex 2 (by norm_num) (Bd i) hB hB2
          (D_and (U i) (D_sw 0 2 (by norm_num) (by norm_num) ih))))) ?_
    intro v
    constructor
    · rintro ⟨m, hm, ⟨y, hy, h1, d, hd, h2⟩, w, hw, h3, h4⟩
      simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at h1 hd h2 h3 h4
      refine ⟨m, ?_, ?_⟩
      · rw [← h1]; omega
      · rw [← dec_upd, ← h3]; exact h4
    · rintro ⟨m, hm, h⟩
      refine ⟨m, hm.trans (eval_dec_le t v), ⟨t.eval (dec (v 0)), ?_, ?_, t.eval (dec (v 0)) - m, ?_, ?_⟩,
        upd i (v 0) m, ?_, ?_, ?_⟩
      · have := eval_dec_le t (Function.update v 1 m)
        simpa [Function.update_apply] using this
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]; omega
      · exact upd_le i _ _ _ (by simp [Function.update_apply]) (by simp [Function.update_apply])
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval, dec_upd]; exact h

lemma R_sq (x : ℕ) : R (x * x) = x := by
  rw [← pair_zero_left, R_pair]

end OMA.MoSol

open OMA.S_mo_263701 OMA.MoSol in
theorem OMA.solution : type_of% @OMA.S_mo_263701.main := by
  refine ⟨6, fun S ⟨k, φ, _, _, hφ⟩ => ?_⟩
  have hD := D_bex 1 (by norm_num) (.mul (.var 0) (.var 0)) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by simp [Tm.vars])
    (D_and (D_eq (.var 1) (.mul (.var 0) (.var 0)) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega) (by intro x hx; simp [Tm.vars] at hx <;> simp only [Finset.mem_range] <;> omega))
      (D_sw 0 1 (by norm_num) (by norm_num) (C φ)))
  obtain ⟨ψ, h1, h2, h3⟩ := D_ext hD (Q := fun v => v 0 ∈ S) (fun v => by
    constructor
    · rintro ⟨m, hm, e, h⟩
      simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval] at e h
      rw [e, hφ, dec, Function.iterate_zero, id, R_sq] at h
      exact h
    · intro h
      refine ⟨v 0 * v 0, le_rfl, ?_, ?_⟩
      · simp [Function.update_apply, Tm.eval]
      · simp [Function.update_apply, Equiv.swap_apply_def, Tm.eval]
        rw [hφ, dec, Function.iterate_zero, id, R_sq]; exact h)
  exact ⟨ψ, h1, (Finset.card_le_card h2).trans (by simp), h3⟩
