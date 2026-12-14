import OMAStatements.S_mo_473909
import Mathlib
-- Credit: @pankajarm

namespace OMA.X170w5C
open OMA.S_mo_473909 Finset

section alg
variable {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)

lemma Q_apply (v : V) : bihermQ B v = -(B.Iplus (B.Iminus v)) := rfl

lemma g_Ip (u v : V) : B.g (B.Iplus u) v = -B.g u (B.Iplus v) := by
  have := B.Iplus_orth (B.Iplus u) v
  rw [B.Iplus_sq] at this
  simp at this; linarith

lemma g_Im (u v : V) : B.g (B.Iminus u) v = -B.g u (B.Iminus v) := by
  have := B.Iminus_orth (B.Iminus u) v
  rw [B.Iminus_sq] at this
  simp at this; linarith

lemma QQ (v : V) : bihermQ B (bihermQ B v) = v := by
  simp only [Q_apply, map_neg, neg_neg]
  rw [B.comm v, B.Iminus_sq, map_neg, B.Iplus_sq, neg_neg]

lemma gQ (u v : V) : B.g (bihermQ B u) v = B.g u (bihermQ B v) := by
  simp only [Q_apply, map_neg, LinearMap.neg_apply]
  rw [g_Ip, g_Im, ← B.comm]
  ring

lemma Q_Ip (v : V) : bihermQ B (B.Iplus v) = B.Iplus (bihermQ B v) := by
  simp only [Q_apply, map_neg]
  rw [B.comm, B.Iplus_sq, B.Iplus_sq, map_neg]

lemma Q_Im (v : V) : bihermQ B (B.Iminus v) = B.Iminus (bihermQ B v) := by
  simp only [Q_apply, map_neg]
  rw [B.comm]

lemma g_pm (x y : V) (hx : bihermQ B x = x) (hy : bihermQ B y = -y) : B.g x y = 0 := by
  have h := gQ B x y
  rw [hx, hy, map_neg] at h
  linarith

lemma Im_of_p (x : V) (hx : bihermQ B x = x) : B.Iminus x = B.Iplus x := by
  have h := congrArg B.Iplus hx
  rw [Q_apply, map_neg, B.Iplus_sq, neg_neg] at h
  exact h

lemma Im_of_m (x : V) (hx : bihermQ B x = -x) : B.Iminus x = -B.Iplus x := by
  have h := congrArg B.Iplus hx
  rw [Q_apply, map_neg, B.Iplus_sq, neg_neg, map_neg] at h
  exact h

theorem part1 :
      (∀ v : V, bihermQ B (bihermQ B v) = v) ∧
      (∀ u v : V, B.g (bihermQ B u) v = B.g u (bihermQ B v)) ∧
      (∀ v : V, bihermQ B (B.Iplus v) = B.Iplus (bihermQ B v) ∧
                bihermQ B (B.Iminus v) = B.Iminus (bihermQ B v)) ∧
      (∀ v : V, ∃ vp vm : V,
        v = vp + vm ∧
        bihermQ B vp = vp ∧ bihermQ B vm = -vm ∧
        B.Iminus vp = B.Iplus vp ∧ B.Iminus vm = -B.Iplus vm ∧
        B.g vp vm = 0) ∧
      (∀ u up um v vp vm : V,
        u = up + um → v = vp + vm →
        bihermQ B up = up → bihermQ B um = -um →
        bihermQ B vp = vp → bihermQ B vm = -vm →
        bihermOmegaPlus B u v = bihermOmegaPlus B up vp + bihermOmegaPlus B um vm ∧
        bihermOmegaMinus B u v = bihermOmegaPlus B up vp - bihermOmegaPlus B um vm) := by
  refine ⟨QQ B, gQ B, fun v => ⟨Q_Ip B v, Q_Im B v⟩, fun v => ?_, ?_⟩
  · have hp : bihermQ B ((1/2 : ℝ) • (v + bihermQ B v)) = (1/2 : ℝ) • (v + bihermQ B v) := by
      rw [map_smul, map_add, QQ, add_comm]
    have hm : bihermQ B ((1/2 : ℝ) • (v - bihermQ B v)) = -((1/2 : ℝ) • (v - bihermQ B v)) := by
      rw [map_smul, map_sub, QQ, ← smul_neg, neg_sub]
    refine ⟨(1/2 : ℝ) • (v + bihermQ B v), (1/2 : ℝ) • (v - bihermQ B v), ?_, hp, hm,
      Im_of_p B _ hp, Im_of_m B _ hm, g_pm B _ _ hp hm⟩
    rw [← smul_add]
    have : v + bihermQ B v + (v - bihermQ B v) = (2 : ℝ) • v := by
      rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  · intro u up um v vp vm hu hv hup hum hvp hvm
    subst hu hv
    have a1 : bihermQ B (B.Iplus up) = B.Iplus up := by rw [Q_Ip, hup]
    have a2 : bihermQ B (B.Iplus um) = -B.Iplus um := by rw [Q_Ip, hum, map_neg]
    have c1 := g_pm B _ _ a1 hvm
    have c2 := g_pm B _ _ hvp a2
    rw [B.g_symm] at c2
    unfold bihermOmegaPlus bihermOmegaMinus
    rw [map_add B.Iminus, Im_of_p B _ hup, Im_of_m B _ hum]
    simp only [LinearMap.add_apply, map_add, map_neg, LinearMap.neg_apply, c1, c2]
    constructor <;> ring
end alg


/-- explicit 3-form -/
def V3 (a b c d : ℝ) : Fin 16 → ℝ :=
  fun m => if m.val = 7 then a else if m.val = 11 then b else if m.val = 13 then c
    else if m.val = 14 then d else 0

lemma wedge_basis (c : Fin 16) (v : Fin 16 → ℝ) (m : Fin 16) :
    wedge4 (basis4 c) v m =
      ∑ b : Fin 16, if (c.val ||| b.val) = m.val then (wedgeSign4 c b : ℝ) * v b else 0 := by
  unfold wedge4
  rw [sum_eq_single c]
  · simp [basis4]
  · intro a _ ha
    simp [basis4, ha]
  · simp

lemma sum_supp (S : Finset (Fin 16)) (P : Fin 16 → Prop) [DecidablePred P] (w v : Fin 16 → ℝ)
    (hv : ∀ b, b ∉ S → v b = 0) :
    (∑ b : Fin 16, if P b then w b * v b else 0) = ∑ b ∈ S, if P b then w b * v b else 0 := by
  symm
  refine sum_subset (subset_univ S) fun b _ hb => ?_
  simp [hv b hb]

lemma pd_const_mul (i : Fin 4) (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  unfold pd
  rw [deriv_const_mul_field']

lemma pd_zero (i : Fin 4) (x : Fin 4 → ℝ) : pd i (fun _ => (0:ℝ)) x = 0 := by
  simp [pd]

lemma pd_V3 (i : Fin 4) (A B C D : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (k : Fin 16) :
    pd i (fun y => V3 (A y) (B y) (C y) (D y) k) x =
      V3 (pd i A x) (pd i B x) (pd i C x) (pd i D x) k := by
  unfold V3
  by_cases h7 : k.val = 7
  · simp [h7]
  by_cases h11 : k.val = 11
  · simp [h11]
  by_cases h13 : k.val = 13
  · simp [h13]
  by_cases h14 : k.val = 14
  · simp [h14]
  simp [h7, h11, h13, h14, pd_zero]

lemma pd_omega (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (i : Fin 4) (x : Fin 4 → ℝ) (k : Fin 16) :
    pd i (fun y => bryantOmega s f1 f2 y k) x =
      if k.val = 3 then pd i f1 x else if k.val = 12 then s * pd i f2 x else 0 := by
  unfold bryantOmega
  by_cases h3 : k.val = 3
  · simp [h3]
  by_cases h12 : k.val = 12
  · simp [h12, pd_const_mul]
  simp [h3, h12, pd_zero]

lemma sum_omega (c m : Fin 16) (p q : ℝ) :
    (∑ b : Fin 16, if (c.val ||| b.val) = m.val then
      (wedgeSign4 c b : ℝ) * (if b.val = 3 then p else if b.val = 12 then q else 0) else 0) =
    (if (c.val ||| 3) = m.val then (wedgeSign4 c 3 : ℝ) * p else 0) +
      (if (c.val ||| 12) = m.val then (wedgeSign4 c 12 : ℝ) * q else 0) := by
  rw [sum_supp {3, 12} _ (fun b => (wedgeSign4 c b : ℝ))
    (fun b => if b.val = 3 then p else if b.val = 12 then q else 0)]
  · rw [sum_pair (by decide)]
    rfl
  · intro b hb
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at hb
    push Not at hb
    have h1 : b.val ≠ 3 := hb.1
    have h2 : b.val ≠ 12 := hb.2
    simp only [h1, h2, if_false]

lemma dOmega (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extD4 (bryantOmega s f1 f2) x = V3 (pd 2 f1 x) (pd 3 f1 x) (s * pd 0 f2 x) (s * pd 1 f2 x) := by
  funext m
  unfold extD4
  simp only [wedge_basis, pd_omega]
  simp only [sum_omega, Fin.sum_univ_four]
  fin_cases m <;> simp [bit4, wedgeSign4, V3]

lemma pull_V3 (s a b c d : ℝ) : pullbackI s (V3 a b c d) = V3 (s * b) (-s * a) d (-c) := by
  funext m
  fin_cases m <;> simp [pullbackI, V3]

lemma bismut_eq (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    bismutH s f1 f2 x =
      V3 (-s * pd 3 f1 x) (s * pd 2 f1 x) (-s * pd 1 f2 x) (s * pd 0 f2 x) := by
  funext m
  simp only [bismutH, dOmega, pull_V3]
  unfold V3
  split_ifs <;> ring

lemma sum_V3 (c m : Fin 16) (p q r t : ℝ) :
    (∑ b : Fin 16, if (c.val ||| b.val) = m.val then
      (wedgeSign4 c b : ℝ) * V3 p q r t b else 0) =
    (if (c.val ||| 7) = m.val then (wedgeSign4 c 7 : ℝ) * p else 0) +
    (if (c.val ||| 11) = m.val then (wedgeSign4 c 11 : ℝ) * q else 0) +
    (if (c.val ||| 13) = m.val then (wedgeSign4 c 13 : ℝ) * r else 0) +
      (if (c.val ||| 14) = m.val then (wedgeSign4 c 14 : ℝ) * t else 0) := by
  rw [sum_supp {7, 11, 13, 14} _ (fun b => (wedgeSign4 c b : ℝ)) (V3 p q r t)]
  · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [V3]
    simp
    ring
  · intro b hb
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at hb
    push Not at hb
    have h1 : b.val ≠ 7 := hb.1
    have h2 : b.val ≠ 11 := hb.2.1
    have h3 : b.val ≠ 13 := hb.2.2.1
    have h4 : b.val ≠ 14 := hb.2.2.2
    simp only [V3, h1, h2, h3, h4, if_false]

lemma dV3 (A B C D : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extD4 (fun y => V3 (A y) (B y) (C y) (D y)) x =
      fun m => if m.val = 15 then -pd 3 A x + pd 2 B x - pd 1 C x + pd 0 D x else 0 := by
  funext m
  unfold extD4
  simp only [wedge_basis, pd_V3, sum_V3, Fin.sum_univ_four]
  fin_cases m <;> simp [bit4, wedgeSign4] <;> ring

lemma sum_omega2 (c m : Fin 16) (u p q : ℝ) :
    (∑ b : Fin 16, if (c.val ||| b.val) = m.val then
      (wedgeSign4 c b : ℝ) * u * (if b.val = 3 then p else if b.val = 12 then q else 0) else 0) =
    (if (c.val ||| 3) = m.val then (wedgeSign4 c 3 : ℝ) * u * p else 0) +
      (if (c.val ||| 12) = m.val then (wedgeSign4 c 12 : ℝ) * u * q else 0) := by
  rw [sum_supp {3, 12} _ (fun b => (wedgeSign4 c b : ℝ) * u)
    (fun b => if b.val = 3 then p else if b.val = 12 then q else 0)]
  · rw [sum_pair (by decide)]
    rfl
  · intro b hb
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at hb
    push Not at hb
    have h1 : b.val ≠ 3 := hb.1
    have h2 : b.val ≠ 12 := hb.2
    simp only [h1, h2, if_false]

lemma wedge_one (α : Fin 16 → ℝ) (hα : IsOneForm4 α) (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    wedge4 α (bryantOmega s f1 f2 x) =
      V3 (α 4 * f1 x) (α 8 * f1 x) (s * α 1 * f2 x) (s * α 2 * f2 x) := by
  funext m
  have e : bryantOmega s f1 f2 x =
      fun b => if b.val = 3 then f1 x else if b.val = 12 then s * f2 x else 0 := rfl
  unfold wedge4
  rw [e]
  simp only [sum_omega2]
  rw [← sum_subset (subset_univ ({1, 2, 4, 8} : Finset (Fin 16)))]
  · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    fin_cases m <;> simp [wedgeSign4, V3] <;> ring
  · intro a _ ha
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha
    push Not at ha
    have h0 : α a = 0 := hα a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
    simp [h0]

lemma V3_iff (a b c d a' b' c' d' : ℝ) :
    V3 a b c d = V3 a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    have h7 := congrFun h 7
    have h11 := congrFun h 11
    have h13 := congrFun h 13
    have h14 := congrFun h 14
    simp [V3] at h7 h11 h13 h14
    exact ⟨h7, h11, h13, h14⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma lee_one (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : IsOneForm4 (bryantLeeForm f1 f2 x) := by
  intro m h1 h2 h4 h8
  simp [bryantLeeForm, h1, h2, h4, h8]

lemma eq_lee_iff (α : Fin 16 → ℝ) (hα : IsOneForm4 α) (f1 f2 : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    α = bryantLeeForm f1 f2 x ↔ α 4 = pd 2 f1 x / f1 x ∧ α 8 = pd 3 f1 x / f1 x ∧
      α 1 = pd 0 f2 x / f2 x ∧ α 2 = pd 1 f2 x / f2 x := by
  constructor
  · rintro rfl
    simp [bryantLeeForm]
  · rintro ⟨h4, h8, h1, h2⟩
    funext m
    by_cases e1 : m.val = 1
    · have : m = 1 := Fin.ext e1
      subst this; simp [bryantLeeForm, h1]
    by_cases e2 : m.val = 2
    · have : m = 2 := Fin.ext e2
      subst this; simp [bryantLeeForm, h2]
    by_cases e4 : m.val = 4
    · have : m = 4 := Fin.ext e4
      subst this; simp [bryantLeeForm, h4]
    by_cases e8 : m.val = 8
    · have : m = 8 := Fin.ext e8
      subst this; simp [bryantLeeForm, h8]
    rw [hα m e1 e2 e4 e8, lee_one f1 f2 x m e1 e2 e4 e8]

theorem lee_iff (f1 f2 : (Fin 4 → ℝ) → ℝ) (hf : ∀ x : Fin 4 → ℝ, 0 < f1 x ∧ 0 < f2 x)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (x : Fin 4 → ℝ) (α : Fin 16 → ℝ) (hα : IsOneForm4 α) :
    wedge4 α (bryantOmega s f1 f2 x) = extD4 (bryantOmega s f1 f2) x ↔
      α = bryantLeeForm f1 f2 x := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h1 := (hf x).1.ne'
  have h2 := (hf x).2.ne'
  rw [wedge_one α hα, dOmega, V3_iff, eq_lee_iff α hα, eq_div_iff h1, eq_div_iff h1,
    eq_div_iff h2, eq_div_iff h2, mul_assoc s, mul_assoc s, mul_right_inj' hs0,
    mul_right_inj' hs0]

theorem dH (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extD4 (bismutH 1 f1 f2) x =
      (fun m => if m.val = 15 then
        pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x
      else 0) := by
  have e : bismutH 1 f1 f2 = fun y =>
      V3 (-1 * pd 3 f1 y) (1 * pd 2 f1 y) (-1 * pd 1 f2 y) (1 * pd 0 f2 y) := by
    funext y; rw [bismut_eq]
  rw [e, dV3, pd_const_mul, pd_const_mul, pd_const_mul, pd_const_mul]
  funext m
  split_ifs <;> ring

lemma pd2_F1 : pd 2 torusF1 = fun y => -Real.sin (y 2) := by
  funext y
  simp only [pd, torusF1, Function.update_self]
  have := ((Real.hasDerivAt_cos (y 2)).const_add 2).deriv
  exact this

lemma pd3_F1 : pd 3 torusF1 = fun _ => 0 := by
  funext y
  have : (fun t : ℝ => torusF1 (Function.update y 3 t)) = fun _ => torusF1 y := by
    funext t
    simp [torusF1, Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]
  simp only [pd, this, deriv_const]

lemma pd22_F1 (x : Fin 4 → ℝ) : pd 2 (pd 2 torusF1) x = -Real.cos (x 2) := by
  rw [pd2_F1]
  simp only [pd, Function.update_self]
  have := (Real.hasDerivAt_sin (x 2)).neg.deriv
  exact this

lemma pd_F2 (i : Fin 4) : pd i torusF2 = fun _ => 0 := by
  funext y
  simp [pd, torusF2]

theorem part3 :
    ((∀ x : Fin 4 → ℝ, 0 < torusF1 x ∧ 0 < torusF2 x) ∧
      (∀ (x : Fin 4 → ℝ) (k : Fin 4 → ℤ),
        torusF1 (fun i => x i + (k i : ℝ) * (2 * Real.pi)) = torusF1 x ∧
        torusF2 (fun i => x i + (k i : ℝ) * (2 * Real.pi)) = torusF2 x) ∧
      (∃ x : Fin 4 → ℝ, bryantLeeForm torusF1 torusF2 x ≠ 0) ∧
      (∃ x : Fin 4 → ℝ, extD4 (bismutH 1 torusF1 torusF2) x ≠ 0)) := by
  refine ⟨fun x => ⟨?_, by simp [torusF2]⟩, fun x k => ⟨?_, rfl⟩, ⟨fun _ => Real.pi / 2, ?_⟩,
    ⟨0, ?_⟩⟩
  · have := Real.neg_one_le_cos (x 2)
    simp only [torusF1]; linarith
  · simp only [torusF1, Real.cos_add_int_mul_two_pi]
  · intro h
    have h4 := congrFun h 4
    simp [bryantLeeForm, pd2_F1, torusF1] at h4
  · intro h
    have h15 := congrFun (h.symm ▸ dH torusF1 torusF2 0) 15
    simp [pd22_F1, pd3_F1, pd_F2, pd_zero] at h15

theorem final : type_of% @OMA.S_mo_473909.main := by
  refine ⟨fun V _ _ B => part1 B, fun f1 f2 hf => ⟨lee_one f1 f2, lee_iff f1 f2 hf,
    fun x => ?_, fun x => ⟨dH f1 f2 x, ?_⟩⟩, part3⟩
  · rw [bismut_eq, bismut_eq]
    funext m
    simp only [V3, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> ring
  · rw [dH]
    constructor
    · intro h
      simpa using congrFun h 15
    · intro h
      funext m
      split_ifs <;> simp [h]

end OMA.X170w5C

theorem OMA.solution : type_of% @OMA.S_mo_473909.main := OMA.X170w5C.final
