import OMAStatements.S_mo_230263
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

noncomputable section

namespace OMA

open OMA.S_mo_230263

/-! ### Helper lemmas on `ksign`, degrees, and `Finsupp.sum` -/

private lemma ksign_zero : ksign 0 = 1 := by simp [ksign]
private lemma ksign_one : ksign 1 = -1 := by simp [ksign]

private lemma ksign_add (a b : Nat) : ksign (a + b) = ksign a * ksign b := by
  simp only [ksign]
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

private lemma ksign_succ (a : Nat) : ksign (a + 1) = -ksign a := by
  rw [ksign_add, ksign_one]; ring

private lemma ksign_mul_self (a : Nat) : ksign a * ksign a = 1 := by
  simp only [ksign]; split_ifs <;> norm_num

private lemma ksign_even {n : Nat} (h : n % 2 = 0) : ksign n = 1 := by
  simp [ksign, h]

private lemma ksign_odd {n : Nat} (h : n % 2 = 1) : ksign n = -1 := by
  simp [ksign, h]

private lemma sdeg_mul_eq (A : AugCDGA) {a b u : A.I} (h : A.mul a b u ≠ 0) :
    sdeg A u = sdeg A a + sdeg A b + 1 := by
  have hd := A.mul_deg a b u h
  have ha := A.deg_pos a
  have hb := A.deg_pos b
  have hu := A.deg_pos u
  unfold sdeg; omega

private lemma sdeg_d_eq (A : AugCDGA) {a a' : A.I} (h : A.d a a' ≠ 0) :
    sdeg A a' = sdeg A a + 1 := by
  have hd := A.d_deg a a' h
  have ha := A.deg_pos a
  have ha' := A.deg_pos a'
  unfold sdeg; omega

private lemma wdeg_append (A : AugCDGA) (u v : List A.I) :
    wdeg A (u ++ v) = wdeg A u + wdeg A v := by
  induction u with
  | nil => simp [wdeg]
  | cons a u ih => simp [wdeg, ih, Nat.add_assoc]

private lemma wdeg_snoc (A : AugCDGA) (u : List A.I) (a : A.I) :
    wdeg A (u ++ [a]) = wdeg A u + sdeg A a := by
  rw [wdeg_append]; simp [wdeg]

private lemma sum_congr_support {α M : Type*} [AddCommMonoid M]
    (f : α →₀ ℚ) (g₁ g₂ : α → ℚ → M)
    (h : ∀ a, f a ≠ 0 → g₁ a (f a) = g₂ a (f a)) :
    f.sum g₁ = f.sum g₂ := by
  apply Finset.sum_congr rfl
  intro a ha
  exact h a (Finsupp.mem_support_iff.mp ha)

private lemma map_finsupp_sum {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (φ : M → N) (h0 : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (f : α →₀ ℚ) (g : α → ℚ → M) :
    φ (f.sum g) = f.sum (fun a c => φ (g a c)) := by
  classical
  unfold Finsupp.sum
  induction f.support using Finset.induction_on with
  | empty => simp [h0]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hadd, ih]

private lemma smul_finsupp_sum {α M : Type*} [AddCommMonoid M] [Module ℚ M]
    (c : ℚ) (f : α →₀ ℚ) (g : α → ℚ → M) :
    c • f.sum g = f.sum (fun a b => c • g a b) :=
  map_finsupp_sum (c • ·) (smul_zero c) (smul_add c) f g

private lemma neg_finsupp_sum {α M : Type*} [AddCommGroup M]
    (f : α →₀ ℚ) (g : α → ℚ → M) :
    -(f.sum g) = f.sum (fun a c => -g a c) :=
  map_finsupp_sum (- ·) neg_zero neg_add f g

/-! ### Linearity of bar operators -/

private lemma consBar_zero (A : AugCDGA) (a : A.I) : consBar A a 0 = 0 := by simp [consBar]
private lemma consBar_single (A : AugCDGA) (a : A.I) (w : List A.I) (c : ℚ) :
    consBar A a (Finsupp.single w c) = Finsupp.single (a :: w) c := by simp [consBar]
private lemma consBar_add (A : AugCDGA) (a : A.I) (x y : BarMod A) :
    consBar A a (x + y) = consBar A a x + consBar A a y := by
  unfold consBar
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])
private lemma consBar_neg (A : AugCDGA) (a : A.I) (x : BarMod A) :
    consBar A a (-x) = -consBar A a x := by
  have h : consBar A a (-x) + consBar A a x = 0 := by rw [← consBar_add, neg_add_cancel, consBar_zero]
  exact eq_neg_of_add_eq_zero_left h
private lemma consBar_smul (A : AugCDGA) (a : A.I) (c : ℚ) (x : BarMod A) :
    consBar A a (c • x) = c • consBar A a x := by
  unfold consBar
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro w _; rw [Finsupp.smul_single, smul_eq_mul]
private lemma consBar_sum {α : Type*} (A : AugCDGA) (a : A.I)
    (f : α →₀ ℚ) (g : α → ℚ → BarMod A) :
    consBar A a (f.sum g) = f.sum (fun i c => consBar A a (g i c)) :=
  map_finsupp_sum (consBar A a) (consBar_zero A a) (consBar_add A a) f g

private lemma snocBar_zero (A : AugCDGA) (a : A.I) : snocBar A 0 a = 0 := by simp [snocBar]
private lemma snocBar_single (A : AugCDGA) (w : List A.I) (c : ℚ) (a : A.I) :
    snocBar A (Finsupp.single w c) a = Finsupp.single (w ++ [a]) c := by simp [snocBar]
private lemma snocBar_add (A : AugCDGA) (x y : BarMod A) (a : A.I) :
    snocBar A (x + y) a = snocBar A x a + snocBar A y a := by
  unfold snocBar
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])
private lemma snocBar_neg (A : AugCDGA) (x : BarMod A) (a : A.I) :
    snocBar A (-x) a = -snocBar A x a := by
  have h : snocBar A (-x) a + snocBar A x a = 0 := by rw [← snocBar_add, neg_add_cancel, snocBar_zero]
  exact eq_neg_of_add_eq_zero_left h
private lemma snocBar_smul (A : AugCDGA) (c : ℚ) (x : BarMod A) (a : A.I) :
    snocBar A (c • x) a = c • snocBar A x a := by
  unfold snocBar
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro w _; rw [Finsupp.smul_single, smul_eq_mul]
private lemma snocBar_sum {α : Type*} (A : AugCDGA) (f : α →₀ ℚ) (g : α → ℚ → BarMod A) (a : A.I) :
    snocBar A (f.sum g) a = f.sum (fun i c => snocBar A (g i c) a) :=
  map_finsupp_sum (fun x => snocBar A x a) (snocBar_zero A a) (fun x y => snocBar_add A x y a) f g

private lemma consBar_snocBar (A : AugCDGA) (a : A.I) (x : BarMod A) (b : A.I) :
    consBar A a (snocBar A x b) = snocBar A (consBar A a x) b := by
  induction x using Finsupp.induction_linear with
  | zero => simp [consBar_zero, snocBar_zero]
  | add x y ihx ihy => rw [snocBar_add, consBar_add, consBar_add, snocBar_add, ihx, ihy]
  | single w c => simp [consBar_single, snocBar_single]

private def barD1 (A : AugCDGA) (x : BarMod A) : BarMod A :=
  x.sum (fun w c => c • barD1Word A w)

private def barD2 (A : AugCDGA) (x : BarMod A) : BarMod A :=
  x.sum (fun w c => c • barD2Word A w)

private lemma barD1_zero (A : AugCDGA) : barD1 A 0 = 0 := by simp [barD1]
private lemma barD1_single (A : AugCDGA) (w : List A.I) (c : ℚ) :
    barD1 A (Finsupp.single w c) = c • barD1Word A w := by simp [barD1]
private lemma barD1_add (A : AugCDGA) (x y : BarMod A) :
    barD1 A (x + y) = barD1 A x + barD1 A y := by
  unfold barD1
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])
private lemma barD1_neg (A : AugCDGA) (x : BarMod A) : barD1 A (-x) = -barD1 A x := by
  have h : barD1 A (-x) + barD1 A x = 0 := by rw [← barD1_add, neg_add_cancel, barD1_zero]
  exact eq_neg_of_add_eq_zero_left h
private lemma barD1_smul (A : AugCDGA) (c : ℚ) (x : BarMod A) :
    barD1 A (c • x) = c • barD1 A x := by
  unfold barD1
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro w _; rw [smul_eq_mul, smul_smul]
private lemma barD1_sum {α : Type*} (A : AugCDGA) (f : α →₀ ℚ) (g : α → ℚ → BarMod A) :
    barD1 A (f.sum g) = f.sum (fun i c => barD1 A (g i c)) :=
  map_finsupp_sum (barD1 A) (barD1_zero A) (barD1_add A) f g

private lemma barD2_zero (A : AugCDGA) : barD2 A 0 = 0 := by simp [barD2]
private lemma barD2_single (A : AugCDGA) (w : List A.I) (c : ℚ) :
    barD2 A (Finsupp.single w c) = c • barD2Word A w := by simp [barD2]
private lemma barD2_add (A : AugCDGA) (x y : BarMod A) :
    barD2 A (x + y) = barD2 A x + barD2 A y := by
  unfold barD2
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])
private lemma barD2_neg (A : AugCDGA) (x : BarMod A) : barD2 A (-x) = -barD2 A x := by
  have h : barD2 A (-x) + barD2 A x = 0 := by rw [← barD2_add, neg_add_cancel, barD2_zero]
  exact eq_neg_of_add_eq_zero_left h
private lemma barD2_smul (A : AugCDGA) (c : ℚ) (x : BarMod A) :
    barD2 A (c • x) = c • barD2 A x := by
  unfold barD2
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro w _; rw [smul_eq_mul, smul_smul]
private lemma barD2_sum {α : Type*} (A : AugCDGA) (f : α →₀ ℚ) (g : α → ℚ → BarMod A) :
    barD2 A (f.sum g) = f.sum (fun i c => barD2 A (g i c)) :=
  map_finsupp_sum (barD2 A) (barD2_zero A) (barD2_add A) f g

private lemma barD_eq_add (A : AugCDGA) (x : BarMod A) : barD A x = barD1 A x + barD2 A x := by
  unfold barD barD1 barD2 barDWord Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro w _; dsimp only; rw [smul_add]

private lemma barD_zero (A : AugCDGA) : barD A 0 = 0 := by simp [barD]
private lemma barD_single (A : AugCDGA) (w : List A.I) (c : ℚ) :
    barD A (Finsupp.single w c) = c • barDWord A w := by simp [barD]
private lemma barD_add (A : AugCDGA) (x y : BarMod A) :
    barD A (x + y) = barD A x + barD A y := by
  rw [barD_eq_add, barD_eq_add, barD_eq_add, barD1_add, barD2_add]; abel
private lemma barD_smul (A : AugCDGA) (c : ℚ) (x : BarMod A) :
    barD A (c • x) = c • barD A x := by
  rw [barD_eq_add, barD_eq_add, barD1_smul, barD2_smul, smul_add]
private lemma barD_sum {α : Type*} (A : AugCDGA) (f : α →₀ ℚ) (g : α → ℚ → BarMod A) :
    barD A (f.sum g) = f.sum (fun i c => barD A (g i c)) :=
  map_finsupp_sum (barD A) (barD_zero A) (barD_add A) f g

private lemma barSh_zero_left (A : AugCDGA) (y : BarMod A) : barSh A 0 y = 0 := by simp [barSh]
private lemma barSh_zero_right (A : AugCDGA) (x : BarMod A) : barSh A x 0 = 0 := by simp [barSh]
private lemma barSh_single (A : AugCDGA) (u v : List A.I) (c₁ c₂ : ℚ) :
    barSh A (Finsupp.single u c₁) (Finsupp.single v c₂) = (c₁ * c₂) • barShWord A u v := by
  simp [barSh]
private lemma barSh_add_left (A : AugCDGA) (x₁ x₂ y : BarMod A) :
    barSh A (x₁ + x₂) y = barSh A x₁ y + barSh A x₂ y := by
  unfold barSh
  apply Finsupp.sum_add_index'
  · intro _; simp
  · intro u c₁ c₂
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; dsimp only; rw [add_mul, add_smul]
private lemma barSh_add_right (A : AugCDGA) (x y₁ y₂ : BarMod A) :
    barSh A x (y₁ + y₂) = barSh A x y₁ + barSh A x y₂ := by
  unfold barSh Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  change (y₁ + y₂).sum (fun v c₂ => (x u * c₂) • barShWord A u v) =
    y₁.sum (fun v c₂ => (x u * c₂) • barShWord A u v) +
      y₂.sum (fun v c₂ => (x u * c₂) • barShWord A u v)
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, add_smul])
private lemma barSh_neg_left (A : AugCDGA) (x y : BarMod A) : barSh A (-x) y = -barSh A x y := by
  have h : barSh A (-x) y + barSh A x y = 0 := by rw [← barSh_add_left, neg_add_cancel, barSh_zero_left]
  exact eq_neg_of_add_eq_zero_left h
private lemma barSh_neg_right (A : AugCDGA) (x y : BarMod A) : barSh A x (-y) = -barSh A x y := by
  have h : barSh A x (-y) + barSh A x y = 0 := by rw [← barSh_add_right, neg_add_cancel, barSh_zero_right]
  exact eq_neg_of_add_eq_zero_left h
private lemma barSh_smul_left (A : AugCDGA) (c : ℚ) (x y : BarMod A) :
    barSh A (c • x) y = c • barSh A x y := by
  unfold barSh
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro u _
  rw [smul_finsupp_sum]
  apply sum_congr_support; intro v _; rw [smul_eq_mul, smul_smul, mul_assoc]
private lemma barSh_smul_right (A : AugCDGA) (c : ℚ) (x y : BarMod A) :
    barSh A x (c • y) = c • barSh A x y := by
  unfold barSh
  rw [smul_finsupp_sum]
  apply sum_congr_support; intro u _
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro v _; rw [smul_eq_mul, smul_smul]; congr 1; ring
private lemma barSh_sum_left {α : Type*} (A : AugCDGA) (f : α →₀ ℚ) (g : α → ℚ → BarMod A) (y : BarMod A) :
    barSh A (f.sum g) y = f.sum (fun i c => barSh A (g i c) y) :=
  map_finsupp_sum (fun x => barSh A x y) (barSh_zero_left A y) (fun x₁ x₂ => barSh_add_left A x₁ x₂ y) f g
private lemma barSh_sum_right {α : Type*} (A : AugCDGA) (x : BarMod A) (f : α →₀ ℚ) (g : α → ℚ → BarMod A) :
    barSh A x (f.sum g) = f.sum (fun i c => barSh A x (g i c)) :=
  map_finsupp_sum (fun y => barSh A x y) (barSh_zero_right A x) (fun y₁ y₂ => barSh_add_right A x y₁ y₂) f g

private lemma barDelta_zero (A : AugCDGA) : barDelta A 0 = 0 := by simp [barDelta]
private lemma barDelta_single (A : AugCDGA) (w : List A.I) (c : ℚ) :
    barDelta A (Finsupp.single w c) = c • barDeltaWord A w := by simp [barDelta]
private lemma barDelta_add (A : AugCDGA) (x y : BarMod A) :
    barDelta A (x + y) = barDelta A x + barDelta A y := by
  unfold barDelta
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])
private lemma barDelta_neg (A : AugCDGA) (x : BarMod A) : barDelta A (-x) = -barDelta A x := by
  have h : barDelta A (-x) + barDelta A x = 0 := by rw [← barDelta_add, neg_add_cancel, barDelta_zero]
  exact eq_neg_of_add_eq_zero_left h
private lemma barDelta_smul (A : AugCDGA) (c : ℚ) (x : BarMod A) :
    barDelta A (c • x) = c • barDelta A x := by
  unfold barDelta
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro w _; rw [smul_eq_mul, smul_smul]
private lemma barDelta_sum {α : Type*} (A : AugCDGA) (f : α →₀ ℚ) (g : α → ℚ → BarMod A) :
    barDelta A (f.sum g) = f.sum (fun i c => barDelta A (g i c)) :=
  map_finsupp_sum (barDelta A) (barDelta_zero A) (barDelta_add A) f g

private lemma barTensorD_zero (A : AugCDGA) : barTensorD A 0 = 0 := by simp [barTensorD]
private lemma barTensorD_add (A : AugCDGA) (t₁ t₂ : BarTensor A) :
    barTensorD A (t₁ + t₂) = barTensorD A t₁ + barTensorD A t₂ := by
  unfold barTensorD
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])
private lemma barTensorD_smul (A : AugCDGA) (c : ℚ) (t : BarTensor A) :
    barTensorD A (c • t) = c • barTensorD A t := by
  unfold barTensorD
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro p _; rw [smul_eq_mul, smul_smul]
private lemma barTensorD_single (A : AugCDGA) (u v : List A.I) (c : ℚ) :
    barTensorD A (Finsupp.single (u, v) c) =
      c • ((barDWord A u).sum (fun u' c₁ => Finsupp.single (u', v) c₁) +
        ksign (wdeg A u) • (barDWord A v).sum (fun v' c₂ => Finsupp.single (u, v') c₂)) := by
  simp [barTensorD]
private lemma barTensorD_sum {α : Type*} (A : AugCDGA) (f : α →₀ ℚ) (g : α → ℚ → BarTensor A) :
    barTensorD A (f.sum g) = f.sum (fun i c => barTensorD A (g i c)) :=
  map_finsupp_sum (barTensorD A) (barTensorD_zero A) (barTensorD_add A) f g

private lemma barTensorSh_zero_left (A : AugCDGA) (t : BarTensor A) : barTensorSh A 0 t = 0 := by
  simp [barTensorSh]
private lemma barTensorSh_zero_right (A : AugCDGA) (t : BarTensor A) : barTensorSh A t 0 = 0 := by
  simp [barTensorSh]
private lemma barTensorSh_add_left (A : AugCDGA) (t₁ t₂ s : BarTensor A) :
    barTensorSh A (t₁ + t₂) s = barTensorSh A t₁ s + barTensorSh A t₂ s := by
  unfold barTensorSh
  apply Finsupp.sum_add_index'
  · intro _; simp
  · intro p c₁ c₂
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    dsimp only
    have hcoeff : (c₁ + c₂) * s q * ksign (wdeg A p.2 * wdeg A q.1) =
        c₁ * s q * ksign (wdeg A p.2 * wdeg A q.1) + c₂ * s q * ksign (wdeg A p.2 * wdeg A q.1) := by ring
    rw [hcoeff, add_smul]
private lemma barTensorSh_add_right (A : AugCDGA) (t s₁ s₂ : BarTensor A) :
    barTensorSh A t (s₁ + s₂) = barTensorSh A t s₁ + barTensorSh A t s₂ := by
  unfold barTensorSh
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  apply Finsupp.sum_add_index'
  · intro _; simp
  · intro q c₁ c₂
    have hcoeff : t p * (c₁ + c₂) * ksign (wdeg A p.2 * wdeg A q.1) =
        t p * c₁ * ksign (wdeg A p.2 * wdeg A q.1) + t p * c₂ * ksign (wdeg A p.2 * wdeg A q.1) := by ring
    rw [hcoeff, add_smul]
private lemma barTensorSh_smul_left (A : AugCDGA) (c : ℚ) (t s : BarTensor A) :
    barTensorSh A (c • t) s = c • barTensorSh A t s := by
  unfold barTensorSh
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro p _
  rw [smul_finsupp_sum]
  apply sum_congr_support; intro q _
  rw [smul_smul]; congr 1; ring
private lemma barTensorSh_smul_right (A : AugCDGA) (c : ℚ) (t s : BarTensor A) :
    barTensorSh A t (c • s) = c • barTensorSh A t s := by
  unfold barTensorSh
  rw [smul_finsupp_sum]
  apply sum_congr_support; intro p _
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro q _
  rw [smul_smul]; congr 1; ring
private lemma barTensorSh_sum_left {α : Type*} (A : AugCDGA) (f : α →₀ ℚ) (g : α → ℚ → BarTensor A) (s : BarTensor A) :
    barTensorSh A (f.sum g) s = f.sum (fun i c => barTensorSh A (g i c) s) :=
  map_finsupp_sum (fun t => barTensorSh A t s) (barTensorSh_zero_left A s) (fun t₁ t₂ => barTensorSh_add_left A t₁ t₂ s) f g
private lemma barTensorSh_sum_right {α : Type*} (A : AugCDGA) (t : BarTensor A) (f : α →₀ ℚ) (g : α → ℚ → BarTensor A) :
    barTensorSh A t (f.sum g) = f.sum (fun i c => barTensorSh A t (g i c)) :=
  map_finsupp_sum (fun s => barTensorSh A t s) (barTensorSh_zero_right A t) (fun s₁ s₂ => barTensorSh_add_right A t s₁ s₂) f g

private lemma barS_single (A : AugCDGA) (w : List A.I) (c : ℚ) :
    barS A (Finsupp.single w c) = c • barSWord A w := by simp [barS]

/-! ### Part 1(1): `barD A (barD A x) = 0` -/

private lemma barD1_consBar (A : AugCDGA) (a : A.I) (x : BarMod A) :
    barD1 A (consBar A a x) =
      -(A.d a).sum (fun a' c => c • consBar A a' x) +
        ksign (sdeg A a) • consBar A a (barD1 A x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [consBar_zero, barD1_zero]
  | add x y ihx ihy =>
    rw [consBar_add, barD1_add, ihx, ihy, barD1_add, consBar_add, smul_add]
    have hsum : (A.d a).sum (fun a' c => c • consBar A a' (x + y)) =
        (A.d a).sum (fun a' c => c • consBar A a' x) +
          (A.d a).sum (fun a' c => c • consBar A a' y) := by
      unfold Finsupp.sum
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a' _; dsimp only; rw [consBar_add, smul_add]
    rw [hsum]; abel
  | single w c =>
    rw [consBar_single, barD1_single, barD1_single, consBar_smul, smul_comm (ksign (sdeg A a)) c]
    simp only [barD1Word, smul_add, smul_neg]
    congr 1; congr 1
    rw [smul_finsupp_sum]
    apply sum_congr_support; intro a' _
    simp only [consBar_single, Finsupp.smul_single, smul_eq_mul, mul_comm]

private lemma barD1_barD1Word (A : AugCDGA) (w : List A.I) :
    barD1 A (barD1Word A w) = 0 := by
  induction w with
  | nil => simp [barD1Word, barD1_zero]
  | cons a w ih =>
    simp only [barD1Word]
    rw [barD1_add, barD1_neg, barD1_smul, barD1_consBar, ih, consBar_zero, smul_zero, add_zero]
    rw [barD1_sum]
    have hterm : (A.d a).sum (fun a' c => barD1 A (Finsupp.single (a' :: w) c)) =
        -((A.d a).sum (fun a' c => c • (A.d a').sum (fun a'' c' => Finsupp.single (a'' :: w) c'))) +
          (A.d a).sum (fun a' c => (c * ksign (sdeg A a')) • consBar A a' (barD1Word A w)) := by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a' _
      rw [barD1_single]; simp only [barD1Word, smul_add, smul_neg, smul_smul]
    rw [hterm]
    have hdsq : (A.d a).sum (fun a' c => c • (A.d a').sum (fun a'' c' => Finsupp.single (a'' :: w) c')) = 0 := by
      have h0 : ((A.d a).sum (fun a' c => c • A.d a')).sum (fun a'' c' => Finsupp.single (a'' :: w) c') = 0 := by
        rw [A.d_sq a]; simp
      rw [← h0, Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
      apply sum_congr_support; intro a' _
      rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
      apply sum_congr_support; intro a'' _; rw [Finsupp.smul_single, smul_eq_mul]
    rw [hdsq, neg_zero, zero_add]
    have hcross : (A.d a).sum (fun a' c => (c * ksign (sdeg A a')) • consBar A a' (barD1Word A w)) =
        -(ksign (sdeg A a) • (A.d a).sum (fun a' c => c • consBar A a' (barD1Word A w))) := by
      rw [smul_finsupp_sum, neg_finsupp_sum]
      apply sum_congr_support; intro a' ha'
      have hdeg := sdeg_d_eq A ha'
      rw [hdeg, ksign_succ, smul_smul]
      have hcoeff : A.d a a' * -ksign (sdeg A a) = -(ksign (sdeg A a) * A.d a a') := by ring
      rw [hcoeff, neg_smul]
    rw [hcross, neg_neg, smul_neg, add_neg_cancel]

private def headMul (A : AugCDGA) (a : A.I) (x : BarMod A) : BarMod A :=
  x.sum (fun w c => match w with
    | [] => 0
    | b :: w' => c • (A.mul a b).sum (fun u d => Finsupp.single (u :: w') d))

private lemma headMul_zero (A : AugCDGA) (a : A.I) : headMul A a 0 = 0 := by simp [headMul]
private lemma headMul_single_nil (A : AugCDGA) (a : A.I) (c : ℚ) :
    headMul A a (Finsupp.single [] c) = 0 := by simp [headMul]
private lemma headMul_single_cons (A : AugCDGA) (a b : A.I) (w : List A.I) (c : ℚ) :
    headMul A a (Finsupp.single (b :: w) c) =
      c • (A.mul a b).sum (fun u d => Finsupp.single (u :: w) d) := by simp [headMul]
private lemma headMul_add (A : AugCDGA) (a : A.I) (x y : BarMod A) :
    headMul A a (x + y) = headMul A a x + headMul A a y := by
  unfold headMul
  apply Finsupp.sum_add_index'
  · intro w; cases w <;> simp
  · intro w c₁ c₂; cases w <;> simp [add_smul]
private lemma headMul_neg (A : AugCDGA) (a : A.I) (x : BarMod A) :
    headMul A a (-x) = -headMul A a x := by
  have h : headMul A a (-x) + headMul A a x = 0 := by rw [← headMul_add, neg_add_cancel, headMul_zero]
  exact eq_neg_of_add_eq_zero_left h
private lemma headMul_smul (A : AugCDGA) (a : A.I) (c : ℚ) (x : BarMod A) :
    headMul A a (c • x) = c • headMul A a x := by
  unfold headMul
  rw [Finsupp.sum_smul_index' (fun w => by cases w <;> simp), smul_finsupp_sum]
  apply sum_congr_support; intro w _; cases w <;> simp [smul_eq_mul, smul_smul]
private lemma headMul_sum {α : Type*} (A : AugCDGA) (a : A.I)
    (f : α →₀ ℚ) (g : α → ℚ → BarMod A) :
    headMul A a (f.sum g) = f.sum (fun i c => headMul A a (g i c)) :=
  map_finsupp_sum (headMul A a) (headMul_zero A a) (headMul_add A a) f g

private lemma headMul_consBar (A : AugCDGA) (a b : A.I) (x : BarMod A) :
    headMul A a (consBar A b x) = (A.mul a b).sum (fun u c => c • consBar A u x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [consBar_zero, headMul_zero]
  | add x y ihx ihy =>
    rw [consBar_add, headMul_add, ihx, ihy]
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _; dsimp only; rw [consBar_add, smul_add]
  | single w c =>
    rw [consBar_single, headMul_single_cons, smul_finsupp_sum]
    apply sum_congr_support; intro u _
    simp only [consBar_single, Finsupp.smul_single, smul_eq_mul, mul_comm]

private lemma barD2_consBar (A : AugCDGA) (a : A.I) (x : BarMod A) :
    barD2 A (consBar A a x) =
      ksign (sdeg A a) • headMul A a x + ksign (sdeg A a) • consBar A a (barD2 A x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [consBar_zero, barD2_zero, headMul_zero]
  | add x y ihx ihy =>
    rw [consBar_add, barD2_add, ihx, ihy, headMul_add, barD2_add, consBar_add, smul_add, smul_add]
    abel
  | single w c =>
    cases w with
    | nil =>
      rw [consBar_single, barD2_single, headMul_single_nil, barD2_single]
      simp [barD2Word, consBar_zero]
    | cons b w' =>
      rw [consBar_single, barD2_single, headMul_single_cons, barD2_single, consBar_smul]
      simp only [barD2Word, smul_add, smul_smul, mul_comm c (ksign (sdeg A a))]

private lemma barD2_barD2Word (A : AugCDGA) (w : List A.I) :
    barD2 A (barD2Word A w) = 0 := by
  induction w with
  | nil => simp [barD2Word, barD2_zero]
  | cons a w ih =>
    cases w with
    | nil => simp [barD2Word, barD2_zero]
    | cons b w' =>
      simp only [barD2Word]
      rw [barD2_add, barD2_smul, barD2_smul, barD2_consBar, ih, consBar_zero, smul_zero, add_zero]
      rw [smul_smul, ksign_mul_self, one_smul, barD2_sum]
      cases w' with
      | nil =>
        have h1 : (A.mul a b).sum (fun u c => barD2 A (Finsupp.single [u] c)) = 0 := by
          unfold Finsupp.sum
          apply Finset.sum_eq_zero; intro u _
          dsimp only; rw [barD2_single]; simp [barD2Word]
        rw [h1, smul_zero, zero_add]
        simp [barD2Word, headMul_zero]
      | cons c w'' =>
        have hL : ksign (sdeg A a) •
            (A.mul a b).sum (fun u d => barD2 A (Finsupp.single (u :: c :: w'') d)) =
            -(ksign (sdeg A b) •
              ((A.mul a b).sum (fun u d => d • A.mul u c)).sum (fun v e => Finsupp.single (v :: w'') e)) -
            ksign (sdeg A b) •
              (A.mul a b).sum (fun u d => d • consBar A u (barD2Word A (c :: w''))) := by
          rw [smul_finsupp_sum]
          have hsub :
              (A.mul a b).sum (fun u d => ksign (sdeg A a) • barD2 A (Finsupp.single (u :: c :: w'') d)) =
              (A.mul a b).sum (fun u d =>
                -(ksign (sdeg A b) • (d • (A.mul u c).sum (fun v e => Finsupp.single (v :: w'') e))) -
                  ksign (sdeg A b) • (d • consBar A u (barD2Word A (c :: w'')))) := by
            apply sum_congr_support; intro u hu
            rw [barD2_single]
            simp only [barD2Word, smul_add, smul_smul]
            have hdeg := sdeg_mul_eq A hu
            have hsign : ksign (sdeg A a) * (A.mul a b u * ksign (sdeg A u)) =
                -(ksign (sdeg A b) * A.mul a b u) := by
              rw [hdeg, ksign_succ, ksign_add]
              have hsq := ksign_mul_self (sdeg A a)
              calc
                ksign (sdeg A a) * (A.mul a b u * -(ksign (sdeg A a) * ksign (sdeg A b)))
                    = -(ksign (sdeg A a) * ksign (sdeg A a)) * (ksign (sdeg A b) * A.mul a b u) := by ring
                _ = -(1) * (ksign (sdeg A b) * A.mul a b u) := by rw [hsq]
                _ = -(ksign (sdeg A b) * A.mul a b u) := by ring
            rw [hsign, neg_smul, neg_smul, ← sub_eq_add_neg]
          rw [hsub]
          have hsplit :
              (A.mul a b).sum (fun u d =>
                -(ksign (sdeg A b) • (d • (A.mul u c).sum (fun v e => Finsupp.single (v :: w'') e))) -
                  ksign (sdeg A b) • (d • consBar A u (barD2Word A (c :: w'')))) =
              -(ksign (sdeg A b) •
                (A.mul a b).sum (fun u d => d • (A.mul u c).sum (fun v e => Finsupp.single (v :: w'') e))) -
              ksign (sdeg A b) •
                (A.mul a b).sum (fun u d => d • consBar A u (barD2Word A (c :: w''))) := by
            rw [smul_finsupp_sum, smul_finsupp_sum]
            unfold Finsupp.sum
            rw [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          rw [hsplit]
          congr 3
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
          apply sum_congr_support; intro u _
          rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
          apply sum_congr_support; intro v _; rw [Finsupp.smul_single, smul_eq_mul]
        have hR : headMul A a (barD2Word A (b :: c :: w'')) =
            ksign (sdeg A b) •
              ((A.mul b c).sum (fun v e => e • A.mul a v)).sum (fun v' e' => Finsupp.single (v' :: w'') e') +
            ksign (sdeg A b) •
              (A.mul a b).sum (fun u d => d • consBar A u (barD2Word A (c :: w''))) := by
          simp only [barD2Word]
          rw [headMul_add, headMul_smul, headMul_smul, headMul_consBar, headMul_sum]
          congr 2
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
          apply sum_congr_support; intro v _
          rw [headMul_single_cons, Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
          apply sum_congr_support; intro v' _; rw [Finsupp.smul_single, smul_eq_mul]
        rw [hL, hR, A.mul_assoc a b c]; abel

private lemma barD1_barD2Word_add (A : AugCDGA) (w : List A.I) :
    barD1 A (barD2Word A w) + barD2 A (barD1Word A w) = 0 := by
  induction w with
  | nil => simp [barD1Word, barD2Word, barD1_zero, barD2_zero]
  | cons a w ih =>
    cases w with
    | nil =>
      simp only [barD2Word, barD1Word, barD1_zero, zero_add, consBar_zero, smul_zero, add_zero]
      rw [barD2_neg, barD2_sum]
      have h0 : (A.d a).sum (fun a' c => barD2 A (Finsupp.single [a'] c)) = 0 := by
        unfold Finsupp.sum
        apply Finset.sum_eq_zero; intro a' _
        dsimp only; rw [barD2_single]; simp [barD2Word]
      rw [h0, neg_zero]
    | cons b w' =>
      have h1 : barD1 A (barD2Word A (a :: b :: w')) =
          -(ksign (sdeg A a) •
            ((A.mul a b).sum (fun u d => d • A.d u)).sum (fun v e => Finsupp.single (v :: w') e)) -
          ksign (sdeg A b) • (A.mul a b).sum (fun u d => d • consBar A u (barD1Word A w')) -
          ksign (sdeg A a) • (A.d a).sum (fun a' c => c • consBar A a' (barD2Word A (b :: w'))) +
          consBar A a (barD1 A (barD2Word A (b :: w'))) := by
        simp only [barD2Word]
        rw [barD1_add, barD1_smul, barD1_smul, barD1_consBar, barD1_sum, smul_add, smul_neg,
          smul_smul, ksign_mul_self, one_smul]
        have hpart : ksign (sdeg A a) •
            (A.mul a b).sum (fun u d => barD1 A (Finsupp.single (u :: w') d)) =
            -(ksign (sdeg A a) •
              ((A.mul a b).sum (fun u d => d • A.d u)).sum (fun v e => Finsupp.single (v :: w') e)) -
            ksign (sdeg A b) • (A.mul a b).sum (fun u d => d • consBar A u (barD1Word A w')) := by
          rw [smul_finsupp_sum]
          have hsub : (A.mul a b).sum (fun u d => ksign (sdeg A a) • barD1 A (Finsupp.single (u :: w') d)) =
              (A.mul a b).sum (fun u d =>
                -(ksign (sdeg A a) • (d • (A.d u).sum (fun v e => Finsupp.single (v :: w') e))) -
                  ksign (sdeg A b) • (d • consBar A u (barD1Word A w'))) := by
            apply sum_congr_support; intro u hu
            rw [barD1_single]
            simp only [barD1Word, smul_add, smul_neg, smul_smul]
            have hdeg := sdeg_mul_eq A hu
            have hsign : ksign (sdeg A a) * (A.mul a b u * ksign (sdeg A u)) =
                -(ksign (sdeg A b) * A.mul a b u) := by
              rw [hdeg, ksign_succ, ksign_add]
              have hsq := ksign_mul_self (sdeg A a)
              calc
                ksign (sdeg A a) * (A.mul a b u * -(ksign (sdeg A a) * ksign (sdeg A b)))
                    = -(ksign (sdeg A a) * ksign (sdeg A a)) * (ksign (sdeg A b) * A.mul a b u) := by ring
                _ = -(1) * (ksign (sdeg A b) * A.mul a b u) := by rw [hsq]
                _ = -(ksign (sdeg A b) * A.mul a b u) := by ring
            rw [hsign, neg_smul, ← sub_eq_add_neg]
          rw [hsub]
          have hsplit :
              (A.mul a b).sum (fun u d =>
                -(ksign (sdeg A a) • (d • (A.d u).sum (fun v e => Finsupp.single (v :: w') e))) -
                  ksign (sdeg A b) • (d • consBar A u (barD1Word A w'))) =
              -(ksign (sdeg A a) •
                (A.mul a b).sum (fun u d => d • (A.d u).sum (fun v e => Finsupp.single (v :: w') e))) -
              ksign (sdeg A b) •
                (A.mul a b).sum (fun u d => d • consBar A u (barD1Word A w')) := by
            rw [smul_finsupp_sum, smul_finsupp_sum]
            unfold Finsupp.sum
            rw [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          rw [hsplit]
          congr 3
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
          apply sum_congr_support; intro u _
          rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
          apply sum_congr_support; intro v _; rw [Finsupp.smul_single, smul_eq_mul]
        rw [hpart]; abel
      have h2 : barD2 A (barD1Word A (a :: b :: w')) =
          ksign (sdeg A a) •
            ((A.d a).sum (fun a' c => c • A.mul a' b)).sum (fun v e => Finsupp.single (v :: w') e) +
          ksign (sdeg A a) • (A.d a).sum (fun a' c => c • consBar A a' (barD2Word A (b :: w'))) -
          ((A.d b).sum (fun b' c => c • A.mul a b')).sum (fun v e => Finsupp.single (v :: w') e) +
          ksign (sdeg A b) • (A.mul a b).sum (fun u d => d • consBar A u (barD1Word A w')) +
          consBar A a (barD2 A (barD1Word A (b :: w'))) := by
        simp only [barD1Word]
        rw [barD2_add, barD2_neg, barD2_smul, barD2_consBar, barD2_sum, smul_add]
        simp only [smul_smul, ksign_mul_self, one_smul]
        have hpart1 : -((A.d a).sum (fun a' c => barD2 A (Finsupp.single (a' :: b :: w') c))) =
            ksign (sdeg A a) •
              ((A.d a).sum (fun a' c => c • A.mul a' b)).sum (fun v e => Finsupp.single (v :: w') e) +
            ksign (sdeg A a) • (A.d a).sum (fun a' c => c • consBar A a' (barD2Word A (b :: w'))) := by
          rw [neg_finsupp_sum]
          have hsub : (A.d a).sum (fun a' c => -barD2 A (Finsupp.single (a' :: b :: w') c)) =
              (A.d a).sum (fun a' c =>
                ksign (sdeg A a) • (c • (A.mul a' b).sum (fun v e => Finsupp.single (v :: w') e)) +
                  ksign (sdeg A a) • (c • consBar A a' (barD2Word A (b :: w')))) := by
            apply sum_congr_support; intro a' ha'
            rw [barD2_single]
            simp only [barD2Word, smul_add, smul_smul, neg_add]
            have hdeg := sdeg_d_eq A ha'
            rw [hdeg, ksign_succ]
            have hcoeff : -(A.d a a' * -ksign (sdeg A a)) = ksign (sdeg A a) * A.d a a' := by ring
            rw [← neg_smul, ← neg_smul, hcoeff]
          rw [hsub]
          have hsplit : (A.d a).sum (fun a' c =>
                ksign (sdeg A a) • (c • (A.mul a' b).sum (fun v e => Finsupp.single (v :: w') e)) +
                  ksign (sdeg A a) • (c • consBar A a' (barD2Word A (b :: w')))) =
              ksign (sdeg A a) • (A.d a).sum (fun a' c => c • (A.mul a' b).sum (fun v e => Finsupp.single (v :: w') e)) +
              ksign (sdeg A a) • (A.d a).sum (fun a' c => c • consBar A a' (barD2Word A (b :: w'))) := by
            rw [smul_finsupp_sum, smul_finsupp_sum]
            unfold Finsupp.sum; rw [Finset.sum_add_distrib]
          rw [hsplit]
          congr 2
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
          apply sum_congr_support; intro a' _
          rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
          apply sum_congr_support; intro v _; rw [Finsupp.smul_single, smul_eq_mul]
        have hpart2 : headMul A a (-(A.d b).sum (fun b' c => Finsupp.single (b' :: w') c) +
              ksign (sdeg A b) • consBar A b (barD1Word A w')) =
            -((A.d b).sum (fun b' c => c • A.mul a b')).sum (fun v e => Finsupp.single (v :: w') e) +
            ksign (sdeg A b) • (A.mul a b).sum (fun u d => d • consBar A u (barD1Word A w')) := by
          rw [headMul_add, headMul_neg, headMul_sum, headMul_smul, headMul_consBar]
          congr 2
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
          apply sum_congr_support; intro b' _
          rw [headMul_single_cons, Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
          apply sum_congr_support; intro v _; rw [Finsupp.smul_single, smul_eq_mul]
        rw [hpart1, hpart2]; abel
      rw [h1, h2]
      have hleib :
          -(ksign (sdeg A a) •
            ((A.mul a b).sum (fun u d => d • A.d u)).sum (fun v e => Finsupp.single (v :: w') e)) +
          ksign (sdeg A a) •
            ((A.d a).sum (fun a' c => c • A.mul a' b)).sum (fun v e => Finsupp.single (v :: w') e) -
          ((A.d b).sum (fun b' c => c • A.mul a b')).sum (fun v e => Finsupp.single (v :: w') e) = 0 := by
        rw [A.d_mul a b]
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
        rw [Finsupp.sum_smul_index' (fun _ => by simp)]
        have hsm : ((A.d b).sum (fun v c => c • A.mul a v)).sum (fun x c => Finsupp.single (x :: w') (ksign (A.deg a) • c)) =
            ksign (A.deg a) • ((A.d b).sum (fun v c => c • A.mul a v)).sum (fun x c => Finsupp.single (x :: w') c) := by
          rw [smul_finsupp_sum]
          apply sum_congr_support; intro x _; rw [Finsupp.smul_single, smul_eq_mul]
        rw [hsm, smul_add, smul_smul]
        have hdeg : A.deg a = sdeg A a + 1 := (Nat.sub_add_cancel (A.deg_pos a)).symm
        rw [hdeg, ksign_succ]
        have hmul : ksign (sdeg A a) * -ksign (sdeg A a) = -1 := by
          have := ksign_mul_self (sdeg A a); linarith
        rw [hmul, neg_one_smul]; abel
      have hih : consBar A a (barD1 A (barD2Word A (b :: w'))) +
          consBar A a (barD2 A (barD1Word A (b :: w'))) = 0 := by
        rw [← consBar_add, ih, consBar_zero]
      calc
        -(ksign (sdeg A a) •
            ((A.mul a b).sum (fun u d => d • A.d u)).sum (fun v e => Finsupp.single (v :: w') e)) -
          ksign (sdeg A b) • (A.mul a b).sum (fun u d => d • consBar A u (barD1Word A w')) -
          ksign (sdeg A a) • (A.d a).sum (fun a' c => c • consBar A a' (barD2Word A (b :: w'))) +
          consBar A a (barD1 A (barD2Word A (b :: w'))) +
          (ksign (sdeg A a) •
            ((A.d a).sum (fun a' c => c • A.mul a' b)).sum (fun v e => Finsupp.single (v :: w') e) +
          ksign (sdeg A a) • (A.d a).sum (fun a' c => c • consBar A a' (barD2Word A (b :: w'))) -
          ((A.d b).sum (fun b' c => c • A.mul a b')).sum (fun v e => Finsupp.single (v :: w') e) +
          ksign (sdeg A b) • (A.mul a b).sum (fun u d => d • consBar A u (barD1Word A w')) +
          consBar A a (barD2 A (barD1Word A (b :: w'))))
            = (-(ksign (sdeg A a) •
                ((A.mul a b).sum (fun u d => d • A.d u)).sum (fun v e => Finsupp.single (v :: w') e)) +
              ksign (sdeg A a) •
                ((A.d a).sum (fun a' c => c • A.mul a' b)).sum (fun v e => Finsupp.single (v :: w') e) -
              ((A.d b).sum (fun b' c => c • A.mul a b')).sum (fun v e => Finsupp.single (v :: w') e)) +
              (consBar A a (barD1 A (barD2Word A (b :: w'))) +
                consBar A a (barD2 A (barD1Word A (b :: w')))) := by abel
        _ = 0 + 0 := by rw [hleib, hih]
        _ = 0 := add_zero 0

private lemma barD_barD (A : AugCDGA) (x : BarMod A) : barD A (barD A x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp [barD_zero]
  | add x y ihx ihy => rw [barD_add, barD_add, ihx, ihy, add_zero]
  | single w c =>
    rw [barD_single, barD_smul, barD_eq_add]
    simp only [barDWord]
    rw [barD1_add, barD2_add, barD1_barD1Word, barD2_barD2Word, zero_add, add_zero,
      add_comm (barD1 A (barD2Word A w)) _, add_comm _ (barD1 A (barD2Word A w)),
      barD1_barD2Word_add, smul_zero]

/-! ### Part 1(2): Shuffle algebra (unital, associative, graded-commutative, derivation) -/

private lemma barShWord_nil_left (A : AugCDGA) (w : List A.I) :
    barShWord A [] w = Finsupp.single w 1 := by
  cases w <;> simp [barShWord]

private lemma barShWord_nil_right (A : AugCDGA) (v : List A.I) :
    barShWord A v [] = Finsupp.single v 1 := by
  cases v <;> simp [barShWord]

private lemma barSh_unit_left (A : AugCDGA) (x : BarMod A) :
    barSh A (barEta A 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [barSh_zero_right]
  | add x y ihx ihy => rw [barSh_add_right, ihx, ihy]
  | single w c =>
    rw [barEta, barSh_single, one_mul, barShWord_nil_left, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma barSh_unit_right (A : AugCDGA) (x : BarMod A) :
    barSh A x (barEta A 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [barSh_zero_left]
  | add x y ihx ihy => rw [barSh_add_left, ihx, ihy]
  | single w c =>
    rw [barEta, barSh_single, mul_one, barShWord_nil_right, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma barShWord_comm (A : AugCDGA) (u v : List A.I) :
    barShWord A u v = ksign (wdeg A u * wdeg A v) • barShWord A v u := by
  induction u generalizing v with
  | nil =>
    rw [barShWord_nil_left, barShWord_nil_right]
    simp [wdeg, ksign_zero]
  | cons a u ihu =>
    induction v with
    | nil =>
      rw [barShWord_nil_left, barShWord_nil_right]
      simp [wdeg, ksign_zero]
    | cons b v ihv =>
      simp only [barShWord, smul_add, smul_smul]
      rw [ihu (b :: v), ihv]
      rw [consBar_smul, consBar_smul, smul_smul, add_comm]
      congr 1
      · congr 1
        have h2 : sdeg A b * (sdeg A a + wdeg A u) + wdeg A (a :: u) * wdeg A v =
            wdeg A (a :: u) * wdeg A (b :: v) := by
          simp only [wdeg]; ring
        rw [← ksign_add, h2]
      · congr 1
        have h1 : wdeg A (a :: u) * wdeg A (b :: v) + sdeg A a * (sdeg A b + wdeg A v) =
            wdeg A u * wdeg A (b :: v) + 2 * (sdeg A a * (sdeg A b + wdeg A v)) := by
          simp only [wdeg]; ring
        rw [← ksign_add, h1, ksign_add, ksign_even (Nat.mul_mod_right 2 _), mul_one]

private lemma barSh_consBar_single (A : AugCDGA) (a : A.I) (x : BarMod A) (b : A.I) (w : List A.I)
    (d : Nat) (hdeg : ∀ u, x u ≠ 0 → wdeg A u = d) :
    barSh A (consBar A a x) (Finsupp.single (b :: w) 1) =
      consBar A a (barSh A x (Finsupp.single (b :: w) 1)) +
        ksign (sdeg A b * (sdeg A a + d)) •
          consBar A b (barSh A (consBar A a x) (Finsupp.single w 1)) := by
  have h1 : barSh A (consBar A a x) (Finsupp.single (b :: w) 1) =
      x.sum (fun u c => c • barShWord A (a :: u) (b :: w)) := by
    unfold consBar
    rw [barSh_sum_left]
    apply sum_congr_support; intro u _; rw [barSh_single, mul_one]
  have h2 : consBar A a (barSh A x (Finsupp.single (b :: w) 1)) =
      x.sum (fun u c => c • consBar A a (barShWord A u (b :: w))) := by
    unfold barSh
    rw [consBar_sum]
    apply sum_congr_support; intro u _
    rw [Finsupp.sum_single_index (by simp), mul_one, consBar_smul]
  have h3 : consBar A b (barSh A (consBar A a x) (Finsupp.single w 1)) =
      x.sum (fun u c => c • consBar A b (barShWord A (a :: u) w)) := by
    rw [show consBar A a x = x.sum (fun u c => Finsupp.single (a :: u) c) from rfl, barSh_sum_left, consBar_sum]
    apply sum_congr_support; intro u _
    rw [barSh_single, mul_one, consBar_smul]
  rw [h1, h2, h3, smul_finsupp_sum]
  unfold Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u hu
  dsimp only
  have hu' := hdeg u (Finsupp.mem_support_iff.mp hu)
  simp only [barShWord, smul_add, smul_smul, hu']
  congr 1; congr 1; ring

private lemma wdeg_barShWord (A : AugCDGA) (u v : List A.I) :
    ∀ w, barShWord A u v w ≠ 0 → wdeg A w = wdeg A u + wdeg A v := by
  induction u generalizing v with
  | nil =>
    intro w hw
    rw [barShWord_nil_left] at hw
    have h : v = w := by by_contra hne; exact hw (Finsupp.single_eq_of_ne (Ne.symm hne))
    subst h; simp [wdeg]
  | cons a u ihu =>
    induction v with
    | nil =>
      intro w hw
      rw [barShWord_nil_right] at hw
      have h : a :: u = w := by by_contra hne; exact hw (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst h; simp [wdeg]
    | cons b v ihv =>
      intro w hw
      simp only [barShWord, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hw
      by_cases h1 : consBar A a (barShWord A u (b :: v)) w ≠ 0
      · unfold consBar at h1
        rw [Finsupp.sum_apply] at h1
        obtain ⟨t, ht, htw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        have hEq : a :: t = w := by by_contra hne; exact htw (Finsupp.single_eq_of_ne (Ne.symm hne))
        subst hEq
        have htd := ihu (b :: v) t (Finsupp.mem_support_iff.mp ht)
        simp only [wdeg] at htd ⊢; omega
      · push Not at h1
        rw [h1, zero_add] at hw
        have h2 : consBar A b (barShWord A (a :: u) v) w ≠ 0 := fun h0 => hw (by rw [h0, mul_zero])
        unfold consBar at h2
        rw [Finsupp.sum_apply] at h2
        obtain ⟨t, ht, htw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
        have hEq : b :: t = w := by by_contra hne; exact htw (Finsupp.single_eq_of_ne (Ne.symm hne))
        subst hEq
        have htd := ihv t (Finsupp.mem_support_iff.mp ht)
        simp only [wdeg] at htd ⊢; omega

private lemma barSh_single_consBar (A : AugCDGA) (a : A.I) (u : List A.I) (b : A.I) (y : BarMod A)
    (d : Nat) (_hdeg : ∀ v, y v ≠ 0 → wdeg A v = d) :
    barSh A (Finsupp.single (a :: u) 1) (consBar A b y) =
      consBar A a (barSh A (Finsupp.single u 1) (consBar A b y)) +
        ksign (sdeg A b * (sdeg A a + wdeg A u)) •
          consBar A b (barSh A (Finsupp.single (a :: u) 1) y) := by
  have h1 : barSh A (Finsupp.single (a :: u) 1) (consBar A b y) =
      y.sum (fun v c => c • barShWord A (a :: u) (b :: v)) := by
    unfold consBar
    rw [barSh_sum_right]
    apply sum_congr_support; intro v _; rw [barSh_single, one_mul]
  have h2 : consBar A a (barSh A (Finsupp.single u 1) (consBar A b y)) =
      y.sum (fun v c => c • consBar A a (barShWord A u (b :: v))) := by
    rw [show consBar A b y = y.sum (fun v c => Finsupp.single (b :: v) c) from rfl, barSh_sum_right, consBar_sum]
    apply sum_congr_support; intro v _; rw [barSh_single, one_mul, consBar_smul]
  have h3 : consBar A b (barSh A (Finsupp.single (a :: u) 1) y) =
      y.sum (fun v c => c • consBar A b (barShWord A (a :: u) v)) := by
    unfold barSh
    rw [Finsupp.sum_single_index (by simp), consBar_sum]
    apply sum_congr_support; intro v _; rw [one_mul, consBar_smul]
  rw [h1, h2, h3, smul_finsupp_sum]
  unfold Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _
  dsimp only
  simp only [barShWord, smul_add, smul_smul]
  congr 1; congr 1; ring

private lemma barSh_assoc_word (A : AugCDGA) (u v w : List A.I) :
    barSh A (barShWord A u v) (Finsupp.single w 1) =
      barSh A (Finsupp.single u 1) (barShWord A v w) := by
  induction u generalizing v w with
  | nil =>
    rw [barShWord_nil_left, barSh_single, one_mul, one_smul]
    exact (barSh_unit_left A (barShWord A v w)).symm
  | cons a u ihu =>
    induction v generalizing w with
    | nil =>
      rw [barShWord_nil_right, barShWord_nil_left]
    | cons b v ihv =>
      induction w with
      | nil =>
        rw [barShWord_nil_right, barSh_single, one_mul, one_smul]
        exact barSh_unit_right A (barShWord A (a :: u) (b :: v))
      | cons c w ihw =>
        conv_lhs => simp only [barShWord]
        rw [barSh_add_left, barSh_smul_left]
        rw [barSh_consBar_single A a (barShWord A u (b :: v)) c w (wdeg A u + wdeg A (b :: v))
          (wdeg_barShWord A u (b :: v))]
        rw [barSh_consBar_single A b (barShWord A (a :: u) v) c w (wdeg A (a :: u) + wdeg A v)
          (wdeg_barShWord A (a :: u) v)]
        conv_rhs => simp only [barShWord]
        rw [barSh_add_right, barSh_smul_right]
        rw [barSh_single_consBar A a u b (barShWord A v (c :: w)) (wdeg A v + wdeg A (c :: w))
          (wdeg_barShWord A v (c :: w))]
        rw [barSh_single_consBar A a u c (barShWord A (b :: v) w) (wdeg A (b :: v) + wdeg A w)
          (wdeg_barShWord A (b :: v) w)]
        rw [ihu (b :: v) (c :: w), ihv (c :: w)]
        have hcomb :
            ksign (sdeg A c * (sdeg A a + (wdeg A u + wdeg A (b :: v)))) •
                consBar A c (barSh A (consBar A a (barShWord A u (b :: v))) (Finsupp.single w 1)) +
              (ksign (sdeg A b * (sdeg A a + wdeg A u)) *
                ksign (sdeg A c * (sdeg A b + (wdeg A (a :: u) + wdeg A v)))) •
                consBar A c (barSh A (consBar A b (barShWord A (a :: u) v)) (Finsupp.single w 1)) =
            (ksign (sdeg A c * (sdeg A b + wdeg A v)) * ksign (sdeg A c * (sdeg A a + wdeg A u))) •
              consBar A c (barSh A (barShWord A (a :: u) (b :: v)) (Finsupp.single w 1)) := by
          conv_rhs => simp only [barShWord]
          rw [barSh_add_left, barSh_smul_left, consBar_add, consBar_smul, smul_add, smul_smul]
          have hsc1 : sdeg A c * (sdeg A a + (wdeg A u + wdeg A (b :: v))) =
              sdeg A c * (sdeg A b + wdeg A v) + sdeg A c * (sdeg A a + wdeg A u) := by
            simp only [wdeg]; ring
          have hsc2 : sdeg A c * (sdeg A b + (wdeg A (a :: u) + wdeg A v)) =
              sdeg A c * (sdeg A b + wdeg A v) + sdeg A c * (sdeg A a + wdeg A u) := by
            simp only [wdeg]; ring
          rw [hsc1, hsc2, ksign_add]
          congr 1; congr 1; ring
        have hstep :
            consBar A a (barSh A (Finsupp.single u 1) (barShWord A (b :: v) (c :: w))) +
              ksign (sdeg A c * (sdeg A a + (wdeg A u + wdeg A (b :: v)))) •
                consBar A c (barSh A (consBar A a (barShWord A u (b :: v))) (Finsupp.single w 1)) +
              ksign (sdeg A b * (sdeg A a + wdeg A u)) •
                (consBar A b (barSh A (Finsupp.single (a :: u) 1) (barShWord A v (c :: w))) +
                  ksign (sdeg A c * (sdeg A b + (wdeg A (a :: u) + wdeg A v))) •
                    consBar A c (barSh A (consBar A b (barShWord A (a :: u) v)) (Finsupp.single w 1))) =
            consBar A a (barSh A (Finsupp.single u 1) (barShWord A (b :: v) (c :: w))) +
              ksign (sdeg A b * (sdeg A a + wdeg A u)) •
                consBar A b (barSh A (Finsupp.single (a :: u) 1) (barShWord A v (c :: w))) +
              (ksign (sdeg A c * (sdeg A b + wdeg A v)) * ksign (sdeg A c * (sdeg A a + wdeg A u))) •
                consBar A c (barSh A (barShWord A (a :: u) (b :: v)) (Finsupp.single w 1)) := by
          rw [← hcomb, smul_add, smul_smul]; abel
        rw [hstep, ihw]
        conv_lhs => simp only [barShWord]
        rw [barSh_add_right, barSh_smul_right, consBar_add, consBar_smul, smul_add, smul_smul]
        abel

private lemma barSh_assoc (A : AugCDGA) (x y z : BarMod A) :
    barSh A (barSh A x y) z = barSh A x (barSh A y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [barSh_zero_left]
  | add x₁ x₂ ih1 ih2 => rw [barSh_add_left, barSh_add_left, barSh_add_left, ih1, ih2]
  | single u c₁ =>
    induction y using Finsupp.induction_linear with
    | zero => simp [barSh_zero_left, barSh_zero_right]
    | add y₁ y₂ ih1 ih2 => rw [barSh_add_right, barSh_add_left, barSh_add_left, barSh_add_right, ih1, ih2]
    | single v c₂ =>
      induction z using Finsupp.induction_linear with
      | zero => simp [barSh_zero_right]
      | add z₁ z₂ ih1 ih2 => rw [barSh_add_right, barSh_add_right, barSh_add_right, ih1, ih2]
      | single w c₃ =>
        have h1 : barSh A (barSh A (Finsupp.single u c₁) (Finsupp.single v c₂)) (Finsupp.single w c₃) =
            (c₁ * c₂ * c₃) • barSh A (barShWord A u v) (Finsupp.single w 1) := by
          rw [barSh_single, barSh_smul_left]
          have : Finsupp.single w c₃ = c₃ • Finsupp.single w 1 := by simp
          rw [this, barSh_smul_right, smul_smul]
        have h2 : barSh A (Finsupp.single u c₁) (barSh A (Finsupp.single v c₂) (Finsupp.single w c₃)) =
            (c₁ * c₂ * c₃) • barSh A (Finsupp.single u 1) (barShWord A v w) := by
          rw [barSh_single, barSh_smul_right]
          have : Finsupp.single u c₁ = c₁ • Finsupp.single u 1 := by simp
          rw [this, barSh_smul_left, smul_smul]; congr 1; ring
        rw [h1, h2, barSh_assoc_word]

private lemma barD1_barShWord (A : AugCDGA) (u v : List A.I) :
    barD1 A (barShWord A u v) =
      barSh A (barD1Word A u) (Finsupp.single v 1) +
        ksign (wdeg A u) • barSh A (Finsupp.single u 1) (barD1Word A v) := by
  induction u generalizing v with
  | nil =>
    rw [barShWord_nil_left, barD1_single, one_smul]
    simp only [barD1Word, barSh_zero_left, zero_add, wdeg, ksign_zero, one_smul]
    exact (barSh_unit_left A (barD1Word A v)).symm
  | cons a u ihu =>
    induction v with
    | nil =>
      rw [barShWord_nil_right, barD1_single, one_smul]
      simp only [barD1Word, barSh_zero_right, smul_zero, add_zero]
      exact (barSh_unit_right A (barD1Word A (a :: u))).symm
    | cons b v ihv =>
      conv_lhs => simp only [barShWord]
      rw [barD1_add, barD1_smul, barD1_consBar, barD1_consBar, ihu (b :: v), ihv]
      simp only [consBar_add, consBar_smul, smul_add, smul_neg, smul_smul]
      -- Expand RHS
      have hR1 : barSh A (barD1Word A (a :: u)) (Finsupp.single (b :: v) 1) =
          -(A.d a).sum (fun a' c => c • consBar A a' (barShWord A u (b :: v))) -
          ksign (sdeg A b * (sdeg A a + wdeg A u)) •
            (ksign (sdeg A b) • (A.d a).sum (fun a' c => c • consBar A b (barShWord A (a' :: u) v))) +
          ksign (sdeg A a) • consBar A a (barSh A (barD1Word A u) (Finsupp.single (b :: v) 1)) +
          (ksign (sdeg A a) * ksign (sdeg A b * (sdeg A a + wdeg A u + 1))) •
            consBar A b (barSh A (consBar A a (barD1Word A u)) (Finsupp.single v 1)) := by
        simp only [barD1Word]
        rw [barSh_add_left, barSh_neg_left, barSh_smul_left, barSh_sum_left]
        have hda : (A.d a).sum (fun a' c => barSh A (Finsupp.single (a' :: u) c) (Finsupp.single (b :: v) 1)) =
            (A.d a).sum (fun a' c => c • consBar A a' (barShWord A u (b :: v))) +
            ksign (sdeg A b * (sdeg A a + wdeg A u)) •
              (ksign (sdeg A b) • (A.d a).sum (fun a' c => c • consBar A b (barShWord A (a' :: u) v))) := by
          rw [smul_finsupp_sum, smul_finsupp_sum]
          unfold Finsupp.sum
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a' ha'
          dsimp only
          rw [barSh_single, mul_one]
          simp only [barShWord, smul_add, smul_smul]
          congr 1; congr 1
          have hd := sdeg_d_eq A (Finsupp.mem_support_iff.mp ha')
          have hmul : sdeg A b * (sdeg A a' + wdeg A u) =
              sdeg A b * (sdeg A a + wdeg A u) + sdeg A b := by rw [hd]; ring
          rw [hmul, ksign_add]; ring
        have hdu_deg : ∀ w, barD1Word A u w ≠ 0 → wdeg A w = wdeg A u + 1 := by
          clear ihu ihv hda a b v
          induction u with
          | nil => intro w hw; simp [barD1Word] at hw
          | cons x u ihx =>
            intro w hw
            simp only [barD1Word, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul] at hw
            by_cases h1 : (A.d x).sum (fun x' c => Finsupp.single (x' :: u) c) w ≠ 0
            · rw [Finsupp.sum_apply] at h1
              obtain ⟨x', hx', hxw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
              have hEq : x' :: u = w := by by_contra hne; exact hxw (Finsupp.single_eq_of_ne (Ne.symm hne))
              subst hEq
              have hd := sdeg_d_eq A (Finsupp.mem_support_iff.mp hx')
              simp only [wdeg, hd]; omega
            · push Not at h1
              rw [h1, neg_zero, zero_add] at hw
              have h2 : consBar A x (barD1Word A u) w ≠ 0 := fun h0 => hw (by rw [h0, mul_zero])
              unfold consBar at h2; rw [Finsupp.sum_apply] at h2
              obtain ⟨t, ht, htw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
              have hEq : x :: t = w := by by_contra hne; exact htw (Finsupp.single_eq_of_ne (Ne.symm hne))
              subst hEq
              have htd := ihx t (Finsupp.mem_support_iff.mp ht)
              simp only [wdeg]; omega
        rw [hda, barSh_consBar_single A a (barD1Word A u) b v (wdeg A u + 1) hdu_deg,
          smul_add, smul_smul]
        have hadd1 : sdeg A a + (wdeg A u + 1) = sdeg A a + wdeg A u + 1 := by omega
        simp only [hadd1, smul_smul]; abel
      have hR2 : ksign (wdeg A (a :: u)) • barSh A (Finsupp.single (a :: u) 1) (barD1Word A (b :: v)) =
          -(ksign (wdeg A (a :: u)) • (A.d b).sum (fun b' c => c • consBar A a (barShWord A u (b' :: v)))) -
          (ksign (wdeg A (a :: u)) * ksign ((sdeg A b + 1) * (sdeg A a + wdeg A u))) •
            (A.d b).sum (fun b' c => c • consBar A b' (barShWord A (a :: u) v)) +
          (ksign (wdeg A (a :: u)) * ksign (sdeg A b)) •
            consBar A a (barSh A (Finsupp.single u 1) (consBar A b (barD1Word A v))) +
          (ksign (wdeg A (a :: u)) * ksign (sdeg A b) * ksign (sdeg A b * (sdeg A a + wdeg A u))) •
            consBar A b (barSh A (Finsupp.single (a :: u) 1) (barD1Word A v)) := by
        simp only [barD1Word]
        rw [barSh_add_right, barSh_neg_right, barSh_smul_right, barSh_sum_right]
        have hdb : (A.d b).sum (fun b' c => barSh A (Finsupp.single (a :: u) 1) (Finsupp.single (b' :: v) c)) =
            (A.d b).sum (fun b' c => c • consBar A a (barShWord A u (b' :: v))) +
            ksign ((sdeg A b + 1) * (sdeg A a + wdeg A u)) •
              (A.d b).sum (fun b' c => c • consBar A b' (barShWord A (a :: u) v)) := by
          rw [smul_finsupp_sum]
          unfold Finsupp.sum
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro b' hb'
          dsimp only
          rw [barSh_single, one_mul]
          simp only [barShWord, smul_add, smul_smul]
          congr 1; congr 1
          have hd := sdeg_d_eq A (Finsupp.mem_support_iff.mp hb')
          rw [hd]; ring
        have hdv_deg : ∀ w, barD1Word A v w ≠ 0 → wdeg A w = wdeg A v + 1 := by
          clear ihu ihv hR1 hdb a b u
          induction v with
          | nil => intro w hw; simp [barD1Word] at hw
          | cons x v ihx =>
            intro w hw
            simp only [barD1Word, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul] at hw
            by_cases h1 : (A.d x).sum (fun x' c => Finsupp.single (x' :: v) c) w ≠ 0
            · rw [Finsupp.sum_apply] at h1
              obtain ⟨x', hx', hxw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
              have hEq : x' :: v = w := by by_contra hne; exact hxw (Finsupp.single_eq_of_ne (Ne.symm hne))
              subst hEq
              have hd := sdeg_d_eq A (Finsupp.mem_support_iff.mp hx')
              simp only [wdeg, hd]; omega
            · push Not at h1
              rw [h1, neg_zero, zero_add] at hw
              have h2 : consBar A x (barD1Word A v) w ≠ 0 := fun h0 => hw (by rw [h0, mul_zero])
              unfold consBar at h2; rw [Finsupp.sum_apply] at h2
              obtain ⟨t, ht, htw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
              have hEq : x :: t = w := by by_contra hne; exact htw (Finsupp.single_eq_of_ne (Ne.symm hne))
              subst hEq
              have htd := ihx t (Finsupp.mem_support_iff.mp ht)
              simp only [wdeg]; omega
        rw [hdb, barSh_single_consBar A a u b (barD1Word A v) (wdeg A v + 1) hdv_deg]
        simp only [smul_add, smul_neg, smul_smul, mul_assoc]; abel
      rw [hR1, hR2]
      -- Now match each of the 6 terms on LHS and RHS!
      have hterm_b' : ksign (wdeg A (a :: u)) * ksign ((sdeg A b + 1) * (sdeg A a + wdeg A u)) =
          ksign (sdeg A b * (sdeg A a + wdeg A u)) := by
        rw [← ksign_add]
        have h : wdeg A (a :: u) + (sdeg A b + 1) * (sdeg A a + wdeg A u) =
            sdeg A b * (sdeg A a + wdeg A u) + 2 * (sdeg A a + wdeg A u) := by
          simp only [wdeg]; ring
        rw [h, ksign_add, ksign_even (Nat.mul_mod_right 2 _), mul_one]
      have hterm_a' : ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) =
          ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) := rfl
      have hterm_du_b : ksign (sdeg A a) * ksign (sdeg A b * (sdeg A a + wdeg A u + 1)) =
          ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) * ksign (sdeg A a) := by
        have h : sdeg A b * (sdeg A a + wdeg A u + 1) =
            sdeg A b * (sdeg A a + wdeg A u) + sdeg A b := by ring
        rw [h, ksign_add]; ring
      have hterm_dv_a : ksign (sdeg A a) * ksign (wdeg A u) = ksign (wdeg A (a :: u)) := by
        rw [← ksign_add]; rfl
      have hterm_dv_b : ksign (wdeg A (a :: u)) * ksign (sdeg A b) * ksign (sdeg A b * (sdeg A a + wdeg A u)) =
          ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) * ksign (wdeg A (a :: u)) := by ring
      -- Expand `barSh (barD1Word (a :: u)) (single v 1)` inside LHS
      have hL_b : barSh A (barD1Word A (a :: u)) (Finsupp.single v 1) =
          -(A.d a).sum (fun a' c => c • barShWord A (a' :: u) v) +
          ksign (sdeg A a) • barSh A (consBar A a (barD1Word A u)) (Finsupp.single v 1) := by
        simp only [barD1Word]
        rw [barSh_add_left, barSh_neg_left, barSh_smul_left, barSh_sum_left]
        congr 1; congr 1
        apply sum_congr_support; intro a' _; rw [barSh_single, mul_one]
      -- Expand `barSh (single u 1) (barD1Word (b :: v))` inside LHS
      have hL_a : barSh A (Finsupp.single u 1) (barD1Word A (b :: v)) =
          -(A.d b).sum (fun b' c => c • barShWord A u (b' :: v)) +
          ksign (sdeg A b) • barSh A (Finsupp.single u 1) (consBar A b (barD1Word A v)) := by
        simp only [barD1Word]
        rw [barSh_add_right, barSh_neg_right, barSh_smul_right, barSh_sum_right]
        congr 1; congr 1
        apply sum_congr_support; intro b' _; rw [barSh_single, one_mul]
      rw [hL_b, hL_a]
      simp only [consBar_add, consBar_neg, consBar_smul, consBar_sum, smul_add, smul_neg, smul_smul]
      rw [hterm_b', hterm_du_b, hterm_dv_a, hterm_dv_b]
      simp only [mul_assoc]
      abel

private lemma barD2_barShWord (A : AugCDGA) (u v : List A.I) :
    barD2 A (barShWord A u v) =
      barSh A (barD2Word A u) (Finsupp.single v 1) +
        ksign (wdeg A u) • barSh A (Finsupp.single u 1) (barD2Word A v) := by
  induction u generalizing v with
  | nil =>
    rw [barShWord_nil_left, barD2_single, one_smul]
    simp only [barD2Word, barSh_zero_left, zero_add, wdeg, ksign_zero, one_smul]
    exact (barSh_unit_left A (barD2Word A v)).symm
  | cons a u ihu =>
    induction v with
    | nil =>
      rw [barShWord_nil_right, barD2_single, one_smul]
      simp only [barD2Word, barSh_zero_right, smul_zero, add_zero]
      exact (barSh_unit_right A (barD2Word A (a :: u))).symm
    | cons b v ihv =>
      -- Helper: degree of `barD2Word A w` is `wdeg A w + 1`
      have hdeg_d2 : ∀ (l : List A.I) (w : List A.I), barD2Word A l w ≠ 0 → wdeg A w = wdeg A l + 1 := by
        intro l
        induction l with
        | nil => intro w hw; simp [barD2Word] at hw
        | cons x l ihl =>
          cases l with
          | nil => intro w hw; simp [barD2Word] at hw
          | cons y l' =>
            intro w hw
            simp only [barD2Word, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hw
            by_cases h1 : (A.mul x y).sum (fun z c => Finsupp.single (z :: l') c) w ≠ 0
            · rw [Finsupp.sum_apply] at h1
              obtain ⟨z, hz, hzw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
              have hEq : z :: l' = w := by by_contra hne; exact hzw (Finsupp.single_eq_of_ne (Ne.symm hne))
              subst hEq
              have hd := sdeg_mul_eq A (Finsupp.mem_support_iff.mp hz)
              simp only [wdeg, hd]; omega
            · push Not at h1
              rw [h1, mul_zero, zero_add] at hw
              have h2 : consBar A x (barD2Word A (y :: l')) w ≠ 0 := fun h0 => hw (by rw [h0, mul_zero])
              unfold consBar at h2; rw [Finsupp.sum_apply] at h2
              obtain ⟨t, ht, htw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
              have hEq : x :: t = w := by by_contra hne; exact htw (Finsupp.single_eq_of_ne (Ne.symm hne))
              subst hEq
              have htd := ihl t (Finsupp.mem_support_iff.mp ht)
              simp only [wdeg] at htd ⊢; omega
      -- Expand LHS
      conv_lhs => simp only [barShWord]
      rw [barD2_add, barD2_smul, barD2_consBar, barD2_consBar, ihu (b :: v), ihv]
      simp only [consBar_add, consBar_smul, smul_add, smul_smul]
      -- Compute the cross `headMul` cancellation: `a` with `b` vs `b` with `a`
      have hcomm_ab :
          ksign (sdeg A a) • (ksign (sdeg A b * wdeg A u) •
            (A.mul a b).sum (fun z c => c • consBar A z (barShWord A u v))) +
          (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
            (A.mul b a).sum (fun z c => c • consBar A z (barShWord A u v)) = 0 := by
        rw [A.mul_comm b a]
        have hsm : (ksign (A.deg b * A.deg a) • A.mul a b).sum (fun z c => c • consBar A z (barShWord A u v)) =
            ksign (A.deg b * A.deg a) • (A.mul a b).sum (fun z c => c • consBar A z (barShWord A u v)) := by
          rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
          apply sum_congr_support; intro z _; rw [smul_eq_mul, smul_smul]
        rw [hsm, smul_smul, smul_smul, ← add_smul]
        have hzero : ksign (sdeg A a) * ksign (sdeg A b * wdeg A u) +
            ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) * ksign (A.deg b * A.deg a) = 0 := by
          have ha : A.deg a = sdeg A a + 1 := (Nat.sub_add_cancel (A.deg_pos a)).symm
          have hb : A.deg b = sdeg A b + 1 := (Nat.sub_add_cancel (A.deg_pos b)).symm
          rw [ha, hb, ← ksign_add, ← ksign_add, ← ksign_add]
          have h1 : sdeg A b * (sdeg A a + wdeg A u) + sdeg A b + (sdeg A b + 1) * (sdeg A a + 1) =
              (sdeg A a + sdeg A b * wdeg A u) + 1 + 2 * (sdeg A b * sdeg A a + sdeg A b) := by ring
          have h2 : ksign ((sdeg A a + sdeg A b * wdeg A u) + 1 + 2 * (sdeg A b * sdeg A a + sdeg A b)) =
              -ksign (sdeg A a + sdeg A b * wdeg A u) := by
            rw [ksign_add, ksign_even (Nat.mul_mod_right 2 _), mul_one, ksign_succ]
          rw [h1, h2]; ring
        rw [hzero, zero_smul]
      -- Expand `headMul A a (barShWord A u (b :: v))` and `barD2Word A (a :: u)` by cases on `u`
      have hhead_a :
          ksign (sdeg A a) • headMul A a (barShWord A u (b :: v)) +
            ksign (sdeg A a) • consBar A a (barSh A (barD2Word A u) (Finsupp.single (b :: v) 1)) +
            (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
              consBar A b (barSh A (barD2Word A (a :: u)) (Finsupp.single v 1)) =
          ksign (sdeg A a) • (ksign (sdeg A b * wdeg A u) •
            (A.mul a b).sum (fun z c => c • consBar A z (barShWord A u v))) +
          barSh A (barD2Word A (a :: u)) (Finsupp.single (b :: v) 1) := by
        cases u with
        | nil =>
          simp only [barD2Word, barSh_zero_left, consBar_zero, smul_zero, add_zero, wdeg,
            Nat.mul_zero, ksign_zero, one_smul]
          rw [barShWord_nil_left, headMul_single_cons, one_smul]
          congr 1
          apply sum_congr_support; intro z _
          rw [barShWord_nil_left, consBar_single, Finsupp.smul_single, smul_eq_mul, mul_one]
        | cons a' u' =>
          conv_lhs =>
            rw [show barShWord A (a' :: u') (b :: v) =
              consBar A a' (barShWord A u' (b :: v)) +
                ksign (sdeg A b * (sdeg A a' + wdeg A u')) • consBar A b (barShWord A (a' :: u') v) from by simp only [barShWord]]
          rw [headMul_add, headMul_smul, headMul_consBar, headMul_consBar, smul_add]
          -- Expand `barSh (barD2Word (a :: a' :: u')) (single (b :: v) 1)`
          have hR_u : barSh A (barD2Word A (a :: a' :: u')) (Finsupp.single (b :: v) 1) =
              ksign (sdeg A a) • (A.mul a a').sum (fun z c => c • consBar A z (barShWord A u' (b :: v))) +
              (ksign (sdeg A a) * ksign (sdeg A b * (sdeg A a + sdeg A a' + wdeg A u' + 1))) •
                (A.mul a a').sum (fun z c => c • consBar A b (barShWord A (z :: u') v)) +
              ksign (sdeg A a) • consBar A a (barSh A (barD2Word A (a' :: u')) (Finsupp.single (b :: v) 1)) +
              (ksign (sdeg A a) * ksign (sdeg A b * (sdeg A a + (wdeg A (a' :: u') + 1)))) •
                consBar A b (barSh A (consBar A a (barD2Word A (a' :: u'))) (Finsupp.single v 1)) := by
            simp only [barD2Word]
            rw [barSh_add_left, barSh_smul_left, barSh_smul_left, barSh_sum_left]
            have hmul_sh : (A.mul a a').sum (fun z c => barSh A (Finsupp.single (z :: u') c) (Finsupp.single (b :: v) 1)) =
                (A.mul a a').sum (fun z c => c • consBar A z (barShWord A u' (b :: v))) +
                ksign (sdeg A b * (sdeg A a + sdeg A a' + wdeg A u' + 1)) •
                  (A.mul a a').sum (fun z c => c • consBar A b (barShWord A (z :: u') v)) := by
              rw [smul_finsupp_sum]
              unfold Finsupp.sum
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro z hz
              dsimp only
              rw [barSh_single, mul_one]
              simp only [barShWord, smul_add, smul_smul]
              congr 1; congr 1
              have hd := sdeg_mul_eq A (Finsupp.mem_support_iff.mp hz)
              have : sdeg A z + wdeg A u' = sdeg A a + sdeg A a' + wdeg A u' + 1 := by omega
              rw [this]; ring
            rw [hmul_sh, barSh_consBar_single A a (barD2Word A (a' :: u')) b v (wdeg A (a' :: u') + 1)
              (hdeg_d2 (a' :: u')), smul_add, smul_add, smul_smul, smul_smul]
            abel
          have hL_ub : consBar A b (barSh A (barD2Word A (a :: a' :: u')) (Finsupp.single v 1)) =
              ksign (sdeg A a) • (A.mul a a').sum (fun z c => c • consBar A b (barShWord A (z :: u') v)) +
              ksign (sdeg A a) • consBar A b (barSh A (consBar A a (barD2Word A (a' :: u'))) (Finsupp.single v 1)) := by
            simp only [barD2Word]
            rw [barSh_add_left, barSh_smul_left, barSh_smul_left, barSh_sum_left,
              consBar_add, consBar_smul, consBar_smul, consBar_sum]
            congr 1; congr 1
            apply sum_congr_support; intro z _; rw [barSh_single, mul_one, consBar_smul]
          rw [hR_u, hL_ub, smul_add, smul_smul, smul_smul]
          have hs1 : ksign (sdeg A b * (sdeg A a + wdeg A (a' :: u'))) * ksign (sdeg A b) * ksign (sdeg A a) =
              ksign (sdeg A a) * ksign (sdeg A b * (sdeg A a + sdeg A a' + wdeg A u' + 1)) := by
            have h : sdeg A b * (sdeg A a + sdeg A a' + wdeg A u' + 1) =
                sdeg A b * (sdeg A a + wdeg A (a' :: u')) + sdeg A b := by simp only [wdeg]; ring
            rw [h, ksign_add]; ring
          have hs2 : sdeg A a + (wdeg A (a' :: u') + 1) = sdeg A a + sdeg A a' + wdeg A u' + 1 := by
            simp only [wdeg]; omega
          simp only [smul_smul]
          rw [hs1, hs2]
          simp only [wdeg]
          abel
      -- Symmetrically expand `headMul A b (barShWord A (a :: u) v)` and `barD2Word A (b :: v)` by cases on `v`
      have hhead_b :
          (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
              headMul A b (barShWord A (a :: u) v) +
            (ksign (sdeg A a) * ksign (wdeg A u)) •
              consBar A a (barSh A (Finsupp.single u 1) (barD2Word A (b :: v))) +
            (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) * ksign (wdeg A (a :: u))) •
              consBar A b (barSh A (Finsupp.single (a :: u) 1) (barD2Word A v)) =
          (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
            (A.mul b a).sum (fun z c => c • consBar A z (barShWord A u v)) +
          ksign (wdeg A (a :: u)) • barSh A (Finsupp.single (a :: u) 1) (barD2Word A (b :: v)) := by
        cases v with
        | nil =>
          simp only [barD2Word, barSh_zero_right, consBar_zero, smul_zero, add_zero]
          rw [barShWord_nil_right, headMul_single_cons, one_smul]
          congr 1
          apply sum_congr_support; intro z _
          rw [barShWord_nil_right, consBar_single, Finsupp.smul_single, smul_eq_mul, mul_one]
        | cons b' v' =>
          conv_lhs =>
            rw [show barShWord A (a :: u) (b' :: v') =
              consBar A a (barShWord A u (b' :: v')) +
                ksign (sdeg A b' * (sdeg A a + wdeg A u)) • consBar A b' (barShWord A (a :: u) v') from by simp only [barShWord]]
          rw [headMul_add, headMul_smul, headMul_consBar, headMul_consBar, smul_add, smul_smul]
          have hR_v : ksign (wdeg A (a :: u)) • barSh A (Finsupp.single (a :: u) 1) (barD2Word A (b :: b' :: v')) =
              (ksign (wdeg A (a :: u)) * ksign (sdeg A b)) •
                (A.mul b b').sum (fun z c => c • consBar A a (barShWord A u (z :: v'))) +
              (ksign (wdeg A (a :: u)) * ksign (sdeg A b) *
                  ksign ((sdeg A b + sdeg A b' + 1) * (sdeg A a + wdeg A u))) •
                (A.mul b b').sum (fun z c => c • consBar A z (barShWord A (a :: u) v')) +
              (ksign (wdeg A (a :: u)) * ksign (sdeg A b)) •
                consBar A a (barSh A (Finsupp.single u 1) (consBar A b (barD2Word A (b' :: v')))) +
              (ksign (wdeg A (a :: u)) * ksign (sdeg A b) * ksign (sdeg A b * (sdeg A a + wdeg A u))) •
                consBar A b (barSh A (Finsupp.single (a :: u) 1) (barD2Word A (b' :: v'))) := by
            simp only [barD2Word]
            rw [barSh_add_right, barSh_smul_right, barSh_smul_right, barSh_sum_right]
            have hmul_sh : (A.mul b b').sum (fun z c => barSh A (Finsupp.single (a :: u) 1) (Finsupp.single (z :: v') c)) =
                (A.mul b b').sum (fun z c => c • consBar A a (barShWord A u (z :: v'))) +
                ksign ((sdeg A b + sdeg A b' + 1) * (sdeg A a + wdeg A u)) •
                  (A.mul b b').sum (fun z c => c • consBar A z (barShWord A (a :: u) v')) := by
              rw [smul_finsupp_sum]
              unfold Finsupp.sum
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro z hz
              dsimp only
              rw [barSh_single, one_mul]
              simp only [barShWord, smul_add, smul_smul]
              congr 1; congr 1
              have hd := sdeg_mul_eq A (Finsupp.mem_support_iff.mp hz)
              rw [hd]; ring
            rw [hmul_sh, barSh_single_consBar A a u b (barD2Word A (b' :: v')) (wdeg A (b' :: v') + 1)
              (hdeg_d2 (b' :: v'))]
            simp only [smul_add, smul_smul, mul_assoc]; abel
          have hL_va : consBar A a (barSh A (Finsupp.single u 1) (barD2Word A (b :: b' :: v'))) =
              ksign (sdeg A b) • (A.mul b b').sum (fun z c => c • consBar A a (barShWord A u (z :: v'))) +
              ksign (sdeg A b) • consBar A a (barSh A (Finsupp.single u 1) (consBar A b (barD2Word A (b' :: v')))) := by
            simp only [barD2Word]
            rw [barSh_add_right, barSh_smul_right, barSh_smul_right, barSh_sum_right,
              consBar_add, consBar_smul, consBar_smul, consBar_sum]
            congr 1; congr 1
            apply sum_congr_support; intro z _; rw [barSh_single, one_mul, consBar_smul]
          rw [hR_v, hL_va, smul_add, smul_smul, smul_smul]
          have hwa : ksign (sdeg A a) * ksign (wdeg A u) = ksign (wdeg A (a :: u)) := by
            rw [← ksign_add]; rfl
          have hs3 : ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) *
                ksign (sdeg A b' * (sdeg A a + wdeg A u)) =
              ksign (wdeg A (a :: u)) * ksign (sdeg A b) *
                ksign ((sdeg A b + sdeg A b' + 1) * (sdeg A a + wdeg A u)) := by
            have h : (sdeg A b + sdeg A b' + 1) * (sdeg A a + wdeg A u) =
                sdeg A b * (sdeg A a + wdeg A u) + sdeg A b' * (sdeg A a + wdeg A u) + wdeg A (a :: u) := by
              simp only [wdeg]; ring
            rw [h, ksign_add, ksign_add]
            have hsq := ksign_mul_self (wdeg A (a :: u))
            calc
              ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) *
                  ksign (sdeg A b' * (sdeg A a + wdeg A u))
                  = 1 * (ksign (sdeg A b) * ksign (sdeg A b * (sdeg A a + wdeg A u)) *
                      ksign (sdeg A b' * (sdeg A a + wdeg A u))) := by ring
              _ = (ksign (wdeg A (a :: u)) * ksign (wdeg A (a :: u))) *
                    (ksign (sdeg A b) * ksign (sdeg A b * (sdeg A a + wdeg A u)) *
                      ksign (sdeg A b' * (sdeg A a + wdeg A u))) := by rw [hsq]
              _ = ksign (wdeg A (a :: u)) * ksign (sdeg A b) *
                    (ksign (sdeg A b * (sdeg A a + wdeg A u)) *
                      ksign (sdeg A b' * (sdeg A a + wdeg A u)) * ksign (wdeg A (a :: u))) := by ring
          have hs4 : ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) * ksign (wdeg A (a :: u)) =
              ksign (wdeg A (a :: u)) * ksign (sdeg A b) * ksign (sdeg A b * (sdeg A a + wdeg A u)) := by ring
          rw [hwa, hs3, hs4]; abel
      -- Combine `hhead_a`, `hhead_b`, and `hcomm_ab`!
      simp only [← mul_assoc]
      calc
        ksign (sdeg A a) • headMul A a (barShWord A u (b :: v)) +
          (ksign (sdeg A a) • consBar A a (barSh A (barD2Word A u) (Finsupp.single (b :: v) 1)) +
            (ksign (sdeg A a) * ksign (wdeg A u)) •
              consBar A a (barSh A (Finsupp.single u 1) (barD2Word A (b :: v)))) +
          ((ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
              headMul A b (barShWord A (a :: u) v) +
            ((ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
                consBar A b (barSh A (barD2Word A (a :: u)) (Finsupp.single v 1)) +
              (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) * ksign (wdeg A (a :: u))) •
                consBar A b (barSh A (Finsupp.single (a :: u) 1) (barD2Word A v))))
            = (ksign (sdeg A a) • headMul A a (barShWord A u (b :: v)) +
                ksign (sdeg A a) • consBar A a (barSh A (barD2Word A u) (Finsupp.single (b :: v) 1)) +
                (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
                  consBar A b (barSh A (barD2Word A (a :: u)) (Finsupp.single v 1))) +
              ((ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
                  headMul A b (barShWord A (a :: u) v) +
                (ksign (sdeg A a) * ksign (wdeg A u)) •
                  consBar A a (barSh A (Finsupp.single u 1) (barD2Word A (b :: v))) +
                (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b) * ksign (wdeg A (a :: u))) •
                  consBar A b (barSh A (Finsupp.single (a :: u) 1) (barD2Word A v))) := by abel
        _ = (ksign (sdeg A a) • (ksign (sdeg A b * wdeg A u) •
              (A.mul a b).sum (fun z c => c • consBar A z (barShWord A u v))) +
              (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (sdeg A b)) •
                (A.mul b a).sum (fun z c => c • consBar A z (barShWord A u v))) +
            (barSh A (barD2Word A (a :: u)) (Finsupp.single (b :: v) 1) +
              ksign (wdeg A (a :: u)) • barSh A (Finsupp.single (a :: u) 1) (barD2Word A (b :: v))) := by
            rw [hhead_a, hhead_b]; abel
        _ = barSh A (barD2Word A (a :: u)) (Finsupp.single (b :: v) 1) +
              ksign (wdeg A (a :: u)) • barSh A (Finsupp.single (a :: u) 1) (barD2Word A (b :: v)) := by
            rw [hcomm_ab, zero_add]

private lemma barD_barShWord (A : AugCDGA) (u v : List A.I) :
    barD A (barShWord A u v) =
      barSh A (barDWord A u) (Finsupp.single v 1) +
        ksign (wdeg A u) • barSh A (Finsupp.single u 1) (barDWord A v) := by
  rw [barD_eq_add, barD1_barShWord, barD2_barShWord]
  simp only [barDWord, barSh_add_left, barSh_add_right, smul_add]; abel

/-! ### Part 1(3): Coassociativity, counit, and `Δ ∘ d_B = d_{B⊗B} ∘ Δ` -/

private lemma barDeltaWord_cons (A : AugCDGA) (a : A.I) (w : List A.I) :
    barDeltaWord A (a :: w) =
      Finsupp.single ([], a :: w) 1 +
        (barDeltaWord A w).sum (fun p c => Finsupp.single (a :: p.1, p.2) c) := rfl

private lemma barDelta_coassoc (A : AugCDGA) (x : BarMod A) :
    barDeltaL A x = barDeltaR A x := by
  have hword : ∀ w : List A.I,
      barDeltaL A (Finsupp.single w 1) = barDeltaR A (Finsupp.single w 1) := by
    intro w
    induction w with
    | nil =>
      simp [barDeltaL, barDeltaR, barDelta, barDeltaWord]
    | cons a w ih =>
      unfold barDeltaL barDeltaR at ih ⊢
      rw [barDelta_single, one_smul] at ih ⊢
      simp only [barDeltaWord]
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        unfold Finsupp.sum; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _; dsimp only; rw [add_mul, Finsupp.single_add])]
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        unfold Finsupp.sum; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _; dsimp only; rw [add_mul, Finsupp.single_add])]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [barDeltaWord, one_mul]
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
      rw [Finsupp.sum_single_index (by simp)]
      rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by
        unfold Finsupp.sum; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _; dsimp only; rw [add_mul, Finsupp.single_add])]
      rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
      rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _; rw [add_mul, Finsupp.single_add])]
      have hL1 : (barDeltaWord A w).sum (fun p c =>
            (Finsupp.single (a :: p.1, p.2) c).sum (fun p' c' =>
              (barDeltaWord A p'.1).sum (fun q d => Finsupp.single (q.1, q.2, p'.2) (c' * d)))) =
          (barDeltaWord A w).sum (fun p c => Finsupp.single ([], a :: p.1, p.2) c) +
          (barDeltaWord A w).sum (fun p c =>
            (barDeltaWord A p.1).sum (fun q d => Finsupp.single (a :: q.1, q.2, p.2) (c * d))) := by
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [Finsupp.sum_single_index (by simp)]
        simp only [barDeltaWord]
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])]
        rw [Finsupp.sum_single_index (by simp), mul_one]
        congr 1
        rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])]
        apply sum_congr_support; intro q _
        rw [Finsupp.sum_single_index (by simp)]
      have hR1 : (barDeltaWord A w).sum (fun p c =>
            (Finsupp.single (a :: p.1, p.2) c).sum (fun p' c' =>
              (barDeltaWord A p'.2).sum (fun q d => Finsupp.single (p'.1, q.1, q.2) (c' * d)))) =
          (barDeltaWord A w).sum (fun p c =>
            (barDeltaWord A p.2).sum (fun q d => Finsupp.single (a :: p.1, q.1, q.2) (c * d))) := by
        apply sum_congr_support; intro p _
        rw [Finsupp.sum_single_index (by simp)]
      have hR0 : (barDeltaWord A w).sum (fun p c =>
            (Finsupp.single (a :: p.1, p.2) c).sum (fun q d => Finsupp.single (([] : List A.I), q.1, q.2) d)) =
          (barDeltaWord A w).sum (fun p c => Finsupp.single (([] : List A.I), a :: p.1, p.2) c) := by
        apply sum_congr_support; intro p _; rw [Finsupp.sum_single_index (by simp)]
      rw [hL1, hR1, hR0]
      have hmap : ∀ t : BarTensor3 A,
          t.sum (fun q c => Finsupp.single (a :: q.1, q.2.1, q.2.2) c) =
            t.sum (fun q c => Finsupp.single (a :: q.1, q.2.1, q.2.2) c) := fun _ => rfl
      have hpushL : (barDeltaWord A w).sum (fun p c =>
            (barDeltaWord A p.1).sum (fun q d => Finsupp.single (a :: q.1, q.2, p.2) (c * d))) =
          ((barDeltaWord A w).sum (fun p c =>
            (barDeltaWord A p.1).sum (fun q d => Finsupp.single (q.1, q.2, p.2) (c * d)))).sum
            (fun r e => Finsupp.single (a :: r.1, r.2.1, r.2.2) e) := by
        rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
        apply sum_congr_support; intro p _
        rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
        apply sum_congr_support; intro q _; rw [Finsupp.sum_single_index (by simp)]
      have hpushR : (barDeltaWord A w).sum (fun p c =>
            (barDeltaWord A p.2).sum (fun q d => Finsupp.single (a :: p.1, q.1, q.2) (c * d))) =
          ((barDeltaWord A w).sum (fun p c =>
            (barDeltaWord A p.2).sum (fun q d => Finsupp.single (p.1, q.1, q.2) (c * d)))).sum
            (fun r e => Finsupp.single (a :: r.1, r.2.1, r.2.2) e) := by
        rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
        apply sum_congr_support; intro p _
        rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
        apply sum_congr_support; intro q _; rw [Finsupp.sum_single_index (by simp)]
      rw [hpushL, hpushR, ih, Finsupp.sum_single_index (by simp)]; abel
  induction x using Finsupp.induction_linear with
  | zero => simp [barDeltaL, barDeltaR, barDelta_zero]
  | add x y ihx ihy =>
    unfold barDeltaL barDeltaR at ihx ihy ⊢
    rw [barDelta_add]
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
      unfold Finsupp.sum; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _; dsimp only; rw [add_mul, Finsupp.single_add])]
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
      unfold Finsupp.sum; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _; dsimp only; rw [add_mul, Finsupp.single_add])]
    rw [ihx, ihy]
  | single w c =>
    have hL : barDeltaL A (Finsupp.single w c) = c • barDeltaL A (Finsupp.single w 1) := by
      unfold barDeltaL
      rw [barDelta_single, barDelta_single, one_smul, Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
      apply sum_congr_support; intro p _
      rw [smul_finsupp_sum]
      apply sum_congr_support; intro q _; rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]
    have hR : barDeltaR A (Finsupp.single w c) = c • barDeltaR A (Finsupp.single w 1) := by
      unfold barDeltaR
      rw [barDelta_single, barDelta_single, one_smul, Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
      apply sum_congr_support; intro p _
      rw [smul_finsupp_sum]
      apply sum_congr_support; intro q _; rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [hL, hR, hword w]

private lemma barDelta_counit (A : AugCDGA) (x : BarMod A) :
    (barDelta A x).sum (fun p c => (c * barEps A (Finsupp.single p.1 (1 : ℚ))) • Finsupp.single p.2 (1 : ℚ)) = x ∧
    (barDelta A x).sum (fun p c => (c * barEps A (Finsupp.single p.2 (1 : ℚ))) • Finsupp.single p.1 (1 : ℚ)) = x := by
  have hword : ∀ w : List A.I,
      (barDeltaWord A w).sum (fun p c => (c * barEps A (Finsupp.single p.1 (1 : ℚ))) • Finsupp.single p.2 (1 : ℚ)) =
        Finsupp.single w 1 ∧
      (barDeltaWord A w).sum (fun p c => (c * barEps A (Finsupp.single p.2 (1 : ℚ))) • Finsupp.single p.1 (1 : ℚ)) =
        Finsupp.single w 1 := by
    intro w
    induction w with
    | nil => simp [barDeltaWord, barEps]
    | cons a w ih =>
      simp only [barDeltaWord]
      constructor
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_mul, add_smul])]
        rw [Finsupp.sum_single_index (by simp)]
        have h0 : ((barDeltaWord A w).sum (fun p c => Finsupp.single (a :: p.1, p.2) c)).sum
            (fun p c => (c * barEps A (Finsupp.single p.1 (1 : ℚ))) • Finsupp.single p.2 (1 : ℚ)) = 0 := by
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [add_mul, add_smul])]
          rw [Finsupp.sum]; apply Finset.sum_eq_zero; intro p _
          rw [Finsupp.sum_single_index (by simp)]
          have : barEps A (Finsupp.single (a :: p.1) 1) = 0 := by
            simp [barEps]
          rw [this, mul_zero, zero_smul]
        rw [h0, add_zero]
        simp [barEps]
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_mul, add_smul])]
        rw [Finsupp.sum_single_index (by simp)]
        have hnil : barEps A (Finsupp.single (a :: w) 1) = 0 := by simp [barEps]
        rw [hnil, mul_zero, zero_smul, zero_add]
        rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [add_mul, add_smul])]
        have hpush : (barDeltaWord A w).sum (fun p c =>
              (Finsupp.single (a :: p.1, p.2) c).sum
                (fun q d => (d * barEps A (Finsupp.single q.2 (1 : ℚ))) • Finsupp.single q.1 (1 : ℚ))) =
            consBar A a ((barDeltaWord A w).sum (fun p c =>
              (c * barEps A (Finsupp.single p.2 (1 : ℚ))) • Finsupp.single p.1 (1 : ℚ))) := by
          rw [consBar_sum]
          apply sum_congr_support; intro p _
          rw [Finsupp.sum_single_index (by simp), consBar_smul, consBar_single]
        rw [hpush, ih.2, consBar_single]
  induction x using Finsupp.induction_linear with
  | zero => simp [barDelta_zero]
  | add x y ihx ihy =>
    rw [barDelta_add]
    constructor
    · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_mul, add_smul]), ihx.1, ihy.1]
    · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_mul, add_smul]), ihx.2, ihy.2]
  | single w c =>
    rw [barDelta_single]
    constructor
    · rw [Finsupp.sum_smul_index' (fun _ => by simp)]
      have h : (barDeltaWord A w).sum (fun p d => ((c • d) * barEps A (Finsupp.single p.1 (1 : ℚ))) • Finsupp.single p.2 (1 : ℚ)) =
          c • (barDeltaWord A w).sum (fun p d => (d * barEps A (Finsupp.single p.1 (1 : ℚ))) • Finsupp.single p.2 (1 : ℚ)) := by
        rw [smul_finsupp_sum]
        apply sum_congr_support; intro p _; rw [smul_smul, smul_eq_mul, mul_assoc]
      rw [h, (hword w).1, Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [Finsupp.sum_smul_index' (fun _ => by simp)]
      have h : (barDeltaWord A w).sum (fun p d => ((c • d) * barEps A (Finsupp.single p.2 (1 : ℚ))) • Finsupp.single p.1 (1 : ℚ)) =
          c • (barDeltaWord A w).sum (fun p d => (d * barEps A (Finsupp.single p.2 (1 : ℚ))) • Finsupp.single p.1 (1 : ℚ)) := by
        rw [smul_finsupp_sum]
        apply sum_congr_support; intro p _; rw [smul_smul, smul_eq_mul, mul_assoc]
      rw [h, (hword w).2, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Prepend `a` to the left factor of a tensor in `B(A) ⊗ B(A)`. -/
private def consLeft (A : AugCDGA) (a : A.I) (t : BarTensor A) : BarTensor A :=
  t.sum (fun p c => Finsupp.single (a :: p.1, p.2) c)

private lemma consLeft_zero (A : AugCDGA) (a : A.I) : consLeft A a 0 = 0 := by simp [consLeft]
private lemma consLeft_single (A : AugCDGA) (a : A.I) (u v : List A.I) (c : ℚ) :
    consLeft A a (Finsupp.single (u, v) c) = Finsupp.single (a :: u, v) c := by simp [consLeft]
private lemma consLeft_add (A : AugCDGA) (a : A.I) (t₁ t₂ : BarTensor A) :
    consLeft A a (t₁ + t₂) = consLeft A a t₁ + consLeft A a t₂ := by
  unfold consLeft
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])
private lemma consLeft_neg (A : AugCDGA) (a : A.I) (t : BarTensor A) :
    consLeft A a (-t) = -consLeft A a t := by
  have h : consLeft A a (-t) + consLeft A a t = 0 := by rw [← consLeft_add, neg_add_cancel, consLeft_zero]
  exact eq_neg_of_add_eq_zero_left h
private lemma consLeft_smul (A : AugCDGA) (a : A.I) (c : ℚ) (t : BarTensor A) :
    consLeft A a (c • t) = c • consLeft A a t := by
  unfold consLeft
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro p _; rw [Finsupp.smul_single, smul_eq_mul]
private lemma consLeft_sum {α : Type*} (A : AugCDGA) (a : A.I) (f : α →₀ ℚ) (g : α → ℚ → BarTensor A) :
    consLeft A a (f.sum g) = f.sum (fun i c => consLeft A a (g i c)) :=
  map_finsupp_sum (consLeft A a) (consLeft_zero A a) (consLeft_add A a) f g

private lemma barDelta_consBar (A : AugCDGA) (a : A.I) (x : BarMod A) :
    barDelta A (consBar A a x) =
      (consBar A a x).sum (fun w c => Finsupp.single ([], w) c) + consLeft A a (barDelta A x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [consBar_zero, barDelta_zero, consLeft_zero]
  | add x y ihx ihy =>
    rw [consBar_add, barDelta_add, barDelta_add, consLeft_add, ihx, ihy]
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]; abel
  | single w c =>
    rw [consBar_single, barDelta_single, barDelta_single, consLeft_smul]
    simp only [barDeltaWord, smul_add]
    rw [Finsupp.sum_single_index (by simp), Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

private lemma barDelta_barD (A : AugCDGA) (x : BarMod A) :
    barDelta A (barD A x) = barTensorD A (barDelta A x) := by
  have hword : ∀ w : List A.I,
      barDelta A (barDWord A w) = barTensorD A (barDeltaWord A w) := by
    intro w
    induction w with
    | nil =>
      simp [barDWord, barD1Word, barD2Word, barDelta_zero, barDeltaWord, barTensorD_single]
    | cons a w ih =>
      -- Compute RHS `barTensorD A (barDeltaWord A (a :: w))`
      have hR : barTensorD A (barDeltaWord A (a :: w)) =
          (barDWord A (a :: w)).sum (fun v c => Finsupp.single ([], v) c) +
          barTensorD A (consLeft A a (barDeltaWord A w)) := by
        rw [show barDeltaWord A (a :: w) =
          Finsupp.single ([], a :: w) 1 + consLeft A a (barDeltaWord A w) from by simp only [barDeltaWord, consLeft]]
        rw [barTensorD_add, barTensorD_single, one_smul]
        simp only [barDWord, barD1Word, barD2Word, add_zero, Finsupp.sum_zero_index, zero_add,
          wdeg, ksign_zero, one_smul]
      -- Expand `barTensorD A (consLeft A a t)` on any `t = barDeltaWord A w`
      have hconsL_d : ∀ t : BarTensor A,
          barTensorD A (consLeft A a t) =
            -(A.d a).sum (fun a' c => c • consLeft A a' t) +
            ksign (sdeg A a) • consLeft A a (barTensorD A t) +
            ksign (sdeg A a) • t.sum (fun p c => match p.1 with
              | [] => 0
              | b :: u' => c • (A.mul a b).sum (fun z d => Finsupp.single (z :: u', p.2) d)) := by
        intro t
        induction t using Finsupp.induction_linear with
        | zero => simp [consLeft_zero, barTensorD_zero]
        | add t₁ t₂ ih1 ih2 =>
          rw [consLeft_add, barTensorD_add, barTensorD_add, consLeft_add, ih1, ih2, smul_add]
          have hs1 : (A.d a).sum (fun a' c => c • consLeft A a' (t₁ + t₂)) =
              (A.d a).sum (fun a' c => c • consLeft A a' t₁) +
                (A.d a).sum (fun a' c => c • consLeft A a' t₂) := by
            rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro a' _; rw [consLeft_add, smul_add]
          have hs2 : (t₁ + t₂).sum (fun p c => match p.1 with
                | [] => 0
                | b :: u' => c • (A.mul a b).sum (fun z d => Finsupp.single (z :: u', p.2) d)) =
              t₁.sum (fun p c => match p.1 with
                | [] => 0
                | b :: u' => c • (A.mul a b).sum (fun z d => Finsupp.single (z :: u', p.2) d)) +
              t₂.sum (fun p c => match p.1 with
                | [] => 0
                | b :: u' => c • (A.mul a b).sum (fun z d => Finsupp.single (z :: u', p.2) d)) := by
            apply Finsupp.sum_add_index'
            · intro p; cases p.1 <;> simp
            · intro p c₁ c₂; cases p.1 <;> simp [add_smul]
          rw [hs1, hs2, smul_add]; abel
        | single p c =>
          rcases p with ⟨u, v⟩
          rw [consLeft_single, barTensorD_single, barTensorD_single, consLeft_smul, consLeft_add,
            consLeft_smul, smul_comm (ksign (sdeg A a)) c]
          simp only [barDWord, barD1Word, wdeg, ksign_add]
          cases u with
          | nil =>
            simp only [barD2Word, barD1Word, add_zero, consBar_zero, smul_zero]
            rw [Finsupp.sum_single_index (by simp)]
            have hd1 : (-(A.d a).sum (fun a' d => Finsupp.single [a'] d)).sum
                (fun u' c₁ => Finsupp.single (u', v) c₁) =
                -(A.d a).sum (fun a' d => Finsupp.single ([a'], v) d) := by
              have : (-(A.d a).sum (fun a' d => Finsupp.single [a'] d)) =
                  (-1 : ℚ) • (A.d a).sum (fun a' d => Finsupp.single [a'] d) := by simp
              rw [this, Finsupp.sum_smul_index' (fun _ => by simp),
                Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [smul_add, Finsupp.single_add]),
                neg_finsupp_sum]
              apply sum_congr_support; intro a' _
              rw [Finsupp.sum_single_index (by simp), neg_one_smul, Finsupp.single_neg]
            rw [hd1, smul_add, smul_neg]
            have ha' : c • (A.d a).sum (fun a' d => Finsupp.single ([a'], v) d) =
                (A.d a).sum (fun a' d => d • consLeft A a' (Finsupp.single ([], v) c)) := by
              rw [smul_finsupp_sum]
              apply sum_congr_support; intro a' _
              rw [consLeft_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
            have hv' : (barD1Word A v + barD2Word A v).sum (fun v' c₂ => consLeft A a (Finsupp.single ([], v') c₂)) =
                (barD1Word A v + barD2Word A v).sum (fun v' c₂ => Finsupp.single ([a], v') c₂) := by
              apply sum_congr_support; intro v' _; rw [consLeft_single]
            rw [Finsupp.sum_zero_index, consLeft_zero, zero_add, consLeft_sum, hv', ← ha', smul_smul, smul_smul]
            simp only [wdeg, ksign_zero, mul_one, one_smul, smul_zero, add_zero]
          | cons b u' =>
            simp only [barD2Word]
            rw [Finsupp.sum_single_index (by dsimp only; simp)]
            dsimp only
            have hadd_sum : ∀ (x y : BarMod A),
                (x + y).sum (fun u' c₁ => Finsupp.single (u', v) c₁) =
                  x.sum (fun u' c₁ => Finsupp.single (u', v) c₁) +
                    y.sum (fun u' c₁ => Finsupp.single (u', v) c₁) := fun x y =>
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])
            have hsmul_sum : ∀ (k : ℚ) (x : BarMod A),
                (k • x).sum (fun u' c₁ => Finsupp.single (u', v) c₁) =
                  k • x.sum (fun u' c₁ => Finsupp.single (u', v) c₁) := by
              intro k x
              rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
              apply sum_congr_support; intro u' _; rw [Finsupp.smul_single, smul_eq_mul]
            have hneg_sum : ∀ (x : BarMod A),
                (-x).sum (fun u' c₁ => Finsupp.single (u', v) c₁) =
                  -x.sum (fun u' c₁ => Finsupp.single (u', v) c₁) := by
              intro x; rw [← neg_one_smul ℚ x, hsmul_sum, neg_one_smul]
            have hcons_sum : ∀ (x : BarMod A),
                (consBar A a x).sum (fun u' c₁ => Finsupp.single (u', v) c₁) =
                  consLeft A a (x.sum (fun u' c₁ => Finsupp.single (u', v) c₁)) := by
              intro x
              unfold consBar
              rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add]), consLeft_sum]
              apply sum_congr_support; intro w' _
              rw [Finsupp.sum_single_index (by simp), consLeft_single]
            rw [hadd_sum, hadd_sum, hadd_sum, hneg_sum, hsmul_sum, hsmul_sum, hsmul_sum,
              hcons_sum, hcons_sum, hadd_sum, consLeft_sum, consLeft_sum, consLeft_sum]
            have hv' : (barD1Word A v + barD2Word A v).sum (fun v' c₂ => consLeft A a (Finsupp.single (b :: u', v') c₂)) =
                (barD1Word A v + barD2Word A v).sum (fun v' c₂ => Finsupp.single (a :: b :: u', v') c₂) := by
              apply sum_congr_support; intro v' _; rw [consLeft_single]
            rw [hv']
            have hda' : c • ((A.d a).sum (fun a' d => Finsupp.single (a' :: b :: u') d)).sum
                (fun u' c₁ => Finsupp.single (u', v) c₁) =
                (A.d a).sum (fun a' d => d • consLeft A a' (Finsupp.single (b :: u', v) c)) := by
              rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add]),
                smul_finsupp_sum]
              apply sum_congr_support; intro a' _
              rw [Finsupp.sum_single_index (by simp), consLeft_single, Finsupp.smul_single,
                Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
            have hmul' : ((A.mul a b).sum (fun z d => Finsupp.single (z :: u') d)).sum
                (fun u' c₁ => Finsupp.single (u', v) c₁) =
                (A.mul a b).sum (fun z d => Finsupp.single (z :: u', v) d) := by
              rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
              apply sum_congr_support; intro z _; rw [Finsupp.sum_single_index (by simp)]
            rw [smul_add, smul_add, smul_add, smul_neg, hda', hmul']
            simp only [smul_add, smul_smul, wdeg]
            have hcomm1 : c * (ksign (sdeg A a) * ksign (sdeg A b + wdeg A u')) =
                ksign (sdeg A a) * c * ksign (sdeg A b + wdeg A u') := by ring
            have hcomm2 : c * ksign (sdeg A a) = ksign (sdeg A a) * c := by ring
            rw [hcomm1, hcomm2, consLeft_add, smul_add, consLeft_sum, consLeft_sum]; abel
      rw [hR, hconsL_d, ← ih]
      -- Now expand LHS `barDelta A (barDWord A (a :: w))`
      cases w with
      | nil =>
        simp only [barDWord, barD1Word, barD2Word, add_zero, barDeltaWord, consBar_zero, smul_zero]
        rw [Finsupp.sum_single_index (by simp), barDelta_neg, barDelta_sum, barDelta_zero, consLeft_zero, smul_zero, add_zero, add_zero]
        have hda : (A.d a).sum (fun a' c => barDelta A (Finsupp.single [a'] c)) =
            (A.d a).sum (fun a' c => Finsupp.single ([], [a']) c) +
              (A.d a).sum (fun a' c => c • consLeft A a' (Finsupp.single ([], []) 1)) := by
          rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a' _
          rw [barDelta_single]
          simp only [barDeltaWord, smul_add]
          rw [Finsupp.sum_single_index (by simp), consLeft_single]
          simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hda]
        have hneg : (-(A.d a).sum (fun a' c => Finsupp.single [a'] c)).sum
            (fun v c => Finsupp.single (([] : List A.I), v) c) =
            -(A.d a).sum (fun a' c => Finsupp.single (([] : List A.I), [a']) c) := by
          rw [← neg_one_smul ℚ _, Finsupp.sum_smul_index' (fun _ => by simp),
            Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [smul_add, Finsupp.single_add]),
            neg_finsupp_sum]
          apply sum_congr_support; intro a' _
          rw [Finsupp.sum_single_index (by simp), neg_one_smul, Finsupp.single_neg]
        rw [hneg]; abel
      | cons b w' =>
        have hL_eq : barDWord A (a :: b :: w') =
            -(A.d a).sum (fun a' c => Finsupp.single (a' :: b :: w') c) +
            ksign (sdeg A a) • (A.mul a b).sum (fun z d => Finsupp.single (z :: w') d) +
            ksign (sdeg A a) • consBar A a (barDWord A (b :: w')) := by
          simp only [barDWord, barD1Word, barD2Word, consBar_add, smul_add]; abel
        rw [hL_eq, barDelta_add, barDelta_add, barDelta_neg, barDelta_smul, barDelta_smul,
          barDelta_sum, barDelta_sum, barDelta_consBar]
        -- Expand `barDelta (single (a' :: b :: w') c)` and `barDelta (single (z :: w') d)`
        have hda : (A.d a).sum (fun a' c => barDelta A (Finsupp.single (a' :: b :: w') c)) =
            (A.d a).sum (fun a' c => Finsupp.single ([], a' :: b :: w') c) +
            (A.d a).sum (fun a' c => c • consLeft A a' (barDeltaWord A (b :: w'))) := by
          rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a' _
          rw [barDelta_single]
          simp only [barDeltaWord, smul_add]
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rfl
        have hmul : (A.mul a b).sum (fun z d => barDelta A (Finsupp.single (z :: w') d)) =
            (A.mul a b).sum (fun z d => Finsupp.single ([], z :: w') d) +
            (A.mul a b).sum (fun z d => d • consLeft A z (barDeltaWord A w')) := by
          rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro z _
          rw [barDelta_single]
          simp only [barDeltaWord, smul_add]
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rfl
        have hmatch_mul :
            (barDeltaWord A (b :: w')).sum (fun p c => match p.1 with
              | [] => 0
              | b' :: u' => c • (A.mul a b').sum (fun z d => Finsupp.single (z :: u', p.2) d)) =
            (A.mul a b).sum (fun z d => d • consLeft A z (barDeltaWord A w')) := by
          simp only [barDeltaWord]
          rw [Finsupp.sum_add_index' (fun p => by cases p.1 <;> simp)
            (fun p c₁ c₂ => by cases p.1 <;> simp [add_smul])]
          rw [Finsupp.sum_single_index (by simp), zero_add]
          rw [Finsupp.sum_sum_index (fun p => by cases p.1 <;> simp)
            (fun p c₁ c₂ => by cases p.1 <;> simp [add_smul])]
          have h1 : (barDeltaWord A w').sum (fun p c =>
                (Finsupp.single (b :: p.1, p.2) c).sum (fun q e => match q.1 with
                  | [] => 0
                  | b' :: u' => e • (A.mul a b').sum (fun z d => Finsupp.single (z :: u', q.2) d))) =
              (barDeltaWord A w').sum (fun p c =>
                (A.mul a b).sum (fun z d => Finsupp.single (z :: p.1, p.2) (c * d))) := by
            apply sum_congr_support; intro p _
            rw [Finsupp.sum_single_index (by dsimp only; simp)]
            dsimp only
            rw [smul_finsupp_sum]
            apply sum_congr_support; intro z _; rw [Finsupp.smul_single, smul_eq_mul]
          have h2 : (A.mul a b).sum (fun z d => d • consLeft A z (barDeltaWord A w')) =
              (A.mul a b).sum (fun z d =>
                (barDeltaWord A w').sum (fun p c => Finsupp.single (z :: p.1, p.2) (c * d))) := by
            apply sum_congr_support; intro z _
            unfold consLeft; rw [smul_finsupp_sum]
            apply sum_congr_support; intro p _; rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
          rw [h1, h2]
          unfold Finsupp.sum
          exact Finset.sum_comm
        have hnil_sum :
            (-(A.d a).sum (fun a' c => Finsupp.single (a' :: b :: w') c) +
              ksign (sdeg A a) • (A.mul a b).sum (fun z d => Finsupp.single (z :: w') d) +
              ksign (sdeg A a) • consBar A a (barDWord A (b :: w'))).sum
                (fun v c => Finsupp.single (([] : List A.I), v) c) =
            -(A.d a).sum (fun a' c => Finsupp.single (([] : List A.I), a' :: b :: w') c) +
            ksign (sdeg A a) • (A.mul a b).sum (fun z d => Finsupp.single (([] : List A.I), z :: w') d) +
            ksign (sdeg A a) • (consBar A a (barDWord A (b :: w'))).sum
              (fun v c => Finsupp.single (([] : List A.I), v) c) := by
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])]
          rw [← neg_one_smul ℚ _, Finsupp.sum_smul_index' (fun _ => by simp),
            Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum_smul_index' (fun _ => by simp)]
          congr 1
          · congr 1
            · rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [smul_add, Finsupp.single_add]),
                neg_finsupp_sum]
              apply sum_congr_support; intro a' _
              rw [Finsupp.sum_single_index (by simp), neg_one_smul, Finsupp.single_neg]
            · rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by rw [smul_add, Finsupp.single_add]),
                smul_finsupp_sum]
              apply sum_congr_support; intro z _
              rw [Finsupp.sum_single_index (by simp), Finsupp.smul_single]
          · rw [smul_finsupp_sum]
            apply sum_congr_support; intro v _; rw [Finsupp.smul_single]
        rw [hda, hmul, hmatch_mul, hnil_sum, smul_add, smul_add]; abel
  induction x using Finsupp.induction_linear with
  | zero => simp [barD_zero, barDelta_zero, barTensorD_zero]
  | add x y ihx ihy => rw [barD_add, barDelta_add, barDelta_add, barTensorD_add, ihx, ihy]
  | single w c => rw [barD_single, barDelta_smul, barDelta_single, barTensorD_smul, hword w]

/-! ### Part 1(4): Bialgebra compatibility `Δ ∘ sh = barTensorSh ∘ (Δ ⊗ Δ)` -/

private lemma wdeg_barDeltaWord (A : AugCDGA) (w : List A.I) :
    ∀ p, barDeltaWord A w p ≠ 0 → wdeg A p.1 + wdeg A p.2 = wdeg A w := by
  induction w with
  | nil =>
    intro p hp
    simp only [barDeltaWord] at hp
    have h : ([], []) = p := by by_contra hne; exact hp (Finsupp.single_eq_of_ne (Ne.symm hne))
    subst h; simp [wdeg]
  | cons a w ih =>
    intro p hp
    simp only [barDeltaWord, Finsupp.add_apply] at hp
    by_cases h1 : Finsupp.single ([], a :: w) (1 : ℚ) p ≠ 0
    · have h : ([], a :: w) = p := by by_contra hne; exact h1 (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst h; simp [wdeg]
    · push Not at h1
      rw [h1, zero_add, Finsupp.sum_apply] at hp
      obtain ⟨q, hq, hqp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      have hEq : (a :: q.1, q.2) = p := by by_contra hne; exact hqp (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst hEq
      have hqd := ih q (Finsupp.mem_support_iff.mp hq)
      simp only [wdeg] at hqd ⊢; omega

private lemma barTensorSh_single (A : AugCDGA) (u₁ u₂ v₁ v₂ : List A.I) (c₁ c₂ : ℚ) :
    barTensorSh A (Finsupp.single (u₁, u₂) c₁) (Finsupp.single (v₁, v₂) c₂) =
      (c₁ * c₂ * ksign (wdeg A u₂ * wdeg A v₁)) •
        (barShWord A u₁ v₁).sum (fun u d₁ =>
          (barShWord A u₂ v₂).sum (fun v d₂ => Finsupp.single (u, v) (d₁ * d₂))) := by
  simp [barTensorSh]

private lemma barDelta_barShWord (A : AugCDGA) (u v : List A.I) :
    barDelta A (barShWord A u v) =
      barTensorSh A (barDeltaWord A u) (barDeltaWord A v) := by
  induction u generalizing v with
  | nil =>
    rw [barShWord_nil_left, barDelta_single, one_smul]
    simp only [barDeltaWord, barTensorSh]
    rw [Finsupp.sum_single_index (by simp)]
    conv_lhs => rw [← Finsupp.sum_single (barDeltaWord A v)]
    apply sum_congr_support; intro q _
    simp only [wdeg, Nat.zero_mul, ksign_zero, one_mul, mul_one, barShWord_nil_left]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_one,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  | cons a u ihu =>
    induction v with
    | nil =>
      rw [barShWord_nil_right, barDelta_single, one_smul]
      conv_lhs => rw [← Finsupp.sum_single (barDeltaWord A (a :: u))]
      unfold barTensorSh
      rw [show barDeltaWord A [] = Finsupp.single ([], []) 1 from rfl]
      apply sum_congr_support; intro p _
      rw [Finsupp.sum_single_index (by simp)]
      simp only [wdeg, Nat.mul_zero, ksign_zero, mul_one, barShWord_nil_right]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_one,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    | cons b v ihv =>
      -- LHS via `barDelta_consBar`
      conv_lhs => simp only [barShWord]
      rw [barDelta_add, barDelta_smul, barDelta_consBar, barDelta_consBar, ihu (b :: v), ihv]
      have hnil :
          (consBar A a (barShWord A u (b :: v))).sum (fun w c => Finsupp.single ([], w) c) +
            ksign (sdeg A b * (sdeg A a + wdeg A u)) •
              (consBar A b (barShWord A (a :: u) v)).sum (fun w c => Finsupp.single ([], w) c) =
          barTensorSh A (Finsupp.single ([], a :: u) 1) (Finsupp.single ([], b :: v) 1) := by
        rw [barTensorSh_single]
        simp only [wdeg, Nat.mul_zero, ksign_zero, mul_one, one_smul, barShWord_nil_left]
        rw [Finsupp.sum_single_index (by simp)]
        have hsh : (barShWord A (a :: u) (b :: v)).sum (fun w d => Finsupp.single (([] : List A.I), w) (1 * d)) =
            (barShWord A (a :: u) (b :: v)).sum (fun w d => Finsupp.single (([] : List A.I), w) d) := by
          apply sum_congr_support; intro w _; rw [one_mul]
        rw [hsh]
        conv_rhs => simp only [barShWord]
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add]),
          Finsupp.sum_smul_index' (fun _ => by simp)]
        congr 1
        rw [smul_finsupp_sum]
        apply sum_congr_support; intro w _; rw [Finsupp.smul_single, smul_eq_mul]
      -- Expand RHS `barTensorSh A (barDeltaWord A (a :: u)) (barDeltaWord A (b :: v))`
      have hR : barTensorSh A (barDeltaWord A (a :: u)) (barDeltaWord A (b :: v)) =
          barTensorSh A (Finsupp.single ([], a :: u) 1) (Finsupp.single ([], b :: v) 1) +
          barTensorSh A (Finsupp.single ([], a :: u) 1) (consLeft A b (barDeltaWord A v)) +
          barTensorSh A (consLeft A a (barDeltaWord A u)) (Finsupp.single ([], b :: v) 1) +
          barTensorSh A (consLeft A a (barDeltaWord A u)) (consLeft A b (barDeltaWord A v)) := by
        conv_lhs =>
          rw [show barDeltaWord A (a :: u) = Finsupp.single ([], a :: u) 1 + consLeft A a (barDeltaWord A u) from rfl,
            show barDeltaWord A (b :: v) = Finsupp.single ([], b :: v) 1 + consLeft A b (barDeltaWord A v) from rfl]
        rw [barTensorSh_add_left, barTensorSh_add_right, barTensorSh_add_right]; abel
      -- Key identity: `barTensorSh (consLeft a t) (consLeft b s)` splits via `barShWord`
      have hcons_cons :
          barTensorSh A (consLeft A a (barDeltaWord A u)) (consLeft A b (barDeltaWord A v)) =
          consLeft A a (barTensorSh A (barDeltaWord A u) (consLeft A b (barDeltaWord A v))) +
          ksign (sdeg A b * (sdeg A a + wdeg A u)) •
            consLeft A b (barTensorSh A (consLeft A a (barDeltaWord A u)) (barDeltaWord A v)) := by
        conv_lhs => unfold consLeft
        rw [barTensorSh_sum_left]
        have hLHS : (barDeltaWord A u).sum (fun p c₁ =>
              barTensorSh A (Finsupp.single (a :: p.1, p.2) c₁)
                ((barDeltaWord A v).sum (fun q c₂ => Finsupp.single (b :: q.1, q.2) c₂))) =
            (barDeltaWord A u).sum (fun p c₁ => (barDeltaWord A v).sum (fun q c₂ =>
              (c₁ * c₂ * ksign (wdeg A p.2 * (sdeg A b + wdeg A q.1))) •
                ((consBar A a (barShWord A p.1 (b :: q.1))).sum (fun w₁ d₁ =>
                    (barShWord A p.2 q.2).sum (fun w₂ d₂ => Finsupp.single (w₁, w₂) (d₁ * d₂))) +
                  ksign (sdeg A b * (sdeg A a + wdeg A p.1)) •
                    (consBar A b (barShWord A (a :: p.1) q.1)).sum (fun w₁ d₁ =>
                      (barShWord A p.2 q.2).sum (fun w₂ d₂ => Finsupp.single (w₁, w₂) (d₁ * d₂)))))) := by
          apply sum_congr_support; intro p _
          rw [barTensorSh_sum_right]
          apply sum_congr_support; intro q _
          rw [barTensorSh_single]
          simp only [wdeg, barShWord]
          congr 1
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
            rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro w₂ _; rw [add_mul, Finsupp.single_add])]
          congr 1
          rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
          apply sum_congr_support; intro w₁ _
          rw [smul_finsupp_sum]
          apply sum_congr_support; intro w₂ _; rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]
        have hA : consLeft A a (barTensorSh A (barDeltaWord A u) (consLeft A b (barDeltaWord A v))) =
            (barDeltaWord A u).sum (fun p c₁ => (barDeltaWord A v).sum (fun q c₂ =>
              (c₁ * c₂ * ksign (wdeg A p.2 * (sdeg A b + wdeg A q.1))) •
                (consBar A a (barShWord A p.1 (b :: q.1))).sum (fun w₁ d₁ =>
                  (barShWord A p.2 q.2).sum (fun w₂ d₂ => Finsupp.single (w₁, w₂) (d₁ * d₂))))) := by
          rw [show consLeft A b (barDeltaWord A v) = (barDeltaWord A v).sum (fun q c₂ => Finsupp.single (b :: q.1, q.2) c₂) from rfl,
            barTensorSh_sum_right, consLeft_sum]
          unfold barTensorSh
          rw [Finsupp.sum_comm]
          apply sum_congr_support; intro p _
          rw [consLeft_sum]
          apply sum_congr_support; intro q _
          rw [Finsupp.sum_single_index (by simp), consLeft_smul, consLeft_sum]
          congr 1
          unfold consBar
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by
            rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro w₂ _; rw [add_mul, Finsupp.single_add])]
          apply sum_congr_support; intro w₁ _
          rw [Finsupp.sum_single_index (by simp), consLeft_sum]
          apply sum_congr_support; intro w₂ _; rw [consLeft_single]
        have hB : ksign (sdeg A b * (sdeg A a + wdeg A u)) •
              consLeft A b (barTensorSh A (consLeft A a (barDeltaWord A u)) (barDeltaWord A v)) =
            (barDeltaWord A u).sum (fun p c₁ => (barDeltaWord A v).sum (fun q c₂ =>
              (c₁ * c₂ * ksign (wdeg A p.2 * (sdeg A b + wdeg A q.1)) *
                ksign (sdeg A b * (sdeg A a + wdeg A p.1))) •
                (consBar A b (barShWord A (a :: p.1) q.1)).sum (fun w₁ d₁ =>
                  (barShWord A p.2 q.2).sum (fun w₂ d₂ => Finsupp.single (w₁, w₂) (d₁ * d₂))))) := by
          rw [show consLeft A a (barDeltaWord A u) = (barDeltaWord A u).sum (fun p c₁ => Finsupp.single (a :: p.1, p.2) c₁) from rfl,
            barTensorSh_sum_left, consLeft_sum, smul_finsupp_sum]
          apply sum_congr_support; intro p hp
          unfold barTensorSh
          rw [Finsupp.sum_single_index (by simp), consLeft_sum, smul_finsupp_sum]
          apply sum_congr_support; intro q _
          rw [consLeft_smul, smul_smul, consLeft_sum]
          have hpu := wdeg_barDeltaWord A u p hp
          have hsign : ksign (sdeg A b * (sdeg A a + wdeg A u)) *
                (barDeltaWord A u p * barDeltaWord A v q * ksign (wdeg A p.2 * wdeg A q.1)) =
              barDeltaWord A u p * barDeltaWord A v q *
                ksign (wdeg A p.2 * (sdeg A b + wdeg A q.1)) *
                ksign (sdeg A b * (sdeg A a + wdeg A p.1)) := by
            have heq : sdeg A b * (sdeg A a + wdeg A u) + wdeg A p.2 * wdeg A q.1 =
                wdeg A p.2 * (sdeg A b + wdeg A q.1) + sdeg A b * (sdeg A a + wdeg A p.1) := by
              rw [← hpu]; ring
            calc
              ksign (sdeg A b * (sdeg A a + wdeg A u)) *
                  (barDeltaWord A u p * barDeltaWord A v q * ksign (wdeg A p.2 * wdeg A q.1))
                  = barDeltaWord A u p * barDeltaWord A v q *
                      (ksign (sdeg A b * (sdeg A a + wdeg A u)) * ksign (wdeg A p.2 * wdeg A q.1)) := by ring
              _ = barDeltaWord A u p * barDeltaWord A v q *
                    ksign (sdeg A b * (sdeg A a + wdeg A u) + wdeg A p.2 * wdeg A q.1) := by rw [← ksign_add]
              _ = barDeltaWord A u p * barDeltaWord A v q *
                    ksign (wdeg A p.2 * (sdeg A b + wdeg A q.1) + sdeg A b * (sdeg A a + wdeg A p.1)) := by rw [heq]
              _ = barDeltaWord A u p * barDeltaWord A v q *
                    ksign (wdeg A p.2 * (sdeg A b + wdeg A q.1)) *
                    ksign (sdeg A b * (sdeg A a + wdeg A p.1)) := by rw [ksign_add]; ring
          rw [hsign]
          congr 1
          unfold consBar
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by
            rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro w₂ _; rw [add_mul, Finsupp.single_add])]
          apply sum_congr_support; intro w₁ _
          rw [Finsupp.sum_single_index (by simp), consLeft_sum]
          apply sum_congr_support; intro w₂ _; rw [consLeft_single]
        rw [hLHS, hA, hB]
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _
        rw [smul_add, smul_smul]
      -- Also match the two edge terms `([], a::u) ⊗ consLeft b` and `consLeft a ⊗ ([], b::v)`
      have hEdge1 : barTensorSh A (Finsupp.single ([], a :: u) 1) (consLeft A b (barDeltaWord A v)) =
          ksign (sdeg A b * (sdeg A a + wdeg A u)) •
            consLeft A b (barTensorSh A (Finsupp.single ([], a :: u) 1) (barDeltaWord A v)) := by
        rw [show consLeft A b (barDeltaWord A v) = (barDeltaWord A v).sum (fun q c => Finsupp.single (b :: q.1, q.2) c) from rfl,
          barTensorSh_sum_right]
        conv_rhs => unfold barTensorSh
        rw [Finsupp.sum_single_index (by simp), consLeft_sum, smul_finsupp_sum]
        apply sum_congr_support; intro q _
        rw [barTensorSh_single, consLeft_smul, smul_smul, consLeft_sum]
        have hsign : 1 * barDeltaWord A v q * ksign (wdeg A (a :: u) * wdeg A (b :: q.1)) =
            ksign (sdeg A b * (sdeg A a + wdeg A u)) *
              (1 * barDeltaWord A v q * ksign (wdeg A (a :: u) * wdeg A q.1)) := by
          have heq : wdeg A (a :: u) * wdeg A (b :: q.1) =
              sdeg A b * (sdeg A a + wdeg A u) + wdeg A (a :: u) * wdeg A q.1 := by
            simp only [wdeg]; ring
          rw [heq, ksign_add]; ring
        rw [hsign]; congr 1
        rw [barShWord_nil_left, barShWord_nil_left, Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp [consLeft_zero]), consLeft_sum]
        apply sum_congr_support; intro w₂ _; rw [consLeft_single]
      have hEdge2 : barTensorSh A (consLeft A a (barDeltaWord A u)) (Finsupp.single ([], b :: v) 1) =
          consLeft A a (barTensorSh A (barDeltaWord A u) (Finsupp.single ([], b :: v) 1)) := by
        rw [show consLeft A a (barDeltaWord A u) = (barDeltaWord A u).sum (fun p c => Finsupp.single (a :: p.1, p.2) c) from rfl,
          barTensorSh_sum_left]
        conv_rhs => unfold barTensorSh
        rw [consLeft_sum]
        apply sum_congr_support; intro p _
        rw [Finsupp.sum_single_index (by simp), barTensorSh_single, consLeft_smul, consLeft_sum]
        congr 1
        rw [barShWord_nil_right, barShWord_nil_right, Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp [consLeft_zero]), consLeft_sum]
        apply sum_congr_support; intro w₂ _; rw [consLeft_single]
      rw [hR, ← hnil, hcons_cons, hEdge1, hEdge2]
      conv_lhs =>
        rw [show barDeltaWord A (b :: v) = Finsupp.single ([], b :: v) 1 + consLeft A b (barDeltaWord A v) from rfl,
          show barDeltaWord A (a :: u) = Finsupp.single ([], a :: u) 1 + consLeft A a (barDeltaWord A u) from rfl]
      simp only [barTensorSh_add_right, barTensorSh_add_left, consLeft_add, smul_add]; abel

private lemma barDelta_barSh (A : AugCDGA) (x y : BarMod A) :
    barDelta A (barSh A x y) = barTensorSh A (barDelta A x) (barDelta A y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [barSh_zero_left, barDelta_zero, barTensorSh_zero_left]
  | add x₁ x₂ ih1 ih2 => rw [barSh_add_left, barDelta_add, barDelta_add, barTensorSh_add_left, ih1, ih2]
  | single u c₁ =>
    induction y using Finsupp.induction_linear with
    | zero => simp [barSh_zero_right, barDelta_zero, barTensorSh_zero_right]
    | add y₁ y₂ ih1 ih2 => rw [barSh_add_right, barDelta_add, barDelta_add, barTensorSh_add_right, ih1, ih2]
    | single v c₂ =>
      rw [barSh_single, barDelta_smul, barDelta_single, barDelta_single,
        barTensorSh_smul_left, barTensorSh_smul_right, smul_smul, barDelta_barShWord]

/-! ### Part 1(5): Signed reversal `barS` is a two-sided antipode -/

private lemma barDeltaWord_eq_range (A : AugCDGA) (w : List A.I) :
    barDeltaWord A w =
      (Finset.range (w.length + 1)).sum (fun k => Finsupp.single (w.take k, w.drop k) 1) := by
  induction w with
  | nil => simp [barDeltaWord]
  | cons a w ih =>
    rw [barDeltaWord_cons, ih]
    conv_rhs => rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons]
    rw [add_comm]
    congr 1
    have hsum : ∀ s : Finset Nat,
        (s.sum (fun k => Finsupp.single (w.take k, w.drop k) (1 : ℚ))).sum
          (fun p c => Finsupp.single (a :: p.1, p.2) c) =
        s.sum (fun k => Finsupp.single (a :: w.take k, w.drop k) 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ihs =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk,
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add]),
          Finsupp.sum_single_index (by simp), ihs]
    exact hsum (Finset.range (w.length + 1))

private lemma wdeg_barSWord (A : AugCDGA) (w : List A.I) :
    ∀ u, barSWord A w u ≠ 0 → wdeg A u = wdeg A w := by
  induction w with
  | nil =>
    intro u hu
    simp only [barSWord] at hu
    have h : [] = u := by by_contra hne; exact hu (Finsupp.single_eq_of_ne (Ne.symm hne))
    subst h; rfl
  | cons a w ih =>
    intro u hu
    simp only [barSWord, Finsupp.smul_apply, smul_eq_mul] at hu
    have h1 : snocBar A (barSWord A w) a u ≠ 0 := fun h0 => hu (by rw [h0, mul_zero])
    unfold snocBar at h1; rw [Finsupp.sum_apply] at h1
    obtain ⟨t, ht, htu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hEq : t ++ [a] = u := by by_contra hne; exact htu (Finsupp.single_eq_of_ne (Ne.symm hne))
    subst hEq
    have htd := ih t (Finsupp.mem_support_iff.mp ht)
    rw [wdeg_snoc, htd]; simp only [wdeg]; omega

private lemma barSWord_snoc (A : AugCDGA) (w : List A.I) (a : A.I) :
    barSWord A (w ++ [a]) = -ksign (sdeg A a * wdeg A w) • consBar A a (barSWord A w) := by
  induction w with
  | nil =>
    simp [barSWord, snocBar_single, consBar_single, wdeg, ksign_zero]
  | cons b w ih =>
    simp only [List.cons_append, barSWord]
    rw [ih, snocBar_smul, consBar_smul, smul_smul, consBar_snocBar, smul_smul]
    congr 1
    rw [wdeg_snoc]
    simp only [wdeg]
    have h : sdeg A b * (wdeg A w + sdeg A a) + sdeg A a * wdeg A w =
        sdeg A a * (sdeg A b + wdeg A w) + sdeg A b * wdeg A w := by ring
    calc
      -ksign (sdeg A b * (wdeg A w + sdeg A a)) * -ksign (sdeg A a * wdeg A w)
          = ksign (sdeg A b * (wdeg A w + sdeg A a)) * ksign (sdeg A a * wdeg A w) := by ring
      _ = ksign (sdeg A b * (wdeg A w + sdeg A a) + sdeg A a * wdeg A w) := (ksign_add _ _).symm
      _ = ksign (sdeg A a * (sdeg A b + wdeg A w) + sdeg A b * wdeg A w) := by rw [h]
      _ = -ksign (sdeg A a * (sdeg A b + wdeg A w)) * -ksign (sdeg A b * wdeg A w) := by
          rw [ksign_add]; ring

private lemma barShWord_snoc (A : AugCDGA) (u : List A.I) (a : A.I) (v : List A.I) (b : A.I) :
    barShWord A (u ++ [a]) (v ++ [b]) =
      ksign (sdeg A a * (wdeg A v + sdeg A b)) • snocBar A (barShWord A u (v ++ [b])) a +
        snocBar A (barShWord A (u ++ [a]) v) b := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [List.nil_append, List.singleton_append, barShWord, barShWord_nil_left, barShWord_nil_right,
        consBar_single, snocBar_single, wdeg, Nat.zero_add, Nat.add_zero]
      rw [Nat.mul_comm (sdeg A a) (sdeg A b), add_comm]
    | cons y v ihv =>
      simp only [List.nil_append] at ihv
      simp only [List.nil_append, List.cons_append, barShWord, barShWord_nil_left,
        snocBar_add, snocBar_smul]
      rw [ihv]
      simp only [barShWord_nil_left, consBar_add, consBar_smul, consBar_single, snocBar_single,
        consBar_snocBar, smul_add, smul_smul, wdeg, List.cons_append]
      have h1 : sdeg A y * (sdeg A a + 0) + sdeg A a * (wdeg A v + sdeg A b) =
          sdeg A a * (sdeg A y + wdeg A v + sdeg A b) := by ring
      rw [← ksign_add, h1]; abel
  | cons x u ihu =>
    induction v with
    | nil =>
      have ihu' := ihu []
      simp only [List.nil_append] at ihu'
      simp only [List.nil_append, List.cons_append, barShWord, barShWord_nil_right,
        snocBar_add, snocBar_smul]
      rw [ihu']
      simp only [barShWord_nil_right, consBar_add, consBar_smul, consBar_single,
        snocBar_single, consBar_snocBar, smul_add, smul_smul, wdeg, List.cons_append]
      have h1 : sdeg A b * (sdeg A x + (wdeg A u + sdeg A a)) =
          sdeg A b * (sdeg A x + wdeg A u) + sdeg A a * sdeg A b := by ring
      have h2 : sdeg A a * (0 + sdeg A b) = sdeg A a * sdeg A b := by ring
      rw [wdeg_snoc, h1, h2, ksign_add, mul_comm (ksign (sdeg A b * (sdeg A x + wdeg A u)))]; abel
    | cons y v ihv =>
      simp only [List.cons_append] at ihv
      simp only [List.cons_append, barShWord]
      rw [show barShWord A (u ++ [a]) (y :: (v ++ [b])) =
        barShWord A (u ++ [a]) ((y :: v) ++ [b]) from rfl, ihu (y :: v), ihv]
      simp only [consBar_add, consBar_smul, snocBar_add, snocBar_smul, consBar_snocBar,
        smul_add, smul_smul, wdeg, wdeg_snoc, List.cons_append]
      have hcomm : ksign (sdeg A y * (sdeg A x + (wdeg A u + sdeg A a))) *
            ksign (sdeg A a * (wdeg A v + sdeg A b)) =
          ksign (sdeg A a * (sdeg A y + wdeg A v + sdeg A b)) *
            ksign (sdeg A y * (sdeg A x + wdeg A u)) := by
        rw [← ksign_add, ← ksign_add]
        have h : sdeg A y * (sdeg A x + (wdeg A u + sdeg A a)) + sdeg A a * (wdeg A v + sdeg A b) =
            sdeg A a * (sdeg A y + wdeg A v + sdeg A b) + sdeg A y * (sdeg A x + wdeg A u) := by ring
        rw [h]
      rw [hcomm]; abel

private lemma barSh_single_snocBar (A : AugCDGA) (u : List A.I) (a : A.I) (y : BarMod A) (b : A.I)
    (d : Nat) (hdeg : ∀ v, y v ≠ 0 → wdeg A v = d) :
    barSh A (Finsupp.single (u ++ [a]) 1) (snocBar A y b) =
      ksign (sdeg A a * (d + sdeg A b)) • snocBar A (barSh A (Finsupp.single u 1) (snocBar A y b)) a +
        snocBar A (barSh A (Finsupp.single (u ++ [a]) 1) y) b := by
  have h1 : barSh A (Finsupp.single (u ++ [a]) 1) (snocBar A y b) =
      y.sum (fun v c => c • barShWord A (u ++ [a]) (v ++ [b])) := by
    unfold snocBar; rw [barSh_sum_right]
    apply sum_congr_support; intro v _; rw [barSh_single, one_mul]
  have h2 : snocBar A (barSh A (Finsupp.single u 1) (snocBar A y b)) a =
      y.sum (fun v c => c • snocBar A (barShWord A u (v ++ [b])) a) := by
    rw [show snocBar A y b = y.sum (fun v c => Finsupp.single (v ++ [b]) c) from rfl,
      barSh_sum_right, snocBar_sum]
    apply sum_congr_support; intro v _; rw [barSh_single, one_mul, snocBar_smul]
  have h3 : snocBar A (barSh A (Finsupp.single (u ++ [a]) 1) y) b =
      y.sum (fun v c => c • snocBar A (barShWord A (u ++ [a]) v) b) := by
    unfold barSh; rw [Finsupp.sum_single_index (by simp), snocBar_sum]
    apply sum_congr_support; intro v _; rw [one_mul, snocBar_smul]
  rw [h1, h2, h3, smul_finsupp_sum]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v hv
  have hv' := hdeg v (Finsupp.mem_support_iff.mp hv)
  rw [barShWord_snoc, smul_add, smul_smul, smul_smul, hv', mul_comm (y v)]

private lemma barConv_antipode (A : AugCDGA) (x : BarMod A) :
    barConv A (barS A) id x = barEta A (barEps A x) ∧
    barConv A id (barS A) x = barEta A (barEps A x) := by
  have hword : ∀ w : List A.I,
      barConv A (barS A) id (Finsupp.single w 1) = barEta A (barEps A (Finsupp.single w 1)) ∧
      barConv A id (barS A) (Finsupp.single w 1) = barEta A (barEps A (Finsupp.single w 1)) := by
    intro w
    cases w with
    | nil =>
      simp [barConv, barDelta, barDeltaWord, barS, barSWord, barSh_single,
        barShWord_nil_left, barEta, barEps]
    | cons a₀ w₀ =>
      let w := a₀ :: w₀
      have hlen : 0 < w.length := Nat.succ_pos w₀.length
      have heps : barEps A (Finsupp.single w 1) = 0 := by simp [barEps, w]
      have hdelta : barDelta A (Finsupp.single w 1) =
          (Finset.range (w.length + 1)).sum (fun k => Finsupp.single (w.take k, w.drop k) 1) := by
        rw [barDelta_single, one_smul, barDeltaWord_eq_range]
      have hsum_conv : ∀ (f g : BarMod A → BarMod A),
          barConv A f g (Finsupp.single w 1) =
            (Finset.range (w.length + 1)).sum (fun k =>
              barSh A (f (Finsupp.single (w.take k) 1)) (g (Finsupp.single (w.drop k) 1))) := by
        intro f g
        unfold barConv
        rw [hdelta]
        have aux : ∀ s : Finset Nat,
            (s.sum (fun k => Finsupp.single (w.take k, w.drop k) (1 : ℚ))).sum
              (fun p c => c • barSh A (f (Finsupp.single p.1 1)) (g (Finsupp.single p.2 1))) =
            s.sum (fun k => barSh A (f (Finsupp.single (w.take k) 1)) (g (Finsupp.single (w.drop k) 1))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert k s hk ihs =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk,
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
              Finsupp.sum_single_index (by simp), one_smul, ihs]
        exact aux (Finset.range (w.length + 1))
      constructor
      · -- Left antipode `barS * id = 0` on `w = a₀ :: w₀` via telescoping
        rw [hsum_conv, heps, barEta, Finsupp.single_zero]
        let TL : Nat → BarMod A := fun k =>
          if hk : k < w.length then
            ksign (sdeg A (w[k]'hk) * wdeg A (w.take k)) •
              consBar A (w[k]'hk) (barSh A (barSWord A (w.take k)) (Finsupp.single (w.drop (k + 1)) 1))
          else 0
        have hstep : ∀ k ∈ Finset.range (w.length + 1),
            barSh A (barS A (Finsupp.single (w.take k) 1)) (Finsupp.single (w.drop k) 1) =
              TL k - (if k = 0 then 0 else TL (k - 1)) := by
          intro k hk
          have hkle : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [barS_single, one_smul]
          by_cases hk0 : k = 0
          · subst hk0
            simp only [↓reduceIte, ↓reduceDIte, sub_zero, List.take_zero, List.drop_zero, barSWord, TL, hlen,
              wdeg, Nat.mul_zero, ksign_zero, one_smul]
            have hw0 : w = w[0] :: w.drop 1 := by simp [w]
            rw [barSh_single, one_mul, one_smul, barShWord_nil_left, barSh_single, one_mul, one_smul,
              barShWord_nil_left, consBar_single]
            exact congrArg (fun l => Finsupp.single l 1) hw0
          · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
            have hk1lt : k - 1 < w.length := by omega
            have htake : w.take k = w.take (k - 1) ++ [w[k - 1]'hk1lt] := by
              have h1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
              conv_lhs => rw [h1]
              exact List.take_succ_eq_append_getElem hk1lt
            rw [htake, barSWord_snoc, barSh_smul_left]
            by_cases hkn : k = w.length
            · subst hkn
              have hdrop : w.drop w.length = [] := List.drop_of_length_le (le_refl _)
              have hdrop1 : w.drop (w.length - 1 + 1) = [] := by
                rw [Nat.sub_add_cancel hkpos]; exact hdrop
              simp only [TL, lt_irrefl, ↓reduceDIte, hk0, ↓reduceIte, hk1lt, zero_sub, hdrop, hdrop1]
              have h1 : barSh A (consBar A (w[w.length - 1]'hk1lt) (barSWord A (w.take (w.length - 1))))
                  (Finsupp.single [] 1) =
                  consBar A (w[w.length - 1]'hk1lt) (barSWord A (w.take (w.length - 1))) :=
                barSh_unit_right A _
              have h2 : barSh A (barSWord A (w.take (w.length - 1))) (Finsupp.single [] 1) =
                  barSWord A (w.take (w.length - 1)) :=
                barSh_unit_right A _
              rw [h1, h2, neg_smul]
            · have hklt : k < w.length := Nat.lt_of_le_of_ne hkle hkn
              have hdrop : w.drop k = w[k]'hklt :: w.drop (k + 1) :=
                List.drop_eq_getElem_cons hklt
              rw [hdrop]
              rw [barSh_consBar_single A (w[k - 1]'hk1lt) (barSWord A (w.take (k - 1)))
                (w[k]'hklt) (w.drop (k + 1)) (wdeg A (w.take (k - 1)))
                (wdeg_barSWord A (w.take (k - 1)))]
              rw [smul_add, neg_smul]
              have hdrop1 : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
              simp only [TL, hklt, ↓reduceDIte, hk0, ↓reduceIte, hk1lt, hdrop1]
              have hwdeg : sdeg A (w[k - 1]'hk1lt) + wdeg A (w.take (k - 1)) = wdeg A (w.take k) := by
                rw [htake, wdeg_snoc]; omega
              rw [hwdeg, hdrop]
              have hterm2 :
                  ksign (sdeg A (w[k]'hklt) * wdeg A (w.take k)) •
                    (-ksign (sdeg A (w[k - 1]'hk1lt) * wdeg A (w.take (k - 1)))) •
                      consBar A (w[k]'hklt)
                        (barSh A (consBar A (w[k - 1]'hk1lt) (barSWord A (w.take (k - 1))))
                          (Finsupp.single (w.drop (k + 1)) 1)) =
                  ksign (sdeg A (w[k]'hklt) * wdeg A (w.take k)) •
                    consBar A (w[k]'hklt) (barSh A (barSWord A (w.take k)) (Finsupp.single (w.drop (k + 1)) 1)) := by
                rw [← consBar_smul, ← barSh_smul_left, ← barSWord_snoc, ← htake]
              rw [smul_comm (-ksign (sdeg A (w[k - 1]'hk1lt) * wdeg A (w.take (k - 1))))
                (ksign (sdeg A (w[k]'hklt) * wdeg A (w.take k))), hterm2]
              rw [sub_eq_add_neg, add_comm]
        dsimp only [id]
        rw [Finset.sum_congr rfl hstep]
        have htele : ∀ n : Nat,
            (Finset.range (n + 1)).sum (fun k => TL k - (if k = 0 then 0 else TL (k - 1))) = TL n := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, ihn]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; abel
        rw [htele w.length]
        simp [TL]
      · -- Right antipode `id * barS = 0` on `w = a₀ :: w₀` via telescoping
        rw [hsum_conv, heps, barEta, Finsupp.single_zero]
        let TR : Nat → BarMod A := fun k =>
          if hk : k < w.length then
            -ksign (sdeg A (w[k]'hk) * wdeg A (w.drop (k + 1))) •
              snocBar A (barSh A (Finsupp.single (w.take k) 1) (barSWord A (w.drop (k + 1)))) (w[k]'hk)
          else 0
        have hstep : ∀ k ∈ Finset.range (w.length + 1),
            barSh A (Finsupp.single (w.take k) 1) (barS A (Finsupp.single (w.drop k) 1)) =
              TR k - (if k = 0 then 0 else TR (k - 1)) := by
          intro k hk
          have hkle : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [barS_single, one_smul]
          by_cases hk0 : k = 0
          · subst hk0
            have hdrop : w.drop 0 = w[0]'hlen :: w.drop 1 := List.drop_eq_getElem_cons hlen
            simp only [↓reduceIte, sub_zero, List.take_zero, TR, hlen, ↓reduceDIte, hdrop, barSWord]
            rw [show Finsupp.single ([] : List A.I) (1 : ℚ) = barEta A 1 from rfl,
              barSh_unit_left, barSh_unit_left]
          · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
            have hk1lt : k - 1 < w.length := by omega
            have htake : w.take k = w.take (k - 1) ++ [w[k - 1]'hk1lt] := by
              have h1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
              conv_lhs => rw [h1]
              exact List.take_succ_eq_append_getElem hk1lt
            have hdrop1 : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
            by_cases hkn : k = w.length
            · subst hkn
              have hdrop : w.drop w.length = [] := List.drop_of_length_le (le_refl _)
              simp only [TR, lt_irrefl, ↓reduceDIte, hk0, ↓reduceIte, hk1lt, zero_sub, hdrop, hdrop1,
                barSWord, wdeg, Nat.mul_zero, ksign_zero, neg_smul, one_smul, neg_neg]
              rw [show Finsupp.single ([] : List A.I) (1 : ℚ) = barEta A 1 from rfl,
                barSh_unit_right, barSh_unit_right, snocBar_single, ← htake, List.take_length]
            · have hklt : k < w.length := Nat.lt_of_le_of_ne hkle hkn
              have hdrop : w.drop k = w[k]'hklt :: w.drop (k + 1) :=
                List.drop_eq_getElem_cons hklt
              rw [htake, hdrop, barSWord, barSh_smul_right]
              rw [barSh_single_snocBar A (w.take (k - 1)) (w[k - 1]'hk1lt)
                (barSWord A (w.drop (k + 1))) (w[k]'hklt) (wdeg A (w.drop (k + 1)))
                (wdeg_barSWord A (w.drop (k + 1)))]
              rw [smul_add, smul_comm (-ksign (sdeg A (w[k]'hklt) * wdeg A (w.drop (k + 1))))
                (ksign (sdeg A (w[k - 1]'hk1lt) * (wdeg A (w.drop (k + 1)) + sdeg A (w[k]'hklt)))),
                ← snocBar_smul, ← barSh_smul_right, ← barSWord, ← hdrop, ← htake]
              simp only [TR, hklt, ↓reduceDIte, hk0, ↓reduceIte, hk1lt, hdrop1]
              have hwdeg : wdeg A (w.drop (k + 1)) + sdeg A (w[k]'hklt) = wdeg A (w.drop k) := by
                rw [hdrop]; simp only [wdeg]; omega
              rw [hwdeg, neg_smul, neg_smul, sub_neg_eq_add, add_comm]
        dsimp only [id]
        rw [Finset.sum_congr rfl hstep]
        have htele : ∀ n : Nat,
            (Finset.range (n + 1)).sum (fun k => TR k - (if k = 0 then 0 else TR (k - 1))) = TR n := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, ihn]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; abel
        rw [htele w.length]
        simp [TR]
  induction x using Finsupp.induction_linear with
  | zero => simp [barConv, barDelta_zero, barEta, barEps]
  | add x y ihx ihy =>
    unfold barConv at ihx ihy ⊢
    rw [barDelta_add]
    have hadd : ∀ (f g : BarMod A → BarMod A),
        (barDelta A x + barDelta A y).sum (fun p c =>
          c • barSh A (f (Finsupp.single p.1 1)) (g (Finsupp.single p.2 1))) =
        (barDelta A x).sum (fun p c =>
          c • barSh A (f (Finsupp.single p.1 1)) (g (Finsupp.single p.2 1))) +
        (barDelta A y).sum (fun p c =>
          c • barSh A (f (Finsupp.single p.1 1)) (g (Finsupp.single p.2 1))) := fun f g =>
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])
    have heta : barEta A (barEps A (x + y)) = barEta A (barEps A x) + barEta A (barEps A y) := by
      simp [barEta, barEps, Finsupp.single_add]
    rw [hadd, hadd, ihx.1, ihy.1, ihx.2, ihy.2, heta]; exact ⟨rfl, rfl⟩
  | single w c =>
    have hsc : ∀ (f g : BarMod A → BarMod A),
        barConv A f g (Finsupp.single w c) = c • barConv A f g (Finsupp.single w 1) := by
      intro f g
      unfold barConv
      rw [barDelta_single, barDelta_single, one_smul, Finsupp.sum_smul_index' (fun _ => by simp),
        smul_finsupp_sum]
      apply sum_congr_support; intro p _; rw [smul_eq_mul, smul_smul]
    have heta : barEta A (barEps A (Finsupp.single w c)) = c • barEta A (barEps A (Finsupp.single w 1)) := by
      by_cases hw : w = []
      · subst hw; simp [barEta, barEps]
      · simp [barEta, barEps, Finsupp.single_eq_of_ne (Ne.symm hw)]
    rw [hsc, hsc, (hword w).1, (hword w).2, heta]; exact ⟨rfl, rfl⟩

private theorem prove_part1 : Part1 := by
  intro A
  refine ⟨barD_barD A, fun x => ⟨barSh_unit_left A x, barSh_unit_right A x⟩,
    barSh_assoc A, barShWord_comm A, barD_barShWord A,
    barDelta_coassoc A, barDelta_counit A, barDelta_barD A,
    barDelta_barSh A, barConv_antipode A⟩

/-! ### Part 2: Even-generator Sullivan model `polyCDGA m` and `Λ(y) ≃ B(ℚ[x])` -/

private def pGen (m : Nat) (hm : 1 ≤ m) (n : Nat) : (polyCDGA m hm).I := n
private def pIdx (m : Nat) (hm : 1 ≤ m) (i : (polyCDGA m hm).I) : Nat := i

private lemma pGen_pIdx (m : Nat) (hm : 1 ≤ m) (i : (polyCDGA m hm).I) :
    pGen m hm (pIdx m hm i) = i := rfl

private lemma pIdx_pGen (m : Nat) (hm : 1 ≤ m) (n : Nat) :
    pIdx m hm (pGen m hm n) = n := rfl

private lemma pGen_ne_of_ne (m : Nat) (hm : 1 ≤ m) {a b : Nat} (h : a ≠ b) :
    pGen m hm a ≠ pGen m hm b := fun heq => h (congrArg (pIdx m hm) heq)

private lemma polyCDGA_sdeg_odd (m : Nat) (hm : 1 ≤ m) (i : (polyCDGA m hm).I) :
    sdeg (polyCDGA m hm) i % 2 = 1 := by
  unfold sdeg polyCDGA
  dsimp only
  have hpos : 1 ≤ m * (pIdx m hm i + 1) := Nat.mul_pos hm (Nat.succ_pos _)
  have h2 : 2 * m * (pIdx m hm i + 1) = 2 * (m * (pIdx m hm i + 1)) := by ring
  change (2 * m * (pIdx m hm i + 1) - 1) % 2 = 1
  omega

private lemma polyCDGA_ksign_sdeg (m : Nat) (hm : 1 ≤ m) (i : (polyCDGA m hm).I) :
    ksign (sdeg (polyCDGA m hm) i) = -1 :=
  ksign_odd (polyCDGA_sdeg_odd m hm i)

private lemma polyCDGA_d_zero (m : Nat) (hm : 1 ≤ m) (i : (polyCDGA m hm).I) :
    (polyCDGA m hm).d i = 0 := rfl

private lemma polyCDGA_mul_eq (m : Nat) (hm : 1 ≤ m) (i j : (polyCDGA m hm).I) :
    (polyCDGA m hm).mul i j = Finsupp.single (pGen m hm (pIdx m hm i + pIdx m hm j + 1)) (1 : ℚ) := rfl

private lemma polyCDGA_barD1Word (m : Nat) (hm : 1 ≤ m) (w : List (polyCDGA m hm).I) :
    barD1Word (polyCDGA m hm) w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [barD1Word, polyCDGA_d_zero, Finsupp.sum_zero_index, neg_zero, zero_add]
    rw [ih, consBar_zero, smul_zero]

private lemma polyCDGA_barDWord (m : Nat) (hm : 1 ≤ m) (w : List (polyCDGA m hm).I) :
    barDWord (polyCDGA m hm) w = barD2Word (polyCDGA m hm) w := by
  unfold barDWord
  rw [polyCDGA_barD1Word, zero_add]

private lemma polyCDGA_barD2Word_cons_cons (m : Nat) (hm : 1 ≤ m)
    (a b : (polyCDGA m hm).I) (w : List (polyCDGA m hm).I) :
    barD2Word (polyCDGA m hm) (a :: b :: w) =
      -(Finsupp.single (pGen m hm (pIdx m hm a + pIdx m hm b + 1) :: w) (1 : ℚ)) -
        consBar (polyCDGA m hm) a (barD2Word (polyCDGA m hm) (b :: w)) := by
  simp only [barD2Word, polyCDGA_ksign_sdeg, polyCDGA_mul_eq, neg_one_smul]
  rw [Finsupp.sum_single_index (by simp), sub_eq_add_neg]

private def polyIota (m : Nat) (hm : 1 ≤ m) (z : ExtMod) : BarMod (polyCDGA m hm) :=
  z false • Finsupp.single ([] : List (polyCDGA m hm).I) (1 : ℚ) +
    z true • Finsupp.single [pGen m hm 0] (1 : ℚ)

private def polyRetr (m : Nat) (hm : 1 ≤ m) (x : BarMod (polyCDGA m hm)) : ExtMod :=
  x [] • Finsupp.single false (1 : ℚ) + x [pGen m hm 0] • Finsupp.single true (1 : ℚ)

private def polyHWord (m : Nat) (hm : 1 ≤ m) (w : List (polyCDGA m hm).I) : BarMod (polyCDGA m hm) :=
  match w with
  | [] => 0
  | a :: ws =>
    match pIdx m hm a with
    | 0 => 0
    | n + 1 => -(Finsupp.single (pGen m hm 0 :: pGen m hm n :: ws) (1 : ℚ))

private def polyH (m : Nat) (hm : 1 ≤ m) (x : BarMod (polyCDGA m hm)) : BarMod (polyCDGA m hm) :=
  x.sum (fun w c => c • polyHWord m hm w)

private lemma polyH_zero (m : Nat) (hm : 1 ≤ m) : polyH m hm 0 = 0 := by simp [polyH]

private lemma polyH_add (m : Nat) (hm : 1 ≤ m) (x y : BarMod (polyCDGA m hm)) :
    polyH m hm (x + y) = polyH m hm x + polyH m hm y := by
  unfold polyH
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])

private lemma polyH_neg (m : Nat) (hm : 1 ≤ m) (x : BarMod (polyCDGA m hm)) :
    polyH m hm (-x) = -polyH m hm x := by
  have h0 : polyH m hm (-x) + polyH m hm x = 0 := by
    rw [← polyH_add, neg_add_cancel, polyH_zero]
  exact eq_neg_of_add_eq_zero_left h0

private lemma polyH_smul (m : Nat) (hm : 1 ≤ m) (c : ℚ) (x : BarMod (polyCDGA m hm)) :
    polyH m hm (c • x) = c • polyH m hm x := by
  unfold polyH
  rw [Finsupp.sum_smul_index' (fun _ => by simp), smul_finsupp_sum]
  apply sum_congr_support; intro w _; rw [smul_eq_mul, smul_smul]

private lemma polyH_single (m : Nat) (hm : 1 ≤ m) (w : List (polyCDGA m hm).I) (c : ℚ) :
    polyH m hm (Finsupp.single w c) = c • polyHWord m hm w := by simp [polyH]

private lemma polyH_cons0 (m : Nat) (hm : 1 ≤ m) (x : BarMod (polyCDGA m hm)) :
    polyH m hm (consBar (polyCDGA m hm) (pGen m hm 0) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => rw [consBar_zero, polyH_zero]
  | add x y ihx ihy => rw [consBar_add, polyH_add, ihx, ihy, add_zero]
  | single w c =>
    rw [consBar_single, polyH_single]
    simp [polyHWord, pIdx_pGen]

private lemma polyH_cons_succ (m : Nat) (hm : 1 ≤ m) (n : Nat) (x : BarMod (polyCDGA m hm)) :
    polyH m hm (consBar (polyCDGA m hm) (pGen m hm (n + 1)) x) =
      -(consBar (polyCDGA m hm) (pGen m hm 0) (consBar (polyCDGA m hm) (pGen m hm n) x)) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [consBar_zero, consBar_zero, consBar_zero, polyH_zero, neg_zero]
  | add x y ihx ihy => rw [consBar_add, polyH_add, ihx, ihy, consBar_add, consBar_add]; abel
  | single w c =>
    rw [consBar_single, polyH_single, consBar_single, consBar_single]
    simp only [polyHWord, pIdx_pGen, smul_neg, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma polyCDGA_hom_word (m : Nat) (hm : 1 ≤ m) (w : List (polyCDGA m hm).I) :
    Finsupp.single w (1 : ℚ) - polyIota m hm (polyRetr m hm (Finsupp.single w (1 : ℚ))) =
      barD (polyCDGA m hm) (polyHWord m hm w) + polyH m hm (barDWord (polyCDGA m hm) w) := by
  cases w with
  | nil =>
    have hne : ([] : List (polyCDGA m hm).I) ≠ [pGen m hm 0] := by simp
    have hr : polyRetr m hm (Finsupp.single ([] : List (polyCDGA m hm).I) (1 : ℚ)) =
        Finsupp.single false (1 : ℚ) := by
      unfold polyRetr
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne), one_smul, zero_smul, add_zero]
    rw [hr]
    have hι : polyIota m hm (Finsupp.single false (1 : ℚ)) =
        Finsupp.single ([] : List (polyCDGA m hm).I) (1 : ℚ) := by
      unfold polyIota; simp
    rw [hι, sub_self, polyCDGA_barDWord]
    simp [polyHWord, barD_zero, barD2Word, polyH_zero]
  | cons a ws =>
    rw [show a = pGen m hm (pIdx m hm a) from rfl]
    cases pIdx m hm a with
    | zero =>
      cases ws with
      | nil =>
        have hne : ([pGen m hm 0] : List (polyCDGA m hm).I) ≠ [] := by simp
        have hr : polyRetr m hm (Finsupp.single [pGen m hm 0] (1 : ℚ)) =
            Finsupp.single true (1 : ℚ) := by
          unfold polyRetr
          rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same, zero_smul, one_smul, zero_add]
        rw [hr]
        have hι : polyIota m hm (Finsupp.single true (1 : ℚ)) =
            Finsupp.single [pGen m hm 0] (1 : ℚ) := by
          unfold polyIota; simp
        rw [hι, sub_self, polyCDGA_barDWord]
        simp [polyHWord, pIdx_pGen, barD_zero, barD2Word, polyH_zero]
      | cons b ws' =>
        have hne1 : (pGen m hm 0 :: b :: ws' : List (polyCDGA m hm).I) ≠ [] := by simp
        have hne2 : (pGen m hm 0 :: b :: ws' : List (polyCDGA m hm).I) ≠ [pGen m hm 0] := by simp
        have hr0 : polyRetr m hm (Finsupp.single (pGen m hm 0 :: b :: ws') (1 : ℚ)) = 0 := by
          unfold polyRetr
          rw [Finsupp.single_eq_of_ne (Ne.symm hne1), Finsupp.single_eq_of_ne (Ne.symm hne2), zero_smul, zero_smul, add_zero]
        have hι0 : polyIota m hm 0 = 0 := by unfold polyIota; simp
        rw [hr0, hι0, sub_zero, polyCDGA_barDWord, polyCDGA_barD2Word_cons_cons]
        have hhw0 : polyHWord m hm (pGen m hm 0 :: b :: ws') = 0 := by simp [polyHWord, pIdx_pGen]
        rw [hhw0, barD_zero, zero_add, sub_eq_add_neg, polyH_add, polyH_neg, polyH_neg,
          polyH_cons0, neg_zero, add_zero, polyH_single, one_smul]
        have hb : pIdx m hm (pGen m hm 0) + pIdx m hm b + 1 = pIdx m hm b + 1 := by
          rw [pIdx_pGen]; omega
        rw [hb]
        simp only [polyHWord, pIdx_pGen, neg_neg, pGen_pIdx]
    | succ a' =>
      have hne1 : (pGen m hm (a' + 1) :: ws : List (polyCDGA m hm).I) ≠ [] := by simp
      have hne2 : (pGen m hm (a' + 1) :: ws : List (polyCDGA m hm).I) ≠ [pGen m hm 0] := by
        intro h
        have h0 := List.cons.inj h
        exact pGen_ne_of_ne m hm (Nat.succ_ne_zero a') h0.1
      have hr0 : polyRetr m hm (Finsupp.single (pGen m hm (a' + 1) :: ws) (1 : ℚ)) = 0 := by
        unfold polyRetr
        rw [Finsupp.single_eq_of_ne (Ne.symm hne1), Finsupp.single_eq_of_ne (Ne.symm hne2), zero_smul, zero_smul, add_zero]
      have hι0 : polyIota m hm 0 = 0 := by unfold polyIota; simp
      rw [hr0, hι0, sub_zero]
      have hhw : polyHWord m hm (pGen m hm (a' + 1) :: ws) =
          -(Finsupp.single (pGen m hm 0 :: pGen m hm a' :: ws) (1 : ℚ)) := by
        simp [polyHWord, pIdx_pGen]
      rw [hhw, ← neg_one_smul ℚ _, barD_smul, barD_single, one_smul, neg_one_smul,
        polyCDGA_barDWord, polyCDGA_barDWord, polyCDGA_barD2Word_cons_cons]
      have ha : pIdx m hm (pGen m hm 0) + pIdx m hm (pGen m hm a') + 1 = a' + 1 := by
        rw [pIdx_pGen, pIdx_pGen]; omega
      rw [ha]
      cases ws with
      | nil =>
        simp [barD2Word, consBar_zero, polyH_zero]
      | cons b ws' =>
        rw [polyCDGA_barD2Word_cons_cons m hm (pGen m hm a') b ws',
          polyCDGA_barD2Word_cons_cons m hm (pGen m hm (a' + 1)) b ws']
        have hph_sub : ∀ x y, polyH m hm (x - y) = polyH m hm x - polyH m hm y := fun x y => by
          rw [sub_eq_add_neg, polyH_add, polyH_neg, sub_eq_add_neg]
        rw [hph_sub, polyH_neg, polyH_single, one_smul, polyH_cons_succ]
        have hab : pIdx m hm (pGen m hm (a' + 1)) + pIdx m hm b + 1 =
            (pIdx m hm (pGen m hm a') + pIdx m hm b + 1) + 1 := by
          rw [pIdx_pGen, pIdx_pGen]; omega
        rw [hab]
        have hph : polyHWord m hm (pGen m hm ((pIdx m hm (pGen m hm a') + pIdx m hm b + 1) + 1) :: ws') =
            -(Finsupp.single (pGen m hm 0 :: pGen m hm (pIdx m hm (pGen m hm a') + pIdx m hm b + 1) :: ws') (1 : ℚ)) := by
          simp [polyHWord, pIdx_pGen]
        have hcb : consBar (polyCDGA m hm) (pGen m hm 0)
            (-(Finsupp.single (pGen m hm (pIdx m hm (pGen m hm a') + pIdx m hm b + 1) :: ws') (1 : ℚ)) -
              consBar (polyCDGA m hm) (pGen m hm a') (barD2Word (polyCDGA m hm) (b :: ws'))) =
            -(Finsupp.single (pGen m hm 0 :: pGen m hm (pIdx m hm (pGen m hm a') + pIdx m hm b + 1) :: ws') (1 : ℚ)) -
              consBar (polyCDGA m hm) (pGen m hm 0)
                (consBar (polyCDGA m hm) (pGen m hm a') (barD2Word (polyCDGA m hm) (b :: ws'))) := by
          rw [sub_eq_add_neg, consBar_add, consBar_neg, consBar_neg, consBar_single, sub_eq_add_neg]
        rw [hph, hcb]
        abel

private theorem prove_part2 : Part2 := by
  intro m hm
  refine ⟨polyIota m hm, polyRetr m hm, polyH m hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ι` additive
    intro z₁ z₂; simp only [polyIota, Finsupp.add_apply, add_smul]; abel
  · -- `ι` preserves unit
    unfold polyIota barEta; simp
  · -- `ι` preserves multiplication `extMul ↦ barSh`
    intro z₁ z₂
    have hsh00 : barShWord (polyCDGA m hm) [pGen m hm 0] [pGen m hm 0] = 0 := by
      simp only [barShWord, barShWord_nil_left, barShWord_nil_right, consBar_single, wdeg, Nat.add_zero]
      have hodd : (sdeg (polyCDGA m hm) (pGen m hm 0) * sdeg (polyCDGA m hm) (pGen m hm 0)) % 2 = 1 := by
        have h1 := polyCDGA_sdeg_odd m hm (pGen m hm 0)
        rw [Nat.mul_mod, h1]
      rw [ksign_odd hodd, neg_one_smul, add_neg_cancel]
    have hι_add : ∀ a b, polyIota m hm (a + b) = polyIota m hm a + polyIota m hm b := by
      intro a b; simp only [polyIota, Finsupp.add_apply, add_smul]; abel
    have hι_zero : polyIota m hm 0 = 0 := by unfold polyIota; simp
    have hem_add_l : ∀ a b c, extMul (a + b) c = extMul a c + extMul b c := by
      intro a b c; unfold extMul
      apply Finsupp.sum_add_index'
      · intro u; rw [Finsupp.sum]; apply Finset.sum_eq_zero; intro v _; cases u <;> cases v <;> simp
      · intro u c₁ c₂
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _
        cases u <;> cases v <;> simp [add_mul, Finsupp.single_add]
    have hem_add_r : ∀ a b c, extMul a (b + c) = extMul a b + extMul a c := by
      intro a b c; unfold extMul
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      apply Finsupp.sum_add_index'
      · intro v; cases u <;> cases v <;> simp
      · intro v c₁ c₂; cases u <;> cases v <;> simp [mul_add, Finsupp.single_add]
    induction z₁ using Finsupp.induction_linear with
    | zero => simp [extMul, hι_zero, barSh_zero_left]
    | add a b iha ihb => rw [hem_add_l, hι_add, hι_add, barSh_add_left, iha, ihb]
    | single b₁ c₁ =>
      induction z₂ using Finsupp.induction_linear with
      | zero => simp [extMul, hι_zero, barSh_zero_right]
      | add a b iha ihb => rw [hem_add_r, hι_add, hι_add, barSh_add_right, iha, ihb]
      | single b₂ c₂ =>
        cases b₁ <;> cases b₂
        · have h1 : extMul (Finsupp.single false c₁) (Finsupp.single false c₂) =
              Finsupp.single false (c₁ * c₂) := by simp [extMul]
          rw [h1]
          unfold polyIota
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : true ≠ false),
            zero_smul, add_zero]
          rw [barSh_smul_left, barSh_smul_right, barSh_single, one_mul, one_smul,
            barShWord_nil_left, smul_smul]
        · have h1 : extMul (Finsupp.single false c₁) (Finsupp.single true c₂) =
              Finsupp.single true (c₁ * c₂) := by simp [extMul]
          rw [h1]
          unfold polyIota
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : false ≠ true),
            Finsupp.single_eq_of_ne (by decide : true ≠ false), zero_smul, add_zero, zero_add]
          rw [barSh_smul_left, barSh_smul_right, barSh_single, one_mul, one_smul,
            barShWord_nil_left, smul_smul]
        · have h1 : extMul (Finsupp.single true c₁) (Finsupp.single false c₂) =
              Finsupp.single true (c₁ * c₂) := by simp [extMul]
          rw [h1]
          unfold polyIota
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : false ≠ true),
            Finsupp.single_eq_of_ne (by decide : true ≠ false), zero_smul, add_zero, zero_add]
          rw [barSh_smul_left, barSh_smul_right, barSh_single, one_mul, one_smul,
            barShWord_nil_right, smul_smul]
        · have h1 : extMul (Finsupp.single true c₁) (Finsupp.single true c₂) = 0 := by simp [extMul]
          rw [h1, hι_zero]
          unfold polyIota
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : false ≠ true),
            zero_smul, zero_add]
          rw [barSh_smul_left, barSh_smul_right, barSh_single, one_mul, one_smul, hsh00, smul_zero, smul_zero]
  · -- `barD (ι z) = 0`
    intro z
    unfold polyIota
    rw [barD_add, barD_smul, barD_smul, barD_single, barD_single,
      polyCDGA_barDWord, polyCDGA_barDWord]
    simp [barD2Word]
  · -- `barEps (ι z) = z false`
    intro z
    unfold polyIota barEps
    simp
  · -- `barDelta (ι z) = extMapTensor ι (extDelta z)`
    intro z
    have hι_add : ∀ a b, polyIota m hm (a + b) = polyIota m hm a + polyIota m hm b := by
      intro a b; simp only [polyIota, Finsupp.add_apply, add_smul]; abel
    have hι_zero : polyIota m hm 0 = 0 := by unfold polyIota; simp
    have hed_add : ∀ a b, extDelta (a + b) = extDelta a + extDelta b := by
      intro a b; unfold extDelta
      apply Finsupp.sum_add_index'
      · intro u; cases u <;> simp
      · intro u c₁ c₂; cases u <;> simp [Finsupp.single_add]; abel
    have hemt_add : ∀ t₁ t₂, extMapTensor (polyCDGA m hm) (polyIota m hm) (t₁ + t₂) =
        extMapTensor (polyCDGA m hm) (polyIota m hm) t₁ +
        extMapTensor (polyCDGA m hm) (polyIota m hm) t₂ := by
      intro t₁ t₂; unfold extMapTensor
      apply Finsupp.sum_add_index'
      · intro _; simp
      · intro q c₁ c₂
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _
        have : (c₁ + c₂) * polyIota m hm (Finsupp.single q.1 1) u * polyIota m hm (Finsupp.single q.2 1) v =
            c₁ * polyIota m hm (Finsupp.single q.1 1) u * polyIota m hm (Finsupp.single q.2 1) v +
            c₂ * polyIota m hm (Finsupp.single q.1 1) u * polyIota m hm (Finsupp.single q.2 1) v := by ring
        rw [this, Finsupp.single_add]
    have hι_f : polyIota m hm (Finsupp.single false (1 : ℚ)) =
        Finsupp.single ([] : List (polyCDGA m hm).I) (1 : ℚ) := by
      unfold polyIota; simp
    have hι_t : polyIota m hm (Finsupp.single true (1 : ℚ)) =
        Finsupp.single [pGen m hm 0] (1 : ℚ) := by
      unfold polyIota; simp
    induction z using Finsupp.induction_linear with
    | zero => simp [hι_zero, barDelta_zero, extDelta, extMapTensor]
    | add a b iha ihb => rw [hι_add, barDelta_add, hed_add, hemt_add, iha, ihb]
    | single b c =>
      cases b
      · have hed : extDelta (Finsupp.single false c) = Finsupp.single (false, false) c := by
          simp [extDelta]
        have hιc : polyIota m hm (Finsupp.single false c) =
            c • Finsupp.single ([] : List (polyCDGA m hm).I) (1 : ℚ) := by
          unfold polyIota; simp
        rw [hed, hιc, barDelta_smul, barDelta_single, one_smul]
        unfold extMapTensor
        rw [Finsupp.sum_single_index (by simp)]
        dsimp only
        rw [hι_f, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp only [barDeltaWord, Finsupp.smul_single, smul_eq_mul, mul_one]
      · have hed : extDelta (Finsupp.single true c) =
            Finsupp.single (true, false) c + Finsupp.single (false, true) c := by
          simp [extDelta]
        have hιc : polyIota m hm (Finsupp.single true c) =
            c • Finsupp.single [pGen m hm 0] (1 : ℚ) := by
          unfold polyIota; simp
        rw [hed, hemt_add, hιc, barDelta_smul, barDelta_single, one_smul]
        unfold extMapTensor
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        dsimp only
        rw [hι_f, hι_t, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp only [barDeltaWord, smul_add]
        rw [Finsupp.sum_single_index (by simp), Finsupp.smul_single, Finsupp.smul_single]
        simp only [smul_eq_mul, mul_one, add_comm]
  · -- `r` additive
    intro x₁ x₂; simp only [polyRetr, Finsupp.add_apply, add_smul]; abel
  · -- `r (barD x) = 0`
    intro x
    have hr_add : ∀ u v, polyRetr m hm (u + v) = polyRetr m hm u + polyRetr m hm v := by
      intro u v; simp only [polyRetr, Finsupp.add_apply, add_smul]; abel
    have hr_smul : ∀ (k : ℚ) (u : BarMod (polyCDGA m hm)),
        polyRetr m hm (k • u) = k • polyRetr m hm u := by
      intro k u; simp only [polyRetr, Finsupp.smul_apply, smul_eq_mul, smul_add, smul_smul]
    induction x using Finsupp.induction_linear with
    | zero => rw [barD_zero]; unfold polyRetr; simp
    | add x y ihx ihy => rw [barD_add, hr_add, ihx, ihy, add_zero]
    | single w c =>
      rw [barD_single, polyCDGA_barDWord, hr_smul]
      have hnot : ∀ (l : List (polyCDGA m hm).I),
          barD2Word (polyCDGA m hm) l [] = 0 ∧
          barD2Word (polyCDGA m hm) l [pGen m hm 0] = 0 := by
        intro l
        induction l with
        | nil => exact ⟨rfl, rfl⟩
        | cons u l ihl =>
          cases l with
          | nil => exact ⟨rfl, rfl⟩
          | cons v l' =>
            rw [polyCDGA_barD2Word_cons_cons]
            have hne1 : (pGen m hm (pIdx m hm u + pIdx m hm v + 1) :: l' : List (polyCDGA m hm).I) ≠ [] := by simp
            have hne2 : (pGen m hm (pIdx m hm u + pIdx m hm v + 1) :: l' : List (polyCDGA m hm).I) ≠ [pGen m hm 0] := by
              intro h
              have h0 := List.cons.inj h
              exact pGen_ne_of_ne m hm (Nat.succ_ne_zero _) h0.1
            have hc1 : consBar (polyCDGA m hm) u (barD2Word (polyCDGA m hm) (v :: l')) [] = 0 := by
              unfold consBar; rw [Finsupp.sum_apply]
              apply Finset.sum_eq_zero; intro t _
              exact Finsupp.single_eq_of_ne (by simp)
            have hc2 : consBar (polyCDGA m hm) u (barD2Word (polyCDGA m hm) (v :: l')) [pGen m hm 0] = 0 := by
              unfold consBar; rw [Finsupp.sum_apply]
              apply Finset.sum_eq_zero; intro t ht
              by_cases hEq : u :: t = [pGen m hm 0]
              · have ht0 : t = [] := by cases t <;> simp at hEq ⊢
                subst ht0
                exact absurd ihl.1 (Finsupp.mem_support_iff.mp ht)
              · exact Finsupp.single_eq_of_ne (Ne.symm hEq)
            exact ⟨by simp [Finsupp.single_eq_of_ne (Ne.symm hne1), hc1],
              by simp [Finsupp.single_eq_of_ne (Ne.symm hne2), hc2]⟩
      have hn := hnot w
      have h0 : polyRetr m hm (barD2Word (polyCDGA m hm) w) = 0 := by
        unfold polyRetr; rw [hn.1, hn.2, zero_smul, zero_smul, add_zero]
      rw [h0, smul_zero]
  · -- `r (ι z) = z`
    intro z
    ext b; cases b <;> simp [polyIota, polyRetr]
  · -- Homotopy `x - ι (r x) = barD (h x) + h (barD x)`
    intro x
    have hr_add : ∀ u v, polyRetr m hm (u + v) = polyRetr m hm u + polyRetr m hm v := by
      intro u v; simp only [polyRetr, Finsupp.add_apply, add_smul]; abel
    have hι_add : ∀ z₁ z₂, polyIota m hm (z₁ + z₂) = polyIota m hm z₁ + polyIota m hm z₂ := by
      intro z₁ z₂; simp only [polyIota, Finsupp.add_apply, add_smul]; abel
    have hr_smul : ∀ (k : ℚ) (u : BarMod (polyCDGA m hm)),
        polyRetr m hm (k • u) = k • polyRetr m hm u := by
      intro k u; simp only [polyRetr, Finsupp.smul_apply, smul_eq_mul, smul_add, smul_smul]
    have hι_smul : ∀ (k : ℚ) (z : ExtMod), polyIota m hm (k • z) = k • polyIota m hm z := by
      intro k z; simp only [polyIota, Finsupp.smul_apply, smul_eq_mul, smul_add, smul_smul]
    induction x using Finsupp.induction_linear with
    | zero =>
      have hr0 : polyRetr m hm 0 = 0 := by unfold polyRetr; simp
      have hι0 : polyIota m hm 0 = 0 := by unfold polyIota; simp
      rw [hr0, hι0, polyH_zero, barD_zero, polyH_zero, sub_zero, add_zero]
    | add x y ihx ihy =>
      rw [hr_add, hι_add, polyH_add, barD_add, barD_add, polyH_add]
      calc
        x + y - (polyIota m hm (polyRetr m hm x) + polyIota m hm (polyRetr m hm y))
            = (x - polyIota m hm (polyRetr m hm x)) + (y - polyIota m hm (polyRetr m hm y)) := by abel
        _ = (barD (polyCDGA m hm) (polyH m hm x) + polyH m hm (barD (polyCDGA m hm) x)) +
            (barD (polyCDGA m hm) (polyH m hm y) + polyH m hm (barD (polyCDGA m hm) y)) := by rw [ihx, ihy]
        _ = barD (polyCDGA m hm) (polyH m hm x) + barD (polyCDGA m hm) (polyH m hm y) +
            (polyH m hm (barD (polyCDGA m hm) x) + polyH m hm (barD (polyCDGA m hm) y)) := by abel
    | single w c =>
      have hsc : Finsupp.single w c = c • Finsupp.single w (1 : ℚ) := by simp
      rw [hsc, hr_smul, hι_smul, polyH_smul, barD_smul, barD_smul, polyH_smul, ← smul_sub, ← smul_add,
        polyH_single, one_smul, barD_single, one_smul, polyCDGA_hom_word m hm w]

/-! ### Part 3: Odd-generator Sullivan model `extCDGA m` and `ℚ[y] ≃ B(Λ(x))` -/

private def eGen (m : Nat) : (extCDGA m).I := ()

private lemma eGen_eq (m : Nat) (u : (extCDGA m).I) : u = eGen m := by
  change (u : Unit) = ()
  cases (u : Unit)
  rfl

private lemma list_eGen_eq_replicate (m : Nat) (w : List (extCDGA m).I) :
    w = List.replicate w.length (eGen m) := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [eGen_eq m u]
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons (eGen m)) ih

private lemma extCDGA_sdeg (m : Nat) : sdeg (extCDGA m) (eGen m) = 2 * m := by
  simp [sdeg, extCDGA]

private lemma extCDGA_d_zero (m : Nat) (u : (extCDGA m).I) : (extCDGA m).d u = 0 := rfl
private lemma extCDGA_mul_zero (m : Nat) (u v : (extCDGA m).I) : (extCDGA m).mul u v = 0 := rfl

private lemma extCDGA_barDWord (m : Nat) (w : List (extCDGA m).I) :
    barDWord (extCDGA m) w = 0 := by
  have hd1 : ∀ l : List (extCDGA m).I, barD1Word (extCDGA m) l = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [barD1Word, extCDGA_d_zero, Finsupp.sum_zero_index, neg_zero, zero_add]
      rw [ih, consBar_zero, smul_zero]
  have hd2 : ∀ l : List (extCDGA m).I, barD2Word (extCDGA m) l = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons u l ih =>
      cases l with
      | nil => rfl
      | cons v l' =>
        simp only [barD2Word, extCDGA_mul_zero, Finsupp.sum_zero_index, smul_zero, zero_add]
        rw [ih, consBar_zero, smul_zero]
  unfold barDWord
  rw [hd1, hd2, add_zero]

private lemma extCDGA_barShWord (m : Nat) (p q : Nat) :
    barShWord (extCDGA m) (List.replicate p (eGen m)) (List.replicate q (eGen m)) =
      Finsupp.single (List.replicate (p + q) (eGen m)) (Nat.choose (p + q) p : ℚ) := by
  induction p generalizing q with
  | zero =>
    simp [barShWord_nil_left]
  | succ p ihp =>
    induction q with
    | zero =>
      simp [barShWord_nil_right]
    | succ q ihq =>
      conv_lhs => simp only [List.replicate_succ, barShWord]
      rw [← List.replicate_succ (n := q), ← List.replicate_succ (n := p),
        ihp (q + 1), ihq, consBar_single, consBar_single]
      have heven : (sdeg (extCDGA m) (eGen m) *
          (sdeg (extCDGA m) (eGen m) + wdeg (extCDGA m) (List.replicate p (eGen m)))) % 2 = 0 := by
        rw [extCDGA_sdeg, Nat.mul_assoc, Nat.mul_mod_right]
      rw [ksign_even heven, one_smul]
      have h1 : p + (q + 1) = p + q + 1 := by omega
      have h2 : p + 1 + q = p + q + 1 := by omega
      rw [h1, h2, ← Finsupp.single_add]
      have hchoose : (Nat.choose (p + q + 1) p : ℚ) + (Nat.choose (p + q + 1) (p + 1) : ℚ) =
          (Nat.choose (p + 1 + (q + 1)) (p + 1) : ℚ) := by
        have hnat : Nat.choose (p + 1 + (q + 1)) (p + 1) =
            Nat.choose (p + q + 1) p + Nat.choose (p + q + 1) (p + 1) := by
          have : p + 1 + (q + 1) = (p + q + 1) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        rw [hnat, Nat.cast_add]
      rw [hchoose]
      have hlen : (p + q + 1) + 1 = p + 1 + (q + 1) := by omega
      rw [← List.replicate_succ, hlen]

private lemma choose_mul_fact_rat (p q : Nat) :
    (Nat.factorial p : ℚ) * (Nat.factorial q : ℚ) * (Nat.choose (p + q) p : ℚ) =
      (Nat.factorial (p + q) : ℚ) := by
  have hnat : Nat.choose (p + q) p * Nat.factorial p * Nat.factorial q = Nat.factorial (p + q) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at h
    exact h
  have hcast : ((Nat.choose (p + q) p * Nat.factorial p * Nat.factorial q : Nat) : ℚ) =
      (Nat.factorial (p + q) : ℚ) := congrArg Nat.cast hnat
  push_cast at hcast
  linarith

private lemma fact_pos_rat (n : Nat) : (Nat.factorial n : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma polyDeltaMono_eq_finset (n : Nat) :
    polyDeltaMono n =
      (Finset.range (n + 1)).sum (fun p => Finsupp.single (p, n - p) (Nat.choose n p : ℚ)) := by
  unfold polyDeltaMono
  have aux : ∀ (l : List Nat) (acc : (Nat × Nat) →₀ ℚ),
      l.foldl (fun a p => a + Finsupp.single (p, n - p) (Nat.choose n p : ℚ)) acc =
        acc + (l.map (fun p => Finsupp.single (p, n - p) (Nat.choose n p : ℚ))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, add_assoc]
  rw [aux, zero_add]
  have hrange : ∀ k : Nat,
      ((List.range k).map (fun p => Finsupp.single (p, n - p) (Nat.choose n p : ℚ))).sum =
        (Finset.range k).sum (fun p => Finsupp.single (p, n - p) (Nat.choose n p : ℚ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ihk]
  exact hrange (n + 1)

private def extPsi (m : Nat) (p : PolyMod) : BarMod (extCDGA m) :=
  p.sum (fun n c => Finsupp.single (List.replicate n (eGen m)) (c * (Nat.factorial n : ℚ)))

private def extPsiInv (m : Nat) (x : BarMod (extCDGA m)) : PolyMod :=
  x.sum (fun w c => Finsupp.single w.length (c / (Nat.factorial w.length : ℚ)))

private lemma extPsi_zero (m : Nat) : extPsi m 0 = 0 := by simp [extPsi]

private lemma extPsi_add (m : Nat) (p₁ p₂ : PolyMod) :
    extPsi m (p₁ + p₂) = extPsi m p₁ + extPsi m p₂ := by
  unfold extPsi
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_mul, Finsupp.single_add])

private lemma extPsi_single (m : Nat) (n : Nat) (c : ℚ) :
    extPsi m (Finsupp.single n c) =
      Finsupp.single (List.replicate n (eGen m)) (c * (Nat.factorial n : ℚ)) := by
  simp [extPsi]

private lemma extPsiInv_zero (m : Nat) : extPsiInv m 0 = 0 := by simp [extPsiInv]

private lemma extPsiInv_add (m : Nat) (x₁ x₂ : BarMod (extCDGA m)) :
    extPsiInv m (x₁ + x₂) = extPsiInv m x₁ + extPsiInv m x₂ := by
  unfold extPsiInv
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_div, Finsupp.single_add])

private lemma extPsiInv_single (m : Nat) (w : List (extCDGA m).I) (c : ℚ) :
    extPsiInv m (Finsupp.single w c) =
      Finsupp.single w.length (c / (Nat.factorial w.length : ℚ)) := by
  simp [extPsiInv]

private theorem prove_part3 : Part3 := by
  intro m _
  refine ⟨extPsi m, extPsiInv m, extPsi_add m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Ψinv (Ψ p) = p`
    intro p
    induction p using Finsupp.induction_linear with
    | zero => simp [extPsi_zero, extPsiInv_zero]
    | add p₁ p₂ ih1 ih2 => rw [extPsi_add, extPsiInv_add, ih1, ih2]
    | single n c =>
      rw [extPsi_single, extPsiInv_single, List.length_replicate, mul_div_cancel_right₀ _ (fact_pos_rat n)]
  · -- `Ψ (Ψinv x) = x`
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp [extPsiInv_zero, extPsi_zero]
    | add x₁ x₂ ih1 ih2 => rw [extPsiInv_add, extPsi_add, ih1, ih2]
    | single w c =>
      rw [extPsiInv_single, extPsi_single, div_mul_cancel₀ _ (fact_pos_rat w.length),
        ← list_eGen_eq_replicate m w]
  · -- `Ψ` preserves unit
    simp [extPsi_single, barEta]
  · -- `Ψ (polyMul p₁ p₂) = barSh (Ψ p₁) (Ψ p₂)`
    intro p₁ p₂
    have hmul_add_l : ∀ a b c, polyMul (a + b) c = polyMul a c + polyMul b c := by
      intro a b c; unfold polyMul
      apply Finsupp.sum_add_index'
      · intro _; simp
      · intro p c₁ c₂
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _; rw [add_mul, Finsupp.single_add]
    have hmul_add_r : ∀ a b c, polyMul a (b + c) = polyMul a b + polyMul a c := by
      intro a b c; unfold polyMul
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _
      exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])
    induction p₁ using Finsupp.induction_linear with
    | zero => simp [polyMul, extPsi_zero, barSh_zero_left]
    | add a b iha ihb => rw [hmul_add_l, extPsi_add, extPsi_add, barSh_add_left, iha, ihb]
    | single i c₁ =>
      induction p₂ using Finsupp.induction_linear with
      | zero => simp [polyMul, extPsi_zero, barSh_zero_right]
      | add a b iha ihb => rw [hmul_add_r, extPsi_add, extPsi_add, barSh_add_right, iha, ihb]
      | single j c₂ =>
        have hpm : polyMul (Finsupp.single i c₁) (Finsupp.single j c₂) =
            Finsupp.single (i + j) (c₁ * c₂) := by simp [polyMul]
        rw [hpm, extPsi_single, extPsi_single, extPsi_single, barSh_single, extCDGA_barShWord,
          Finsupp.smul_single, smul_eq_mul]
        congr 1
        have hf := choose_mul_fact_rat i j
        calc
          c₁ * c₂ * (Nat.factorial (i + j) : ℚ)
              = c₁ * c₂ * ((Nat.factorial i : ℚ) * (Nat.factorial j : ℚ) * (Nat.choose (i + j) i : ℚ)) := by
                  rw [hf]
          _ = c₁ * (Nat.factorial i : ℚ) * (c₂ * (Nat.factorial j : ℚ)) * (Nat.choose (i + j) i : ℚ) := by ring
  · -- `barD (Ψ p) = 0`
    intro p
    induction p using Finsupp.induction_linear with
    | zero => simp [extPsi_zero, barD_zero]
    | add p₁ p₂ ih1 ih2 => rw [extPsi_add, barD_add, ih1, ih2, add_zero]
    | single n c => rw [extPsi_single, barD_single, extCDGA_barDWord, smul_zero]
  · -- `barEps (Ψ p) = p 0`
    intro p
    induction p using Finsupp.induction_linear with
    | zero => simp [extPsi_zero, barEps]
    | add p₁ p₂ ih1 ih2 =>
      rw [extPsi_add]
      unfold barEps at ih1 ih2 ⊢
      rw [Finsupp.add_apply, Finsupp.add_apply, ih1, ih2]
    | single n c =>
      rw [extPsi_single]
      cases n with
      | zero => simp [barEps]
      | succ n =>
        simp [barEps]
  · -- `barDelta (Ψ p) = polyMapTensor Ψ (polyDelta p)`
    intro p
    have hpd_add : ∀ a b, polyDelta (a + b) = polyDelta a + polyDelta b := by
      intro a b; unfold polyDelta
      exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])
    have hpmt_add : ∀ t₁ t₂, polyMapTensor (extCDGA m) (extPsi m) (t₁ + t₂) =
        polyMapTensor (extCDGA m) (extPsi m) t₁ + polyMapTensor (extCDGA m) (extPsi m) t₂ := by
      intro t₁ t₂; unfold polyMapTensor
      apply Finsupp.sum_add_index'
      · intro _; simp
      · intro q c₁ c₂
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _
        have : (c₁ + c₂) * extPsi m (Finsupp.single q.1 1) u * extPsi m (Finsupp.single q.2 1) v =
            c₁ * extPsi m (Finsupp.single q.1 1) u * extPsi m (Finsupp.single q.2 1) v +
            c₂ * extPsi m (Finsupp.single q.1 1) u * extPsi m (Finsupp.single q.2 1) v := by ring
        rw [this, Finsupp.single_add]
    have hpmt_single : ∀ (i j : Nat) (c : ℚ),
        polyMapTensor (extCDGA m) (extPsi m) (Finsupp.single (i, j) c) =
          Finsupp.single (List.replicate i (eGen m), List.replicate j (eGen m))
            (c * (Nat.factorial i : ℚ) * (Nat.factorial j : ℚ)) := by
      intro i j c
      unfold polyMapTensor
      rw [Finsupp.sum_single_index (by simp)]
      dsimp only
      rw [extPsi_single, extPsi_single, one_mul, one_mul,
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    induction p using Finsupp.induction_linear with
    | zero => simp [extPsi_zero, barDelta_zero, polyDelta, polyMapTensor]
    | add p₁ p₂ ih1 ih2 => rw [extPsi_add, barDelta_add, hpd_add, hpmt_add, ih1, ih2]
    | single n c =>
      rw [extPsi_single, barDelta_single, barDeltaWord_eq_range, List.length_replicate]
      have hpd_s : polyDelta (Finsupp.single n c) = c • polyDeltaMono n := by simp [polyDelta]
      have hsmul_f1 : ∀ (s : Finset Nat) (f : Nat → (Nat × Nat) →₀ ℚ),
          c • s.sum f = s.sum (fun k => c • f k) := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ihs => rw [Finset.sum_insert hk, Finset.sum_insert hk, smul_add, ihs]
      have hsmul_f2 : ∀ (k : ℚ) (s : Finset Nat) (f : Nat → BarTensor (extCDGA m)),
          k • s.sum f = s.sum (fun i => k • f i) := by
        intro k s f; induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ihs => rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_add, ihs]
      rw [hpd_s, polyDeltaMono_eq_finset, hsmul_f1]
      have hpmt_finset : ∀ s : Finset Nat,
          polyMapTensor (extCDGA m) (extPsi m) (s.sum (fun k => c • Finsupp.single (k, n - k) (Nat.choose n k : ℚ))) =
            s.sum (fun k => Finsupp.single (List.replicate k (eGen m), List.replicate (n - k) (eGen m))
              (c * (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [polyMapTensor]
        | insert k s hk ihs =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, hpmt_add, ihs,
            Finsupp.smul_single, smul_eq_mul, hpmt_single]
      rw [hpmt_finset, hsmul_f2]
      apply Finset.sum_congr rfl; intro k hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have htake : (List.replicate n (eGen m)).take k = List.replicate k (eGen m) := by
        rw [List.take_replicate, Nat.min_eq_left hkle]
      have hdrop : (List.replicate n (eGen m)).drop k = List.replicate (n - k) (eGen m) := by
        rw [List.drop_replicate]
      rw [htake, hdrop, Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1
      have hfact := choose_mul_fact_rat k (n - k)
      rw [Nat.add_sub_of_le hkle] at hfact
      calc
        c * (Nat.factorial n : ℚ)
            = c * ((Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) * (Nat.choose n k : ℚ)) := by
                rw [hfact]
        _ = c * (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) := by ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_230263.main :=
  ⟨OMA.prove_part1, OMA.prove_part2, OMA.prove_part3⟩
