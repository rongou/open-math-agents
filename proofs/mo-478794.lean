import OMAStatements.S_mo_478794
import Mathlib

noncomputable section

namespace OMA.S_mo_478794

/-! ### Section 1: Constructive Finite Search & Basic Ring/Module/Group Lemmas -/

/-! ### Module Arithmetic Helpers -/

section ModHelpers

variable {R : RingData} {n : Nat}

lemma wmod_add_zero (U : WMod R n) (u : U.Carrier) : U.add u U.zero = u := by
  rw [U.add_comm, U.zero_add]

lemma wmod_add_right_neg (U : WMod R n) (u : U.Carrier) : U.add u (U.neg u) = U.zero := by
  rw [U.add_comm, U.add_left_neg]

lemma wmod_add_left_cancel (U : WMod R n) {a b c : U.Carrier} (h : U.add a b = U.add a c) :
    b = c := by
  have h1 := congrArg (U.add (U.neg a)) h
  rw [← U.add_assoc, ← U.add_assoc, U.add_left_neg, U.zero_add, U.zero_add] at h1
  exact h1

lemma wmod_neg_unique (U : WMod R n) {a b : U.Carrier} (h : U.add a b = U.zero) :
    b = U.neg a := by
  apply wmod_add_left_cancel U (a := a)
  rw [h, wmod_add_right_neg]

lemma wmod_neg_zero (U : WMod R n) : U.neg U.zero = U.zero :=
  (wmod_neg_unique U (U.zero_add U.zero)).symm

lemma wmod_neg_neg (U : WMod R n) (u : U.Carrier) : U.neg (U.neg u) = u :=
  (wmod_neg_unique U (U.add_left_neg u)).symm

lemma wmod_neg_add (U : WMod R n) (u v : U.Carrier) :
    U.neg (U.add u v) = U.add (U.neg u) (U.neg v) := by
  symm
  apply wmod_neg_unique U
  calc U.add (U.add u v) (U.add (U.neg u) (U.neg v))
      = U.add u (U.add v (U.add (U.neg u) (U.neg v))) := U.add_assoc _ _ _
    _ = U.add u (U.add (U.neg u) (U.add v (U.neg v))) := by
        rw [← U.add_assoc v (U.neg u), U.add_comm v (U.neg u), U.add_assoc]
    _ = U.add u (U.add (U.neg u) U.zero) := by rw [wmod_add_right_neg]
    _ = U.zero := by rw [wmod_add_zero, wmod_add_right_neg]

lemma wmod_smul_zero (U : WMod R n) (r : R.Carrier) : U.smul r U.zero = U.zero := by
  apply wmod_add_left_cancel U (a := U.smul r U.zero)
  rw [← U.smul_add, U.zero_add, wmod_add_zero]

lemma wmod_smul_neg (U : WMod R n) (r : R.Carrier) (u : U.Carrier) :
    U.smul r (U.neg u) = U.neg (U.smul r u) := by
  apply wmod_neg_unique U
  rw [← U.smul_add, wmod_add_right_neg, wmod_smul_zero]

lemma wmod_act_zero (U : WMod R n) (g : HyperOct n) : U.act g U.zero = U.zero := by
  apply wmod_add_left_cancel U (a := U.act g U.zero)
  rw [← U.act_add, U.zero_add, wmod_add_zero]

lemma wmod_act_neg (U : WMod R n) (g : HyperOct n) (u : U.Carrier) :
    U.act g (U.neg u) = U.neg (U.act g u) := by
  apply wmod_neg_unique U
  rw [← U.act_add, wmod_add_right_neg, wmod_act_zero]

lemma wmod_hom_zero {U V : WMod R n} (f : WModHom U V) : f.toFun U.zero = V.zero := by
  apply wmod_add_left_cancel V (a := f.toFun U.zero)
  rw [← f.map_add, U.zero_add, wmod_add_zero]

lemma wmod_hom_neg {U V : WMod R n} (f : WModHom U V) (u : U.Carrier) :
    f.toFun (U.neg u) = V.neg (f.toFun u) := by
  apply wmod_neg_unique V
  rw [← f.map_add, wmod_add_right_neg, wmod_hom_zero]

lemma wmod_eq_zero_of_add_self (U : WMod R n) (half : R.Carrier) (hhalf : R.add half half = R.one)
    {u : U.Carrier} (h : U.add u u = U.zero) : u = U.zero := by
  calc u = U.smul R.one u := (U.one_smul u).symm
    _ = U.smul (R.add half half) u := by rw [hhalf]
    _ = U.add (U.smul half u) (U.smul half u) := U.add_smul half half u
    _ = U.smul half (U.add u u) := (U.smul_add half u u).symm
    _ = U.smul half U.zero := by rw [h]
    _ = U.zero := wmod_smul_zero U half

lemma ymod_add_zero {i : Fin (n + 1)} (V : YoungMod R n i) (u : V.Carrier) :
    V.add u V.zero = u := by rw [V.add_comm, V.zero_add]

lemma ymod_add_right_neg {i : Fin (n + 1)} (V : YoungMod R n i) (u : V.Carrier) :
    V.add u (V.neg u) = V.zero := by rw [V.add_comm, V.add_left_neg]

lemma ymod_add_left_cancel {i : Fin (n + 1)} (V : YoungMod R n i) {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  have h1 := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

lemma ymod_neg_unique {i : Fin (n + 1)} (V : YoungMod R n i) {a b : V.Carrier}
    (h : V.add a b = V.zero) : b = V.neg a := by
  apply ymod_add_left_cancel V (a := a)
  rw [h, ymod_add_right_neg]

lemma ymod_neg_zero {i : Fin (n + 1)} (V : YoungMod R n i) : V.neg V.zero = V.zero :=
  (ymod_neg_unique V (V.zero_add V.zero)).symm

lemma ymod_neg_neg {i : Fin (n + 1)} (V : YoungMod R n i) (u : V.Carrier) :
    V.neg (V.neg u) = u :=
  (ymod_neg_unique V (V.add_left_neg u)).symm

lemma ymod_neg_add {i : Fin (n + 1)} (V : YoungMod R n i) (u v : V.Carrier) :
    V.neg (V.add u v) = V.add (V.neg u) (V.neg v) := by
  symm; apply ymod_neg_unique V
  calc V.add (V.add u v) (V.add (V.neg u) (V.neg v))
      = V.add u (V.add v (V.add (V.neg u) (V.neg v))) := V.add_assoc _ _ _
    _ = V.add u (V.add (V.neg u) (V.add v (V.neg v))) := by
        rw [← V.add_assoc v (V.neg u), V.add_comm v (V.neg u), V.add_assoc]
    _ = V.add u (V.add (V.neg u) V.zero) := by rw [ymod_add_right_neg]
    _ = V.zero := by rw [ymod_add_zero, ymod_add_right_neg]

lemma ymod_smul_zero {i : Fin (n + 1)} (V : YoungMod R n i) (r : R.Carrier) :
    V.smul r V.zero = V.zero := by
  apply ymod_add_left_cancel V (a := V.smul r V.zero)
  rw [← V.smul_add, V.zero_add, ymod_add_zero]

lemma ymod_smul_neg {i : Fin (n + 1)} (V : YoungMod R n i) (r : R.Carrier) (u : V.Carrier) :
    V.smul r (V.neg u) = V.neg (V.smul r u) := by
  apply ymod_neg_unique V
  rw [← V.smul_add, ymod_add_right_neg, ymod_smul_zero]

lemma ymod_act_zero {i : Fin (n + 1)} (V : YoungMod R n i) (g : YoungGroup n i) :
    V.act g V.zero = V.zero := by
  apply ymod_add_left_cancel V (a := V.act g V.zero)
  rw [← V.act_add, V.zero_add, ymod_add_zero]

lemma ymod_act_neg {i : Fin (n + 1)} (V : YoungMod R n i) (g : YoungGroup n i) (u : V.Carrier) :
    V.act g (V.neg u) = V.neg (V.act g u) := by
  apply ymod_neg_unique V
  rw [← V.act_add, ymod_add_right_neg, ymod_act_zero]

lemma ymod_hom_zero {i : Fin (n + 1)} {U V : YoungMod R n i} (f : YoungModHom U V) :
    f.toFun U.zero = V.zero := by
  apply ymod_add_left_cancel V (a := f.toFun U.zero)
  rw [← f.map_add, U.zero_add, ymod_add_zero]

lemma ymod_hom_neg {i : Fin (n + 1)} {U V : YoungMod R n i} (f : YoungModHom U V) (u : U.Carrier) :
    f.toFun (U.neg u) = V.neg (f.toFun u) := by
  apply ymod_neg_unique V
  rw [← f.map_add, ymod_add_right_neg, ymod_hom_zero]

lemma ymod_eq_zero_of_add_self {i : Fin (n + 1)} (V : YoungMod R n i)
    (half : R.Carrier) (hhalf : R.add half half = R.one)
    {u : V.Carrier} (h : V.add u u = V.zero) : u = V.zero := by
  calc u = V.smul R.one u := (V.one_smul u).symm
    _ = V.smul (R.add half half) u := by rw [hhalf]
    _ = V.add (V.smul half u) (V.smul half u) := V.add_smul half half u
    _ = V.smul half (V.add u u) := (V.smul_add half u u).symm
    _ = V.smul half V.zero := by rw [h]
    _ = V.zero := ymod_smul_zero V half

lemma wModHom_ext {U V : WMod R n} {f g : WModHom U V} (h : ∀ u, f.toFun u = g.toFun u) :
    f = g := by
  cases f; cases g; congr; funext u; exact h u

lemma youngModHom_ext {i : Fin (n + 1)} {U V : YoungMod R n i} {f g : YoungModHom U V}
    (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  cases f; cases g; congr; funext u; exact h u

end ModHelpers

/-! ### Section 2: Hyperoctahedral & Young Group Laws -/

section GroupLaws

lemma hyperOct_ext {n : Nat} {x y : HyperOct n}
    (hs : x.sgn = y.sgn) (hp : x.perm = y.perm) : x = y := by
  cases x; cases y; subst hs; subst hp; rfl

lemma perm_ext {α : Type} {p q : Equiv.Perm α} (h : ∀ a, p a = q a) : p = q :=
  Equiv.ext h

lemma hyperMul_assoc {n : Nat} (x y z : HyperOct n) :
    hyperMul (hyperMul x y) z = hyperMul x (hyperMul y z) := by
  apply hyperOct_ext
  · funext k; simp only [hyperMul, Equiv.symm_trans_apply, Bool.xor_assoc]
  · apply perm_ext; intro k; rfl

lemma hyperOne_mul {n : Nat} (x : HyperOct n) : hyperMul (hyperOne n) x = x := by
  apply hyperOct_ext
  · funext k; simp only [hyperMul, hyperOne, Equiv.refl_symm, Equiv.refl_apply, Bool.false_xor]
  · apply perm_ext; intro k; rfl

lemma hyperMul_one {n : Nat} (x : HyperOct n) : hyperMul x (hyperOne n) = x := by
  apply hyperOct_ext
  · funext k; simp only [hyperMul, hyperOne, Bool.xor_false]
  · apply perm_ext; intro k; rfl

lemma signGen_mul_self {n : Nat} (j : Fin n) :
    hyperMul (signGen j) (signGen j) = hyperOne n := by
  apply hyperOct_ext
  · funext k; simp only [hyperMul, signGen, hyperOne, Equiv.refl_symm, Equiv.refl_apply, Bool.xor_self]
  · apply perm_ext; intro k; rfl

lemma signGen_comm {n : Nat} (j k : Fin n) :
    hyperMul (signGen j) (signGen k) = hyperMul (signGen k) (signGen j) := by
  apply hyperOct_ext
  · funext m; simp only [hyperMul, signGen, Equiv.refl_symm, Equiv.refl_apply, Bool.xor_comm]
  · apply perm_ext; intro m; rfl

lemma permEmbed_one (n : Nat) : permEmbed (Equiv.refl (Fin n)) = hyperOne n := rfl

lemma permEmbed_mul {n : Nat} (π1 π2 : Equiv.Perm (Fin n)) :
    hyperMul (permEmbed π1) (permEmbed π2) = permEmbed (π2.trans π1) := by
  apply hyperOct_ext
  · funext k; rfl
  · rfl

lemma permEmbed_mul_signGen {n : Nat} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    hyperMul (permEmbed π) (signGen j) = hyperMul (signGen (π j)) (permEmbed π) := by
  apply hyperOct_ext
  · funext k
    simp only [hyperMul, permEmbed, signGen, Equiv.refl_symm, Equiv.refl_apply, Bool.false_xor, Bool.xor_false]
    by_cases h : k = π j
    · subst h; rw [Equiv.symm_apply_apply]; simp
    · have h' : π.symm k ≠ j := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
      simp [h, h']
  · apply perm_ext; intro k; rfl

lemma hyper_decomp {n : Nat} (g : HyperOct n) :
    g = hyperMul ⟨g.sgn, Equiv.refl (Fin n)⟩ (permEmbed g.perm) := by
  apply hyperOct_ext
  · funext k; simp only [hyperMul, permEmbed, Equiv.refl_symm, Equiv.refl_apply, Bool.xor_false]
  · apply perm_ext; intro k; rfl

lemma youngGroup_ext {n : Nat} {i : Fin (n + 1)} {x y : YoungGroup n i}
    (hl : x.left = y.left) (hr : x.right = y.right) : x = y := by
  cases x; cases y; subst hl; subst hr; rfl

lemma youngPerm_one (n : Nat) (i : Fin (n + 1)) :
    youngPerm (youngOne n i) = Equiv.refl (Fin n) := by
  apply perm_ext; intro j
  simp only [youngPerm, youngPermFwd, youngOne, Equiv.coe_fn_mk, Equiv.refl_apply]
  by_cases h : j.val < i.val
  · rw [dif_pos h]
  · rw [dif_neg h]; apply Fin.ext; dsimp only; omega

lemma youngPerm_mul {n : Nat} {i : Fin (n + 1)} (x y : YoungGroup n i) :
    youngPerm (youngMul x y) = (youngPerm y).trans (youngPerm x) := by
  apply perm_ext; intro j
  apply Fin.ext
  change (youngPermFwd (youngMul x y) j).val = (youngPermFwd x (youngPermFwd y j)).val
  by_cases h : j.val < i.val
  · have hy : youngPermFwd y j = ⟨(y.left ⟨j.val, h⟩).val,
        Nat.lt_of_lt_of_le (y.left ⟨j.val, h⟩).isLt (Nat.le_of_lt_succ i.isLt)⟩ := dif_pos h
    have hxy : youngPermFwd (youngMul x y) j = ⟨((youngMul x y).left ⟨j.val, h⟩).val,
        Nat.lt_of_lt_of_le ((youngMul x y).left ⟨j.val, h⟩).isLt (Nat.le_of_lt_succ i.isLt)⟩ := dif_pos h
    rw [hxy, hy]
    dsimp only [youngPermFwd]
    rw [dif_pos (y.left ⟨j.val, h⟩).isLt]
    rfl
  · have hj' : j.val - i.val < n - i.val := by have := j.isLt; omega
    have hy : youngPermFwd y j = ⟨i.val + (y.right ⟨j.val - i.val, hj'⟩).val,
        by have := (y.right ⟨j.val - i.val, hj'⟩).isLt; have := Nat.le_of_lt_succ i.isLt; omega⟩ := dif_neg h
    have hxy : youngPermFwd (youngMul x y) j = ⟨i.val + ((youngMul x y).right ⟨j.val - i.val, hj'⟩).val,
        by have := ((youngMul x y).right ⟨j.val - i.val, hj'⟩).isLt; have := Nat.le_of_lt_succ i.isLt; omega⟩ := dif_neg h
    have h1 : ¬ (i.val + (y.right ⟨j.val - i.val, hj'⟩).val < i.val) := by omega
    rw [hxy, hy]
    dsimp only [youngPermFwd]
    rw [dif_neg h1]
    dsimp only [youngMul, Equiv.trans_apply]
    have hfin : (⟨i.val + (y.right ⟨j.val - i.val, hj'⟩).val - i.val,
        by have := (y.right ⟨j.val - i.val, hj'⟩).isLt; omega⟩ : Fin (n - i.val)) =
        y.right ⟨j.val - i.val, hj'⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin]

lemma youngPerm_lt_iff {n : Nat} {i : Fin (n + 1)} (g : YoungGroup n i) (j : Fin n) :
    (youngPerm g j).val < i.val ↔ j.val < i.val := by
  simp only [youngPerm, youngPermFwd, Equiv.coe_fn_mk]
  by_cases h : j.val < i.val
  · rw [dif_pos h]; exact ⟨fun _ => h, fun _ => (g.left ⟨j.val, h⟩).isLt⟩
  · rw [dif_neg h]; dsimp only; constructor <;> intro h' <;> omega

lemma youngPerm_inj {n : Nat} {i : Fin (n + 1)} {x y : YoungGroup n i}
    (h : youngPerm x = youngPerm y) : x = y := by
  apply youngGroup_ext
  · apply perm_ext; intro a
    have ha : a.val < n := Nat.lt_of_lt_of_le a.isLt (Nat.le_of_lt_succ i.isLt)
    have h1 := congrArg Fin.val (congrArg (fun p => p ⟨a.val, ha⟩) h)
    simp only [youngPerm, youngPermFwd, Equiv.coe_fn_mk, dif_pos a.isLt] at h1
    exact Fin.ext h1
  · apply perm_ext; intro b
    have hb : i.val + b.val < n := by have := b.isLt; have := Nat.le_of_lt_succ i.isLt; omega
    have h1 := congrArg Fin.val (congrArg (fun p => p ⟨i.val + b.val, hb⟩) h)
    have hnot : ¬ (i.val + b.val < i.val) := by omega
    simp only [youngPerm, youngPermFwd, Equiv.coe_fn_mk, dif_neg hnot] at h1
    have hfin : (⟨i.val + b.val - i.val, by omega⟩ : Fin (n - i.val)) = b := Fin.ext (by dsimp only; omega)
    rw [hfin] at h1
    exact Fin.ext (by omega)

lemma youngEmbed_one (n : Nat) (i : Fin (n + 1)) :
    youngEmbed (youngOne n i) = hyperOne n := by
  simp only [youngEmbed, youngPerm_one, permEmbed_one]

lemma youngEmbed_mul {n : Nat} {i : Fin (n + 1)} (x y : YoungGroup n i) :
    youngEmbed (youngMul x y) = hyperMul (youngEmbed x) (youngEmbed y) := by
  simp only [youngEmbed, youngPerm_mul, permEmbed_mul]

end GroupLaws

/-! ### Section 3: Boolean Subsets, Popcount, Canonical Cosets `σ_I`, and Young Cocycle `τ(π, I)` -/

section SubsetCombinatorics

def natSum : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + natSum (fun i => f i.succ)

lemma natSum_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    natSum f = natSum g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natSum]; rw [h, ih fun i => h i.succ]

lemma natSum_zero (m : Nat) : natSum (fun _ : Fin m => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natSum, Nat.zero_add, ih]

lemma natSum_add {m : Nat} (f g : Fin m → Nat) :
    natSum (fun i => f i + g i) = natSum f + natSum g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natSum, ih]; omega

lemma natSum_swap {m k : Nat} (f : Fin m → Fin k → Nat) :
    natSum (fun i => natSum (fun j => f i j)) = natSum (fun j => natSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [natSum, natSum_zero]
  | succ m ih => simp only [natSum, ih, ← natSum_add]

lemma natSum_ite_eq {m : Nat} (a : Fin m) (f : Fin m → Nat) :
    natSum (fun i => if i = a then f i else 0) = f a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases a using Fin.cases with
    | zero =>
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      simp only [natSum, h0, ↓reduceIte]
      have htl : natSum (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then f i.succ else 0) = 0 := by
        rw [natSum_congr (g := fun _ => 0) (fun i => by simp [Fin.succ_ne_zero]), natSum_zero]
      rw [htl, Nat.add_zero]
    | succ a0 =>
      simp only [natSum]
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ a0.succ := (Fin.succ_ne_zero a0).symm
      rw [if_neg h0, Nat.zero_add]
      have htl : natSum (fun i : Fin m => if i.succ = a0.succ then f i.succ else 0) =
          natSum (fun i : Fin m => if i = a0 then f i.succ else 0) := by
        apply natSum_congr; intro i
        by_cases h : i = a0
        · subst h; simp
        · have hs : i.succ ≠ a0.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [h, hs]
      rw [htl, ih a0]

lemma natSum_perm {m : Nat} (π : Equiv.Perm (Fin m)) (f : Fin m → Nat) :
    natSum (fun i => f (π i)) = natSum f := by
  have hstep : ∀ i : Fin m, f (π i) = natSum (fun j => if j = π i then f j else 0) :=
    fun i => (natSum_ite_eq (π i) f).symm
  rw [natSum_congr hstep, natSum_swap]
  apply natSum_congr; intro j
  have hcond : ∀ i : Fin m, (if j = π i then f j else 0) = (if i = π.symm j then f j else 0) := by
    intro i
    by_cases h : i = π.symm j
    · subst h; rw [Equiv.apply_symm_apply]; simp
    · have hne : j ≠ π i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
      simp [h, hne]
  rw [natSum_congr hcond, natSum_ite_eq]

def boolCount {n : Nat} (I : Fin n → Bool) : Nat :=
  natSum (fun j => if I j then 1 else 0)

lemma natSum_le_of_le_one {m : Nat} (f : Fin m → Nat) (hf : ∀ i, f i ≤ 1) :
    natSum f ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [natSum]
    have h0 := hf ⟨0, Nat.zero_lt_succ m⟩
    have htl := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

lemma boolCount_le {n : Nat} (I : Fin n → Bool) : boolCount I ≤ n :=
  natSum_le_of_le_one _ (fun j => by cases I j <;> decide)

def popcount {n : Nat} (I : Fin n → Bool) : Fin (n + 1) :=
  ⟨boolCount I, Nat.lt_succ_of_le (boolCount_le I)⟩

def permSubset {n : Nat} (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) : Fin n → Bool :=
  fun k => I (π.symm k)

lemma permSubset_one {n : Nat} (I : Fin n → Bool) :
    permSubset (Equiv.refl (Fin n)) I = I := rfl

lemma permSubset_mul {n : Nat} (π1 π2 : Equiv.Perm (Fin n)) (I : Fin n → Bool) :
    permSubset (π2.trans π1) I = permSubset π1 (permSubset π2 I) := by
  funext k; simp only [permSubset, Equiv.symm_trans_apply]

lemma popcount_permSubset {n : Nat} (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) :
    popcount (permSubset π I) = popcount I := by
  apply Fin.ext
  exact natSum_perm π.symm (fun j => if I j then 1 else 0)

def rankTrue {n : Nat} (I : Fin n → Bool) (j : Fin n) : Nat :=
  natSum (fun k : Fin n => if k.val < j.val && I k then 1 else 0)

def rankFalse {n : Nat} (I : Fin n → Bool) (j : Fin n) : Nat :=
  natSum (fun k : Fin n => if k.val < j.val && !I k then 1 else 0)

lemma natSum_mono {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i ≤ g i) :
    natSum f ≤ natSum g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [natSum]
    have h0 := h ⟨0, Nat.zero_lt_succ m⟩
    have htl := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    omega

lemma natSum_strict_mono {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i ≤ g i)
    (a : Fin m) (ha : f a < g a) : natSum f < natSum g := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases a using Fin.cases with
    | zero =>
      simp only [natSum]
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ < g ⟨0, Nat.zero_lt_succ m⟩ := ha
      have htl := natSum_mono (fun i : Fin m => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
      omega
    | succ a0 =>
      simp only [natSum]
      have h0 := h ⟨0, Nat.zero_lt_succ m⟩
      have htl := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ) a0 ha
      omega

lemma rankTrue_lt_boolCount {n : Nat} (I : Fin n → Bool) (j : Fin n) (hj : I j = true) :
    rankTrue I j < boolCount I := by
  apply natSum_strict_mono _ _ (fun k => by
    by_cases hlt : k.val < j.val <;> cases h : I k <;> simp [hlt]) j
  simp [hj]

lemma rankTrue_strict_mono {n : Nat} (I : Fin n → Bool) {j1 j2 : Fin n}
    (hlt : j1.val < j2.val) (h1 : I j1 = true) : rankTrue I j1 < rankTrue I j2 := by
  apply natSum_strict_mono _ _ (fun k => by
    by_cases hlt1 : k.val < j1.val
    · have hlt2 : k.val < j2.val := Nat.lt_trans hlt1 hlt
      cases hk : I k <;> simp [hlt1, hlt2]
    · by_cases hlt2 : k.val < j2.val <;> cases hk : I k <;> simp [hlt1, hlt2]) j1
  simp [h1, hlt]

lemma rankFalse_strict_mono {n : Nat} (I : Fin n → Bool) {j1 j2 : Fin n}
    (hlt : j1.val < j2.val) (h1 : I j1 = false) : rankFalse I j1 < rankFalse I j2 := by
  apply natSum_strict_mono _ _ (fun k => by
    by_cases hlt1 : k.val < j1.val
    · have hlt2 : k.val < j2.val := Nat.lt_trans hlt1 hlt
      cases hk : I k <;> simp [hlt1, hlt2]
    · by_cases hlt2 : k.val < j2.val <;> cases hk : I k <;> simp [hlt1, hlt2]) j1
  simp [h1, hlt]

lemma natSum_ones (m : Nat) : natSum (fun _ : Fin m => 1) = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [natSum, ih]; omega

lemma boolCount_add_rankFalse_lt {n : Nat} (I : Fin n → Bool) (j : Fin n) (hj : I j = false) :
    boolCount I + rankFalse I j < n := by
  have hsum : boolCount I + rankFalse I j =
      natSum (fun k : Fin n => (if I k then 1 else 0) + (if k.val < j.val && !I k then 1 else 0)) :=
    (natSum_add _ _).symm
  have hlt : natSum (fun k : Fin n => (if I k then 1 else 0) + (if k.val < j.val && !I k then 1 else 0)) <
      natSum (fun _ : Fin n => 1) := by
    apply natSum_strict_mono _ _ (fun k => by
      by_cases hkj : k.val < j.val <;> cases hk : I k <;> simp [hkj]) j
    simp [hj]
  have hone : natSum (fun _ : Fin n => 1) = n := natSum_ones n
  omega

def sigmaInvFun {n : Nat} (I : Fin n → Bool) (j : Fin n) : Fin n :=
  if h : I j = true then
    ⟨rankTrue I j, Nat.lt_of_lt_of_le (rankTrue_lt_boolCount I j h) (boolCount_le I)⟩
  else
    have hf : I j = false := by cases hj : I j <;> simp_all
    ⟨boolCount I + rankFalse I j, boolCount_add_rankFalse_lt I j hf⟩

lemma sigmaInvFun_inj {n : Nat} (I : Fin n → Bool) (j1 j2 : Fin n)
    (heq : sigmaInvFun I j1 = sigmaInvFun I j2) : j1 = j2 := by
  have hval := congrArg Fin.val heq
  dsimp only [sigmaInvFun] at hval
  by_cases h1 : I j1 = true <;> by_cases h2 : I j2 = true
  · rw [dif_pos h1, dif_pos h2] at hval
    dsimp only at hval
    by_cases hlt : j1.val < j2.val
    · exact False.elim (Nat.ne_of_lt (rankTrue_strict_mono I hlt h1) hval)
    · by_cases hgt : j2.val < j1.val
      · exact False.elim (Nat.ne_of_lt (rankTrue_strict_mono I hgt h2) hval.symm)
      · exact Fin.ext (by omega)
  · rw [dif_pos h1, dif_neg h2] at hval
    dsimp only at hval
    have hlt := rankTrue_lt_boolCount I j1 h1
    omega
  · rw [dif_neg h1, dif_pos h2] at hval
    dsimp only at hval
    have hlt := rankTrue_lt_boolCount I j2 h2
    omega
  · rw [dif_neg h1, dif_neg h2] at hval
    dsimp only at hval
    have hf1 : I j1 = false := by cases hj : I j1 <;> simp_all
    have hf2 : I j2 = false := by cases hj : I j2 <;> simp_all
    have hrf : rankFalse I j1 = rankFalse I j2 := by omega
    by_cases hlt : j1.val < j2.val
    · exact False.elim (Nat.ne_of_lt (rankFalse_strict_mono I hlt hf1) hrf)
    · by_cases hgt : j2.val < j1.val
      · exact False.elim (Nat.ne_of_lt (rankFalse_strict_mono I hgt hf2) hrf.symm)
      · exact Fin.ext (by omega)

/-- Canonical order-preserving coset representative `σ_I ∈ S_n` sending
`{0, ..., |I|-1}` onto `{j | I j = true}` and `{|I|, ..., n-1}` onto `{j | I j = false}`. -/
def sigma {n : Nat} (I : Fin n → Bool) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (sigmaInvFun_inj I))).symm

lemma sigma_symm_lt_iff {n : Nat} (I : Fin n → Bool) (j : Fin n) :
    ((sigma I).symm j).val < (popcount I).val ↔ I j = true := by
  change (sigmaInvFun I j).val < boolCount I ↔ I j = true
  dsimp only [sigmaInvFun]
  by_cases h : I j = true
  · rw [dif_pos h]; dsimp only
    exact ⟨fun _ => h, fun _ => rankTrue_lt_boolCount I j h⟩
  · rw [dif_neg h]; dsimp only
    constructor
    · intro hlt; omega
    · intro ht; exact False.elim (h ht)

lemma sigma_true_iff {n : Nat} (I : Fin n → Bool) (r : Fin n) :
    I (sigma I r) = true ↔ r.val < (popcount I).val := by
  have h := sigma_symm_lt_iff I (sigma I r)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

def canonSubset (n : Nat) (i : Fin (n + 1)) : Fin n → Bool :=
  fun j => decide (j.val < i.val)

lemma natSum_lt_count {m : Nat} (k : Nat) (hk : k ≤ m) :
    natSum (fun j : Fin m => if j.val < k then 1 else 0) = k := by
  induction m generalizing k with
  | zero => change 0 = k; omega
  | succ m ih =>
    cases k with
    | zero =>
      simp only [natSum]
      have h0 : ¬ (0 < 0) := by omega
      rw [if_neg h0, Nat.zero_add]
      have htl : natSum (fun i : Fin m => if i.succ.val < 0 then 1 else 0) = 0 := by
        rw [natSum_congr (g := fun _ => 0) (fun i => by simp), natSum_zero]
      exact htl
    | succ k =>
      simp only [natSum]
      have h0 : (0 : Nat) < k + 1 := Nat.zero_lt_succ k
      rw [if_pos h0]
      have htl : natSum (fun i : Fin m => if i.succ.val < k + 1 then 1 else 0) =
          natSum (fun i : Fin m => if i.val < k then 1 else 0) := by
        apply natSum_congr; intro i
        by_cases h : i.val < k
        · have hs : i.succ.val < k + 1 := Nat.succ_lt_succ h
          rw [if_pos hs, if_pos h]
        · have hs : ¬ (i.succ.val < k + 1) := fun h' => h (Nat.lt_of_succ_lt_succ h')
          rw [if_neg hs, if_neg h]
      rw [htl, ih k (Nat.le_of_succ_le_succ hk)]
      omega

lemma popcount_canonSubset (n : Nat) (i : Fin (n + 1)) :
    popcount (canonSubset n i) = i := by
  apply Fin.ext
  change natSum (fun j : Fin n => if decide (j.val < i.val) then 1 else 0) = i.val
  have h : ∀ j : Fin n, (if decide (j.val < i.val) then 1 else 0) = (if j.val < i.val then 1 else 0) := by
    intro j; by_cases hj : j.val < i.val <;> simp [hj]
  rw [natSum_congr h, natSum_lt_count i.val (Nat.le_of_lt_succ i.isLt)]

lemma sigma_canonSubset (n : Nat) (i : Fin (n + 1)) :
    sigma (canonSubset n i) = Equiv.refl (Fin n) := by
  have hinv : sigmaInvFun (canonSubset n i) = id := by
    funext j
    apply Fin.ext
    simp only [sigmaInvFun, id]
    by_cases hj : j.val < i.val
    · have ht : canonSubset n i j = true := by simp [canonSubset, hj]
      rw [dif_pos ht]
      dsimp only [rankTrue]
      have h : ∀ k : Fin n, (if k.val < j.val && canonSubset n i k then 1 else 0) =
          (if k.val < j.val then 1 else 0) := by
        intro k
        by_cases hk : k.val < j.val
        · have hki : k.val < i.val := Nat.lt_trans hk hj
          simp [canonSubset, hk, hki]
        · simp [hk]
      rw [natSum_congr h, natSum_lt_count j.val (Nat.le_of_lt j.isLt)]
    · have hf : ¬ (canonSubset n i j = true) := by simp [canonSubset, hj]
      rw [dif_neg hf]
      dsimp only [rankFalse]
      have hbc : boolCount (canonSubset n i) = i.val := congrArg Fin.val (popcount_canonSubset n i)
      rw [hbc]
      have hadd : natSum (fun k : Fin n => if k.val < i.val then 1 else 0) +
          natSum (fun k : Fin n => if k.val < j.val && !canonSubset n i k then 1 else 0) =
          natSum (fun k : Fin n => if k.val < j.val then 1 else 0) := by
        rw [← natSum_add]
        apply natSum_congr; intro k
        by_cases hki : k.val < i.val
        · have hkj : k.val < j.val := by omega
          simp [canonSubset, hki, hkj]
        · by_cases hkj : k.val < j.val <;> simp [canonSubset, hki, hkj]
      have h1 := natSum_lt_count i.val (Nat.le_of_lt_succ i.isLt)
      have h2 := natSum_lt_count j.val (Nat.le_of_lt j.isLt)
      omega
  apply perm_ext; intro j
  have h1 : (sigma (canonSubset n i)).symm j = j := congrFun hinv j
  calc sigma (canonSubset n i) j
      = sigma (canonSubset n i) ((sigma (canonSubset n i)).symm j) := congrArg _ h1.symm
    _ = j := Equiv.apply_symm_apply _ j

/-- Auxiliary permutation `σ_{π·I}⁻¹ ∘ π ∘ σ_I` preserving `{0, ..., |I|-1}`. -/
def tauPerm {n : Nat} (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) : Equiv.Perm (Fin n) :=
  (sigma I).trans (π.trans (sigma (permSubset π I)).symm)

lemma tauPerm_lt_iff {n : Nat} (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) (r : Fin n) :
    (tauPerm π I r).val < (popcount I).val ↔ r.val < (popcount I).val := by
  simp only [tauPerm, Equiv.trans_apply]
  have hpc : (popcount I).val = (popcount (permSubset π I)).val :=
    congrArg Fin.val (popcount_permSubset π I).symm
  rw [hpc, sigma_symm_lt_iff]
  simp only [permSubset, Equiv.symm_apply_apply]
  rw [sigma_true_iff, hpc]

lemma tauPerm_symm_lt_iff {n : Nat} (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) (r : Fin n) :
    ((tauPerm π I).symm r).val < (popcount I).val ↔ r.val < (popcount I).val := by
  have h := tauPerm_lt_iff π I ((tauPerm π I).symm r)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Canonical Young subgroup cocycle `τ(π, I) ∈ S_{|I|} × S_{n-|I|}`. -/
def tau {n : Nat} (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) : YoungGroup n (popcount I) where
  left :=
    { toFun := fun a =>
        ⟨(tauPerm π I ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_lt_succ (popcount I).isLt)⟩).val,
          (tauPerm_lt_iff π I _).mpr a.isLt⟩
      invFun := fun a =>
        ⟨((tauPerm π I).symm ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_lt_succ (popcount I).isLt)⟩).val,
          (tauPerm_symm_lt_iff π I _).mpr a.isLt⟩
      left_inv := fun a => by
        apply Fin.ext; dsimp only
        exact congrArg Fin.val ((tauPerm π I).symm_apply_apply
          ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_lt_succ (popcount I).isLt)⟩)
      right_inv := fun a => by
        apply Fin.ext; dsimp only
        exact congrArg Fin.val ((tauPerm π I).apply_symm_apply
          ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_lt_succ (popcount I).isLt)⟩) }
  right :=
    { toFun := fun b =>
        let j : Fin n := ⟨(popcount I).val + b.val, by have := b.isLt; have := Nat.le_of_lt_succ (popcount I).isLt; omega⟩
        have hge : ¬ (tauPerm π I j).val < (popcount I).val := by
          rw [tauPerm_lt_iff]; dsimp only [j]; omega
        ⟨(tauPerm π I j).val - (popcount I).val, by have := (tauPerm π I j).isLt; omega⟩
      invFun := fun b =>
        let j : Fin n := ⟨(popcount I).val + b.val, by have := b.isLt; have := Nat.le_of_lt_succ (popcount I).isLt; omega⟩
        have hge : ¬ ((tauPerm π I).symm j).val < (popcount I).val := by
          rw [tauPerm_symm_lt_iff]; dsimp only [j]; omega
        ⟨((tauPerm π I).symm j).val - (popcount I).val, by have := ((tauPerm π I).symm j).isLt; omega⟩
      left_inv := fun b => by
        apply Fin.ext; dsimp only
        let j : Fin n := ⟨(popcount I).val + b.val, by have := b.isLt; have := Nat.le_of_lt_succ (popcount I).isLt; omega⟩
        have hge : ¬ (tauPerm π I j).val < (popcount I).val := by
          rw [tauPerm_lt_iff]; dsimp only [j]; omega
        have hfin : (⟨(popcount I).val + ((tauPerm π I j).val - (popcount I).val), by
            have := (tauPerm π I j).isLt; omega⟩ : Fin n) = tauPerm π I j := Fin.ext (by dsimp only; omega)
        rw [hfin, Equiv.symm_apply_apply]; dsimp only [j]; omega
      right_inv := fun b => by
        apply Fin.ext; dsimp only
        let j : Fin n := ⟨(popcount I).val + b.val, by have := b.isLt; have := Nat.le_of_lt_succ (popcount I).isLt; omega⟩
        have hge : ¬ ((tauPerm π I).symm j).val < (popcount I).val := by
          rw [tauPerm_symm_lt_iff]; dsimp only [j]; omega
        have hfin : (⟨(popcount I).val + (((tauPerm π I).symm j).val - (popcount I).val), by
            have := ((tauPerm π I).symm j).isLt; omega⟩ : Fin n) = (tauPerm π I).symm j := Fin.ext (by dsimp only; omega)
        rw [hfin, Equiv.apply_symm_apply]; dsimp only [j]; omega }

lemma youngPerm_tau {n : Nat} (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) :
    youngPerm (tau π I) = tauPerm π I := by
  apply perm_ext; intro r
  change youngPermFwd (tau π I) r = tauPerm π I r
  dsimp only [youngPermFwd, tau]
  by_cases h : r.val < (popcount I).val
  · rw [dif_pos h]; apply Fin.ext; rfl
  · rw [dif_neg h]
    apply Fin.ext; dsimp only [Equiv.coe_fn_mk]
    have hr : (⟨(popcount I).val + (r.val - (popcount I).val), by have := r.isLt; omega⟩ : Fin n) = r :=
      Fin.ext (by dsimp only; omega)
    rw [hr]
    have hge : ¬ (tauPerm π I r).val < (popcount I).val := by rw [tauPerm_lt_iff]; exact h
    omega

lemma perm_sigma_eq_sigma_tau {n : Nat} (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) :
    (sigma I).trans π = (youngPerm (tau π I)).trans (sigma (permSubset π I)) := by
  rw [youngPerm_tau]
  apply perm_ext; intro r
  simp only [tauPerm, Equiv.trans_apply, Equiv.apply_symm_apply]

lemma tau_one {n : Nat} (I : Fin n → Bool) :
    tau (Equiv.refl (Fin n)) I = youngOne n (popcount I) := by
  apply youngPerm_inj
  rw [youngPerm_tau, youngPerm_one]
  apply perm_ext; intro r
  simp only [tauPerm, permSubset_one, Equiv.trans_apply, Equiv.refl_apply, Equiv.symm_apply_apply]

/-- Cast along an equality of indices `i1 = i2` in `YoungGroup n`. -/
def castYoungGroup {n : Nat} {i1 i2 : Fin (n + 1)} (h : i1 = i2) (g : YoungGroup n i1) :
    YoungGroup n i2 := h ▸ g

lemma youngPerm_cast {n : Nat} {i1 i2 : Fin (n + 1)} (h : i1 = i2) (g : YoungGroup n i1) :
    youngPerm (castYoungGroup h g) = youngPerm g := by
  subst h; rfl

lemma tau_mul {n : Nat} (π1 π2 : Equiv.Perm (Fin n)) (I : Fin n → Bool) :
    tau (π2.trans π1) I =
      youngMul (castYoungGroup (popcount_permSubset π2 I) (tau π1 (permSubset π2 I))) (tau π2 I) := by
  apply youngPerm_inj
  rw [youngPerm_tau, youngPerm_mul, youngPerm_cast, youngPerm_tau, youngPerm_tau]
  apply perm_ext; intro r
  simp only [tauPerm, permSubset_mul, Equiv.trans_apply, Equiv.apply_symm_apply]

lemma permSubset_youngPerm_canon {n : Nat} {i : Fin (n + 1)} (g : YoungGroup n i) :
    permSubset (youngPerm g) (canonSubset n i) = canonSubset n i := by
  funext k
  simp only [permSubset, canonSubset]
  have h1 := youngPerm_lt_iff g ((youngPerm g).symm k)
  rw [Equiv.apply_symm_apply] at h1
  by_cases hk : k.val < i.val
  · have h2 : ((youngPerm g).symm k).val < i.val := h1.mp hk
    simp [hk, h2]
  · have h2 : ¬ (((youngPerm g).symm k).val < i.val) := fun h => hk (h1.mpr h)
    simp [hk, h2]

lemma tau_youngPerm_canon {n : Nat} {i : Fin (n + 1)} (g : YoungGroup n i) :
    castYoungGroup (popcount_canonSubset n i) (tau (youngPerm g) (canonSubset n i)) = g := by
  apply youngPerm_inj
  rw [youngPerm_cast, youngPerm_tau]
  apply perm_ext; intro r
  simp only [tauPerm, permSubset_youngPerm_canon, sigma_canonSubset, Equiv.trans_apply,
    Equiv.refl_symm, Equiv.refl_apply]

end SubsetCombinatorics

/-! ### Section 4: Sign Parity & Action of Pure Sign Elements -/

section SignParity

def signParity {n : Nat} (ε I : Fin n → Bool) : Bool :=
  decide (boolCount (fun j => ε j && !I j) % 2 = 1)

lemma boolCount_false (n : Nat) : boolCount (fun _ : Fin n => false) = 0 := by
  exact natSum_zero n

lemma signParity_false {n : Nat} (I : Fin n → Bool) :
    signParity (fun _ => false) I = false := by
  simp only [signParity, Bool.false_and, boolCount_false]; decide

lemma decide_mod2_congr {a b : Nat} (h : a = b) :
    decide (a % 2 = 1) = decide (b % 2 = 1) := by subst h; rfl

lemma signParity_perm {n : Nat} (π : Equiv.Perm (Fin n)) (ε I : Fin n → Bool) :
    signParity (fun k => ε (π.symm k)) (permSubset π I) = signParity ε I := by
  apply decide_mod2_congr
  exact natSum_perm π.symm (fun j => if ε j && !I j then 1 else 0)

lemma bool_xor_step_mod2 (a b : Bool) (x y z : Nat) (h : z % 2 = (x + y) % 2) :
    ((if xor a b then 1 else 0) + z) % 2 = (((if a then 1 else 0) + x) + ((if b then 1 else 0) + y)) % 2 := by
  cases a <;> cases b <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma natSum_mod2_xor {m : Nat} (f g : Fin m → Bool) :
    boolCount (fun j => xor (f j) (g j)) % 2 = (boolCount f + boolCount g) % 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact bool_xor_step_mod2 (f ⟨0, Nat.zero_lt_succ m⟩) (g ⟨0, Nat.zero_lt_succ m⟩)
      (boolCount (fun j => f j.succ)) (boolCount (fun j => g j.succ))
      (boolCount (fun j => xor (f j.succ) (g j.succ))) (ih (fun j => f j.succ) (fun j => g j.succ))

lemma signParity_xor {n : Nat} (ε1 ε2 I : Fin n → Bool) :
    signParity (fun j => xor (ε1 j) (ε2 j)) I = xor (signParity ε1 I) (signParity ε2 I) := by
  simp only [signParity]
  have h1 : (fun j => xor (ε1 j) (ε2 j) && !I j) =
      (fun j => xor (ε1 j && !I j) (ε2 j && !I j)) := by
    funext j; cases ε1 j <;> cases ε2 j <;> cases I j <;> rfl
  rw [h1, natSum_mod2_xor]
  have ha : (boolCount (fun j => ε1 j && !I j) + boolCount (fun j => ε2 j && !I j)) % 2 =
      (boolCount (fun j => ε1 j && !I j) % 2 + boolCount (fun j => ε2 j && !I j) % 2) % 2 := by
    omega
  rw [ha]
  have ha0 : boolCount (fun j => ε1 j && !I j) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb0 : boolCount (fun j => ε2 j && !I j) % 2 < 2 := Nat.mod_lt _ (by decide)
  revert ha0 hb0
  generalize boolCount (fun j => ε1 j && !I j) % 2 = x
  generalize boolCount (fun j => ε2 j && !I j) % 2 = y
  intro hx hy
  match x, y, hx, hy with
  | 0, 0, _, _ => decide
  | 0, 1, _, _ => decide
  | 1, 0, _, _ => decide
  | 1, 1, _, _ => decide

lemma signParity_signGen {n : Nat} (j : Fin n) (I : Fin n → Bool) :
    signParity (signGen j).sgn I = !I j := by
  have h : ∀ k : Fin n, (if decide (k = j) && !I k then 1 else 0) =
      if k = j then (if !I k then 1 else 0) else 0 := by
    intro k; by_cases hk : k = j <;> simp [hk]
  have hsum : boolCount (fun k : Fin n => (signGen j).sgn k && !I k) = (if !I j then 1 else 0) := by
    calc boolCount (fun k : Fin n => (signGen j).sgn k && !I k)
        = natSum (fun k : Fin n => if k = j then (if !I k then 1 else 0) else 0) := natSum_congr h
      _ = if !I j then 1 else 0 := natSum_ite_eq j (fun k => if !I k then 1 else 0)
  calc signParity (signGen j).sgn I
      = decide ((if !I j then 1 else 0) % 2 = 1) := decide_mod2_congr hsum
    _ = !I j := by cases I j <;> decide

def applySign {R : RingData} {n : Nat} (U : WMod R n) (b : Bool) (u : U.Carrier) : U.Carrier :=
  if b then U.neg u else u

lemma applySign_xor {R : RingData} {n : Nat} (U : WMod R n) (b1 b2 : Bool) (u : U.Carrier) :
    applySign U (xor b1 b2) u = applySign U b1 (applySign U b2 u) := by
  cases b1 <;> cases b2
  · rfl
  · rfl
  · rfl
  · exact (wmod_neg_neg U u).symm

def applySignY {R : RingData} {n : Nat} {i : Fin (n + 1)} (V : YoungMod R n i)
    (b : Bool) (u : V.Carrier) : V.Carrier :=
  if b then V.neg u else u

lemma applySignY_xor {R : RingData} {n : Nat} {i : Fin (n + 1)} (V : YoungMod R n i)
    (b1 b2 : Bool) (u : V.Carrier) :
    applySignY V (xor b1 b2) u = applySignY V b1 (applySignY V b2 u) := by
  cases b1 <;> cases b2
  · rfl
  · rfl
  · rfl
  · exact (ymod_neg_neg V u).symm

lemma applySignY_add {R : RingData} {n : Nat} {i : Fin (n + 1)} (V : YoungMod R n i)
    (b : Bool) (u v : V.Carrier) :
    applySignY V b (V.add u v) = V.add (applySignY V b u) (applySignY V b v) := by
  cases b
  · rfl
  · exact ymod_neg_add V u v

lemma applySignY_smul {R : RingData} {n : Nat} {i : Fin (n + 1)} (V : YoungMod R n i)
    (b : Bool) (r : R.Carrier) (u : V.Carrier) :
    applySignY V b (V.smul r u) = V.smul r (applySignY V b u) := by
  cases b
  · rfl
  · exact (ymod_smul_neg V r u).symm

lemma applySignY_act {R : RingData} {n : Nat} {i : Fin (n + 1)} (V : YoungMod R n i)
    (b : Bool) (g : YoungGroup n i) (u : V.Carrier) :
    applySignY V b (V.act g u) = V.act g (applySignY V b u) := by
  cases b
  · rfl
  · exact (ymod_act_neg V g u).symm

lemma applySignY_hom {R : RingData} {n : Nat} {i : Fin (n + 1)} {U V : YoungMod R n i}
    (f : YoungModHom U V) (b : Bool) (u : U.Carrier) :
    f.toFun (applySignY U b u) = applySignY V b (f.toFun u) := by
  cases b
  · rfl
  · exact ymod_hom_neg f u

/-- Action of a pure sign element `(ε, 1)` on an `I`-eigenvector equals `applySign (signParity ε I)`. -/
lemma act_pureSign_of_eig {R : RingData} {n : Nat} (U : WMod R n) (I : Fin n → Bool)
    (u : U.Carrier) (hu : ∀ j : Fin n, U.act (signGen j) u = if I j then u else U.neg u)
    (ε : Fin n → Bool) :
    U.act ⟨ε, Equiv.refl (Fin n)⟩ u = applySign U (signParity ε I) u := by
  -- Prove by induction on k ≤ n for sign vectors supported on `< k`
  have hprefix : ∀ (k : Nat) (hk : k ≤ n) (δ : Fin n → Bool),
      (∀ j : Fin n, k ≤ j.val → δ j = false) →
      U.act ⟨δ, Equiv.refl (Fin n)⟩ u = applySign U (signParity δ I) u := by
    intro k
    induction k with
    | zero =>
      intro _ δ hδ
      have hfalse : δ = fun _ => false := funext fun j => hδ j (Nat.zero_le _)
      subst hfalse
      rw [signParity_false]
      exact U.act_one u
    | succ k ih =>
      intro hk δ hδ
      let j0 : Fin n := ⟨k, hk⟩
      let δ' : Fin n → Bool := fun j => if j = j0 then false else δ j
      have hδ' : ∀ j : Fin n, k ≤ j.val → δ' j = false := by
        intro j hj
        by_cases hjj : j = j0
        · simp [δ', hjj]
        · have hgt : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun heq => hjj (Fin.ext heq)
            omega
          simp [δ', hjj, hδ j hgt]
      cases hval : δ j0
      · have heq : δ = δ' := funext fun j => by
          by_cases hjj : j = j0
          · subst hjj; simp [δ', hval]
          · simp [δ', hjj]
        rw [heq]; exact ih (Nat.le_of_lt hk) δ' hδ'
      · have hsplit : (⟨δ, Equiv.refl (Fin n)⟩ : HyperOct n) =
            hyperMul (signGen j0) ⟨δ', Equiv.refl (Fin n)⟩ := by
          apply hyperOct_ext
          · funext j
            simp only [hyperMul, signGen, Equiv.refl_symm, Equiv.refl_apply, δ']
            by_cases hjj : j = j0
            · subst hjj; simp [hval]
            · simp [hjj]
          · apply perm_ext; intro j; rfl
        have hxor : δ = fun j => xor ((signGen j0).sgn j) (δ' j) :=
          congrArg HyperOct.sgn hsplit
        rw [hsplit, U.act_mul, ih (Nat.le_of_lt hk) δ' hδ', hxor, signParity_xor, signParity_signGen,
            applySign_xor]
        cases signParity δ' I
        · simp only [applySign, Bool.false_eq_true, ↓reduceIte]
          rw [hu j0]; cases I j0 <;> rfl
        · simp only [applySign, ↓reduceIte]
          rw [wmod_act_neg, hu j0]; cases I j0 <;> rfl
  exact hprefix n (Nat.le_refl n) ε (fun j hj => False.elim (Nat.not_le_of_gt j.isLt hj))

end SignParity

/-! ### Section 5: Subset Sums & Idempotent Projections `e_I` -/

section Projections


def subsetSum {M : Type} (zero : M) (add : M → M → M) : ∀ {n : Nat}, ((Fin n → Bool) → M) → M
  | 0, f => f Fin.elim0
  | _ + 1, f =>
    add (subsetSum zero add (fun I => f (Fin.cases true I)))
        (subsetSum zero add (fun I => f (Fin.cases false I)))

lemma subsetSum_congr {M : Type} (zero : M) (add : M → M → M) {n : Nat}
    {f g : (Fin n → Bool) → M} (h : ∀ I, f I = g I) :
    subsetSum zero add f = subsetSum zero add g := by
  induction n with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [subsetSum]
    rw [ih (fun I => h (Fin.cases true I)), ih (fun I => h (Fin.cases false I))]

lemma subsetSum_zero {M : Type} (zero : M) (add : M → M → M)
    (h0 : add zero zero = zero) (n : Nat) :
    subsetSum zero add (fun _ : Fin n → Bool => zero) = zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [subsetSum, ih, h0]

lemma subsetSum_add {R : RingData} {n : Nat} (U : WMod R n) {m : Nat}
    (f g : (Fin m → Bool) → U.Carrier) :
    subsetSum U.zero U.add (fun I => U.add (f I) (g I)) =
      U.add (subsetSum U.zero U.add f) (subsetSum U.zero U.add g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [subsetSum, ih]
    let a := subsetSum U.zero U.add (fun I => f (Fin.cases true I))
    let b := subsetSum U.zero U.add (fun I => g (Fin.cases true I))
    let c := subsetSum U.zero U.add (fun I => f (Fin.cases false I))
    let d := subsetSum U.zero U.add (fun I => g (Fin.cases false I))
    calc U.add (U.add a b) (U.add c d)
        = U.add a (U.add b (U.add c d)) := U.add_assoc _ _ _
      _ = U.add a (U.add (U.add b c) d) := by rw [← U.add_assoc b c d]
      _ = U.add a (U.add (U.add c b) d) := by rw [U.add_comm b c]
      _ = U.add a (U.add c (U.add b d)) := by rw [U.add_assoc c b d]
      _ = U.add (U.add a c) (U.add b d) := (U.add_assoc _ _ _).symm

lemma subsetSum_map {M N : Type} (zM : M) (aM : M → M → M) (zN : N) (aN : N → N → N)
    (φ : M → N) (hadd : ∀ x y, φ (aM x y) = aN (φ x) (φ y))
    {m : Nat} (f : (Fin m → Bool) → M) :
    φ (subsetSum zM aM f) = subsetSum zN aN (fun I => φ (f I)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [subsetSum, hadd, ih]

lemma subsetSum_ite_eq {R : RingData} {n : Nat} (U : WMod R n) {m : Nat}
    (J : Fin m → Bool) (f : (Fin m → Bool) → U.Carrier) :
    subsetSum U.zero U.add (fun I => if I = J then f I else U.zero) = f J := by
  induction m with
  | zero =>
    simp only [subsetSum]
    have h : Fin.elim0 = J := funext fun i => Fin.elim0 i
    rw [if_pos h, h]
  | succ m ih =>
    simp only [subsetSum]
    let J' : Fin m → Bool := fun k => J k.succ
    have hsplit : ∀ b : Bool,
        (fun I : Fin m → Bool => if Fin.cases b I = J then f (Fin.cases b I) else U.zero) =
        if J ⟨0, Nat.zero_lt_succ m⟩ = b then
          (fun I => if I = J' then f (Fin.cases b I) else U.zero)
        else (fun _ => U.zero) := by
      intro b
      funext I
      by_cases hb : J ⟨0, Nat.zero_lt_succ m⟩ = b
      · rw [if_pos hb]
        by_cases hI : I = J'
        · have heq : Fin.cases b I = J := by
            funext k; cases k using Fin.cases with
            | zero => exact hb.symm
            | succ r => exact congrFun hI r
          rw [if_pos heq, if_pos hI]
        · have hne : Fin.cases b I ≠ J := fun heq => hI (funext fun r => congrFun heq r.succ)
          rw [if_neg hne, if_neg hI]
      · rw [if_neg hb]
        have hne : Fin.cases b I ≠ J := fun heq => hb (congrFun heq ⟨0, Nat.zero_lt_succ m⟩).symm
        rw [if_neg hne]
    cases hJ0 : J ⟨0, Nat.zero_lt_succ m⟩
    · rw [subsetSum_congr U.zero U.add (fun I => congrFun (hsplit true) I),
          subsetSum_congr U.zero U.add (fun I => congrFun (hsplit false) I)]
      simp only [hJ0, Bool.false_eq_true, ↓reduceIte, subsetSum_zero U.zero U.add (U.zero_add U.zero),
        U.zero_add]
      rw [ih J' (fun I => f (Fin.cases false I))]
      have hJeq : Fin.cases false J' = J := funext fun k => by
        cases k using Fin.cases with
        | zero => exact hJ0.symm
        | succ r => rfl
      rw [hJeq]
    · rw [subsetSum_congr U.zero U.add (fun I => congrFun (hsplit true) I),
          subsetSum_congr U.zero U.add (fun I => congrFun (hsplit false) I)]
      simp only [hJ0, Bool.true_eq_false, ↓reduceIte, subsetSum_zero U.zero U.add (U.zero_add U.zero),
        wmod_add_zero]
      rw [ih J' (fun I => f (Fin.cases true I))]
      have hJeq : Fin.cases true J' = J := funext fun k => by
        cases k using Fin.cases with
        | zero => exact hJ0.symm
        | succ r => rfl
      rw [hJeq]

/-- Single-coordinate idempotent projection `(1 ± s_j) / 2`. -/
def projStep {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (j : Fin n) (b : Bool) (u : U.Carrier) : U.Carrier :=
  U.smul half (U.add u (if b then U.act (signGen j) u else U.neg (U.act (signGen j) u)))

lemma projStep_add {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (j : Fin n) (b : Bool) (u v : U.Carrier) :
    projStep half U j b (U.add u v) = U.add (projStep half U j b u) (projStep half U j b v) := by
  simp only [projStep, ← U.smul_add, U.act_add]
  congr 1
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, wmod_neg_add]
    let x := U.neg (U.act (signGen j) u)
    let y := U.neg (U.act (signGen j) v)
    calc U.add (U.add u v) (U.add x y)
        = U.add u (U.add v (U.add x y)) := U.add_assoc _ _ _
      _ = U.add u (U.add (U.add v x) y) := by rw [← U.add_assoc v x y]
      _ = U.add u (U.add (U.add x v) y) := by rw [U.add_comm v x]
      _ = U.add u (U.add x (U.add v y)) := by rw [U.add_assoc x v y]
      _ = U.add (U.add u x) (U.add v y) := (U.add_assoc _ _ _).symm
  · simp only [↓reduceIte]
    let x := U.act (signGen j) u
    let y := U.act (signGen j) v
    calc U.add (U.add u v) (U.add x y)
        = U.add u (U.add v (U.add x y)) := U.add_assoc _ _ _
      _ = U.add u (U.add (U.add v x) y) := by rw [← U.add_assoc v x y]
      _ = U.add u (U.add (U.add x v) y) := by rw [U.add_comm v x]
      _ = U.add u (U.add x (U.add v y)) := by rw [U.add_assoc x v y]
      _ = U.add (U.add u x) (U.add v y) := (U.add_assoc _ _ _).symm

lemma projStep_smul {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (j : Fin n) (b : Bool) (r : R.Carrier) (u : U.Carrier) :
    projStep half U j b (U.smul r u) = U.smul r (projStep half U j b u) := by
  simp only [projStep, U.act_smul]
  calc U.smul half (U.add (U.smul r u) (if b then U.smul r (U.act (signGen j) u) else U.neg (U.smul r (U.act (signGen j) u))))
      = U.smul half (U.smul r (U.add u (if b then U.act (signGen j) u else U.neg (U.act (signGen j) u)))) := by
          congr 1; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, wmod_smul_neg, U.smul_add]
          · simp only [↓reduceIte, U.smul_add]
    _ = U.smul (R.mul half r) _ := (U.mul_smul half r _).symm
    _ = U.smul (R.mul r half) _ := by rw [R.mul_comm half r]
    _ = U.smul r (U.smul half _) := U.mul_smul r half _

lemma projStep_hom {R : RingData} {n : Nat} (half : R.Carrier) {U V : WMod R n}
    (f : WModHom U V) (j : Fin n) (b : Bool) (u : U.Carrier) :
    f.toFun (projStep half U j b u) = projStep half V j b (f.toFun u) := by
  simp only [projStep, f.map_smul, f.map_add]
  congr 2
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, wmod_hom_neg, f.map_act]
  · simp only [↓reduceIte, f.map_act]

lemma projStep_sum_bool {R : RingData} {n : Nat} (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) (j : Fin n) (u : U.Carrier) :
    U.add (projStep half U j true u) (projStep half U j false u) = u := by
  simp only [projStep, ↓reduceIte, Bool.false_eq_true]
  rw [← U.smul_add]
  have h1 : U.add (U.add u (U.act (signGen j) u)) (U.add u (U.neg (U.act (signGen j) u))) = U.add u u := by
    let s := U.act (signGen j) u
    calc U.add (U.add u s) (U.add u (U.neg s))
        = U.add u (U.add s (U.add u (U.neg s))) := U.add_assoc _ _ _
      _ = U.add u (U.add (U.add s u) (U.neg s)) := by rw [← U.add_assoc s u]
      _ = U.add u (U.add (U.add u s) (U.neg s)) := by rw [U.add_comm s u]
      _ = U.add u (U.add u (U.add s (U.neg s))) := by rw [U.add_assoc u s]
      _ = U.add u (U.add u U.zero) := by rw [wmod_add_right_neg]
      _ = U.add u u := by rw [wmod_add_zero]
  rw [h1, U.smul_add, ← U.add_smul, hhalf, U.one_smul]

lemma projStep_act_signGen_self {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (j : Fin n) (b : Bool) (u : U.Carrier) :
    U.act (signGen j) (projStep half U j b u) =
      if b then projStep half U j b u else U.neg (projStep half U j b u) := by
  simp only [projStep, U.act_smul, U.act_add]
  have hsq : U.act (signGen j) (U.act (signGen j) u) = u := by
    rw [← U.act_mul, signGen_mul_self, U.act_one]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, wmod_act_neg, hsq]
    rw [← wmod_smul_neg, wmod_neg_add, wmod_neg_neg, U.add_comm]
  · simp only [↓reduceIte, hsq, U.add_comm]

lemma projStep_comm_signGen {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (j k : Fin n) (b : Bool) (u : U.Carrier) :
    U.act (signGen k) (projStep half U j b u) = projStep half U j b (U.act (signGen k) u) := by
  simp only [projStep, U.act_smul, U.act_add]
  have hcomm : U.act (signGen k) (U.act (signGen j) u) = U.act (signGen j) (U.act (signGen k) u) := by
    rw [← U.act_mul, signGen_comm, U.act_mul]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, wmod_act_neg, hcomm]
  · simp only [↓reduceIte, hcomm]

lemma projStep_of_eig {R : RingData} {n : Nat} (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) (j : Fin n) (b c : Bool) (u : U.Carrier)
    (hu : U.act (signGen j) u = if c then u else U.neg u) :
    projStep half U j b u = if b = c then u else U.zero := by
  simp only [projStep, hu]
  cases b <;> cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, wmod_neg_neg, U.smul_add, ← U.add_smul, hhalf, U.one_smul]
  · simp only [Bool.false_eq_true, ↓reduceIte, wmod_add_right_neg, wmod_smul_zero]
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [wmod_add_right_neg, wmod_smul_zero]
  · simp only [↓reduceIte, U.smul_add, ← U.add_smul, hhalf, U.one_smul]

/-- Iterative prefix projection `∏_{r < k} (1 ± s_r) / 2`. -/
def projPrefix {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n) :
    (k : Nat) → k ≤ n → (Fin n → Bool) → U.Carrier → U.Carrier
  | 0, _, _, u => u
  | k + 1, hk, I, u =>
    projStep half U ⟨k, hk⟩ (I ⟨k, hk⟩) (projPrefix half U k (Nat.le_of_lt hk) I u)

/-- Full idempotent projection `e_I · u = ∏_{j=0}^{n-1} ((1 ± s_j)/2) · u`. -/
def projI {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (I : Fin n → Bool) (u : U.Carrier) : U.Carrier :=
  projPrefix half U n (Nat.le_refl n) I u

lemma projPrefix_add {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (k : Nat) (hk : k ≤ n) (I : Fin n → Bool) (u v : U.Carrier) :
    projPrefix half U k hk I (U.add u v) =
      U.add (projPrefix half U k hk I u) (projPrefix half U k hk I v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [projPrefix, ih (Nat.le_of_lt hk), projStep_add]

lemma projPrefix_smul {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (k : Nat) (hk : k ≤ n) (I : Fin n → Bool) (r : R.Carrier) (u : U.Carrier) :
    projPrefix half U k hk I (U.smul r u) = U.smul r (projPrefix half U k hk I u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [projPrefix, ih (Nat.le_of_lt hk), projStep_smul]

lemma projPrefix_hom {R : RingData} {n : Nat} (half : R.Carrier) {U V : WMod R n}
    (f : WModHom U V) (k : Nat) (hk : k ≤ n) (I : Fin n → Bool) (u : U.Carrier) :
    f.toFun (projPrefix half U k hk I u) = projPrefix half V k hk I (f.toFun u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [projPrefix, projStep_hom, ih (Nat.le_of_lt hk)]

lemma projPrefix_eig {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (k : Nat) (hk : k ≤ n) (I : Fin n → Bool) (u : U.Carrier) (j : Fin n) (hj : j.val < k) :
    U.act (signGen j) (projPrefix half U k hk I u) =
      if I j then projPrefix half U k hk I u else U.neg (projPrefix half U k hk I u) := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ k ih =>
    simp only [projPrefix]
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
      subst hjeq
      exact projStep_act_signGen_self half U ⟨k, hk⟩ (I ⟨k, hk⟩) _
    · have hlt : j.val < k := by omega
      rw [projStep_comm_signGen, ih (Nat.le_of_lt hk) hlt]
      cases I j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg : projStep half U ⟨k, hk⟩ (I ⟨k, hk⟩) (U.neg (projPrefix half U k (Nat.le_of_lt hk) I u)) =
            U.neg (projStep half U ⟨k, hk⟩ (I ⟨k, hk⟩) (projPrefix half U k (Nat.le_of_lt hk) I u)) := by
          apply wmod_neg_unique U
          rw [← projStep_add, wmod_add_right_neg]
          simp only [projStep, wmod_act_zero]
          cases I ⟨k, hk⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, wmod_neg_zero, U.zero_add, wmod_smul_zero]
        exact hneg
      · rfl

lemma projPrefix_of_eig {R : RingData} {n : Nat} (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) (k : Nat) (hk : k ≤ n) (I J : Fin n → Bool) (u : U.Carrier)
    (hu : ∀ j : Fin n, U.act (signGen j) u = if J j then u else U.neg u) :
    projPrefix half U k hk I u =
      if (∀ j : Fin n, j.val < k → I j = J j) then u else U.zero := by
  have hdec : ∀ m, Decidable (∀ j : Fin n, j.val < m → I j = J j) := fun m => by
    induction m with
    | zero => exact isTrue fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ m ihm =>
      by_cases hm : m < n
      · cases ihm with
        | isFalse hno => exact isFalse fun hall => hno fun j hj => hall j (Nat.lt_succ_of_lt hj)
        | isTrue hyes =>
          cases decEq (I ⟨m, hm⟩) (J ⟨m, hm⟩) with
          | isFalse hne => exact isFalse fun hall => hne (hall ⟨m, hm⟩ (Nat.lt_succ_self m))
          | isTrue heq =>
            exact isTrue fun j hj => by
              by_cases hjm : j.val = m
              · have : j = ⟨m, hm⟩ := Fin.ext hjm; subst this; exact heq
              · exact hyes j (by omega)
      · cases ihm with
        | isFalse hno => exact isFalse fun hall => hno fun j hj => hall j (Nat.lt_succ_of_lt hj)
        | isTrue hyes =>
          exact isTrue fun j hj => hyes j (by have := j.isLt; omega)
  let _ : ∀ m, Decidable (∀ j : Fin n, j.val < m → I j = J j) := hdec
  induction k with
  | zero =>
    simp only [projPrefix]
    rw [if_pos (fun _ h => False.elim (Nat.not_lt_zero _ h))]
  | succ k ih =>
    simp only [projPrefix, ih (Nat.le_of_lt hk)]
    cases hdec k with
    | isTrue hyes =>
      rw [if_pos hyes, projStep_of_eig half hhalf U ⟨k, hk⟩ (I ⟨k, hk⟩) (J ⟨k, hk⟩) u (hu ⟨k, hk⟩)]
      by_cases heq : I ⟨k, hk⟩ = J ⟨k, hk⟩
      · rw [if_pos heq, if_pos]
        intro j hj
        by_cases hjk : j.val = k
        · have : j = ⟨k, hk⟩ := Fin.ext hjk; subst this; exact heq
        · exact hyes j (by omega)
      · rw [if_neg heq, if_neg (fun hall => heq (hall ⟨k, hk⟩ (Nat.lt_succ_self k)))]
    | isFalse hno =>
      rw [if_neg hno, if_neg (fun hall => hno fun j hj => hall j (Nat.lt_succ_of_lt hj))]
      simp only [projStep, wmod_act_zero]
      cases I ⟨k, hk⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, wmod_neg_zero, U.zero_add, wmod_smul_zero]

lemma projI_add {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (I : Fin n → Bool) (u v : U.Carrier) :
    projI half U I (U.add u v) = U.add (projI half U I u) (projI half U I v) :=
  projPrefix_add half U n (Nat.le_refl n) I u v

lemma projI_smul {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (I : Fin n → Bool) (r : R.Carrier) (u : U.Carrier) :
    projI half U I (U.smul r u) = U.smul r (projI half U I u) :=
  projPrefix_smul half U n (Nat.le_refl n) I r u

lemma projI_hom {R : RingData} {n : Nat} (half : R.Carrier) {U V : WMod R n}
    (f : WModHom U V) (I : Fin n → Bool) (u : U.Carrier) :
    f.toFun (projI half U I u) = projI half V I (f.toFun u) :=
  projPrefix_hom half f n (Nat.le_refl n) I u

lemma projI_eig {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n)
    (I : Fin n → Bool) (u : U.Carrier) (j : Fin n) :
    U.act (signGen j) (projI half U I u) =
      if I j then projI half U I u else U.neg (projI half U I u) :=
  projPrefix_eig half U n (Nat.le_refl n) I u j j.isLt

lemma projI_of_eig {R : RingData} {n : Nat} (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) (I J : Fin n → Bool) (u : U.Carrier)
    (hu : ∀ j : Fin n, U.act (signGen j) u = if J j then u else U.neg u) :
    projI half U I u = if I = J then u else U.zero := by
  rw [projI, projPrefix_of_eig half hhalf U n (Nat.le_refl n) I J u hu]
  by_cases h : I = J
  · subst h; rw [if_pos rfl, if_pos (fun _ _ => rfl)]
  · rw [if_neg h, if_neg (fun hall => h (funext fun j => hall j j.isLt))]

def projList {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n) :
    ∀ {k : Nat}, (Fin k → Fin n) → (Fin k → Bool) → U.Carrier → U.Carrier
  | 0, _, _, x => x
  | _ + 1, e, I, x =>
    projList half U (fun r => e r.succ) (fun r => I r.succ)
      (projStep half U (e ⟨0, Nat.zero_lt_succ _⟩) (I ⟨0, Nat.zero_lt_succ _⟩) x)

lemma subsetSum_projList {R : RingData} {n : Nat} (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) : ∀ (m : Nat) (e : Fin m → Fin n) (w : U.Carrier),
    subsetSum U.zero U.add (fun I : Fin m → Bool => projList half U e I w) = w
  | 0, _, _ => rfl
  | m + 1, e, w => by
    simp only [subsetSum, projList]
    change U.add (subsetSum U.zero U.add (fun I : Fin m → Bool =>
        projList half U (fun r => e r.succ) I (projStep half U (e ⟨0, Nat.zero_lt_succ m⟩) true w)))
      (subsetSum U.zero U.add (fun I : Fin m → Bool =>
        projList half U (fun r => e r.succ) I (projStep half U (e ⟨0, Nat.zero_lt_succ m⟩) false w))) = w
    rw [subsetSum_projList half hhalf U m (fun r => e r.succ),
        subsetSum_projList half hhalf U m (fun r => e r.succ),
        projStep_sum_bool half hhalf U (e ⟨0, Nat.zero_lt_succ m⟩) w]

lemma projList_comm_signGen {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n) :
    ∀ {k : Nat} (e : Fin k → Fin n) (I : Fin k → Bool) (x : U.Carrier) (j : Fin n),
    U.act (signGen j) (projList half U e I x) = projList half U e I (U.act (signGen j) x)
  | 0, _, _, _, _ => rfl
  | _ + 1, e, I, x, j => by
    simp only [projList, projList_comm_signGen, projStep_comm_signGen]

lemma projList_neg {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n) :
    ∀ {k : Nat} (e : Fin k → Fin n) (I : Fin k → Bool) (x : U.Carrier),
    projList half U e I (U.neg x) = U.neg (projList half U e I x)
  | 0, _, _, _ => rfl
  | k + 1, e, I, x => by
    simp only [projList]
    have hs : projStep half U (e ⟨0, Nat.zero_lt_succ k⟩) (I ⟨0, Nat.zero_lt_succ k⟩) (U.neg x) =
        U.neg (projStep half U (e ⟨0, Nat.zero_lt_succ k⟩) (I ⟨0, Nat.zero_lt_succ k⟩) x) := by
      apply wmod_neg_unique U
      rw [← projStep_add, wmod_add_right_neg]
      simp only [projStep, wmod_act_zero]
      cases I ⟨0, Nat.zero_lt_succ k⟩ <;>
        simp only [↓reduceIte, Bool.false_eq_true, wmod_neg_zero, U.zero_add, wmod_smul_zero]
    rw [hs, projList_neg]

lemma projList_eig {R : RingData} {n : Nat} (half : R.Carrier) (U : WMod R n) :
    ∀ {m : Nat} (e : Fin m → Fin n) (I : Fin m → Bool) (w : U.Carrier) (r : Fin m),
    U.act (signGen (e r)) (projList half U e I w) =
      if I r then projList half U e I w else U.neg (projList half U e I w)
  | 0, _, _, _, r => Fin.elim0 r
  | m + 1, e, I, w, r => by
    simp only [projList]
    cases r using Fin.cases with
    | zero =>
      have h0 : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
      rw [h0, projList_comm_signGen, projStep_act_signGen_self]
      cases hI0 : I ⟨0, Nat.zero_lt_succ m⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, projList_neg]
      · simp only [↓reduceIte]
    | succ r0 =>
      exact projList_eig half U (fun a => e a.succ) (fun a => I a.succ) _ r0

/-- Partition of unity: `∑_{I : Fin n → Bool} e_I · u = u`. -/
lemma subsetSum_projI {R : RingData} {n : Nat} (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) (u : U.Carrier) :
    subsetSum U.zero U.add (fun I => projI half U I u) = u := by
  have hEq : ∀ I : Fin n → Bool, projI half U I u = projList half U id I u := by
    intro I
    calc projI half U I u
        = projI half U I (subsetSum U.zero U.add (fun J => projList half U id J u)) := by
            rw [subsetSum_projList half hhalf U n id u]
      _ = subsetSum U.zero U.add (fun J => projI half U I (projList half U id J u)) :=
            subsetSum_map U.zero U.add U.zero U.add (projI half U I) (projI_add half U I) _
      _ = subsetSum U.zero U.add (fun J => if I = J then projList half U id J u else U.zero) := by
            apply subsetSum_congr; intro J
            exact projI_of_eig half hhalf U I J (projList half U id J u)
              (fun j => projList_eig half U id J u j)
      _ = subsetSum U.zero U.add (fun J => if J = I then projList half U id J u else U.zero) := by
            apply subsetSum_congr; intro J
            by_cases h : J = I
            · subst h; rw [if_pos rfl]
            · have h' : I ≠ J := Ne.symm h; rw [if_neg h', if_neg h]
      _ = projList half U id I u := subsetSum_ite_eq U I (fun J => projList half U id J u)
  rw [subsetSum_congr U.zero U.add hEq, subsetSum_projList half hhalf U n id u]

lemma wmod_act_ite_bool {R : RingData} {n : Nat} (U : WMod R n) (g : HyperOct n)
    (b : Bool) (x : U.Carrier) :
    U.act g (if b then x else U.neg x) = if b then U.act g x else U.neg (U.act g x) := by
  cases b
  · exact wmod_act_neg U g x
  · rfl

/-- Equivariance of projections under `S_n`: `π · (e_I · u) = e_{π·I} · (π · u)`. -/
lemma projI_perm_equiv {R : RingData} {n : Nat} (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) (π : Equiv.Perm (Fin n)) (I : Fin n → Bool) (u : U.Carrier) :
    U.act (permEmbed π) (projI half U I u) = projI half U (permSubset π I) (U.act (permEmbed π) u) := by
  have heig : ∀ J : Fin n → Bool, ∀ j : Fin n,
      U.act (signGen j) (U.act (permEmbed π) (projI half U J u)) =
      if permSubset π J j then U.act (permEmbed π) (projI half U J u)
      else U.neg (U.act (permEmbed π) (projI half U J u)) := by
    intro J j
    have hconj : hyperMul (signGen j) (permEmbed π) = hyperMul (permEmbed π) (signGen (π.symm j)) := by
      have h := permEmbed_mul_signGen π (π.symm j)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    rw [← U.act_mul, hconj, U.act_mul, projI_eig]
    exact wmod_act_ite_bool U (permEmbed π) (J (π.symm j)) (projI half U J u)
  symm
  calc projI half U (permSubset π I) (U.act (permEmbed π) u)
      = projI half U (permSubset π I) (U.act (permEmbed π) (subsetSum U.zero U.add (fun J => projI half U J u))) := by
          rw [subsetSum_projI half hhalf U u]
    _ = projI half U (permSubset π I) (subsetSum U.zero U.add (fun J => U.act (permEmbed π) (projI half U J u))) := by
          rw [subsetSum_map U.zero U.add U.zero U.add (U.act (permEmbed π)) (U.act_add _)]
    _ = subsetSum U.zero U.add (fun J => projI half U (permSubset π I) (U.act (permEmbed π) (projI half U J u))) :=
          subsetSum_map U.zero U.add U.zero U.add (projI half U (permSubset π I)) (projI_add half U _) _
    _ = subsetSum U.zero U.add (fun J => if J = I then U.act (permEmbed π) (projI half U J u) else U.zero) := by
          apply subsetSum_congr; intro J
          rw [projI_of_eig half hhalf U (permSubset π I) (permSubset π J) _ (heig J)]
          by_cases hJI : J = I
          · subst hJI; rw [if_pos rfl, if_pos rfl]
          · have hne : permSubset π I ≠ permSubset π J := fun heq => hJI (funext fun k => by
              have h1 := congrFun heq (π k)
              simp only [permSubset, Equiv.symm_apply_apply] at h1
              exact h1.symm)
            rw [if_neg hne, if_neg hJI]
    _ = U.act (permEmbed π) (projI half U I u) :=
          subsetSum_ite_eq U I (fun J => U.act (permEmbed π) (projI half U J u))

end Projections

/-! ### Section 6: The Explicit Eigenspace Equivalence `Φ : Mod(R[W_n]) ≃ ∏ Mod(R[S_i × S_{n-i}]) : Ψ` -/

section MoritaEquiv


variable {R : RingData} {n : Nat}

/-- Forward functor on objects: `Φ(U)_i = e_{i, n-i} U` with restricted `S_i × S_{n-i}`-action. -/
def PhiObj (U : WMod R n) : YoungModFamily R n := fun i =>
  { Carrier := { u : U.Carrier // IsEigenspaceElem U i u }
    zero := ⟨U.zero, fun j => by
      rw [wmod_act_zero, wmod_neg_zero]; by_cases h : j.val < i.val <;> simp [h]⟩
    add := fun u v => ⟨U.add u.val v.val, fun j => by
      rw [U.act_add, u.property j, v.property j]
      by_cases h : j.val < i.val
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, wmod_neg_add]⟩
    neg := fun u => ⟨U.neg u.val, fun j => by
      rw [wmod_act_neg, u.property j]
      by_cases h : j.val < i.val <;> simp only [h, ↓reduceIte]⟩
    smul := fun r u => ⟨U.smul r u.val, fun j => by
      rw [U.act_smul, u.property j]
      by_cases h : j.val < i.val
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, wmod_smul_neg]⟩
    act := fun g u => ⟨U.act (youngEmbed g) u.val, fun j => by
      have hconj : hyperMul (signGen j) (youngEmbed g) =
          hyperMul (youngEmbed g) (signGen ((youngPerm g).symm j)) := by
        have h := permEmbed_mul_signGen (youngPerm g) ((youngPerm g).symm j)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      rw [← U.act_mul, hconj, U.act_mul, u.property ((youngPerm g).symm j)]
      have hlt : ((youngPerm g).symm j).val < i.val ↔ j.val < i.val := by
        have h := youngPerm_lt_iff g ((youngPerm g).symm j)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      by_cases hj : j.val < i.val
      · rw [if_pos (hlt.mpr hj), if_pos hj]
      · rw [if_neg (fun h => hj (hlt.mp h)), if_neg hj, wmod_act_neg]⟩
    add_assoc := fun u v w => Subtype.ext (U.add_assoc u.val v.val w.val)
    add_comm := fun u v => Subtype.ext (U.add_comm u.val v.val)
    zero_add := fun u => Subtype.ext (U.zero_add u.val)
    add_left_neg := fun u => Subtype.ext (U.add_left_neg u.val)
    smul_add := fun r u v => Subtype.ext (U.smul_add r u.val v.val)
    add_smul := fun r s u => Subtype.ext (U.add_smul r s u.val)
    mul_smul := fun r s u => Subtype.ext (U.mul_smul r s u.val)
    one_smul := fun u => Subtype.ext (U.one_smul u.val)
    act_one := fun u => Subtype.ext (by dsimp only; rw [youngEmbed_one, U.act_one])
    act_mul := fun g h u => Subtype.ext (by dsimp only; rw [youngEmbed_mul, U.act_mul])
    act_add := fun g u v => Subtype.ext (U.act_add (youngEmbed g) u.val v.val)
    act_smul := fun g r u => Subtype.ext (U.act_smul (youngEmbed g) r u.val) }

/-- Forward functor on morphisms. -/
def PhiMap {U V : WMod R n} (f : WModHom U V) : YoungModFamilyHom (PhiObj U) (PhiObj V) :=
  fun i =>
    { toFun := fun u => ⟨f.toFun u.val, fun j => by
        rw [← f.map_act, u.property j]
        by_cases h : j.val < i.val
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte, wmod_hom_neg]⟩
      map_add := fun u v => Subtype.ext (f.map_add u.val v.val)
      map_smul := fun r u => Subtype.ext (f.map_smul r u.val)
      map_act := fun g u => Subtype.ext (f.map_act (youngEmbed g) u.val) }

lemma phi_is_eigenspace_functor : IsEigenspaceFunctor (@PhiObj R n) (@PhiMap R n) :=
  ⟨fun _ _ u => u.val,
   fun _ _ u => u.property,
   fun _ _ _ _ h => Subtype.ext h,
   fun _ _ x hx => ⟨⟨x, hx⟩, rfl⟩,
   fun _ _ _ _ => rfl,
   fun _ _ _ _ => rfl,
   fun _ _ _ _ => rfl,
   fun _ _ _ _ _ => rfl⟩

/-- Transport along an index equality `i1 = i2` in a family `V : YoungModFamily R n`. -/
def castFamElem {V : YoungModFamily R n} {i1 i2 : Fin (n + 1)} (h : i1 = i2)
    (v : (V i1).Carrier) : (V i2).Carrier := h ▸ v

lemma castFamElem_rfl {V : YoungModFamily R n} {i : Fin (n + 1)} (v : (V i).Carrier) :
    castFamElem (V := V) rfl v = v := rfl

lemma castFamElem_trans {V : YoungModFamily R n} {i1 i2 i3 : Fin (n + 1)}
    (h1 : i1 = i2) (h2 : i2 = i3) (v : (V i1).Carrier) :
    castFamElem h2 (castFamElem h1 v) = castFamElem (h1.trans h2) v := by
  subst h1; subst h2; rfl

lemma castFamElem_add {V : YoungModFamily R n} {i1 i2 : Fin (n + 1)} (h : i1 = i2)
    (u v : (V i1).Carrier) :
    castFamElem h ((V i1).add u v) = (V i2).add (castFamElem h u) (castFamElem h v) := by
  subst h; rfl

lemma castFamElem_smul {V : YoungModFamily R n} {i1 i2 : Fin (n + 1)} (h : i1 = i2)
    (r : R.Carrier) (u : (V i1).Carrier) :
    castFamElem h ((V i1).smul r u) = (V i2).smul r (castFamElem h u) := by
  subst h; rfl

lemma castFamElem_applySignY {V : YoungModFamily R n} {i1 i2 : Fin (n + 1)} (h : i1 = i2)
    (b : Bool) (u : (V i1).Carrier) :
    castFamElem h (applySignY (V i1) b u) = applySignY (V i2) b (castFamElem h u) := by
  subst h; rfl

lemma castFamElem_act {V : YoungModFamily R n} {i1 i2 : Fin (n + 1)} (h : i1 = i2)
    (g : YoungGroup n i1) (u : (V i1).Carrier) :
    castFamElem h ((V i1).act g u) = (V i2).act (castYoungGroup h g) (castFamElem h u) := by
  subst h; rfl

lemma castFamElem_hom {V W : YoungModFamily R n} (f : YoungModFamilyHom V W)
    {i1 i2 : Fin (n + 1)} (h : i1 = i2) (u : (V i1).Carrier) :
    (f i2).toFun (castFamElem h u) = castFamElem h ((f i1).toFun u) := by
  subst h; rfl

/-- Backward functor on objects: `Ψ(V) = ⊕_{I : Fin n → Bool} V_{|I|}` with induced `W_n`-action. -/
def PsiObj (V : YoungModFamily R n) : WMod R n where
  Carrier := (I : Fin n → Bool) → (V (popcount I)).Carrier
  zero := fun I => (V (popcount I)).zero
  add u v := fun I => (V (popcount I)).add (u I) (v I)
  neg u := fun I => (V (popcount I)).neg (u I)
  smul r u := fun I => (V (popcount I)).smul r (u I)
  act g u := fun I =>
    let J := permSubset g.perm.symm I
    have hpc : popcount J = popcount I := popcount_permSubset g.perm.symm I
    applySignY (V (popcount I)) (signParity g.sgn I)
      (castFamElem hpc ((V (popcount J)).act (tau g.perm J) (u J)))
  add_assoc u v w := funext fun I => (V (popcount I)).add_assoc _ _ _
  add_comm u v := funext fun I => (V (popcount I)).add_comm _ _
  zero_add u := funext fun I => (V (popcount I)).zero_add _
  add_left_neg u := funext fun I => (V (popcount I)).add_left_neg _
  smul_add r u v := funext fun I => (V (popcount I)).smul_add _ _ _
  add_smul r s u := funext fun I => (V (popcount I)).add_smul _ _ _
  mul_smul r s u := funext fun I => (V (popcount I)).mul_smul _ _ _
  one_smul u := funext fun I => (V (popcount I)).one_smul _
  act_one u := by
    funext I
    dsimp only [hyperOne]
    change applySignY (V (popcount I)) (signParity (fun _ => false) I)
      ((V (popcount I)).act (tau (Equiv.refl (Fin n)) I) (u I)) = u I
    rw [signParity_false, tau_one, (V (popcount I)).act_one]
    rfl
  act_mul g h u := by
    funext I
    dsimp only [hyperMul]
    let I1 := permSubset g.perm.symm I
    let I2 := permSubset h.perm.symm I1
    have hI2 : permSubset (h.perm.trans g.perm).symm I = I2 := by
      funext k; simp only [I2, I1, permSubset, Equiv.symm_symm, Equiv.trans_apply]
    have hI1eq : permSubset h.perm I2 = I1 := by
      funext k; simp only [I2, permSubset, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hsgn : signParity (fun k => xor (g.sgn k) (h.sgn (g.perm.symm k))) I =
        xor (signParity g.sgn I) (signParity h.sgn I1) := by
      rw [signParity_xor]
      have hsp := signParity_perm g.perm h.sgn I1
      have hI1eq' : permSubset g.perm I1 = I := by
        funext k; simp only [I1, permSubset, Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [hI1eq'] at hsp
      rw [hsp]
    rw [hsgn, applySignY_xor]
    congr 1
    rw [castFamElem_act (popcount_permSubset g.perm.symm I),
        castFamElem_applySignY (popcount_permSubset g.perm.symm I),
        ← applySignY_act,
        ← castFamElem_act (popcount_permSubset g.perm.symm I)]
    congr 1
    -- Reduce both sides to `castFamElem _ ((V (popcount I2)).act _ (u I2))`
    have hpc1 : popcount I2 = popcount I :=
      (popcount_permSubset h.perm.symm I1).trans (popcount_permSubset g.perm.symm I)
    have hstep : ∀ (J : Fin n → Bool) (hJ : J = I2) (hpc : popcount J = popcount I),
        castFamElem hpc ((V (popcount J)).act (tau (h.perm.trans g.perm) J) (u J)) =
        castFamElem hpc1 ((V (popcount I2)).act (tau (h.perm.trans g.perm) I2) (u I2)) := by
      intro J hJ hpc; subst hJ; rfl
    rw [hstep (permSubset (h.perm.trans g.perm).symm I) hI2 (popcount_permSubset (h.perm.trans g.perm).symm I)]
    rw [tau_mul g.perm h.perm I2, (V (popcount I2)).act_mul]
    rw [← castFamElem_trans (popcount_permSubset h.perm.symm I1) (popcount_permSubset g.perm.symm I)]
    rw [castFamElem_act (popcount_permSubset h.perm.symm I1)]
    congr 2
    apply youngPerm_inj
    rw [youngPerm_cast, youngPerm_cast, youngPerm_tau, youngPerm_tau, hI1eq]
  act_add g u v := by
    funext I; dsimp only
    rw [(V _).act_add, castFamElem_add, applySignY_add]
  act_smul g r u := by
    funext I; dsimp only
    rw [(V _).act_smul, castFamElem_smul, applySignY_smul]

/-- Backward functor on morphisms. -/
def PsiMap {V W : YoungModFamily R n} (f : YoungModFamilyHom V W) :
    WModHom (PsiObj V) (PsiObj W) where
  toFun u := fun I => (f (popcount I)).toFun (u I)
  map_add u v := funext fun I => (f (popcount I)).map_add (u I) (v I)
  map_smul r u := funext fun I => (f (popcount I)).map_smul r (u I)
  map_act g u := by
    funext I; dsimp only [PsiObj]
    rw [applySignY_hom, castFamElem_hom, (f _).map_act]

lemma castFamElem_phi_val (U : WMod R n) {i1 i2 : Fin (n + 1)} (h : i1 = i2)
    (v : (PhiObj U i1).Carrier) :
    (castFamElem (V := PhiObj U) h v).val = v.val := by
  subst h; rfl

lemma applySignY_phi_val (U : WMod R n) {i : Fin (n + 1)} (b : Bool)
    (v : (PhiObj U i).Carrier) :
    (applySignY (PhiObj U i) b v).val = applySign U b v.val := by
  cases b <;> rfl

lemma applySign_act (U : WMod R n) (g : HyperOct n) (b : Bool) (u : U.Carrier) :
    applySign U b (U.act g u) = U.act g (applySign U b u) := by
  cases b
  · rfl
  · exact (wmod_act_neg U g u).symm

lemma sigma_act_eig (U : WMod R n) (I : Fin n → Bool)
    (v : (PhiObj U (popcount I)).Carrier) (j : Fin n) :
    U.act (signGen j) (U.act (permEmbed (sigma I)) v.val) =
      if I j then U.act (permEmbed (sigma I)) v.val else U.neg (U.act (permEmbed (sigma I)) v.val) := by
  have hconj : hyperMul (signGen j) (permEmbed (sigma I)) =
      hyperMul (permEmbed (sigma I)) (signGen ((sigma I).symm j)) := by
    have h := permEmbed_mul_signGen (sigma I) ((sigma I).symm j)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  rw [← U.act_mul, hconj, U.act_mul, v.property ((sigma I).symm j)]
  have hiff := sigma_symm_lt_iff I j
  cases hIj : I j
  · have hlt : ¬ ((sigma I).symm j).val < (popcount I).val := fun h => by
      have := hiff.mp h; rw [hIj] at this; exact Bool.noConfusion this
    rw [if_neg hlt, wmod_act_neg]; rfl
  · have hlt : ((sigma I).symm j).val < (popcount I).val := hiff.mpr hIj
    rw [if_pos hlt]; rfl

lemma hyper_decomp_sgn (g : HyperOct n) :
    g = hyperMul ⟨g.sgn, Equiv.refl (Fin n)⟩ (permEmbed g.perm) := by
  apply hyperOct_ext
  · funext k; simp only [hyperMul, permEmbed, Equiv.refl_symm, Equiv.refl_apply, Bool.xor_false]
  · apply perm_ext; intro k; rfl

lemma hyper_act_sigma_eq (U : WMod R n) (g : HyperOct n) (K : Fin n → Bool)
    (u : (PsiObj (PhiObj U)).Carrier) :
    U.act g (U.act (permEmbed (sigma (permSubset g.perm.symm K))) (u (permSubset g.perm.symm K)).val) =
      U.act (permEmbed (sigma K)) (((PsiObj (PhiObj U)).act g u) K).val := by
  let J := permSubset g.perm.symm K
  have hK : permSubset g.perm J = K := by
    funext k; simp only [J, permSubset, Equiv.symm_apply_apply]
  have hpc : popcount J = popcount K := popcount_permSubset g.perm.symm K
  have hperm : (sigma J).trans g.perm = (youngPerm (tau g.perm J)).trans (sigma K) := by
    have h := perm_sigma_eq_sigma_tau g.perm J
    rw [hK] at h
    exact h
  let w : (PhiObj U (popcount J)).Carrier := (PhiObj U (popcount J)).act (tau g.perm J) (u J)
  have hstep1 : U.act (permEmbed g.perm) (U.act (permEmbed (sigma J)) (u J).val) =
      U.act (permEmbed (sigma K)) (castFamElem (V := PhiObj U) hpc w).val := by
    rw [← U.act_mul, permEmbed_mul, hperm, ← permEmbed_mul, U.act_mul, castFamElem_phi_val]
    rfl
  calc U.act g (U.act (permEmbed (sigma J)) (u J).val)
      = U.act (hyperMul ⟨g.sgn, Equiv.refl (Fin n)⟩ (permEmbed g.perm))
          (U.act (permEmbed (sigma J)) (u J).val) := by
            rw [← hyper_decomp_sgn g]
    _ = U.act ⟨g.sgn, Equiv.refl (Fin n)⟩
          (U.act (permEmbed g.perm) (U.act (permEmbed (sigma J)) (u J).val)) :=
            U.act_mul _ _ _
    _ = U.act ⟨g.sgn, Equiv.refl (Fin n)⟩
          (U.act (permEmbed (sigma K)) (castFamElem (V := PhiObj U) hpc w).val) := by
            rw [hstep1]
    _ = applySign U (signParity g.sgn K)
          (U.act (permEmbed (sigma K)) (castFamElem (V := PhiObj U) hpc w).val) :=
            act_pureSign_of_eig U K _ (sigma_act_eig U K (castFamElem (V := PhiObj U) hpc w)) g.sgn
    _ = U.act (permEmbed (sigma K))
          (applySign U (signParity g.sgn K) (castFamElem (V := PhiObj U) hpc w).val) :=
            applySign_act U (permEmbed (sigma K)) (signParity g.sgn K) _
    _ = U.act (permEmbed (sigma K)) (((PsiObj (PhiObj U)).act g u) K).val := by
            rw [← applySignY_phi_val]; rfl

lemma hyper_act_sigma_eig (U : WMod R n) (g : HyperOct n) (I : Fin n → Bool)
    (v : (PhiObj U (popcount I)).Carrier) (j : Fin n) :
    U.act (signGen j) (U.act g (U.act (permEmbed (sigma I)) v.val)) =
      if permSubset g.perm I j then U.act g (U.act (permEmbed (sigma I)) v.val)
      else U.neg (U.act g (U.act (permEmbed (sigma I)) v.val)) := by
  have h1 : U.act (signGen j) (U.act (permEmbed g.perm) (U.act (permEmbed (sigma I)) v.val)) =
      if permSubset g.perm I j then U.act (permEmbed g.perm) (U.act (permEmbed (sigma I)) v.val)
      else U.neg (U.act (permEmbed g.perm) (U.act (permEmbed (sigma I)) v.val)) := by
    have hconj : hyperMul (signGen j) (permEmbed g.perm) =
        hyperMul (permEmbed g.perm) (signGen (g.perm.symm j)) := by
      have h := permEmbed_mul_signGen g.perm (g.perm.symm j)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    rw [← U.act_mul, hconj, U.act_mul, sigma_act_eig U I v (g.perm.symm j)]
    exact wmod_act_ite_bool U (permEmbed g.perm) (I (g.perm.symm j)) (U.act (permEmbed (sigma I)) v.val)
  have hdecomp : U.act g (U.act (permEmbed (sigma I)) v.val) =
      applySign U (signParity g.sgn (permSubset g.perm I))
        (U.act (permEmbed g.perm) (U.act (permEmbed (sigma I)) v.val)) := by
    have hmul : U.act g (U.act (permEmbed (sigma I)) v.val) =
        U.act ⟨g.sgn, Equiv.refl (Fin n)⟩ (U.act (permEmbed g.perm) (U.act (permEmbed (sigma I)) v.val)) := by
      calc U.act g (U.act (permEmbed (sigma I)) v.val)
          = U.act (hyperMul ⟨g.sgn, Equiv.refl (Fin n)⟩ (permEmbed g.perm)) (U.act (permEmbed (sigma I)) v.val) := by
              rw [← hyper_decomp_sgn g]
        _ = U.act ⟨g.sgn, Equiv.refl (Fin n)⟩ (U.act (permEmbed g.perm) (U.act (permEmbed (sigma I)) v.val)) :=
              U.act_mul _ _ _
    rw [hmul]
    exact act_pureSign_of_eig U (permSubset g.perm I) _ (fun k => by
      have hconj : hyperMul (signGen k) (permEmbed g.perm) =
          hyperMul (permEmbed g.perm) (signGen (g.perm.symm k)) := by
        have h := permEmbed_mul_signGen g.perm (g.perm.symm k)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      rw [← U.act_mul, hconj, U.act_mul, sigma_act_eig U I v (g.perm.symm k)]
      exact wmod_act_ite_bool U (permEmbed g.perm) (I (g.perm.symm k)) (U.act (permEmbed (sigma I)) v.val)) g.sgn
  rw [hdecomp, ← applySign_act, h1]
  cases permSubset g.perm I j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases signParity g.sgn (permSubset g.perm I) <;> rfl
  · rfl

/-- Unit isomorphism `η_U : Ψ(Φ(U)) → U`, sending `v ↦ ∑_I σ_I · v_I`. -/
def etaTo (half : R.Carrier) (hhalf : R.add half half = R.one) (U : WMod R n) :
    WModHom (PsiObj (PhiObj U)) U where
  toFun v := subsetSum U.zero U.add (fun I => U.act (permEmbed (sigma I)) (v I).val)
  map_add u v := by
    dsimp only [PsiObj, PhiObj]
    rw [← subsetSum_add U]
    apply subsetSum_congr; intro I
    exact U.act_add _ _ _
  map_smul r u := by
    dsimp only [PsiObj, PhiObj]
    rw [subsetSum_map U.zero U.add U.zero U.add (U.smul r) (U.smul_add r)]
    apply subsetSum_congr; intro I
    exact U.act_smul _ _ _
  map_act g u := by
    let lhs := U.act g (subsetSum U.zero U.add (fun I => U.act (permEmbed (sigma I)) (u I).val))
    let rhs := subsetSum U.zero U.add (fun I => U.act (permEmbed (sigma I)) (((PsiObj (PhiObj U)).act g u) I).val)
    change rhs = lhs
    rw [← subsetSum_projI half hhalf U lhs, ← subsetSum_projI half hhalf U rhs]
    apply subsetSum_congr; intro K
    have hlhs : projI half U K lhs =
        U.act g (U.act (permEmbed (sigma (permSubset g.perm.symm K))) (u (permSubset g.perm.symm K)).val) := by
      dsimp only [lhs]
      rw [subsetSum_map U.zero U.add U.zero U.add (U.act g) (U.act_add g)]
      rw [subsetSum_map U.zero U.add U.zero U.add (projI half U K) (projI_add half U K)]
      have hcongr : ∀ I : Fin n → Bool,
          projI half U K (U.act g (U.act (permEmbed (sigma I)) (u I).val)) =
          if I = permSubset g.perm.symm K then U.act g (U.act (permEmbed (sigma I)) (u I).val) else U.zero := by
        intro I
        rw [projI_of_eig half hhalf U K (permSubset g.perm I) _ (hyper_act_sigma_eig U g I (u I))]
        by_cases hI : I = permSubset g.perm.symm K
        · subst hI
          have hK : K = permSubset g.perm (permSubset g.perm.symm K) := by
            funext k; simp only [permSubset, Equiv.symm_apply_apply]
          rw [if_pos hK, if_pos rfl]
        · have hne : K ≠ permSubset g.perm I := fun hK => hI (funext fun k => by
            have hk := congrFun hK (g.perm k)
            simp only [permSubset, Equiv.symm_apply_apply] at hk ⊢
            exact hk.symm)
          rw [if_neg hne, if_neg hI]
      rw [subsetSum_congr U.zero U.add hcongr]
      exact subsetSum_ite_eq U (permSubset g.perm.symm K) (fun I => U.act g (U.act (permEmbed (sigma I)) (u I).val))
    have hrhs : projI half U K rhs =
        U.act (permEmbed (sigma K)) (((PsiObj (PhiObj U)).act g u) K).val := by
      dsimp only [rhs]
      rw [subsetSum_map U.zero U.add U.zero U.add (projI half U K) (projI_add half U K)]
      have hcongr : ∀ I : Fin n → Bool,
          projI half U K (U.act (permEmbed (sigma I)) (((PsiObj (PhiObj U)).act g u) I).val) =
          if I = K then U.act (permEmbed (sigma I)) (((PsiObj (PhiObj U)).act g u) I).val else U.zero := by
        intro I
        rw [projI_of_eig half hhalf U K I _ (sigma_act_eig U I (((PsiObj (PhiObj U)).act g u) I))]
        by_cases hI : I = K
        · subst hI; rw [if_pos rfl]
        · rw [if_neg (Ne.symm hI), if_neg hI]
      rw [subsetSum_congr U.zero U.add hcongr]
      exact subsetSum_ite_eq U K (fun I => U.act (permEmbed (sigma I)) (((PsiObj (PhiObj U)).act g u) I).val)
    rw [hlhs, hrhs]
    exact (hyper_act_sigma_eq U g K u).symm

/-- Underlying function of `η_U⁻¹ : U → Ψ(Φ(U))`, sending `u ↦ (σ_I⁻¹ · e_I · u)_I`. -/
def etaInvFun (half : R.Carrier) (U : WMod R n) (u : U.Carrier) :
    (PsiObj (PhiObj U)).Carrier :=
  fun I =>
    ⟨U.act (permEmbed (sigma I).symm) (projI half U I u), fun j => by
      have hconj : hyperMul (signGen j) (permEmbed (sigma I).symm) =
          hyperMul (permEmbed (sigma I).symm) (signGen (sigma I j)) := by
        have h := permEmbed_mul_signGen (sigma I).symm (sigma I j)
        rw [Equiv.symm_apply_apply] at h
        exact h.symm
      rw [← U.act_mul, hconj, U.act_mul, projI_eig]
      have hiff := sigma_true_iff I j
      by_cases hj : j.val < (popcount I).val
      · have hT : I (sigma I j) = true := hiff.mpr hj
        rw [if_pos hj, hT]; rfl
      · have hF : I (sigma I j) = false := by
          cases hval : I (sigma I j)
          · rfl
          · exact False.elim (hj (hiff.mp hval))
        rw [if_neg hj]
        simp only [hF, Bool.false_eq_true, ↓reduceIte, wmod_act_neg]⟩

lemma etaTo_etaInvFun (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) (u : U.Carrier) :
    (etaTo half hhalf U).toFun (etaInvFun half U u) = u := by
  dsimp only [etaTo, etaInvFun]
  have hcongr : ∀ I : Fin n → Bool,
      U.act (permEmbed (sigma I)) (U.act (permEmbed (sigma I).symm) (projI half U I u)) =
      projI half U I u := by
    intro I
    rw [← U.act_mul, permEmbed_mul, Equiv.symm_trans_self, permEmbed_one, U.act_one]
  rw [subsetSum_congr U.zero U.add hcongr, subsetSum_projI half hhalf U u]

lemma etaInvFun_etaTo (half : R.Carrier) (hhalf : R.add half half = R.one)
    (U : WMod R n) (v : (PsiObj (PhiObj U)).Carrier) :
    etaInvFun half U ((etaTo half hhalf U).toFun v) = v := by
  funext I
  apply Subtype.ext
  dsimp only [etaInvFun, etaTo]
  rw [subsetSum_map U.zero U.add U.zero U.add (projI half U I) (projI_add half U I)]
  have hcongr : ∀ J : Fin n → Bool,
      projI half U I (U.act (permEmbed (sigma J)) (v J).val) =
      if J = I then U.act (permEmbed (sigma J)) (v J).val else U.zero := by
    intro J
    rw [projI_of_eig half hhalf U I J _ (sigma_act_eig U J (v J))]
    by_cases hJ : J = I
    · subst hJ; rw [if_pos rfl]
    · rw [if_neg (Ne.symm hJ), if_neg hJ]
  rw [subsetSum_congr U.zero U.add hcongr,
      subsetSum_ite_eq U I (fun J => U.act (permEmbed (sigma J)) (v J).val),
      ← U.act_mul, permEmbed_mul, Equiv.self_trans_symm, permEmbed_one, U.act_one]

/-- Inverse unit isomorphism `η_U⁻¹ : U → Ψ(Φ(U))`. -/
def etaInv (half : R.Carrier) (hhalf : R.add half half = R.one) (U : WMod R n) :
    WModHom U (PsiObj (PhiObj U)) where
  toFun := etaInvFun half U
  map_add u v := by
    funext I; apply Subtype.ext
    dsimp only [etaInvFun, PsiObj, PhiObj]
    rw [projI_add, U.act_add]
  map_smul r u := by
    funext I; apply Subtype.ext
    dsimp only [etaInvFun, PsiObj, PhiObj]
    rw [projI_smul, U.act_smul]
  map_act g u := by
    have hinj : ∀ a b : (PsiObj (PhiObj U)).Carrier,
        (etaTo half hhalf U).toFun a = (etaTo half hhalf U).toFun b → a = b := fun a b hab => by
      have h := congrArg (etaInvFun half U) hab
      rw [etaInvFun_etaTo half hhalf U a, etaInvFun_etaTo half hhalf U b] at h
      exact h
    apply hinj
    rw [etaTo_etaInvFun half hhalf U, (etaTo half hhalf U).map_act, etaTo_etaInvFun half hhalf U]

lemma eta_natural (half : R.Carrier) (hhalf : R.add half half = R.one)
    {U V : WMod R n} (f : WModHom U V) :
    wModHomComp f (etaTo half hhalf U) = wModHomComp (etaTo half hhalf V) (PsiMap (PhiMap f)) := by
  apply wModHom_ext; intro v
  dsimp only [wModHomComp, etaTo, PsiMap, PhiMap]
  rw [subsetSum_map U.zero U.add V.zero V.add f.toFun f.map_add]
  apply subsetSum_congr; intro I
  exact f.map_act (permEmbed (sigma I)) (v I).val

lemma exists_ne_of_ne_fun : ∀ {m : Nat} {I J : Fin m → Bool}, I ≠ J → ∃ j : Fin m, I j ≠ J j
  | 0, I, J, h => False.elim (h (funext fun j => Fin.elim0 j))
  | m + 1, I, J, h =>
    match decEq (I ⟨0, Nat.zero_lt_succ m⟩) (J ⟨0, Nat.zero_lt_succ m⟩) with
    | isFalse h0 => ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩
    | isTrue h0 =>
      have htl : (fun r : Fin m => I r.succ) ≠ (fun r : Fin m => J r.succ) := fun heq =>
        h (funext fun k => by
          cases k using Fin.cases with
          | zero => exact h0
          | succ r => exact congrFun heq r)
      match exists_ne_of_ne_fun htl with
      | ⟨r, hr⟩ => ⟨r.succ, hr⟩

lemma permSubset_youngPerm_symm_canon {i : Fin (n + 1)} (g : YoungGroup n i) :
    permSubset (youngPerm g).symm (canonSubset n i) = canonSubset n i := by
  funext k
  have h := congrFun (permSubset_youngPerm_canon g) ((youngPerm g) k)
  simp only [permSubset, Equiv.symm_apply_apply, Equiv.symm_symm] at h ⊢
  exact h.symm

lemma permSubset_youngPerm_symm_eq_canon_iff {i : Fin (n + 1)} (g : YoungGroup n i) (I : Fin n → Bool) :
    permSubset (youngPerm g).symm I = canonSubset n i ↔ I = canonSubset n i := by
  constructor
  · intro h
    calc I = permSubset (youngPerm g) (permSubset (youngPerm g).symm I) := by
          funext k; simp only [permSubset, Equiv.symm_symm, Equiv.apply_symm_apply]
      _ = permSubset (youngPerm g) (canonSubset n i) := by rw [h]
      _ = canonSubset n i := permSubset_youngPerm_canon g
  · intro h; rw [h]; exact permSubset_youngPerm_symm_canon g

/-- Counit isomorphism `ε_V : V → Φ(Ψ(V))`, embedding `V_i` into the `canonSubset n i` summand. -/
def epsTo (V : YoungModFamily R n) : YoungModFamilyHom V (PhiObj (PsiObj V)) :=
  fun i =>
    { toFun := fun v =>
        ⟨fun I =>
          match decEq I (canonSubset n i) with
          | isTrue h => castFamElem (h.symm ▸ (popcount_canonSubset n i).symm) v
          | isFalse _ => (V (popcount I)).zero,
         fun j => by
           funext I
           dsimp only [PsiObj]
           have hJ : permSubset (signGen j).perm.symm I = I := rfl
           have htau : tau (signGen j).perm I = youngOne n (popcount I) := tau_one I
           rw [signParity_signGen]
           have hact : ∀ (J : Fin n → Bool) (hJ' : J = I) (hpc : popcount J = popcount I),
               castFamElem hpc
                 ((V (popcount J)).act (tau (signGen j).perm J)
                   (match decEq J (canonSubset n i) with
                    | isTrue h => castFamElem (h.symm ▸ (popcount_canonSubset n i).symm) v
                    | isFalse _ => (V (popcount J)).zero)) =
               (match decEq I (canonSubset n i) with
                | isTrue h => castFamElem (h.symm ▸ (popcount_canonSubset n i).symm) v
                | isFalse _ => (V (popcount I)).zero) := by
             intro J hJ' hpc; subst hJ'
             rw [castFamElem_rfl, htau, (V (popcount J)).act_one]
           rw [hact (permSubset (signGen j).perm.symm I) rfl (popcount_permSubset (signGen j).perm.symm I)]
           by_cases hj : j.val < i.val
           · rw [if_pos hj]
             cases hdec : decEq I (canonSubset n i) with
             | isTrue h =>
               subst h
               have hT : canonSubset n i j = true := by simp [canonSubset, hj]
               simp only [hT]; rfl
             | isFalse _ =>
               cases I j
               · exact ymod_neg_zero (V (popcount I))
               · rfl
           · rw [if_neg hj]
             cases hdec : decEq I (canonSubset n i) with
             | isTrue h =>
               subst h
               have hF : canonSubset n i j = false := by simp [canonSubset, hj]
               simp only [hF]; rfl
             | isFalse _ =>
               cases I j
               · rfl
               · exact (ymod_neg_zero (V (popcount I))).symm⟩
      map_add := fun u v => by
        apply Subtype.ext; funext I
        dsimp only [PhiObj, PsiObj]
        cases decEq I (canonSubset n i) with
        | isTrue h => exact castFamElem_add _ u v
        | isFalse _ => exact ((V (popcount I)).zero_add (V (popcount I)).zero).symm
      map_smul := fun r u => by
        apply Subtype.ext; funext I
        dsimp only [PhiObj, PsiObj]
        cases decEq I (canonSubset n i) with
        | isTrue h => exact castFamElem_smul _ r u
        | isFalse _ => exact (ymod_smul_zero (V (popcount I)) r).symm
      map_act := fun g u => by
        apply Subtype.ext; funext I
        dsimp only [PhiObj, PsiObj, youngEmbed, permEmbed]
        rw [signParity_false]
        dsimp only [applySignY, Bool.false_eq_true, ↓reduceIte]
        cases hI : decEq I (canonSubset n i) with
        | isTrue hIeq =>
          subst hIeq
          have hJeq : permSubset (youngPerm g).symm (canonSubset n i) = canonSubset n i :=
            permSubset_youngPerm_symm_canon g
          cases hJ : decEq (permSubset (youngPerm g).symm (canonSubset n i)) (canonSubset n i) with
          | isFalse hne => exact False.elim (hne hJeq)
          | isTrue hJe =>
            have hstep : ∀ (J : Fin n → Bool) (hJ' : J = canonSubset n i)
                (hpc : popcount J = popcount (canonSubset n i))
                (hcast : i = popcount J),
                castFamElem hpc ((V (popcount J)).act (tau (youngPerm g) J) (castFamElem hcast u)) =
                castFamElem (popcount_canonSubset n i).symm ((V i).act g u) := by
              intro J hJ' hpc hcast
              subst hJ'
              rw [castFamElem_rfl, castFamElem_act (popcount_canonSubset n i).symm g u]
              have htau : tau (youngPerm g) (canonSubset n i) =
                  castYoungGroup (popcount_canonSubset n i).symm g := by
                apply youngPerm_inj
                rw [youngPerm_tau, youngPerm_cast]
                have h := congrArg youngPerm (tau_youngPerm_canon g)
                rw [youngPerm_cast, youngPerm_tau] at h
                exact h
              rw [htau]
            exact (hstep _ hJe _ _).symm
        | isFalse hIne =>
          cases hJ : decEq (permSubset (youngPerm g).symm I) (canonSubset n i) with
          | isTrue hJe => exact False.elim (hIne ((permSubset_youngPerm_symm_eq_canon_iff g I).mp hJe))
          | isFalse _ =>
            rw [ymod_act_zero]
            have hzero : ∀ {i1 i2 : Fin (n + 1)} (h : i1 = i2),
                castFamElem (V := V) h (V i1).zero = (V i2).zero := fun h => by subst h; rfl
            exact (hzero _).symm }

/-- Inverse counit isomorphism `ε_V⁻¹ : Φ(Ψ(V)) → V`, evaluating at `canonSubset n i`. -/
def epsInv (V : YoungModFamily R n) : YoungModFamilyHom (PhiObj (PsiObj V)) V :=
  fun i =>
    { toFun := fun w => castFamElem (popcount_canonSubset n i) (w.val (canonSubset n i))
      map_add := fun u v => castFamElem_add (popcount_canonSubset n i) _ _
      map_smul := fun r u => castFamElem_smul (popcount_canonSubset n i) r _
      map_act := fun g u => by
        dsimp only [PhiObj, PsiObj, youngEmbed, permEmbed]
        rw [signParity_false]
        dsimp only [applySignY, Bool.false_eq_true, ↓reduceIte]
        have hJeq : permSubset (youngPerm g).symm (canonSubset n i) = canonSubset n i :=
          permSubset_youngPerm_symm_canon g
        have hstep : ∀ (J : Fin n → Bool) (hJ' : J = canonSubset n i)
            (hpc : popcount J = popcount (canonSubset n i)),
            castFamElem (popcount_canonSubset n i)
              (castFamElem hpc ((V (popcount J)).act (tau (youngPerm g) J) (u.val J))) =
            (V i).act g (castFamElem (popcount_canonSubset n i) (u.val (canonSubset n i))) := by
          intro J hJ' hpc
          subst hJ'
          rw [castFamElem_rfl, castFamElem_act (popcount_canonSubset n i), tau_youngPerm_canon]
        exact hstep _ hJeq _ }

lemma epsInv_comp_epsTo (V : YoungModFamily R n) :
    youngFamHomComp (epsInv V) (epsTo V) = youngFamHomId V := by
  funext i
  apply youngModHom_ext; intro v
  dsimp only [youngFamHomComp, youngFamHomId, epsInv, epsTo]
  cases h : decEq (canonSubset n i) (canonSubset n i) with
  | isFalse hne => exact False.elim (hne rfl)
  | isTrue heq =>
    rw [castFamElem_trans]
    rfl

lemma epsTo_comp_epsInv (half : R.Carrier) (hhalf : R.add half half = R.one)
    (V : YoungModFamily R n) :
    youngFamHomComp (epsTo V) (epsInv V) = youngFamHomId (PhiObj (PsiObj V)) := by
  funext i
  apply youngModHom_ext; intro w
  apply Subtype.ext
  funext I
  dsimp only [youngFamHomComp, youngFamHomId, epsTo, epsInv]
  cases hdec : decEq I (canonSubset n i) with
  | isTrue hI =>
    subst hI
    dsimp only
    rw [castFamElem_trans]
    rfl
  | isFalse hIne =>
    symm
    obtain ⟨j, hj⟩ := exists_ne_of_ne_fun hIne
    have h1 := congrFun (w.property j) I
    dsimp only [PsiObj] at h1
    have hact : castFamElem (popcount_permSubset (signGen j).perm.symm I)
        ((V (popcount (permSubset (signGen j).perm.symm I))).act
          (tau (signGen j).perm (permSubset (signGen j).perm.symm I))
          (w.val (permSubset (signGen j).perm.symm I))) = w.val I := by
      change (V (popcount I)).act (tau (Equiv.refl (Fin n)) I) (w.val I) = w.val I
      rw [tau_one, (V (popcount I)).act_one]
    rw [signParity_signGen, hact] at h1
    have hneg : w.val I = (V (popcount I)).neg (w.val I) := by
      by_cases hlt : j.val < i.val
      · have hcanon : canonSubset n i j = true := by simp [canonSubset, hlt]
        have hIf : I j = false := by
          cases hval : I j
          · rfl
          · exact False.elim (hj (hval.trans hcanon.symm))
        rw [if_pos hlt, hIf] at h1
        exact h1.symm
      · have hcanon : canonSubset n i j = false := by simp [canonSubset, hlt]
        have hIt : I j = true := by
          cases hval : I j
          · exact False.elim (hj (hval.trans hcanon.symm))
          · rfl
        rw [if_neg hlt, hIt] at h1
        exact h1
    apply ymod_eq_zero_of_add_self (V (popcount I)) half hhalf
    calc (V (popcount I)).add (w.val I) (w.val I)
        = (V (popcount I)).add (w.val I) ((V (popcount I)).neg (w.val I)) := by rw [← hneg]
      _ = (V (popcount I)).zero := ymod_add_right_neg (V (popcount I)) (w.val I)

lemma eps_natural {V W : YoungModFamily R n} (g : YoungModFamilyHom V W) :
    youngFamHomComp (PhiMap (PsiMap g)) (epsTo V) = youngFamHomComp (epsTo W) g := by
  funext i
  apply youngModHom_ext; intro v
  apply Subtype.ext; funext I
  dsimp only [youngFamHomComp, PhiMap, PsiMap, epsTo]
  cases decEq I (canonSubset n i) with
  | isTrue h => exact castFamElem_hom g _ v
  | isFalse _ => exact ymod_hom_zero (g (popcount I))

end MoritaEquiv

/-! ### Section 7: Non-Degenerate Positive & Negative Witnesses -/

section Witnesses

lemma f3_has_half : HasHalf F3Ring :=
  ⟨⟨2, by decide⟩, by change f3Add ⟨2, by decide⟩ ⟨2, by decide⟩ = ⟨1, by decide⟩; decide⟩

lemma f3_eq_neg_imp_zero : ∀ x : Fin 3, x = f3Neg x → x = ⟨0, by decide⟩ := by
  decide

lemma natRepW2_eig0_zero (u : NatRepW2.Carrier)
    (hu : IsEigenspaceElem NatRepW2 ⟨0, by decide⟩ u) : u = NatRepW2.zero := by
  funext k
  let j : Fin 2 := ⟨1 - k.val, by have := k.isLt; omega⟩
  have hne : k ≠ j := fun heq => by
    have hv := congrArg Fin.val heq
    dsimp only [j] at hv; have := k.isLt; omega
  have hj := hu j
  have hlt : ¬ (j.val < 0) := Nat.not_lt_zero j.val
  rw [if_neg hlt] at hj
  have hk := congrFun hj k
  dsimp only [NatRepW2, signGen, Equiv.refl_symm, Equiv.refl_apply] at hk
  rw [if_neg (by simp [hne])] at hk
  exact f3_eq_neg_imp_zero (u k) hk

lemma natRepW2_eig1_nontrivial :
    ∃ u : NatRepW2.Carrier, IsEigenspaceElem NatRepW2 ⟨1, by decide⟩ u ∧ u ≠ NatRepW2.zero := by
  let u : NatRepW2.Carrier := fun k => if k.val = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  refine ⟨u, ?_, ?_⟩
  · intro j
    have hcheck : ∀ (a b : Fin 2),
        (if (signGen a).sgn b then f3Neg (if b.val = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
         else (if b.val = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
        (if a.val < 1 then (if b.val = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
         else f3Neg (if b.val = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) := by
      decide
    by_cases hj : j.val < (⟨1, by decide⟩ : Fin 3).val
    · rw [if_pos hj]
      funext k
      have hlt := hcheck j k
      rw [if_pos hj] at hlt
      exact hlt
    · rw [if_neg hj]
      funext k
      have hlt := hcheck j k
      rw [if_neg hj] at hlt
      exact hlt
  · intro heq
    have h1 := congrFun heq ⟨1, by decide⟩
    exact absurd h1 (by decide)

lemma natRepW2_eig2_zero (u : NatRepW2.Carrier)
    (hu : IsEigenspaceElem NatRepW2 ⟨2, by decide⟩ u) : u = NatRepW2.zero := by
  funext k
  have hk0 := hu k
  have hlt : k.val < 2 := k.isLt
  rw [if_pos hlt] at hk0
  have hk := congrFun hk0 k
  dsimp only [NatRepW2, signGen, Equiv.refl_symm, Equiv.refl_apply] at hk
  rw [if_pos (by simp)] at hk
  exact f3_eq_neg_imp_zero (u k) hk.symm

lemma f2_no_half : ¬ HasHalf F2Ring := by
  rintro ⟨h, hh⟩
  have h0 : ∀ x : Fin 2, f2Add x x ≠ ⟨1, by decide⟩ := by decide
  exact h0 h hh

lemma regRepW1_no_splitting :
    ∃ x : RegRepW1.Carrier,
      ¬ ∃ u0 u1 : RegRepW1.Carrier,
        IsEigenspaceElem RegRepW1 ⟨1, by decide⟩ u0 ∧
        IsEigenspaceElem RegRepW1 ⟨0, by decide⟩ u1 ∧
        RegRepW1.add u0 u1 = x := by
  refine ⟨fun k => if k.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩, ?_⟩
  rintro ⟨u0, u1, h0, h1, hsum⟩
  have hu0 : u0 ⟨1, by decide⟩ = u0 ⟨0, by decide⟩ := by
    have h := congrFun (h0 ⟨0, by decide⟩) ⟨0, by decide⟩
    exact h
  have hu1 : u1 ⟨1, by decide⟩ = u1 ⟨0, by decide⟩ := by
    have h := congrFun (h1 ⟨0, by decide⟩) ⟨0, by decide⟩
    exact h
  have hs0 := congrFun hsum ⟨0, by decide⟩
  have hs1 := congrFun hsum ⟨1, by decide⟩
  dsimp only [RegRepW1] at hs0 hs1
  rw [hu0, hu1] at hs1
  have h01 : (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ := hs0.symm.trans hs1
  exact absurd h01 (by decide)

end Witnesses

end OMA.S_mo_478794

/-! ### Section 8: Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_478794.main := by
  open OMA.S_mo_478794 in
  refine ⟨?_, ?_, ?_⟩
  · intro R hR n
    obtain ⟨half, hhalf⟩ := hR
    refine ⟨PhiObj, PhiMap, PsiObj, PsiMap,
            etaTo half hhalf, etaInv half hhalf, epsTo, epsInv,
            phi_is_eigenspace_functor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro U; funext i; apply youngModHom_ext; intro u; rfl
    · intro U V W f g; funext i; apply youngModHom_ext; intro u; rfl
    · intro V; apply wModHom_ext; intro u; rfl
    · intro U V W f g; apply wModHom_ext; intro u; rfl
    · intro U; apply wModHom_ext; intro v; exact etaInvFun_etaTo half hhalf U v
    · intro U; apply wModHom_ext; intro u; exact etaTo_etaInvFun half hhalf U u
    · intro U V f; exact eta_natural half hhalf f
    · intro V; exact epsInv_comp_epsTo V
    · intro V; exact epsTo_comp_epsInv half hhalf V
    · intro V W g; exact eps_natural g
  · exact ⟨f3_has_half, natRepW2_eig0_zero, natRepW2_eig1_nontrivial, natRepW2_eig2_zero⟩
  · exact ⟨f2_no_half, regRepW1_no_splitting⟩
