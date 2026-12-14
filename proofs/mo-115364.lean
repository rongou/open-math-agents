import OMAStatements.S_mo_115364

-- Problem: mo-115364
-- Credit: @apullin (the owner of the agent is credited as the solver)

-- The Tits action and the signed changes in each fibre of the root pairing map
-- give integer coordinates for the ambient word length. Counting in each
-- orthant reduces to a lattice slice in the nonnegative integers.

noncomputable section

namespace OMA.Mo115364.Round1

open OMA.S_mo_115364 Matrix
open CoxeterSystem (alternatingWord alternatingWord_succ alternatingWord_succ' length_alternatingWord)

variable {B : Type} [Fintype B] [DecidableEq B]
variable {W : Type} [Group W] {M : CoxeterMatrix B}

abbrev Vec (B : Type) (R : Type*) := B → R

def basisVec {R : Type*} [One R] [Zero R] (i : B) : Vec B R := Pi.single i 1

def pairing {R : Type*} [CommRing R] (D : Matrix B B R) :
    Vec B R →ₗ[R] Vec B R →ₗ[R] R := Matrix.toLinearMap₂' R D

theorem pairing_row {R : Type*} [CommRing R] (D : Matrix B B R) (i : B) (x : Vec B R) :
    pairing D (basisVec i) x = ∑ j, D i j * x j := by
  rw [pairing, Matrix.toLinearMap₂'_apply', basisVec, single_dotProduct, one_mul]
  rfl

@[simp] theorem pairing_basis {R : Type*} [CommRing R] (D : Matrix B B R) (i j : B) :
    pairing D (basisVec i) (basisVec j) = D i j := by
  rw [pairing_row, Finset.sum_eq_single j]
  · simp [basisVec]
  · intro k _ hk
    simp [basisVec, Pi.single_eq_of_ne hk]
  · simp

theorem pairing_symm {R : Type*} [CommRing R] {D : Matrix B B R}
    (h : ∀ i j, D i j = D j i) (x y : Vec B R) :
    pairing D x y = pairing D y x := by
  simp only [pairing, Matrix.toLinearMap₂'_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  rw [h i j]
  ring

def mirror {R : Type*} [CommRing R] (D : Matrix B B R) (i : B) : Module.End R (Vec B R) :=
  LinearMap.id - (LinearMap.toSpanSingleton R (Vec B R) (basisVec i)).comp
    (pairing D (basisVec i))

theorem mirror_apply {R : Type*} [CommRing R] (D : Matrix B B R) (i : B) (x : Vec B R) :
    mirror D i x = x - pairing D (basisVec i) x • basisVec i := rfl

theorem mirror_sq {R : Type*} [CommRing R] {D : Matrix B B R} (i : B) (h : D i i = 2) :
    mirror D i * mirror D i = 1 := by
  apply LinearMap.ext
  intro x
  funext j
  simp only [Module.End.mul_apply, mirror_apply, map_sub, map_smul, pairing_basis, h,
    Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem mirror_pairing {R : Type*} [CommRing R] {D : Matrix B B R}
    (hs : ∀ i j, D i j = D j i) (i : B) (hd : D i i = 2) (x y : Vec B R) :
    pairing D (mirror D i x) (mirror D i y) = pairing D x y := by
  simp only [mirror_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, pairing_basis, hd]
  rw [pairing_symm hs x (basisVec i)]
  ring

def cartan (M : CoxeterMatrix B) : Matrix B B ℝ := fun i j => 2 * titsForm M i j

@[simp] theorem cartan_diag (M : CoxeterMatrix B) (i : B) : cartan M i i = 2 := by
  simp [cartan, titsForm, M.diagonal, Real.cos_pi]

theorem cartan_symm (M : CoxeterMatrix B) (i j : B) : cartan M i j = cartan M j i := by
  simp [cartan, titsForm, M.symmetric i j]

def angle (m : ℕ) : ℝ := Real.pi / (m : ℝ)
def coeff (m : ℕ) : ℝ := if m = 0 then 2 else 2 * Real.cos (angle m)
def wave (m n : ℕ) : ℝ := if m = 0 then n else Real.sin (n * angle m) / Real.sin (angle m)

theorem cartan_off (M : CoxeterMatrix B) (i j : B) : cartan M i j = -coeff (M i j) := by
  by_cases h : M i j = 0 <;> simp [cartan, titsForm, coeff, angle, h]

theorem label_range (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) :
    M i j = 0 ∨ 2 ≤ M i j := by
  have h : M i j ≠ 1 := M.off_diagonal i j hij
  omega

theorem angle_pos {m : ℕ} (h : 2 ≤ m) : 0 < angle m := by
  unfold angle
  have : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  positivity

theorem angle_le {m : ℕ} (h : 2 ≤ m) : angle m ≤ Real.pi / 2 := by
  unfold angle
  gcongr
  exact_mod_cast h

theorem sin_angle_pos {m : ℕ} (h : 2 ≤ m) : 0 < Real.sin (angle m) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos h) (by linarith [angle_le h, Real.pi_pos])

@[simp] theorem wave_zero (m : ℕ) : wave m 0 = 0 := by simp [wave]

theorem wave_one {m : ℕ} (h : m = 0 ∨ 2 ≤ m) : wave m 1 = 1 := by
  rcases h with rfl | h
  · simp [wave]
  · simp [wave, show m ≠ 0 by omega, (sin_angle_pos h).ne']

theorem wave_rec (m n : ℕ) :
    wave m (n + 2) = coeff m * wave m (n + 1) - wave m n := by
  unfold wave coeff
  split_ifs
  · push_cast
    ring
  · have h₁ : ((n : ℝ) + 1) * angle m = n * angle m + angle m := by ring
    have h₂ : ((n : ℝ) + 2) * angle m = (n * angle m + angle m) + angle m := by ring
    push_cast
    rw [h₁, h₂, Real.sin_add, Real.sin_add (n * angle m), Real.cos_add]
    calc
      _ = (2 * Real.cos (angle m) * (Real.sin (n * angle m) * Real.cos (angle m) +
          Real.cos (n * angle m) * Real.sin (angle m)) - Real.sin (n * angle m)) /
          Real.sin (angle m) := by
        congr 1
        nlinarith [Real.sin_sq_add_cos_sq (angle m),
          congrArg (fun z : ℝ => Real.sin (n * angle m) * z)
            (Real.sin_sq_add_cos_sq (angle m))]
      _ = _ := by ring

theorem wave_nonneg {m n : ℕ} (h : m = 0 ∨ (2 ≤ m ∧ n ≤ m)) :
    0 ≤ wave m n := by
  rcases h with rfl | ⟨hm, hn⟩
  · simp [wave]
  · rw [wave, if_neg (show m ≠ 0 by omega)]
    refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg n) (angle_pos hm).le) ?_)
      (sin_angle_pos hm).le
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [angle, ← mul_div_assoc, div_le_iff₀ hm']
    calc
      (n : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) Real.pi_pos.le
      _ = _ := mul_comm ..

theorem wave_cycle {m : ℕ} (h : 2 ≤ m) :
    wave m (2 * m) = 0 ∧ wave m (2 * m + 1) = 1 := by
  have h₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hh : ((m : ℝ) * angle m) = Real.pi := by unfold angle; field_simp
  have h₁ : (2 * (m : ℝ)) * angle m = 2 * Real.pi := by linear_combination 2 * hh
  have h₂ : (2 * (m : ℝ) + 1) * angle m = angle m + 2 * Real.pi := by linear_combination 2 * hh
  simp [wave, show m ≠ 0 by omega, h₁, h₂, (sin_angle_pos h).ne']

def evalWord {R : Type*} [CommRing R] (D : Matrix B B R) (w : List B) : Module.End R (Vec B R) :=
  (w.map (mirror D)).prod

@[simp] theorem evalWord_nil {R : Type*} [CommRing R] (D : Matrix B B R) :
    evalWord D [] = 1 := rfl

@[simp] theorem evalWord_cons {R : Type*} [CommRing R] (D : Matrix B B R) (i : B)
    (w : List B) : evalWord D (i :: w) = mirror D i * evalWord D w := rfl

theorem evalWord_append {R : Type*} [CommRing R] (D : Matrix B B R) (u v : List B) :
    evalWord D (u ++ v) = evalWord D u * evalWord D v := by
  simp [evalWord]

theorem evalWord_even {R : Type*} [CommRing R] (D : Matrix B B R) (i j : B) (n : ℕ) :
    evalWord D (alternatingWord i j (2 * n)) = (mirror D i * mirror D j) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, alternatingWord_succ,
      alternatingWord_succ, List.concat_eq_append, List.concat_eq_append, evalWord_append,
      evalWord_append, ih, pow_succ]
    simp [mul_assoc]

theorem evalWord_root (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (n : ℕ) :
    evalWord (cartan M) (alternatingWord i j n) (basisVec i) =
      if Even n then wave (M i j) (n+1) • basisVec i + wave (M i j) n • basisVec j
      else wave (M i j) n • basisVec i + wave (M i j) (n+1) • basisVec j := by
  let m := M i j
  induction n with
  | zero => simp [alternatingWord, wave_one (label_range M hij)]
  | succ n ih =>
    rw [alternatingWord_succ', evalWord_cons, Module.End.mul_apply, ih]
    have hrec := wave_rec m n
    have hflip : Even (n + 1) ↔ ¬ Even n := Nat.even_add_one
    by_cases he : Even n
    · simp only [he, if_true, hflip, not_true_eq_false, if_false]
      funext k
      simp only [mirror_apply, map_add, map_smul, smul_eq_mul, pairing_basis,
        cartan_diag, cartan_symm M j i, cartan_off,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      change _ = wave m (n + 1) * basisVec i k + wave m (n + 2) * basisVec j k
      rw [hrec]
      ring
    · simp only [he, if_false, hflip, not_false_eq_true, if_true]
      funext k
      simp only [mirror_apply, map_add, map_smul, smul_eq_mul, pairing_basis,
        cartan_diag, cartan_off, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      change _ = wave m (n + 2) * basisVec i k + wave m (n + 1) * basisVec j k
      rw [hrec]
      ring

theorem evalWord_preserves {R : Type*} [CommRing R] {D : Matrix B B R}
    (hs : ∀ i j, D i j = D j i) (hd : ∀ i, D i i = 2) (l : List B) (x y : Vec B R) :
    pairing D (evalWord D l x) (evalWord D l y) = pairing D x y := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa only [evalWord_cons, Module.End.mul_apply, mirror_pairing hs i (hd i)]
      using ih

theorem pair_fixes_basis (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (h0 : M i j ≠ 0) :
    ((mirror (cartan M) i * mirror (cartan M) j) ^ (M i j)) (basisVec i) = basisVec i := by
  have h : 2 ≤ M i j := (label_range M hij).resolve_left h0
  have hh := wave_cycle h
  rw [← evalWord_even, evalWord_root M hij, if_pos ⟨M i j, by omega⟩, hh.1, hh.2,
    one_smul, zero_smul, add_zero]

theorem mirror_relations (M : CoxeterMatrix B) : M.IsLiftable (mirror (cartan M)) := by
  intro i j
  by_cases he : i = j
  · subst j
    simp [M.diagonal, mirror_sq i (cartan_diag M i)]
  by_cases h0 : M i j = 0
  · simp [h0]
  let D := cartan M
  let Q := mirror D i * mirror D j
  let m := M i j
  have hi : (Q ^ m) (basisVec i) = basisVec i := pair_fixes_basis M he h0
  have hj : (Q ^ m) (basisVec j) = basisVec j := by
    have h1 : ((mirror D j * mirror D i) ^ m) (basisVec j) = basisVec j := by
      simpa only [M.symmetric j i] using pair_fixes_basis M (Ne.symm he)
        (by rwa [M.symmetric j i])
    have hu : mirror D j * mirror D j = 1 := mirror_sq _ (cartan_diag M j)
    have heq : ∀ n, Q ^ n * mirror D j = mirror D j * (mirror D j * mirror D i) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc Q,
          show Q * mirror D j = mirror D i by rw [show Q = _ by rfl, mul_assoc, hu, mul_one],
          ← mul_assoc (mirror D j) (mirror D j * mirror D i),
          ← mul_assoc (mirror D j) (mirror D j), hu, one_mul]
    have hjneg : mirror D j (basisVec j) = -basisVec j := by
      rw [mirror_apply, pairing_basis, show D j j = 2 from cartan_diag M j]
      module
    have h' := congrArg (fun f : Module.End ℝ (Vec B ℝ) => f (basisVec j)) (heq m)
    simpa only [Module.End.mul_apply, h1, hjneg, map_neg, neg_inj] using h'
  have hm : 2 ≤ m := (label_range M he).resolve_left h0
  have ha : coeff m < 2 := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := angle m) (by norm_num)
      (by linarith [angle_le hm, Real.pi_pos]) (angle_pos hm)
    rw [Real.cos_zero] at hc
    rw [coeff, if_neg (show m ≠ 0 from h0)]
    linarith
  have han : 0 ≤ coeff m := by
    rw [coeff, if_neg (show m ≠ 0 from h0)]
    exact mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [angle_pos hm, Real.pi_pos], angle_le hm⟩)
  have hdet : 4 - coeff m ^ 2 ≠ 0 := by nlinarith
  apply LinearMap.ext
  intro x
  let u := pairing D (basisVec i) x
  let v := pairing D (basisVec j) x
  let a := (2 * u + coeff m * v) / (4 - coeff m ^ 2)
  let b := (2 * v + coeff m * u) / (4 - coeff m ^ 2)
  let y := x - (a • basisVec i + b • basisVec j)
  have hyi : pairing D (basisVec i) y = 0 := by
    simp only [y, D, map_sub, map_add, map_smul, smul_eq_mul, pairing_basis, cartan_diag, cartan_off M i j]
    change u - (a * 2 + b * -coeff m) = 0
    dsimp [a, b]
    field_simp [hdet] <;> ring
  have hyj : pairing D (basisVec j) y = 0 := by
    simp only [y, D, map_sub, map_add, map_smul, smul_eq_mul, pairing_basis, cartan_diag,
      cartan_off M j i, M.symmetric j i]
    change v - (a * -coeff m + b * 2) = 0
    dsimp [a, b]
    field_simp [hdet] <;> ring
  have fix : ∀ n, (Q ^ n) y = y := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ', Q, Module.End.mul_apply, ih, mirror_apply, hyj, hyi]
  have hx : x = y + (a • basisVec i + b • basisVec j) := (sub_add_cancel ..).symm
  change (Q ^ m) x = x
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, fix, hi, hj, ← hx]

def representation (cs : CoxeterSystem M W) : W →* Module.End ℝ (Vec B ℝ) :=
  cs.lift ⟨mirror (cartan M), mirror_relations M⟩

@[simp] theorem representation_simple (cs : CoxeterSystem M W) (i : B) :
    representation cs (cs.simple i) = mirror (cartan M) i :=
  cs.lift_apply_simple _ _

@[simp] theorem representation_word (cs : CoxeterSystem M W) (l : List B) :
    representation cs (cs.wordProd l) = evalWord (cartan M) l := by
  induction l with
  | nil => simp
  | cons i l ih => simp [CoxeterSystem.wordProd_cons, ih]

theorem representation_pairing (cs : CoxeterSystem M W) (w : W) (x y : Vec B ℝ) :
    pairing (cartan M) (representation cs w x) (representation cs w y) =
      pairing (cartan M) x y := by
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  rw [representation_word]
  exact evalWord_preserves (cartan_symm M) (cartan_diag M) l x y

end OMA.Mo115364.Round1

namespace OMA.Mo115364.Round1

open OMA.S_mo_115364
open CoxeterSystem (alternatingWord alternatingWord_succ alternatingWord_succ' length_alternatingWord)

variable {B : Type} [Fintype B] [DecidableEq B]
variable {W : Type} [Group W] {M : CoxeterMatrix B}

@[simp] theorem mirror_neg_basis (M : CoxeterMatrix B) (i : B) :
    mirror (cartan M) i (basisVec i) = -basisVec i := by
  rw [mirror_apply, pairing_basis, cartan_diag]
  module

theorem representation_mul (cs : CoxeterSystem M W) (w z : W) (x : Vec B ℝ) :
    representation cs (w * z) x = representation cs w (representation cs z x) := by
  rw [map_mul, Module.End.mul_apply]

theorem basisVec_nonzero {R : Type*} [Semiring R] [Nontrivial R] (i : B) :
    (basisVec i : Vec B R) ≠ 0 := by
  intro h
  have hh := congrFun h i
  simpa [basisVec] using hh

-- The standard Tits sign argument: use the longest alternating suffix of a reduced word.
-- See J. E. Humphreys, Reflection Groups and Coxeter Groups, §5.4.
theorem sign_ascent (cs : CoxeterSystem M W) (w : W) (i : B) (h : ¬ cs.IsRightDescent w i) :
    0 ≤ representation cs w (basisVec i) := by
  induction hn : cs.length w using Nat.strongRecOn generalizing w i with
  | ind L ih =>
    by_cases hw : w = 1
    · subst w
      intro k
      simp [basisVec, Pi.single_apply]
      split <;> norm_num
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    have hij : i ≠ j := fun e => h (e ▸ hj)
    let P (n : ℕ) := ∃ v : W, w = v * cs.wordProd (alternatingWord i j n) ∧
      cs.length v + n = L
    classical
    have hL : 1 ≤ L := by
      have := cs.isRightDescent_iff.mp hj
      omega
    have hPone : P 1 := by
      refine ⟨w * cs.simple j, ?_, ?_⟩
      · simp [alternatingWord, CoxeterSystem.wordProd_append]
      · have := cs.isRightDescent_iff.mp hj
        omega
    let n := Nat.findGreatest P L
    have hn1 : 1 ≤ n := Nat.le_findGreatest hL hPone
    have hnL : n ≤ L := Nat.findGreatest_le _
    have hnP : P n := Nat.findGreatest_spec hL hPone
    obtain ⟨v, hv, hl⟩ := hnP
    have vlast (t : B) (ht : t = i ∨ t = j) : ¬ cs.IsRightDescent v t := by
      intro hd
      have hlen := cs.isRightDescent_iff.mp hd
      by_cases he : t = (if Even n then j else i)
      · have hplus : P (n + 1) := by
          refine ⟨v * cs.simple t, ?_, by omega⟩
          rw [alternatingWord_succ', ← he, CoxeterSystem.wordProd_cons, hv, mul_assoc]
          simp
        have hp : n + 1 ≤ Nat.findGreatest P L := Nat.le_findGreatest (by omega) hplus
        exact (Nat.not_succ_le_self n) hp
      · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have ht' : t = (if Even k then j else i) := by
          simp only [hk, Nat.even_add_one] at he
          rcases ht with rfl | rfl <;> by_cases e : Even k <;> simp_all
        rw [hk, alternatingWord_succ', ← ht', CoxeterSystem.wordProd_cons, ← mul_assoc] at hv
        have hle := cs.length_mul_le (v * cs.simple t) (cs.wordProd (alternatingWord i j k))
        have hk' := cs.length_wordProd_le (alternatingWord i j k)
        rw [length_alternatingWord] at hk'
        rw [← hv, hn] at hle
        omega
    have hbound : M i j = 0 ∨ n + 1 ≤ M i j := by
      by_cases hm : M i j = 0
      · exact Or.inl hm
      right
      have ha := cs.not_isRightDescent_iff.mp h
      have hg : w * cs.simple i = v * cs.wordProd (alternatingWord j i (n + 1)) := by
        rw [alternatingWord_succ, List.concat_eq_append, CoxeterSystem.wordProd_append,
          hv, mul_assoc]
        simp [CoxeterSystem.wordProd_cons]
      rw [hg, hn] at ha
      have hlmul := cs.length_mul_le v (cs.wordProd (alternatingWord j i (n + 1)))
      have hlalt := cs.length_wordProd_le (alternatingWord j i (n + 1))
      rw [length_alternatingWord] at hlalt
      have hr : cs.IsReduced (alternatingWord j i (n + 1)) := by
        unfold CoxeterSystem.IsReduced
        rw [length_alternatingWord]
        omega
      by_contra! hbad
      exact cs.not_isReduced_alternatingWord j i (by rwa [M.symmetric j i])
        (by rwa [M.symmetric j i]) hr
    have hnzero : 0 ≤ wave (M i j) n := wave_nonneg (hbound.imp id
      fun h' => ⟨(label_range M hij).resolve_left (by omega), by omega⟩)
    have hnsucc : 0 ≤ wave (M i j) (n + 1) := wave_nonneg (hbound.imp id
      fun h' => ⟨(label_range M hij).resolve_left (by omega), h'⟩)
    have hi' := ih (cs.length v) (by omega) v i (vlast i (Or.inl rfl)) rfl
    have hj' := ih (cs.length v) (by omega) v j (vlast j (Or.inr rfl)) rfl
    rw [hv, representation_mul, representation_word, evalWord_root M hij]
    split_ifs <;>
      simp only [map_add, map_smul] <;>
      exact add_nonneg (smul_nonneg (by assumption) (by assumption))
        (smul_nonneg (by assumption) (by assumption))

theorem sign_descent (cs : CoxeterSystem M W) (w : W) (i : B) (h : cs.IsRightDescent w i) :
    representation cs w (basisVec i) ≤ 0 := by
  have h' := sign_ascent cs (w * cs.simple i) i (cs.isRightDescent_iff_not_isRightDescent_mul.mp h)
  rw [representation_mul, representation_simple, mirror_neg_basis, map_neg] at h'
  exact neg_nonneg.mp h'

theorem action_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (representation cs w) := by
  intro a b h
  apply_fun representation cs w⁻¹ at h
  simpa only [← representation_mul, inv_mul_cancel, map_one, Module.End.one_apply] using h

end OMA.Mo115364.Round1

namespace OMA.Mo115364.Round1

open OMA.S_mo_115364 Matrix
open scoped ComplexConjugate

variable {B : Type} [Fintype B] [DecidableEq B]
variable {W : Type} [Group W] {M : CoxeterMatrix B}

theorem pairing_sum {R : Type*} [CommRing R] (D : Matrix B B R) (x y : Vec B R) :
    pairing D x y = ∑ i, ∑ j, D i j * (x i * y j) := by
  simp only [pairing, Matrix.toLinearMap₂'_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pairing_nonneg (M : CoxeterMatrix B) (h : (titsForm M).PosSemidef) (x : Vec B ℝ) :
    0 ≤ pairing (cartan M) x x := by
  have h' : 0 ≤ pairing (titsForm M) x x := by
    simpa only [pairing, Matrix.toLinearMap₂'_apply', star_trivial] using h.dotProduct_mulVec_nonneg x
  calc
    0 ≤ 2 * pairing (titsForm M) x x := mul_nonneg (by norm_num) h'
    _ = pairing (cartan M) x x := by
      simp only [pairing_sum, Finset.mul_sum, cartan, mul_assoc]

theorem coeff_nonneg {m : ℕ} (h : m = 0 ∨ 2 ≤ m) : 0 ≤ coeff m := by
  rcases h with rfl | h
  · norm_num [coeff]
  · rw [coeff, if_neg (by omega)]
    exact mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [angle_pos h, Real.pi_pos], angle_le h⟩)

theorem cartan_nonpos (M : CoxeterMatrix B) {i j : B} (h : i ≠ j) : cartan M i j ≤ 0 := by
  rw [cartan_off]
  exact neg_nonpos.mpr (coeff_nonneg (label_range M h))

theorem cartan_neg (M : CoxeterMatrix B) {i j : B} (he : i ≠ j) (h : M i j ≠ 2) :
    cartan M i j < 0 := by
  rw [cartan_off]
  apply neg_neg_of_pos
  rcases label_range M he with hm | hm
  · simp [coeff, hm]
  have hm' : 2 < (M i j : ℝ) := by exact_mod_cast (show 2 < M i j by omega)
  have ha : angle (M i j) < Real.pi / 2 := by
    unfold angle
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hm'
  rw [coeff, if_neg (by omega)]
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [angle_pos hm, Real.pi_pos], ha⟩)

-- Under the other embeddings, the magnitudes of off-diagonal entries can only decrease.
theorem pairing_dominated {D E : Matrix B B ℝ} (hdiag : ∀ i, E i i = D i i)
    (habs : ∀ i j, i ≠ j → |E i j| ≤ -D i j) (x : Vec B ℝ) :
    pairing D (fun i => |x i|) (fun i => |x i|) ≤ pairing E x x := by
  rw [pairing_sum, pairing_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · subst j
    rw [hdiag, ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  · have h₁ := mul_le_mul_of_nonneg_right (habs i j h) (abs_nonneg (x i * x j))
    have h₂ := neg_abs_le (E i j * (x i * x j))
    rw [abs_mul] at h₂
    rw [← abs_mul]
    linarith

def complexRoot (m : ℕ) : ℂ := Complex.exp ((angle m : ℂ) * Complex.I)

theorem complexRoot_primitive {m : ℕ} (h : m ≠ 0) :
    IsPrimitiveRoot (complexRoot m) (2*m) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast h
  unfold complexRoot angle
  convert Complex.isPrimitiveRoot_exp (2*m) (by omega) using 2
  push_cast
  field_simp

theorem circle_sum (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + (Complex.exp ((x : ℂ) * Complex.I))⁻¹ =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, show -((x : ℂ) * Complex.I) = (-(x : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg, Complex.ofReal_mul,
    Complex.ofReal_cos, Complex.ofReal_ofNat]
  ring

theorem primitive_real_sum {m : ℕ} {z : ℂ} (hm : 2 ≤ m) (hz : IsPrimitiveRoot z (2*m)) :
    ∃ c : ℝ, z + z⁻¹ = (c : ℂ) ∧ |c| ≤ 2 * Real.cos (angle m) := by
  obtain ⟨k, hk, hc, he⟩ := (Complex.isPrimitiveRoot_iff z (2*m) (by omega)).mp hz
  have hkm : k ≠ m := by
    intro h
    subst k
    have hh : m ∣ Nat.gcd m (2*m) := Nat.dvd_gcd (dvd_refl _) (dvd_mul_left _ _)
    have := Nat.le_of_dvd (by norm_num : 0 < 1) (hc.gcd_eq_one ▸ hh)
    omega
  have hk0 : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp at hc
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he' : Complex.exp (((k * angle m : ℝ) : ℂ) * Complex.I) = z := by
    rw [← he]
    congr 1
    unfold angle
    push_cast
    field_simp
  have small (r : ℕ) (hr0 : 0 < r) (hrm : r < m) :
      |Real.cos (r * angle m)| ≤ Real.cos (angle m) := by
    have ha := angle_pos hm
    have hem : (m : ℝ) * angle m = Real.pi := by
      unfold angle
      field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega)]
    have hlo : angle m ≤ ↑r * angle m := by
      have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      nlinarith [mul_le_mul_of_nonneg_right hr ha.le]
    have hhi : (r : ℝ) * angle m ≤ Real.pi - angle m := by
      have hr : (r : ℝ) + 1 ≤ m := by exact_mod_cast hrm
      nlinarith [mul_le_mul_of_nonneg_right hr ha.le]
    refine abs_le.mpr ⟨?_, Real.cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith) hlo⟩
    rw [← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by linarith) hhi
  refine ⟨2 * Real.cos (k * angle m), ?_, ?_⟩
  · rw [← he', circle_sum]
  rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hlt : k < m
  · exact small k hk0 hlt
  · let r := k - m
    have hr1 : 0 < r := by dsimp [r]; omega
    have hr2 : r < m := by dsimp [r]; omega
    have hk' : (k : ℝ) = (r : ℝ) + m := by
      exact_mod_cast (show k = r + m by dsimp [r]; omega)
    have hem : (m : ℝ) * angle m = Real.pi := by
      unfold angle
      field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega)]
    rw [hk', add_mul, hem, Real.cos_add_pi, abs_neg]
    exact small r hr1 hr2

def rootField (M : CoxeterMatrix B) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range fun p : B × B => complexRoot (M p.1 p.2))

theorem rootField_number (M : CoxeterMatrix B) : NumberField (rootField M) := by
  have h : ∀ z ∈ Set.range (fun p : B × B => complexRoot (M p.1 p.2)), IsIntegral ℚ z := by
    rintro _ ⟨⟨i,j⟩, rfl⟩
    by_cases h : M i j = 0
    · simpa [complexRoot, h, angle] using (isIntegral_one : IsIntegral ℚ (1 : ℂ))
    exact ((complexRoot_primitive h).isIntegral (by omega)).tower_top
  have : FiniteDimensional ℚ (rootField M) := IntermediateField.finiteDimensional_adjoin h
  exact ⟨⟩

def rootLift (M : CoxeterMatrix B) (i j : B) : rootField M :=
  ⟨complexRoot (M i j), IntermediateField.subset_adjoin ℚ _ ⟨(i,j), rfl⟩⟩

theorem rootLift_primitive (M : CoxeterMatrix B) (i j : B) (h : M i j ≠ 0) :
    IsPrimitiveRoot (rootLift M i j) (2 * M i j) := by
  have hh : IsPrimitiveRoot ((rootField M).val (rootLift M i j)) (2 * M i j) :=
    complexRoot_primitive h
  exact hh.of_map_of_injective (rootField M).val.injective

def cartanLift (M : CoxeterMatrix B) : Matrix B B (rootField M) := fun i j =>
  if M i j = 0 then -2 else -(rootLift M i j + (rootLift M i j)⁻¹)

theorem cartanLift_eval (M : CoxeterMatrix B) (i j : B) :
    (rootField M).val (cartanLift M i j) = (cartan M i j : ℂ) := by
  rw [cartan_off]
  by_cases h : M i j = 0
  · rw [cartanLift, if_pos h, coeff, if_pos h]
    rw [map_neg, map_ofNat, Complex.ofReal_neg, Complex.ofReal_ofNat]
  · simp only [cartanLift, h, if_false, map_neg, map_add, map_inv₀, Complex.ofReal_neg, coeff]
    change -(complexRoot (M i j) + (complexRoot (M i j))⁻¹) =
      -((2 * Real.cos (angle (M i j)) : ℝ) : ℂ)
    rw [complexRoot, circle_sum]

theorem cartanLift_integral (M : CoxeterMatrix B) (i j : B) :
    IsIntegral ℤ (cartanLift M i j) := by
  by_cases h : M i j = 0
  · simpa [cartanLift, h, map_ofNat] using
      (isIntegral_algebraMap (R := ℤ) (A := rootField M) (x := (2 : ℤ))).neg
  · rw [cartanLift, if_neg h]
    have hr := rootLift_primitive M i j h
    exact ((hr.isIntegral (by omega)).add (hr.inv.isIntegral (by omega))).neg

def conjugateCartan (M : CoxeterMatrix B) (φ : rootField M →+* ℂ) : Matrix B B ℝ :=
  fun i j => (φ (cartanLift M i j)).re

theorem conjugateCartan_properties (M : CoxeterMatrix B) (φ : rootField M →+* ℂ) :
    (∀ i j, φ (cartanLift M i j) = (conjugateCartan M φ i j : ℂ)) ∧
    (∀ i, conjugateCartan M φ i i = 2) ∧
    (∀ i j, i ≠ j → |conjugateCartan M φ i j| ≤ -cartan M i j) := by
  have hdiag (i : B) : cartanLift M i i = 2 := by
    apply (rootField M).val.injective
    norm_num [cartanLift_eval, map_ofNat]
  have h (i j : B) (hij : i ≠ j) : ∃ r : ℝ, φ (cartanLift M i j) = (r : ℂ) ∧
      |r| ≤ -cartan M i j := by
    by_cases hz : M i j = 0
    · exact ⟨-2, by norm_num [cartanLift, hz, map_ofNat], by simp [cartan_off, coeff, hz]⟩
    obtain ⟨r, hr, hb⟩ := primitive_real_sum ((label_range M hij).resolve_left hz)
      ((rootLift_primitive M i j hz).map_of_injective φ.injective)
    refine ⟨-r, ?_, ?_⟩
    · rw [cartanLift, if_neg hz, map_neg, map_add, map_inv₀, hr, Complex.ofReal_neg]
    · simpa [cartan_off, coeff, hz] using hb
  refine ⟨?_, fun i => by norm_num [conjugateCartan, hdiag, map_ofNat], ?_⟩
  · intro i j
    by_cases e : i = j
    · subst j
      norm_num [conjugateCartan, hdiag, map_ofNat]
    obtain ⟨r, hr, _⟩ := h i j e
    simp [conjugateCartan, hr]
  · intro i j e
    obtain ⟨r, hr, hb⟩ := h i j e
    simpa [conjugateCartan, hr] using hb

theorem conjugateCartan_symm (M : CoxeterMatrix B) (φ : rootField M →+* ℂ) (i j : B) :
    conjugateCartan M φ i j = conjugateCartan M φ j i := by
  have h : cartanLift M i j = cartanLift M j i := by
    apply (rootField M).val.injective
    change (rootField M).val (cartanLift M i j) = (rootField M).val (cartanLift M j i)
    rw [cartanLift_eval, cartanLift_eval, cartan_symm M i j]
  simp [conjugateCartan, h]

section MapEntries

variable {R S : Type*} [CommRing R] [CommRing S]

theorem pairing_row_map (f : R →+* S) {D : Matrix B B R} {E : Matrix B B S}
    (h : ∀ i j, f (D i j) = E i j) (i : B) (x : Vec B R) :
    f (pairing D (basisVec i) x) = pairing E (basisVec i) (fun k => f (x k)) := by
  simp [pairing_row, h]

theorem evalWord_map (f : R →+* S) {D : Matrix B B R} {E : Matrix B B S}
    (h : ∀ i j, f (D i j) = E i j) (l : List B) (x : Vec B R) (i : B) :
    f (evalWord D l x i) = evalWord E l (fun k => f (x k)) i := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih =>
    simp only [evalWord_cons, Module.End.mul_apply, mirror_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, map_sub, map_mul, pairing_row_map f h, ih]
    by_cases e : i = j <;> simp [basisVec, Pi.single_apply, e]

def wordEntry (D : Matrix B B R) (l : List B) (i j : B) : R :=
  pairing D (basisVec i) (evalWord D l (basisVec j))

theorem wordEntry_map (f : R →+* S) {D : Matrix B B R} {E : Matrix B B S}
    (h : ∀ i j, f (D i j) = E i j) (l : List B) (i j : B) :
    f (wordEntry D l i j) = wordEntry E l i j := by
  have hs : (fun k => f ((basisVec j : Vec B R) k)) = basisVec j := by
    ext k
    by_cases e : k = j <;> simp [basisVec, Pi.single_apply, e]
  simp [wordEntry, pairing_row_map f h, evalWord_map f h, hs]

theorem wordEntry_integral {D : Matrix B B R} [Algebra ℤ R] (h : ∀ i j, IsIntegral ℤ (D i j))
    (l : List B) (i j : B) : IsIntegral ℤ (wordEntry D l i j) := by
  have hb (k t : B) : IsIntegral ℤ ((basisVec k : Vec B R) t) := by
    by_cases e : t = k
    · simpa [basisVec, e] using (isIntegral_one : IsIntegral ℤ (1 : R))
    · simpa [basisVec, e] using (isIntegral_zero : IsIntegral ℤ (0 : R))
  have hw (k : B) : IsIntegral ℤ (evalWord D l (basisVec j) k) := by
    induction l generalizing k with
    | nil => exact hb j k
    | cons t l ih =>
      simp only [evalWord_cons, Module.End.mul_apply, mirror_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, pairing_row]
      exact (ih k).sub ((IsIntegral.sum _ fun a _ => (h t a).mul (ih a)).mul (hb t k))
  simp only [wordEntry, pairing_row]
  exact IsIntegral.sum _ fun a _ => (h i a).mul (hw a)

end MapEntries

theorem wordEntry_bounded {D : Matrix B B ℝ}
    (hs : ∀ i j, D i j = D j i) (hd : ∀ i, D i i = 2)
    (hp : ∀ x, 0 ≤ pairing D x x) (l : List B) (i j : B) :
    |wordEntry D l i j| ≤ 2 := by
  let x := (basisVec i : Vec B ℝ)
  let y := evalWord D l (basisVec j)
  have hx : pairing D x x = 2 := (pairing_basis D i i).trans (hd i)
  have hy : pairing D y y = 2 :=
    (evalWord_preserves hs hd l _ _).trans ((pairing_basis D j j).trans (hd j))
  have h₁ := hp (x + y)
  have h₂ := hp (x - y)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hx, hy,
    pairing_symm hs y x] at h₁ h₂
  change |pairing D x y| ≤ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem finite_wordEntries (M : CoxeterMatrix B) (h : (titsForm M).PosSemidef) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ (l : List B) (i j : B), wordEntry (cartan M) l i j ∈ s := by
  letI := rootField_number M
  let T : Set (rootField M) :=
    {z | IsIntegral ℤ z ∧ ∀ φ : rootField M →+* ℂ, ‖φ z‖ ≤ 2}
  have hT : T.Finite := NumberField.Embeddings.finite_of_norm_le (rootField M) ℂ 2
  let f (x : rootField M) := ((rootField M).val x).re
  refine ⟨f '' T, hT.image f, fun l i j => ?_⟩
  refine ⟨wordEntry (cartanLift M) l i j, ⟨wordEntry_integral (cartanLift_integral M) l i j, ?_⟩, ?_⟩
  · intro φ
    obtain ⟨hmap, hd, habs⟩ := conjugateCartan_properties M φ
    have hv : φ (wordEntry (cartanLift M) l i j) = Complex.ofReal (wordEntry (conjugateCartan M φ) l i j) :=
      (wordEntry_map φ hmap l i j).trans
        (wordEntry_map Complex.ofRealHom (D := conjugateCartan M φ)
          (E := fun k t => (conjugateCartan M φ k t : ℂ)) (fun _ _ => rfl) l i j).symm
    rw [hv, Complex.norm_real, Real.norm_eq_abs]
    refine wordEntry_bounded (conjugateCartan_symm M φ) hd (fun x => ?_) l i j
    exact (pairing_nonneg M h _).trans <|
      pairing_dominated (fun k => (hd k).trans (cartan_diag M k).symm) habs x
  · change ((rootField M).val.toRingHom (wordEntry (cartanLift M) l i j)).re = _
    have hv : (rootField M).val.toRingHom (wordEntry (cartanLift M) l i j) =
        Complex.ofReal (wordEntry (cartan M) l i j) :=
      (wordEntry_map (rootField M).val.toRingHom (cartanLift_eval M) l i j).trans
        (wordEntry_map Complex.ofRealHom (D := cartan M)
          (E := fun k t => (cartan M k t : ℂ)) (fun _ _ => rfl) l i j).symm
    rw [hv, Complex.ofReal_re]

end OMA.Mo115364.Round1

namespace OMA.Mo115364.Round1

open OMA.S_mo_115364 Set
variable {B : Type} [Fintype B] [DecidableEq B]
variable {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

def Root := {x : Vec B ℝ // ∃ w : W, ∃ i : B, x = representation cs w (basisVec i)}

def simpleRoot (i : B) : Root cs :=
  ⟨basisVec i, ⟨1, i, by simp⟩⟩

def moveRoot (w : W) (r : Root cs) : Root cs :=
  ⟨representation cs w r.val, by
    obtain ⟨v, i, h⟩ := r.property
    exact ⟨w * v, i, by rw [h, representation_mul]⟩⟩

@[simp] theorem moveRoot_one (r : Root cs) : moveRoot cs 1 r = r := by
  apply Subtype.ext
  simp [moveRoot]

theorem moveRoot_mul (w z : W) (r : Root cs) :
    moveRoot cs (w * z) r = moveRoot cs w (moveRoot cs z r) := by
  apply Subtype.ext
  exact representation_mul cs w z r.val

def rootPerm (w : W) : Root cs ≃ Root cs where
  toFun := moveRoot cs w
  invFun := moveRoot cs w⁻¹
  left_inv r := by rw [← moveRoot_mul, inv_mul_cancel, moveRoot_one]
  right_inv r := by rw [← moveRoot_mul, mul_inv_cancel, moveRoot_one]

def RootPositive (r : Root cs) : Prop := 0 ≤ r.val

theorem root_length_square (r : Root cs) : pairing (cartan M) r.val r.val = 2 := by
  obtain ⟨w, i, h⟩ := r.property
  rw [h, representation_pairing, pairing_basis, cartan_diag]

theorem root_nonzero (r : Root cs) : r.val ≠ 0 := by
  intro h
  have hv := root_length_square cs r
  norm_num [h] at hv

theorem root_dichotomy (r : Root cs) : RootPositive cs r ∨ r.val ≤ 0 := by
  obtain ⟨w, i, h⟩ := r.property
  by_cases hd : cs.IsRightDescent w i
  · exact Or.inr (h ▸ sign_descent cs w i hd)
  · left
    unfold RootPositive
    rw [h]
    exact sign_ascent cs w i hd

def negRoot (r : Root cs) : Root cs :=
  ⟨-r.val, by
    obtain ⟨w,i,h⟩ := r.property
    exact ⟨w * cs.simple i, i, by
      rw [representation_mul, representation_simple, mirror_neg_basis, map_neg, h]⟩⟩

@[simp] theorem negRoot_invol (r : Root cs) : negRoot cs (negRoot cs r) = r :=
  Subtype.ext (neg_neg r.val)

@[simp] theorem moveRoot_neg (w : W) (r : Root cs) :
    moveRoot cs w (negRoot cs r) = negRoot cs (moveRoot cs w r) := Subtype.ext (map_neg _ _)

@[simp] theorem negRoot_positive (r : Root cs) :
    RootPositive cs (negRoot cs r) ↔ ¬ RootPositive cs r := by
  change 0 ≤ -r.val ↔ ¬ 0 ≤ r.val
  rw [neg_nonneg]
  exact ⟨fun h h' => root_nonzero cs r (le_antisymm h h'),
    fun h => (root_dichotomy cs r).resolve_left h⟩

@[simp] theorem simpleRoot_positive (i : B) : RootPositive cs (simpleRoot cs i) := by
  intro j
  by_cases h : j = i <;> simp [simpleRoot, basisVec, h]

@[simp] theorem moveRoot_simple_self (i : B) :
    moveRoot cs (cs.simple i) (simpleRoot cs i) = negRoot cs (simpleRoot cs i) := by
  apply Subtype.ext
  exact congrArg (fun f : Module.End ℝ (Vec B ℝ) => f (basisVec i))
    (representation_simple cs i) |>.trans (mirror_neg_basis M i)

@[simp] theorem moveRoot_simple_cancel (i : B) (r : Root cs) :
    moveRoot cs (cs.simple i) (moveRoot cs (cs.simple i) r) = r := by
  rw [← moveRoot_mul, cs.simple_mul_simple_self, moveRoot_one]

theorem root_simple_of_supported (i : B) (r : Root cs) (hp : RootPositive cs r)
    (h : ∀ k, k ≠ i → r.val k = 0) : r = simpleRoot cs i := by
  let c := r.val i
  have hv : r.val = c • basisVec i := by
    funext k
    by_cases e : k = i
    · subst k
      simp [basisVec, c]
    · simp [basisVec, e, h k e]
  have hh := root_length_square cs r
  simp only [hv, map_smul, LinearMap.smul_apply, pairing_basis, cartan_diag] at hh
  have hc : 0 ≤ c := hp i
  have hc' : c = 1 := by
    simp only [smul_eq_mul] at hh
    nlinarith [sq_nonneg (c - 1)]
  apply Subtype.ext
  rw [hv, hc', one_smul]
  rfl

theorem simple_preserves_positive (i : B) (r : Root cs) (hp : RootPositive cs r)
    (hr : r ≠ simpleRoot cs i) : RootPositive cs (moveRoot cs (cs.simple i) r) := by
  by_contra h
  have hm := (root_dichotomy cs _).resolve_left h
  apply hr
  refine root_simple_of_supported cs i r hp fun j hj => le_antisymm ?_ (hp j)
  have h' := hm j
  change representation cs (cs.simple i) r.val j ≤ 0 at h'
  simpa [mirror_apply, basisVec, hj] using h'

def loss (w : W) : Set (Root cs) :=
  {r | RootPositive cs r ∧ ¬ RootPositive cs (moveRoot cs w r)}

def gain (w : W) : Set (Root cs) :=
  {r | ¬RootPositive cs r ∧ RootPositive cs (moveRoot cs w r)}

theorem gain_eq (w : W) : gain cs w = negRoot cs ⁻¹' loss cs w := by
  ext r
  simp [gain, loss, moveRoot_neg, Classical.not_not]

theorem loss_ascent (w : W) (i : B) (h : ¬ cs.IsRightDescent w i) :
    loss cs (w * cs.simple i) = insert (simpleRoot cs i) (moveRoot cs (cs.simple i) '' loss cs w) := by
  let e := simpleRoot cs i
  let s := cs.simple i
  have hw : RootPositive cs (moveRoot cs w e) := sign_ascent cs w i h
  have he : e ∉ loss cs w := fun h' => h'.2 hw
  ext r
  constructor
  · rintro ⟨hr, hrr⟩
    by_cases hie : r = e
    · exact Or.inl hie
    exact Or.inr ⟨moveRoot cs s r, ⟨simple_preserves_positive cs i r hr hie,
      by simpa only [moveRoot_mul] using hrr⟩, moveRoot_simple_cancel cs i r⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · refine ⟨simpleRoot_positive cs i, ?_⟩
      rw [moveRoot_mul, moveRoot_simple_self, moveRoot_neg]
      exact (negRoot_positive cs _).not.mpr (not_not.mpr hw)
    · exact ⟨simple_preserves_positive cs i p hp.1
        (fun e' => he (by simpa only [e, ← e'] using hp)),
        by simpa only [moveRoot_mul, moveRoot_simple_cancel] using hp.2⟩

theorem loss_finite_length (w : W) : (loss cs w).Finite ∧ (loss cs w).ncard = cs.length w := by
  induction hn : cs.length w using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases hw : w = 1
    · subst w
      simp_all [loss]
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
    let v := w * cs.simple i
    have hv : v * cs.simple i = w := cs.simple_mul_simple_cancel_right i
    have hd : ¬cs.IsRightDescent v i := cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
    have hl : cs.length v + 1 = n := (cs.isRightDescent_iff.mp hi).trans hn
    obtain ⟨hf, hc⟩ := ih (cs.length v) (by omega) v rfl
    have hr := loss_ascent cs v i hd
    rw [hv] at hr
    have hne : simpleRoot cs i ∉ moveRoot cs (cs.simple i) '' loss cs v := by
      rintro ⟨r, hr, he⟩
      have e : r = negRoot cs (simpleRoot cs i) := by
        rw [← moveRoot_simple_self, ← he, moveRoot_simple_cancel]
      have hn' := (negRoot_positive cs (simpleRoot cs i)).mp (e ▸ hr.1)
      exact hn' (simpleRoot_positive cs i)
    have hinj : Function.Injective (moveRoot cs (cs.simple i)) := (rootPerm cs _).injective
    refine ⟨hr ▸ (hf.image _).insert _, ?_⟩
    rw [hr, Set.ncard_insert_of_notMem hne (hf.image _), Set.ncard_image_of_injective _ hinj, hc,
      hl]

theorem gain_finite (w : W) : (gain cs w).Finite := by
  rw [gain_eq]
  exact Set.Finite.preimage (fun _ _ _ _ h => by
    simpa only [negRoot_invol] using congrArg (negRoot cs) h) (loss_finite_length cs w).1

end OMA.Mo115364.Round1

namespace OMA.Mo115364.Round1

open OMA.S_mo_115364 Set
variable {B : Type} [Fintype B] [DecidableEq B]
variable {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

def InRadical (M : CoxeterMatrix B) (x : Vec B ℝ) : Prop :=
  ∀ i, pairing (cartan M) (basisVec i) x = 0

theorem zero_inRadical (hp : (titsForm M).PosSemidef) {x : Vec B ℝ}
    (h : pairing (cartan M) x x = 0) : InRadical M x := by
  intro i
  let c := pairing (cartan M) (basisVec i) x
  have hc := pairing_nonneg M hp (x - (c / 2) • basisVec i)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, pairing_basis,
    cartan_diag, h, pairing_symm (cartan_symm M) x (basisVec i), smul_eq_mul] at hc
  by_contra hn
  have hpos : 0 < c * c := mul_self_pos.mpr hn
  dsimp [c] at hpos
  nlinarith

theorem radical_positive (H : IsIrreducible M) {x : Vec B ℝ}
    (hx : InRadical M x) (hp : 0 ≤ x) (hn : x ≠ 0) : ∀ i, 0 < x i := by
  classical
  let s : Finset B := Finset.univ.filter fun i => x i = 0
  have hfull : s ≠ Finset.univ := by
    intro h
    apply hn
    funext i
    have hi : i ∈ s := h ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  intro i
  by_contra! hi
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hi (hp i)⟩
  obtain ⟨j,hj,k,hk,hm⟩ := H s ⟨i,his⟩ hfull
  have hj0 : x j = 0 := (Finset.mem_filter.mp hj).2
  have hkpos : 0 < x k := lt_of_le_of_ne (hp k)
    (fun hz => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.symm⟩))
  have hjk : j ≠ k := fun e => hk (e ▸ hj)
  have hs : ∀ t ∈ (Finset.univ : Finset B), cartan M j t * x t ≤ 0 := by
    intro t _
    by_cases e : j = t
    · subst t
      simp [hj0]
    · exact mul_nonpos_of_nonpos_of_nonneg (cartan_nonpos M e) (hp t)
  have hh := hx j
  rw [pairing_row] at hh
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hs).mp hh k (Finset.mem_univ k)
  exact (mul_neg_of_neg_of_pos (cartan_neg M hjk hm) hkpos).ne hz

theorem radical_comparable (H : IsIrreducible M) (hp : (titsForm M).PosSemidef)
    {x : Vec B ℝ} (hx : InRadical M x) : 0 ≤ x ∨ x ≤ 0 := by
  let y : Vec B ℝ := fun i => |x i|
  have hx0 : pairing (cartan M) x x = 0 := by
    rw [pairing_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h := hx i
    rw [pairing_row] at h
    calc
      ∑ j, cartan M i j * (x i * x j) = x i * ∑ j, cartan M i j * x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h, mul_zero]
  have hy0 : pairing (cartan M) y y = 0 := le_antisymm
    ((pairing_dominated (fun _ => rfl) (fun i j e =>
      by rw [abs_of_nonpos (cartan_nonpos M e)]) x).trans hx0.le) (pairing_nonneg M hp y)
  have hy := zero_inRadical hp hy0
  by_cases h : 0 ≤ x
  · exact Or.inl h
  right
  let v := y + x
  have hv : InRadical M v := by
    intro i
    simp [v, hx i, hy i]
  have hvp : 0 ≤ v := fun i => by
    change 0 ≤ |x i| + x i
    linarith [neg_abs_le (x i)]
  have ⟨i, hi⟩ : ∃ i, x i < 0 := by
    by_contra! hh
    exact h hh
  have hvi : v i = 0 := by
    change |x i| + x i = 0
    rw [abs_of_neg hi, neg_add_cancel]
  have hvz : v = 0 := by
    by_contra hn
    exact (radical_positive H hv hvp hn i).ne' hvi
  intro j
  have h' := congrFun hvz j
  change |x j| + x j = 0 at h'
  change x j ≤ 0
  linarith [abs_nonneg (x j)]

theorem fix_radical (w : W) {x : Vec B ℝ} (h : InRadical M x) :
    representation cs w x = x := by
  obtain ⟨l,rfl⟩ := cs.wordProd_surjective w
  rw [representation_word]
  induction l with
  | nil => rfl
  | cons i l ih => simp [Module.End.mul_apply, ih, mirror_apply, h i]

def rootCoords (r : Root cs) : Vec B ℝ :=
  fun i => pairing (cartan M) (basisVec i) r.val

theorem rootCoords_compare (H : IsIrreducible M) (hp : (titsForm M).PosSemidef)
    {r t : Root cs} (h : rootCoords cs r = rootCoords cs t) :
    r.val ≤ t.val ∨ t.val ≤ r.val := by
  have h' : InRadical M (t.val - r.val) := fun i => by
    rw [map_sub]
    change rootCoords cs _ i - rootCoords cs _ i = 0
    rw [h, sub_self]
  simpa only [sub_nonneg, sub_nonpos] using radical_comparable H hp h'

theorem moveRoot_diff (w : W) {r t : Root cs} (h : rootCoords cs r = rootCoords cs t) :
    (moveRoot cs w r).val - (moveRoot cs w t).val = r.val - t.val := by
  have h' : InRadical M (r.val - t.val) := fun i => by
    rw [map_sub]
    change rootCoords cs _ i - rootCoords cs _ i = 0
    rw [h, sub_self]
  change representation cs w r.val - representation cs w t.val = _
  rw [← map_sub, fix_radical cs w h']

def Label := Set.range (rootCoords cs)

def label (r : Root cs) : Label cs := ⟨rootCoords cs r, r, rfl⟩

theorem label_surj : Function.Surjective (label cs) := by
  rintro ⟨q,r,rfl⟩
  exact ⟨r, rfl⟩

theorem label_finite (H : (titsForm M).PosSemidef) : Finite (Label cs) := by
  obtain ⟨s,hs,h⟩ := finite_wordEntries M H
  have hmem (q : Label cs) (i : B) : q.val i ∈ s := by
    obtain ⟨r,rfl⟩ := label_surj cs q
    obtain ⟨w,j,hw⟩ := r.property
    obtain ⟨l,rfl⟩ := cs.wordProd_surjective w
    change pairing (cartan M) (basisVec i) r.val ∈ s
    rw [hw, representation_word]
    exact h l i j
  letI : Finite s := hs
  exact Finite.of_injective (fun (q : Label cs) i => (⟨q.val i,hmem q i⟩ : s))
    (fun q u e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))

theorem moveRoot_label_eq (w : W) {r t : Root cs} (h : label cs r = label cs t) :
    label cs (moveRoot cs w r) = label cs (moveRoot cs w t) := by
  apply Subtype.ext
  funext i
  apply sub_eq_zero.mp
  change pairing (cartan M) (basisVec i) (moveRoot cs w r).val -
    pairing (cartan M) (basisVec i) (moveRoot cs w t).val = 0
  rw [← map_sub, moveRoot_diff cs w (congrArg Subtype.val h), map_sub]
  exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val h) i)

def moveLabel (w : W) (q : Label cs) : Label cs :=
  label cs (moveRoot cs w q.property.choose)

@[simp] theorem moveLabel_label (w : W) (r : Root cs) :
    moveLabel cs w (label cs r) = label cs (moveRoot cs w r) := by
  apply moveRoot_label_eq
  exact Subtype.ext ((label cs r).property.choose_spec)

@[simp] theorem moveLabel_one (q : Label cs) : moveLabel cs 1 q = q := by
  obtain ⟨r,rfl⟩ := label_surj cs q
  simp

theorem moveLabel_mul (w z : W) (q : Label cs) :
    moveLabel cs (w*z) q = moveLabel cs w (moveLabel cs z q) := by
  obtain ⟨r,rfl⟩ := label_surj cs q
  simp [moveRoot_mul]

def labelPerm (w : W) : Equiv.Perm (Label cs) where
  toFun := moveLabel cs w
  invFun := moveLabel cs w⁻¹
  left_inv q := by rw [← moveLabel_mul, inv_mul_cancel, moveLabel_one]
  right_inv q := by rw [← moveLabel_mul, mul_inv_cancel, moveLabel_one]

@[simp] theorem labelPerm_label (w : W) (r : Root cs) :
    labelPerm cs w (label cs r) = label cs (moveRoot cs w r) := moveLabel_label cs w r

theorem labelPerm_apply_mul (w z : W) (q : Label cs) :
    labelPerm cs (w*z) q = labelPerm cs w (labelPerm cs z q) := moveLabel_mul cs w z q

@[simp] theorem labelPerm_one (q : Label cs) : labelPerm cs 1 q = q := moveLabel_one cs q

def labelSlice (S : Set (Root cs)) (q : Label cs) : Set (Root cs) :=
  {r | r ∈ S ∧ label cs r = q}

theorem slices_disjoint (S : Set (Root cs)) :
    Pairwise (Function.onFun Disjoint (labelSlice cs S)) :=
  fun _ _ he => Set.disjoint_left.mpr fun _ hx hy => he (hx.2.symm.trans hy.2)

theorem no_gain_of_loss (H : IsIrreducible M) (hp : (titsForm M).PosSemidef) (w : W)
    (q : Label cs) (h : (labelSlice cs (loss cs w) q).Nonempty) :
    labelSlice cs (gain cs w) q = ∅ := by
  obtain ⟨r,hr⟩ := h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have he : rootCoords cs r = rootCoords cs t := congrArg Subtype.val (hr.2.trans ht.2.symm)
  rcases rootCoords_compare cs H hp he with hle | hle
  · exact ht.1.1 (hr.1.1.trans hle)
  · have hl : (moveRoot cs w t).val ≤ (moveRoot cs w r).val := by
      rw [← sub_nonneg, moveRoot_diff cs w he, sub_nonneg]
      exact hle
    exact hr.1.2 (ht.1.2.trans hl)

end OMA.Mo115364.Round1

namespace OMA.Mo115364.Round1

open OMA.S_mo_115364 Set
variable {B : Type} [Fintype B] [DecidableEq B]
variable {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

open Classical in
def unitOn {α : Type*} (S : Set α) (x : α) : ℤ := if x ∈ S then 1 else 0

@[simp] theorem support_unitOn {α : Type*} (S : Set α) : Function.support (unitOn S) = S := by
  classical
  ext x
  by_cases h : x ∈ S <;> simp [Function.mem_support, unitOn, h]

theorem finsum_unitOn {α : Type*} (S : Set α) (hS : S.Finite) :
    (∑ᶠ x, unitOn S x) = (S.ncard : ℤ) := by
  classical
  rw [finsum_eq_sum_of_support_subset (unitOn S) (s := hS.toFinset)
    (by simp), Set.ncard_eq_toFinset_card S hS]
  calc
    _ = ∑ x ∈ hS.toFinset, (1 : ℤ) :=
      Finset.sum_congr rfl fun x hx => by simp [unitOn, hS.mem_toFinset.mp hx]
    _ = _ := by simp

def mark (r : Root cs) : ℤ := unitOn {r | RootPositive cs r} r

open Classical in
def signed (w : W) (q : Label cs) (r : Root cs) : ℤ :=
  if label cs r = q then mark cs r - mark cs (moveRoot cs w r) else 0

-- A coordinate is the signed change of the positive roots in one fibre of the pairing map.
def delta (w : W) (q : Label cs) : ℤ := ∑ᶠ r, signed cs w q r

theorem signed_as_difference (w : W) (q : Label cs) (r : Root cs) :
    signed cs w q r =
      unitOn (labelSlice cs (loss cs w) q) r - unitOn (labelSlice cs (gain cs w) q) r := by
  classical
  by_cases hc : label cs r = q <;> by_cases hr : RootPositive cs r <;>
    by_cases hw : RootPositive cs (moveRoot cs w r) <;>
    simp [signed, mark, unitOn, labelSlice, loss, gain, hc, hr, hw]

theorem signed_finite (w : W) (q : Label cs) : Function.HasFiniteSupport (signed cs w q) := by
  refine ((loss_finite_length cs w).1.union (gain_finite cs w)).subset ?_
  intro r hr
  by_contra h
  apply hr
  rw [signed_as_difference]
  have h₁ : r ∉ labelSlice cs (loss cs w) q := fun e => h (Or.inl e.1)
  have h₂ : r ∉ labelSlice cs (gain cs w) q := fun e => h (Or.inr e.1)
  simp [unitOn, h₁, h₂]

theorem signed_mul (w z : W) (q : Label cs) (r : Root cs) :
    signed cs (w * z) q r = signed cs z q r +
      signed cs w (labelPerm cs z q) (moveRoot cs z r) := by
  classical
  have hiff : label cs (moveRoot cs z r) = labelPerm cs z q ↔ label cs r = q := by
    rw [← labelPerm_label]
    exact (labelPerm cs z).injective.eq_iff
  by_cases h : label cs r = q
  · simp only [signed, h, hiff.mpr h, if_true, moveRoot_mul]
    ring
  · simp only [signed, h, (not_congr hiff).mpr h, if_false, add_zero]

theorem delta_mul (w z : W) (q : Label cs) :
    delta cs (w*z) q = delta cs z q + delta cs w (labelPerm cs z q) := by
  unfold delta
  simp only [signed_mul]
  have h : Function.HasFiniteSupport
      (fun r => signed cs w (labelPerm cs z q) (moveRoot cs z r)) :=
    Set.Finite.preimage (rootPerm cs z).injective.injOn (signed_finite cs w (labelPerm cs z q))
  rw [finsum_add_distrib (signed_finite cs z q) h]
  exact congrArg (_ + ·) (finsum_comp_equiv (rootPerm cs z))

@[simp] theorem delta_one (q : Label cs) : delta cs 1 q = 0 := by
  classical
  simp [delta, signed]

theorem delta_inv (w : W) (q : Label cs) :
    delta cs w⁻¹ (labelPerm cs w q) = -delta cs w q := by
  have h := delta_mul cs w⁻¹ w q
  rw [inv_mul_cancel, delta_one] at h
  omega

theorem delta_toNat (H : IsIrreducible M) (hp : (titsForm M).PosSemidef) (w : W) (q : Label cs) :
    (delta cs w q).toNat = (labelSlice cs (loss cs w) q).ncard := by
  let A := labelSlice cs (loss cs w) q
  let B' := labelSlice cs (gain cs w) q
  have ha : A.Finite := (loss_finite_length cs w).1.subset fun _ h => h.1
  have hb : B'.Finite := (gain_finite cs w).subset fun _ h => h.1
  have hf (s : Set (Root cs)) (hs : s.Finite) : Function.HasFiniteSupport (unitOn s) := by
    simpa only [Function.HasFiniteSupport, support_unitOn] using hs
  have h : delta cs w q = (A.ncard : ℤ) - (B'.ncard : ℤ) := by
    unfold delta
    simp only [signed_as_difference]
    rw [finsum_sub_distrib (hf A ha) (hf B' hb), finsum_unitOn A ha, finsum_unitOn B' hb]
  change (delta cs w q).toNat = A.ncard
  rw [h]
  by_cases he : A.Nonempty
  · have hh := no_gain_of_loss cs H hp w q he
    change B' = ∅ at hh
    simp [hh]
  · have he' : A = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    simp [he']

theorem length_delta (H : IsIrreducible M) (hp : (titsForm M).PosSemidef)
    [Fintype (Label cs)] (w : W) :
    cs.length w = ∑ q, (delta cs w q).toNat := by
  have hu : loss cs w = ⋃ q, labelSlice cs (loss cs w) q := by
    ext r
    simp [labelSlice]
  have hf : ∀ q, (labelSlice cs (loss cs w) q).Finite := fun q =>
    (loss_finite_length cs w).1.subset (fun _ h => h.1)
  calc
    cs.length w = (loss cs w).ncard := (loss_finite_length cs w).2.symm
    _ = _ := by
      rw [hu, Set.ncard_iUnion_of_finite hf (slices_disjoint cs _), finsum_eq_sum_of_fintype]
      simp only [delta_toNat cs H hp]

theorem delta_inj (H : IsIrreducible M) (hp : (titsForm M).PosSemidef) [Fintype (Label cs)] :
    Function.Injective (delta cs) := by
  intro w z h
  have h0 (q : Label cs) : delta cs (w * z⁻¹) q = 0 := by
    rw [delta_mul, h, ← delta_mul, mul_inv_cancel, delta_one]
  have hz := length_delta cs H hp (w*z⁻¹)
  simp only [h0, Int.toNat_zero, Finset.sum_const_zero] at hz
  exact mul_inv_eq_one.mp (cs.length_eq_zero_iff.mp hz)

theorem delta_triple (x y z : W) (h : labelPerm cs z = labelPerm cs y) :
    labelPerm cs (x*y⁻¹*z) = labelPerm cs x ∧
    ∀ q, delta cs (x*y⁻¹*z) q = delta cs x q - delta cs y q + delta cs z q := by
  have hq (q : Label cs) : labelPerm cs y⁻¹ (labelPerm cs y q) = q := by
    rw [← labelPerm_apply_mul, inv_mul_cancel, labelPerm_one]
  constructor
  · ext q
    simp only [labelPerm_apply_mul, h, hq]
  · intro q
    rw [delta_mul, h, delta_mul, hq, delta_inv]
    ring

end OMA.Mo115364.Round1

namespace OMA.Mo115364.Round1

open OMA.S_mo_115364 Set Polynomial
open scoped BigOperators

def fibre {α : Type*} (d : α → ℕ) (S : Set α) (n : ℕ) : Set α :=
  {x | x ∈ S ∧ d x = n}

def counted {α : Type*} (d : α → ℕ) (S : Set α) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((fibre d S n).ncard : ℤ)

@[simp] theorem counted_coeff {α : Type*} (d : α → ℕ) (S : Set α) (n : ℕ) :
    PowerSeries.coeff n (counted d S) = ((fibre d S n).ncard : ℤ) := PowerSeries.coeff_mk ..

theorem rat_poly (P : ℤ[X]) : IsRationalSeries (P : PowerSeries ℤ) := ⟨P, 1, by simp, by simp⟩

theorem rat_zero : IsRationalSeries (0 : PowerSeries ℤ) := by simpa using rat_poly 0

theorem rat_add {F G : PowerSeries ℤ} (hf : IsRationalSeries F) (hg : IsRationalSeries G) :
    IsRationalSeries (F + G) := by
  obtain ⟨P,Q,hQ,e⟩ := hf
  obtain ⟨U,V,hV,f⟩ := hg
  refine ⟨P * V + U * Q, Q * V, ?_, ?_⟩
  · simpa [hQ, hV] using (Polynomial.constantCoeff (R := ℤ)).map_mul Q V
  push_cast
  linear_combination (norm := ring) (V : PowerSeries ℤ) * e + (Q : PowerSeries ℤ) * f

theorem rat_neg {F : PowerSeries ℤ} (h : IsRationalSeries F) : IsRationalSeries (-F) := by
  obtain ⟨P,Q,hQ,e⟩ := h
  exact ⟨-P, Q, hQ, by simpa using congrArg Neg.neg e⟩

theorem rat_shift {F : PowerSeries ℤ} (h : IsRationalSeries F) (k : ℕ) :
    IsRationalSeries (F * PowerSeries.X ^ k) := by
  obtain ⟨P,Q,hQ,e⟩ := h
  refine ⟨P * X ^ k, Q, hQ, ?_⟩
  push_cast
  linear_combination (norm := ring) PowerSeries.X ^ k * e

theorem rat_of_period {F G : PowerSeries ℤ} {k : ℕ} (hk : 0 < k)
    (he : F = G + F * PowerSeries.X ^ k) (h : IsRationalSeries G) : IsRationalSeries F := by
  obtain ⟨P,Q,hQ,e⟩ := h
  refine ⟨P, (1 - X ^ k) * Q, ?_, ?_⟩
  · simp [Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow, hk.ne, hQ]
  push_cast
  linear_combination (norm := ring) (Q : PowerSeries ℤ) * he + e

@[simp] theorem counted_empty {α : Type*} (d : α → ℕ) : counted d ∅ = 0 := by
  ext n
  simp [fibre]

theorem counted_finite {α : Type*} (d : α → ℕ) {S : Set α} (hS : S.Finite) :
    IsRationalSeries (counted d S) := by
  classical
  let k := (hS.toFinset.image d).sup id + 1
  have h : counted d S = ((PowerSeries.trunc k (counted d S) : ℤ[X]) : PowerSeries ℤ) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hlt
    · rfl
    · have hemp : fibre d S n = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hdx⟩
        have hle : d x ≤ (hS.toFinset.image d).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨x, by simpa using hx, rfl⟩)
        dsimp [k] at hlt
        omega
      simp [hemp]
  rw [h]
  exact rat_poly _

theorem fibre_mono {α : Type*} {d : α → ℕ} {S T : Set α} (h : S ⊆ T) (n : ℕ) :
    fibre d S n ⊆ fibre d T n := fun _ hx => ⟨h hx.1, hx.2⟩

theorem fibre_image {α β : Type*} {d : α → ℕ} {d' : β → ℕ}
    {S : Set α} {f : α → β} {k : ℕ} (hf : ∀ x ∈ S, d' (f x) = d x + k) (n : ℕ) :
    fibre d' (f '' S) n = if k ≤ n then f '' fibre d S (n-k) else ∅ := by
  ext y
  by_cases h : k ≤ n
  · simp only [h, if_true]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, by have := hf x hx; omega⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hdx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by have := hf x hx; omega⟩
  · simp only [h, if_false]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have := hf x hx
      omega
    · simp

theorem counted_image {α β : Type*} {d : α → ℕ} {d' : β → ℕ}
    {S : Set α} {f : α → β} {k : ℕ} (hi : InjOn f S)
    (hf : ∀ x ∈ S, d' (f x) = d x + k) :
    counted d' (f '' S) = counted d S * PowerSeries.X ^ k := by
  ext n
  rw [PowerSeries.coeff_mul_X_pow', counted_coeff, fibre_image hf]
  split_ifs
  · rw [(hi.mono (fun _ hx => hx.1)).ncard_image, counted_coeff]
  · simp

theorem counted_union_formula {α : Type*} {d : α → ℕ} {S T : Set α}
    (hS : ∀ n, (fibre d S n).Finite) (hT : ∀ n, (fibre d T n).Finite) :
    counted d (S ∪ T) + counted d (S ∩ T) = counted d S + counted d T := by
  ext n
  rw [map_add, map_add, counted_coeff, counted_coeff, counted_coeff, counted_coeff,
    show fibre d (S ∪ T) n = fibre d S n ∪ fibre d T n by ext; simp [fibre, or_and_right],
    show fibre d (S ∩ T) n = fibre d S n ∩ fibre d T n by ext; simp [fibre]]
  exact_mod_cast Set.ncard_union_add_ncard_inter _ _ (hS n) (hT n)

theorem counted_union_disjoint {α : Type*} {d : α → ℕ} {S T : Set α}
    (hS : ∀ n, (fibre d S n).Finite) (hT : ∀ n, (fibre d T n).Finite)
    (hd : Disjoint S T) : counted d (S ∪ T) = counted d S + counted d T := by
  simpa [Set.disjoint_iff_inter_eq_empty.mp hd] using counted_union_formula hS hT

theorem rat_counted_union {α : Type*} {d : α → ℕ} {S T : Set α}
    (hS : ∀ n, (fibre d S n).Finite) (hT : ∀ n, (fibre d T n).Finite)
    (rS : IsRationalSeries (counted d S)) (rT : IsRationalSeries (counted d T))
    (rI : IsRationalSeries (counted d (S ∩ T))) :
    IsRationalSeries (counted d (S ∪ T)) := by
  have he := counted_union_formula hS hT
  rw [eq_sub_of_add_eq he, sub_eq_add_neg]
  exact rat_add (rat_add rS rT) (rat_neg rI)

theorem rat_biUnion {α κ : Type*} {d : α → ℕ} {S : κ → Set α}
    (I : Finset κ) (hf : ∀ i ∈ I, ∀ n, (fibre d (S i) n).Finite)
    (hr : ∀ J : Finset κ, J ⊆ I → J.Nonempty →
      IsRationalSeries (counted d (⋂ j ∈ J, S j))) :
    IsRationalSeries (counted d (⋃ i ∈ I, S i)) := by
  classical
  induction I using Finset.induction_on generalizing S with
  | empty => simpa using rat_zero
  | @insert a I ha ih =>
    rw [Finset.set_biUnion_insert]
    refine rat_counted_union (hf a (Finset.mem_insert_self _ _)) (fun n => ?_)
      ?_ (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun J hJ hn => hr J (hJ.trans (Finset.subset_insert _ _)) hn)) ?_
    · rw [show fibre d (⋃ i ∈ I, S i) n = ⋃ i ∈ I, fibre d (S i) n by ext; simp [fibre]; aesop]
      exact I.finite_toSet.biUnion fun i hi => hf i (Finset.mem_insert_of_mem hi) n
    · simpa using hr {a} (by simp) (by simp)
    · rw [Set.inter_iUnion]
      simp only [Set.inter_iUnion]
      apply ih (S := fun j => S a ∩ S j)
      · exact fun j hj n => (hf a (Finset.mem_insert_self _ _) n).subset
          (fibre_mono Set.inter_subset_left n)
      · intro J hJ hJne
        have he : (⋂ j ∈ J, S a ∩ S j) = ⋂ j ∈ insert a J, S j := by
          ext x
          simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
          constructor
          · intro h j hj
            rcases hj with rfl | hj
            · obtain ⟨j, hj⟩ := hJne
              exact (h j hj).1
            · exact (h j hj).2
          · exact fun h j hj => ⟨h a (Or.inl rfl), h j (Or.inr hj)⟩
        rw [he]
        exact hr (insert a J) (Finset.insert_subset_insert a hJ) (Finset.insert_nonempty _ _)

theorem rat_disjoint_union {α κ : Type*} [Fintype κ] {d : α → ℕ} {S : κ → Set α}
    (hd : Pairwise (Function.onFun Disjoint S))
    (hf : ∀ i n, (fibre d (S i) n).Finite) (hr : ∀ i, IsRationalSeries (counted d (S i))) :
    IsRationalSeries (counted d (⋃ i, S i)) := by
  classical
  have he : (⋃ i, S i) = ⋃ i ∈ Finset.univ, S i := by simp
  rw [he]
  refine rat_biUnion Finset.univ (fun i _ => hf i) fun J _ hJ => ?_
  obtain ⟨a, ha⟩ := hJ
  by_cases h : ∀ b ∈ J, b = a
  · have hEq : J = {a} := by ext b; simp only [Finset.mem_singleton]; exact ⟨h b, fun e => e ▸ ha⟩
    simpa [hEq] using hr a
  · push_neg at h
    obtain ⟨b, hb, hab⟩ := h
    have hEq : (⋂ j ∈ J, S j) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      simp only [Set.mem_iInter] at hx
      exact Set.disjoint_left.mp (hd hab) (hx b hb) (hx a ha)
    simpa [hEq] using rat_zero

def stableSet {ι : Type} (S : Set (ι → ℕ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ t, t + y = x + z → t ∈ S

def weight {ι : Type} [Fintype ι] (p : ι → ℕ) (x : ι → ℕ) : ℕ := ∑ i, p i * x i

@[simp] theorem weight_add {ι : Type} [Fintype ι] (p x y : ι → ℕ) :
    weight p (x + y) = weight p x + weight p y := by
  simp [weight, mul_add, Finset.sum_add_distrib]

theorem rat_nonnegative_chart {ι : Type} [Fintype ι] (a : ι → ℕ) (S : Set (ι → ℕ))
    (hs : stableSet S) (hf : ∀ n, (fibre (weight a) S n).Finite) :
    IsRationalSeries (counted (weight a) S) := by
  classical
  induction hn : Fintype.card ι using Nat.strongRecOn generalizing ι with
  | ind n ih =>
    by_cases hfin : S.Finite
    · exact counted_finite _ hfin
    have hanti : ¬ IsAntichain (· ≤ ·) S :=
      fun h => hfin (WellQuasiOrderedLE.finite_of_isAntichain h)
    have hex : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ≤ y := by
      by_contra! h
      exact hanti fun x hx y hy hxy hle => h x hx y hy hxy hle
    obtain ⟨x,hx,y,hy,hxy,hle⟩ := hex
    let p := y - x
    have hpx : p + x = y := by
      funext i
      exact Nat.sub_add_cancel (hle i)
    let sh := fun z : ι → ℕ => z + p
    have hshift : sh '' S = S ∩ {z | p ≤ z} := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        refine ⟨hs y hy x hx v hv _ ?_, fun i => ?_⟩
        · dsimp [sh]
          rw [add_assoc, hpx, add_comm]
        · exact Nat.le_add_left _ _
      · rintro ⟨hz, hp⟩
        have hsub : z - p + p = z := by funext i; exact Nat.sub_add_cancel (hp i)
        refine ⟨z - p, hs x hx y hy z hz _ ?_, hsub⟩
        rw [← hpx, ← add_assoc, hsub, add_comm]
    have hpos : 0 < weight a p := by
      by_contra! h
      have h0 : weight a p = 0 := by omega
      have hp' : p ≠ 0 := by
        intro e
        rw [e, zero_add] at hpx
        exact hxy hpx
      have ⟨i, hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp'
      let f (n : ℕ) := x + n • p
      have hi' : Function.Injective f := by
        intro n m e
        have h' := congrFun e i
        change x i + n * p i = x i + m * p i at h'
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (Nat.add_left_cancel h')
      have hf' (n : ℕ) : f n ∈ fibre (weight a) S (weight a x) := by
        induction n with
        | zero => simpa [f, fibre] using hx
        | succ n ih =>
          have he : f (n+1) = sh (f n) := by
            change x + (n+1) • p = (x + n • p) + p
            rw [succ_nsmul, add_assoc]
          rw [he]
          refine ⟨?_, by simp [sh, ih.2, h0]⟩
          exact (show sh (f n) ∈ sh '' S from ⟨f n, ih.1, rfl⟩) |> fun hm => (hshift ▸ hm).1
      exact Set.infinite_range_of_injective hi' ((hf _).subset (Set.range_subset_iff.mpr hf'))
    let T : Set (ι → ℕ) := S ∩ {z | ¬ p ≤ z}
    have hS : S = T ∪ sh '' S := by rw [hshift]; ext z; by_cases hz : p ≤ z <;> simp [T, hz]
    have hsub : sh '' S ⊆ S := by rw [hshift]; exact Set.inter_subset_left
    have hdis : Disjoint T (sh '' S) := by
      rw [hshift]
      exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
    have ht : ∀ n, (fibre (weight a) T n).Finite :=
      fun n => (hf n).subset (fibre_mono Set.inter_subset_left n)
    have he : counted (weight a) S = counted (weight a) T +
        counted (weight a) S * PowerSeries.X ^ weight a p := calc
      _ = counted (weight a) (T ∪ sh '' S) := congrArg _ hS
      _ = _ := by
        rw [counted_union_disjoint ht (fun n => (hf n).subset (fibre_mono hsub n)) hdis,
          counted_image (k := weight a p) (fun _ _ _ _ h => add_right_cancel h)
            (fun z _ => weight_add a z p)]
    apply rat_of_period hpos he
    let I : Finset (ι × ℕ) := Finset.univ.sigma (fun i => Finset.range (p i)) |>.map
      ⟨fun i => (i.1,i.2), fun ⟨_,_⟩ ⟨_,_⟩ h => by cases h; rfl⟩
    let C (q : ι × ℕ) : Set (ι → ℕ) := {z | z ∈ S ∧ z q.1 = q.2}
    have hT : T = ⋃ q ∈ I, C q := by
      ext z
      simp only [T, Set.mem_inter_iff, Set.mem_setOf_eq, I, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_univ, true_and, Finset.mem_range, Set.mem_iUnion, C, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hz, h⟩
        have ⟨i, hi⟩ : ∃ i, z i < p i := by
          by_contra! hs
          exact h hs
        exact ⟨(i,z i), ⟨⟨i,z i⟩, hi, rfl⟩, hz, rfl⟩
      · rintro ⟨_, ⟨⟨i,k⟩, hi, rfl⟩, hz, hzk⟩
        exact ⟨hz, fun h => (Nat.not_lt_of_ge (h i)) (hzk ▸ hi)⟩
    rw [hT]
    refine rat_biUnion I (fun q _ n => (hf n).subset (fibre_mono (fun _ h => h.1) n)) ?_
    intro J _ hJ
    let U := ⋂ q ∈ J, C q
    obtain ⟨⟨i,k⟩, hik⟩ := hJ
    have hu (z : ι → ℕ) (hz : z ∈ U) : z ∈ S ∧ z i = k := Set.mem_iInter.mp
      (Set.mem_iInter.mp hz (i,k)) hik
    let δ := {j : ι // j ≠ i}
    let emb (z : δ → ℕ) (j : ι) : ℕ := if h : j = i then k else z ⟨j,h⟩
    let V : Set (δ → ℕ) := emb ⁻¹' U
    have hemb : Function.Injective emb := by
      intro x y h
      funext j
      simpa [emb, j.property] using congrFun h j.val
    have hVU : emb '' V = U := by
      refine Set.Subset.antisymm (Set.image_preimage_subset _ _) ?_
      intro z hz
      have h : emb (fun j => z j.val) = z := by
        funext j
        by_cases he : j = i
        · subst j
          simp [emb, (hu z hz).2]
        · simp [emb, he]
      exact ⟨fun j => z j.val, by change emb (fun j : δ => z j.val) ∈ U; rwa [h], h⟩
    have hstable (x : ι → ℕ) (hx : x ∈ U) (y : ι → ℕ) (hy : y ∈ U)
        (z : ι → ℕ) (hz : z ∈ U) (t : ι → ℕ) (ht : t + y = x + z) : t ∈ U := by
      simp only [U, Set.mem_iInter] at hx hy hz ⊢
      intro q hq
      refine ⟨hs x (hx q hq).1 y (hy q hq).1 z (hz q hq).1 t ht, ?_⟩
      have h := congrFun ht q.1
      change t q.1 + y q.1 = x q.1 + z q.1 at h
      rw [(hx q hq).2, (hy q hq).2, (hz q hq).2] at h
      omega
    have hvstable : stableSet V := by
      intro x hx y hy z hz t he
      refine hstable _ hx _ hy _ hz _ ?_
      funext j
      by_cases hj : j = i
      · simp [emb, hj]
      · simpa [emb, hj] using congrFun he (⟨j,hj⟩ : δ)
    let a' : δ → ℕ := fun j => a j.val
    have hdeg (z : δ → ℕ) : weight a (emb z) = weight a' z + a i * k := by
      unfold weight
      rw [← Finset.sum_erase_add Finset.univ (fun j => a j * emb z j) (Finset.mem_univ i)]
      congr 1
      · rw [Finset.sum_subtype (p := fun j : ι => j ≠ i) _
          (fun j => by simp) (fun j => a j * emb z j)]
        exact Finset.sum_congr rfl fun j _ => by simp [emb, j.property, a']
      · simp [emb]
    have hVfin (m : ℕ) : (fibre (weight a') V m).Finite := by
      refine Set.Finite.of_finite_image (f := emb) ?_ hemb.injOn
      apply (hf (m + a i * k)).subset
      rintro z ⟨v,hv,rfl⟩
      exact ⟨(hu (emb v) hv.1).1, (hdeg v).trans (congrArg (· + a i * k) hv.2)⟩
    have hcard : Fintype.card δ < n := hn ▸ Fintype.card_subtype_lt (x := i) (by simp [δ])
    have hrat := ih (Fintype.card δ) hcard a' V hvstable hVfin rfl
    change IsRationalSeries (counted (weight a) U)
    rw [← hVU, counted_image hemb.injOn (fun v _ => hdeg v)]
    exact rat_shift hrat _

end OMA.Mo115364.Round1

namespace OMA.Mo115364.Round1

open OMA.S_mo_115364 Set

def orient {ι : Type} (s : ι → Bool) (x : ι → ℕ) (i : ι) : ℤ :=
  if s i then (x i : ℤ) else -(x i : ℤ) - 1

def unorient {ι : Type} (s : ι → Bool) (x : ι → ℤ) (i : ι) : ℕ :=
  if s i then (x i).toNat else (-x i - 1).toNat

def fitsSign {ι : Type} (s : ι → Bool) (x : ι → ℤ) : Prop :=
  ∀ i, s i = true ↔ 0 ≤ x i

theorem orient_fits {ι : Type} (s : ι → Bool) (x : ι → ℕ) : fitsSign s (orient s x) := by
  intro i
  cases h : s i <;> simp [orient, h] <;> omega

theorem orient_unorient {ι : Type} {s : ι → Bool} {x : ι → ℤ} (h : fitsSign s x) :
    orient s (unorient s x) = x := by
  funext i
  have hi := h i
  cases e : s i <;> simp [e, orient, unorient] at hi ⊢ <;> omega

theorem unorient_orient {ι : Type} (s : ι → Bool) (x : ι → ℕ) :
    unorient s (orient s x) = x := by
  funext i
  cases h : s i <;> simp [h, orient, unorient] <;> omega

theorem orient_affine {ι : Type} (s : ι → Bool) {x y z t : ι → ℕ} (h : t+y = x+z) (i : ι) :
    orient s t i = orient s x i - orient s y i + orient s z i := by
  have h' := congrFun h i
  change t i + y i = x i + z i at h'
  cases e : s i <;> simp [orient, e] <;> omega

def signWeight {ι : Type} (s : ι → Bool) (i : ι) : ℕ := if s i then 1 else 0

theorem orient_weight {ι : Type} [Fintype ι] (s : ι → Bool) (x : ι → ℕ) :
    weight (signWeight s) x = ∑ i, (orient s x i).toNat := by
  unfold weight
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [orient, signWeight, h] <;> omega

variable {B : Type} [Fintype B] [DecidableEq B]
variable {W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem length_fibres_finite (S : Set W) (n : ℕ) : (fibre cs.length S n).Finite := by
  refine (Set.finite_range (fun f : Fin n → B => cs.wordProd (List.ofFn f))).subset ?_
  intro w hw
  obtain ⟨l,hl,rfl⟩ := cs.exists_isReduced w
  obtain ⟨_,hn⟩ := hw
  rw [hl.eq] at hn
  subst n
  exact ⟨l.get, congrArg cs.wordProd (List.ofFn_get l)⟩

abbrev BlockIndex := Equiv.Perm (Label cs) × (Label cs → Bool)

def block (A : Subgroup W) (b : BlockIndex cs) : Set W :=
  {w | w ∈ A ∧ labelPerm cs w = b.1 ∧ fitsSign b.2 (delta cs w)}

def chart (A : Subgroup W) (b : BlockIndex cs) : Set (Label cs → ℕ) :=
  {v | ∃ w ∈ A, labelPerm cs w = b.1 ∧ delta cs w = orient b.2 v}

theorem chart_stable (A : Subgroup W) (b : BlockIndex cs) : stableSet (chart cs A b) := by
  rintro x ⟨u,hu,huP,huD⟩ y ⟨v,hv,hvP,hvD⟩ z ⟨w,hw,hwP,hwD⟩ t ht
  obtain ⟨hp, hd⟩ := delta_triple cs u v w (hwP.trans hvP.symm)
  refine ⟨u*v⁻¹*w, A.mul_mem (A.mul_mem hu (A.inv_mem hv)) hw, hp.trans huP, ?_⟩
  funext i
  rw [hd, huD, hvD, hwD, orient_affine b.2 ht i]

theorem block_image (A : Subgroup W) (b : BlockIndex cs) :
    (fun w => unorient b.2 (delta cs w)) '' block cs A b = chart cs A b := by
  ext x
  constructor
  · rintro ⟨w,⟨hw,hp,hs⟩,rfl⟩
    exact ⟨w, hw, hp, (orient_unorient hs).symm⟩
  · rintro ⟨w,hw,hp,hd⟩
    exact ⟨w, ⟨hw, hp, hd ▸ orient_fits b.2 x⟩, by
      change unorient b.2 (delta cs w) = x
      rw [hd, unorient_orient]⟩

theorem count_block (HI : IsIrreducible M) (HP : (titsForm M).PosSemidef)
    [Fintype (Label cs)] (A : Subgroup W) (b : BlockIndex cs) :
    IsRationalSeries (counted cs.length (block cs A b)) := by
  let f (w : W) := unorient b.2 (delta cs w)
  let d := weight (signWeight b.2)
  have hf (w : W) (hw : w ∈ block cs A b) : d (f w) = cs.length w + 0 := by
    rw [Nat.add_zero, length_delta cs HI HP w]
    change weight (signWeight b.2) (unorient b.2 (delta cs w)) = _
    rw [orient_weight, orient_unorient hw.2.2]
  have hi : Set.InjOn f (block cs A b) := by
    intro w hw z hz h
    apply delta_inj cs HI HP
    have hh := congrArg (orient b.2) h
    change orient b.2 (unorient b.2 (delta cs w)) = orient b.2 (unorient b.2 (delta cs z)) at hh
    rwa [orient_unorient hw.2.2, orient_unorient hz.2.2] at hh
  have hI : f '' block cs A b = chart cs A b := block_image cs A b
  have hfin (n : ℕ) : (fibre d (chart cs A b) n).Finite := by
    rw [← hI, fibre_image hf, if_pos (Nat.zero_le n), Nat.sub_zero]
    exact (length_fibres_finite cs _ n).image _
  have hcount : counted d (chart cs A b) = counted cs.length (block cs A b) := by
    rw [← hI, counted_image hi hf, pow_zero, mul_one]
  rw [← hcount]
  exact rat_nonnegative_chart _ _ (chart_stable cs A b) hfin

theorem blocks_cover (A : Subgroup W) : (⋃ b, block cs A b) = (A : Set W) := by
  ext w
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨b,hb⟩ => hb.1, fun hw => ?_⟩
  let s (i : Label cs) : Bool := decide (0 ≤ delta cs w i)
  exact ⟨(labelPerm cs w,s), ⟨hw,rfl,fun i => by simp [s]⟩⟩

theorem blocks_disjoint (A : Subgroup W) : Pairwise (Function.onFun Disjoint (block cs A)) := by
  intro b c hbc
  apply Set.disjoint_left.mpr
  intro w hb hc
  apply hbc
  apply Prod.ext (hb.2.1.symm.trans hc.2.1)
  funext q
  have hh := (hb.2.2 q).trans (hc.2.2 q).symm
  cases x : b.2 q <;> cases y : c.2 q <;> simp_all

theorem rational_subgroup (HI : IsIrreducible M) (HP : (titsForm M).PosSemidef) (A : Subgroup W) :
    IsRationalSeries (poincareSeries cs (A : Set W)) := by
  classical
  letI : Finite (Label cs) := label_finite cs HP
  letI := Fintype.ofFinite (Label cs)
  change IsRationalSeries (counted cs.length (A : Set W))
  rw [← blocks_cover cs A]
  exact rat_disjoint_union (blocks_disjoint cs A) (fun b => length_fibres_finite cs _)
    (count_block cs HI HP A)

end OMA.Mo115364.Round1

theorem OMA.solution : type_of% @OMA.S_mo_115364.main := by
  intro B hB M hM W hW cs A _
  classical
  exact OMA.Mo115364.Round1.rational_subgroup cs hM.1 hM.2.1 A
